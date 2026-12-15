-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Bridge

/-! Relate the two implementations' padding, chunking, compression order
and output encoding, then lift to the FIPS bit-string specification. -/
namespace Passport.Bridge
open LeanSVM.Sha256 SHS.Equiv.SHA256.Lift
open SHS.Equiv.SHA256.Foldl.Sequential
open SHS.Equiv.SHA256.Padding.Layout SHS.Equiv.SHA256.Padding.Equiv
open SHS.Equiv.SHA256.Digest

private def implState (s : State) : Vector UInt32 8 :=
  #v[s.h0,s.h1,s.h2,s.h3,s.h4,s.h5,s.h6,s.h7]

private theorem state_correct (s : State) : toSpecState (implState s) = toState s := by
  rw [← Vector.toList_inj, toSpecState, Vector.toList_map]
  rfl

private theorem same_compressor (s : State) (b : Vector UInt32 16) :
    implState (compressBlock s b.toList.reverse) =
      SHS.SHA256.Impl.compress (implState s) b := by
  have h : toSpecState (implState (compressBlock s b.toList.reverse)) =
           toSpecState (SHS.SHA256.Impl.compress (implState s) b) := by
    rw [SHS.Equiv.SHA256.compress_correct, state_correct, state_correct]
    exact compress_correct s b
  ext i hi
  have eq := congrArg (fun w : SpecVars => w[i]) h
  simpa [toSpecState, UInt32.toBitVec_inj] using eq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem parse_block (b : Vector UInt8 64) (rest : List UInt8) :
    parse16WordsRev 16 (b.toList ++ rest) [] =
    ((SHS.SHA256.Impl.toU32s b).toList.reverse, rest) := by
  have bList : b.toList = List.ofFn (fun i : Fin 64 => b[i.val]) := by
    rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
  rw [bList, SHS.SHA256.Impl.toU32s, Vector.toList_ofFn]
  rfl

private theorem block_bytes (data : ByteArray) (i : Nat)
    (hi : i < (implPaddedBytes data).size / 64) :
    (implPaddedBytes data).data.toList.drop (i*64) =
    (paddedBlock data i).toList ++ (implPaddedBytes data).data.toList.drop ((i+1)*64) := by
  let padded := (implPaddedBytes data).data.toList
  have len : padded.length = (implPaddedBytes data).size := by simp [padded]
  have slice : (paddedBlock data i).toList = (padded.drop (i*64)).take 64 := by
    refine List.ext_getElem (by simp only [List.length_take, List.length_drop, len, Vector.length_toList]; omega) ?_
    intro j h₁ h₂
    have hj : j < 64 := by simpa using h₁
    have le : i * 64 + j < (implPaddedBytes data).size := by omega
    simp only [paddedBlock, Vector.getElem_toList, Vector.getElem_ofFn,
      List.getElem_take, List.getElem_drop, SHS.Equiv.ByteArray.get!_eq_getElem!,
      getElem!_pos (implPaddedBytes data) (i*64+j) le, ByteArray.getElem_eq_getElem_data, padded, Array.getElem_toList]
  rw [slice, Nat.add_mul, Nat.one_mul, ← List.drop_drop]
  exact (List.take_append_drop _ _).symm

private theorem blocks_aux (data : ByteArray) (s : State) (i n : Nat)
    (limit : i + n = (implPaddedBytes data).size / 64) :
    implState (compressBlocks n ((implPaddedBytes data).data.toList.drop (i*64)) s) =
    Fin.foldl n (fun st j => SHS.SHA256.Impl.compress st
      (SHS.SHA256.Impl.toU32s (paddedBlock data (i+j.val)))) (implState s) := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [compressBlocks, block_bytes data i (by omega), parse_block, Fin.foldl_succ]
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [ih _ (i+1) (by omega), same_compressor]
    simp only [Nat.add_zero, show ∀ j : Nat, i + 1 + j = i + (j+1) from fun j => by omega]

private theorem tag_correct (bits : UInt64) :
    (lengthBE64 bits).data.toList = u64ToBeBytes bits := by
  have mask (x : UInt64) : (x &&& 0xff).toUInt8 = x.toUInt8 := by
    apply UInt8.toBitVec_inj.mp
    simp only [UInt64.toUInt8_and, UInt8.toBitVec_and, show (0xff : UInt64).toUInt8.toBitVec =
      BitVec.allOnes 8 from rfl, BitVec.and_allOnes]
  unfold lengthBE64
  simp only [Array.toList_ofFn, mask]
  rfl

private theorem bytes_correct (data : ByteArray) :
    pad data.data.toList = (implPaddedBytes data).data.toList := by
  have number :
      (if (data.size+1)%64 ≤ 56 then 56 - (data.size+1)%64 else 120 - (data.size+1)%64) =
      zerosCount data := by
    by_cases h : data.size%64 < 56
    · rw [zerosCount_lt56 data h]; split <;> omega
    · rw [zerosCount_ge56 data h]; split <;> omega
  have bits : data.size.toUInt64 <<< 3 = (data.size * 8).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat', UInt64.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_mul_mod]
  simp only [pad, Array.length_toList, ByteArray.size_data, number, implPaddedBytes,
    SHS.Equiv.ByteArray.appendZeros, ByteArray.data_append, ByteArray.data_push,
    Array.toList_append, Array.toList_push, Array.toList_replicate, tag_correct, bits]

private theorem blocks_correct (data : ByteArray) (s : State) :
    implState (compressBlocks ((pad data.data.toList).length / 64) (pad data.data.toList) s) =
    SHS.SHA256.Impl.sha256State data (implState s) := by
  rw [bytes_correct, Array.length_toList, ByteArray.size_data,
      impl_sha256State_eq_refactored, implSha256StateRefactored, implPaddedBlocks_foldl]
  have h := blocks_aux data s 0 ((implPaddedBytes data).size / 64) (Nat.zero_add _)
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at h
  exact h

set_option maxRecDepth 4096 in
private theorem output_correct (s : State) :
    stateToBytes s = (extractDigest (implState s)).toList := by
  have mask (x : UInt32) : (x &&& 0xff).toUInt8 = x.toUInt8 := by
    apply UInt8.toBitVec_inj.mp
    simp only [UInt32.toUInt8_and, UInt8.toBitVec_and, show (0xff : UInt32).toUInt8.toBitVec =
      BitVec.allOnes 8 from rfl, BitVec.and_allOnes]
  unfold extractDigest
  simp only [Vector.toList_ofFn, mask]
  rfl

/-- The Lean SHRINCS reference returns exactly the same bytes as the
FIPS implementation for every byte string within the SHA-256 length bound. -/
theorem hash_bytes (data : ByteArray) (fits : data.size < 2 ^ 61) :
    LeanSVM.Sha256.hash data.data.toList = (SHS.SHA256.Impl.sha256 data).toList := by
  rw [SHS.SHA256.Impl.sha256, ite_eq_right (Nat.not_le.mpr fits)]
  unfold LeanSVM.Sha256.hash
  change stateToBytes (compressBlocks ((pad data.data.toList).length / 64) (pad data.data.toList) initState) =
    (extractDigest (SHS.SHA256.Impl.sha256State data SHS.SHA256.Impl.H256_256)).toList
  rw [output_correct, blocks_correct]
  rfl

open SHS.Equiv.SHA256.Padding.ByteDecoding SHS.Equiv.SHA256.Pipeline

/-- Multi-block agreement, starting at any chaining state. -/
theorem stream_correct (data : ByteArray) (s : State) (fits : data.size < 2 ^ 61) :
    toState (compressBlocks ((pad data.data.toList).length / 64) (pad data.data.toList) s) =
    (SHS.SHA256.parse (SHS.SHA256.pad (bytesToBitMessage data))).foldl
      SHS.SHA256.compress (toState s) := by
  have h := sha256State_correct data fits (implState s)
  rw [← blocks_correct, state_correct, state_correct] at h
  exact h

/-- End-to-end agreement with the bit-oriented FIPS specification. -/
theorem hash_correct (data : ByteArray) (fits : data.size < 2 ^ 61) :
    SHS.Word.fromBits (n := 256)
      ((LeanSVM.Sha256.hash data.data.toList).flatMap SHS.Equiv.Bytes.byteToBits) =
    SHS.SHA256.sha256 (bytesToBitMessage data) (bitLen_lt_of_size_lt data fits) := by
  rw [hash_bytes data fits]
  exact SHS.Equiv.SHA256.sha256_correct data fits

end Passport.Bridge

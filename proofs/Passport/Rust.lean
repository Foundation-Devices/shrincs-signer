-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.RustSource
import Passport.BridgeHash
import Passport.Compression
import Passport.Framing
import Passport.BridgeMessage

/-! Correctness of the extracted scalar SHA-256 functions.
The Python translator checks the restricted Rust syntax and generates the
functions in RustSource. Compression is proved for arbitrary state and block.
The buffered API uses the live prefix of the byte buffer and an unsigned
64-bit byte count. Compression, serialization, and chunk boundaries are all
checked against the same SHRINCS and FIPS SHA-256 models. -/

namespace Passport.Rust
open SHS.Equiv.SHA256.Lift
open SHS.Equiv.SHA256.Foldl.Schedule SHS.Equiv.SHA256.Foldl.Sequential

theorem iv_correct : iv = SHS.SHA256.H0_256 := by rfl

theorem constants_correct : constants = SHS.SHA256.K := by rfl

theorem round_correct (s k w) : round s k w = SHA.scalar s k w := by
  simp only [round, BitVec.rotateRight_def, BitVec.xor_assoc]
  rfl

theorem load_correct (b : Bytes) (i : Fin 16) :
    load b i = (SHS.SHA256.Impl.beU32 b i).toBitVec := by
  simp only [load, SHS.SHA256.Impl.beU32, Nat.mul_comm i.val 4, Nat.add_zero]

theorem bit_order (b : Bytes) (i : Fin 16) :
    load b i = SHS.Word.fromBits (n := 32) (SHS.Equiv.SHA256.ToU32s.fourBytesBits b i) := by
  rw [load_correct, SHS.Equiv.SHA256.ToU32s.beU32_eq_fromBits]

abbrev decode (b : Bytes) := toSpecBlock (SHS.SHA256.Impl.toU32s b)

theorem first (b : Bytes) (w : Words) (i : Fin 16) :
    w.set i.val (load b i) (by omega) = specScheduleStep (decode b) i.val w := by
  rw [specScheduleStep, ite_eq_left i.isLt, SHS.Equiv.VecBridge.set_bang_eq_set _ _ (by omega)]
  rw [bit_order, SHS.Equiv.SHA256.ToU32s.toSpecBlock_toU32s_index]

theorem extend_correct (b : Bytes) (w : Words) (i : Nat) (lo : 16 ≤ i) (hi : i < 64) :
    extend w i lo hi = specScheduleStep (decode b) i w := by
  rw [specScheduleStep, ite_eq_right (Nat.not_lt.mpr lo),
    SHS.Equiv.VecBridge.set_bang_eq_set _ _ hi]
  simp (discharger := omega) only [extend, BitVec.rotateRight_def, BitVec.xor_assoc, getElem!_pos]
  congr 1
  have reverse (a b c d : Word) : a+b+c+d = d+c+b+a := by ac_rfl
  rw [reverse]
  rfl

theorem schedule_correct (b : Bytes) : schedule b = SHS.SHA256.schedule (decode b) := by
  rw [schedule_eq_foldl, Fin.foldl_add (n := 16) (m := 48)]
  simp only [schedule, first, extend_correct b, Fin.val_natAdd, Fin.val_castLE]
  rfl

theorem feed_correct (s t) : feed s t = addH s t := by
  simp [feed, addH, BitVec.add_comm]

theorem compress_correct (s : State) (b : Bytes) :
    compress s b = SHS.SHA256.compress s (decode b) := by
  have init : initVars s = s := by
    ext i hi
    simp [initVars]
  rw [spec_compress_eq_seq, specCompressSeq, init]
  simp (discharger := omega) only [compress, feed_correct, schedule_correct, constants_correct,
    specRoundStep, round_correct, getElem!_pos]
  rfl

theorem block_bytes (xs : List UInt8) (fit : 64 ≤ xs.length) :
    (block xs).toList = xs.take 64 := by
  refine List.ext_getElem (by simp [List.length_take_of_le fit]) ?_
  intro j hj _
  have h : j < 64 := by simpa using hj
  simp [block, List.getElem?_eq_getElem (by omega : j < xs.length)]

private theorem block_append (xs ys : List UInt8) (h : 64 ≤ xs.length) :
    block (xs ++ ys) = block xs := by
  rw [← Vector.toList_inj, block_bytes _ (by simp; omega),
    List.take_append_of_le_length h, block_bytes _ h]

private theorem run_append (s xs ys n k) (h : n*64 ≤ xs.length) :
    run s (xs ++ ys) (n+k) = run (run s xs n) (xs.drop (n*64) ++ ys) k := by
  induction n generalizing s xs with
  | zero => simp only [Nat.zero_add, Nat.zero_mul, List.drop_zero, run]
  | succ n ih =>
    rw [Nat.succ_add, run, run, block_append xs ys (by omega),
      List.drop_append_of_le_length (by omega : 64 ≤ xs.length),
      ih _ _ (by rw [List.length_drop]; omega), List.drop_drop,
      show 64+n*64 = (n+1)*64 by omega]

/-- Canonical representation after consuming all available full blocks. -/
def chunks (s : State) (xs : List UInt8) (n : UInt64) : Context :=
  ⟨run s xs (xs.length / 64), xs.drop (xs.length / 64 * 64), n⟩

private theorem chunks_len (s xs n) : (chunks s xs n).buf.length < 64 := by
  simp only [chunks, List.length_drop]
  omega

private theorem empty_finish (s xs n) :
    finishUpdate s [] xs n = chunks s xs n := by
  dsimp only [finishUpdate, chunks]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
  · rfl

private theorem chunks_append (s xs ys n) :
    chunks s (xs ++ ys) n =
      chunks (run s xs (xs.length/64)) (xs.drop (xs.length/64*64) ++ ys) n := by
  have h : xs.length/64*64 ≤ xs.length := by omega
  have count : (xs ++ ys).length/64 =
      xs.length/64 + (xs.drop (xs.length/64*64) ++ ys).length/64 := by
    simp only [List.length_append, List.length_drop]
    omega
  unfold chunks
  rw [count, run_append _ _ _ _ _ h, Nat.add_mul, ← List.drop_drop,
    List.drop_append_of_le_length h]

/-- A partial first block is either retained or compressed exactly once.
Subsequent full blocks leave fewer than 64 live bytes. -/
theorem update_correct (ctx : Context) (xs : List UInt8) (h : ctx.buf.length < 64) :
    update ctx xs = chunks ctx.state (ctx.buf ++ xs) (ctx.total + xs.length.toUInt64) := by
  dsimp only [update]
  by_cases empty : ctx.buf.length = 0
  · rw [ite_eq_right (by omega), List.eq_nil_of_length_eq_zero empty, List.nil_append, empty_finish]
  rw [ite_eq_left (by omega)]
  by_cases fits : ctx.buf.length+xs.length < 64
  · rw [Nat.min_eq_right (by omega : xs.length ≤ 64-ctx.buf.length), List.take_of_length_le
      (Nat.le_refl _), List.drop_eq_nil_of_le (Nat.le_refl _),
      ite_eq_right (show (ctx.buf ++ xs).length ≠ 64 by rw [List.length_append]; omega)]
    unfold chunks
    rw [show (ctx.buf ++ xs).length/64 = 0 by rw [List.length_append]; omega]
    rfl
  · let n := 64 - ctx.buf.length
    let b := ctx.buf ++ xs.take n
    let rest := xs.drop n
    have full : b.length = 64 := by
      simp only [b, n, List.length_append, List.length_take]
      omega
    have split : ctx.buf ++ xs = b ++ rest := by simp [b, rest, List.append_assoc]
    rw [Nat.min_eq_left (by omega : 64-ctx.buf.length ≤ xs.length),
      ite_eq_left full, empty_finish, split, chunks_append]
    simp only [full, show 64 / 64 = 1 by decide, run, List.drop_eq_nil_of_le
      (by omega : b.length ≤ 1*64), List.nil_append]
    rfl

theorem updates (s xs n ys) :
    update (chunks s xs n) ys = chunks s (xs ++ ys) (n + ys.length.toUInt64) := by
  rw [update_correct _ _ (chunks_len ..), chunks_append s xs ys]
  rfl

def context (xs : List UInt8) := chunks iv xs xs.length.toUInt64

theorem update_context (xs ys) : update (context xs) ys = context (xs ++ ys) := by
  rw [context, updates, context, List.length_append]
  simp only [Nat.toUInt64, UInt64.ofNat_add]

theorem from_new (xs) : update new xs = context xs := by
  exact update_context [] xs

private def trailer (used : Nat) (total : UInt64) : List UInt8 :=
  let zeros := if used + 1 ≤ 56 then 56-(used+1) else 120-(used+1)
  [128] ++ List.replicate zeros 0 ++ be64 (total*8)

private theorem one_block (s xs n) (h : xs.length = 64) :
    (chunks s xs n).state = compress s (block xs) := by
  dsimp only [chunks]
  rw [h, show 64 / 64 = 1 by decide, run, run]

/-- Both finalization branches, including the 63-byte case where the
delimiter exactly fills the first block and the next starts with zeros. -/
private theorem finalize_correct (ctx : Context) (valid : ctx.buf.length < 64) :
    finalize ctx =
      output (chunks ctx.state (ctx.buf ++ trailer ctx.buf.length ctx.total) ctx.total).state := by
  let mark := ctx.buf ++ [128]
  have mark_len : mark.length = ctx.buf.length + 1 := by simp [mark]
  have bits : (be64 (ctx.total*8)).length = 8 := rfl
  have layout (n : Nat) :
      ctx.buf ++ ([128] ++ List.replicate n 0 ++ be64 (ctx.total*8)) =
        mark ++ List.replicate n 0 ++ be64 (ctx.total*8) := by simp [mark]
  dsimp only [finalize, trailer]
  by_cases h : mark.length > 56
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ctx.buf.length+1 ≤ 56), layout,
      ← mark_len, show 120-mark.length = 64-mark.length + 56 by omega,
      ← List.replicate_append_replicate, ← List.append_assoc mark,
      List.append_assoc (mark ++ _), chunks_append]
    have full : (mark ++ List.replicate (64-mark.length) (0:UInt8)).length = 64 := by
      simp only [List.length_append, List.length_replicate]
      omega
    rw [full, show 64 / 64 = 1 by decide, run, run, List.drop_eq_nil_of_le
      (show (mark ++ List.replicate (64-mark.length) (0:UInt8)).length ≤ 1*64 by omega),
      List.nil_append, one_block _ _ _ (by rw [List.length_append, bits, List.length_replicate])]
  · rw [ite_eq_right h, ite_eq_left (by omega : ctx.buf.length+1 ≤ 56), layout, ← mark_len]
    rw [one_block _ _ _ (by simp only [List.length_append, bits, List.length_replicate]; omega)]

private theorem pad_eq (xs : List UInt8) :
    LeanSVM.Sha256.pad xs = xs ++ trailer (context xs).buf.length xs.length.toUInt64 := by
  have rem : (context xs).buf.length = xs.length % 64 := by
    rw [context, chunks, List.length_drop, Nat.mod_eq_sub_div_mul]
  have count :
      (if (xs.length+1)%64 ≤ 56 then 56-(xs.length+1)%64 else 120-(xs.length+1)%64) =
      (if xs.length%64+1 ≤ 56 then 56-(xs.length%64+1) else 120-(xs.length%64+1)) := by
    split <;> split <;> omega
  simp only [LeanSVM.Sha256.pad, trailer, List.append_assoc, rem, count, Nat.toUInt64,
    UInt64.ofNat_mul]
  rfl

/-- Each full 64-byte iteration agrees with the reference compressor and
consumes the same bytes from the front of the input slice. -/
theorem run_correct (s xs n) (h : n*64 ≤ xs.length) :
    run (Bridge.toState s) xs n = Bridge.toState (LeanSVM.Sha256.compressBlocks n xs s) := by
  induction n generalizing s xs with
  | zero => rfl
  | succ n ih =>
    have eq := Bridge.parse_block (block xs) (xs.drop 64)
    rw [block_bytes _ (by omega), List.take_append_drop] at eq
    rw [run, compress_correct, decode, ← Bridge.compress_correct,
      ih _ _ (by rw [List.length_drop]; omega), LeanSVM.Sha256.compressBlocks, eq]

theorem output_correct (s) : output (Bridge.toState s) = LeanSVM.Sha256.stateToBytes s := by
  rfl

theorem final_bytes (xs : List UInt8) :
    finalize (context xs) = LeanSVM.Sha256.hash xs := by
  have step : (chunks iv (LeanSVM.Sha256.pad xs) xs.length.toUInt64).state =
      (chunks (context xs).state ((context xs).buf ++
        trailer (context xs).buf.length (context xs).total) (context xs).total).state := by
    rw [pad_eq, chunks_append]
    rfl
  rw [finalize_correct (context xs) (chunks_len ..), ← step]
  dsimp only [chunks]
  rw [show iv = Bridge.toState LeanSVM.Sha256.initState by rfl, run_correct _ _ _ (by omega),
    output_correct]
  rfl

/-- The byte-level equality uses modulo arithmetic for the length field.
For inputs in the FIPS domain neither the counter nor the product wraps. -/
theorem length_fits (xs : List UInt8) (fits : xs.length < 2^61) :
    (context xs).total.toNat = xs.length ∧
      ((context xs).total * 8).toNat = xs.length*8 := by
  simp [context, chunks]
  omega

/-- The addition in update remains in range at every legal prefix. -/
theorem update_fits (xs ys : List UInt8) (fits : (xs ++ ys).length < 2^61) :
    (context xs).total.toNat + ys.length < 2^64 ∧
    (update (context xs) ys).total.toNat = (context xs).total.toNat + ys.length := by
  rw [update_context, (length_fits (xs ++ ys) fits).1]
  rw [List.length_append] at fits
  rw [(length_fits xs (by omega)).1, List.length_append]
  omega

theorem hash_bytes (xs : List UInt8) : hash xs = LeanSVM.Sha256.hash xs := by
  rw [hash, from_new, final_bytes]

theorem segments (parts : List (List UInt8)) :
    parts.foldl update new = context parts.flatten := by
  suffices ∀ xs, parts.foldl update (context xs) = context (xs ++ parts.flatten) from this []
  induction parts with
  | nil => simp
  | cons x parts ih =>
    intro xs
    rw [List.foldl_cons, update_context, ih, List.flatten_cons, List.append_assoc]

theorem finalize16_correct (parts : List (List UInt8)) :
    finalize16 (parts.foldl update new) = (LeanSVM.Sha256.hash parts.flatten).take 16 := by
  rw [finalize16, segments, final_bytes]

theorem resume (pre xs : List UInt8) (aligned : pre.length % 64 = 0) :
    update (fromMidstate (context pre).state pre.length.toUInt64) xs = context (pre ++ xs) := by
  have empty : (context pre).buf = [] := by
    dsimp only [context, chunks]
    exact List.drop_eq_nil_of_le (by omega)
  rw [← update_context]
  have eq : fromMidstate (context pre).state pre.length.toUInt64 = context pre := by
    unfold fromMidstate
    rw [← empty]
    rfl
  rw [eq]

open SHS.Equiv.SHA256.Padding.ByteDecoding SHS.Equiv.SHA256.Pipeline

/-- For every byte string in the FIPS domain, the scalar Rust model gives
the 256 bits specified by FIPS 180-4, including padding and serialization. -/
theorem hash_correct (data : ByteArray) (fits : data.size < 2^61) :
    SHS.Word.fromBits (n := 256) ((hash data.data.toList).flatMap SHS.Equiv.Bytes.byteToBits) =
      SHS.SHA256.sha256 (bytesToBitMessage data) (bitLen_lt_of_size_lt data fits) := by
  rw [hash_bytes, Bridge.hash_correct data fits]

theorem midstate (seed : Shrincs.Node) :
    seedState seed.val = Bridge.toState (Shrincs.Cost.seedMidstate seed) := by
  exact run_correct LeanSVM.Sha256.initState (Shrincs.paddedSeed seed) 1
    (by rw [Shrincs.Cost.padded_length]; decide)

/-- A single compression after the midstate consumes a 64-byte final block. -/
private theorem tail_correct (seed : Shrincs.Node) (tail : List UInt8) (h : tail.length ≤ 55) :
    output (compress (seedState seed.val) (block (Packing.tailBlock tail))) =
      LeanSVM.Sha256.hash (Shrincs.paddedSeed seed ++ tail) := by
  have len : (Packing.tailBlock tail).length = 64 := by
    simp only [Packing.tailBlock, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, show ∀ x, (LeanSVM.Sha256.u64ToBeBytes x).length = 8 from fun _ => rfl]
    omega
  have step := run_correct (Shrincs.Cost.seedMidstate seed) (Packing.tailBlock tail) 1 (by omega)
  simp only [run, LeanSVM.Sha256.compressBlocks] at step
  rw [midstate, step, output_correct, Packing.short_hash _ _ h]

theorem short_correct {n : Nat} (seed : Shrincs.Node) (addr : Shrincs.SizedBytes 22)
    (payload : Shrincs.SizedBytes n) (fit : n ≤ 33) :
    hashAdrsShort (seedState seed.val) addr.val payload.val =
      Framing.hashAdrsShort seed addr payload fit := by
  rw [Framing.hash_adrs_short, List.append_assoc,
    ← tail_correct seed (addr.val ++ payload.val)
      (by rw [List.length_append, addr.property, payload.property]; omega)]
  simp only [Packing.tailBlock, hashAdrsShort, List.length_append, addr.property,
    Nat.toUInt64, UInt64.ofNat_mul]
  rfl

theorem slice_correct (seed : Shrincs.Node) (addr : Shrincs.SizedBytes 22) (payload : List UInt8) :
    hashAdrsSlice (seedState seed.val) addr.val payload =
      Framing.hashAdrsSlice seed addr payload := by
  have len := Shrincs.Cost.padded_length seed
  have state : seedState seed.val = (context (Shrincs.paddedSeed seed)).state := by
    dsimp only [context, chunks]
    rw [len, show 64 / 64 = 1 by decide, run, run]
    rfl
  have resume' := resume (Shrincs.paddedSeed seed) addr.val (by omega)
  rw [len, show (64:Nat).toUInt64 = 64 by rfl] at resume'
  rw [Framing.hash_adrs_slice, hashAdrsSlice, state, resume', update_context, finalize16, final_bytes]

theorem grind_correct (seed : Shrincs.Node) (p : Shrincs.Position)
    (d : Shrincs.Digest) (c : UInt16) :
    hashGrind (seedState seed.val) (Framing.grindPrefix p) d.val c =
      Framing.hashGrind seed p d c := by
  let tail := Framing.grindPrefix p ++ d.val ++ List.replicate 8 (0:UInt8) ++
    [(c >>> 8).toUInt8, c.toUInt8]
  have len : tail.length = 52 := by
    simp [tail, Framing.grindPrefix, LeanSVM.Sha256.u64ToBeBytes, d.property]
  have frame : Shrincs.grindInput seed p d c = Shrincs.paddedSeed seed ++ tail := by
    simp only [Shrincs.grindInput, tail, Framing.grind_prefix, List.append_assoc]
  rw [Framing.hash_grind]
  change _ = (LeanSVM.Sha256.hash (Shrincs.grindInput seed p d c)).take 16
  rw [frame, ← tail_correct _ _ (by omega), Packing.tailBlock, len]
  simp only [tail, hashGrind, List.append_assoc]
  rfl

private theorem key_pad (x k) : keyPad x k = Message.keyed x k := by
  simp only [keyPad, Message.keyed, UInt8.xor_comm x]

/-- HMAC preserves part boundaries at the API but commits to the exact
concatenation of the parts in its inner SHA-256 input. -/
theorem hmac_correct (key : List UInt8) (parts : List (List UInt8)) (hk : key.length ≤ 64)
    (fit : 64 + parts.flatten.length < 2^61) :
    hmac key parts = (Message.hmac key parts.flatten).val := by
  have inner := segments (keyPad 0x36 key :: parts)
  rw [List.foldl_cons, List.flatten_cons] at inner
  rw [hmac, inner, final_bytes, from_new, update_context, final_bytes, key_pad, key_pad,
    Message.hmac_correct _ _ hk fit]
  rfl

end Passport.Rust

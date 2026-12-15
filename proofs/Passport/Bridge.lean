-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import ThirdParty.LeanSVM.Sha256
import Passport.Schedule

/-! Connect the SHA-256 inside the SHRINCS proofs to the FIPS 180-4 transcription.
The reference keeps an expanding reversed list. The FIPS model builds a schedule
by writing a vector from left to right. We relate their prefixes at every step. -/

namespace Passport.Bridge

open LeanSVM.Sha256
open SHS.Equiv.SHA256.Foldl.Sequential
open SHS.Equiv.SHA256.Functions SHS.Equiv.SHA256.Lift

private abbrev Block := Vector (BitVec 32) 16
private abbrev Words := Vector (BitVec 32) 64

/-- Word order is unchanged. Only the representation changes. -/
def toState (s : State) : SpecVars :=
  #v[s.h0.toBitVec, s.h1.toBitVec, s.h2.toBitVec, s.h3.toBitVec,
     s.h4.toBitVec, s.h5.toBitVec, s.h6.toBitVec, s.h7.toBitVec]

/-- The value read from the fully expanded FIPS vector. -/
theorem schedule_at (b : Block) (n : Nat) (hn : n < 64) :
    let w := SHS.SHA256.schedule b
    w[n]! = if n < 16 then b[n]! else
      SHS.SHA256.smallSigma1 w[n-2]! + w[n-7]! +
      SHS.SHA256.smallSigma0 w[n-15]! + w[n-16]! := by
  dsimp only
  by_cases h : n < 16
  · rw [ite_eq_left h]
    exact SHA.initial b n h
  · rw [ite_eq_right h]
    exact SHA.expansion b n (Nat.le_of_not_gt h) hn

private def words (w : Words) : List UInt32 := w.toList.map UInt32.ofBitVec

@[simp] private theorem words_length (w : Words) : (words w).length = 64 := by simp [words]

private theorem word_at (w : Words) (i : Nat) (h : i < 64) :
    ((words w)[i]'(by simpa using h)).toBitVec = w[i]! := by
  rw [getElem!_pos w i h]
  simp [words]

private theorem nth_correct (ws : List UInt32) (i : Nat) (h : i < ws.length) :
    nthU32 ws i = ws[i] := by
  induction ws generalizing i with
  | nil => simp at h
  | cons a ws ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

private theorem lookback (w : Words) (n j : Nat) (hn : n ≤ 64) (hj : j < n) :
    (nthU32 ((words w).take n).reverse j).toBitVec = w[n-(j+1)]! := by
  have len : ((words w).take n).length = n := List.length_take_of_le (by simpa using hn)
  rw [nth_correct _ j (by simpa [len] using hj), List.getElem_reverse, List.getElem_take,
      word_at w _ (by omega)]
  rw [len, show n-1-j = n-(j+1) by omega]

private theorem sum_correct (w16 w15 w7 w2 : UInt32) :
    (w16 + (rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)) + w7 +
     (rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10))).toBitVec =
    SHS.SHA256.smallSigma1 w2.toBitVec + w7.toBitVec +
    SHS.SHA256.smallSigma0 w15.toBitVec + w16.toBitVec := by
  rw [smallSigma1_toBitVec, smallSigma0_toBitVec]
  simp only [UInt32.toBitVec_add]
  have rev (a b c d : BitVec 32) : a + b + c + d = d + c + b + a := by ac_rfl
  exact rev _ _ _ _

private theorem extend_correct (b : Block) (k n : Nat) (h : k+n = 64) (low : 16 ≤ n) :
    let ws := words (SHS.SHA256.schedule b)
    extend48 k (ws.take n).reverse = ws := by
  induction k generalizing n with
  | zero =>
    have ne : n = 64 := by omega
    simp [ne, extend48, List.take_of_length_le]
  | succ k ih =>
    let w := SHS.SHA256.schedule b
    let ws := words w
    have hn : n < 64 := by omega
    have len : n < ws.length := by simpa [ws] using hn
    change extend48 (k+1) (ws.take n).reverse = ws
    rw [extend48]
    refine Eq.trans ?_ (ih (n+1) (by omega) (by omega))
    change _ = extend48 k (ws.take (n+1)).reverse
    rw [List.take_succ_eq_append_getElem len, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    congr 2
    apply UInt32.toBitVec_inj.mp
    dsimp only [ws, w]
    rw [word_at _ _ hn, schedule_at b n hn, ite_eq_right (show ¬n < 16 by omega)]
    rw [← lookback _ n 1 (by omega) (by omega), ← lookback _ n 6 (by omega) (by omega),
        ← lookback _ n 14 (by omega) (by omega), ← lookback _ n 15 (by omega) (by omega)]
    exact sum_correct _ _ _ _

private theorem schedule_correct (b : Vector UInt32 16) :
    extend48 48 b.toList.reverse = words (SHS.SHA256.schedule (toSpecBlock b)) := by
  let w := SHS.SHA256.schedule (toSpecBlock b)
  have h : ((words w).take 16) = b.toList := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    have hi16 : i < 16 := by simpa using hj
    rw [List.getElem_take, Vector.getElem_toList]
    apply UInt32.toBitVec_inj.mp
    rw [word_at _ _ (by omega)]
    dsimp only [w]
    rw [schedule_at _ _ (by omega), ite_eq_left hi16, getElem!_pos _ i hi16]
    simp [toSpecBlock]
  have eq := extend_correct (toSpecBlock b) 48 16 rfl (by decide)
  dsimp only at eq
  rwa [show (words (SHS.SHA256.schedule (toSpecBlock b))).take 16 = b.toList from h] at eq

private def readWords (w : Words) (i n : Nat) : List UInt32 :=
  (List.range' i n).map fun j => UInt32.ofBitVec w[j]!

private theorem read_all (w : Words) : readWords w 0 64 = words w := by
  refine List.ext_getElem (by simp [readWords]) ?_
  intro i hi hj
  have hi64 : i < 64 := by simpa using hj
  apply UInt32.toBitVec_inj.mp
  rw [word_at _ _ hi64]
  simp only [readWords, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add]

private theorem read_K : readWords SHS.SHA256.K 0 64 = K := by
  rw [read_all]
  rfl

private def round (s : State) (ki wi : UInt32) : State :=
  let s1 := rotr32 s.h4 6 ^^^ rotr32 s.h4 11 ^^^ rotr32 s.h4 25
  let ch := (s.h4 &&& s.h5) ^^^ ((~~~s.h4) &&& s.h6)
  let t1 := s.h7 + s1 + ch + ki + wi
  let s0 := rotr32 s.h0 2 ^^^ rotr32 s.h0 13 ^^^ rotr32 s.h0 22
  let maj := (s.h0 &&& s.h1) ^^^ (s.h0 &&& s.h2) ^^^ (s.h1 &&& s.h2)
  ⟨t1 + (s0 + maj), s.h0, s.h1, s.h2, s.h3 + t1, s.h4, s.h5, s.h6⟩

private theorem one_round (s : State) (w : Words) (i : Nat) :
    toState (round s (.ofBitVec SHS.SHA256.K[i]!) (.ofBitVec w[i]!)) =
      specRoundStep w i (toState s) := by
  unfold specRoundStep round toState
  rw [show rotr32 = SHS.SHA256.Impl.UInt32.rotr by rfl]
  simp only [UInt32.toBitVec_add, ← bigSigma1_toBitVec, ← bigSigma0_toBitVec,
    ← Ch_toBitVec, ← Maj_toBitVec]
  rfl

private def rounds (st base : State) (ks ws : List UInt32) : State :=
  runRounds base ks ws st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

private theorem run_correct (w : Words) (base st : State) (i n : Nat) :
    toState (rounds st base (readWords SHS.SHA256.K i n) (readWords w i n)) =
    addH (toState base) (Fin.foldl n (fun s j => specRoundStep w (i+j.val) s) (toState st)) := by
  induction n generalizing st i with
  | zero =>
    simp only [readWords, List.range'_zero, List.map_nil, rounds, runRounds, Fin.foldl_zero]
    unfold addH toState
    simp only [UInt32.toBitVec_add]
    simp only [BitVec.add_comm base.h0.toBitVec st.h0.toBitVec,
        BitVec.add_comm base.h1.toBitVec st.h1.toBitVec,
        BitVec.add_comm base.h2.toBitVec st.h2.toBitVec,
        BitVec.add_comm base.h3.toBitVec st.h3.toBitVec,
        BitVec.add_comm base.h4.toBitVec st.h4.toBitVec,
        BitVec.add_comm base.h5.toBitVec st.h5.toBitVec,
        BitVec.add_comm base.h6.toBitVec st.h6.toBitVec,
        BitVec.add_comm base.h7.toBitVec st.h7.toBitVec]
    rfl
  | succ n ih =>
    let next := round st (.ofBitVec SHS.SHA256.K[i]!) (.ofBitVec w[i]!)
    simp only [readWords, List.range'_succ, List.map_cons, rounds, runRounds]
    change toState (rounds next base (readWords SHS.SHA256.K (i+1) n) (readWords w (i+1) n)) = _
    rw [ih, Fin.foldl_succ (n:=n)]
    simp only [next, one_round, Fin.val_succ, Fin.val_zero, Nat.add_zero,
      show ∀ j : Nat, i + 1 + j = i + (j + 1) from fun j => by omega]

/-- Arbitrary input state and arbitrary block, including intermediate chaining states. -/
theorem compress_correct (s : State) (b : Vector UInt32 16) :
    toState (compressBlock s b.toList.reverse) =
      SHS.SHA256.compress (toState s) (toSpecBlock b) := by
  rw [spec_compress_eq_seq, specCompressSeq, compressBlock]
  rw [schedule_correct]
  have h := run_correct (SHS.SHA256.schedule (toSpecBlock b)) s s 0 64
  rw [read_K, read_all] at h
  have init : initVars (toState s) = toState s := by
    ext i hi
    simp [initVars]
  rw [init]
  simp only [Nat.zero_add] at h
  exact h

end Passport.Bridge

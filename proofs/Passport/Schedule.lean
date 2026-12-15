-- SPDX-License-Identifier: MIT
import equiv.SHA256.Main

/-! Rolling schedule for the SHA-256 modes in src/sha256x4.S.
A ring is observed only at offsets modulo 16. Its five omitted stores
are modeled by *arbitrary* words supplied by the caller. -/
namespace Passport.SHA
open SHS.SHA256
open SHS.Equiv.SHA256.Foldl.Schedule
open SHS.Equiv.SHA256.Foldl.Fused

abbrev W := BitVec 32
abbrev InputBlock := Vector W 16
abbrev State := Vector W 8
abbrev Ring := Nat → W

private def atRound (m : InputBlock) (n : Nat) :=
  Fin.foldl n (fun a i => specScheduleStep m i.val a) (Vector.replicate 64 default)

private theorem at_succ (m : InputBlock) (n : Nat) :
    atRound m (n+1) = specScheduleStep m n (atRound m n) := by
  simp only [atRound, Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]

/-- A later schedule update cannot change a word already consumed. -/
private theorem stable (m : InputBlock) (t n : Nat) (lo : t < n) (hi : n ≤ 64) :
    (atRound m n)[t]! = (schedule m)[t]! := by
  rw [schedule_eq_foldl]
  change _ = (atRound m 64)[t]!
  suffices ∀ u, n ≤ u → (atRound m n)[t]! = (atRound m u)[t]! from this 64 hi
  intro u hu
  induction u with
  | zero => omega
  | succ k ih =>
    by_cases eq : n = k+1
    · rw [eq]
    · rw [at_succ, getElem!_specScheduleStep_lt _ _ _ _ (by omega), ih (by omega)]

def word (m : InputBlock) (t : Nat) := (schedule m)[t]!

theorem initial (m : InputBlock) (i : Nat) (hi : i < 16) : word m i = m[i]! := by
  have h : i < 64 := by omega
  unfold word
  rw [← stable m i (i+1) (by omega) (by omega), at_succ, specScheduleStep, ite_eq_left hi,
    getElem!_pos _ i h, Vector.getElem_set!_self]

theorem expansion (m : InputBlock) (i : Nat) (lo : 16 ≤ i) (hi : i < 64) :
    word m i = smallSigma1 (word m (i-2)) + word m (i-7) +
      smallSigma0 (word m (i-15)) + word m (i-16) := by
  unfold word
  rw [← stable m i (i+1) (by omega) (by omega), at_succ, specScheduleStep, ite_eq_right (by omega),
    getElem!_pos _ i hi, Vector.getElem_set!_self]
  rw [stable m (i-2) i (by omega) (by omega), stable m (i-7) i (by omega) (by omega),
      stable m (i-15) i (by omega) (by omega), stable m (i-16) i (by omega) (by omega)]

/-- Exactly the padding constraints used by the fixed expansion.
Other message words, the public seed and the initial state are unrestricted. -/
structure Fixed (m : InputBlock) : Prop where
  zeros : ∀ i, 10 ≤ i → i ≤ 14 → m[i]! = 0
  length : m[15]! = 816

/-- Four public terms in AddressPrefix::new, per lane. -/
def term17 (m : InputBlock) := m[1]! + smallSigma0 m[2]! + smallSigma1 816

def slot (m : InputBlock) (old : Ring) (k : Nat) (x : W) : W :=
  if k = 0 then x + smallSigma0 m[1]!
  else if k = 1 then term17 m
  else if k = 2 then x + smallSigma0 m[3]!
  else if k = 3 then x + smallSigma1 (term17 m)
  else if 10 ≤ k ∧ k ≤ 14 then old k
  else x

def expand (i : Nat) (x y z w : W) : W :=
  let a := if i < 26 ∨ i > 30 then x else 0
  let b := if (19 ≤ i ∧ i < 25) ∨ i > 29 then smallSigma0 y else 0
  let c := if i = 16 ∨ i > 21 then z else 0
  let d := if i = 18 ∨ i ≥ 20 then smallSigma1 w else 0
  a + c + b + d


theorem fixed17 {m : InputBlock} (hm : Fixed m) : word m 17 = term17 m := by
  rw [expansion m 17 (by decide) (by decide)]
  simp only [initial m _ (by decide : 15 < 16), initial m _ (by decide : 10 < 16),
    initial m _ (by decide : 2 < 16), initial m _ (by decide : 1 < 16), hm.length,
    hm.zeros 10 (by decide) (by decide), term17]
  ac_rfl

/- Round indices 16..31 are assembled individually. Past them the full
formula is used. The equality quantifies over even the unused ring slots. -/
set_option maxHeartbeats 1800000 in
theorem fixed_expand (m : InputBlock) (hm : Fixed m) (old : Ring)
    (i : Nat) (lo : 16 ≤ i) (hi : i < 64) :
    let r := fun k => slot m old k (word m k)
    expand i (r (i-16)) (r (i-15)) (r (i-7)) (r (i-2)) = word m i := by
  rw [expansion m i lo hi]
  by_cases late : 32 ≤ i
  · simp (discharger := omega) only [expand, slot, ite_eq_left, ite_eq_right]
    ac_rfl
  have e : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  have zl (i : Nat) (hi : i < 16) (l : 10 ≤ i) (u : i ≤ 14) : m[i] = 0 := by simpa [hi] using hm.zeros i l u
  have len : m[15] = 816 := by simpa using hm.length
  rcases e with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
    simp (discharger := decide)
      [expand, slot, initial, zl, len, fixed17 hm, term17] <;> ac_rfl

def encoded (fixed : Bool) (m : InputBlock) (old : Ring) (k : Nat) (x : W) :=
  if fixed then slot m old k x else x

def expandAt (fixed : Bool) (i : Nat) (r : Ring) : W :=
  -- All generic blocks and all later passes use the unabridged formula.
  expand (if fixed then i else 32)
    (r ((i-16)%16)) (r ((i-15)%16)) (r ((i-7)%16)) (r ((i-2)%16))

def ring (fixed : Bool) (m : InputBlock) (old : Ring) : Nat → Ring
  | 0 => fun k => encoded fixed m old k m[k]!
  | n+1 =>
    let r := ring fixed m old n
    fun k => if k = n%16 then expandAt fixed (16+n) r else r k

/-- Invariant before step 16+n. Entries for original words are allowed
to carry precomputed summands or untouched memory until overwritten. -/
def Live (fixed : Bool) (m : InputBlock) (old : Ring) (n : Nat) : Prop :=
  ∀ k, n ≤ k → k < n+16 →
    ring fixed m old n (k%16) = encoded fixed m old k (word m k)

theorem next_word {m : InputBlock} {fixed : Bool} {old : Ring} {n : Nat}
    (padding : fixed = true → Fixed m) (hn : n < 48) (live : Live fixed m old n) :
    expandAt fixed (16+n) (ring fixed m old n) = word m (16+n) := by
  unfold expandAt
  rw [live _ (by omega) (by omega), live _ (by omega) (by omega),
      live _ (by omega) (by omega), live _ (by omega) (by omega)]
  cases fixed with
  | true => exact fixed_expand m (padding rfl) old (16+n) (by omega) (by omega)
  | false =>
    rw [expansion m (16+n) (by omega) (by omega)]
    simp [encoded, expand]
    ac_rfl

theorem live_ring (fixed : Bool) (m : InputBlock) (old : Ring)
    (padding : fixed = true → Fixed m) (n : Nat) (hn : n ≤ 48) :
    Live fixed m old n := by
  induction n with
  | zero =>
    intro k _ hk
    rw [Nat.mod_eq_of_lt hk, initial m k hk]
    rfl
  | succ n ih =>
    have live := ih (by omega)
    intro k h lo
    rw [ring]
    by_cases last : k = 16+n
    · subst k
      have he : (16+n)%16 = n%16 := by omega
      simp only [he, ite_true, next_word padding (by omega) live]
      unfold encoded
      split
      · simp (discharger := omega) only [slot, ite_eq_right]
      · rfl
    · have he : k%16 ≠ n%16 := by omega
      simp only [ite_eq_right he]
      exact live k (by omega) (by omega)

/-- After step 31 no initial slot or public partial term survives. -/
theorem converged {m : InputBlock} (hm : Fixed m) (old : Ring) (k : Nat) (hk : k < 16) :
    ring true m old 16 k = word m (16+k) := by
  have h := live_ring true m old (fun _ => hm) 16 (by decide) (16+k) (by omega) (by omega)
  rw [show (16+k)%16 = k by omega] at h
  simpa (discharger := omega) only [encoded, ite_true, slot, ite_eq_right] using h

def inputWord (fixed : Bool) (m : InputBlock) (old : Ring) (i : Nat) : W :=
  if i < 16 then
    if fixed = true ∧ 10 ≤ i ∧ i ≤ 14 then 0
    else if fixed = true ∧ i = 15 then 816 else m[i]!
  else expandAt fixed i (ring fixed m old (i-16))

theorem schedule_correct (fixed : Bool) (m : InputBlock) (old : Ring)
    (padding : fixed = true → Fixed m) (i : Nat) (hi : i < 64) :
    inputWord fixed m old i = word m i := by
  unfold inputWord
  split
  next h =>
    rw [initial m i h]
    split
    next h => exact ((padding h.1).zeros _ h.2.1 h.2.2).symm
    next =>
      split
      next h => rw [h.2, (padding h.1).length]
      next => rfl
  next h =>
    have hw := next_word padding (by omega) (live_ring fixed m old padding (i-16) (by omega))
    rwa [show 16+(i-16) = i by omega] at hw

end Passport.SHA

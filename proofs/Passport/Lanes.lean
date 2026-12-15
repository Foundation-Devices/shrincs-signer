-- SPDX-License-Identifier: MIT
import Passport.Thumb

/-! Transposed vector execution of src/neon.rs::compress_vectors.
A register has four independent 32-bit lanes. The schedule is updated in
eight-round groups, and a prefix may supply the first five rounds. -/
namespace Passport.Lanes
open SHA SHS.SHA256 SHS.Equiv.SHA256.Foldl.Sequential

abbrev Batch (α : Type) := Fin 4 → α
abbrev Q := Batch W
abbrev Regs := Vector Q 8

def pack (v : Batch State) : Regs := Vector.ofFn fun j i => (v i)[j]
def lane (q : Regs) (i : Fin 4) : State :=
  #v[q[0] i, q[1] i, q[2] i, q[3] i, q[4] i, q[5] i, q[6] i, q[7] i]

theorem transpose (v : Batch State) (i) : lane (pack v) i = v i := by
  ext j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [lane, pack]

def step (s : Regs) (k : W) (w : Q) : Regs :=
  let u := fun i => (s[7] i + bigSigma1 (s[4] i) + select (s[4] i) (s[5] i) (s[6] i)) + (k + w i)
  let v := fun i => bigSigma0 (s[0] i) + select (s[0] i ^^^ s[1] i) (s[2] i) (s[0] i)
  #v[fun i => u i + v i, s[0], s[1], s[2], fun i => s[3] i + u i, s[4], s[5], s[6]]

theorem step_correct (s k w i) : lane (step s k w) i = scalar (lane s i) k (w i) := by
  simp [step, lane, scalar, majority, choice (s[4] i) (s[5] i) (s[6] i), BitVec.add_assoc]

/-- The base is a multiple of eight. The next eight stores cannot cross the end. -/
def index (n : Nat) := ((8 * (n / 8)) &&& 15) + n%8

private theorem mask (x : Nat) : (x &&& 15) = x%16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4

theorem index_correct (n : Nat) : index n = n%16 := by
  rw [index, mask]
  omega

def next (r : Nat → Q) (n : Nat) : Q :=
  let j := index n
  fun i =>
    (r j i + smallSigma0 (r ((j+1) &&& 15) i)) +
    (r ((j+9) &&& 15) i + smallSigma1 (r ((j+14) &&& 15) i))

theorem next_correct (r n i) :
    next r n i = expandAt false (16+n) (fun j => r j i) := by
  simp only [next, index_correct, mask, expandAt, Bool.false_eq_true, ↓reduceIte,
    show 16+n-16 = n by omega, show (16+n-15)%16 = (n%16+1)%16 by omega,
    show (16+n-7)%16 = (n%16+9)%16 by omega, show (16+n-2)%16 = (n%16+14)%16 by omega]
  simp [expand]
  ac_rfl

def rolling (m : Batch InputBlock) : Nat → Nat → Q
  | 0 => fun j i => (m i)[j]!
  | n+1 => let r := rolling m n
           fun j => if j = index n then next r n else r j

theorem rolling_correct (m n i old) :
    (fun j => rolling m n j i) = ring false (m i) old n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    rw [rolling, ring, index_correct]
    dsimp only
    split
    · rw [next_correct, ih]
    · exact congrFun ih j

def word4 (m : Batch InputBlock) (j : Nat) : Q :=
  if j < 16 then fun i => (m i)[j]! else next (rolling m (j-16)) (j-16)

theorem word_correct (m j i) (hj : j < 64) : word4 m j i = word (m i) j := by
  unfold word4
  split
  next h => exact (initial _ _ h).symm
  next h =>
    rw [next_correct, rolling_correct m _ i (fun _ => 0), show 16+(j-16) = j by omega]
    simpa only [inputWord, ite_eq_right h] using
      schedule_correct false (m i) (fun _ => 0) (by simp) j hj

def batch (m : Batch InputBlock) (s : Regs) (start n : Nat) : Regs :=
  Fin.foldl n (fun a j => step a K[start+j.val]! (word4 m (start+j.val))) s

theorem batch_correct (m s start n i h) (limit : start+n ≤ 64)
    (init : lane s i = run (m i) h start) :
    lane (batch m s start n) i = run (m i) h (start+n) := by
  induction n with
  | zero => simpa [batch] using init
  | succ n ih =>
    unfold batch at ih ⊢
    simp only [Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
    rw [step_correct, word_correct _ _ _ (by omega), ih (by omega), ← run_succ, Nat.add_assoc]

def compute (prefix5 : Bool) (h : Batch State) (m : Batch InputBlock) : Regs :=
  let work := if prefix5 then
      batch m (pack (fun i => restore (cached (h i) (m i)) (m i)[4]!)) 5 59
    else batch m (pack h) 0 64
  pack fun i => addH (h i) (lane work i)

theorem lane_correct (prefix5 h m i) :
    lane (compute prefix5 h m) i = compress (h i) (m i) := by
  unfold compute
  rw [transpose]
  cases prefix5
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [batch_correct _ _ _ _ _ (h i) (by decide) (by rw [transpose, run_zero]), final_state]
  · simp only [↓reduceIte]
    rw [batch_correct _ _ _ _ _ (h i) (by decide) (by rw [transpose, prefix_correct]), final_state]

theorem short_correct (prefix5 h m i) :
    top (lane (compute prefix5 h m) i) = top (compress (h i) (m i)) :=
  congrArg top (lane_correct ..)

/-- All eight words are retained between blocks. -/
def stream (h : Batch State) (xs : List (Batch InputBlock)) :=
  xs.foldl (fun s m => lane (compute false s m)) h

theorem stream_correct (h xs i) :
    stream h xs i = (xs.map fun m => m i).foldl compress (h i) := by
  induction xs generalizing h with
  | nil => rfl
  | cons m xs ih =>
    rw [stream, List.foldl_cons, ← stream, ih, lane_correct, List.map_cons, List.foldl_cons]

end Passport.Lanes

-- SPDX-License-Identifier: MIT
import Passport.Schedule

/-! Single-lane semantics of the NEON round, shared prefixes and digest modes. -/
namespace Passport.SHA
open SHS.SHA256 SHS.Equiv.SHA256.Foldl.Sequential

/-- VBSL uses the old destination as its mask. -/
def select (m a b : W) := (m &&& a) ||| (~~~m &&& b)

theorem choice (x y z : W) : select x y z = Ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [select, Ch, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_xor]
  cases x.getLsbD i <;> simp

theorem majority (x y z : W) : select (x ^^^ y) z x = Maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [select, Maj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp [hi]

def sri (d x : W) (n : Nat) : W := (d &&& (~~~(0 : W) <<< (32-n))) ||| (x >>> n)

theorem rotate (x : W) (n : Nat) :
    sri (x <<< (32-n)) x n = SHS.ROTR n x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sri, SHS.ROTR, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not]
  have h : i - (32-n) < 32 := by omega
  by_cases lo : i < 32-n <;> simp [hi, lo, h, Bool.or_comm]

def scalar (s : State) (k w : W) : State :=
  let u := s[7] + bigSigma1 s[4] + Ch s[4] s[5] s[6] + k + w
  let v := bigSigma0 s[0] + Maj s[0] s[1] s[2]
  #v[u + v, s[0], s[1], s[2], s[3] + u, s[4], s[5], s[6]]

/-- Register-renamed state after the writes to h and d in the Thumb loop. -/
def round (s : State) (k w : W) : State :=
  let h := s[7] + select s[4] s[5] s[6] + (k + w) + bigSigma1 s[4]
  #v[h + select (s[0] ^^^ s[1]) s[2] s[0] + bigSigma0 s[0],
    s[0], s[1], s[2], s[3] + h, s[4], s[5], s[6]]

theorem round_correct (s : State) (k w : W) : round s k w = scalar s k w := by
  simp only [round, scalar, majority, choice s[4] s[5] s[6]]
  ac_rfl

/-- The cached fifth round uses W4 = 0. The real word enters only a and e. -/
def restore (s : State) (w : W) : State :=
  #v[s[0] + w, s[1], s[2], s[3], s[4] + w, s[5], s[6], s[7]]

theorem restore_correct (s : State) (k w : W) :
    restore (scalar s k 0) w = scalar s k w := by
  simp [restore, scalar]
  constructor <;> ac_rfl

def run (m : InputBlock) (h : State) (n : Nat) :=
  Fin.foldl n (fun s i => specRoundStep (schedule m) i.val s) (initVars h)

theorem run_succ (m : InputBlock) (h : State) (n : Nat) :
    run m h (n+1) = scalar (run m h n) K[n]! (word m n) := by
  simp only [run, Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
  rfl

theorem run_zero (m : InputBlock) (h : State) : run m h 0 = h := by
  simp only [run, Fin.foldl_zero, initVars]
  ext i hi
  simp

theorem final_state (m : InputBlock) (h : State) :
    addH h (run m h 64) = compress h m := (spec_compress_eq_seq h m).symm

def cached (h : State) (m : InputBlock) :=
  let s := Fin.foldl 4 (fun s i => scalar s K[i.val]! m[i.val]!) h
  scalar s K[4]! 0

private theorem first_four (m : InputBlock) (h : State) (n : Nat) (hn : n ≤ 4) :
    Fin.foldl n (fun s i => scalar s K[i.val]! m[i.val]!) h = run m h n := by
  induction n with
  | zero => exact (run_zero m h).symm
  | succ i ih =>
    simp only [Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
    rw [ih (by omega), run_succ, initial _ _ (by omega)]

theorem prefix_correct (m : InputBlock) (h : State) :
    restore (cached h m) m[4]! = run m h 5 := by
  unfold cached
  rw [first_four _ _ _ (by decide), restore_correct, run_succ m h 4, initial _ 4 (by decide)]

def rounds (fixed : Bool) (m : InputBlock) (old : Ring) (start n : Nat) (s : State) :=
  Fin.foldl n (fun r i =>
    round r K[start+i.val]! (inputWord fixed m old (start+i.val))) s

theorem rounds_correct (fixed : Bool) (m : InputBlock) (old : Ring)
    (padding : fixed = true → Fixed m) (h : State) (start n : Nat) (bound : start+n ≤ 64) :
    rounds fixed m old start n (run m h start) = run m h (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rounds at ih ⊢
    simp only [Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
    rw [ih (by omega), schedule_correct _ _ _ padding _ (by omega), round_correct, ← run_succ, Nat.add_assoc]

def fromPrefix (fixed : Bool) (h : State) (m : InputBlock) (old : Ring) :=
  rounds fixed m old 5 59 (restore (cached h m) m[4]!)

def top (h : State) : Vector W 4 := #v[h[0], h[1], h[2], h[3]]

def short (h s : State) : Vector W 4 :=
  #v[h[0]+s[0], h[1]+s[1], h[2]+s[2], h[3]+s[3]]

theorem truncate (h s : State) : short h s = top (addH h s) := by
  simp [top, short, addH, BitVec.add_comm]

theorem fixed_correct (h : State) (m : InputBlock) (old : Ring) (hm : Fixed m) :
    short h (fromPrefix true h m old) = top (compress h m) := by
  unfold fromPrefix
  rw [prefix_correct, rounds_correct _ _ _ (fun _ => hm) h 5 59 (by decide),
    truncate, final_state]

theorem parent_correct (h : State) (m : InputBlock) (old : Ring) :
    short h (fromPrefix false h m old) = top (compress h m) := by
  unfold fromPrefix
  rw [prefix_correct, rounds_correct _ _ _ (by simp) h 5 59 (by decide),
    truncate, final_state]

def fullWork (h : State) (m : InputBlock) (old : Ring) :=
  rounds false m old 0 64 h

theorem work_correct (h : State) (m : InputBlock) (old : Ring) :
    fullWork h m old = run m h 64 := by
  simpa only [run_zero, Nat.zero_add, fullWork] using
    rounds_correct false m old (by simp) h 0 64 (by decide)

theorem streaming_correct (h : State) (m : InputBlock) (old : Ring) :
    addH h (fullWork h m old) = compress h m := by rw [work_correct, final_state]

theorem final_correct (h : State) (m : InputBlock) (old : Ring) :
    short h (fullWork h m old) = top (compress h m) := by rw [truncate, streaming_correct]

end Passport.SHA

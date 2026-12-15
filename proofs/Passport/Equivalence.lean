-- SPDX-License-Identifier: MIT
import Passport.Lanes
import Passport.Rust

/-! Direct comparisons against the scalar extraction, for arbitrary blocks.
The fixed-input hypothesis is needed only by the WOTS and FORS shortcuts. -/
namespace Passport.Equivalence
open SHA SHS.Equiv.SHA256.Foldl.Sequential

theorem standard (s : State) (b : Rust.Bytes) (old : Ring) :
    let m := Rust.decode b
    let ref := Rust.compress s b
    addH s (fullWork s m old) = ref ∧
    short s (fullWork s m old) = top ref ∧
    short s (fromPrefix false s m old) = top ref := by
  simp only [Rust.compress_correct, streaming_correct, final_correct, parent_correct, and_self]

theorem fixed (s : State) (b : Rust.Bytes) (old : Ring) (pad : Fixed (Rust.decode b)) :
    short s (fromPrefix true s (Rust.decode b) old) = top (Rust.compress s b) := by
  rw [Rust.compress_correct, fixed_correct _ _ _ pad]

theorem four_way (s : Lanes.Batch State) (blocks : Lanes.Batch Rust.Bytes)
    (prefix5 : Bool) (i : Fin 4) :
    Lanes.lane (Lanes.compute prefix5 s (Rust.decode ∘ blocks)) i =
      Rust.compress (s i) (blocks i) := by
  rw [Lanes.lane_correct, Rust.compress_correct]; rfl

theorem streaming (s : Lanes.Batch State) (xs : List (Lanes.Batch Rust.Bytes)) (i : Fin 4) :
    Lanes.stream s (xs.map fun m => Rust.decode ∘ m) i =
      (xs.map fun m => m i).foldl Rust.compress (s i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons]
    rw [Lanes.stream, List.foldl_cons, ← Lanes.stream, ih, four_way, List.foldl_cons]

/-- VST4 interleaves the four digest registers by lane. Each word
is byte-reversed before the little-endian store. -/
def output (q : Lanes.Regs) (slot : Nat) :=
  let w := q[slot%4]! (⟨slot/4%4, by omega⟩ : Fin 4)
  (Rust.be32 (UInt32.ofBitVec w)).reverse.reverse

theorem stored_word (q : Lanes.Regs) (i j : Fin 4) :
    output q (4*i.val+j.val) = Rust.be32 (UInt32.ofBitVec (top (Lanes.lane q i))[j]) := by
  have h : (4*i.val+j.val)/4%4 = i.val := by omega
  have e : (4*i.val+j.val)%4 = j.val := by omega
  simp only [output, List.reverse_reverse, h, e]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

private theorem first_four (t : State) :
    (List.finRange 4).flatMap (fun j => Rust.be32 (UInt32.ofBitVec (top t)[j])) =
      (Rust.output t).take 16 := by
  have e : t = #v[t[0],t[1],t[2],t[3],t[4],t[5],t[6],t[7]] := by
    ext i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e]
  rfl

theorem digest (s : Lanes.Batch State) (blocks : Lanes.Batch Rust.Bytes)
    (prefix5 : Bool) (i : Fin 4) :
    let q := Lanes.compute prefix5 s (Rust.decode ∘ blocks)
    (List.finRange 4).flatMap (fun j => output q (4*i.val+j.val)) =
      (Rust.output (Rust.compress (s i) (blocks i))).take 16 := by
  simp only [stored_word, four_way]
  exact first_four _

theorem grind (seed p d first old) (i : Fin 4) :
    Framing.hashGrind4 seed p d first old i =
      Rust.hashGrind (Rust.seedState seed.val) (Framing.grindPrefix p) d.val (first + i.val.toUInt16) := by
  rw [Rust.grind_correct]
  exact Framing.lane_correct false _ _ _

end Passport.Equivalence

-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT

import Proofs.Hybrid

/-!
Functional model of the two public-node buffers in src/shrincs.rs. Build the
flat array from leaves, read back children from the preceding level and prove
the lookup formula at every level. Authentication paths use the exact sibling
index from the signer. No hash collision assumptions are needed for generation.
-/
namespace Passport.Tree
open Shrincs

def offset (d l : Nat) := 2^(d+1) - 2^(d+1-l)

def read (nodes : List Node) (d l i : Nat) : Node :=
  nodes[offset d l + i]?.getD ⟨List.replicate 16 0, by simp⟩

def build (leaf : Nat → Node) (branch : Merkle.Branch) (d : Nat) : Nat → List Node
  | 0 => (List.range (2^d)).map leaf
  | l+1 =>
      let prev := build leaf branch d l
      prev ++ (List.range (2^(d-(l+1)))).map fun i =>
        branch (l+1) i (read prev d l (i*2)) (read prev d l (i*2+1))

theorem offset_succ {d l : Nat} (hl : l ≤ d) :
    offset d (l+1) = offset d l + 2^(d-l) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show d-l ≤ d from Nat.sub_le _ _)
  unfold offset
  rw [show d+1-l = d-l+1 by omega, show d+1-(l+1) = d-l by omega,
      Nat.pow_succ, Nat.pow_succ]
  omega

theorem build_length (leaf : Nat → Node) (branch : Merkle.Branch) {d l : Nat} (h : l ≤ d) :
    (build leaf branch d l).length = offset d (l+1) := by
  induction l with
  | zero => simp [build, offset, Nat.pow_succ]; omega
  | succ l ih =>
      rw [build, List.length_append, ih (by omega), List.length_map, List.length_range,
        offset_succ h]

theorem table_size (leaf : Nat → Node) (branch : Merkle.Branch) (d : Nat) :
    (build leaf branch d d).length = 2^(d+1)-1 := by
  rw [build_length leaf branch (Nat.le_refl _)]
  simp [offset]

private theorem lookup_impl (leaf : Nat → Node) (branch : Merkle.Branch) {d l h i : Nat}
    (hh : h ≤ d) (hl : l ≤ h) (hi : i < 2^(d-l)) :
    (build leaf branch d h)[offset d l + i]? = some (Merkle.value leaf branch l i) := by
  induction h generalizing l i with
  | zero =>
    have hz : l = 0 := by omega
    subst l
    simp only [build, offset, Nat.sub_zero, Nat.sub_self, Nat.zero_add,
      List.getElem?_map, List.getElem?_range (show i < 2^d by simpa using hi), Option.map_some, Merkle.value]
  | succ h ih =>
    rw [build]
    have prev := build_length leaf branch (d := d) (l := h) (by omega)
    by_cases here : l = h+1
    · subst l
      rw [List.getElem?_append_right (by rw [prev]; omega), prev,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi, Option.map_some]
      have size : 2^(d-h) = 2^(d-(h+1))*2 := by rw [← Nat.pow_succ, show (d-(h+1)).succ = d-h by omega]
      unfold read
      rw [ih (l := h) (i := i*2) (by omega) (by omega) (by omega),
          ih (l := h) (i := i*2+1) (by omega) (by omega) (by omega), Merkle.value, Nat.mul_comm i]
      rfl
    · have aux : offset d (l+1) ≤ offset d (h+1) := by
        unfold offset
        have := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show d+1-(h+1) ≤ d+1-(l+1) by omega)
        omega
      rw [offset_succ (show l ≤ d by omega)] at aux
      rw [List.getElem?_append_left (by rw [prev]; omega)]
      exact ih (by omega) (by omega) hi

/-- The complete construction contains each specified address, in bounds. -/
theorem lookup (leaf : Nat → Node) (branch : Merkle.Branch) {d l i : Nat} (hl : l ≤ d) (hi : i < 2^(d-l)) :
    (build leaf branch d d)[offset d l + i]? = some (Merkle.value leaf branch l i) :=
  lookup_impl _ _ (Nat.le_refl _) hl hi

theorem root (leaf : Nat → Node) (branch : Merkle.Branch) (d : Nat) :
    (build leaf branch d d)[(build leaf branch d d).length - 1]? =
      some (Merkle.value leaf branch d 0) := by
  have h := lookup leaf branch (Nat.le_refl d) (i := 0) (by simp)
  rw [build_length leaf branch (Nat.le_refl d), offset_succ (Nat.le_refl d)]
  simpa using h

theorem sibling (j : Nat) :
    j ^^^ 1 = if j % 2 = 0 then j + 1 else j - 1 := by
  have hd : (j ^^^ 1) / 2 = j / 2 := by simp [Nat.xor_div_two]
  have hm := Nat.xor_mod_two_eq_one (a := j) (b := 1)
  split <;> omega

def path (nodes : List Node) (d j : Nat) : List Node :=
  (List.range d).map (fun l => read nodes d l ((j >>> l) ^^^ 1))

theorem path_eq_map (leaf : Nat → Node) (branch : Merkle.Branch) (l j n : Nat) :
    Merkle.path leaf branch l (j >>> l) n =
    (List.range' l n).map (fun t => Merkle.value leaf branch t ((j >>> t) ^^^ 1)) := by
  induction n generalizing l with
  | zero => simp [Merkle.path]
  | succ n ih =>
    have s : (j >>> l) / 2 = j >>> (l+1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.pow_succ]
    rw [Merkle.path, List.range'_succ, List.map_cons, sibling, s, ih]

theorem path_equiv (leaf : Nat → Node) (branch : Merkle.Branch) {d j : Nat} (hj : j < 2^d) :
    path (build leaf branch d d) d j = Merkle.path leaf branch 0 j d := by
  unfold path
  have h := path_eq_map leaf branch 0 j d
  rw [Nat.shiftRight_zero, ← List.range_eq_range'] at h
  rw [h]
  apply List.map_congr_left
  intro l hlo
  have hl := List.mem_range.mp hlo
  have jlt : j >>> l < 2^(d-l) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt hl)]
    exact hj
  unfold read
  rw [lookup leaf branch (Nat.le_of_lt hl) (Nat.xor_lt_two_pow jlt (Nat.one_lt_two_pow (by omega)))]
  rfl

/- For BXMSS the reference descends from the root and appends a sibling on
return. The cache starts at the leaf and reads one node per increasing level. -/

def sfLeaf (leaf : Location → Node) (d i : Nat) := leaf ⟨d, i⟩

def sfBranch [HashSemantics] (seed : Node) (d : Nat) : Merkle.Branch := fun l i left right =>
  parentHash evalHash seed (Location.mk (d-l) i).position left right

section
variable [HashSemantics]

theorem sf_value (leaf : Location → Node) (seed : Node) {d l : Nat} (hl : l ≤ d) (i : Nat) :
    Fxmss.value .bx leaf seed ⟨d-l, i⟩ l =
      Merkle.value (sfLeaf leaf d) (sfBranch seed d) l i := by
  induction l generalizing i with
  | zero => simp [Fxmss.value, Merkle.value, sfLeaf]
  | succ l ih =>
    have depth : d - (l+1) + 1 = d-l := by omega
    simp only [Fxmss.value, Fxmss.child, reduceCtorEq, false_and, ↓reduceIte,
      Merkle.value, sfBranch, Nat.add_zero, depth]
    rw [ih (by omega), ih (by omega), Nat.mul_comm i 2]

omit [HashSemantics] in
private theorem split_index (j l : Nat) :
    (j >>> (l+1))*2 + (j.testBit l).toNat = j >>> l ∧
    (j >>> (l+1))*2 + (!j.testBit l).toNat = (j >>> l) ^^^ 1 := by
  rw [sibling, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : j / 2^l % 2 = 1
  · simp [h]; omega
  · have z : j / 2^l % 2 = 0 := by omega
    simp [z]; omega

private theorem opening_at (leaf : Location → Node) (seed : Node) {d n : Nat} (hn : n ≤ d)
    (j : Nat) :
    Fxmss.opening .bx leaf seed ⟨d, j⟩ ⟨d-n, j >>> n⟩ n =
      some ((List.range n).map fun l =>
        Merkle.value (sfLeaf leaf d) (sfBranch seed d) l ((j >>> l) ^^^ 1)) := by
  induction n with
  | zero => simp [Fxmss.opening]
  | succ n ih =>
    have depth : d - (n+1) + 1 = d-n := by omega
    have test : d - (d - n) = n := by omega
    obtain ⟨bit, opposite⟩ := split_index j n
    simp only [Fxmss.opening, reduceCtorEq, false_and, ↓reduceIte, Fxmss.child, depth, test,
      bit, opposite, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [ih (by omega), sf_value leaf seed (show n ≤ d by omega)]
    rfl

theorem sf_opening (leaf : Location → Node) (seed : Node) {d j : Nat} (hj : j < 2^d) :
    Fxmss.opening .bx leaf seed ⟨d, j⟩ Fxmss.root d =
      some (path (build (sfLeaf leaf d) (sfBranch seed d) d d) d j) := by
  have h := opening_at leaf seed (Nat.le_refl d) j
  have shift : j >>> d = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hj]
  rw [Nat.sub_self, shift] at h
  rw [path_equiv _ _ hj]
  have hp := path_eq_map (sfLeaf leaf d) (sfBranch seed d) 0 j d
  rw [Nat.shiftRight_zero, ← List.range_eq_range'] at hp
  rw [hp]
  exact h


end

/- Session-only height-five subtree roots for the penultimate XMSS layer.
   The checksum argument closes over the public key and tree address. -/
namespace Partial

variable (leaf : Nat → Node) (branch : Merkle.Branch)

def upper (h : Nat) := branch (5 + h)

def roots := (List.range 16).map (Merkle.value leaf branch 5)

structure Entry where
  row : List Node
  check : Node

def fresh (checksum : Node → Node) : Entry :=
  ⟨roots leaf branch, checksum (Merkle.value leaf branch 9 0)⟩

def get (row : List Node) (i : Nat) := row[i]?.getD ⟨List.replicate 16 0, by simp⟩

/-- Collapse the live row of sixteen nodes. Row zero already represents
height five, so every parent hash uses the original global height. -/
def collapse (row : List Node) (j : Nat) : Node × List Node :=
  let nodes := build (get row) (upper branch) 4 4
  (read nodes 4 4 0, path nodes 4 (j >>> 5))

def useEntry (checksum : Node → Node) (saved : Option Entry) (j : Nat) :
    Option (Node × List Node × Entry) := do
  let row := match saved with
    | none => roots leaf branch
    | some e => e.row
  let i := j >>> 5
  let selected := Merkle.value leaf branch 5 i
  guard (selected = get row i)
  let (root, above) := collapse branch row j
  let tag := checksum root
  if let some e := saved then
    guard (tag = e.check)
  return (root, Merkle.path leaf branch 0 j 5 ++ above, ⟨row, tag⟩)

theorem selected_in_range {j : Nat} (hj : j < 512) : j >>> 5 < 16 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem root_lookup {j : Nat} (hj : j < 16) :
    get (roots leaf branch) j = Merkle.value leaf branch 5 j := by
  simp [get, roots, List.getElem?_range hj]

theorem collapse_node {h i : Nat} (hh : h ≤ 4) (hi : i < 2^(4-h)) :
    Merkle.value (get (roots leaf branch)) (upper branch) h i =
      Merkle.value leaf branch (5+h) i := by
  induction h generalizing i with
  | zero => exact root_lookup _ _ hi
  | succ h ih =>
    have ll : 2^(4-h) = 2^(4-(h+1))*2 := by
      rw [← Nat.pow_succ, show (4-(h+1)).succ = 4-h by omega]
    rw [Merkle.value, Nat.add_succ,
      ih (by omega) (by omega), ih (by omega) (by omega)]
    rfl

theorem collapse_path {h n i : Nat} (hn : h+n = 4) (hi : i < 2^(4-h)) :
    Merkle.path (get (roots leaf branch)) (upper branch) h i n =
      Merkle.path leaf branch (5+h) i n := by
  induction n generalizing h i with
  | zero => rfl
  | succ n ih =>
    have ii : i / 2 < 2^(4-(h+1)) := by
      have ll : 2^(4-h) = 2^(4-(h+1))*2 := by
        rw [← Nat.pow_succ, show (4-(h+1)).succ = 4-h by omega]
      omega
    have sib := Nat.xor_lt_two_pow hi (Nat.one_lt_two_pow (by omega))
    rw [Merkle.path, Merkle.path, ← sibling,
      collapse_node _ _ (by omega) sib, ih (by omega) ii, Nat.add_assoc]

theorem collapse_correct {j : Nat} (hj : j < 512) :
    collapse branch (roots leaf branch) j =
      (Merkle.value leaf branch 9 0, Merkle.path leaf branch 5 (j >>> 5) 4) := by
  have bound := selected_in_range hj
  unfold collapse
  dsimp only
  rw [read, lookup _ _ (Nat.le_refl _) (by decide),
    path_equiv _ _ (show j >>> 5 < 2^4 from bound),
    collapse_node _ _ (by decide) (by decide),
    collapse_path _ _ (by decide) bound]
  rfl

theorem path_split (j : Nat) :
    Merkle.path leaf branch 0 j 5 ++ Merkle.path leaf branch 5 (j >>> 5) 4 =
      Merkle.path leaf branch 0 j 9 := by
  have h5 := path_eq_map leaf branch 0 j 5
  have h9 := path_eq_map leaf branch 0 j 9
  rw [Nat.shiftRight_zero] at h5 h9
  rw [h5, h9, path_eq_map, ← List.map_append]
  rfl

/-- A miss and every subsequent hit on this tree give identical roots and
paths for every target. The checksum need not be injective for this property. -/
theorem partial_correct (checksum : Node → Node) {saved : Option Entry}
    (valid : saved = none ∨ saved = some (fresh leaf branch checksum)) {j : Nat}
    (hj : j < 512) :
    useEntry leaf branch checksum saved j = some
      (Merkle.value leaf branch 9 0, Merkle.path leaf branch 0 j 9, fresh leaf branch checksum) := by
  rcases valid with rfl | rfl <;>
    simp [useEntry, guard, fresh, collapse_correct leaf branch hj,
      root_lookup leaf branch (selected_in_range hj), path_split]

theorem bad_subtree (checksum : Node → Node) (saved : Entry) (j : Nat)
    (mismatch : Merkle.value leaf branch 5 (j >>> 5) ≠ get saved.row (j >>> 5)) :
    useEntry leaf branch checksum (some saved) j = none := by
  simp [useEntry, guard, mismatch]

theorem bad_checksum (checksum : Node → Node) (saved : Entry) (j : Nat)
    (mismatch : checksum (collapse branch saved.row j).1 ≠ saved.check) :
    useEntry leaf branch checksum (some saved) j = none := by
  simp [useEntry, guard, mismatch]

end Partial
end Passport.Tree

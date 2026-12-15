-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Proofs.Stateless
import Proofs.Signing

/-! Functional lane model of the SHRINCS loops. A lane contains the result of one
addressed hash. These proofs consume the upstream hash definitions, including
their byte encoding, and are independent of any collision assumption. -/
namespace Passport.Chains
open Shrincs Shrincs.Stateless

abbrev Lane := Fin 4
abbrev Batch (α : Type) := Lane → α

/-- Masked update in `wots_elements`. Shorter chains retain their endpoint. -/
def run4 (secret : Batch Node) (step : Batch (Nat → Node → Id Node))
    (stop : Batch Nat) : Nat → Batch Node
  | 0 => secret
  | n+1 =>
    let prev := run4 secret step stop n
    let next := fun i => step i n (prev i)
    fun i => if n < stop i then next i else prev i

theorem run4_lane (secret step stop n i) :
    run4 secret step stop n i =
      WotsC.walk (step i) 0 (secret i) (min n (stop i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run4, ih]
    by_cases lt : n < stop i
    · rw [ite_eq_left lt, Nat.min_eq_left (by omega : n ≤ stop i),
        Nat.min_eq_left (by omega : n+1 ≤ stop i), WotsC.walk_add]
      simp only [Nat.zero_add]
      rfl
    · rw [ite_eq_right lt, Nat.min_eq_right (by omega : stop i ≤ n),
        Nat.min_eq_right (by omega : stop i ≤ n+1)]

/-- Duplicate the last active lane when fewer than four chains remain. -/
def chainId (count group : Nat) (i : Lane) := min (4 * group + i.val) (count - 1)

def slot (j : Nat) : Lane := ⟨j % 4, Nat.mod_lt j (by decide)⟩

theorem active_lane (j count : Nat) (hj : j < count) :
    chainId count (j / 4) (slot j) = j := by
  simp only [chainId, slot, Nat.div_add_mod]
  omega

/-- Model the grouped variable-length traversal. Retrieve just the active
lanes, always using the maximum of the four public stop counts. -/
def selected (secret : Nat → Node) (step : Nat → Nat → Node → Id Node)
    (count : Nat) (stops : Nat → Nat) (j : Nat) : Node :=
  let ids := chainId count (j/4)
  let ds := stops ∘ ids
  let rounds := max (max (ds 0) (ds 1)) (max (ds 2) (ds 3))
  run4 (secret ∘ ids) (step ∘ ids) ds rounds (slot j)

theorem selected_correct (secret step count stops j) (hj : j < count) :
    selected secret step count stops j =
      WotsC.walk (step j) 0 (secret j) (stops j) := by
  have lim (ds : Batch Nat) (i : Lane) :
      ds i ≤ max (max (ds 0) (ds 1)) (max (ds 2) (ds 3)) := by
    have all : ∀ j : Lane, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have := all i
    rcases this with rfl|rfl|rfl|rfl <;> omega
  unfold selected
  dsimp only
  rw [run4_lane, Nat.min_eq_right (lim _ _)]
  simp only [Function.comp_apply, active_lane j count hj]

/-- Signature elements are collected in chain order, dropping the duplicated
padding lanes. The bound in selected_correct excludes the default stop. -/
def elements (secret : Nat → Node) (step : Nat → Nat → Node → Id Node)
    (stops : List Nat) : List Node :=
  (List.range stops.length).map fun j =>
    selected secret step stops.length (fun c => stops[c]?.getD 0) j

private def values (secret : Nat → Node) (step : Nat → Nat → Node → Id Node)
    (start : Nat) : List Nat → List Node
  | [] => []
  | d::ds => WotsC.walk (step start) 0 (secret start) d :: values secret step (start+1) ds

private theorem values_eq (secret step start ds) :
    values secret step start ds = (List.range ds.length).map fun j =>
      WotsC.walk (step (start+j)) 0 (secret (start+j)) (ds[j]?.getD 0) := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    rw [values, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem elements_eq (secret step stops) :
    elements secret step stops = values secret step 0 stops := by
  rw [values_eq]
  refine List.map_congr_left ?_
  intro j hj
  rw [selected_correct _ _ _ _ _ (List.mem_range.mp hj), Nat.zero_add]

variable [HashSemantics]

theorem tw_sign (seed sk site ds) :
    elements (chainSecret seed sk site) (chainStep seed site) ds = twValues seed sk site 0 ds := by
  rw [elements_eq]
  generalize (0 : Nat) = c
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => rw [values, twValues, ih]

theorem c_sign (k p ds) :
    elements (WotsC.secret k p) (WotsC.step k p) ds = WotsC.chains k p 0 ds := by
  rw [elements_eq]
  generalize (0 : Nat) = c
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => rw [values, WotsC.chains, ih]

/-- WOTS-TW PRF followed by 15 dependent hashes. Each lane can name a
different chain on one leaf or the same chain across adjacent leaves. -/
def twTips4 (seed sk : Node) (sites : Batch Site) (ids : Batch Nat) :=
  run4 (fun i => chainSecret seed sk (sites i) (ids i))
    (fun i => chainStep seed (sites i) (ids i)) (fun _ => 15) 15

theorem twTips4_lane (seed sk sites ids i) :
    twTips4 seed sk sites ids i =
      WotsC.walk (chainStep seed (sites i) (ids i)) 0
        (chainSecret seed sk (sites i) (ids i)) 15 := by
  exact run4_lane ..

/-- Within a single key the ninth group contributes only three tips. -/
def twKey (seed sk : Node) (site : Site) : Node :=
  compressTips seed site ((List.range 35).map fun j =>
    twTips4 seed sk (fun _ => site) (chainId 35 (j/4)) (slot j))

theorem twKey_correct (seed sk site) :
    twKey seed sk site = twPublic seed sk site := by
  unfold twKey twPublic
  refine congrArg (compressTips seed site) ?_
  apply List.map_congr_left
  intro j hj
  rw [twTips4_lane, active_lane _ _ (List.mem_range.mp hj)]
  rfl

/-- Four neighbouring leaves stream 35 chain endpoints in order. -/
def adjacent (seed sk : Node) (p : Position) (base : Nat) : Batch Node :=
  let sites : Batch Site := fun i => ⟨p, base + i.val⟩
  fun i => compressTips seed (sites i) ((List.range 35).map fun c =>
    twTips4 seed sk sites (fun _ => c) i)

theorem adjacent_correct (seed sk p base i) :
    adjacent seed sk p base i = xmssLeaf seed sk p (base + i.val) := by
  unfold adjacent xmssLeaf twPublic
  dsimp only
  refine congrArg (compressTips seed ⟨p, base + i.val⟩) ?_
  apply List.map_congr_left
  intro j _
  rw [twTips4_lane]
  rfl

/-- The stateful path uses 32 chains and a different address domain. -/
theorem cTips4_lane (k : StatefulSecretKey) (p : Position) (group : Nat) (i : Lane)
    (hg : group < 8) :
    let ids := chainId 32 group
    run4 (WotsC.secret k p ∘ ids) (WotsC.step k p ∘ ids) (fun _ => 15) 15 i =
      let c := 4*group + i.val
      WotsC.walk (WotsC.step k p c) 0 (WotsC.secret k p c) 15 := by
  dsimp only
  rw [run4_lane]
  have h : chainId 32 group i = 4*group + i.val := Nat.min_eq_left (by omega)
  simp only [Function.comp_apply, h, Nat.min_self]

def cLeaf (k : StatefulSecretKey) (loc : Location) : Node :=
  let ids := chainId 32
  let tips := (List.range Params.chainCount).map fun j =>
    run4 (WotsC.secret k loc.position ∘ ids (j/4))
      (WotsC.step k loc.position ∘ ids (j/4)) (fun _ => 15) 15 (slot j)
  let payload := tips.flatMap Subtype.val
  have hp : payload.length = Params.chainBytes := by
    rw [nodes_length]
    simp [tips, Params.chainBytes, Params.chainCount]
  wotsPkHash evalHash k.publicKey.seed loc.position ⟨payload, hp⟩

theorem cLeaf_correct (k loc) : cLeaf k loc = WotsC.publicLeaf k loc := by
  let tips := fun j : Nat =>
    run4 (WotsC.secret k loc.position ∘ chainId 32 (j/4))
      (WotsC.step k loc.position ∘ chainId 32 (j/4)) (fun _ => 15) 15 (slot j)
  let ref := fun j : Nat =>
    Id.run (WotsC.walk (WotsC.step k loc.position j) 0 (WotsC.secret k loc.position j) 15)
  have eq : (List.range Params.chainCount).map tips = (List.range Params.chainCount).map ref := by
    refine List.map_congr_left ?_
    intro j hj
    have hj' : j < 32 := List.mem_range.mp hj
    dsimp only [tips, ref]
    rw [cTips4_lane _ _ _ _ (by omega)]
    simp only [slot, Nat.div_add_mod, Id.run]
  unfold cLeaf WotsC.publicLeaf
  refine congrArg (wotsPkHash evalHash k.publicKey.seed loc.position) ?_
  exact Subtype.ext (congrArg (List.flatMap Subtype.val) eq)

/-- Each group starts at a multiple of four in the entire FORS forest.
The PRF and the next hash use distinct tags and the same absolute index. -/
def leaves4 (seed sk : Node) (site : Site) (group : Nat) : Batch Node :=
  let k := site.keypair.toUInt32
  let ids := fun i : Lane => (4*group + i.val).toUInt32
  let preimages := fun i => th seed site.position (.forsPrf k (ids i)) sk.val
  fun i => th seed site.position (.forsTree k 0 (ids i)) (preimages i).val

def forsLeaf (seed sk : Node) (site : Site) (j : Nat) :=
  forsLeafHash seed site j (forsSecret seed sk site j)

theorem leaves4_lane (seed sk site j) :
    leaves4 seed sk site (j/4) (slot j) = forsLeaf seed sk site j := by
  simp only [leaves4, slot, Nat.div_add_mod, forsLeaf, forsLeafHash, forsSecret]

/-- A logical view of the in-place level buffers. Deinterleaving the two
source vectors sends the even lanes to the left and odd lanes to the right.
At levels 12 and 13 the same recurrence models the scalar tail. -/
abbrev Rows := Nat → Batch Node

def parents4 (branch : Merkle.Branch) (height : Nat) (src : Rows) : Rows :=
  fun group i =>
    let row := 2*group + i.val/2
    branch height (4*group + i.val)
      (src row (slot (2*i.val))) (src row (slot (2*i.val+1)))

def read (src : Rows) (j : Nat) := src (j/4) (slot j)

omit [HashSemantics] in
theorem parents4_lane (branch height src j) :
    read (parents4 branch height src) j =
      branch height j (read src (2*j)) (read src (2*j+1)) := by
  dsimp only [read, parents4, slot]
  rw [Nat.div_add_mod]
  have row : 2*(j/4)+j%4/2 = (2*j)/4 := by omega
  have right : (2*j+1)/4 = (2*j)/4 := by omega
  have even : (2*(j%4))%4 = (2*j)%4 := by omega
  have odd : (2*(j%4)+1)%4 = (2*j+1)%4 := by omega
  simp only [row, right, even, odd]

omit [HashSemantics] in
/-- Reading rows in increasing group order makes overwriting row g after
reading both source rows safe. No later group can read row g. -/
theorem reduction_in_place (g later : Nat) (i : Lane) (h : g < later) :
    g < 2 * later + i.val/2 := by omega

def forest (seed sk : Node) (site : Site) : Nat → Rows
  | 0 => leaves4 seed sk site
  | h+1 => parents4 (forsBranch seed site) (h+1) (forest seed sk site h)

theorem forest_correct (seed sk site height j) :
    read (forest seed sk site height) j =
      Merkle.value (forsLeaf seed sk site) (forsBranch seed site) height j := by
  induction height generalizing j with
  | zero => exact leaves4_lane ..
  | succ h ih => rw [forest, parents4_lane, Merkle.value, ih, ih]

def siblings (levels : Nat → Rows) (level index : Nat) : Nat → List Node
  | 0 => []
  | n+1 => read (levels level) (if index % 2 = 0 then index+1 else index-1) ::
      siblings levels (level+1) (index/2) n

theorem siblings_correct (seed sk site level index n) :
    siblings (forest seed sk site) level index n =
      Merkle.path (forsLeaf seed sk site) (forsBranch seed site) level index n := by
  induction n generalizing level index with
  | zero => rfl
  | succ n ih => rw [siblings, forest_correct, Merkle.path, ih]

/-- The selected preimage plus deinterleaved siblings gives the same 14
nodes as the reference opening. In particular the *other* 8191 preimages
do not have to be retained. -/
theorem fors_opening (seed sk site index) :
    forsSecret seed sk site index ::
        siblings (forest seed sk site) 0 index Params.forsHeight =
      forsOpen seed sk site index := by
  rw [siblings_correct]
  rfl

theorem fors_roots (seed sk site indices) :
    indices.map (fun i => read (forest seed sk site Params.forsHeight) (i / 8192)) =
      forsRoots seed site indices (indices.flatMap (forsOpen seed sk site)) := by
  rw [fors_correct]
  refine List.map_congr_left ?_
  intro i _
  exact forest_correct _ _ _ _ _

/-- The FORS workspace contains a single tree, while addresses count
nodes across the whole forest. At level h a tree starts at base >> h. -/
def localNode (levels : Nat → Rows) (tree h i : Nat) : Node :=
  read (levels h) (((tree*8192) >>> h) + i)

omit [HashSemantics] in
private theorem base_even (tree h : Nat) (hh : h < 13) :
    ((tree*8192) >>> h) % 2 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.dvd_div_of_mul_dvd
  rw [← Nat.pow_succ]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hh) tree

omit [HashSemantics] in
private theorem base_add (tree target h : Nat) (hh : h ≤ 13) :
    (tree*8192+target) >>> h = ((tree*8192) >>> h) + (target >>> h) := by
  have hd : 2^h ∣ tree*8192 := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hh) tree
  obtain ⟨n, hn⟩ := hd
  simp only [Nat.shiftRight_eq_div_pow, hn, Nat.mul_add_div (Nat.two_pow_pos h),
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]

/-- Covers the reductions of the last four nodes at levels 11 and 12,
as well as each of the earlier batched reductions. -/
theorem local_parent (seed sk site tree h i) (hh : h < 13) :
    let nodes := localNode (forest seed sk site) tree
    nodes (h+1) i = forsBranch seed site (h+1) (((tree*8192) >>> (h+1))+i)
      (nodes h (2*i)) (nodes h (2*i+1)) := by
  have even := base_even tree h hh
  dsimp only [localNode]
  rw [forest, parents4_lane, Nat.shiftRight_succ]
  rw [show 2*(((tree*8192) >>> h)/2+i) = ((tree*8192) >>> h)+2*i by omega, Nat.add_assoc]

omit [HashSemantics] in
private theorem xor_one (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n+1 else n-1 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by rw [Nat.xor_div_two]; simp
  have bit := Nat.xor_mod_two_eq_one (a := n) (b := 1)
  split <;> omega

def localAuth (levels : Nat → Rows) (tree target level : Nat) : Nat → List Node
  | 0 => []
  | n+1 => localNode levels tree level ((target >>> level) ^^^ 1) ::
    localAuth levels tree target (level+1) n

omit [HashSemantics] in
theorem local_auth (levels tree target level n) (bound : level+n ≤ 13) :
    localAuth levels tree target level n =
      siblings levels level ((tree*8192+target) >>> level) n := by
  induction n generalizing level with
  | zero => rfl
  | succ n ih =>
    have even := base_even tree level (by omega)
    rw [localAuth, siblings, ih _ (by omega), Nat.shiftRight_succ, base_add _ _ _ (by omega)]
    rw [localNode, xor_one]
    congr 2
    rw [Nat.add_mod _ _ 2, even, Nat.zero_add, Nat.mod_mod]
    split
    · rw [Nat.add_assoc]
    · rename_i odd
      have nonzero : target >>> level ≠ 0 := fun e => odd (by rw [e])
      exact (Nat.add_sub_assoc (Nat.pos_of_ne_zero nonzero) _).symm

omit [HashSemantics] in
/-- Global index sent to the PRF for a valid local leaf, including trees
8 and 9 where truncation to 16 bits would be incorrect. -/
theorem local_index (tree target : Nat) (ht : tree < 10) (hi : target < 8192) :
    (tree.toUInt32 * 8192 + target.toUInt32).toNat = tree * 8192 + target := by
  simp
  omega

theorem local_opening (seed sk site tree target) :
    forsSecret seed sk site (tree*8192+target) ::
        localAuth (forest seed sk site) tree target 0 Params.forsHeight =
      forsOpen seed sk site (tree*8192+target) := by
  rw [local_auth _ _ _ _ _ (by decide), Nat.shiftRight_zero, fors_opening]

theorem local_root (seed sk site tree) :
    localNode (forest seed sk site) tree 13 0 =
      Merkle.value (forsLeaf seed sk site) (forsBranch seed site) Params.forsHeight tree := by
  unfold localNode
  rw [forest_correct, Nat.shiftRight_eq_div_pow, Nat.add_zero, show 2^13 = (8192:Nat) by decide,
    Nat.mul_div_cancel _ (by decide : 0 < 8192)]
  rfl

abbrev Test := UInt16 → Option (List Nat)
abbrev Hit := UInt16 × List Nat

/-- The hardware computes all four candidates. Consume successes in
ascending lane order, regardless of how many candidates pass. -/
def grind4 (test : Test) (start : Nat) : Nat → Option Hit
  | 0 => none
  | groups+1 =>
    let atLane := fun (i : Lane) => test (start+i.val).toUInt16
    match atLane 0 with
    | some ds => some (start.toUInt16, ds)
    | none => match atLane 1 with
      | some ds => some ((start+1).toUInt16, ds)
      | none => match atLane 2 with
        | some ds => some ((start+2).toUInt16, ds)
        | none => match atLane 3 with
          | some ds => some ((start+3).toUInt16, ds)
          | none => grind4 test (start+4) groups

omit [HashSemantics] in
theorem grind4_correct (test start groups) :
    grind4 test start groups = WotsC.grind test start (4 * groups) := by
  induction groups generalizing start with
  | zero => simp [grind4, WotsC.grind]
  | succ groups ih =>
    rw [Nat.mul_succ, grind4, ih]
    simp only [WotsC.grind]
    rfl

omit [HashSemantics] in
theorem counter_in_range (group : Nat) (i : Lane) (h : group < 16384) :
    ((4 * group).toUInt16 + i.val.toUInt16).toNat = 4 * group + i.val := by
  simp
  omega

theorem grind_all (seed p digest) :
    grind4 (WotsC.digitsAt seed p digest) 0 16384 =
      WotsC.grind (WotsC.digitsAt seed p digest) 0 65536 := by
  exact grind4_correct ..

theorem grind_minimal (seed p digest c ds)
    (hit : grind4 (WotsC.digitsAt seed p digest) 0 16384 = some (c,ds)) :
    WotsC.digitsAt seed p digest c = some ds ∧
    ∀ j : UInt16, j.toNat < c.toNat → WotsC.digitsAt seed p digest j = none := by
  rw [grind_all] at hit
  refine ⟨WotsC.grind_sound hit, ?_⟩
  obtain ⟨n, _, h, rfl, rejected⟩ := WotsC.grind_first hit
  intro j lt
  have bound : j.toNat < n := by simp at lt; omega
  simpa using rejected j.toNat (by omega) bound

end Passport.Chains

-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Hybrid
import Passport.Framing
import Passport.Connected
import Passport.BridgeMessage

/-!
Concrete SHA-256 composition for the two signer APIs in src/shrincs.rs.
The seed and tree hash calls left in the specification use the upstream
concreteHashSemantics instance. The optimized parts below compute the
messages, WOTS public leaves and FORS forest through the proved SHA routines.

Use a validated key and either no table or exactly the generated table.
The bounds on messages and contexts are the BIP preconditions. Counter
reservation and persistence are handled separately in Passport.State.
-/
namespace Passport.Signer
open Shrincs Shrincs.Stateless

/-- No particular initial schedule contents are required. -/
structure Buffers where
  blocks : Nat → Connected.Scratch
  streams : Chains.Batch (Nat → SHA.Ring)

def publicC (k : StatefulSecretKey) (w : Buffers) (loc : Location) :=
  Connected.cPublicFast k loc w.blocks

theorem publicC_eq (k w) : publicC k w = WotsC.publicLeaf k :=
  funext fun _ => Connected.c_public _ _ _

/-- The scalar tree parent and the four-lane FORS parent both hash a
22-byte address and two 16-byte children after the seed midstate. -/
def parent (seed : Node) (p : Position) (f : AddressFields) (l r : Node) : Node :=
  let addr : SizedBytes 22 := ⟨packAddress p f, rfl⟩
  let data : SizedBytes 32 := ⟨l.val ++ r.val, by rw [List.length_append, l.property, r.property]⟩
  ⟨Framing.hashAdrsShort seed addr data (by decide), by
    rw [Framing.hash_adrs_short]
    exact (truncate16 (evalHash (paddedSeed seed ++ addr.val ++ data.val))).property⟩

theorem parent_eq (seed p f l r) : (parent seed p f l r).val =
    (truncate16 (evalHash (paddedSeed seed ++ packAddress p f ++ (l.val ++ r.val)))).val :=
  Framing.hash_adrs_short (n := 32) seed ⟨packAddress p f, rfl⟩
    ⟨l.val ++ r.val, by rw [List.length_append, l.property, r.property]⟩ (by decide)

def sfParent (seed : Node) (d : Nat) : Merkle.Branch :=
  fun h i => parent seed (Location.mk (d-h) i).position StatefulRole.tree.fields

theorem sf_parent (seed d) : sfParent seed d = Tree.sfBranch seed d := by
  funext h i l r
  exact Subtype.ext (parent_eq ..)

def xmssParent (seed : Node) (p : Position) : Merkle.Branch :=
  fun h i => parent seed p (StatelessRole.xmss h.toUInt32 i.toUInt32).fields

theorem xmss_parent (seed p) : xmssParent seed p = xmssBranch seed p := by
  funext h i l r
  exact Subtype.ext (parent_eq ..)

def forsParent (seed : Node) (w : Buffers) (s : Site) : Merkle.Branch :=
  fun h i l r =>
    let old := w.blocks (i/4) (Chains.slot i) h
    let f := StatelessRole.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32
    ⟨Framing.parentLane seed s.position f.fields l r old, by
      rw [show Framing.parentLane seed s.position f.fields l r old =
          (forsBranch seed s h i l r).val from Framing.fors_parent ..]
      exact (forsBranch seed s h i l r).property⟩

theorem fors_parent (seed w s) : forsParent seed w s = forsBranch seed s := by
  funext h i l r
  exact Subtype.ext (Framing.fors_parent ..)

def tables (k : StatefulSecretKey) (w : Buffers) : Hybrid.Cache :=
  let d := k.layout.depth
  let seed := k.publicKey.seed
  let leaf := fun j => Connected.twPublicFast seed k.skSeed ⟨Hybrid.top, j⟩ w.blocks
  ⟨Tree.build (Tree.sfLeaf (publicC k w) d) (sfParent seed d) d d,
    Tree.build leaf (xmssParent seed Hybrid.top) 9 9⟩

theorem tables_eq (k w) : tables k w = Hybrid.makeCache k := by
  have h : publicC k w = Chains.cLeaf k := by
    rw [publicC_eq]
    exact funext fun j => (Chains.cLeaf_correct k j).symm
  simp only [tables, sf_parent, xmss_parent, Hybrid.makeCache, h, Connected.tw_public, Chains.twKey_correct]

/-- The same relation also permits reusing a cache built with entirely
different scratch values. The uncached API supports either tree shape. -/
def Compatible (k : StatefulSecretKey) : Option Hybrid.Cache → Prop
  | none => True
  | some t => k.layout.shape = .bx ∧ t = Hybrid.makeCache k

def opening (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (loc : Location) : Option (List Node) :=
  match cache with
  | none => Fxmss.opening k.layout.shape (publicC k w) k.publicKey.seed loc Fxmss.root k.layout.depth
  | some t => some (Tree.path t.sf k.layout.depth loc.index)

theorem opening_eq (k w cache) (ok : Compatible k cache)
    {q loc} (sel : k.layout.select q = some loc) :
    opening k w cache loc =
      Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc Fxmss.root k.layout.depth := by
  cases cache with
  | none => rw [opening, publicC_eq]
  | some t =>
    obtain ⟨bx, rfl⟩ := ok
    have valid := (k.layout.select_bounds sel).2.2.1
    have pos : loc = ⟨k.layout.depth, q⟩ := by
      unfold Layout.select at sel
      split at sel
      · simp only [bx, Option.some.injEq] at sel
        exact sel.symm
      · contradiction
    subst loc
    rw [opening, Hybrid.sf_cache, bx, Tree.sf_opening _ _ valid]

/-- Each lane receives a packed, one-block tail for the variable-length
signing chains and for the selected FORS secrets. -/
def short (k : StatefulSecretKey) (w : Buffers) (p : Position) (f : AddressFields)
    (j r : Nat) (x : Node) : Node :=
  Connected.compress k.publicKey.seed (Packing.chainBlock p f (Connected.load x))
    (w.blocks (j/4) (Chains.slot j) r)

theorem short_eq (k w p f j r x) :
    short k w p f j r x = Connected.reference k.publicKey.seed p f x :=
  Connected.compress_correct ..

private theorem short_fun (k w p f j r) :
    short k w p f j r = Connected.reference k.publicKey.seed p f :=
  funext (short_eq k w p f j r)

def cValues (k : StatefulSecretKey) (w : Buffers) (p : Position) (ds : List Nat) : List Node :=
  let prf := fun (j : Nat) => StatefulRole.prf k.layout.shape.tag k.layout.depth.toUInt8 j.toUInt32
  Chains.elements (fun j => short k w p (prf j).fields j 0 k.skSeed)
    (fun j r => short k w p (StatefulRole.chain j.toUInt32 r.toUInt32).fields j (r+1)) ds

theorem c_values (k w p ds) : cValues k w p ds = WotsC.chains k p 0 ds := by
  rw [← Chains.c_sign]
  simp only [cValues, short_fun]
  rfl

def twValues4 (k : StatefulSecretKey) (w : Buffers) (s : Site) (m : Node) : List Node :=
  let kp := s.keypair.toUInt32
  Chains.elements
    (fun j => short k w s.position (StatelessRole.wotsPrf kp j.toUInt32).fields j 0 k.skSeed)
    (fun j r => short k w s.position (StatelessRole.chain kp j.toUInt32 r.toUInt32).fields
      j (r+1)) (twDigits m)

theorem tw_values (k w s m) :
    twValues4 k w s m = twValues k.publicKey.seed k.skSeed s 0 (twDigits m) := by
  rw [← Chains.tw_sign]
  simp only [twValues4, short_fun]
  rfl

def forsValue (k : StatefulSecretKey) (w : Buffers) (s : Site) (j : Nat) :=
  short k w s.position (StatelessRole.forsPrf s.keypair.toUInt32 j.toUInt32).fields j 0 k.skSeed

theorem fors_value (k w s j) :
    forsValue k w s j = forsSecret k.publicKey.seed k.skSeed s j :=
  short_eq ..

/-- Select one lane of the counter group containing c. The first counter
of each group is a multiple of four and fits even in the last group. -/
def test (seed : Node) (w : Buffers) (p : Position) (m : Digest) (c : UInt16) : Option (List Nat) :=
  let group := c.toNat / 4
  Framing.candidate (Framing.hashGrind4 seed p m (4*group).toUInt16
    (fun i => w.blocks group i 0) (Chains.slot c.toNat))

theorem test_eq (seed w p m) : test seed w p m = WotsC.digitsAt seed p m := by
  funext c
  have bound : (4*(c.toNat/4)).toUInt16.toNat ≤ 65532 := by
    rw [Nat.toUInt16, UInt16.toNat_ofNat']
    omega
  have small : c.toNat < 65536 := c.toNat_lt
  have exactCounter : ((4*(c.toNat/4)).toUInt16.toNat + (Chains.slot c.toNat).val).toUInt16 = c := by
    apply UInt16.toNat_inj.mp
    simp only [Chains.slot, Nat.toUInt16, UInt16.toNat_ofNat']
    omega
  rw [test, Framing.digits_at4 _ _ _ _ bound, exactCounter]

/-- Message hashing uses the FIPS implementation and includes the stateless
root. Counter search checks 16,384 groups in ascending order. -/
def stateful (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (loc : Location) (f : Bytes) : Except Error Bytes := do
  let p := loc.position
  let pk := k.publicKey
  let r := truncate16 (Message.hmac (k.skPrf.val ++ List.replicate 48 255)
    (pk.seed.val ++ p.bytes ++ f))
  let m := Message.message r pk.seed pk.sfRoot p.bytes f p.bytes
  let some (counter, ds) := Chains.grind4 (test pk.seed w p m) 0 16384
    | throw .wotsCGrindExhausted
  let some path := opening k w cache loc | throw .invalidFxmssStructure
  return (StatefulSignature.mk p r counter (cValues k w p ds) path).bytes

theorem stateful_eq (k w cache) (ok : Compatible k cache)
    {q loc} (sel : k.layout.select q = some loc) (f : Bytes) (fit : 89 + f.length < 2^61) :
    stateful k w cache loc f = signAt k loc f := by
  simp only [stateful, Message.prf_msg_sf k _ f fit, Message.h_msg_sf _ _ _ f fit,
    test_eq, Chains.grind_all, c_values, opening_eq _ _ _ ok sel, signAt]
  generalize WotsC.grind _ _ _ = opts
  cases opts with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x, y⟩
    generalize Fxmss.opening _ _ _ _ _ _ = path
    cases path <;> rfl

/-- Compute four adjacent WOTS public leaves in registers. The compression
of each leaf streams the 35 chain tips through ten further blocks. -/
def leaf (k : StatefulSecretKey) (w : Buffers) (p : Position) (j : Nat) : Node :=
  Connected.leafKeys k.publicKey.seed k.skSeed p (4*(j/4)) w.blocks w.streams (Chains.slot j)

theorem leaf_eq (k w p j) (hj : j < 512) :
    leaf k w p j = xmssLeaf k.publicKey.seed k.skSeed p j := by
  rw [leaf, Connected.leaf_keys _ _ _ _ _ _ _ (by omega)]
  simp only [Chains.slot, Nat.div_add_mod]

/-- Equality on the 512 valid input indices suffices for both the root
and the complete authentication path. No wraparound assumption is needed. -/
private theorem build_eq (k w p branch h) :
    Tree.build (leaf k w p) branch 9 h =
      Tree.build (xmssLeaf k.publicKey.seed k.skSeed p) branch 9 h := by
  induction h with
  | zero =>
    rw [Tree.build, Tree.build]
    exact List.map_congr_left fun j hj => leaf_eq _ _ _ j (List.mem_range.mp hj)
  | succ h ih => rw [Tree.build, Tree.build, ih]

theorem tree_root (k w p) :
    Merkle.value (leaf k w p) (xmssBranch k.publicKey.seed p) 9 0 =
      xmssRoot k.publicKey.seed k.skSeed p := by
  apply Option.some.inj
  rw [← Tree.root, build_eq, Tree.root]
  rfl

def layerPath (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (s : Site) : List Node :=
  let full := Merkle.path (leaf k w s.position) (xmssParent k.publicKey.seed s.position)
    0 s.keypair 9
  match cache with
  | some table => if s.position.height = 4 then Tree.path table.sl 9 s.keypair else full
  | none => full

theorem layer_path (k w cache) (ok : Compatible k cache) (s : Site) (h : Hybrid.ValidSite s) :
    layerPath k w cache s =
      Merkle.path (xmssLeaf k.publicKey.seed k.skSeed s.position)
        (xmssBranch k.publicKey.seed s.position) 0 s.keypair 9 := by
  have bound : s.keypair < 2^9 := h.1
  have full := Tree.path_equiv (leaf k w s.position)
    (xmssBranch k.publicKey.seed s.position) bound
  rw [build_eq, Tree.path_equiv _ _ bound] at full
  unfold layerPath
  rw [xmss_parent]
  cases cache with
  | none => exact full.symm
  | some t =>
    obtain ⟨_, rfl⟩ := ok
    dsimp only
    split
    · rename_i top
      rw [Hybrid.sl_cache, Tree.path_equiv _ _ bound, h.2 top]
    · exact full.symm

def layers (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (m : Node) : List Site → List Node
  | [] => []
  | s :: rest =>
    let sig := twValues4 k w s m ++ layerPath k w cache s
    let root := Merkle.value (leaf k w s.position) (xmssParent k.publicKey.seed s.position) 9 0
    sig ++ layers k w cache root rest

theorem layers_eq (k w cache) (ok : Compatible k cache) (m ss)
    (valid : ∀ s ∈ ss, Hybrid.ValidSite s) :
    layers k w cache m ss = signLayers k.publicKey.seed k.skSeed m ss := by
  induction ss generalizing m with
  | nil => rfl
  | cons s rest ih =>
    have first := valid s (by simp)
    have others : ∀ x ∈ rest, Hybrid.ValidSite x := fun x hx => valid x (List.mem_cons_of_mem s hx)
    rw [layers, signLayers, tw_values, layer_path _ _ _ ok _ first, xmss_parent, tree_root, ih _ others,
      xmss_correct _ _ _ _ first.1]
    rfl

def forest (k : StatefulSecretKey) (w : Buffers) (s : Site) : Nat → Chains.Rows
  | 0 => fun group => Connected.fors4 k.publicKey.seed k.skSeed s group (w.blocks group)
  | h+1 => Chains.parents4 (forsParent k.publicKey.seed w s) (h+1) (forest k w s h)

theorem forest_eq (k w s) :
    forest k w s = Connected.packedForest k.publicKey.seed k.skSeed s w.blocks := by
  funext h
  induction h with
  | zero => rfl
  | succ h ih => rw [forest, fors_parent, ih, Connected.packedForest]

/-- Compress the ten FORS roots, resuming after the seed block. -/
def forestKey (seed : Node) (s : Site) (roots : List Node) : Node :=
  let addr : SizedBytes 22 := ⟨statelessAddressBytes s.position
    (.forsRoots s.keypair.toUInt32), rfl⟩
  let data := roots.flatMap Subtype.val
  ⟨Framing.hashAdrsSlice seed addr data, by
    rw [Framing.hash_adrs_slice]
    exact (truncate16 (evalHash (paddedSeed seed ++ addr.val ++ data))).property⟩

theorem forest_key (seed s roots) : forestKey seed s roots =
    th seed s.position (.forsRoots s.keypair.toUInt32) (roots.flatMap Subtype.val) := by
  apply Subtype.ext
  exact Framing.hash_adrs_slice seed
    ⟨statelessAddressBytes s.position (.forsRoots s.keypair.toUInt32), rfl⟩ _

/-- Stateless framing uses the stateful root. Each FORS opening and root
comes from the same forest of packed SHA-256 calls. -/
def stateless (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (f : Bytes) (rand : Option Node) : Bytes :=
  let pk := k.publicKey
  let r := truncate16 (Message.hmac k.skPrf.val ((rand.getD pk.seed).val ++ f))
  let s := selectDigest (Message.message r pk.seed pk.slRoot [] f [0,0,0,0])
  let levels := forest k w s.bottom
  let openings := s.indices.flatMap fun i =>
    forsValue k w s.bottom i :: Chains.siblings levels 0 i Params.forsHeight
  let roots := s.indices.map fun i => Chains.read (levels Params.forsHeight) (i / 8192)
  let m := forestKey pk.seed s.bottom roots
  let ht := layers k w cache m s.sites
  255 :: (r.val ++ (openings.flatMap Subtype.val ++ ht.flatMap Subtype.val))

theorem stateless_eq (k w cache) (ok : Compatible k cache) (f rand)
    (fit : 89 + f.length < 2^61) :
    stateless k w cache f rand = (Stateless.sign k f rand).bytes := by
  simp only [stateless, Message.prf_msg_sl _ _ f fit, Message.h_msg_sl k.publicKey _ f fit,
    forest_eq, Connected.packed_forest, forest_key, fors_value, Chains.fors_opening, Chains.fors_roots]
  rw [layers_eq _ _ _ ok _ _ (Hybrid.sites_valid _ _ _)]
  rfl

/-- A missing counter always selects the stateless branch. An explicitly
exhausted counter triggers fallback only at the uncached entry point. -/
def issue (k : StatefulSecretKey) (w : Buffers) (cache : Option Hybrid.Cache)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node) : Except Error Bytes :=
  let fallback := fun _ : Unit =>
    Except.ok (stateless k w cache (Message.frame ctx k.publicKey.sfRoot msg) rand)
  match counter with
  | none => fallback ()
  | some q =>
    match k.layout.select q.toNat with
    | some loc => stateful k w cache loc (Message.frame ctx k.publicKey.slRoot msg)
    | none => if cache.isSome then .error .statefulUnavailable else fallback ()

theorem exhausted (k w t msg ctx q rand) (h : k.layout.select q.toNat = none) :
    issue k w (some t) msg ctx (some q) rand = .error .statefulUnavailable := by
  simp [issue, h]

theorem issue_eq (k w cache) (ok : Compatible k cache) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (usable : cache.isSome → Hybrid.Available k counter) :
    issue k w cache msg ctx counter rand =
      Shrincs.sign msg ctx k.bytes counter rand := by
  have valid := Nat.not_lt_of_ge hc
  have sl := stateless_eq k w cache ok _ rand (Message.room ctx k.publicKey.sfRoot msg hc hm)
  have frame := fun root => Message.frame_correct ctx root msg hc hm
  cases counter with
  | none =>
    simp [issue, Shrincs.sign, sl, valid, pure, Except.pure, bind, Except.bind, parse_secretKey, frame]
  | some q =>
    cases sel : k.layout.select q.toNat with
    | none =>
      have empty : ¬ cache.isSome := fun supplied => by
        have avail := usable supplied q rfl
        simp [sel] at avail
      simp [issue, Shrincs.sign, sl, valid, pure, Except.pure, bind, Except.bind, parse_secretKey, frame,
        Option.filter, sel, empty]
    | some loc =>
      have sf := stateful_eq k w cache ok sel _ (Message.room ctx k.publicKey.slRoot msg hc hm)
      simp [issue, Shrincs.sign, sf, valid, bind, Except.bind, parse_secretKey, frame,
        Option.filter, sel, signStateful]

/-- Exact size returned by expected_signature_size on each selected path. -/
def size (l : Layout) (counter : Option UInt64) : Nat :=
  match counter.bind (fun q => l.select q.toNat) with
  | none => 5777
  | some loc => 1 + 16 + (Min.min loc.depth 64 + 7) / 8 + 2 + 512 + 16 * loc.depth

theorem stateless_size (sig : Stateless.Signature) : sig.bytes.length = 5777 := by
  simp only [Stateless.Signature.bytes, List.length_cons, List.length_append,
    nodes_length, sig.r.property, sig.fors.property, sig.ht.property]

theorem stateful_size (k : StatefulSecretKey) {q loc} (sel : k.layout.select q = some loc)
    (f sig : Bytes) (signed : signAt k loc f = .ok sig) :
    sig.length = 1 + 16 + (Min.min loc.depth 64 + 7) / 8 + 2 + 512 + 16 * loc.depth := by
  obtain ⟨path, ho⟩ := Fxmss.selected_opening_exists k.layout (WotsC.publicLeaf k) k.publicKey.seed sel
  have hp := (Fxmss.opening_correct _ _ _ _ _ _ _ ho).1
  change loc.depth = 0 + path.length at hp
  simp only [signAt, ho] at signed
  split at signed
  · rename_i counter ds hit
    have nd := (WotsC.digit_facts (WotsC.grind_sound hit)).1
    simp only [pure, Except.pure, Except.ok.injEq] at signed
    rw [← signed]
    simp only [StatefulSignature.bytes, List.length_append, List.length_cons, List.length_nil,
      nodes_length, k.layout.selected_location sel, WotsC.chains_length, nd, beBytes_length,
      Params.indexBits, (k.randomizer loc.position f).property]
    omega
  · contradiction

theorem issue_size (k w cache) (ok : Compatible k cache) {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : issue k w cache msg ctx counter rand = .ok sig) :
    sig.length = size k.layout counter := by
  have sl := stateless_eq k w cache ok _ rand (Message.room ctx k.publicKey.sfRoot msg hc hm)
  cases counter with
  | none =>
    simp only [issue, sl, Except.ok.injEq] at signed
    rw [← signed, stateless_size]
    rfl
  | some q =>
    cases sel : k.layout.select q.toNat with
    | none =>
      simp only [issue, sel, sl] at signed
      split at signed
      · contradiction
      · cases signed
        rw [stateless_size]
        simp [size, sel]
    | some loc =>
      have sf := stateful_eq k w cache ok sel _ (Message.room ctx k.publicKey.slRoot msg hc hm)
      simp only [issue, sel, sf] at signed
      rw [stateful_size k sel _ _ signed]
      simp [size, sel]

/-- Exact wire compatibility, verification under the supplied public key,
and exact signature length. No success assumption on the WOTS+C search is
needed for issue_eq. Here a byte string is required to state verification. -/
theorem issue_correct (k w cache) (ok : Compatible k cache) (valid : k.Consistent)
    {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : issue k w cache msg ctx counter rand = .ok sig) :
    Shrincs.sign msg ctx k.bytes counter rand = .ok sig ∧
      verify msg sig ctx k.publicKey.bytes = true ∧ sig.length = size k.layout counter := by
  have usable : cache.isSome → Hybrid.Available k counter := by
    intro supplied q eq
    subst counter
    cases cache with
    | none => contradiction
    | some t =>
      cases sel : k.layout.select q.toNat with
      | some _ => rfl
      | none => rw [exhausted _ _ _ _ _ _ _ sel] at signed; contradiction
  have spec := (issue_eq _ _ _ ok _ _ _ _ hc hm usable).symm.trans signed
  exact ⟨spec, sign_verifies _ _ _ _ _ _ _ (parse_secretKey k) valid spec,
    issue_size _ _ _ ok hc hm signed⟩

def cachedKey (sk prf seed : Node) (l : Layout) (w : Buffers) : StatefulSecretKey × Hybrid.Cache :=
  let base : StatefulSecretKey := ⟨sk, prf, l, ⟨seed, seed, seed⟩⟩
  let t := tables base w
  let sl := Tree.read t.sl 9 9 0
  let sf := Tree.read t.sf l.depth l.depth 0
  (⟨sk, prf, l, ⟨seed, sl, sf⟩⟩, t)

theorem cached_key (sk prf seed l w) (bx : l.shape = .bx) :
    cachedKey sk prf seed l w =
      (generateKey sk prf seed l, Hybrid.makeCache (generateKey sk prf seed l)) := by
  rw [cachedKey, tables_eq]
  exact Hybrid.generate_correct _ _ _ _ bx

def uncachedKey (sk prf seed : Node) (l : Layout) (w : Buffers) : StatefulSecretKey :=
  let base : StatefulSecretKey := ⟨sk, prf, l, ⟨seed, seed, seed⟩⟩
  let sl := Merkle.value (leaf base w Hybrid.top) (xmssParent seed Hybrid.top) 9 0
  let sf := Fxmss.value l.shape (publicC base w) seed Fxmss.root l.depth
  ⟨sk, prf, l, ⟨seed, sl, sf⟩⟩

theorem uncached_key (sk prf seed l w) :
    uncachedKey sk prf seed l w = generateKey sk prf seed l := by
  let base : StatefulSecretKey := ⟨sk, prf, l, ⟨seed, seed, seed⟩⟩
  have sl := tree_root base w Hybrid.top
  change Merkle.value (leaf base w Hybrid.top) (xmssBranch seed Hybrid.top) 9 0 =
    Stateless.root seed sk at sl
  unfold uncachedKey
  dsimp only
  rw [xmss_parent, sl, publicC_eq]
  rfl

/-- Balanced, cached key generation followed by either signing branch.
The caller may provide a completely different schedule buffer for signing. -/
theorem cached_correct (sk prf seed : Node) (l : Layout) (create sign : Buffers)
    (bx : l.shape = .bx) {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : issue (cachedKey sk prf seed l create).1 sign
        (some (cachedKey sk prf seed l create).2) msg ctx counter rand = .ok sig) :
    Shrincs.sign msg ctx (generateKey sk prf seed l).bytes counter rand = .ok sig ∧
      verify msg sig ctx (cachedKey sk prf seed l create).1.publicKey.bytes = true ∧
      sig.length = size l counter := by
  rw [cached_key _ _ _ _ _ bx] at signed ⊢
  let k := generateKey sk prf seed l
  exact issue_correct k sign (some (Hybrid.makeCache k)) ⟨bx, rfl⟩
    (generateKey_consistent ..) hc hm signed

/-- Uncached BXMSS and UXMSS, including fallback on an exhausted counter. -/
theorem uncached_correct (sk prf seed : Node) (l : Layout) (create sign : Buffers)
    {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : issue (uncachedKey sk prf seed l create) sign none msg ctx counter rand = .ok sig) :
    Shrincs.sign msg ctx (generateKey sk prf seed l).bytes counter rand = .ok sig ∧
      verify msg sig ctx (uncachedKey sk prf seed l create).publicKey.bytes = true ∧
      sig.length = size l counter := by
  rw [uncached_key] at signed ⊢
  exact issue_correct _ _ none trivial (generateKey_consistent ..) hc hm signed

/-- The two generated key pairs and corresponding signatures agree byte
for byte, even if grinding returns an error or the caller supplied no state. -/
theorem same_bytes (sk prf seed : Node) (l : Layout) (a b c d : Buffers)
    (bx : l.shape = .bx) {msg ctx counter rand}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (usable : Hybrid.Available (generateKey sk prf seed l) counter) :
    (cachedKey sk prf seed l a).1 = uncachedKey sk prf seed l b ∧
    issue (cachedKey sk prf seed l a).1 c (some (cachedKey sk prf seed l a).2)
      msg ctx counter rand =
    issue (uncachedKey sk prf seed l b) d none msg ctx counter rand := by
  rw [cached_key _ _ _ _ _ bx, uncached_key]
  let k := generateKey sk prf seed l
  have eq := issue_eq k c (some (Hybrid.makeCache k)) ⟨bx, rfl⟩ msg ctx counter rand hc hm
    (fun _ => usable)
  exact ⟨rfl, eq.trans
    (issue_eq _ _ none trivial _ _ _ _ hc hm (by simp)).symm⟩

/-- Rust's selector avoids a 64-bit shift at depth 64. The last
unbalanced leaf is the one endpoint with index zero. -/
def leafPosition (l : Layout) (q : UInt64) : Option Position :=
  match l.shape with
  | .bx =>
    if 64 ≤ l.depth ∨ q < ((1 : UInt64) <<< l.depth.toUInt64) then
      some ⟨255 - l.depth.toUInt8, q⟩
    else none
  | .ux =>
    if q.toNat = l.depth then some ⟨255 - l.depth.toUInt8, 0⟩
    else if q.toNat < l.depth then some ⟨255 - 1 - q.toNat.toUInt8, 1⟩
    else none

private theorem height_eq {d : Nat} (h : d ≤ 255) : (255 - d).toUInt8 = 255 - d.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_sub]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  change (255 - d) % 256 = (256 - d % 256 + 255) % 256
  omega

theorem leaf_position (l : Layout) (q : UInt64) :
    leafPosition l q = (l.select q.toNat).map Location.position := by
  have bound := l.depth_le
  have fits : q.toNat < 2^64 := q.toNat_lt
  cases shape : l.shape with
  | bx =>
    have threshold : (64 ≤ l.depth ∨ q < ((1 : UInt64) <<< l.depth.toUInt64)) ↔
        q.toNat < 2^l.depth := by
      by_cases hd : 64 ≤ l.depth
      · exact iff_of_true (.inl hd) (Nat.lt_of_lt_of_le fits
          (Nat.pow_le_pow_right (by decide) hd))
      · rw [or_iff_right hd, UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftLeft]
        have below := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_le hd)
        simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
        rw [show l.depth % 2^64 % 64 = l.depth by omega]
        change q.toNat < (1 * 2^l.depth) % 2^64 ↔ _
        rw [Nat.one_mul, Nat.mod_eq_of_lt below]
    simp [leafPosition, Layout.select, Layout.capacity, shape, threshold,
      Location.position, height_eq bound]
  | ux =>
    by_cases endLeaf : q.toNat = l.depth
    · simp [leafPosition, Layout.select, Layout.capacity, shape, endLeaf, Location.position,
        height_eq bound]
    by_cases early : q.toNat < l.depth
    · have height : 255 - 1 - q.toNat.toUInt8 = (255 - (q.toNat + 1)).toUInt8 := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub]
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']
        change (256 - q.toNat % 256 + 254) % 256 = (255 - (q.toNat + 1)) % 256
        omega
      simp only [leafPosition, Layout.select, Layout.capacity, shape, endLeaf, early,
        show q.toNat < l.depth + 1 by omega, ↓reduceIte, Option.map_some, Location.position, height]
      rfl
    · simp [leafPosition, Layout.select, Layout.capacity, shape, endLeaf, early,
        show ¬ q.toNat < l.depth + 1 by omega]

/-- The implementation obtains the depth from the encoded leaf height. -/
def expectedSignatureSize (l : Layout) (counter : Option UInt64) : Nat :=
  match counter.bind (leafPosition l) with
  | none => 5777
  | some p =>
    let depth := (255 - p.height).toNat
    1 + 16 + (Min.min depth 64 + 7) / 8 + 2 + 512 + depth * 16

theorem expected_size (l : Layout) (counter : Option UInt64) :
    expectedSignatureSize l counter = size l counter := by
  cases counter with
  | none => rfl
  | some q =>
    simp only [expectedSignatureSize, size, Option.bind_some, leaf_position]
    cases hs : l.select q.toNat with
    | none => rfl
    | some loc =>
      have dep := congrArg Location.depth (l.selected_location hs)
      change 255 - loc.position.height.toNat = loc.depth at dep
      have height : (255 - loc.position.height).toNat = loc.depth := by
        rw [UInt8.toNat_sub]
        have := loc.position.height.toNat_lt
        change (256 - loc.position.height.toNat + 255) % 256 = loc.depth
        omega
      simp only [Option.map_some, height, Nat.mul_comm loc.depth]

theorem signature_bounds (l : Layout) (counter : Option UInt64) :
    expectedSignatureSize l counter = 5777 ∨
      (548 ≤ expectedSignatureSize l counter ∧ expectedSignatureSize l counter ≤ 4619) := by
  rw [expected_size]
  cases counter with
  | none => exact .inl rfl
  | some q =>
    simp only [size, Option.bind_some]
    cases sel : l.select q.toNat with
    | none => exact .inl rfl
    | some loc =>
      obtain ⟨positive, limit, _⟩ := l.select_bounds sel
      right
      dsimp only
      omega

/-- A batch of stateful Passport calls cannot use an address twice under
the persistence hypotheses of Passport.State. Every successful call is
verified with the generated public key and writes exactly 660 bytes. -/
theorem reserved_correct {s t : State.Counters} {xs : List Nat}
    (run : State.Trace s xs t) (start : State.Valid s)
    (sk prf seed : Node) (create sign : Buffers) :
    (xs.map State.address).Nodup ∧ ∀ i ∈ xs, ∀ msg ctx counterRand sig,
    ctx.length ≤ 255 → msg.length ≤ Params.maxMessageBytes →
    issue (cachedKey sk prf seed State.profile create).1 sign
      (some (cachedKey sk prf seed State.profile create).2)
      msg ctx (some i.toUInt64) counterRand = .ok sig →
    verify msg sig ctx (cachedKey sk prf seed State.profile create).1.publicKey.bytes = true ∧
      sig.length = 660 := by
  refine ⟨State.fresh_positions run start, ?_⟩
  intro i hi msg ctx rand sig hc hm signed
  obtain ⟨_, verified, length⟩ := cached_correct _ _ _ _ _ _ rfl hc hm signed
  obtain ⟨ht, _, _, bound⟩ := State.trace_bound run start
  have small := Nat.lt_of_lt_of_le (bound _ hi).2 (Nat.le_trans ht.1 ht.2)
  have exactIndex : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega : i < 2^64)
  refine ⟨verified, ?_⟩
  simp only [length, size, Option.bind_some, exactIndex, State.selected small]
  rfl

end Passport.Signer

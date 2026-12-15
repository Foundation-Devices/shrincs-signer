-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT

import Passport.State
import Passport.Tree
import Passport.Chains

/-!
Wire-level refinement of the cached signer for balanced layouts. The mathematical
model uses the upstream SHRINCS addresses, hashes and signature codec. It substitutes
the two public trees, four-way counter search, FORS reductions and WOTS leaf batches
used in the benchmark. The cache hypothesis is exact node equality with generation.
An authenticated file alone is not a mathematical proof of its origin.
-/

namespace Passport.Hybrid
open Shrincs
open Shrincs.Stateless

structure Cache where
  sf : List Node
  sl : List Node

def top : Position := ⟨4, 0⟩

variable [HashSemantics]

def makeCache (k : StatefulSecretKey) : Cache :=
  let d := k.layout.depth
  let seed := k.publicKey.seed
  let sfLeaf := Tree.sfLeaf (Chains.cLeaf k) d
  let topLeaf := fun j => Chains.twKey seed k.skSeed ⟨top,j⟩
  ⟨Tree.build sfLeaf (Tree.sfBranch seed d) d d,
    Tree.build topLeaf (xmssBranch seed top) 9 9⟩

theorem sf_cache (k : StatefulSecretKey) :
    (makeCache k).sf =
    Tree.build (Tree.sfLeaf (WotsC.publicLeaf k) k.layout.depth)
      (Tree.sfBranch k.publicKey.seed k.layout.depth) k.layout.depth k.layout.depth := by
  have leaf : Chains.cLeaf k = WotsC.publicLeaf k := funext (Chains.cLeaf_correct k)
  simp only [makeCache, leaf]

theorem sl_cache (k : StatefulSecretKey) :
    (makeCache k).sl =
    Tree.build (xmssLeaf k.publicKey.seed k.skSeed top) (xmssBranch k.publicKey.seed top) 9 9 := by
  simp only [makeCache, Chains.twKey_correct]
  rfl

/-- Build both tables with dummy roots. Install their actual final nodes in
the secret/public key, as in shrincs_keygen_cached. -/
def generate (sk prf seed : Node) (l : Layout) : StatefulSecretKey × Cache :=
  let base : StatefulSecretKey := ⟨sk,prf,l,⟨seed,seed,seed⟩⟩
  let cache := makeCache base
  let sfRoot := Tree.read cache.sf l.depth l.depth 0
  let slRoot := Tree.read cache.sl 9 9 0
  (⟨sk,prf,l,⟨seed,slRoot,sfRoot⟩⟩, cache)

theorem generate_correct (sk prf seed : Node) (l : Layout) (bx : l.shape = .bx) :
    generate sk prf seed l =
      (generateKey sk prf seed l, makeCache (generateKey sk prf seed l)) := by
  let k : StatefulSecretKey := ⟨sk,prf,l,⟨seed,seed,seed⟩⟩
  have sl : Tree.read (makeCache k).sl 9 9 0 = Stateless.root seed sk := by
    rw [sl_cache, Tree.read, Tree.lookup _ _ (Nat.le_refl _) (by decide)]
    rfl
  have sf : Tree.read (makeCache k).sf l.depth l.depth 0 = k.treeRoot := by
    rw [sf_cache, Tree.read, Tree.lookup _ _ (Nat.le_refl _) (by simp)]
    change Merkle.value (Tree.sfLeaf (WotsC.publicLeaf k) l.depth)
        (Tree.sfBranch seed l.depth) l.depth 0 = Fxmss.value l.shape (WotsC.publicLeaf k) seed Fxmss.root l.depth
    rw [bx, ← Tree.sf_value _ _ (Nat.le_refl _), Nat.sub_self]
    rfl
  change (StatefulSecretKey.mk sk prf l ⟨seed,Tree.read (makeCache k).sl 9 9 0,
      Tree.read (makeCache k).sf l.depth l.depth 0⟩, makeCache k) = _
  rw [sl, sf]
  rfl

def signAtCached (k : StatefulSecretKey) (cache : Cache) (loc : Location)
    (framed : Bytes) : Except Error Bytes := do
  let p := loc.position
  let pk := k.publicKey
  let r := k.randomizer p framed
  let digest := messageHash evalHash r pk.seed pk.sfRoot p framed
  let some (counter, ds) := Chains.grind4 (WotsC.digitsAt pk.seed p digest) 0 16384
    | throw .wotsCGrindExhausted
  let path := Tree.path cache.sf k.layout.depth loc.index
  return (StatefulSignature.mk p r counter (WotsC.chains k p 0 ds) path).bytes

/-- Equality also covers the error when no WOTS+C counter succeeds. -/
theorem signAt_equiv (k : StatefulSecretKey) (bx : k.layout.shape = .bx)
    (q : Nat) (loc : Location) (ok : k.layout.select q = some loc) (f : Bytes) :
    signAtCached k (makeCache k) loc f = signAt k loc f := by
  have valid := (k.layout.select_bounds ok).2.2.1
  have pos : loc = ⟨k.layout.depth, q⟩ := by
    unfold Layout.select at ok
    split at ok
    · simp only [bx, Option.some.injEq] at ok
      exact ok.symm
    · contradiction
  subst loc
  have ho := Tree.sf_opening (WotsC.publicLeaf k) k.publicKey.seed valid
  simp only [signAtCached, signAt, Chains.grind_all, sf_cache, bx, ho]
  generalize WotsC.grind _ _ _ = opts
  cases opts with
  | none => rfl
  | some pair => rcases pair with ⟨x, y⟩; rfl

def layerLeaf (k : StatefulSecretKey) (p : Position) (j : Nat) : Node :=
  Chains.adjacent k.publicKey.seed k.skSeed p (4 * (j / 4)) (Chains.slot j)

theorem layerLeaf_eq (k : StatefulSecretKey) (p : Position) :
    layerLeaf k p = xmssLeaf k.publicKey.seed k.skSeed p := by
  funext i
  simp only [layerLeaf, Chains.adjacent_correct, Chains.slot, Nat.div_add_mod]

def layerAuth (k : StatefulSecretKey) (cache : Cache) (s : Site) : List Node :=
  if s.position.height = 4 then Tree.path cache.sl 9 s.keypair
  else Merkle.path (layerLeaf k s.position) (xmssBranch k.publicKey.seed s.position) 0 s.keypair 9

def ValidSite (s : Site) : Prop :=
  s.keypair < 512 ∧ (s.position.height = 4 → s.position = top)

theorem layerAuth_eq (k : StatefulSecretKey) (s : Site) (h : ValidSite s) :
    layerAuth k (makeCache k) s = Merkle.path
      (xmssLeaf k.publicKey.seed k.skSeed s.position) (xmssBranch k.publicKey.seed s.position)
      0 s.keypair 9 := by
  unfold layerAuth
  split
  · rename_i last
    rw [sl_cache, Tree.path_equiv _ _ (show s.keypair < 2^9 from h.1), h.2 last]
  · rw [layerLeaf_eq]

/-- Lower layers pass the computed tree root directly to the next layer. -/
def layersCached (k : StatefulSecretKey) (cache : Cache) (m : Node) : List Site → List Node
  | [] => []
  | s :: rest =>
    let sig := twValues k.publicKey.seed k.skSeed s 0 (twDigits m) ++ layerAuth k cache s
    let root := Merkle.value (layerLeaf k s.position) (xmssBranch k.publicKey.seed s.position) 9 0
    sig ++ layersCached k cache root rest

theorem layers_equiv (k : StatefulSecretKey) (m : Node) (sites : List Site)
    (valid : ∀ s ∈ sites, ValidSite s) :
    layersCached k (makeCache k) m sites = signLayers k.publicKey.seed k.skSeed m sites := by
  induction sites generalizing m with
  | nil => rfl
  | cons s rest ih =>
    have first := valid s (by simp)
    have others : ∀ x ∈ rest, ValidSite x := fun x hx => valid x (List.mem_cons_of_mem _ hx)
    rw [layersCached, signLayers, layerAuth_eq _ _ first, layerLeaf_eq,
      ih _ others, xmss_correct _ _ _ _ first.1]
    rfl

theorem sites_valid (pk : StatefulPublicKey) (r : Node) (f : Bytes) :
    ∀ s ∈ (select pk r f).sites, ValidSite s := by
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  have small : j < 5 := List.mem_range.mp hj
  have bound : (select pk r f).tree < 512^4 := Nat.mod_lt _ (by decide)
  intro last
  change j.toUInt8 = 4 at last
  have num := congrArg UInt8.toNat last
  change j % 256 = 4 at num
  have eq : j = 4 := by omega
  simp [eq, layerSite, top, Nat.div_eq_of_lt bound]

def statelessCached (k : StatefulSecretKey) (cache : Cache) (f : Bytes)
    (rand : Option Node) : Bytes :=
  let pk := k.publicKey
  let r := randomizer k.skPrf (rand.getD pk.seed) f
  let s := select pk r f
  let levels := Chains.forest pk.seed k.skSeed s.bottom
  let openings := s.indices.flatMap fun i =>
    forsSecret pk.seed k.skSeed s.bottom i :: Chains.siblings levels 0 i Params.forsHeight
  let roots := s.indices.map fun i => Chains.read (levels Params.forsHeight) (i / 8192)
  let msg := th pk.seed s.bottom.position (.forsRoots s.bottom.keypair.toUInt32)
    (roots.flatMap Subtype.val)
  let layers := layersCached k cache msg s.sites
  255 :: (r.val ++ (openings.flatMap Subtype.val ++ layers.flatMap Subtype.val))

theorem stateless_equiv (k : StatefulSecretKey) (f : Bytes) (rand : Option Node) :
    statelessCached k (makeCache k) f rand = (Stateless.sign k f rand).bytes := by
  unfold statelessCached
  dsimp only
  rw [layers_equiv _ _ _ (sites_valid _ _ _)]
  simp only [Chains.fors_opening, Chains.fors_roots]
  rfl

/-- Cached API behavior after the key/cache check. The model uses
`statefulUnavailable` for the Rust wrapper's `StateExhausted` error. -/
def cached (k : StatefulSecretKey) (cache : Cache) (msg ctx : Bytes) (ctr : Option UInt64)
    (rand : Option Node) : Except Error Bytes := do
  match ctr with
  | some q =>
    let some loc := k.layout.select q.toNat | throw .statefulUnavailable
    if ctx.length > 255 then throw .contextTooLong
    let f ← boundMessage ctx k.publicKey.slRoot msg
    signAtCached k cache loc f
  | none =>
    if ctx.length > 255 then throw .contextTooLong
    let f ← boundMessage ctx k.publicKey.sfRoot msg
    return statelessCached k cache f rand

def Available (k : StatefulSecretKey) (ctr : Option UInt64) : Prop :=
  ∀ q, ctr = some q → (k.layout.select q.toNat).isSome

theorem exhausted (k : StatefulSecretKey) (cache : Cache) (msg ctx : Bytes) (q : UInt64)
    (rand : Option Node) (h : k.layout.select q.toNat = none) :
    cached k cache msg ctx (some q) rand = .error .statefulUnavailable := by
  simp only [cached, h]
  rfl

/-- Byte equality with the BIP sign function, including all failure paths on
the shared domain. In particular, absent state requests a stateless signature. -/
theorem cached_equiv (k : StatefulSecretKey) (bx : k.layout.shape = .bx) (msg ctx : Bytes)
    (ctr : Option UInt64) (rand : Option Node) (available : Available k ctr) :
    cached k (makeCache k) msg ctx ctr rand = Shrincs.sign msg ctx k.bytes ctr rand := by
  cases ctr with
  | none =>
    by_cases hc : ctx.length > 255
    · simp [cached, Shrincs.sign, hc]
      rfl
    · cases hf : boundMessage ctx k.publicKey.sfRoot msg <;>
        simp [cached, Shrincs.sign, hc, bind, Except.bind, parse_secretKey, hf, stateless_equiv]
  | some q =>
    obtain ⟨loc, hs⟩ := Option.isSome_iff_exists.mp (available q rfl)
    by_cases hc : ctx.length > 255
    · simp [cached, Shrincs.sign, hc, hs]
      rfl
    · cases hf : boundMessage ctx k.publicKey.slRoot msg <;>
        simp [cached, Shrincs.sign, signStateful, Option.filter, hc, hs, bind, Except.bind,
          parse_secretKey, hf, signAt_equiv k bx _ _ hs]

theorem cached_verifies {k : StatefulSecretKey} {msg ctx sig : Bytes} {ctr : Option UInt64}
    {rand : Option Node} (bx : k.layout.shape = .bx) (valid : k.Consistent)
    (signed : cached k (makeCache k) msg ctx ctr rand = .ok sig) :
    verify msg sig ctx k.publicKey.bytes = true := by
  have avail : Available k ctr := by
    intro q he
    subst ctr
    cases hs : k.layout.select q.toNat with
    | some _ => rfl
    | none => rw [exhausted _ _ _ _ _ _ hs] at signed; contradiction
  rw [cached_equiv _ bx _ _ _ _ avail] at signed
  exact sign_verifies _ _ _ _ _ _ _ (parse_secretKey k) valid signed

theorem generated_verifies {sk prf seed : Node} {l : Layout} {msg ctx sig : Bytes}
    {ctr : Option UInt64} {rand : Option Node} (bx : l.shape = .bx)
    (signed : cached (generate sk prf seed l).1 (generate sk prf seed l).2
      msg ctx ctr rand = .ok sig) :
    verify msg sig ctx (generate sk prf seed l).1.publicKey.bytes = true := by
  rw [generate_correct _ _ _ _ bx] at signed ⊢
  exact cached_verifies bx (generateKey_consistent ..) signed

theorem imported_verifies {wire : Bytes} {k : StatefulSecretKey} {msg ctx sig : Bytes}
    {ctr : Option UInt64} {rand : Option Node} (bx : k.layout.shape = .bx)
    (imported : importKey wire = .ok k)
    (signed : cached k (makeCache k) msg ctx ctr rand = .ok sig) :
    verify msg sig ctx k.publicKey.bytes = true :=
  cached_verifies bx (importKey_consistent imported).2 signed

/-- End-to-end property of the benchmark's durable batch reservation protocol,
including the conversion from unbounded counters to 64-bit positions. -/
theorem reserved_verifies {s t : State.Counters} {xs : List Nat}
    (run : State.Trace s xs t) (start : State.Valid s) (sk prf seed : Node) :
    (xs.map State.address).Nodup ∧
    ∀ i ∈ xs, State.profile.select i.toUInt64.toNat = some ⟨8, i⟩ ∧
      ∀ msg ctx sig rand, cached (generate sk prf seed State.profile).1
        (generate sk prf seed State.profile).2 msg ctx (some i.toUInt64) rand = .ok sig →
          verify msg sig ctx (generate sk prf seed State.profile).1.publicKey.bytes = true := by
  refine ⟨State.fresh_positions run start, ?_⟩
  intro i hi
  obtain ⟨ht, _, _, bound⟩ := State.trace_bound run start
  have small := Nat.lt_of_lt_of_le (bound _ hi).2 (Nat.le_trans ht.1 ht.2)
  have roundtrip : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega : i < 2^64)
  refine ⟨by rw [roundtrip]; exact State.selected small, ?_⟩
  intro msg ctx sig rand signed
  exact generated_verifies rfl signed

/-- Substitution point for the optional session cache in the penultimate
layer. Its path is emitted verbatim and its root becomes the next message.
The precondition identifies an empty slot or a slot built for this tree. -/
theorem partial_layer (k : StatefulSecretKey) (s : Site)
    (penultimate : s.position.height = 3) (hj : s.keypair < 512)
    (checksum : Node → Node) (saved : Option Tree.Partial.Entry)
    (valid : saved = none ∨ saved = some (Tree.Partial.fresh (layerLeaf k s.position)
      (xmssBranch k.publicKey.seed s.position) checksum)) :
    Tree.Partial.useEntry (layerLeaf k s.position) (xmssBranch k.publicKey.seed s.position)
        checksum saved s.keypair =
      some (xmssRoot k.publicKey.seed k.skSeed s.position, layerAuth k (makeCache k) s,
        Tree.Partial.fresh (layerLeaf k s.position) (xmssBranch k.publicKey.seed s.position)
          checksum) := by
  rw [Tree.Partial.partial_correct _ _ _ valid hj]
  simp [layerAuth, penultimate, layerLeaf_eq, xmssRoot, Params.xmssHeight]

end Passport.Hybrid

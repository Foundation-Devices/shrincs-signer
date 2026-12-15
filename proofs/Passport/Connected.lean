-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Bridge
import Passport.Compression
import Passport.Packing
import Passport.Chains

/-! Connect fixed-block SHA-256 to the concrete SHRINCS instantiation.
Each call permits arbitrary stale words in the rolling schedule. -/
namespace Passport.Connected

open Shrincs Shrincs.Stateless LeanSVM.Sha256
open SHS.Equiv.SHA256.Lift
open Packing Chains

def load (v : Node) : Vector UInt32 4 :=
  let w := fun j : Nat => beU32 v.val[j]! v.val[j+1]! v.val[j+2]! v.val[j+3]!
  #v[w 0, w 4, w 8, w 12]

theorem load_correct (v : Node) : payload (load v) = v.val := by
  obtain ⟨w, hw⟩ := payload_exists v
  simp [load, hw, payload, u32ToBeBytes, decode_word]

def store (v : Vector SHA.W 4) : Node :=
  ⟨payload (v.map UInt32.ofBitVec), rfl⟩

theorem store_correct (s : State) :
    (store (SHA.top (Bridge.toState s))).val = (stateToBytes s).take 16 := by
  simp [store, SHA.top, Bridge.toState, payload]
  rfl

/-- The next iteration can consume the four register words directly,
without serializing the intermediate node. -/
theorem load_store (v : Vector SHA.W 4) :
    load (store v) = v.map UInt32.ofBitVec := by
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [load, store, payload, u32ToBeBytes] <;> exact decode_word _

/-- One round of the chain kernel, including all 64 SHA-256 rounds. -/
def compress (seed : Node) (b : Vector UInt32 16) (old : SHA.Ring) : Node :=
  let h := Bridge.toState (Cost.seedMidstate seed)
  store (SHA.short h (SHA.fromPrefix true h (toSpecBlock b) old))

def reference (seed : Node) (p : Position) (f : AddressFields) (x : Node) : Node :=
  truncate16 (evalHash (paddedSeed seed ++ packAddress p f ++ x.val))

theorem compress_correct (seed p f x old) :
    compress seed (chainBlock p f (load x)) old = reference seed p f x := by
  dsimp only [compress]
  rw [SHA.fixed_correct _ _ _ (fixed p f (load x)), ← Bridge.compress_correct]
  apply Subtype.ext
  rw [store_correct, ← chain_hash, load_correct]
  rfl

/-- One address prefix per domain and lane. Neither the chain/step
selection nor the 16-byte input is needed to compute this part. -/
def template (p : Position) (tag : UInt8) (base off : UInt32) :=
  toSpecBlock (laneBlock p tag base off 0 0 (Vector.replicate 4 0))

theorem cached_work (h p tag base off w4 last v) :
    SHA.cached h (template p tag base off) =
      SHA.cached h (toSpecBlock (laneBlock p tag base off w4 last v)) := by
  simp [SHA.cached, Fin.foldl_succ_last, template, laneBlock, toSpecBlock,
    show (3 : Fin 4).val = 3 by rfl]

theorem cached_schedule (p tag base off w4 last v old) (j : Nat) (hj : j < 4) :
    let a := template p tag base off
    let b := toSpecBlock (laneBlock p tag base off w4 last v)
    SHA.slot a old j a[j]! = SHA.slot b old j b[j]! := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [SHA.slot, SHA.term17, template, laneBlock, toSpecBlock]

def callLane (seed : Node) (p : Position) (tag : UInt8) (base off w4 last : UInt32)
    (v : Vector UInt32 4) (old : SHA.Ring) : Node :=
  let h := Bridge.toState (Cost.seedMidstate seed)
  let init := SHA.cached h (template p tag base off)
  let m := toSpecBlock (laneBlock p tag base off w4 last v)
  store (SHA.short h (SHA.rounds true m old 5 59 (SHA.restore init m[4]!)))

theorem call_lane (seed p tag base off w4 last v old) :
    callLane seed p tag base off w4 last v old =
      compress seed (laneBlock p tag base off w4 last v) old := by
  dsimp only [callLane]
  rw [cached_work _ _ _ _ _ w4 last v]
  rfl

/-- The rolling schedule holds four lanes of values from previous calls.
Here each lane may even receive a different arbitrary buffer on each round. -/
abbrev Scratch := Batch (Nat → SHA.Ring)

def wots4 (seed sk : Node) (p : Position) (prfTag hashTag : UInt8)
    (prfBase hashBase : UInt32) (offset : Batch Lane) (ids : Batch Nat)
    (scratch : Scratch) : Batch Node :=
  let call := fun (i : Lane) tag base (s r : Nat) (x : Node) =>
    callLane seed p tag base (offset i).val.toUInt32
      ((ids i).toUInt32 <<< 16) s.toUInt32 (load x) (scratch i r)
  run4 (fun i => call i prfTag prfBase 0 0 sk)
    (fun i s => call i hashTag hashBase s (s+1)) (fun _ => 15) 15

private theorem walk_eq (a b : Nat → Node → Id Node) (x y : Node) (hxy : x = y)
    (h : ∀ s, s < 15 → ∀ z, a s z = b s z) (n : Nat) (hn : n ≤ 15) :
    WotsC.walk a 0 x n = WotsC.walk b 0 y n := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [WotsC.walk_add, WotsC.walk_add b, ih (by omega)]
    rw [Nat.zero_add]
    exact h n hn (WotsC.walk b 0 x n)

/-- The two tags on the stateless path are 5 for the PRF and 0 for the chain. -/
theorem tw_lane (seed sk : Node) (site : Site) (group scratch i) :
    wots4 seed sk site.position 5 0 site.keypair.toUInt32 site.keypair.toUInt32
      (fun _ => 0) (chainId 35 group) scratch i =
    twTips4 seed sk (fun _ => site) (chainId 35 group) i := by
  have hc : chainId 35 group i < 35 := by unfold chainId; omega
  simp only [wots4, call_lane]
  rw [run4_lane, twTips4_lane, Nat.min_self]
  refine walk_eq _ _ _ _ ?_ ?_ _ (Nat.le_refl _)
  · rw [show (0 : Lane).val.toUInt32 = 0 by rfl, wots_layout _ _ _ _ 0 _ hc (by decide),
      compress_correct]
    rfl
  · intro s hs z
    rw [show (0 : Lane).val.toUInt32 = 0 by rfl, wots_layout _ _ _ _ s _ hc hs, compress_correct]
    rfl

/-- Four leaves, one chain index, and four different prefix states. -/
theorem adjacent_lane (seed sk : Node) (p : Position) (base c : Nat) (scratch i)
    (hb : base+3 < 512) (hc : c < 35) :
    wots4 seed sk p 5 0 base.toUInt32 base.toUInt32 id (fun _ => c) scratch i =
    twTips4 seed sk (fun j => ⟨p, base+j.val⟩) (fun _ => c) i := by
  simp only [wots4, call_lane]
  rw [run4_lane, twTips4_lane, Nat.min_self]
  refine walk_eq _ _ _ _ ?_ ?_ _ (Nat.le_refl _)
  · rw [id_eq, adjacent_layout _ _ _ i _ 0 _ hb hc (by decide),
      compress_correct]
    rfl
  · intro s hs z
    rw [id_eq, adjacent_layout _ _ _ i _ s _ hb hc hs, compress_correct]
    rfl

def shapeDepth (k : StatefulSecretKey) : UInt32 :=
  (k.layout.shape.tag.toNat * 2^24 + k.layout.depth.toUInt8.toNat * 2^16).toUInt32

theorem c_lane (k : StatefulSecretKey) (p : Position) (group scratch i) :
    wots4 k.publicKey.seed k.skSeed p 21 16 (shapeDepth k) 0
      (fun _ => 0) (chainId 32 group) scratch i =
    run4 (WotsC.secret k p ∘ chainId 32 group)
      (WotsC.step k p ∘ chainId 32 group) (fun _ => 15) 15 i := by
  have hc : chainId 32 group i < 35 := by unfold chainId; omega
  simp only [wots4, call_lane]
  rw [run4_lane, run4_lane, Nat.min_self]
  refine walk_eq _ _ _ _ ?_ ?_ _ (Nat.le_refl _)
  · rw [show (0 : Lane).val.toUInt32 = 0 by rfl, wots_layout _ _ _ _ 0 _ hc (by decide),
      compress_correct]
    rfl
  · intro s hs z
    rw [show (0 : Lane).val.toUInt32 = 0 by rfl, wots_layout _ _ _ _ s _ hc hs, compress_correct]
    rfl

def fors4 (seed sk : Node) (site : Site) (group : Nat) (scratch : Scratch) : Batch Node :=
  fun i =>
    let index := (4*group+i.val).toUInt32
    let call := fun tag r x => callLane seed
      site.position tag site.keypair.toUInt32 0 (index >>> 16) index (load x)
      (scratch i r)
    call 3 1 (call 6 0 sk)

theorem fors_batch (seed sk site group scratch) :
    fors4 seed sk site group scratch = leaves4 seed sk site group := by
  funext i
  simp only [fors4, call_lane]
  rw [fors_layout, compress_correct, fors_layout, compress_correct]
  rfl

theorem fors_leaf (seed sk site index scratch) :
    fors4 seed sk site (index/4) scratch (slot index) = forsLeaf seed sk site index := by
  rw [fors_batch, leaves4_lane]

def twPublicFast (seed sk : Node) (site : Site) (scratch : Nat → Scratch) : Node :=
  compressTips seed site ((List.range 35).map fun j =>
    wots4 seed sk site.position 5 0 site.keypair.toUInt32 site.keypair.toUInt32
      (fun _ => 0) (chainId 35 (j/4)) (scratch (j/4)) (slot j))

theorem tw_public (seed sk site scratch) :
    twPublicFast seed sk site scratch = twPublic seed sk site := by
  rw [← twKey_correct]
  simp only [twPublicFast, twKey, tw_lane]

def adjacentFast (seed sk : Node) (p : Position) (base : Nat)
    (scratch : Nat → Scratch) : Batch Node :=
  fun i => compressTips seed ⟨p, base+i.val⟩ ((List.range 35).map fun c =>
    wots4 seed sk p 5 0 base.toUInt32 base.toUInt32 id (fun _ => c) (scratch c) i)

theorem adjacent_public (seed sk p base scratch i) (hb : base+3 < 512) :
    adjacentFast seed sk p base scratch i = xmssLeaf seed sk p (base+i.val) := by
  rw [← adjacent_correct]
  refine congrArg (compressTips seed ⟨p, base+i.val⟩) ?_
  refine List.map_congr_left ?_
  exact fun c hc => adjacent_lane seed sk p base c (scratch c) i hb (List.mem_range.mp hc)

def cPublicFast (k : StatefulSecretKey) (loc : Location) (scratch : Nat → Scratch) : Node :=
  let tips := (List.range Params.chainCount).map fun j =>
    wots4 k.publicKey.seed k.skSeed loc.position 21 16 (shapeDepth k) 0
      (fun _ => 0) (chainId 32 (j/4)) (scratch (j/4)) (slot j)
  let data := tips.flatMap Subtype.val
  have hp : data.length = Params.chainBytes := by
    rw [nodes_length]
    simp [tips, Params.chainBytes, Params.chainCount]
  wotsPkHash evalHash k.publicKey.seed loc.position ⟨data, hp⟩

theorem c_public (k loc scratch) :
    cPublicFast k loc scratch = WotsC.publicLeaf k loc := by
  rw [← cLeaf_correct]
  simp only [cPublicFast, cLeaf, c_lane]

/-- FORS levels computed from fixed-mode PRFs and leaf hashes. -/
def packedForest (seed sk : Node) (site : Site) (scratch : Nat → Scratch) : Nat → Rows
  | 0 => fun group => fors4 seed sk site group (scratch group)
  | h+1 => parents4 (forsBranch seed site) (h+1) (packedForest seed sk site scratch h)

theorem packed_forest (seed sk site scratch) :
    packedForest seed sk site scratch = forest seed sk site := by
  funext h
  induction h with
  | zero => simp only [packedForest, forest, fors_batch]
  | succ h ih => rw [packedForest, forest, ih]

theorem packed_opening (seed sk site scratch index) :
    forsSecret seed sk site index ::
      siblings (packedForest seed sk site scratch) 0 index Params.forsHeight =
    forsOpen seed sk site index := by
  rw [packed_forest, fors_opening]

/-- One FORS tree. The path uses local row indices, whereas PRF addresses
and tree hashes use absolute indices. The selected secret is regenerated. -/
theorem packed_tree (seed sk site scratch) (tree target : Nat)
    (ht : tree < 10) (hi : target < 8192) :
    let levels := packedForest seed sk site scratch
    let idx := (tree.toUInt32 * 8192 + target.toUInt32).toNat
    (forsSecret seed sk site idx :: localAuth levels tree target 0 13,
      localNode levels tree 13 0) =
    (forsOpen seed sk site (tree*8192+target),
      Merkle.value (forsLeaf seed sk site) (forsBranch seed site) Params.forsHeight tree) := by
  dsimp only
  rw [packed_forest, local_index tree target ht hi, local_root]
  exact congrArg (fun auth => (auth, _)) (local_opening seed sk site tree target)

/-- Advance by a full block each time. Unlike the final or fixed modes the
chain state for streaming preserves all eight feed-forward words. -/
def stream (scratch : Nat → SHA.Ring) : Nat → List UInt32 → SHA.State → SHA.State
  | 0, _, h => h
  | n+1, ws, h =>
    let work := SHA.fullWork h (toSpecBlock (takeBlock ws)) (scratch n)
    stream scratch n (ws.drop 16) (SHS.Equiv.SHA256.Foldl.Sequential.addH h work)

theorem stream_correct (scratch n ws s) (h : ws.length = n*16) :
    stream scratch n ws (Bridge.toState s) =
      Bridge.toState (compressBlocks n (ws.flatMap u32ToBeBytes) s) := by
  induction n generalizing ws s with
  | zero => rfl
  | succ n ih =>
    rw [stream, SHA.streaming_correct, ← Bridge.compress_correct,
      ih _ _ (by rw [List.length_drop]; omega), compressBlocks,
      Packing.parse_block _ (by omega)]

def tipWords (tips : List Node) := tips.flatMap fun v => (load v).toList

theorem tip_words (tips : List Node) :
    (tipWords tips).flatMap u32ToBeBytes = tips.flatMap Subtype.val ∧
      (tipWords tips).length = tips.length*4 := by
  induction tips with
  | nil => exact ⟨rfl,rfl⟩
  | cons v tips ih =>
    have bytes (w : Vector UInt32 4) : w.toList.flatMap u32ToBeBytes = payload w := by
      have eq : w.toList = [w[0], w[1], w[2], w[3]] := by
        refine List.ext_getElem (by simp) ?_
        intro i hi _
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
        rcases this with rfl|rfl|rfl|rfl <;> simp
      rw [eq]
      simp [payload]
    have cons : tipWords (v::tips) = (load v).toList ++ tipWords tips := rfl
    rw [cons, List.flatMap_append, bytes, load_correct, ih.1, List.flatMap_cons,
      List.length_append, Vector.length_toList, ih.2, List.length_cons]
    exact ⟨rfl, by omega⟩

def streamKey (seed : Node) (p : Position) (base : Nat) (i : Lane) (tips : List Node)
    (scratch : Nat → SHA.Ring) : Node :=
  store (SHA.top (stream scratch 10 (keyWords p base i (tipWords tips))
    (Bridge.toState (Cost.seedMidstate seed))))

theorem stream_key (seed p base i tips scratch) (hb : base+3 < 512)
    (count : tips.length = 35) :
    streamKey seed p base i tips scratch = compressTips seed ⟨p, base+i.val⟩ tips := by
  have len : (tipWords tips).length = 140 := by rw [(tip_words tips).2, count]
  unfold streamKey
  rw [stream_correct _ _ _ _ (key_length p base i _ len)]
  apply Subtype.ext
  rw [store_correct]
  let addr := statelessAddressBytes p (.wotsPk (base+i.val).toUInt32)
  change _ = (LeanSVM.Sha256.hash (paddedSeed seed ++ addr ++ tips.flatMap Subtype.val)).take 16
  have n : Cost.blocks (paddedSeed seed ++ (addr ++ tips.flatMap Subtype.val)).length - 1 = 10 := by
    rw [List.length_append, Cost.padded_length, List.length_append, nodes_length, count,
      show addr.length = 22 by rfl]
    decide
  rw [List.append_assoc, Cost.resume_seed, n, ← (tip_words tips).1, key_padding _ _ _ _ _ hb len]

/-- One full leaf_keys batch, including streaming the 35 public chain
tips directly into the public key compression. -/
def leafKeys (seed sk : Node) (p : Position) (base : Nat)
    (scratch : Nat → Scratch) (buffers : Batch (Nat → SHA.Ring)) : Batch Node :=
  fun i => streamKey seed p base i ((List.range 35).map fun c =>
    wots4 seed sk p 5 0 base.toUInt32 base.toUInt32 id (fun _ => c) (scratch c) i) (buffers i)

theorem leaf_keys (seed sk p base scratch buffers i) (hb : base+3 < 512) :
    leafKeys seed sk p base scratch buffers i = xmssLeaf seed sk p (base+i.val) := by
  unfold leafKeys
  rw [stream_key _ _ _ _ _ _ hb (by simp)]
  exact adjacent_public _ _ _ _ _ _ hb

end Passport.Connected

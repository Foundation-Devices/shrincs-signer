-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.BridgeHash
import Passport.Compression
import Passport.Packing
import Scheme.Stateless

/-! Last-block construction for the scalar and four-lane SHA-256 helpers
in PkSeedMidstate. All blocks have exactly 64 bytes. The encoded length
includes the cached 64-byte seed block. -/
namespace Passport.Framing

open Shrincs LeanSVM.Sha256
open SHS.Equiv.SHA256.Lift

abbrev Batch (α : Type) := Fin 4 → α
abbrev Block := Vector UInt8 64

private def block (bytes : Bytes) (h : bytes.length = 64) : Block :=
  ⟨bytes.toArray, by simpa using h⟩

private theorem block_list (bytes : Bytes) h : (block bytes h).toList = bytes := by
  simp [block, Vector.toList]

/-- Scalar path. Serialize the first four words after compression. -/
def scalar (s : State) (b : Block) : Bytes :=
  let t := compressBlock s (parse16WordsRev 16 b.toList []).1
  u32ToBeBytes t.h0 ++ u32ToBeBytes t.h1 ++ u32ToBeBytes t.h2 ++ u32ToBeBytes t.h3

private theorem scalar_bytes (s : State) (b : Block) :
    scalar s b = (stateToBytes (compressBlock s (parse16WordsRev 16 b.toList []).1)).take 16 := by
  rfl

private def encode (v : Vector SHA.W 4) : Bytes :=
  v.toList.flatMap (fun w => u32ToBeBytes (UInt32.ofBitVec w))

private theorem encode_top (s : State) :
    encode (SHA.top (Bridge.toState s)) = (stateToBytes s).take 16 := by
  rfl

/-- One lane of the final-block modes. The parent path starts from
a cached address prefix. Other users start from the seed midstate. -/
def lane (parent : Bool) (s : State) (b : Block) (old : SHA.Ring) : Bytes :=
  let h := Bridge.toState s
  let m := toSpecBlock (SHS.SHA256.Impl.toU32s b)
  let work := if parent then SHA.fromPrefix false h m old else SHA.fullWork h m old
  encode (SHA.short h work)

private theorem read_words (b : Block) :
    (parse16WordsRev 16 b.toList []).1 = (SHS.SHA256.Impl.toU32s b).toList.reverse := by
  simpa using congrArg Prod.fst (Bridge.parse_block b [])

theorem lane_correct (parent : Bool) (s : State) (b : Block) (old : SHA.Ring) :
    lane parent s b old = scalar s b := by
  rw [scalar_bytes, read_words, ← encode_top, Bridge.compress_correct]
  cases parent
  · simp only [lane, Bool.false_eq_true, ↓reduceIte, SHA.final_correct]
  · simp only [lane, ↓reduceIte, SHA.parent_correct]

/-- Model of compress4_16, with independent inputs and schedule storage. -/
def compress4 (s : State) (b : Batch Block) (old : Batch SHA.Ring) : Batch Bytes :=
  fun i => lane false s (b i) (old i)

/-- The 22-byte address is followed by at most 33 bytes, leaving space for
the 0x80 byte at offset 55 and the big-endian length at offset 56. -/
def shortBlock {n : Nat} (addr : SizedBytes 22) (payload : SizedBytes n)
    (fit : n ≤ 33) : Block :=
  block (addr.val ++ payload.val ++ [0x80] ++ List.replicate (56-(22+n+1)) 0 ++
    u64ToBeBytes ((64+22+n).toUInt64 * 8)) (by
      simp [u64ToBeBytes, addr.property, payload.property]
      omega)

private theorem short_layout {n : Nat} (addr : SizedBytes 22) (payload : SizedBytes n)
    (fit : n ≤ 33) :
    (shortBlock addr payload fit).toList = Packing.tailBlock (addr.val ++ payload.val) := by
  rw [shortBlock, block_list, Packing.tailBlock, List.length_append, addr.property,
      payload.property, show 56-(22+n+1) = 55-(22+n) by omega, Nat.add_assoc 64]
  simp only [Nat.toUInt64, UInt64.ofNat_mul]
  rfl

def hashAdrsShort {n : Nat} (seed : Node) (addr : SizedBytes 22) (payload : SizedBytes n)
    (fit : n ≤ 33) : Bytes :=
  scalar (Cost.seedMidstate seed) (shortBlock addr payload fit)

theorem hash_adrs_short {n : Nat} (seed : Node) (addr : SizedBytes 22) (payload : SizedBytes n)
    (fit : n ≤ 33) :
    hashAdrsShort seed addr payload fit =
      (LeanSVM.Sha256.hash (paddedSeed seed ++ addr.val ++ payload.val)).take 16 := by
  rw [hashAdrsShort, scalar_bytes, short_layout, List.append_assoc, Packing.short_hash]
  rw [List.length_append, addr.property, payload.property]
  omega

def hashAdrsShort4 {n : Nat} (seed : Node) (addr : Batch (SizedBytes 22))
    (payload : Batch (SizedBytes n)) (fit : n ≤ 33) (old : Batch SHA.Ring) : Batch Bytes :=
  compress4 (Cost.seedMidstate seed) (fun i => shortBlock (addr i) (payload i) fit) old

theorem hash_adrs_short4 {n : Nat} (seed : Node) (addr : Batch (SizedBytes 22))
    (payload : Batch (SizedBytes n)) (fit : n ≤ 33) (old : Batch SHA.Ring) (i : Fin 4) :
    hashAdrsShort4 seed addr payload fit old i =
      (LeanSVM.Sha256.hash (paddedSeed seed ++ (addr i).val ++ (payload i).val)).take 16 := by
  unfold hashAdrsShort4 compress4
  rw [lane_correct]
  exact hash_adrs_short seed (addr i) (payload i) fit

/-- Resume after the cached block. This covers the longer WOTS public
keys and FORS roots as well as tails that need a second padding block. -/
def hashAdrsSlice (seed : Node) (addr : SizedBytes 22) (payload : Bytes) : Bytes :=
  let tail := addr.val ++ payload
  let total := 64 + tail.length
  let used := (tail.length + 1) % 64
  let zeros := if used ≤ 56 then 56 - used else 120 - used
  let rest := tail ++ [0x80] ++ List.replicate zeros 0 ++ u64ToBeBytes (total.toUInt64 * 8)
  (stateToBytes (compressBlocks (rest.length / 64) rest (Cost.seedMidstate seed))).take 16

theorem hash_adrs_slice (seed : Node) (addr : SizedBytes 22) (payload : Bytes) :
    hashAdrsSlice seed addr payload =
      (LeanSVM.Sha256.hash (paddedSeed seed ++ addr.val ++ payload)).take 16 := by
  rw [List.append_assoc, Cost.resume_seed, Cost.blocks_eq_compressions]
  have resume (xs : Bytes) :
      (pad (paddedSeed seed ++ xs)).length / 64 - 1 =
        ((pad (paddedSeed seed ++ xs)).drop 64).length / 64 := by
    rw [List.length_drop]
    omega
  rw [resume]
  simp only [hashAdrsSlice, pad, List.append_assoc, List.length_append, Cost.padded_length,
    List.drop_left' (Cost.padded_length seed), Nat.toUInt64, UInt64.ofNat_mul]
  rw [show (64 + (addr.val.length + payload.length) + 1) % 64 =
           (addr.val.length + payload.length + 1) % 64 by omega]
  rfl

/-- All three addressed helpers share the FIPS SHA-256 digest. -/
theorem slice_fips (seed : Node) (addr : SizedBytes 22) (payload : Bytes)
    (fit : 86 + payload.length < 2^61) :
    hashAdrsSlice seed addr payload =
      (SHS.SHA256.Impl.sha256 ⟨(paddedSeed seed ++ addr.val ++ payload).toArray⟩).toList.take 16 := by
  rw [hash_adrs_slice]
  have h := Bridge.hash_bytes ⟨(paddedSeed seed ++ addr.val ++ payload).toArray⟩ (by
    simp only [ByteArray.size, List.size_toArray, List.length_append, Cost.padded_length,
      addr.property]
    exact fit)
  exact congrArg (List.take 16) h

theorem short_as_slice {n : Nat} (seed : Node) (addr : SizedBytes 22) (payload : SizedBytes n)
    (fit : n ≤ 33) :
    hashAdrsShort seed addr payload fit = hashAdrsSlice seed addr payload.val := by
  rw [hash_adrs_short, hash_adrs_slice]

/-- Both tree children fill bytes 22 through 53. This covers the 944-bit
parent input, including the cached address mode in the FORS tree. -/
def parentLane (seed : Node) (p : Position) (f : AddressFields) (left right : Node)
    (old : SHA.Ring) : Bytes :=
  lane true (Cost.seedMidstate seed) (shortBlock (n := 32) ⟨packAddress p f, rfl⟩
    ⟨left.val ++ right.val, by rw [List.length_append, left.property, right.property]⟩
    (by decide)) old

theorem parent_lane (seed : Node) (p : Position) (f : AddressFields) (left right : Node)
    (old : SHA.Ring) :
    parentLane seed p f left right old =
      (LeanSVM.Sha256.hash (paddedSeed seed ++ packAddress p f ++ (left.val ++ right.val))).take 16 := by
  rw [parentLane, lane_correct]
  exact hash_adrs_short (n := 32) seed ⟨packAddress p f, rfl⟩
    ⟨left.val ++ right.val, by rw [List.length_append, left.property, right.property]⟩ (by decide)

theorem fors_parent (seed : Node) (site : Stateless.Site) (h j : Nat) (l r : Node) (old : SHA.Ring) :
    parentLane seed site.position
      (StatelessRole.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32).fields l r old =
      (Stateless.forsBranch seed site h j l r).val := by
  rw [parent_lane]
  rfl

theorem stateless_short {n : Nat} (seed : Node) (p : Position) (role : StatelessRole)
    (payload : SizedBytes n) (fit : n ≤ 33) :
    hashAdrsShort seed ⟨statelessAddressBytes p role, rfl⟩ payload fit =
      (Stateless.th seed p role payload.val).val := by
  rw [hash_adrs_short]
  rfl

/-- Height, big-endian index and SF_WOTS_C_GRIND. -/
def grindPrefix (p : Position) : Bytes :=
  [p.height] ++ u64ToBeBytes p.index ++ [22]

theorem grind_prefix (p : Position) :
    grindPrefix p = (addressBytes p .grind).take 10 := by rfl

/-- The first 42 bytes hold the prefix and digest. Bytes 42..50 stay
zero, bytes 50..52 hold the counter, and byte 52 starts SHA padding.
The length is 116 bytes, encoded as 928 bits. -/
def grindBlock (p : Position) (d : Digest) (c : UInt16) : Block :=
  block (grindPrefix p ++ d.val ++ List.replicate 8 (0 : UInt8) ++
    [(c >>> 8).toUInt8, c.toUInt8, 0x80, 0, 0, 0] ++ u64ToBeBytes (116 * 8))
    (by simp [grindPrefix, u64ToBeBytes, d.property])

private def grindTail (p : Position) (d : Digest) (c : UInt16) :=
  (addressBytes p .grind).take 10 ++ d.val ++ List.replicate 8 (0 : UInt8) ++
    [(c >>> 8).toUInt8, c.toUInt8]

private theorem grind_len (p : Position) (d : Digest) (c : UInt16) :
    (grindTail p d c).length = 52 := by
  simp [grindTail, ← grind_prefix, grindPrefix, u64ToBeBytes, d.property]

private theorem grind_layout (p : Position) (d : Digest) (c : UInt16) :
    (grindBlock p d c).toList = Packing.tailBlock (grindTail p d c) := by
  rw [grindBlock, block_list, Packing.tailBlock, grind_len, grind_prefix]
  simp only [grindTail, List.append_assoc]
  rfl

def hashGrind (seed : Node) (p : Position) (d : Digest) (c : UInt16) : Bytes :=
  scalar (Cost.seedMidstate seed) (grindBlock p d c)

theorem hash_grind (seed : Node) (p : Position) (d : Digest) (c : UInt16) :
    hashGrind seed p d c = (Id.run (grindHash sha256 seed p d c)).val := by
  have frame : grindInput seed p d c = paddedSeed seed ++ grindTail p d c := by
    simp only [grindInput, grindTail, List.append_assoc]
  change hashGrind seed p d c = (LeanSVM.Sha256.hash (grindInput seed p d c)).take 16
  rw [hashGrind, scalar_bytes, grind_layout, frame, Packing.short_hash]
  rw [grind_len]
  decide

def hashGrind4 (seed : Node) (p : Position) (d : Digest) (first : UInt16)
    (old : Batch SHA.Ring) : Batch Bytes :=
  compress4 (Cost.seedMidstate seed) (fun i => grindBlock p d (first + i.val.toUInt16)) old

/-- Rust steps from 0 through 65532 by four. In particular, the last
lane of the last batch reaches 65535 without wrapping around. -/
theorem counter_exact (first : UInt16) (fit : first.toNat ≤ 65532) (i : Fin 4) :
    (first + i.val.toUInt16).toNat = first.toNat + i.val := by
  rw [UInt16.toNat_add, Nat.toUInt16, UInt16.toNat_ofNat']
  omega

theorem hash_grind4 (seed : Node) (p : Position) (d : Digest) (first : UInt16)
    (fit : first.toNat ≤ 65532) (old : Batch SHA.Ring) (i : Fin 4) :
    hashGrind4 seed p d first old i =
      (Id.run (grindHash sha256 seed p d (first.toNat + i.val).toUInt16)).val := by
  have counter : first + i.val.toUInt16 = (first.toNat + i.val).toUInt16 := by
    apply UInt16.toNat_inj.mp
    rw [counter_exact first fit i, Nat.toUInt16, UInt16.toNat_ofNat']
    omega
  simp only [hashGrind4, compress4, lane_correct, counter]
  exact hash_grind seed p d _

/-- Rust extracts the high nibble first and tests the sum of all
32 nibbles before accepting the counter. -/
def candidate (digest : Bytes) : Option (List Nat) :=
  let ds := digest.flatMap (fun b : UInt8 => [(b >>> 4).toNat, (b &&& 0x0f).toNat])
  if ds.sum = 240 then some ds else none

theorem candidate_correct (x : Node) : candidate x.val = wotsDigits x := by
  have lo (b : UInt8) : (b &&& 0x0f).toNat = b.toNat % 16 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  have hi (b : UInt8) : (b >>> 4).toNat = b.toNat / 16 := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  simp only [candidate, hi, lo, wotsDigits, Params.targetSum]
  rfl

theorem digits_at (seed : Node) (p : Position) (d : Digest) (c : UInt16) :
    candidate (hashGrind seed p d c) = WotsC.digitsAt seed p d c := by
  rw [hash_grind, candidate_correct]
  rfl

theorem digits_at4 (seed : Node) (p : Position) (d : Digest) (first : UInt16)
    (fit : first.toNat ≤ 65532) (old : Batch SHA.Ring) (i : Fin 4) :
    candidate (hashGrind4 seed p d first old i) =
      WotsC.digitsAt seed p d (first.toNat + i.val).toUInt16 := by
  rw [hash_grind4 seed p d first fit, candidate_correct]
  rfl

end Passport.Framing

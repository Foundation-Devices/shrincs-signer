-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Schedule
import Proofs.SeedMidstate

/-! From public seed, address and 16-byte node to the second SHA-256
compression block, including the split across 16-bit word boundaries.
The output uses the address encodings from the upstream SHRINCS model. -/
namespace Passport.Packing
open Shrincs LeanSVM.Sha256
open SHS.Equiv.SHA256.Lift

private theorem be_nat (a b c d : UInt8) : (beU32 a b c d).toNat =
    2^24 * a.toNat + (2^16 * b.toNat + (2^8 * c.toNat + d.toNat)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  rw [Nat.two_pow_add_eq_or_of_lt (i := 24) (by omega) a.toNat,
      Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) b.toNat,
      Nat.two_pow_add_eq_or_of_lt (i := 8) hd c.toNat]
  simp [beU32, Nat.shiftLeft_eq, Nat.or_assoc]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat*16777216 < 4294967296),
      Nat.mod_eq_of_lt (by omega : b.toNat*65536 < 4294967296),
      Nat.mod_eq_of_lt (by omega : c.toNat*256 < 4294967296),
      Nat.mul_comm a.toNat, Nat.mul_comm b.toNat, Nat.mul_comm c.toNat]

theorem encode_word (a b c d : UInt8) :
    u32ToBeBytes (beU32 a b c d) = [a,b,c,d] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp [u32ToBeBytes, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow, be_nat]
  omega

theorem decode_word (x : UInt32) :
    beU32 (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8 = x := by
  apply UInt32.toNat_inj.mp
  rw [be_nat]
  have hx := x.toNat_lt
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-- Low half of x followed by high half of y. This is the effective
32-bit value after VSHL and VSRI #16 in one NEON lane. -/
def splice (x y : UInt32) := (x <<< 16) ||| (y >>> 16)

theorem splice_nat (x y : UInt32) :
    (splice x y).toNat = 2^16 * (x.toNat % 65536) + y.toNat / 65536 := by
  have hy := y.toNat_lt
  rw [Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) (x.toNat % 65536)]
  simp [splice, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact congrArg (· ||| (y.toNat / 65536)) (by omega)

theorem splice_be (x y : UInt32) :
    beU32 (x >>> 8).toUInt8 x.toUInt8 (y >>> 24).toUInt8 (y >>> 16).toUInt8 = splice x y := by
  have hy := y.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [be_nat, splice_nat]
  simp [Nat.shiftRight_eq_div_pow]
  omega

def payload (v : Vector UInt32 4) : Bytes :=
  u32ToBeBytes v[0] ++ u32ToBeBytes v[1] ++ u32ToBeBytes v[2] ++ u32ToBeBytes v[3]

private theorem decompose_word (xs : Bytes) (h : 4 ≤ xs.length) :
    ∃ w rest, xs = u32ToBeBytes w ++ rest ∧ xs.length = 4 + rest.length := by
  match xs with
  | a::b::c::d::rest =>
    refine ⟨beU32 a b c d, rest, ?_, ?_⟩
    · rw [encode_word]; rfl
    · simp; omega
  | [] | [_] | [_,_] | [_,_,_] => simp at h

theorem payload_exists (x : Node) : ∃ v, x.val = payload v := by
  have len := x.property
  obtain ⟨a, x₁, ha, la⟩ := decompose_word x.val (by omega)
  obtain ⟨b, x₂, hb, lb⟩ := decompose_word x₁ (by omega)
  obtain ⟨c, x₃, hc, lc⟩ := decompose_word x₂ (by omega)
  obtain ⟨d, x₄, hd, ld⟩ := decompose_word x₃ (by omega)
  have empty : x₄ = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨#v[a, b, c, d], ?_⟩
  rw [ha, hb, hc, hd, empty, List.append_nil]
  rfl

def chainBlock (p : Position) (f : AddressFields) (v : Vector UInt32 4) : Vector UInt32 16 :=
  let t := p.index
  #v[beU32 p.height (t >>> 56).toUInt8 (t >>> 48).toUInt8 (t >>> 40).toUInt8,
     beU32 (t >>> 32).toUInt8 (t >>> 24).toUInt8 (t >>> 16).toUInt8 (t >>> 8).toUInt8,
     beU32 t.toUInt8 f.tag (f.w1 >>> 24).toUInt8 (f.w1 >>> 16).toUInt8,
     splice f.w1 f.w2, splice f.w2 f.w3, splice f.w3 v[0],
     splice v[0] v[1], splice v[1] v[2], splice v[2] v[3],
     (v[3] <<< 16) ||| 0x8000, 0, 0, 0, 0, 0, 816]

theorem fixed (p f v) : Passport.SHA.Fixed (toSpecBlock (chainBlock p f v)) where
  length := by simp [toSpecBlock, chainBlock]
  zeros := by
    intro i lo hi
    have h : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [toSpecBlock, chainBlock]

/-- Byte padding for the last block of any one-block tail in
`hash_adrs_short`, `hash_adrs_short4`, `hash_grind` or `hash_grind4`. -/
def tailBlock (tail : Bytes) : Bytes :=
  tail ++ [0x80] ++ List.replicate (55-tail.length) 0 ++
    u64ToBeBytes ((64+tail.length)*8).toUInt64

theorem short_hash (seed : Node) (tail : Bytes) (h : tail.length ≤ 55) :
    LeanSVM.Sha256.hash (paddedSeed seed ++ tail) =
      stateToBytes (compressBlock (Cost.seedMidstate seed)
        (parse16WordsRev 16 (tailBlock tail) []).1) := by
  rw [Cost.resume_seed seed tail]
  have count : Cost.blocks (paddedSeed seed ++ tail).length - 1 = 1 := by
    simp only [Cost.blocks, List.length_append, Cost.padded_length]
    omega
  have layout : (pad (paddedSeed seed ++ tail)).drop 64 = tailBlock tail := by
    unfold pad tailBlock
    simp only [List.length_append, Cost.padded_length, List.append_assoc,
      List.drop_left' (Cost.padded_length seed)]
    rw [ite_eq_left (by omega), show 56 - (64 + tail.length + 1) % 64 = 55 - tail.length by omega]
  rw [count, layout]
  rfl

/-- The reversed list is the representation expected by LeanSVM's compressor. -/
theorem chain_parse (p f v) :
    parse16WordsRev 16 (tailBlock (packAddress p f ++ payload v)) [] =
      ((chainBlock p f v).toList.reverse, []) := by
  have len : (packAddress p f ++ payload v).length = 38 := rfl
  unfold tailBlock
  rw [len]
  have endWord (x : UInt32) : beU32 (x >>> 8).toUInt8 x.toUInt8 128 0 =
      (x <<< 16) ||| 0x8000 := splice_be x 0x80000000
  simp [chainBlock, ← splice_be, List.reverse_cons, packAddress, Position.bytes,
    payload, u32ToBeBytes, u64ToBeBytes, parse16WordsRev, endWord]
  decide

theorem chain_hash (seed : Node) (p f v) :
    LeanSVM.Sha256.hash (paddedSeed seed ++ packAddress p f ++ payload v) =
      stateToBytes (compressBlock (Cost.seedMidstate seed)
        (chainBlock p f v).toList.reverse) := by
  rw [List.append_assoc, short_hash, chain_parse]
  exact Nat.le_of_lt (by change 38 < 55; decide)

/-- Words consumed by one lane of chain_tips4. The offset is zero except
when processing four adjacent keypairs, in which case it is the lane number. -/
def laneBlock (p : Position) (tag : UInt8) (base offset word4 last : UInt32)
    (v : Vector UInt32 4) : Vector UInt32 16 :=
  let t := p.index
  #v[beU32 p.height (t >>> 56).toUInt8 (t >>> 48).toUInt8 (t >>> 40).toUInt8,
     beU32 (t >>> 32).toUInt8 (t >>> 24).toUInt8 (t >>> 16).toUInt8 (t >>> 8).toUInt8,
     beU32 t.toUInt8 tag (base >>> 24).toUInt8 (base >>> 16).toUInt8,
     (base <<< 16) + (offset <<< 16), word4, splice last v[0],
     splice v[0] v[1], splice v[1] v[2], splice v[2] v[3],
     (v[3] <<< 16) ||| 0x8000, 0, 0, 0, 0, 0, 816]

private theorem splice_small (x : UInt32) (y : Nat) (hy : y < 65536) :
    splice x y.toUInt32 = x <<< 16 := by
  apply UInt32.toNat_inj.mp
  rw [splice_nat]
  simp [Nat.shiftLeft_eq]
  omega

/-- Covers both WOTS domains, including the shape and depth encoded in
the high half of the stateful PRF's first address field. -/
theorem wots_layout (p tag base) (c s : Nat) (v) (hc : c < 35) (hs : s < 15) :
    laneBlock p tag base 0 (c.toUInt32 <<< 16) s.toUInt32 v =
      chainBlock p ⟨tag, base, c.toUInt32, s.toUInt32⟩ v := by
  simp [laneBlock, chainBlock, splice_small base c (by omega),
    splice_small c.toUInt32 s (by omega)]

/-- Every XMSS keypair is below 512. Adding the lane offset to the high
half of word 3 cannot affect word 2. Includes tag 1 and c=s=0 for the
first four words of the streaming WOTS public-key compression. -/
theorem adjacent_layout (p tag) (base : Nat) (lane : Fin 4) (c s : Nat) (v)
    (hb : base + 3 < 512) (hc : c < 35) (hs : s < 15) :
    laneBlock p tag base.toUInt32 lane.val.toUInt32 (c.toUInt32 <<< 16) s.toUInt32 v =
      chainBlock p ⟨tag, (base+lane.val).toUInt32, c.toUInt32, s.toUInt32⟩ v := by
  have fixed (n : Nat) (hn : n < 512) :
      (n.toUInt32 >>> 24).toUInt8 = 0 ∧ (n.toUInt32 >>> 16).toUInt8 = 0 := by
    simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]
    omega
  have add : (base.toUInt32 <<< 16) + (lane.val.toUInt32 <<< 16) =
      (base+lane.val).toUInt32 <<< 16 := by
    apply UInt32.toNat_inj.mp
    simp [Nat.shiftLeft_eq]
    omega
  simp only [laneBlock, chainBlock, add, fixed base (by omega),
    fixed (base+lane.val) (by omega), splice_small (base+lane.val).toUInt32 c (by omega),
    splice_small c.toUInt32 s (by omega)]

/-- FORS indices go up to 81919. Both halves of the index matter. -/
theorem fors_layout (p tag base) (index : UInt32) (v) :
    laneBlock p tag base 0 (index >>> 16) index v =
      chainBlock p ⟨tag, base, 0, index⟩ v := by
  simp [laneBlock, chainBlock, splice]

/-- The address ends two bytes into a word. Carry the low half of the
previous word forward, even across a 16-word block boundary. -/
def streamTips (carry : UInt32) : List UInt32 → List UInt32
  | [] => [(carry <<< 16) ||| 0x8000]
  | w :: ws => splice carry w :: streamTips w ws

private def low (x : UInt32) : Bytes := [(x >>> 8).toUInt8, x.toUInt8]

theorem stream_tips (carry ws) :
    (streamTips carry ws).flatMap u32ToBeBytes =
      low carry ++ ws.flatMap u32ToBeBytes ++ [0x80, 0] := by
  induction ws generalizing carry with
  | nil =>
    have final : beU32 (carry >>> 8).toUInt8 carry.toUInt8 128 0 =
        (carry <<< 16) ||| 0x8000 := splice_be carry 0x80000000
    rw [streamTips, ← final, List.flatMap_cons, encode_word]
    rfl
  | cons w ws ih =>
    rw [streamTips, List.flatMap_cons, ← splice_be, encode_word, ih, List.flatMap_cons]
    rfl

def pkHeader (p : Position) (base : Nat) (lane : Fin 4) : List UInt32 :=
  (laneBlock p 1 base.toUInt32 lane.val.toUInt32 0 0 (Vector.replicate 4 0)).toList.take 5

theorem header_bytes (p base lane) (hb : base+3 < 512) :
    (pkHeader p base lane).flatMap u32ToBeBytes ++ low 0 =
      statelessAddressBytes p (.wotsPk (base+lane.val).toUInt32) := by
  have eq := adjacent_layout p 1 base lane 0 0 (Vector.replicate 4 0) hb (by decide) (by decide)
  unfold pkHeader
  change laneBlock p 1 base.toUInt32 lane.val.toUInt32 0 0 _ = _ at eq
  rw [eq]
  simp [chainBlock, ← splice_be, encode_word, statelessAddressBytes, packAddress,
    StatelessRole.fields, Position.bytes, low]
  simp [u64ToBeBytes, u32ToBeBytes]

/-- WOTS-TW public-key compression. The nine complete blocks leave six
data bytes. Word 1 in the final block includes 0x8000 after those bytes. -/
def keyWords (p : Position) (base : Nat) (lane : Fin 4) (ws : List UInt32) :=
  pkHeader p base lane ++ streamTips 0 ws ++ List.replicate 13 0 ++ [5168]

theorem key_length (p base lane ws) (h : ws.length = 140) :
    (keyWords p base lane ws).length = 10*16 := by
  have head : (pkHeader p base lane).length = 5 := rfl
  have count (xs : List UInt32) (carry : UInt32) : (streamTips carry xs).length = xs.length+1 := by
    induction xs generalizing carry with
    | nil => rfl
    | cons x xs ih => rw [streamTips, List.length_cons, ih, List.length_cons]
  simp [keyWords, head, count, h]

theorem key_padding (seed p base lane ws) (hb : base+3 < 512) (h : ws.length = 140) :
    let addr := statelessAddressBytes p (.wotsPk (base+lane.val).toUInt32)
    (pad (paddedSeed seed ++ (addr ++ ws.flatMap u32ToBeBytes))).drop 64 =
      (keyWords p base lane ws).flatMap u32ToBeBytes := by
  have len (xs : List UInt32) : (xs.flatMap u32ToBeBytes).length = xs.length*4 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 4 + xs.length*4 = _
      omega
  dsimp only
  have alen : (statelessAddressBytes p (.wotsPk (base+lane.val).toUInt32)).length = 22 := rfl
  simp only [pad, List.length_append, Cost.padded_length, alen, len, h,
    List.append_assoc, List.drop_left' (Cost.padded_length seed), keyWords, List.flatMap_append,
    stream_tips]
  rw [← header_bytes p base lane hb]
  simp only [List.append_assoc]
  rfl

private theorem parse_words (n : Nat) (ws acc : List UInt32) (h : n ≤ ws.length) :
    parse16WordsRev n (ws.flatMap u32ToBeBytes) acc =
      ((ws.take n).reverse ++ acc, (ws.drop n).flatMap u32ToBeBytes) := by
  induction n generalizing ws acc with
  | zero => rfl
  | succ n ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      rw [List.flatMap_cons]
      simp only [u32ToBeBytes, List.cons_append, List.nil_append, parse16WordsRev,
        decode_word, List.take_succ_cons, List.reverse_cons, List.drop_succ_cons,
        List.append_assoc]
      exact ih ws (w::acc) (by simpa using h)

def takeBlock (ws : List UInt32) : Vector UInt32 16 :=
  Vector.ofFn fun i => ws[i.val]!

theorem parse_block (ws : List UInt32) (h : 16 ≤ ws.length) :
    parse16WordsRev 16 (ws.flatMap u32ToBeBytes) [] =
      ((takeBlock ws).toList.reverse, (ws.drop 16).flatMap u32ToBeBytes) := by
  have eq : (takeBlock ws).toList = ws.take 16 := by
    refine List.ext_getElem (by simp [List.length_take_of_le h]) ?_
    intro j hj _
    have bound : j < 16 := by simpa using hj
    simp [takeBlock, List.getElem?_eq_getElem (by omega : j < ws.length)]
  rw [parse_words _ _ _ h, List.append_nil, eq]

end Passport.Packing

-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.BridgeHash
import Scheme.Stateless

/-! The message and HMAC call sites in src/shrincs.rs. Model each
`update` by appending bytes in order. Show that the concrete SHA-256
inputs are in range and yield the SHRINCS outputs, including the different
key padding and root binding on the two signature paths. -/
namespace Passport.Message
open Shrincs

/-- The context-length byte is followed by the context, the root of the
*other* component, then the message. -/
def frame (ctx : Bytes) (root : Node) (msg : Bytes) : Bytes :=
  [0, ctx.length.toUInt8] ++ ctx ++ root.val ++ msg

theorem frame_correct (ctx : Bytes) (root : Node) (msg : Bytes)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes) :
    boundMessage ctx root msg = .ok (frame ctx root msg) := by
  simp [frame, boundMessage, Nat.not_lt_of_ge hc, Nat.not_lt_of_ge hm]

/-- The longest inner hash is the stateful PRF. It prepends the 64-byte
HMAC pad, the 16-byte public seed and the 9-byte leaf position. -/
theorem room (ctx : Bytes) (root : Node) (msg : Bytes)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes) :
    89 + (frame ctx root msg).length < 2^61 := by
  simp [frame, root.property]
  unfold Params.maxMessageBytes at hm
  omega

def digest (xs : Bytes) : Digest :=
  ⟨(SHS.SHA256.Impl.sha256 ⟨xs.toArray⟩).toList, Vector.length_toList⟩

theorem digest_correct (xs : Bytes) (fit : xs.length < 2 ^ 61) :
    digest xs = evalHash xs := by
  apply Subtype.ext
  have eq := Bridge.hash_bytes ⟨xs.toArray⟩ (by simpa [ByteArray.size] using fit)
  exact eq.symm

/-- Start with a 64-byte array filled with the pad byte. XOR the key
into its first key.length positions. -/
def keyed (pad : UInt8) (key : Bytes) : Bytes :=
  key.map (· ^^^ pad) ++ List.replicate (64 - key.length) pad

def hmac (key input : Bytes) : Digest :=
  let inner := digest (keyed 0x36 key ++ input)
  digest (keyed 0x5c key ++ inner.val)

private theorem keyed_length (pad : UInt8) (key : Bytes) (h : key.length ≤ 64) :
    (keyed pad key).length = 64 := by
  simp [keyed]
  omega

theorem hmac_correct (key input : Bytes) (hk : key.length ≤ 64)
    (fit : 64 + input.length < 2^61) :
    hmac key input =
      let inner := evalHash (keyed 0x36 key ++ input)
      evalHash (keyed 0x5c key ++ inner.val) := by
  have outer (d : Digest) : digest (keyed 0x5c key ++ d.val) =
      evalHash (keyed 0x5c key ++ d.val) := by
    apply digest_correct
    rw [List.length_append, keyed_length _ _ hk, d.property]
    decide
  rw [hmac, outer, digest_correct]
  rw [List.length_append, keyed_length _ _ hk]
  exact fit

/-- prf_msg_sl passes only the 16-byte key to HMAC. -/
theorem prf_msg_sl (sk rand : Node) (bound : Bytes) (fit : 89 + bound.length < 2^61) :
    truncate16 (hmac sk.val (rand.val ++ bound)) = Stateless.randomizer sk rand bound := by
  rw [hmac_correct _ _ (by rw [sk.property]; decide)
    (by rw [List.length_append, rand.property]; omega)]
  simp only [Stateless.randomizer, keyed, sk.property, List.map_append,
    List.map_replicate, List.append_assoc]
  rfl

/-- prf_msg_sf instead uses an explicit 64-byte key ending in 48 FF bytes. -/
theorem prf_msg_sf (k : StatefulSecretKey) (p : Position) (bound : Bytes)
    (fit : 89 + bound.length < 2^61) :
    truncate16 (hmac (k.skPrf.val ++ List.replicate 48 (255 : UInt8))
      (k.publicKey.seed.val ++ p.bytes ++ bound)) = k.randomizer p bound := by
  have hk : (k.skPrf.val ++ List.replicate 48 (255 : UInt8)).length = 64 := by
    rw [List.length_append, k.skPrf.property, List.length_replicate]
  have pos : p.bytes.length = 9 := rfl
  rw [hmac_correct _ _ (Nat.le_of_eq hk)
    (by rw [List.length_append, List.length_append, k.publicKey.seed.property, pos]; omega)]
  simp only [StatefulSecretKey.randomizer, keyed, hk, Nat.sub_self, List.replicate_zero,
    List.append_nil, List.append_assoc]

/-- h_msg_sl and h_msg_sf both rehash the randomizer, seed and inner
digest. The final field is either a four-byte zero or the leaf position. -/
def message (r seed root : Node) (leaf bound suffix : Bytes) : Digest :=
  let inner := digest (r.val ++ seed.val ++ root.val ++ leaf ++ bound)
  digest (r.val ++ seed.val ++ inner.val ++ suffix)

private theorem message_correct (r seed root : Node) (leaf bound suffix : Bytes)
    (pos : leaf.length ≤ 9) (tag : suffix.length ≤ 9) (fit : 89 + bound.length < 2^61) :
    message r seed root leaf bound suffix =
      let inner := evalHash (r.val ++ seed.val ++ root.val ++ leaf ++ bound)
      evalHash (r.val ++ seed.val ++ inner.val ++ suffix) := by
  have outer (d : Digest) :
      digest (r.val ++ seed.val ++ d.val ++ suffix) =
        evalHash (r.val ++ seed.val ++ d.val ++ suffix) := by
    apply digest_correct
    simp only [List.length_append, r.property, seed.property, d.property]
    omega
  rw [message, outer, digest_correct]
  simp only [List.length_append, r.property, seed.property, root.property]
  omega

theorem h_msg_sf (pk : StatefulPublicKey) (r : Node) (p : Position) (bound : Bytes)
    (fit : 89 + bound.length < 2^61) :
    message r pk.seed pk.sfRoot p.bytes bound p.bytes =
      messageHash evalHash r pk.seed pk.sfRoot p bound := by
  rw [message_correct _ _ _ p.bytes _ p.bytes (Nat.le_refl 9) (Nat.le_refl 9) fit]
  rfl

theorem h_msg_sl (pk : StatefulPublicKey) (r : Node) (bound : Bytes)
    (fit : 89 + bound.length < 2^61) :
    Stateless.selectDigest (message r pk.seed pk.slRoot [] bound [0,0,0,0]) =
      Stateless.select pk r bound := by
  rw [message_correct _ _ _ _ _ _ (by decide) (by decide) fit]
  simp only [List.append_nil]
  rfl

end Passport.Message

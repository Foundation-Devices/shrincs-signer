-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Signer
import Proofs.PythonVerifier

/-!
Byte verification in the style of src/shrincs.rs. The public key parameter
is a list so malformed lengths can also be tested. The fixed-size Rust key
always has length 48. The equivalence theorem quantifies over all signature
bytes, even inputs that never arise from signing.
-/
namespace Passport.Verifier
open Shrincs

def indexLoop (xs : Bytes) (start : UInt64) : UInt64 :=
  xs.foldl (fun v b => (v <<< 8) ||| b.toUInt64) start

private theorem append_byte (v : UInt64) (b : UInt8) :
    (v <<< 8) ||| b.toUInt64 = v * 256 + b.toUInt64 := by
  have h := congrArg UInt64.ofNat (Nat.shiftLeft_add_eq_or_of_lt (i := 8) b.toNat_lt v.toNat)
  rw [UInt64.ofNat_or, UInt64.ofNat_shiftLeft _ _ (by decide), Nat.shiftLeft_eq,
    UInt64.ofNat_add, UInt64.ofNat_mul] at h
  simpa using h.symm

private theorem loop_eq (xs : Bytes) (n : Nat) :
    indexLoop xs n.toUInt64 =
      (xs.foldl (fun v b => v * 256 + b.toNat) n).toUInt64 := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ← ih, indexLoop, List.foldl_cons, append_byte]
    simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.ofNat_mul]
    rw [show b.toUInt64 = UInt64.ofNat b.toNat by simp]
    rfl

theorem index_eq (xs : Bytes) (len : xs.length ≤ 8) :
    (indexLoop xs 0).toNat = fromBytes xs := by
  have bound : fromBytes xs < 2^64 :=
    Nat.lt_of_lt_of_le (beBytes_read xs).1
      (Nat.pow_le_pow_right (n := 256) (by decide) len)
  change (indexLoop xs (0 : Nat).toUInt64).toNat = _
  rw [loop_eq]
  exact Nat.mod_eq_of_lt bound

theorem index_guard (d : Nat) (xs : Bytes) (len : xs.length ≤ 8) :
    (d < 64 && indexLoop xs 0 ≥ ((1 : UInt64) <<< d.toUInt64)) =
      (d < 64 && fromBytes xs ≥ 2^d) := by
  by_cases small : d < 64
  · simp only [small, decide_true, Bool.true_and, ge_iff_le, UInt64.le_iff_toNat_le,
      index_eq xs len, UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [show d % 2^64 % 64 = d by omega]
    have h := Nat.pow_lt_pow_right (by decide : 1 < 2) small
    change decide ((1 * 2^d) % 2^64 ≤ _) = _
    simp only [Nat.one_mul, Nat.mod_eq_of_lt h]
  · simp [small]

def parse (indicator : UInt8) (body : Bytes) : Option StatefulSignature := do
  guard (indicator != 255)
  guard (548 ≤ body.length + 1 && body.length + 1 ≤ 4619)
  let depth := (255 - indicator).toNat
  let width := (Min.min depth 64 + 7) / 8
  guard (17 + width ≤ body.length + 1)
  let index := indexLoop ((body.drop 16).take width) 0
  guard (!(depth < 64 && index ≥ ((1 : UInt64) <<< depth.toUInt64)))
  let fxmss := body.drop (16 + width)
  guard (fxmss.length == 2 + 512 + depth*16)
  let r ← (sized 16 (body.take 16)).toOption
  let counter := indexLoop (fxmss.take 2) 0
  let chains ← readNodes ((fxmss.drop 2).take 512) 32
  let path ← readNodes (fxmss.drop 514) depth
  return ⟨⟨indicator, index⟩, r, counter.toUInt16, chains, path⟩

private theorem index_word (xs : Bytes) :
    indexLoop xs 0 = (fromBytes xs).toUInt64 := loop_eq xs 0

private theorem counter_word (xs : Bytes) :
    (indexLoop xs 0).toUInt16 = (fromBytes xs).toUInt16 := by
  rw [index_word]
  simp

private theorem depth_eq (indicator : UInt8) :
    (255 - indicator).toNat = 255 - indicator.toNat := by
  rw [UInt8.toNat_sub]
  have := indicator.toNat_lt
  change (256 - indicator.toNat + 255) % 256 = _
  omega

theorem parse_eq (indicator : UInt8) (body : Bytes) :
    parse indicator body = parseStateful (indicator :: body) := by
  rw [← PythonVerifier.stateful_header]
  let d := 255 - indicator.toNat
  let w := (Min.min d 64 + 7) / 8
  have width : w ≤ 8 := by unfold w; omega
  have fits : ((body.drop 16).take w).length ≤ 8 := by rw [List.length_take]; omega
  have guardEq := index_guard d _ fits
  unfold parse PythonVerifier.stateful
  rw [depth_eq]
  simp only [show 255 - indicator.toNat = d from rfl, show (Min.min d 64 + 7) / 8 = w from rfl,
    PythonVerifier.slice, Nat.add_sub_cancel_left, guardEq, counter_word]
  simp only [index_word]
  by_cases low : 548 ≤ body.length + 1
  · have room : 17 + w ≤ body.length + 1 := by omega
    simp only [room, guard, ↓reduceIte, bind, Option.bind, pure]
  · simp [low, guard]
    rfl

/-- checked_shr(level).unwrap_or(0) is significant for UXMSS.
The ordinary UInt64 shift alone wraps its shift count at 64. -/
def ancestor (i : UInt64) (level : Nat) : UInt64 :=
  if level < 64 then i >>> level.toUInt64 else 0

theorem ancestor_eq (i : UInt64) (level : Nat) :
    (ancestor i level).toNat = i.toNat >>> level := by
  unfold ancestor
  split
  · rename_i small
    rw [UInt64.toNat_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat']
    rw [show level % 2^64 % 64 = level by omega]
  · rename_i large
    have bound := Nat.lt_of_lt_of_le i.toNat_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ level by omega))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bound]
    rfl

private theorem height_step (h : UInt8) (l : Nat) :
    h + l.toUInt8 + 1 = (h.toNat + l + 1).toUInt8 := by
  simp [Nat.toUInt8, UInt8.ofNat_add]

private theorem index_step (i : UInt64) (l : Nat) :
    ancestor i l >>> 1 = ((i.toNat >>> l) >>> 1).toUInt64 := by
  have h : UInt64.ofNat (ancestor i l >>> 1).toNat = ancestor i l >>> 1 := UInt64.ofNat_toNat
  rw [← ancestor_eq, ← h, UInt64.toNat_shiftRight]
  rfl

private theorem side (i : UInt64) :
    (i &&& 1 == 1) = decide (i.toNat % 2 = 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_and]
  rw [show i.toNat &&& (1 : UInt64).toNat = i.toNat % 2 from Nat.and_two_pow_sub_one_eq_mod i.toNat 1]
  rfl

def climb (seed : Node) (p : Position) : Nat → Node → List Node → Node
  | _, node, [] => node
  | level, node, sibling :: rest =>
    let i := ancestor p.index level
    let pos : Position := ⟨p.height + level.toUInt8 + 1, i >>> 1⟩
    let hash := Signer.parent seed pos StatefulRole.tree.fields
    let next := if i &&& 1 == 1 then hash sibling node else hash node sibling
    climb seed p (level+1) next rest

theorem climb_eq (seed p level node path) :
    climb seed p level node path = PythonVerifier.climb seed p level node path := by
  have parent (pos l r) :
      Signer.parent seed pos StatefulRole.tree.fields l r = parentHash evalHash seed pos l r :=
    Subtype.ext (Signer.parent_eq ..)
  induction path generalizing level node with
  | nil => rfl
  | cons sibling path ih =>
    simp only [climb, PythonVerifier.climb, height_step, index_step, side, ancestor_eq,
      decide_eq_true_eq, parent, ih]
    split <;> rename_i test
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]

def short (seed : Node) (p : Position) (f : AddressFields) (x : Node) : Node :=
  let addr : SizedBytes 22 := ⟨packAddress p f, rfl⟩
  ⟨Framing.hashAdrsShort seed addr x (by decide), by
    rw [Framing.hash_adrs_short]
    exact (truncate16 (evalHash (paddedSeed seed ++ addr.val ++ x.val))).property⟩

theorem short_eq (seed p f x) :
    short seed p f x = truncate16 (evalHash (paddedSeed seed ++ packAddress p f ++ x.val)) :=
  Subtype.ext (Framing.hash_adrs_short seed ⟨packAddress p f, rfl⟩ x (by decide))

def long (seed : Node) (p : Position) (f : AddressFields) (tips : List Node) : Node :=
  let addr : SizedBytes 22 := ⟨packAddress p f, rfl⟩
  let payload := tips.flatMap Subtype.val
  ⟨Framing.hashAdrsSlice seed addr payload, by
    rw [Framing.hash_adrs_slice]
    exact (truncate16 (evalHash (paddedSeed seed ++ addr.val ++ payload))).property⟩

theorem long_eq (seed p f tips) :
    long seed p f tips = truncate16 (evalHash
      (paddedSeed seed ++ packAddress p f ++ tips.flatMap Subtype.val)) :=
  Subtype.ext (Framing.hash_adrs_slice seed ⟨packAddress p f, rfl⟩ _)

def finish (seed : Node) (p : Position) (role : UInt32 → UInt32 → AddressFields)
    (i digit : Nat) (x : Node) : Node :=
  (List.range' digit (15-digit)).foldl (fun v j =>
    short seed p (role i.toUInt32 j.toUInt32) v) x

def recoverC (seed : Node) (p : Position) (m : Digest) (c : UInt16)
    (values : List Node) : Option Node := do
  let ds ← Framing.candidate (Framing.hashGrind seed p m c)
  let role := fun i j => (StatefulRole.chain i j).fields
  let tips := ((ds.zip values).zipIdx).map fun ((d, v), i) => finish seed p role i d v
  return long seed p StatefulRole.wotsPk.fields tips

theorem recoverC_eq (seed p m c values) :
    recoverC seed p m c values = PythonVerifier.recoverWots seed p m c values := by
  simp only [recoverC, Framing.digits_at, WotsC.digitsAt, wotsDigits,
    PythonVerifier.recoverWots, PythonVerifier.stateful_grind_eq, Params.targetSum]
  split
  · rename_i ok
    simp only [ok, ne_eq, not_true_eq_false, ↓reduceIte, bind, Option.bind, pure,
      long_eq, finish, short_eq]
    rfl
  · rename_i bad
    simp only [bad, ↓reduceIte]
    rfl

open Shrincs.Stateless in
def recoverTW (seed : Node) (s : Site) (m : Node) (values : List Node) : Node :=
  let role := fun i j => (StatelessRole.chain s.keypair.toUInt32 i j).fields
  let tips := (((PythonVerifier.twIndices m).zip values).zipIdx).map fun ((d, v), i) =>
    finish seed s.position role i d v
  long seed s.position (StatelessRole.wotsPk s.keypair.toUInt32).fields tips

theorem recoverTW_eq (seed s m values) :
    recoverTW seed s m values = PythonVerifier.recoverTW seed s m values := by
  simp only [recoverTW, finish, short_eq, long_eq]
  rfl

def climbAt (branch : Merkle.Branch) (index : Nat) : Nat → Node → List Node → Node
  | _, node, [] => node
  | j, node, sibling :: rest =>
    let parent := branch (j+1) (index >>> (j+1))
    let next := if (index >>> j) &&& 1 == 1 then parent sibling node else parent node sibling
    climbAt branch index (j+1) next rest

theorem climbAt_eq (branch index level node path) :
    climbAt branch index level node path = PythonVerifier.climbIndexed branch index level node path := by
  induction path generalizing level node with
  | nil => rfl
  | cons sibling rest ih =>
    have parity (i : Nat) : i &&& 1 = i % 2 := Nat.and_two_pow_sub_one_eq_mod i 1
    simp only [climbAt, PythonVerifier.climbIndexed, parity, beq_iff_eq, ih]

def roots (seed : Node) (s : Stateless.Site) : List Nat → List Node → List Node
  | i :: indices, x :: rest =>
    let role := fun h j => (StatelessRole.forsTree s.keypair.toUInt32 h j).fields
    let leaf := short seed s.position (role 0 i.toUInt32) x
    let branch := fun (h j : Nat) => Signer.parent seed s.position (role h.toUInt32 j.toUInt32)
    climbAt branch i 0 leaf (rest.take 13) :: roots seed s indices (rest.drop 13)
  | _, _ => []

theorem roots_eq (seed s indices values) :
    roots seed s indices values = PythonVerifier.pythonForsRoots seed s indices values := by
  have parent (p f l r) : Signer.parent seed p f l r =
      truncate16 (evalHash (paddedSeed seed ++ packAddress p f ++ (l.val ++ r.val))) :=
    Subtype.ext (Signer.parent_eq ..)
  have branch (p f) : Signer.parent seed p f = fun l r =>
      truncate16 (evalHash (paddedSeed seed ++ packAddress p f ++ (l.val ++ r.val))) :=
    funext fun _ => funext fun _ => parent ..
  induction indices generalizing values with
  | nil => cases values <;> rfl
  | cons i indices ih =>
    cases values with
    | nil => rfl
    | cons x rest =>
      rw [roots, PythonVerifier.pythonForsRoots, climbAt_eq, ih, short_eq]
      simp only [branch]
      rfl

def hypertree (seed : Node) : Nat → Nat → Nat → Nat → Node → List Node → Node
  | 0, _, _, _, m, _ => m
  | n+1, layer, tree, leaf, m, values =>
    let s : Stateless.Site := ⟨⟨layer.toUInt8, tree.toUInt64⟩, leaf⟩
    let v := recoverTW seed s m (values.take 35)
    let next := climbAt (Signer.xmssParent seed s.position) leaf 0 v ((values.drop 35).take 9)
    hypertree seed n (layer+1) (tree >>> 9) (tree &&& 511) next (values.drop 44)

theorem hypertree_eq (seed n layer tree leaf m values) :
    hypertree seed n layer tree leaf m values =
      PythonVerifier.hypertree seed n layer tree leaf m values := by
  induction n generalizing layer tree leaf m values with
  | zero => rfl
  | succ n ih =>
    have mask : tree &&& 511 = tree % 512 := Nat.and_two_pow_sub_one_eq_mod tree 9
    have take : (values.take 44).take 35 = values.take 35 := by rw [List.take_take]; rfl
    have drop : (values.take 44).drop 35 = (values.drop 35).take 9 := by
      rw [List.drop_take]
    rw [hypertree, ih, PythonVerifier.hypertree, mask, recoverTW_eq, climbAt_eq,
      Signer.xmss_parent, PythonVerifier.recoverXmss]
    simp only [take, drop]
    rfl

def checkSL (key : StatefulPublicKey) (f : Bytes) (s : Stateless.Signature) : Bool :=
  let d := Message.message s.r key.seed key.slRoot [] f [0,0,0,0]
  let sel := Stateless.selectDigest d
  let row := roots key.seed sel.bottom sel.indices s.fors.val
  let fpk := Signer.forestKey key.seed sel.bottom row
  (hypertree key.seed 5 0 sel.tree sel.leaf fpk s.ht.val).val == key.slRoot.val

theorem checkSL_eq (key f s) (fit : 89 + f.length < 2^61) :
    checkSL key f s = PythonVerifier.verifyStateless key f s := by
  simp only [checkSL, PythonVerifier.verifyStateless, Message.h_msg_sl _ _ _ fit,
    PythonVerifier.stateless_selection_eq, roots_eq, Signer.forest_key, hypertree_eq]
  rfl

def checkSF (key : StatefulPublicKey) (f : Bytes) (s : StatefulSignature) : Bool := Id.run do
  let p := s.position
  let m := Message.message s.randomizer key.seed key.sfRoot p.bytes f p.bytes
  let some leaf := recoverC key.seed p m s.counter s.chains | return false
  return (climb key.seed p 0 leaf s.path).val == key.sfRoot.val

def verify (msg sig ctx pk : Bytes) : Bool := Id.run do
  if ctx.length > 255 then return false
  if pk.length != 48 then return false
  let some key := StatefulPublicKey.parse pk | return false
  let indicator :: body := sig | return false
  if indicator == 255 then
    if body.length != 5776 then return false
    let some s := parseStatelessBody body | return false
    return checkSL key (Message.frame ctx key.sfRoot msg) s
  let some s := parse indicator body | return false
  return checkSF key (Message.frame ctx key.slRoot msg) s

theorem python_eq (msg sig ctx pk : Bytes) (bounded : msg.length ≤ Params.maxMessageBytes) :
    verify msg sig ctx pk = PythonVerifier.verify msg sig ctx pk := by
  by_cases hc : ctx.length > 255
  · simp [verify, PythonVerifier.verify, hc]
  by_cases hp : pk.length = 48
  · cases hk : StatefulPublicKey.parse pk with
    | none => simp [verify, PythonVerifier.verify, hc, hp, hk]
    | some key =>
      cases sig with
      | nil => simp [verify, PythonVerifier.verify, hc, hp, hk]
      | cons ind body =>
        have fit := fun root => Message.room ctx root msg (Nat.le_of_not_gt hc) bounded
        by_cases top : ind = 255
        · subst ind
          by_cases size : body.length = 5776
          · simp [verify, PythonVerifier.verify, hc, hp, hk, size, PythonVerifier.stateless_fields_eq]
            cases parseStatelessBody body with
            | none => rfl
            | some s =>
              have sl := checkSL_eq key _ s (fit key.sfRoot)
              simp only [sl]
              simp [Message.frame]
          · have bad : parseStatelessBody body = none := by
              simp [parseStatelessBody, size, guard]
            simp [verify, PythonVerifier.verify, hc, hp, hk, size, PythonVerifier.stateless_fields_eq, bad]
        · simp [verify, PythonVerifier.verify, hc, hp, hk, top, parse_eq, PythonVerifier.stateful_header]
          cases parseStateful (ind :: body) with
          | none => rfl
          | some s =>
            simp only [checkSF, Message.h_msg_sf key _ _ _ (fit key.slRoot), recoverC_eq,
              climb_eq, PythonVerifier.stateful_message_eq]
            simp [Message.frame]
            generalize PythonVerifier.recoverWots _ _ _ _ _ = recovered
            cases recovered <;> rfl
  · simp [verify, PythonVerifier.verify, hc, hp]

theorem verify_eq (msg sig ctx pk : Bytes) (bounded : msg.length ≤ Params.maxMessageBytes) :
    verify msg sig ctx pk = Shrincs.verify msg sig ctx pk :=
  (python_eq _ _ _ _ bounded).trans (PythonVerifier.verify_translation _ _ _ _ bounded)

def Accepted (msg sig ctx pk : Bytes) : Prop :=
  verify msg sig ctx pk = true ∧
  Shrincs.verify msg sig ctx pk = true ∧
  PythonVerifier.verify msg sig ctx pk = true

theorem accepted {msg sig ctx pk} (bounded : msg.length ≤ Params.maxMessageBytes)
    (verified : Shrincs.verify msg sig ctx pk = true) : Accepted msg sig ctx pk := by
  rw [Accepted, verify_eq _ _ _ _ bounded, PythonVerifier.verify_translation _ _ _ _ bounded]
  exact ⟨verified, verified, verified⟩

theorem issue_accepted (k w cache) (ok : Signer.Compatible k cache) (valid : k.Consistent)
    {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : Signer.issue k w cache msg ctx counter rand = .ok sig) :
    Accepted msg sig ctx k.publicKey.bytes ∧ sig.length = Signer.expectedSignatureSize k.layout counter := by
  obtain ⟨_, verified, len⟩ := Signer.issue_correct _ _ _ ok valid hc hm signed
  exact ⟨accepted hm verified, len.trans (Signer.expected_size _ _).symm⟩

/-- End to end from cached balanced key generation through either signature
path, including wire decoding by all three verifier models. -/
theorem cached_accepted (sk prf seed : Node) (l : Layout) (create sign : Signer.Buffers)
    (bx : l.shape = .bx) {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : Signer.issue (Signer.cachedKey sk prf seed l create).1 sign
        (some (Signer.cachedKey sk prf seed l create).2) msg ctx counter rand = .ok sig) :
    Accepted msg sig ctx (Signer.cachedKey sk prf seed l create).1.publicKey.bytes :=
  accepted hm (Signer.cached_correct _ _ _ _ _ _ bx hc hm signed).2.1

/-- Uncached balanced and unbalanced keys, including stateless fallback. -/
theorem uncached_accepted (sk prf seed : Node) (l : Layout) (create sign : Signer.Buffers)
    {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : Signer.issue (Signer.uncachedKey sk prf seed l create) sign none
      msg ctx counter rand = .ok sig) :
    Accepted msg sig ctx (Signer.uncachedKey sk prf seed l create).publicKey.bytes :=
  accepted hm (Signer.uncached_correct _ _ _ _ _ _ hc hm signed).2.1

theorem reject_context (msg sig ctx pk : Bytes) (tooLong : ctx.length > 255) :
    verify msg sig ctx pk = false := by
  simp [verify, tooLong]

theorem reject_key_size (msg sig ctx pk : Bytes) (bad : pk.length ≠ 48) :
    verify msg sig ctx pk = false := by
  by_cases hc : ctx.length > 255 <;> simp [verify, hc, bad]

theorem reject_empty (msg ctx pk : Bytes) : verify msg [] ctx pk = false := by
  by_cases hc : ctx.length > 255 <;> by_cases hp : pk.length = 48 <;>
    cases hk : StatefulPublicKey.parse pk <;> simp [verify, hc, hp, hk]

theorem reject_malformed (msg sig ctx pk : Bytes) (bad : decodeSignature sig = none) :
    verify msg sig ctx pk = false := by
  by_cases hc : ctx.length > 255
  · exact reject_context _ _ _ _ hc
  by_cases hp : pk.length = 48
  · cases hk : StatefulPublicKey.parse pk with
    | none => simp [verify, hc, hp, hk]
    | some key =>
      cases sig with
      | nil => exact reject_empty _ _ _
      | cons ind body =>
        by_cases top : ind = 255
        · subst ind
          have h : parseStatelessBody body = none := by
            cases hs : parseStatelessBody body <;> simp [decodeSignature, hs] at bad ⊢
          by_cases len : body.length = 5776 <;> simp [verify, hc, hp, hk, len, h]
        · have h : parseStateful (ind :: body) = none := by
            cases hs : parseStateful (ind :: body) <;> simp [decodeSignature, top, hs] at bad ⊢
          simp [verify, hc, hp, hk, top, parse_eq, h]
  · exact reject_key_size _ _ _ _ hp

/-- Acceptance implies a unique canonical decoding. Re-encoding must
reproduce the original input, including every trailing byte. -/
theorem canonical {msg sig ctx pk} (yes : verify msg sig ctx pk = true) :
    ∃ s, decodeSignature sig = some s ∧ s.WellFormed ∧ s.bytes = sig ∧
      ∀ t : Signature, t.WellFormed → t.bytes = sig → t = s := by
  cases hs : decodeSignature sig with
  | none => rw [reject_malformed _ _ _ _ hs] at yes; contradiction
  | some s =>
    have valid := encode_decode hs
    refine ⟨s, rfl, valid.1, valid.2, ?_⟩
    intro t ht same
    rw [← same, decode_encode _ ht] at hs
    exact Option.some.inj hs

theorem reject_stateless_size (msg body ctx pk : Bytes) (wrong : body.length ≠ 5776) :
    verify msg (255 :: body) ctx pk = false := by
  apply reject_malformed
  simp [decodeSignature, parseStatelessBody, guard, wrong]

def headerOK (h : UInt8) (body : Bytes) : Prop :=
  let d := 255 - h.toNat
  let w := (Min.min d 64 + 7) / 8
  let i := fromBytes ((body.drop 16).take w)
  548 ≤ body.length + 1 ∧ body.length + 1 ≤ 4619 ∧ 17 + w ≤ body.length + 1 ∧
    i < 2^d ∧ (body.drop (16+w)).length = 2 + 512 + d * 16

private theorem guarded {p : Prop} [Decidable p] {u}
    (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

theorem header_ok {h : UInt8} {body : Bytes} {s : StatefulSignature}
    (parsed : parse h body = some s) : headerOK h body := by
  rw [parse_eq] at parsed
  simp only [parseStateful, List.splitAt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨_, d, _, len, _, _, _, idx, _⟩ := parsed
  have pos := guarded d
  have eq := beq_iff_eq.mp (guarded len)
  have bound := guarded idx
  unfold headerOK
  dsimp only
  simp only [Params.fxmssHeight, Params.indexBits, Params.chainBytes, Params.chainCount] at pos eq bound
  rw [List.length_drop]
  exact ⟨by omega, by omega, by omega, bound, by omega⟩

theorem reject_header (msg body ctx pk : Bytes) (h : UInt8) (stateful : h ≠ 255)
    (bad : ¬headerOK h body) : verify msg (h :: body) ctx pk = false := by
  apply reject_malformed
  have invalid : parseStateful (h :: body) = none := by
    rw [← parse_eq]
    cases hx : parse h body with
    | none => rfl
    | some _ => exact (bad (header_ok hx)).elim
  simp [decodeSignature, stateful, invalid]

end Passport.Verifier

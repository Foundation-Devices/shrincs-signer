-- SPDX-License-Identifier: MIT
import Passport.Signer

/-! V2 cache encoding, authentication checks and recomputation of both trees.
Two accepted tables under the same roots either agree or give a pair of
different child inputs hashing to the same parent at the same address. -/
namespace Passport.Cache
open Shrincs

def diff (acc : UInt8) : Bytes → Bytes → UInt8
  | [], [] => acc
  | a::xs, b::ys => diff (acc ||| (a ^^^ b)) xs ys
  | _, _ => 1

theorem compare (xs ys : Bytes) (acc : UInt8) :
    diff acc xs ys = 0 ↔ acc = 0 ∧ xs = ys := by
  induction xs generalizing acc ys with
  | nil => cases ys <;> simp [diff]
  | cons a xs ih =>
    cases ys <;> simp [diff, ih, UInt8.or_eq_zero_iff, UInt8.xor_eq_zero_iff, and_assoc]

def ascii (s : String) : Bytes := s.toUTF8.data.toList
def spec := ascii "4a01ad55578d83931ffa4b29f6a8931691725a12"
def le32 (n : Nat) := (LeanSVM.Sha256.u32ToBeBytes n.toUInt32).reverse
def layout (k : StatefulSecretKey) : Bytes := [k.layout.shape.tag, k.layout.depth.toUInt8]

def owner (k : StatefulSecretKey) :=
  Message.hmac (k.bytes.take 32) (ascii "SHRINCS cache owner v2" ++ [0] ++ spec ++ k.bytes.drop 32)
def mac (k : StatefulSecretKey) (body : Bytes) :=
  Message.hmac (k.bytes.take 32) (ascii "SHRINCS cache file v2" ++ [0] ++ body)

def session (stored k : StatefulSecretKey) : Prop :=
  stored.publicKey.bytes = k.publicKey.bytes ∧ layout stored = layout k ∧
  diff 0 (owner k).val (owner stored).val = 0

theorem session_iff (stored k) :
    session stored k ↔ stored.publicKey.bytes = k.publicKey.bytes ∧
      layout stored = layout k ∧ owner k = owner stored := by
  simp [session, compare, Subtype.ext_iff]

def header (k : StatefulSecretKey) (sf sl : Nat) :=
  ascii "SHRCCH02" ++ le32 2 ++ spec ++ layout k ++ k.publicKey.bytes ++ le32 sf ++ le32 sl

theorem header_size (k sf sl) : (header k sf sl).length = 110 := by
  have len (n) : (le32 n).length = 4 := by simp [le32, LeanSVM.Sha256.u32ToBeBytes]
  simp only [header, layout, StatefulPublicKey.bytes, List.length_append, len,
    k.publicKey.seed.property, k.publicKey.slRoot.property, k.publicKey.sfRoot.property]
  rfl

def encode (xs : List Node) : Bytes := xs.flatMap Subtype.val

theorem encode_len (xs) : (encode xs).length = xs.length * 16 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encode] at *; rw [x.property, ih]; omega

def decode : Nat → Bytes → List Node
  | 0, _ => []
  | n+1, b => if h : (b.take 16).length = 16 then
      ⟨b.take 16, h⟩ :: decode n (b.drop 16)
    else []

theorem decode_encode (xs : List Node) (tail : Bytes) :
    decode xs.length (encode xs ++ tail) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, decode, show encode (x::xs) = x.val ++ encode xs from rfl,
      List.append_assoc, List.take_left' x.property, List.drop_left' x.property, dite_eq_left x.property]
    exact congrArg (List.cons x) ih

def body (k : StatefulSecretKey) (t : Hybrid.Cache) :=
  header k t.sf.length t.sl.length ++ (encode t.sf ++ encode t.sl)

def file (k : StatefulSecretKey) (t : Hybrid.Cache) :=
  body k t ++ (mac k (body k t)).val

def parse (sf sl : Nat) (b : Bytes) : Hybrid.Cache :=
  let xs := b.drop 110
  ⟨decode sf xs, decode sl (xs.drop (sf*16))⟩

theorem parse_file (k t) : parse t.sf.length t.sl.length (file k t) = t := by
  simp only [parse, file, body]
  rw [List.append_assoc, List.drop_left' (header_size ..), List.append_assoc,
    List.drop_left' (encode_len _), decode_encode, decode_encode]

theorem tag (k : StatefulSecretKey) (b t : Bytes) :
    diff 0 (mac k b).val t = 0 ↔ t = (mac k b).val := by rw [compare]; simp [eq_comm]

theorem profile_size (k : StatefulSecretKey) (depth : k.layout.depth = 8) :
    (file k (Hybrid.makeCache k)).length = 24686 := by
  simp only [file, body, List.length_append, header_size, encode_len, (mac _ _).property,
    Hybrid.sf_cache, Hybrid.sl_cache, Tree.table_size, depth]

def Parents (nodes : List Node) (b : Merkle.Branch) (d : Nat) : Prop :=
  ∀ l i, l < d → i < 2^(d-(l+1)) →
    Tree.read nodes d (l+1) i =
      b (l+1) i (Tree.read nodes d l (2*i)) (Tree.read nodes d l (2*i+1))

theorem generated_parents (leaf b d) :
    Parents (Tree.build leaf b d d) b d := by
  intro l i hl hi
  have p : 2^(d-l) = 2^(d-(l+1))*2 := by
    rw [← Nat.pow_succ, show (d-(l+1)).succ = d-l by omega]
  simp only [Tree.read, Tree.lookup _ _ hl hi, Tree.lookup leaf b (show l ≤ d by omega)
    (show 2*i < 2^(d-l) by omega), Tree.lookup leaf b (show l ≤ d by omega)
    (show 2*i+1 < 2^(d-l) by omega), Option.getD_some]
  rw [Merkle.value.eq_2]

def Collision (b : Merkle.Branch) (d : Nat) : Prop :=
  ∃ l i x y a c, l < d ∧ i < 2^(d-(l+1)) ∧ (x ≠ a ∨ y ≠ c) ∧
    b (l+1) i x y = b (l+1) i a c

def Agrees (xs ys : List Node) (d : Nat) :=
  ∀ l i, l ≤ d → i < 2^(d-l) → Tree.read xs d l i = Tree.read ys d l i

/-- An accepted change at any slot entails a same-address collision.
No assumption about keyed authentication or SHA-256 is made here. -/
theorem agree_or_collision (xs ys b d) (px : Parents xs b d) (py : Parents ys b d)
    (root : Tree.read xs d d 0 = Tree.read ys d d 0) :
    Agrees xs ys d ∨ Collision b d := by
  by_cases hit : Collision b d
  · exact Or.inr hit
  left
  suffices h : ∀ n l, n+l = d → ∀ i, i < 2^(d-l) → Tree.read xs d l i = Tree.read ys d l i by
    exact fun l i hl hi => h (d-l) l (by omega) i hi
  intro n
  induction n with
  | zero =>
    intro l hl i hi
    rw [show l = d by omega] at *
    have : i = 0 := by simpa using hi
    exact this.symm ▸ root
  | succ n ih =>
    intro l h i hi
    have hl : l < d := by omega
    have p : 2^(d-l) = 2^(d-(l+1))*2 := by rw [← Nat.pow_succ, show (d-(l+1)).succ = d-l by omega]
    have hj : i/2 < 2^(d-(l+1)) := by omega
    have eq := ih (l+1) (by omega) (i/2) hj
    rw [px _ _ hl hj, py _ _ hl hj] at eq
    apply Classical.byContradiction
    intro ne
    apply hit
    refine ⟨l,i/2,_,_,_,_,hl,hj,?_,eq⟩
    rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with e | e
    · left; rwa [← e]
    · right; rwa [← e]

private theorem has_slot (d l j : Nat) (hl : l ≤ d) (hj : j < Tree.offset d (l+1)) :
    ∃ h i, h ≤ d ∧ i < 2^(d-h) ∧ j = Tree.offset d h + i := by
  induction l with
  | zero =>
    rw [Tree.offset_succ hl] at hj
    simp [Tree.offset] at hj
    exact ⟨0,j,hl,by simpa using hj,by simp [Tree.offset]⟩
  | succ n ih =>
    by_cases small : j < Tree.offset d (n+1)
    · exact ih (by omega) small
    rw [Tree.offset_succ hl] at hj
    exact ⟨n+1,j-Tree.offset d (n+1),hl,by omega,by omega⟩

theorem unique_or_collision (xs ys b d) (px : Parents xs b d) (py : Parents ys b d)
    (root : Tree.read xs d d 0 = Tree.read ys d d 0)
    (len : xs.length = 2^(d+1)-1) (same : xs.length = ys.length) :
    xs = ys ∨ Collision b d := by
  rcases agree_or_collision _ _ _ _ px py root with good | hit
  · left
    apply List.ext_getElem same
    intro j hx hy
    obtain ⟨l,i,hl,hi,j_eq⟩ := has_slot d d j (Nat.le_refl _) (by simpa [Tree.offset, len] using hx)
    have eq := good l i hl hi
    rwa [Tree.read, Tree.read, ← j_eq, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
      Option.getD_some, Option.getD_some] at eq
  · exact Or.inr hit

def sf (k : StatefulSecretKey) := Tree.sfBranch k.publicKey.seed k.layout.depth
def sl (k : StatefulSecretKey) := Stateless.xmssBranch k.publicKey.seed Hybrid.top

structure Checked (k : StatefulSecretKey) (t : Hybrid.Cache) : Prop where
  sfCount : t.sf.length = 2^(k.layout.depth+1)-1
  slCount : t.sl.length = 2^(9+1)-1
  sfParents : Parents t.sf (sf k) k.layout.depth
  slParents : Parents t.sl (sl k) 9
  sfRoot : Tree.read t.sf k.layout.depth k.layout.depth 0 = k.publicKey.sfRoot
  slRoot : Tree.read t.sl 9 9 0 = k.publicKey.slRoot

theorem generated (k : StatefulSecretKey) (valid : k.Consistent) (bx : k.layout.shape = .bx) :
    Checked k (Hybrid.makeCache k) := by
  constructor
  · rw [Hybrid.sf_cache, Tree.table_size]
  · rw [Hybrid.sl_cache, Tree.table_size]
  · rw [Hybrid.sf_cache]; exact generated_parents _ _ _
  · rw [Hybrid.sl_cache]; exact generated_parents _ _ _
  · rw [Hybrid.sf_cache, Tree.read, Tree.lookup _ _ (Nat.le_refl _) (by simp),
      Option.getD_some, ← valid.1, StatefulSecretKey.treeRoot, bx,
      ← Tree.sf_value _ _ (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [Hybrid.sl_cache, Tree.read, Tree.lookup _ _ (Nat.le_refl _) (by decide),
      Option.getD_some, ← valid.2]
    rfl

theorem checked_or_collision (k t) (valid : k.Consistent) (bx : k.layout.shape = .bx)
    (ok : Checked k t) :
    t = Hybrid.makeCache k ∨ Collision (sf k) k.layout.depth ∨ Collision (sl k) 9 := by
  have g := generated k valid bx
  rcases unique_or_collision _ _ _ _ ok.sfParents g.sfParents (ok.sfRoot.trans g.sfRoot.symm)
    ok.sfCount (ok.sfCount.trans g.sfCount.symm) with a | hit
  · rcases unique_or_collision _ _ _ _ ok.slParents g.slParents (ok.slRoot.trans g.slRoot.symm)
      ok.slCount (ok.slCount.trans g.slCount.symm) with b | hit
    · left
      exact (congrArg (fun x => Hybrid.Cache.mk x t.sl) a).trans
        (congrArg (Hybrid.Cache.mk (Hybrid.makeCache k).sf) b)
    · exact Or.inr (Or.inr hit)
  · exact Or.inr (Or.inl hit)

theorem restored_signing (k w t) (valid : k.Consistent) (bx : k.layout.shape = .bx)
    (ok : Checked k t) {msg ctx counter rand sig}
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes)
    (signed : Signer.issue k w (some t) msg ctx counter rand = .ok sig) :
    (Shrincs.sign msg ctx k.bytes counter rand = .ok sig ∧
       verify msg sig ctx k.publicKey.bytes = true ∧ sig.length = Signer.size k.layout counter) ∨
      Collision (sf k) k.layout.depth ∨ Collision (sl k) 9 := by
  rcases checked_or_collision k t valid bx ok with eq | hit
  · left
    subst t
    exact Signer.issue_correct k w (some (Hybrid.makeCache k)) ⟨bx, rfl⟩ valid hc hm signed
  · exact Or.inr hit

end Passport.Cache

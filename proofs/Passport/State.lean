-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT

import Proofs.LeafSelection

/-!
Batch reservation model for src/model.rs. One owner serializes transactions on one
fixed key. An acknowledged write is durable, an ambiguous write can have committed
either version, and a restart loads the last durable value or stops. A stateless
signature, cache repair, or rejected transaction has no effect on either counter.
Deliberate benchmark rewinds and restoration of stale backups are excluded.
-/
namespace Passport.State
open Shrincs

def profile : Layout := ⟨.bx, 8, by decide, by decide⟩

theorem selected {i : Nat} (h : i < 256) :
    profile.select i = some ⟨8, i⟩ := ite_eq_left h

theorem exhausted {i : Nat} (h : 256 ≤ i) :
    profile.select i = none := ite_eq_right (Nat.not_lt.mpr h)

structure Counters where
  ram : Nat
  durable : Nat

/-- A committed batch burns every slot, even if a crash or failed input leaves
only a prefix of the calls to the signer. A failed write issues no signature. -/
inductive Step : Counters → List Nat → Counters → Prop where
  | commit (s : Counters) (count used : Nat)
      (positive : 0 < count) (limit : count ≤ 64)
      (fits : s.ram + count ≤ 256) (part : used ≤ count) :
      Step s (List.range' s.ram used) ⟨s.ram + count, s.ram + count⟩
  | failed (s : Counters) (count : Nat) (landed : Bool)
      (positive : 0 < count) (limit : count ≤ 64) (fits : s.ram + count ≤ 256) :
      Step s [] ⟨s.ram + count, if landed then s.ram + count else s.durable⟩
  | restart (s : Counters) : Step s [] ⟨s.durable, s.durable⟩
  | unchanged (s : Counters) : Step s [] s
  | skip (s : Counters) (n : Nat) (forward : s.ram ≤ n) (fits : n ≤ 256) :
      Step s [] ⟨n, n⟩

inductive Trace : Counters → List Nat → Counters → Prop where
  | done (s : Counters) : Trace s [] s
  | next {s t u : Counters} {xs ys : List Nat} :
      Step s xs t → Trace t ys u → Trace s (xs ++ ys) u

def Valid (s : Counters) := s.durable ≤ s.ram ∧ s.ram ≤ 256

/-- Every issued index is strictly below the new durable floor. This also
covers the case where the previous write committed but reported an error. -/
theorem step_bound {s t : Counters} {xs : List Nat} (r : Step s xs t) (hs : Valid s) :
    Valid t ∧ s.durable ≤ t.durable ∧ xs.Pairwise (· < ·) ∧
      ∀ i ∈ xs, s.durable ≤ i ∧ i < t.durable := by
  rcases hs with ⟨h₁, h₂⟩
  cases r with
  | commit count used _ _ fits part =>
    refine ⟨⟨Nat.le_refl _, fits⟩, by dsimp; omega, List.pairwise_lt_range' 1, ?_⟩
    intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp mem
    dsimp
    omega
  | failed count landed _ _ fits =>
    cases landed <;> simp [Valid] <;> omega
  | restart | unchanged | skip => simp [Valid] <;> omega

theorem trace_bound {s t : Counters} {xs : List Nat} (r : Trace s xs t) (hs : Valid s) :
    Valid t ∧ s.durable ≤ t.durable ∧ xs.Pairwise (· < ·) ∧
      ∀ i ∈ xs, s.durable ≤ i ∧ i < t.durable := by
  induction r with
  | done => exact ⟨hs, Nat.le_refl _, .nil, by simp⟩
  | next step _ ih =>
    obtain ⟨mid, mono₁, ord₁, b₁⟩ := step_bound step hs
    obtain ⟨last, mono₂, ord₂, b₂⟩ := ih mid
    refine ⟨last, Nat.le_trans mono₁ mono₂, List.pairwise_append.mpr ⟨ord₁, ord₂, ?_⟩, ?_⟩
    · intro i hi j hj
      exact Nat.lt_of_lt_of_le (b₁ i hi).2 (b₂ j hj).1
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact ⟨(b₁ i h).1, Nat.lt_of_lt_of_le (b₁ i h).2 mono₂⟩
      · exact ⟨Nat.le_trans mono₁ (b₂ i h).1, (b₂ i h).2⟩

def address (i : Nat) : Position := (Location.mk 8 i).position

/-- Injectivity is about the actual BIP leaf positions, including conversion
of each index to UInt64, rather than just the unbounded abstract counters. -/
theorem fresh_positions {s t : Counters} {xs : List Nat}
    (r : Trace s xs t) (hs : Valid s) : (xs.map address).Nodup := by
  obtain ⟨ht, _, ordered, bound⟩ := trace_bound r hs
  have fits (i : Nat) (hi : i ∈ xs) : i < 256 :=
    Nat.lt_of_lt_of_le (bound _ hi).2 (Nat.le_trans ht.1 ht.2)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply ordered.imp_of_mem
  intro i j hi hj lt same
  exact Nat.ne_of_lt lt (profile.selected_position_unique
    (selected (fits i hi)) (selected (fits j hj)) same)

/-- The manual override is outside the theorem for a reason. -/
theorem rewind_reuses : ¬ ([0, 0].map address).Nodup := by simp

end Passport.State

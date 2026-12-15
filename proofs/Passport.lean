-- SPDX-License-Identifier: MIT
import Passport.Cache
import Passport.Equivalence
import Passport.Verifier
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit all declarations in imported local proof modules, including
private helpers. Dependencies are checked transitively. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  for (n, info) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Passport).isPrefixOf mod do continue
    modules := modules.insert mod
    if info.isTheorem then theorems := theorems + 1
    let extra := (← collectAxioms n).filter fun x => !allowed.contains x
    unless extra.isEmpty do
      logError m!"{n} depends on unapproved axioms {extra}"
  for entry in ← (System.FilePath.mk "Passport").readDir do
    if entry.path.extension == some "lean" then
      let name := Name.str `Passport entry.path.fileStem.get!
      unless modules.contains name do logError m!"Unimported proof module {name}"
  for n in #[``Passport.Signer.cached_correct, ``Passport.Signer.uncached_correct,
      ``Passport.Signer.same_bytes, ``Passport.Signer.reserved_correct,
      ``Passport.Cache.restored_signing, ``Passport.Equivalence.digest, ``Passport.State.fresh_positions,
      ``Passport.Bridge.hash_correct, ``Passport.Rust.hash_correct, ``Passport.Rust.compress_correct,
      ``Passport.Verifier.verify_eq, ``Passport.Verifier.cached_accepted,
      ``Passport.Verifier.uncached_accepted, ``Passport.Verifier.canonical,
      ``Passport.Lanes.stream_correct,
      ``Passport.Thumb.omitted, ``Passport.SHA.fixed_correct] do
    unless (env.find? n).any (·.isTheorem) do logError m!"Missing theorem {n}"
  logInfo m!"Axiom audit covered {theorems} theorem declarations in {modules.toList.length} local modules."

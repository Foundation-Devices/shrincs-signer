-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
import Passport.Cache
import Passport.Verifier

/-! Native differential test for the concrete SHA-256 instantiation of
the pinned SHRINCS implementation. The only input is a temporary directory
of synthetic fixtures prepared by tests/lean_interop.rs. -/
open Shrincs Passport.State

private def readBytes (p : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile p).data.toList

private def get (r : Except Shrincs.Error α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

/-- Observations come from one connected trace. The trace determines
which XMSS slots the reference signer must use, independently of Rust. -/
private structure Expected (s : Counters) where
  lines : String
  slots : List Nat
  valid : ∃ t, Trace s slots t

private def observe (label : String) {s t : Counters} {xs : List Nat}
    (step : Step s xs t) (more : Expected t) : Expected s where
  lines := s!"{label} {t.ram} {t.durable} {xs}\n" ++ more.lines
  slots := xs ++ more.slots
  valid := by
    obtain ⟨u, path⟩ := more.valid
    exact ⟨u, .next step path⟩

private def expected : Expected ⟨0, 0⟩ :=
  observe "initial" (.unchanged _) <|
  observe "batch" (.commit _ 2 2 (by decide) (by decide) (by decide) (by decide)) <|
  observe "before" (.failed _ 2 false (by decide) (by decide) (by decide)) <|
  observe "reload" (.restart _) <|
  observe "after" (.failed _ 2 true (by decide) (by decide) (by decide)) <|
  observe "reopen" (.restart _) <|
  observe "advance" (.skip _ 255 (by decide) (by decide)) <|
  observe "last" (.commit _ 1 1 (by decide) (by decide) (by decide) (by decide)) <|
  observe "exhausted" (.unchanged _) <|
  observe "stateless" (.unchanged _) <|
    ⟨"", [], _, .done _⟩

private def checkSig (dir : System.FilePath) (key : StatefulSecretKey) (cache : Passport.Hybrid.Cache)
    (ctx : Bytes) (label : String) (q : Option UInt64) (rand : Option Node := none) : IO Unit := do
  let pk := key.publicKey.bytes
  let msg ← readBytes (dir / (label ++ ".msg"))
  let rust ← readBytes (dir / (label ++ ".rust"))
  let accepts := fun m s c k => verify m s c k || Passport.Verifier.verify m s c k
  unless verify msg rust ctx pk && Passport.Verifier.verify msg rust ctx pk do
    throw (IO.userError s!"Lean rejected Rust {label}")
  if accepts (msg ++ [1]) rust ctx pk || accepts msg rust (ctx.modify 0 (· ^^^ 1)) pk ||
      accepts msg (rust.modify (rust.length / 2) (· ^^^ 1)) ctx pk ||
      accepts msg (rust.dropLast) ctx pk || accepts msg (rust ++ [0]) ctx pk ||
      accepts msg [] ctx pk || accepts msg rust (List.replicate 256 0) pk ||
      accepts msg rust ctx (pk.modify 0 (· ^^^ 1)) ||
      accepts msg rust ctx (pk.modify 16 (· ^^^ 1)) ||
      accepts msg rust ctx (pk.modify 32 (· ^^^ 1)) then
    throw (IO.userError s!"Lean accepted tampering in {label}")
  let lean ← get (sign msg ctx key.bytes q rand)
  unless lean == rust do throw (IO.userError s!"signature mismatch for {label}")
  -- Only the generic BIP API chooses a fallback automatically.
  let available := q.filter fun n => (key.layout.select n.toNat).isSome
  let cached ← get (Passport.Hybrid.cached key cache msg ctx available rand)
  unless cached == rust do throw (IO.userError s!"cached signature mismatch for {label}")
  IO.FS.writeBinFile (dir / (label ++ ".lean")) ⟨lean.toArray⟩
  IO.println s!"PASS {label}, {lean.length} identical bytes"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture directory")
  let dir := System.FilePath.mk path
  let actual ← IO.FS.readFile (dir / "trace")
  unless actual == expected.lines do
    throw (IO.userError s!"state mismatch\nexpected\n{expected.lines}got\n{actual}")
  IO.println "PASS Rust state observations match the Lean reservation steps"
  let ctx ← readBytes (dir / "ctx")
  let (sk, pk) ← get (keygen (List.range 48 |>.map Nat.toUInt8) [1, 8])
  unless sk == (← readBytes (dir / "sk")) && pk == (← readBytes (dir / "pk")) do
    throw (IO.userError "Rust and Lean key generation disagree")
  let k ← get (StatefulSecretKey.parse sk)
  let (key, cache) := Passport.Hybrid.generate k.skSeed k.skPrf k.publicKey.seed profile
  unless key.bytes == sk && Passport.Cache.file key cache == (← readBytes (dir / "cache")) do
    throw (IO.userError "cached key, tree nodes or file authentication tag differ")
  IO.println "PASS balanced depth-8 key generation and complete authenticated cache"
  (← IO.getStdout).flush
  for i in expected.slots do
    checkSig dir key cache ctx s!"xmss-{i}" (some i.toUInt64)
  checkSig dir key cache ctx "slh" none
  let rand ← get (sized 16 ((List.range 16).reverse.map Nat.toUInt8))
  let maxCtx := (List.range 255).map Nat.toUInt8
  let msg ← readBytes (dir / "fallback.msg")
  let .error .statefulUnavailable := Passport.Hybrid.cached key cache msg maxCtx (some 256) (some rand)
    | throw (IO.userError "cached API did not reject an exhausted XMSS request")
  checkSig dir key cache maxCtx "fallback" (some 256) (some rand)

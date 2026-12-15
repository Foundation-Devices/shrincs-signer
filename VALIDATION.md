# Validation record

## 2026-12-15 signing experiments

| Check | Result |
| --- | --- |
| Optimized host tests | 23 passed with NEON and 23 with forced scalar hashing |
| Same tests with `fault-checks` | 25 passed per backend, including rejection of a changed FORS key and a changed root at each upper layer |
| Pinned Python reference, default build | 4 keys and 16 signatures matched byte for byte, including randomized SLH-DSA and exhausted-state fallback |
| [Host timing comparison](PERFORMANCE.md) | 21 measured inputs plus a warm-up, identical signatures and public keys for the restored, default and checked builds |
| SDK hardware target | Both `armv7a-unknown-xous-elf` release builds packaged successfully. Each archive matched its staged files. |
| ARMv7 instruction emulation | Per release ELF, 96 short SHA-256 digests and 96 WOTS tips matched Python `hashlib`. The inspected schedule and chain stack slots held zeroes after each call. |

The ARM check ran the linked NEON functions in Unicorn 2.1.4 with a Cortex-A7
model. It used synthetic keys, a deliberately unaligned seed and duplicate
padding lanes. The emulator used the register assignments and stack offsets
observed in these specific builds. This check covers those two routines and
their named scratch buffers. It cannot establish that all compiler-created
copies or registers have been cleared.

The checked build used an isolated copy with `default = ["fault-checks"]` in
Cargo.toml. Only its ELF contains the independent recomputation routine.
The following are the SDK's signed app hashes.

| Archive | App hash |
| --- | --- |
| `shrincs-signer.app` | `075cf2769d432a211b287bb22f1789bdb4fae583f961c873de2f76bd0b2ea45c` |
| `shrincs-signer-checked.app` | `50749c962c3deba67f6267bbdc6dbb21e52bc6252d479e2c70e1110495a78785` |

### Passport Prime on KeyOS 1.5.0

The restored build from baseline commit `ec7cc6cb9` ran first. The
intermediate clearing-only build (app hash
`5cfabf3463a95336c29975678704d5489d344c894b292f3bf4a0f00b0f4a2150`)
ran second, followed by the checked build and the optimized default. Each
signed manifest read back from the device matched its staged file byte for
byte. The optimized default remains installed.

Each build reused the saved key and public cache, with a fresh one-input
synthetic transaction per launch and three separate signing operations.
All 12 signatures were 5,777 bytes and verified on Prime. The XMSS index
remained at 13 of 256. USB tap acknowledgements timed out during signing.
The app's result screens and [device metrics](tests/prime-signing-2026-12-15.csv)
confirmed completion. The [timing comparison](PERFORMANCE.md) uses those
internal measurements and excludes USB latency. These runs exercised normal
signing. Fault rejection was tested on the host.

## Original delivery on 2026-12-10

The sections below describe the original source and delivery environment.

## Source identity

- KeyOS SDK: `Foundation-Devices/KeyOS-dev`, `dev-v1.5.0`, commit
  `92091f5b63613482eaf9b05d2643f610439bcc53`.
- Normative SHRINCS implementation: draft v0.2.0, commit
  `4a01ad55578d83931ffa4b29f6a8931691725a12`.
- The application is a new standalone directory at
  `sdk/examples/shrincs-signer`. The accompanying patch does not modify existing
  firmware files. It has not been applied to the user's Mac checkout or pushed
  to the remote branch.

## Completed checks

| Check | Result |
| --- | --- |
| Native crypto, model and integration suite | 21 tests passed: 10 engine, 7 model and 4 integration tests |
| ARMv7 NEON engine suite | All 10 tests passed under QEMU |
| Independent reference interoperability | 4 complete keys and 16 complete signatures matched the normative Python implementation byte for byte |
| Real SDK hosted application type-check | `cargo +nightly check` passed, including `main.rs`, generated UI and theme code, permission macros and durable storage APIs |
| Application source identity | Every delivered `src/*.rs`, `ui/*.slint` and `build.rs` matched the successfully type-checked copy |
| Standalone UI compiler | Official Slint 1.19.1 Node compiler accepted the UI; the full hosted check also compiled it through the SDK's pinned Slint version |

The 17 tests in `model_harness.rs` are also included in the 21-test integration
binary. These counts do not represent 38 different tests.

### Cryptography

Checks cover standard SHA-256 vectors, scalar/four-lane equivalence, batched
FORS equivalence, deterministic signatures, cached versus uncached output,
signature verification and malformed structures. The independent reference
comparison covers balanced depths 3 and 8, unbalanced depths 4 and 255, first,
middle and final stateful indices, contexts up to 255 bytes, and deterministic
and randomized stateless signatures. Verification works in both directions.
Changed messages, contexts, public roots and signatures are rejected.

The independent comparison found an inherited oversized-shift bug in UXMSS
authentication paths deeper than 64 levels. The implementation now uses checked
shifts. Both deepest UXMSS leaves are included in the regression cases.

Cache tests reject truncation, the wrong key or structure, checksum corruption,
and altered internal nodes even when the public checksum is recomputed.

### Persistence and application model

The integration tests use the actual signing engine and an injected storage
medium. They exercise distinct signatures for multiple transaction inputs,
durably reserving the entire XMSS range before signing, failures before and
after a state write commits, restart, cache recovery without state rollback,
XMSS exhaustion, explicit manual rewinds, RNG failure, uncertain key creation
and interrupted Reset. SLH-DSA signing performs no counter writes.

### ARM machine code

The isolated ARM test binary was compiled with Cortex-A5, Thumb mode, strict
alignment, PIC and NEON settings, using nightly Rust 1.102. It ran on QEMU's
Cortex-A7 model because that emulator does not provide a Cortex-A5 model.
This validates execution of the ARMv7 NEON instructions used here. It does not
establish Cortex-A5 latency, SAMA5D28 integration or compatibility with every
revision of the custom KeyOS compiler.

Disassembly confirmed the 16-word schedule ring, removal of a 1,024-byte
schedule-buffer `memset`, a reduction of the compression function's local frame
from 1,184 to 368 bytes, no working-state spills inside its round loop, two
instructions per rotation, the two-instruction Majority sequence, and aligned
word loads followed by byte reversal. Schedule loads remain intentional.

### Hosted SDK check

The throwaway SDK checkout was reconstructed from the public source tree using
the exact private-branch source files required by the app. Fetched files were
verified against their Git blob hashes. The real SDK theme compiler and a real
app permission manifest were used. No SDK implementations were stubbed.

The host lacks fontconfig development metadata. For this check only, the
throwaway Cargo manifest enabled the pinned Slint dependency's
`i-slint-common/fontconfig-dlopen` feature in both host and target dependency
contexts. Those host-specific manifest additions are not part of the delivered
app. The check completed with upstream SDK/getrandom deprecation warnings and
no application errors.

## Evidence and reproduction

- [tests/interop-results.json](tests/interop-results.json) records reference
  cases, public keys, signature hashes and sizes. Its `check_seconds` values
  include reference/test work and are **not signing benchmarks**.
- [tests/hosted-check-results.json](tests/hosted-check-results.json) records the
  hosted check, source hashes and host configuration.
- [tests/README.md](tests/README.md) documents the dependency-free tests and
  independent interoperability runner.
- [README.md](README.md) documents building through the Foundation CLI and
  operating the app.

## Device checks outstanding at original delivery

Build and link the release app with the current Foundation SDK and its custom
`armv7a-unknown-xous-elf` toolchain, then install it on Passport Prime. The
delivery environment could not run `nix develop` because Nix is unavailable.
No installable app archive, simulator execution, UI screenshot, physical power
interruption test or device timing is claimed by this validation record.

Use the app to compare SLH-DSA release timings with NEON enabled and with the
`force-scalar` feature. The Foundation CLI does not forward Cargo feature flags:
for a scalar comparison, use an isolated source copy with
`default = ["force-scalar"]` in its Cargo features. Keep the key, transaction,
cache and input count the same. Record multiple runs and use the separate
verification, persistence and total-operation measurements when interpreting
the results. The app's selected backend is shown in Key & timings.

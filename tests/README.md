# Cryptographic interoperability checks

The standalone driver includes the app's actual `src/shrincs.rs`. It needs no
Cargo dependencies or KeyOS runtime. The Python runner compares all key and
signature bytes with the normative SHRINCS v0.2.0 implementation at commit
`4a01ad55578d83931ffa4b29f6a8931691725a12`.

```sh
git clone https://github.com/SHRINCS/shrincs-bip.git /tmp/shrincs-reference
git -C /tmp/shrincs-reference checkout 4a01ad55578d83931ffa4b29f6a8931691725a12
python3 tools/check_interop.py --reference /tmp/shrincs-reference
```

The runner verifies the reference commit and file contents before importing it.
Use `--rustc /absolute/path/to/rustc` if the checkout's Rust toolchain override is
unavailable. `--report /tmp/shrincs-interop.json` saves public test results.

Coverage:

- Balanced depths 3 and 8, unbalanced depths 4 and 255.
- First, middle and final stateful slots, including the two deepest UXMSS leaves.
- Deterministic and randomized stateless signatures, plus the generic signer's
  exhausted-state fallback. The app's cached API must reject an exhausted XMSS
  request instead of silently changing the requested algorithm.
- Empty messages, a multi-block message and a 255-byte context.
- Byte-exact keys and signatures, verification in both directions.
- Persisted cache reload, cached/uncached equality, corrupt/truncated/wrong-key
  cache rejection, including attempts to substitute a public checksum for the MAC.
- Altered message, context, either public-key root and signature rejection.
- Invalid tree structures and oversized contexts.

The script generates only deterministic test keys. It never opens the app's
private state files. Its elapsed durations are test-run durations, not Passport
performance measurements. Running on x86 tests the portable backend. Execute
the corresponding tests on ARM hardware to validate and benchmark NEON.

## SHA-256 and signer comparisons

```sh
python3 tools/check_sha256.py
python3 tools/check_sha256.py --force-scalar
python3 tools/bench_signing.py --scalar --fault-checks --partial-cache --rounds 21
python3 tools/bench_signing.py --scalar --xmss --rounds 255
```

The SHA-256 runner downloads the byte and bit archives from
[NIST CAVP](https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing)
and checks their pinned hashes. For offline use, pass both
`--byte-zip shabytetestvectors.zip` and `--bit-zip shabittestvectors.zip`.
The runner stages an isolated copy of the signer and the test fixture under
`target/`. Partial bytes use test-only padding. No vectors ship in the app.

The suite checks the complete scalar digest against 1,154 short and long
messages and 200 Monte Carlo checkpoints. Python independently reproduces
the checkpoints. Each of the four lanes must return the scalar digest's
first 16 bytes for every message and all 200,000 Monte Carlo steps. The
signer uses SIMD only for the final block of these tests. Earlier blocks
use the full scalar chaining state.

### Testing the linked ARMv7 assembly

After running `tools/check_sha256.py`, use a Python environment with
`pyelftools` and `unicorn` to check an unstripped device release ELF.

```sh
python3 tools/check_arm_sha256.py --nist target/armv7a-unknown-xous-elf/release/shrincs-signer
```

The emulator invokes both assembly entry points directly. It checks 288 four-lane
batches against a separate Python compressor, checks memory boundaries and
register clearing, and runs all 1,354 CAVP results through each lane of each
mode. The streaming checks include every intermediate eight-word state.
The two final-block modes must match the first 16 bytes.

For the chain entry point the test constructs the public prefixes and
schedule terms independently, then compares every lane to full messages
hashed with Python `hashlib`. It runs 96 four-lane batches each for chains
within a WOTS key, adjacent WOTS keys and FORS leaves. The cases cover
unaligned seeds, the last group of leaves and FORS indices on both sides
of 65,536. The stack is unmapped and only the guarded schedule is writable.
Measure speed on Prime.

### Comparing signer outputs

The timing harness compares complete public keys and signatures and verifies
each signature outside the timer. Add `--baseline /path/to/app` to include
an older checkout. The XMSS run uses a synthetic key and covers all 256
indices including the warm-up. It never accesses device state.

## Application model integration tests

These checks use the real cryptographic engine and an injected storage medium,
including failures before and after a state write commits:

```sh
rustc --edition=2021 --test -O tests/model_integration.rs -o /tmp/shrincs-model
/tmp/shrincs-model integration:: --test-threads=1
rustc --edition=2021 --test -O --cfg 'feature="partial-cache"' tests/model_integration.rs -o /tmp/shrincs-model-cache
/tmp/shrincs-model-cache
```

They cover independent input signatures, reserving the complete state range
before the first signature completes, stateless signing without counter writes,
restart, corrupted-cache rebuild without state reset, exhausted XMSS rejection,
explicit test rewinds, RNG failure, uncertain key creation, and interrupted Reset.
The source also includes the crypto and model unit tests. Omit the `integration::`
filter to run those together.

The key-change cases exercise both private seeds, a swapped file, failed
removal, interrupted rebuild, orphan cleanup and v1 upgrade. The tests
check that rebuilding never writes the key record, even with an exhausted
or manually rewound index. The engine tests independently check HMAC test
vectors and reject an altered node carrying a valid MAC.

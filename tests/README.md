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
  cache rejection, including node changes with a recomputed public checksum.
- Altered message, context, either public-key root and signature rejection.
- Invalid tree structures and oversized contexts.

The script generates only deterministic test keys. It never opens the app's
private state files. Its elapsed durations are test-run durations, not Passport
performance measurements. Running on x86 tests the portable backend. Execute
the corresponding tests on ARM hardware to validate and benchmark NEON.

## Application model integration tests

These checks use the real cryptographic engine and an injected storage medium,
including failures before and after a state write commits:

```sh
rustc --edition=2021 --test -O tests/model_integration.rs -o /tmp/shrincs-model
/tmp/shrincs-model integration:: --test-threads=1
```

They cover independent input signatures, reserving the complete state range
before the first signature completes, stateless signing without counter writes,
restart, corrupted-cache rebuild without state reset, exhausted XMSS rejection,
explicit test rewinds, RNG failure, uncertain key creation, and interrupted Reset.
The source also includes the crypto and model unit tests. Omit the `integration::`
filter to run those together.

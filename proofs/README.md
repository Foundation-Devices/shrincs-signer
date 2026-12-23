# Signer verification

Lean checks a functional model of both SHRINCS paths and the optimized SHA-256 computations. The build also compares executable Lean with the actual Rust signer and checks the two ARMv7 kernels from an object file or release ELF. The app binary has no proof dependencies.

## Results to inspect

| Implementation | Lean entry points | Result |
| --- | --- | --- |
| Scalar SHA-256 | [Rust](Passport/Rust.lean), [extracted definitions](Passport/RustSource.lean) | IV, 64 round constants, big-endian loads, expansion, rounds, feed-forward, split updates, both padding cases, midstate resumption, HMAC and 16-byte output. `hash_correct` reaches the FIPS bit specification for byte strings shorter than 2⁶¹ bytes. |
| SHA-256 used by the SHRINCS specification | [Bridge](Passport/Bridge.lean), [BridgeHash](Passport/BridgeHash.lean), [BridgeMessage](Passport/BridgeMessage.lean) | The reversed-list compressor and the independent FIPS model agree for every initial state and block. The result lifts to multiblock hashes, HMAC, message framing and both randomizers. |
| Optimized schedules | [Schedule](Passport/Schedule.lean), [Compression](Passport/Compression.lean) | The 16-word ring agrees at every round. The fixed chain block admits arbitrary old values in physical slots 10–14. Public partial sums, the 816-bit length and the omitted zero additions give the full schedule. Restoring W4 corrects exactly two working words. Truncating the independent final sums keeps the first 128 bits after all 64 rounds. |
| Four-way hashing | [Thumb](Passport/Thumb.lean), [Lanes](Passport/Lanes.lean), [Equivalence](Passport/Equivalence.lean) | NEON shifts, selection, majority, grouped indexing, four lanes, interleaved output, streaming and final blocks. The `standard`, `fixed`, `streaming` and `digest` theorems compare directly with the scalar extraction. |
| WOTS+C, WOTS-TW and FORS | [Packing](Passport/Packing.lean), [Chains](Passport/Chains.lean), [Connected](Passport/Connected.lean), [Framing](Passport/Framing.lean) | Address packing, seed midstates, all 65,536 grind positions in order, different stopping points, adjacent-leaf public keys, streamed tips, batched FORS leaves, parents, paths and roots. |
| Key generation and signing | [Signer](Passport/Signer.lean), [Hybrid](Passport/Hybrid.lean) | `cached_correct` and `uncached_correct` show that successful model output agrees byte for byte with the pinned signer, verifies, and has the prescribed length. `same_bytes` equates the two APIs for balanced keys when a requested state is available, including failures to find a grind counter. |
| Verification | [Verifier](Passport/Verifier.lean) | `verify_eq` equates the source-shaped verifier with the specification for arbitrary signature bytes in the message domain. `python_eq` relates it to the upstream translation of the Python verifier. |
| Cache | [Tree](Passport/Tree.lean), [Cache](Passport/Cache.lean) | Level offsets, generation, authentication paths, optional partial subtree reuse, owner/tag comparison and file encoding. For a consistent balanced key, `restored_signing` gives the same signing conclusion after count, parent and root checks, or exhibits distinct child pairs with equal parent hashes at one address. |
| State | [State](Passport/State.lean) and [Signer](Passport/Signer.lean) | For the depth-eight profile, issued positions are strictly increasing across serialized reservations, including partial batches, ambiguous failed writes and restarts. Each batch reserves up to 64 slots. Exhaustion fails for explicit cached stateful requests. The generic API can fall back to stateless signing. |

## Scope and trust

- The model assumes valid message and context lengths and a consistent imported or generated key. A successful signature on the Passport profile is 660 bytes for XMSS or 5,777 bytes for SLH-DSA. A failed WOTS+C search is allowed. The state result assumes one writer, durable acknowledged writes and recovery of the last durable version. Manual rewind, restored backups and cloned state invalidate the guarantee.
- [The Rust extractor](../tools/check_rust_proofs.py) translates a restricted subset and recognizes checked templates. [The ARM checker](../tools/check_arm_proofs.py) decodes the two Thumb symbols with Capstone, follows each public control path and compares interned expressions for every live output word. It checks modes 0, 5, 8, 16 and 18, including every lane, the eight streaming sums and q4–q15 at return. It assumes the documented private ABI, little-endian storage, the specified aliases, valid buffers, prepared prefixes and constants. Address and control calculations are concrete. Input words are symbolic.
- Lean checks the resulting scalar model, arithmetic lemmas and hand-written functional models. The extractors, decoder, instruction semantics, ABI and correspondence of hand-written models to the remaining Rust are trusted. The reference Rust/Lean execution tests exercise concrete cases. There is no compiler-correctness proof or whole-device theorem about memory safety, complete erasure, faults, timing or other side channels.
- [The axiom audit](Passport.lean) checks every declaration in imported local proof modules transitively. It allows only `propext`, `Quot.sound` and `Classical.choice`. The build includes the pinned upstream proofs and their own checks. Functional equivalence does not imply collision resistance. The upstream classical security results retain their ideal-oracle assumptions and an explicit comparison assumption for concrete SHA-256. The quantum results cover components.

## Reproduce

The [Signer proofs workflow](../.github/workflows/proofs.yml) runs on pull requests, pushes to main and manual dispatch. It builds a freestanding object for ARM checks. It uses no device, private keys or SDK signing identity.

For local development use Lean and Lake 4.36.0, Rust, Clang with ARM support, Git, curl and Python 3.10+ with Capstone 5.0.6, pyelftools 0.32 and Unicorn 2.1.4. From the repository root, these are the checks run by CI.

```sh
mkdir -p target/formal
# Use the system compiler even when Lean's bin directory comes first on PATH.
export CLANG="${CLANG:-/usr/bin/clang}"
"$CLANG" --target=armv7a-none-eabi -mthumb -mfpu=neon -c src/sha256x4.S -o target/formal/kernel.o
python3 tools/check_rust_proofs.py
python3 tools/check_arm_proofs.py target/formal/kernel.o
python3 tools/test_proof_checks.py
shasum -a 256 -c proofs/reviewed.sha256
for suite in model_harness model_integration; do
  rustc --edition=2021 --test -O "tests/$suite.rs" -o "target/formal/$suite"
  "target/formal/$suite"
done
(cd proofs && lake build Shrincs Checks equiv Passport cavp)
(cd proofs/.lake/packages/fips-pub-180-4 && .lake/build/bin/cavp --alg=SHA256)
python3 tools/check_sha256.py
python3 tools/check_arm_sha256.py --nist target/formal/kernel.o
python3 tools/check_lean_interop.py
python3 tools/check_lean_interop.py --force-scalar --partial-cache
```

For a release, supply the unstripped ELF in place of the object and add `--signed path/to/app.elf` to the symbolic check. This checks the unique presence and relative placement of both instruction ranges. It assumes a trusted copy of the installed executable. It does not validate the publisher signature.

The two extractors compare generated definitions with the checked-in files by default. After changing the code, inspect the translation, regenerate with `--write` when appropriate, and recheck the proofs. The [reviewed source hashes](reviewed.sha256) flag any change in the four files modeled here, including code beyond the extractors. Update the affected digest after reviewing the model correspondence. The hashes serve as a change detector only.

## Revisions

- [FIPS 180-4 Lean specification](https://github.com/remix7531/fips-180-4-lean/tree/f30e5e23f296e4fe41fa63a0d75cf0c447ec1b36) and [Lean SHRINCS](https://github.com/bitccoli/lean-SHRINCS/tree/82ad6d159ac51a0f2dd05a606b1d7d77a350ded6) are pinned by [Lake](lake-manifest.json). The combined build uses Lean 4.36.0, including for the FIPS package originally targeting 4.35.0.
- The signer tracks [SHRINCS draft v0.2.0](https://github.com/SHRINCS/shrincs-bip/tree/4a01ad55578d83931ffa4b29f6a8931691725a12). The [reference file used by the signer](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/impl/shrincs.py) and the [version targeted by Lean SHRINCS](https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX/impl/shrincs.py) have identical SHA-256 digest `37fd6d8a771bafaf73ab1baf4524ca7d17f482d6e8128be27427c14701e13020`.

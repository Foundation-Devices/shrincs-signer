# SHA-256 and signing performance

## Passport Prime, 2026-12-15

With clearing enabled, a single SLH-DSA signature took **5.804 seconds** on
KeyOS 1.5.0. This saved 565 ms (8.9%) over `6b207688c` and 1.436 s (19.8%)
over the restored build. The checked build saved 8.7% over its previous median.

| Build | Median signing | Signing range | Median verification | Median complete operation |
| --- | ---: | ---: | ---: | ---: |
| NEON with clearing, default | 5.804 s | 5.803–5.830 s | 17.5 ms | 5.844 s |
| NEON with clearing and `fault-checks` | 11.633 s | 11.592–11.635 s | 18.3 ms | 11.668 s |
| Forced scalar with clearing | 12.993 s | 12.993–12.994 s | 18.2 ms | 13.027 s |

Each build signed one synthetic transaction three times. Each launch created
a fresh transaction with one input. All builds used the same saved key and
public cache. The app verified all nine signatures and reported zero state
writes. These medians use the device timers. Identical-input comparisons
run separately on deterministic fixtures in the [validation suite](VALIDATION.md).

### Intermediate builds

| Cumulative change | Signing | Runs |
| --- | ---: | ---: |
| Previous default, repeated for comparison | 6.370 s | 1 |
| Fuse the two hashes for each FORS leaf | 6.241 s | 1 |
| Keep FORS parents in vector form during reduction | 6.147 s | 1 |
| Expand the rolling SHA-256 schedule eight rounds at a time | 5.994 s | 3 |
| Order the ARMv7 sigma operations and clear the output temporary | 5.804 s | 3 |

Single runs indicate direction only. The [raw data](tests/prime-optimization-2026-12-15.csv)
also includes instrumented builds, excluded from the release medians.
One validation build signed in 5.708 s. Its corresponding release left an
input-dependent 16-byte vector on the stack after each of three tested routines.
Restricting the sigma operations to two temporaries removed those differences
but took 6.003 s. Preserving the order of the three-register operations also
removed the observed differences and gave the best result among those builds.

## Earlier Passport Prime measurements at `6b207688c`

With secret clearing enabled, the optimized default took **6.369 seconds** per SLH-DSA signature on KeyOS 1.5.0. It saved 0.871 seconds (12.0%) against the restored build. Adding clearing to the old code cost 20.1%. Independent fault checks doubled the optimized signing time.

| Release build | Median signing | Signing range | Median verification | Median complete operation |
| --- | ---: | ---: | ---: | ---: |
| Restored | 7.240 s | 7.239–7.241 s | 14.9 ms | 7.271 s |
| Clearing only, before optimization | 8.697 s | 8.696–8.698 s | 17.5 ms | 8.731 s |
| Optimized with clearing | 6.369 s | 6.369–6.401 s | 18.2 ms | 6.411 s |
| Optimized with clearing and `fault-checks` | 12.734 s | 12.728–12.769 s | 17.4 ms | 12.775 s |

Each build signed one synthetic input three times using the saved benchmark key and public cache. Each app launch generated a different transaction. All 12 signatures verified on Prime. The app reported zero persistence time and unchanged XMSS state throughout. Times come from the device's internal timers. See the [individual runs in microseconds](tests/prime-signing-2026-12-15.csv) and [build identities](VALIDATION.md).

## Earlier AArch64 host measurements at `6b207688c`

On the AArch64 host, the optimized signer reduced median SLH-DSA signing time by **17.7%** against the restored source while clearing secret scratch buffers. Independent recomputation roughly doubled the optimized time.

| Single-input signing, 21 measured rounds | Median | Range |
| --- | ---: | ---: |
| Restored Dec 10 ZIP | 91.50 ms | 90.77–91.76 ms |
| Optimized with clearing, default | 75.33 ms | 75.00–75.62 ms |
| Optimized with clearing and `fault-checks` | 150.65 ms | 150.25–152.88 ms |

[The harness](tools/bench_signing.py) uses one warm-up per build, rotates execution order, and signs a fresh 32-byte synthetic digest each round using the same deterministic depth-8 key and normal public cache. It times signing only. Every public key and signature matched across builds. Verification ran outside the timer.

A separate nine-round comparison measured 100.65 ms for the intermediate clearing-only code before the SHA-256 and WOTS changes, versus 75.43 ms for that default. Grouping all rounds in eights took 83.99 ms versus 75.99 ms for groups of four. The newer implementation groups only schedule expansion in eights.

To compare the default and checked builds on a host, run `python3 tools/bench_signing.py --fault-checks`. For the three-way comparison, add `--baseline /path/to/baseline.zip --rounds 21`. The baseline ZIP can be recreated from the repository root with `git archive --format=zip --output=/path/to/baseline.zip ec7cc6cb9 sdk/examples/shrincs-signer`.

## What is cleared

The signer borrows the key fields and reuses the same seed reference across lanes. Volatile stores and compiler fences cover named SHA-256 schedules and block buffers, streaming state, HMAC pads and intermediates, WOTS chain scratch and temporary FORS preimages. The fused public-key path overwrites one schedule for each step, then clears the schedule and chain words at the end of each batch. Public tree nodes and returned signatures remain available. The session key stays live while the signer is open. Key records clear the secret on drop.

In `fault-checks` builds, the signer independently rebuilds the FORS public key and the four lower XMSS roots using the seeds and WOTS address. The check precedes every WOTS-TW signature, including the top layer. A mismatch clears the partial signature and returns an error. The persistent top-tree cache holds authentication nodes. It does not contain the five messages to compare. See the [draft's fault guidance](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/SHRINCS.md#computation-faults).

Wiping named buffers cannot guarantee erasure of compiler-generated copies or registers. In the ARMv7 release disassembly, the generic compressor loads words straight into the rolling schedule. The WOTS batch loads the seed locally and the final vector zero stores remain present. Recheck generated code after toolchain changes.

## Implemented

- **Public-seed midstate:** compress `pk_seed[16] || zeros[48]` once, then reuse that SHA-256 chaining state. The common F/PRF and H inputs need one further compression block, including padding. This applies the same constant-prefix principle used in mining.
- **Four independent hashes per NEON vector:** WOTS chains, eligible leaf generation, and grinding counters are batched; dependencies within a chain remain sequential. The final three WOTS-TW chains use a discarded duplicate fourth lane. These are ARMv7 integer instructions, without ARMv8 SHA extensions.
- **SHA-256 schedule.** Process the initial words in groups of four, then unroll rounds 16–63 in eights over a 16-word ring. The ARMv7 sigma operations issue the independent shifts before the shift-inserts. All 64 rounds contribute to the result. After the last round, each feed-forward addition is independent. The 16-byte path needs only the first four. Full-length SHA-256 uses the scalar implementation.
- **FORS.** Precompute four rounds for each shared address prefix. Run the PRF and leaf hash back to back in four lanes, then combine even and odd children in place in the same 128 KiB public-node buffer. Convert the authentication nodes and final four nodes to bytes. Recompute the one selected preimage per tree for the signature.
- **WOTS public-key generation.** Precompute the first four rounds for each public address prefix, retaining the original state for feed-forward and the prefix words for schedule expansion. Four chains run through the PRF and all 15 F steps in vector word order. Only the final tips need conversion to bytes. Variable-length signing chains still stop at their requested indices.
- **Boolean and rotate instructions.** Choose uses bit select. Majority uses `a ^ b` followed by bit select. A two-instruction ARM inline-assembly fragment prevents the observed LLVM expansion to four logical instructions. Vector rotates use shift plus shift-insert.
- **Aligned input blocks:** an internal 16-byte-aligned block type lets the Thumb/strict-alignment build load words and byte-reverse them, instead of loading and packing four individual bytes for each word. The final inspected compression function has no byte loads.
- **Persistent public-node cache:** all 511 nodes of the height-8 stateful tree and 1,023 nodes of the top height-9 stateless tree are computed during key creation. Payload is 24,544 bytes; the encoded file is 24,686 bytes. Loading checks the key binding and recomputes parent hashes to the stored roots. This removes authentication-tree reconstruction for XMSS and the highest SLH-DSA layer. Other SLH-DSA layers and FORS remain computed during signing. No secret WOTS intermediates are cached.
- **Build and timing controls:** release builds use thin LTO and one codegen unit. The [SDK target specification][target] already enables `+neon`; the app preserves the SDK's PIC and `--cfg keyos` flags. The `force-scalar` feature supplies a comparison build. The UI reports the selected backend and separates signing, verification, durable state reservation, and total time.

## Other experiments

**Checked signing cache.** Keeping the last 64 public comparison values per layer on the host gave 60 hits in 60 lookups for immediate repeats and zero in 60 for fresh messages. This would disproportionately accelerate repeated benchmarks. The signer still recomputes each checked message.

**WOTS-C grinding.** Reusing the 12 rounds preceding the counter saved less than a microsecond per median XMSS signature in two host comparisons. The extra code was left out. A specialized fixed-padding schedule also stayed out because it more than doubled the observed stack frame.

**Expand caching only with measurements.** Caching all 512 child trees one layer below the current top cache requires another 8,380,416 public-node bytes plus metadata and substantial setup time. A bounded lazy cache is another option, but random signing tree addresses may give poor hit rates. Report setup cost and cold/warm signing separately.

## Mining techniques that do not transfer directly

[AsicBoost][asicboost] shares message schedules across different chaining states with identical message blocks. SHRINCS normally has a shared midstate and different address/payload blocks, so its general multi-collision advantage is unavailable. Constant-prefix and fixed-padding reuse do transfer.

SHA-256 requires exact addition modulo 2^32. NEON `VADD.I32` already provides independent lane arithmetic; there is no carry between lanes. ASIC carry-save trees change hardware structure. Emulating them with CPU XOR/AND/shift operations generally adds instructions, while approximate-carry mining techniques cannot preserve signature correctness. Digest truncation can omit unused final stores/additions, but does not permit skipping SHA rounds. See the original [ASIC mining paper][mining] and [ARM instruction documentation][arm].

[target]: https://github.com/Foundation-Devices/rust-keyos/blob/1.96.0-nightly-2026-04-11/armv7a-unknown-xous-elf.json
[openssl]: https://github.com/openssl/openssl/blob/master/crypto/sha/asm/sha256-armv4.pl
[asicboost]: https://www.math.rwth-aachen.de/~Timo.Hanke/AsicBoostWhitepaperrev5.pdf
[mining]: https://rakeshk.crhc.illinois.edu/dac_16_cam.pdf
[arm]: https://documentation-service.arm.com/static/63b439743f28e5456434e408

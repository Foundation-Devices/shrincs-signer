# SHA-256 and signing performance

## Passport Prime, 2026-12-15

With secret clearing enabled, the optimized default took **6.369 seconds** per SLH-DSA signature on KeyOS 1.5.0. It saved 0.871 seconds (12.0%) against the restored build. Adding clearing to the old code cost 20.1%. Independent fault checks doubled the optimized signing time.

| Release build | Median signing | Signing range | Median verification | Median complete operation |
| --- | ---: | ---: | ---: | ---: |
| Restored | 7.240 s | 7.239–7.241 s | 14.9 ms | 7.271 s |
| Clearing only, before optimization | 8.697 s | 8.696–8.698 s | 17.5 ms | 8.731 s |
| Optimized with clearing | 6.369 s | 6.369–6.401 s | 18.2 ms | 6.411 s |
| Optimized with clearing and `fault-checks` | 12.734 s | 12.728–12.769 s | 17.4 ms | 12.775 s |

Each build signed one synthetic input three times using the saved benchmark key and public cache. Each app launch generated a different transaction. All 12 signatures verified on Prime. The app reported zero persistence time and unchanged XMSS state throughout. Times come from the device's internal timers. See the [individual runs in microseconds](tests/prime-signing-2026-12-15.csv) and [build identities](VALIDATION.md).

## AArch64 host, 2026-12-15

On the AArch64 host, the optimized signer reduced median SLH-DSA signing time by **17.7%** against the restored source while clearing secret scratch buffers. Independent recomputation roughly doubled the optimized time.

| Single-input signing, 21 measured rounds | Median | Range |
| --- | ---: | ---: |
| Restored Dec 10 ZIP | 91.50 ms | 90.77–91.76 ms |
| Optimized with clearing, default | 75.33 ms | 75.00–75.62 ms |
| Optimized with clearing and `fault-checks` | 150.65 ms | 150.25–152.88 ms |

[The harness](tools/bench_signing.py) uses one warm-up per build, rotates execution order, and signs a fresh 32-byte synthetic digest each round using the same deterministic depth-8 key and normal public cache. It times signing only. Every public key and signature matched across builds. Verification ran outside the timer.

A separate nine-round comparison measured 100.65 ms for the intermediate clearing-only code before the SHA-256 and WOTS changes, versus 75.43 ms for the final default. That intermediate source was an experiment. In another comparison, grouping eight rounds took 83.99 ms versus 75.99 ms for groups of four. The final code keeps four.

To compare the default and checked builds on a host, run `python3 tools/bench_signing.py --fault-checks`. For the three-way comparison, add `--baseline /path/to/baseline.zip --rounds 21`. The baseline ZIP can be recreated from the repository root with `git archive --format=zip --output=/path/to/baseline.zip ec7cc6cb9 sdk/examples/shrincs-signer`.

## What is cleared

The signer borrows the key fields and reuses the same seed reference across lanes. Volatile stores and compiler fences cover named SHA-256 schedules and block buffers, streaming state, HMAC pads and intermediates, WOTS chain scratch and temporary FORS preimages. The fused public-key path overwrites one schedule for each step, then clears the schedule and chain words at the end of each batch. Public tree nodes and returned signatures remain available. The session key stays live while the signer is open. Key records clear the secret on drop.

In `fault-checks` builds, the signer independently rebuilds the FORS public key and the four lower XMSS roots using the seeds and WOTS address. The check precedes every WOTS-TW signature, including the top layer. A mismatch clears the partial signature and returns an error. The persistent top-tree cache holds authentication nodes. It does not contain the five messages to compare. See the [draft's fault guidance](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/SHRINCS.md#computation-faults).

Wiping named buffers cannot guarantee erasure of compiler-generated copies or registers. In the ARMv7 release disassembly, the generic compressor loads words straight into the rolling schedule. The WOTS batch loads the seed locally and the final vector zero stores remain present. Recheck generated code after toolchain changes.

## Implemented

- **Public-seed midstate:** compress `pk_seed[16] || zeros[48]` once, then reuse that SHA-256 chaining state. The common F/PRF and H inputs need one further compression block, including padding. This applies the same constant-prefix principle used in mining.
- **Four independent hashes per NEON vector:** WOTS chains, eligible leaf generation, and grinding counters are batched; dependencies within a chain remain sequential. The final three WOTS-TW chains use a discarded duplicate fourth lane. These are ARMv7 integer instructions, without ARMv8 SHA extensions.
- **Four-round groups and a 16-word schedule ring.** The NEON compressor processes the initial words separately from expansion. It returns only the four feed-forward words needed for a 16-byte result. Full-length SHA-256 uses the scalar implementation.
- **WOTS public-key generation.** Precompute the first four rounds for each public address prefix, retaining the original state for feed-forward and the prefix words for schedule expansion. Four chains run through the PRF and all 15 F steps in vector word order. Only the final tips need conversion to bytes. Variable-length signing chains still stop at their requested indices.
- **Boolean and rotate instructions.** Choose uses bit select. Majority uses `a ^ b` followed by bit select. A two-instruction ARM inline-assembly fragment prevents the observed LLVM expansion to four logical instructions. Vector rotates use shift plus shift-insert.
- **Aligned input blocks:** an internal 16-byte-aligned block type lets the Thumb/strict-alignment build load words and byte-reverse them, instead of loading and packing four individual bytes for each word. The final inspected compression function has no byte loads.
- **Persistent public-node cache:** all 511 nodes of the height-8 stateful tree and 1,023 nodes of the top height-9 stateless tree are computed during key creation. Payload is 24,544 bytes; the encoded file is 24,686 bytes. Loading checks the key binding and recomputes parent hashes to the stored roots. This removes authentication-tree reconstruction for XMSS and the highest SLH-DSA layer. Other SLH-DSA layers and FORS remain computed during signing. No secret WOTS intermediates are cached.
- **Build and timing controls:** release builds use thin LTO and one codegen unit. The [SDK target specification][target] already enables `+neon`; the app preserves the SDK's PIC and `--cfg keyos` flags. The `force-scalar` feature supplies a comparison build. The UI reports the selected backend and separates signing, verification, durable state reservation, and total time.

## Further experiments, in priority order

**Compare NEON with scalar SHA-256.** The four Prime builds above all used NEON. For a future scalar comparison, keep the same key, input count and cache state. Include driver, IPC and DMA overhead in any CPU versus peripheral comparison. Independent hashes cannot be concatenated into one peripheral SHA request without changing their meaning.

**Profile FORS and grinding separately.** WOTS already uses fixed address and padding positions. The two FORS leaf hashes could share a schedule buffer, provided the selected preimage is captured and temporary secrets are cleared. For stateful WOTS-C grinding the counter first enters word 12. Reusing the preceding rounds is worth measuring if grinding is a substantial part of stateful time.

**Expand caching only with measurements.** Caching all 512 child trees one layer below the current top cache requires another 8,380,416 public-node bytes plus metadata and substantial setup time. A bounded lazy cache is another option, but random signing tree addresses may give poor hit rates. Report setup cost and cold/warm signing separately.

## Mining techniques that do not transfer directly

[AsicBoost][asicboost] shares message schedules across different chaining states with identical message blocks. SHRINCS normally has a shared midstate and different address/payload blocks, so its general multi-collision advantage is unavailable. Constant-prefix and fixed-padding reuse do transfer.

SHA-256 requires exact addition modulo 2^32. NEON `VADD.I32` already provides independent lane arithmetic; there is no carry between lanes. ASIC carry-save trees change hardware structure. Emulating them with CPU XOR/AND/shift operations generally adds instructions, while approximate-carry mining techniques cannot preserve signature correctness. Digest truncation can omit unused final stores/additions, but does not permit skipping SHA rounds. See the original [ASIC mining paper][mining] and [ARM instruction documentation][arm].

[target]: https://github.com/Foundation-Devices/rust-keyos/blob/1.96.0-nightly-2026-04-11/armv7a-unknown-xous-elf.json
[openssl]: https://github.com/openssl/openssl/blob/master/crypto/sha/asm/sha256-armv4.pl
[asicboost]: https://www.math.rwth-aachen.de/~Timo.Hanke/AsicBoostWhitepaperrev5.pdf
[mining]: https://rakeshk.crhc.illinois.edu/dac_16_cam.pdf
[arm]: https://documentation-service.arm.com/static/63b439743f28e5456434e408

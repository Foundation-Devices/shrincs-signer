# SHA-256 and signing performance

## Passport Prime, ARMv7 assembly and WOTS at `59702f3be`, 2026-12-15

The following device measurements predate the v2 cache authentication
change. See [validation results](VALIDATION.md) for that change.

With clearing enabled, the default signed one SLH-DSA input in **4.923 s**
on KeyOS 1.5.0. That saves 881 ms (15.2%) over `1b9294d86` and 2.318 s
(32.0%) over the restored build. The checked build saved 1.798 s (15.5%)
over its previous median. These are device times.

| Release | Median signing | Signing range | Median verification | Median complete operation |
| --- | ---: | ---: | ---: | ---: |
| Default, clearing | 4.923 s | 4.918–4.923 s | 18.1 ms | 4.955 s |
| Clearing and `fault-checks` | 9.835 s | 9.835–9.863 s | 18.0 ms | 9.875 s |

Each release above signed three fresh synthetic transactions with one input
each. All used the saved benchmark key and persistent public cache. The
[raw device timings](tests/prime-arm-2026-12-15.csv) separate the release
runs from the prototypes and validation apps. [Validation](VALIDATION.md)
describes the identical-input comparisons.

### Experiments in order

| Change | Signing | Runs |
| --- | ---: | ---: |
| Previous default at `1b9294d86` | 5.804 s | 3 |
| Thumb-2 NEON, register arguments and results | 5.465 s | 1 |
| Keep the two most recent schedule words in registers | 5.190 s | 3 |
| Optional partial cache on that build, miss / hit | 5.199 / 4.192 s | 1 each |
| Four WOTS leaves in parallel, cache off | 5.119 s | 1 |
| Stream the 35 chain tips into four parallel hashes | 5.007 s | 1 |
| Reuse a fifth prefix round | 4.921 s | 1 |

The changes are cumulative except for the optional cache. Single runs show
direction only. Assembly produced the largest general gain, about 614 ms.
On the AArch64 host, which uses intrinsics, the median across 21 fresh inputs
fell from 71.65 to 66.54 ms. The same host measured 132.93 ms with checks
and 226.27 ms with forced scalar.

### Partial subtree cache

| Build | First signature | Reuse | Input on reuse |
| --- | ---: | ---: | --- |
| Release with `partial-cache` | 4.926 s | 3.978 s | Same transaction |
| Release with both features | 9.831 s | 9.034 s | Same transaction |
| Final validation app | 4.924 s | 4.007 s | Different digest, same tree |

These are single pairs. The controlled pair selected tree 176 at leaves
50 and 412. Both signatures matched the scalar implementation. The same
pair was used for the earlier cache experiment. Its times and the final
controlled pair came from separate timers around the fixture signatures.
The CSV contains the app's transaction measurements.

The optional cache stores 16 height-5 public roots per visited tree in
session RAM. On a hit it rebuilds one 32-leaf subtree and combines the
16 roots. The other three lower layers still require full trees. With one
populated slot, a fresh uniformly distributed tree index has a 1 in 512
chance of reuse. The default leaves this feature off. A hit never skips an
independent recomputation in the checked build.

## Earlier Passport Prime measurements at `1b9294d86`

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

The ARMv7 kernel works in registers and the caller's rolling schedule. It
clears q4–q15 before returning the four output vectors in q0–q3. The caller
wipes the schedule after the last use. Tests of the linked code compare
stack samples after changing the seed or payload. These checks cannot
guarantee erasure of all compiler copies or register contents. Repeat them
after changing the compiler, build options or code.

## Implemented

- **Public-seed midstate.** Compress `pk_seed[16] || zeros[48]` once. F, PRF and H then need one further block including padding.
- **ARMv7 SHA-256.** The [Thumb-2 kernel](src/sha256x4.S) processes four independent messages at once. It rotates the working registers by renaming them, keeps two schedule words in q14 and q15 and expands the rest in a 16-word ring. AArch64 uses NEON intrinsics. The portable scalar implementation remains available for comparison.
- **Prefix reuse.** WOTS and FORS reuse rounds 0–4 of each public address prefix with word 4 set to zero. Adding the actual word to both `a` and `e` before round 5 gives the exact state. The schedule retains the original words. All 64 rounds contribute. Streaming hashes retain all eight sums. Only a final block returning 16 bytes can omit four independent feed-forward additions.
- **WOTS public keys.** During SLH-DSA tree generation each lane handles a different leaf. For each of the 35 chains it computes the PRF and 15 dependent steps, then streams the public tips directly into four SHA-256 states. A 22-byte address and 560 bytes of tips fill nine whole blocks plus six bytes in the padded tenth block. Variable-length signing chains still stop at their specified indices.
- **FORS.** Compute the PRF and leaf hash back to back, then combine children in the same 128 KiB public-node buffer. Convert authentication nodes and the final four nodes to bytes. Recompute the selected preimage per tree for the signature.
- **Aligned input blocks.** An internal 16-byte-aligned block type allows word loads and byte reversal on the strict-alignment target.
- **Persistent public-node cache:** all 511 nodes of the height-8 stateful tree and 1,023 nodes of the top height-9 stateless tree are computed during key creation. Payload is 24,544 bytes; the encoded file is 24,686 bytes. Loading checks the key binding and recomputes parent hashes to the stored roots. This removes authentication-tree reconstruction for XMSS and the highest SLH-DSA layer. Other SLH-DSA layers and FORS remain computed during signing. No secret WOTS intermediates are cached.
- **Build and timing controls:** release builds use thin LTO and one codegen unit. The [SDK target specification][target] already enables `+neon`; the app preserves the SDK's PIC and `--cfg keyos` flags. The `force-scalar` feature supplies a comparison build. The UI reports the selected backend and separates signing, verification, durable state reservation, and total time.

## Other experiments

**Checked signing cache.** Keeping the last 64 public comparison values per layer on the host gave 60 hits in 60 lookups for immediate repeats and zero in 60 for fresh messages. This would disproportionately accelerate repeated benchmarks. The signer still recomputes each checked message.

**WOTS-C grinding.** Reusing the 12 rounds preceding the counter saved less than a microsecond per median XMSS signature in two host comparisons. The extra code was left out. A specialized fixed-padding schedule also stayed out because it more than doubled the observed stack frame.

**Full child trees.** Retaining all 512 trees under the top layer would require 8,380,416 public-node bytes plus metadata. The optional partial cache above uses at most 131,072 root bytes, plus a 16-byte check per occupied slot, the slot table and heap overhead.

## Mining techniques that do not transfer directly

[AsicBoost][asicboost] shares message schedules across different chaining states with identical message blocks. SHRINCS normally has a shared midstate and different address/payload blocks, so its general multi-collision advantage is unavailable. Constant-prefix and fixed-padding reuse do transfer.

SHA-256 requires exact addition modulo 2^32. NEON `VADD.I32` already provides independent lane arithmetic; there is no carry between lanes. ASIC carry-save trees change hardware structure. Emulating them with CPU XOR/AND/shift operations generally adds instructions, while approximate-carry mining techniques cannot preserve signature correctness. Digest truncation can omit unused final stores/additions, but does not permit skipping SHA rounds. See the original [ASIC mining paper][mining] and [ARM instruction documentation][arm].

[target]: https://github.com/Foundation-Devices/rust-keyos/blob/1.96.0-nightly-2026-04-11/armv7a-unknown-xous-elf.json
[openssl]: https://github.com/openssl/openssl/blob/master/crypto/sha/asm/sha256-armv4.pl
[asicboost]: https://www.math.rwth-aachen.de/~Timo.Hanke/AsicBoostWhitepaperrev5.pdf
[mining]: https://rakeshk.crhc.illinois.edu/dac_16_cam.pdf
[arm]: https://documentation-service.arm.com/static/63b439743f28e5456434e408

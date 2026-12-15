# SHA-256 and signing performance

This app targets Passport Prime's Cortex-A5. No Passport Prime timings or speedup claims are included here. Cross-compilation, disassembly, and ARM execution under QEMU establish different properties from performance on the device. The reported SHA-peripheral crossover near 4 KiB is the user's prior observation, not a measurement made by this app.

## Implemented

- **Public-seed midstate:** compress `pk_seed[16] || zeros[48]` once, then reuse that SHA-256 chaining state. The common F/PRF and H inputs need one further compression block, including padding. This applies the same constant-prefix principle used in mining.
- **Four independent hashes per NEON vector:** WOTS chains, eligible leaf generation, and grinding counters are batched; dependencies within a chain remain sequential. The final three WOTS-TW chains use a discarded duplicate fourth lane. These are ARMv7 integer instructions, without ARMv8 SHA extensions.
- **Smaller schedule:** a 16-word vector ring replaces a 64-word vector array. The inspected ARM build uses a 368-byte local frame, keeps the eight working-state vectors in registers through the round loop, and has no schedule-array `memset`. The ring itself is memory resident.
- **Boolean and rotate instructions:** Choose uses bit select. Majority uses `a ^ b` followed by bit select; a two-instruction ARM inline-assembly fragment prevents the observed LLVM expansion to four logical instructions. Vector rotates use shift plus shift-insert. These reduce instruction counts; device latency still needs measurement.
- **Aligned input blocks:** an internal 16-byte-aligned block type lets the Thumb/strict-alignment build load words and byte-reverse them, instead of loading and packing four individual bytes for each word. The final inspected compression function has no byte loads.
- **Persistent public-node cache:** all 511 nodes of the height-8 stateful tree and 1,023 nodes of the top height-9 stateless tree are computed during key creation. Payload is 24,544 bytes; the encoded file is 24,686 bytes. Loading checks the key binding and recomputes parent hashes to the stored roots. This removes authentication-tree reconstruction for XMSS and the highest SLH-DSA layer. Other SLH-DSA layers and FORS remain computed during signing. No secret WOTS intermediates are cached.
- **Build and timing controls:** release builds use thin LTO and one codegen unit. The [SDK target specification][target] already enables `+neon`; the app preserves the SDK's PIC and `--cfg keyos` flags. The `force-scalar` feature supplies a comparison build. The UI reports the selected backend and separates signing, verification, durable state reservation, and total time.

## Further experiments, in priority order

**Measure SLH-DSA first.** Compare release NEON and scalar builds on the actual device with the same key, input count, and cache state. Record multiple runs, first-run versus warmed behavior, and separate cryptographic time from persistence. The CPU/peripheral comparison must include driver, IPC, and DMA overhead. Independent short hashes cannot simply be concatenated into one peripheral SHA request without changing their meaning.

**Specialize fixed blocks.** The address is 22 bytes. F/PRF's 16-byte payload produces a 38-byte tail: words W10–W14 are zero and W15 is `0x330`. H's 32-byte payload produces a 54-byte tail: W14 is zero and W15 is `0x3b0`. Specialized constructors and schedule expressions could eliminate known work; generated-code inspection must determine what LLVM already folds.

For WOTS-C grinding, the two-byte counter enters W12; W13 is `0x80000000`, W14 is zero, and W15 is `0x3a0`. Rounds 0–11 can be precomputed per digest, retaining the original midstate for feed-forward. This helps the XMSS path, so it is secondary to SLH-DSA profiling. Within a WOTS chain, the first five words are invariant across hash steps, offering another possible round-prefix optimization.

**Compare schedules before rewriting assembly.** ARMv7 exposes 16 Q registers, so keeping 16 schedule vectors plus eight state vectors entirely in registers is impossible. Try two-lane D-register batching, or the [OpenSSL ARM implementation's][openssl] hybrid of scalar rounds and vector schedule generation. Partial unrolling may reduce loop and register-shuffle work; full unrolling increases instruction-cache demand. Cortex-A5 is an in-order design, so register pressure and instruction scheduling matter. Handwritten assembly is useful where disassembly identifies a concrete deficiency; writing the whole routine by hand is not automatically faster than inspected intrinsics.

**Expand caching only with measurements.** Caching all 512 child trees one layer below the current top cache requires another 8,380,416 public-node bytes plus metadata and substantial setup time. A bounded lazy cache is another option, but random signing tree addresses may give poor hit rates. Report setup cost and cold/warm signing separately.

## Mining techniques that do not transfer directly

[AsicBoost][asicboost] shares message schedules across different chaining states with identical message blocks. SHRINCS normally has a shared midstate and different address/payload blocks, so its general multi-collision advantage is unavailable. Constant-prefix and fixed-padding reuse do transfer.

SHA-256 requires exact addition modulo 2^32. NEON `VADD.I32` already provides independent lane arithmetic; there is no carry between lanes. ASIC carry-save trees change hardware structure. Emulating them with CPU XOR/AND/shift operations generally adds instructions, while approximate-carry mining techniques cannot preserve signature correctness. Digest truncation can omit unused final stores/additions, but does not permit skipping SHA rounds. See the original [ASIC mining paper][mining] and [ARM instruction documentation][arm].

[target]: https://github.com/Foundation-Devices/rust-keyos/blob/1.96.0-nightly-2026-04-11/armv7a-unknown-xous-elf.json
[openssl]: https://github.com/openssl/openssl/blob/master/crypto/sha/asm/sha256-armv4.pl
[asicboost]: https://www.math.rwth-aachen.de/~Timo.Hanke/AsicBoostWhitepaperrev5.pdf
[mining]: https://rakeshk.crhc.illinois.edu/dac_16_cam.pdf
[arm]: https://documentation-service.arm.com/static/63b439743f28e5456434e408

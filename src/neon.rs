// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

//! Four independent SHA-256 compression functions, one state per NEON lane.
//! This is ARMv7-compatible software SHA-256, not the ARMv8 SHA extension.

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
use super::SHA256_K;

fn first_16(state: &[u32; 8]) -> [u8; 16] {
    let mut digest = [0; 16];
    for (bytes, word) in digest.chunks_exact_mut(4).zip(state) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    digest
}

/// The KeyOS target uses strict alignment. Exposing the alignment in the type
/// lets LLVM use word loads + REV instead of four byte loads per input word.
#[repr(C, align(16))]
pub(super) struct Blocks4(pub(super) [[u8; 64]; 4]);

/// Finish four independent, padded messages, returning SHA-256's first
/// 16 bytes per message. These outputs cannot be used as chaining states.
pub(super) fn compress4_16(initial: [u32; 8], blocks: &Blocks4) -> [[u8; 16]; 4] {
    #[cfg(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ))]
    {
        // SAFETY: the whole target advertises NEON. The KeyOS armv7 target enables
        // it explicitly, and the buffers passed below are valid fixed arrays.
        unsafe { compress4_neon(initial, blocks) }
    }
    #[cfg(not(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    )))]
    {
        std::array::from_fn(|lane| {
            let mut state = initial;
            super::sha256_compress(&mut state, &blocks.0[lane]);
            let out = first_16(&state);
            super::wipe(&mut state, 0);
            out
        })
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
use core::arch::aarch64::*;
#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
use core::arch::arm::*;

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(never)]
unsafe fn compress4_neon(initial: [u32; 8], blocks: &Blocks4) -> [[u8; 16]; 4] {
    // Populate the rolling schedule in place. Initializing this with
    // array::from_fn can leave a second full copy on the ARMv7 stack.
    let mut w = [vdupq_n_u32(0); 16];
    for (i, word) in w.iter_mut().enumerate() {
        let j = i * 4;
        let words: [u32; 4] = std::array::from_fn(|lane| {
            u32::from_be_bytes(blocks.0[lane][j..j + 4].try_into().unwrap())
        });
        *word = vld1q_u32(words.as_ptr());
    }
    let result = finish(compress_words::<0>(&initial, &initial, &mut w));
    clear_vectors(&mut w);
    result
}

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn compress_words<const FIRST: usize>(
    initial: &[u32; 8],
    working: &[u32; 8],
    w: &mut [uint32x4_t; 16],
) -> [uint32x4_t; 4] {
    macro_rules! ror {
        ($v:expr, $right:literal, $left:literal) => {
            // Two instructions on ARMv7: shift, then shift-right-insert.
            // A separate right shift plus OR would require three instructions.
            vsriq_n_u32::<$right>(vshlq_n_u32::<$left>($v), $v)
        };
    }
    macro_rules! xor3 {
        ($a:expr, $b:expr, $c:expr) => {
            veorq_u32(veorq_u32($a, $b), $c)
        };
    }
    const { assert!(FIRST == 0 || FIRST == 4) };
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = working.map(|v| vdupq_n_u32(v));
    // Separate the initial schedule from expansion. Four fixed rounds
    // let LLVM keep the working-state rotation in registers and amortize
    // branches without the register pressure of unrolling all 64 rounds.
    let mut round = |i: usize, word: uint32x4_t| {
        let s1 = xor3!(ror!(e, 6, 26), ror!(e, 11, 21), ror!(e, 25, 7));
        let ch = vbslq_u32(e, f, g);
        let t1 = vaddq_u32(
            vaddq_u32(vaddq_u32(h, s1), ch),
            vaddq_u32(vdupq_n_u32(SHA256_K[i]), word),
        );
        let s0 = xor3!(ror!(a, 2, 30), ror!(a, 13, 19), ror!(a, 22, 10));
        // Where a differs from b, majority is c; otherwise it is a. This
        // needs XOR + bit-select instead of three ANDs and two XORs.
        let maj = majority(a, b, c);
        let t2 = vaddq_u32(s0, maj);
        h = g;
        g = f;
        f = e;
        e = vaddq_u32(d, t1);
        d = c;
        c = b;
        b = a;
        a = vaddq_u32(t1, t2);
    };
    for base in (FIRST..16).step_by(4) {
        for i in base..base + 4 {
            round(i, w[i]);
        }
    }
    for base in (16..64).step_by(4) {
        for i in base..base + 4 {
            let x = w[(i + 1) & 15]; // W[i-15]
            let y = w[(i + 14) & 15]; // W[i-2]
            let s0 = xor3!(ror!(x, 7, 25), ror!(x, 18, 14), vshrq_n_u32::<3>(x));
            let s1 = xor3!(ror!(y, 17, 15), ror!(y, 19, 13), vshrq_n_u32::<10>(y));
            let next = vaddq_u32(vaddq_u32(w[i & 15], s0), vaddq_u32(w[(i + 9) & 15], s1));
            w[i & 15] = next;
            round(i, next);
        }
    }
    // Truncated SHA-256 still requires every round, but only four
    // feed-forward additions. Keep the digest word-major between steps.
    let result = [a, b, c, d];
    std::array::from_fn(|i| vaddq_u32(vdupq_n_u32(initial[i]), result[i]))
}

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline]
unsafe fn finish(digest: [uint32x4_t; 4]) -> [[u8; 16]; 4] {
    #[cfg(target_endian = "little")]
    let digest = digest.map(|word| vreinterpretq_u32_u8(vrev32q_u8(vreinterpretq_u8_u32(word))));
    let [a, b, c, d] = digest;
    let words = uint32x4x4_t(a, b, c, d);
    #[repr(align(16))]
    struct Digests([[u8; 16]; 4]);
    let mut out = Digests([[0; 16]; 4]);
    // SAFETY: the aligned, contiguous 64 bytes hold exactly 16 u32s.
    // The interleaved store places one four-word digest in each lane.
    vst4q_u32(out.0.as_flattened_mut().as_mut_ptr().cast(), words);
    out.0
}

// All chains of a WOTS public key share the first 16 address bytes.
// Cache four rounds with those words, keeping the original chaining
// state for feed-forward and the words for schedule expansion.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
struct WotsPrefix {
    words: [u32; 4],
    working: [u32; 8],
}

/// One PRF plus 15 hash steps per WOTS chain. Every step overwrites the
/// entire schedule. Erase it once after the batch, and only export public tips.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
pub(super) fn wots_tips(
    initial: &[u32; 8],
    prf: &[u8; 22],
    hash: &[u8; 22],
    seed: &[u8; 16],
    out: &mut [u8],
) {
    debug_assert_eq!(out.len() % 16, 0);
    debug_assert_eq!(&prf[14..], &[0; 8]);
    debug_assert_eq!(&hash[14..], &[0; 8]);
    // Decode the invariant address words once per public key. This avoids
    // repeatedly assembling 32-bit words from byte loads on strict ARMv7.
    let prefix = |addr: &[u8; 22]| {
        let words =
            std::array::from_fn(|i| u32::from_be_bytes(addr[4 * i..4 * i + 4].try_into().unwrap()));
        let mut working = *initial;
        for i in 0..4 {
            working = super::sha256_round(working, SHA256_K[i], words[i]);
        }
        WotsPrefix { words, working }
    };
    let prf = prefix(prf);
    let hash = prefix(hash);
    let count = out.len() / 16;
    for (group, chunk) in out.chunks_mut(64).enumerate() {
        // The last three WOTS-TW chains use a duplicate fourth lane.
        let chains = std::array::from_fn(|i| ((4 * group + i).min(count - 1) as u32) << 16);
        // SAFETY: this module's accelerated entry points require target-wide NEON.
        let tips = unsafe { wots_tips4(initial, &prf, &hash, &chains, seed) };
        chunk.copy_from_slice(&tips.as_flattened()[..chunk.len()]);
    }
}

// Whole-array construction and volatile assignment can each introduce
// a 256-byte stack copy on ARMv7. Fill and clear the actual ring in place.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn clear_vectors<const L: usize>(w: &mut [uint32x4_t; L]) {
    for word in w {
        // SAFETY: each element is aligned and exclusively borrowed.
        std::ptr::write_volatile(word, vdupq_n_u32(0));
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

// Keep the seed inside this batch. Inlining into the outer loop can hoist
// copies of the packed seed onto the ARMv7 stack across multiple batches.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(never)]
unsafe fn wots_tips4(
    initial: &[u32; 8],
    prf: &WotsPrefix,
    hash: &WotsPrefix,
    chains: &[u32; 4],
    seed: &[u8; 16],
) -> [[u8; 16]; 4] {
    let mut w = [vdupq_n_u32(0); 16];
    let indexes = vld1q_u32(chains.as_ptr());
    // Keep the unaligned seed load local to this batch. LLVM can
    // otherwise promote the whole seed to a by-value vector argument.
    let bytes = vld1q_u8(std::hint::black_box(seed).as_ptr());
    #[cfg(target_endian = "little")]
    let bytes = vrev32q_u8(bytes);
    let words = vreinterpretq_u32_u8(bytes);
    let mut node = [
        vdupq_lane_u32::<0>(vget_low_u32(words)),
        vdupq_lane_u32::<1>(vget_low_u32(words)),
        vdupq_lane_u32::<0>(vget_high_u32(words)),
        vdupq_lane_u32::<1>(vget_high_u32(words)),
    ];
    for round in 0u32..16 {
        let addr = if round == 0 { prf } else { hash };
        let step = round.saturating_sub(1);
        for i in 0..4 {
            w[i] = vdupq_n_u32(addr.words[i]);
        }
        // The 22-byte address ends with a four-byte chain number and a
        // four-byte step. The 16-byte payload straddles words 5 through 9.
        w[4] = indexes;
        w[5] = vsriq_n_u32::<16>(vdupq_n_u32(step << 16), node[0]);
        for i in 1..4 {
            w[5 + i] = vsriq_n_u32::<16>(vshlq_n_u32::<16>(node[i - 1]), node[i]);
        }
        w[9] = vorrq_u32(vshlq_n_u32::<16>(node[3]), vdupq_n_u32(0x8000));
        w[10..15].fill(vdupq_n_u32(0));
        w[15] = vdupq_n_u32((64 + 22 + 16) * 8);
        node = compress_words::<4>(initial, &addr.working, &mut w);
    }
    let tips = finish(node);
    clear_vectors(&mut node);
    clear_vectors(&mut w);
    tips
}

// LLVM sometimes expands the majority identity into four logical operations
// on ARMv7. This short instruction sequence preserves the two-operation form.
// It has no flags, memory, stack or carry dependency, and the test below checks
// the entire compression against the independent scalar implementation.
#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn majority(a: uint32x4_t, b: uint32x4_t, c: uint32x4_t) -> uint32x4_t {
    let result;
    core::arch::asm!(
        "veor {result}, {a}, {b}",
        "vbsl {result}, {c}, {a}",
        result = out(qreg) result,
        a = in(qreg) a,
        b = in(qreg) b,
        c = in(qreg) c,
        options(pure, nomem, nostack, preserves_flags),
    );
    result
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn majority(a: uint32x4_t, b: uint32x4_t, c: uint32x4_t) -> uint32x4_t {
    vbslq_u32(veorq_u32(a, b), c, a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn four_way_compression_matches_independent_scalar_hashes() {
        // On a NEON target this exercises the actual SIMD routine. On hosted
        // x86 it checks the identical batch interface through scalar dispatch.
        for case in 0..67u32 {
            let initial = std::array::from_fn(|i| {
                super::super::SHA256_IV[i].wrapping_add(case.wrapping_mul(0x9e3779b9))
            });
            let blocks = Blocks4(std::array::from_fn(|lane| {
                std::array::from_fn(|i| (case as u8).wrapping_add((i * 13 + lane * 71) as u8))
            }));
            let actual = compress4_16(initial, &blocks);
            for lane in 0..4 {
                let mut expected = initial;
                super::super::sha256_compress(&mut expected, &blocks.0[lane]);
                assert_eq!(
                    actual[lane],
                    first_16(&expected),
                    "case {case}, lane {lane}"
                );
            }
        }
    }
}

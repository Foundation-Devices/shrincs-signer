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

/// The KeyOS target uses strict alignment. Exposing the alignment in the type
/// lets LLVM use word loads + REV instead of four byte loads per input word.
#[repr(C, align(16))]
pub(super) struct Blocks4(pub(super) [[u8; 64]; 4]);

pub(super) fn compress4(initial: [u32; 8], blocks: &Blocks4) -> [[u32; 8]; 4] {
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
        let mut out = [initial; 4];
        for lane in 0..4 {
            super::sha256_compress(&mut out[lane], &blocks.0[lane]);
        }
        out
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
unsafe fn compress4_neon(initial: [u32; 8], blocks: &Blocks4) -> [[u32; 8]; 4] {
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
    // Generate each element directly, avoiding a memset of a 1,024-byte W64
    // array per compression. A 16-word ring is sufficient for the recurrence.
    let mut w: [uint32x4_t; 16] = std::array::from_fn(|i| {
        let j = i * 4;
        let words: [u32; 4] = std::array::from_fn(|lane| {
            u32::from_be_bytes(blocks.0[lane][j..j + 4].try_into().unwrap())
        });
        vld1q_u32(words.as_ptr())
    });
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = initial.map(|v| vdupq_n_u32(v));
    for i in 0..64 {
        let word = if i < 16 {
            w[i]
        } else {
            let x = w[(i + 1) & 15]; // W[i-15]
            let y = w[(i + 14) & 15]; // W[i-2]
            let s0 = xor3!(ror!(x, 7, 25), ror!(x, 18, 14), vshrq_n_u32::<3>(x));
            let s1 = xor3!(ror!(y, 17, 15), ror!(y, 19, 13), vshrq_n_u32::<10>(y));
            let next = vaddq_u32(vaddq_u32(w[i & 15], s0), vaddq_u32(w[(i + 9) & 15], s1));
            w[i & 15] = next;
            next
        };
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
    }
    let end = [a, b, c, d, e, f, g, h];
    let mut out = [[0u32; 8]; 4];
    for word in 0..8 {
        let mut lanes = [0u32; 4];
        vst1q_u32(
            lanes.as_mut_ptr(),
            vaddq_u32(vdupq_n_u32(initial[word]), end[word]),
        );
        for lane in 0..4 {
            out[lane][word] = lanes[lane];
        }
    }
    out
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
            let actual = compress4(initial, &blocks);
            for lane in 0..4 {
                let mut expected = initial;
                super::super::sha256_compress(&mut expected, &blocks.0[lane]);
                assert_eq!(actual[lane], expected, "case {case}, lane {lane}");
            }
        }
    }
}

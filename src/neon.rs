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
    let result = finish(final_block(&initial, None, &mut w));
    clear_vectors(&mut w);
    result
}

#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
core::arch::global_asm!(include_str!("sha256x4.S"), options(raw));

#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
enum Block<'a> {
    Final(&'a [u32; 8], Option<&'a [uint32x4_t; 8]>),
    Stream(&'a mut [uint32x4_t; 8]),
}

#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn arm_block(block: Block<'_>, w: &mut [uint32x4_t; 16]) -> [uint32x4_t; 4] {
    // Keep modes and pointer sizes paired. Only stream mode writes state.
    let (state, prefix, mode) = match block {
        Block::Final(s, None) => (s.as_ptr(), s.as_ptr(), 0u32),
        Block::Final(s, Some(p)) => (s.as_ptr(), p.as_ptr().cast(), 5),
        Block::Stream(s) => (
            s.as_mut_ptr().cast::<u32>().cast_const(),
            std::ptr::null(),
            8,
        ),
    };
    let (a, b, c, d);
    // SAFETY: the array references above cover all kernel accesses. Each
    // mode overwrites the ring and returns the first four words in q0-q3.
    // Declare every clobber, including lr and r12 for a linker veneer.
    core::arch::asm!(
        "bl shrincs_sha256x4_regs",
        inout("r0") state => _,
        inout("r1") prefix => _,
        in("r2") w.as_mut_ptr(),
        inout("r3") mode => _,
        out("r12") _,
        inout("r4") SHA256_K.as_ptr() => _,
        out("lr") _,
        out("q0") a, out("q1") b, out("q2") c, out("q3") d,
        out("q4") _, out("q5") _, out("q6") _, out("q7") _,
        out("q8") _, out("q9") _, out("q10") _, out("q11") _,
        out("q12") _, out("q13") _, out("q14") _, out("q15") _,
    );
    [a, b, c, d]
}

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn final_block(
    initial: &[u32; 8],
    prefix: Option<&[uint32x4_t; 8]>,
    w: &mut [uint32x4_t; 16],
) -> [uint32x4_t; 4] {
    #[cfg(target_arch = "arm")]
    {
        arm_block(Block::Final(initial, prefix), w)
    }
    #[cfg(target_arch = "aarch64")]
    {
        let state = initial.map(|x| vdupq_n_u32(x));
        let result = match prefix {
            Some(p) => compress_vectors::<5>(state, *p, w),
            None => compress_vectors::<0>(state, state, w),
        };
        [result[0], result[1], result[2], result[3]]
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(always)]
unsafe fn compress_vectors<const FIRST: usize>(
    initial: [uint32x4_t; 8],
    working: [uint32x4_t; 8],
    w: &mut [uint32x4_t; 16],
) -> [uint32x4_t; 8] {
    macro_rules! sigma {
        ($v:expr, $x:literal, $y:literal, $z:literal, $rotate:literal) => {{
            let a = vsriq_n_u32::<$x>(vshlq_n_u32::<{ 32 - $x }>($v), $v);
            let b = vsriq_n_u32::<$y>(vshlq_n_u32::<{ 32 - $y }>($v), $v);
            let c = if $rotate {
                vsriq_n_u32::<$z>(vshlq_n_u32::<{ 32 - $z }>($v), $v)
            } else {
                vshrq_n_u32::<$z>($v)
            };
            veorq_u32(veorq_u32(a, b), c)
        }};
    }
    const { assert!(FIRST == 0 || FIRST == 5) };
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = working;
    if FIRST == 5 {
        let delta = w[4];
        a = vaddq_u32(a, delta);
        e = vaddq_u32(e, delta);
    }
    // A prefix supplies rounds 0 through 4. Finish up to round 7 before
    // entering the four-round groups below.
    let mut round = |i: usize, word: uint32x4_t| {
        let s1 = sigma!(e, 6, 11, 25, true);
        let ch = vbslq_u32(e, f, g);
        let t1 = vaddq_u32(
            vaddq_u32(vaddq_u32(h, s1), ch),
            vaddq_u32(vdupq_n_u32(SHA256_K[i]), word),
        );
        let s0 = sigma!(a, 2, 13, 22, true);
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
    if FIRST == 5 {
        for (i, &word) in w[5..8].iter().enumerate() {
            round(5 + i, word);
        }
    }
    let start = if FIRST == 5 { 8 } else { 0 };
    for base in (start..16).step_by(4) {
        for (i, &word) in w[base..base + 4].iter().enumerate() {
            round(base + i, word);
        }
    }
    // Eight rounds restore the working-state order. Each group occupies
    // one half of the ring, so only the lookbacks need to wrap.
    for base in (16..64).step_by(8) {
        let mut expand = |offset: usize| {
            let j = (base & 15) + offset;
            let x = w[(j + 1) & 15]; // W[i-15]
            let y = w[(j + 14) & 15]; // W[i-2]
            let s0 = sigma!(x, 7, 18, 3, false);
            let s1 = sigma!(y, 17, 19, 10, false);
            let next = vaddq_u32(vaddq_u32(w[j], s0), vaddq_u32(w[(j + 9) & 15], s1));
            w[j] = next;
            round(base + offset, next);
        };
        expand(0);
        expand(1);
        expand(2);
        expand(3);
        expand(4);
        expand(5);
        expand(6);
        expand(7);
    }
    let result = [a, b, c, d, e, f, g, h];
    std::array::from_fn(|i| vaddq_u32(initial[i], result[i]))
}

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline]
unsafe fn finish(digest: [uint32x4_t; 4]) -> [[u8; 16]; 4] {
    // Convert the four words directly. Mapping a whole array here can
    // leave the transposed digest on the ARMv7 stack.
    let be = |word| {
        #[cfg(target_endian = "little")]
        let word = vreinterpretq_u32_u8(vrev32q_u8(vreinterpretq_u8_u32(word)));
        word
    };
    let [a, b, c, d] = digest;
    let words = uint32x4x4_t(be(a), be(b), be(c), be(d));
    #[repr(align(16))]
    struct Digests([[u8; 16]; 4]);
    let mut out = Digests([[0; 16]; 4]);
    // SAFETY: the aligned, contiguous 64 bytes hold exactly 16 u32s.
    // The interleaved store places one four-word digest in each lane.
    vst4q_u32(out.0.as_flattened_mut().as_mut_ptr().cast(), words);
    let bytes = out.0;
    super::wipe(&mut out.0, [0; 16]);
    bytes
}

// Precompute rounds 0..4 for each lane, setting W[4] to zero. Its real
// value only adds to a and e at the end of round 4. Both backends add
// it back before round 5. The ARM chain kernel also reuses public terms
// in the first four expanded words of the schedule.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[repr(C)]
struct AddressPrefix {
    words: [u32; 4],
    working: [uint32x4_t; 8],
    #[cfg(target_arch = "arm")]
    schedule: [[u32; 4]; 4],
}

#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
impl AddressPrefix {
    fn new(initial: &[u32; 8], addr: &[u8; 22], adjacent: bool) -> Self {
        let words =
            std::array::from_fn(|i| u32::from_be_bytes(addr[4 * i..4 * i + 4].try_into().unwrap()));
        let mut shared = *initial;
        for i in 0..3 {
            shared = super::sha256_round(shared, SHA256_K[i], words[i]);
        }
        // Neighboring WOTS leaves change the high half of W[3]. Their
        // keypair indices are in 0..512. All other batches share W[3].
        let w3: [u32; 4] =
            std::array::from_fn(|lane| words[3] + if adjacent { (lane as u32) << 16 } else { 0 });
        let states = w3.map(|word| {
            let state = super::sha256_round(shared, SHA256_K[3], word);
            super::sha256_round(state, SHA256_K[4], 0)
        });
        let working = std::array::from_fn(|i| {
            let lanes = states.map(|s| s[i]);
            // SAFETY: four initialized u32 values on a NEON target.
            unsafe { vld1q_u32(lanes.as_ptr()) }
        });
        // A chain hashes 64 seed bytes, a 22-byte address and a 16-byte
        // payload. W[10] through W[14] are zero and W[15] is 816 bits.
        // To finish W[16..=19] the kernel adds W[9], zero, s1(W[16])
        // and s0(W[4]) respectively. The other terms are public and fixed.
        #[cfg(target_arch = "arm")]
        let schedule = {
            let s0 = |x: u32| x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
            let s1 = |x: u32| x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
            let w17 = words[1].wrapping_add(s0(words[2])).wrapping_add(s1(816));
            [
                [words[0].wrapping_add(s0(words[1])); 4],
                [w17; 4],
                w3.map(|w| words[2].wrapping_add(s0(w))),
                w3.map(|w| w.wrapping_add(s1(w17))),
            ]
        };
        Self {
            words,
            working,
            #[cfg(target_arch = "arm")]
            schedule,
        }
    }
}

/// One PRF plus 15 hash steps per WOTS chain. Clear the rolling schedule
/// once after the batch and only export public tips.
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
    let prf = AddressPrefix::new(initial, prf, false);
    let hash = AddressPrefix::new(initial, hash, false);
    let count = out.len() / 16;
    for (group, chunk) in out.chunks_mut(64).enumerate() {
        // The last three WOTS-TW chains use a duplicate fourth lane.
        let chains = std::array::from_fn(|i| (4 * group + i).min(count - 1) as u32);
        // SAFETY: this module's accelerated entry points require target-wide NEON.
        let tips = unsafe {
            finish(chain_tips4::<false, false>(
                initial, &prf, &hash, &chains, seed,
            ))
        };
        chunk.copy_from_slice(&tips.as_flattened()[..chunk.len()]);
    }
}

/// Each lane builds a different WOTS key, one chain at a time. Stream
/// the 35 public tips straight into the four parallel SHA-256 states.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
pub(super) fn leaf_keys(
    initial: &[u32; 8],
    prf: &[u8; 22],
    hash: &[u8; 22],
    pk: &[u8; 22],
    seed: &[u8; 16],
) -> [[u8; 16]; 4] {
    let prf = AddressPrefix::new(initial, prf, true);
    let hash = AddressPrefix::new(initial, hash, true);
    const {
        assert!(super::WOTS_TW_CHAIN_COUNT == 35);
    }
    debug_assert_eq!(&pk[14..], &[0; 8]);
    // SAFETY: compiled only for NEON. All vector inputs have four words.
    // The 16-byte seed is borrowed only during each chain calculation.
    unsafe {
        let mut state = initial.map(|v| vdupq_n_u32(v));
        let mut w = [vdupq_n_u32(0); 16];
        for i in 0..4 {
            w[i] = vdupq_n_u32(u32::from_be_bytes(pk[4 * i..4 * i + 4].try_into().unwrap()));
        }
        w[3] = vaddq_u32(w[3], vld1q_u32([0u32, 1 << 16, 2 << 16, 3 << 16].as_ptr()));
        // The 22-byte address ends halfway through word 5. Carry the
        // remaining two tip bytes across each 64-byte block boundary.
        let mut pos = 5;
        let mut hi = vdupq_n_u32(0);
        for j in 0..super::WOTS_TW_CHAIN_COUNT {
            let words = chain_tips4::<false, true>(initial, &prf, &hash, &[j as u32; 4], seed);
            for word in words {
                w[pos] = vsriq_n_u32::<16>(hi, word);
                hi = vshlq_n_u32::<16>(word);
                pos += 1;
                if pos == 16 {
                    full_block(&mut state, &mut w);
                    pos = 0;
                }
            }
        }
        // Nine full blocks leave six bytes. Include the 64-byte seed
        // block in the bit count and truncate only after block ten.
        debug_assert_eq!(pos, 1);
        w[1] = vorrq_u32(hi, vdupq_n_u32(0x8000));
        w[2..15].fill(vdupq_n_u32(0));
        w[15] = vdupq_n_u32((64 + 22 + super::WOTS_TW_CHAINS_SIZE as u32) * 8);
        full_block(&mut state, &mut w);
        clear_vectors(&mut w);
        finish([state[0], state[1], state[2], state[3]])
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
unsafe fn full_block(state: &mut [uint32x4_t; 8], w: &mut [uint32x4_t; 16]) {
    *state = compress_vectors::<0>(*state, *state, w);
}

#[cfg(all(
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
unsafe fn full_block(state: &mut [uint32x4_t; 8], w: &mut [uint32x4_t; 16]) {
    arm_block(Block::Stream(state), w);
}

/// Leave the last four nodes for the scalar reduction. Keep earlier
/// levels word-major, converting only the authentication nodes to bytes.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
pub(super) fn fors_subtrees(
    initial: &[u32; 8],
    prf: &[u8; 22],
    tree: &[u8; 22],
    seed: &[u8; 16],
    base: u32,
    target: u32,
    auth: &mut [[u8; 16]; super::SPHX_FORS_HEIGHT],
) -> [[u8; 16]; 4] {
    const HEIGHT: usize = super::SPHX_FORS_HEIGHT;
    let prf = AddressPrefix::new(initial, prf, false);
    let tree = AddressPrefix::new(initial, tree, false);
    let mut nodes = Vec::with_capacity(1 << (HEIGHT - 2));
    // SAFETY: compiled only for NEON. Each index load has four initialized
    // words and the seed load in chain_tips4 has all 16 bytes available.
    unsafe {
        for first in (0..(1u32 << HEIGHT)).step_by(4) {
            let indices = std::array::from_fn(|i| base + first + i as u32);
            nodes.push(chain_tips4::<true, false>(
                initial, &prf, &tree, &indices, seed,
            ));
        }
        let mut w = [vdupq_n_u32(0); 16];
        for (level, auth_node) in auth[..HEIGHT - 2].iter_mut().enumerate() {
            let sibling = ((target as usize) >> level) ^ 1;
            *auth_node = finish(nodes[sibling / 4])[sibling % 4];
            // Each group combines eight children into four parents. All
            // inputs are read before the in-place write to a lower index.
            let height = level + 1;
            for group in 0..nodes.len() / 2 {
                let first = (base >> height) + (4 * group) as u32;
                let ids = [first, first + 1, first + 2, first + 3];
                let index = vld1q_u32(ids.as_ptr());
                for (word, &prefix) in w.iter_mut().zip(&tree.words) {
                    *word = vdupq_n_u32(prefix);
                }
                // Address bytes 14..22 contain height and global node index.
                w[4] = vorrq_u32(vdupq_n_u32((height as u32) << 16), vshrq_n_u32::<16>(index));
                let mut left = vshlq_n_u32::<16>(index);
                let mut right = vdupq_n_u32(0);
                for i in 0..4 {
                    // Deinterleave even (left) and odd (right) children.
                    let pair = vuzpq_u32(nodes[group * 2][i], nodes[group * 2 + 1][i]);
                    w[5 + i] = vsriq_n_u32::<16>(left, pair.0);
                    w[9 + i] = vsriq_n_u32::<16>(right, pair.1);
                    left = vshlq_n_u32::<16>(pair.0);
                    right = vshlq_n_u32::<16>(pair.1);
                }
                w[9] = vorrq_u32(w[9], left);
                w[13] = vorrq_u32(right, vdupq_n_u32(0x8000));
                w[14] = vdupq_n_u32(0);
                w[15] = vdupq_n_u32((64 + 22 + 32) * 8);
                nodes[group] = final_block(initial, Some(&tree.working), &mut w);
            }
            nodes.truncate(nodes.len() / 2);
        }
        clear_vectors(&mut w);
        finish(nodes[0])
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
    target_arch = "arm",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(never)]
unsafe fn chain_tips4<const FORS: bool, const LEAVES: bool>(
    initial: &[u32; 8],
    prf: &AddressPrefix,
    hash: &AddressPrefix,
    indices: &[u32; 4],
    seed: &[u8; 16],
) -> [uint32x4_t; 4] {
    const { assert!(!(FORS && LEAVES)) };
    let mut w = [vdupq_n_u32(0); 16];
    let (a, b, c, d);
    const { assert!(std::mem::offset_of!(AddressPrefix, working) == 16) };
    const { assert!(std::mem::offset_of!(AddressPrefix, schedule) == 144) };
    // SAFETY: the references cover all loads and only w is writable.
    // The prefix offsets above match the assembler. WOTS uses the
    // same mode for both layouts since the lane offsets are already
    // in the prefixes. Declare all clobbers including lr and r12.
    core::arch::asm!(
        "bl shrincs_chain4",
        inout("r0") initial.as_ptr() => _,
        inout("r1") prf => _,
        in("r2") w.as_mut_ptr(),
        inout("r3") if FORS { 18u32 } else { 16u32 } => _,
        inout("r4") SHA256_K.as_ptr() => _,
        in("r5") hash,
        in("r10") indices.as_ptr(),
        inout("r8") seed.as_ptr() => _,
        out("r12") _, out("lr") _,
        out("q0") a, out("q1") b, out("q2") c, out("q3") d,
        out("q4") _, out("q5") _, out("q6") _, out("q7") _,
        out("q8") _, out("q9") _, out("q10") _, out("q11") _,
        out("q12") _, out("q13") _, out("q14") _, out("q15") _,
    );
    clear_vectors(&mut w);
    [a, b, c, d]
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(feature = "force-scalar")
))]
#[inline(never)]
unsafe fn chain_tips4<const FORS: bool, const LEAVES: bool>(
    initial: &[u32; 8],
    prf: &AddressPrefix,
    hash: &AddressPrefix,
    indices: &[u32; 4],
    seed: &[u8; 16],
) -> [uint32x4_t; 4] {
    const { assert!(!(FORS && LEAVES)) };
    let mut w = [vdupq_n_u32(0); 16];
    // Address bytes 14..22 hold (chain, step) for WOTS or (0, index)
    // for a FORS leaf. The index can exceed 65535 and spans two words.
    let indexes = vld1q_u32(indices.as_ptr());
    let word4 = if FORS {
        vshrq_n_u32::<16>(indexes)
    } else {
        vshlq_n_u32::<16>(indexes)
    };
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
    let hashes = if FORS { 2 } else { 16 };
    for round in 0u32..hashes {
        let addr = if round == 0 { prf } else { hash };
        let word5 = if FORS {
            vshlq_n_u32::<16>(indexes)
        } else {
            vdupq_n_u32(round.saturating_sub(1) << 16)
        };
        for (word, &prefix) in w.iter_mut().zip(&addr.words) {
            *word = vdupq_n_u32(prefix);
        }
        // The 16-byte payload straddles words 5 through 9.
        w[4] = word4;
        w[5] = vsriq_n_u32::<16>(word5, node[0]);
        for i in 1..4 {
            w[5 + i] = vsriq_n_u32::<16>(vshlq_n_u32::<16>(node[i - 1]), node[i]);
        }
        w[9] = vorrq_u32(vshlq_n_u32::<16>(node[3]), vdupq_n_u32(0x8000));
        w[10..15].fill(vdupq_n_u32(0));
        w[15] = vdupq_n_u32((64 + 22 + 16) * 8);
        if LEAVES {
            let offsets = [0u32, 1 << 16, 2 << 16, 3 << 16];
            w[3] = vaddq_u32(w[3], vld1q_u32(offsets.as_ptr()));
        }
        node = final_block(initial, Some(&addr.working), &mut w);
    }
    let tips = node;
    clear_vectors(&mut node);
    clear_vectors(&mut w);
    tips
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
            for (lane, digest) in actual.iter().enumerate() {
                let mut expected = initial;
                super::super::sha256_compress(&mut expected, &blocks.0[lane]);
                assert_eq!(*digest, first_16(&expected), "case {case}, lane {lane}");
            }
        }
    }
}

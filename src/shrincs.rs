// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

//! SHRINCS (Shrunken SPHINCS) post-quantum hash-based signature scheme.
//!
//! Research signer for the draft SHRINCS BIP
//! (`SHRINCS/shrincs-bip`, `SHRINCS.md` / `impl/shrincs.py`, Dec 2026).
//!
//! Combines:
//! - Stateful path: FXMSS (unbalanced UXMSS or balanced BXMSS) + WOTS+C
//!   (compact signatures starting at 548 bytes, up to 4,619 bytes).
//! - Stateless fallback path: SLH-DSA-SHA2 custom 2^40 budget parameter set
//!   (fixed 5,777 bytes, safe when state is lost or exhausted).
//!
//! Enable `fault-checks` to independently recompute the stateless WOTS messages.

#![allow(dead_code)]

#[path = "neon.rs"]
mod neon;

/// Erase a fixed-size scratch buffer in one volatile operation. Ordinary fills
/// of dead stack slots can be removed by the optimizer. This covers the named
/// buffer only, not compiler-created spills or registers.
#[inline(always)]
fn wipe<T: Copy, const L: usize>(buffer: &mut [T; L], zero: T) {
    // SAFETY: the exclusive array reference is aligned and writable. T is
    // Copy, and every replacement element is a valid value of T.
    unsafe { std::ptr::write_volatile(buffer, [zero; L]) };
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

pub(crate) fn erase_secret(bytes: &mut [u8]) {
    for byte in bytes {
        // KeyOS also scrubs freed pages. Explicitly clear seed/key buffers here.
        unsafe { std::ptr::write_volatile(byte, 0) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

/// Actual compiled hashing backend. Timing on the simulator is not device timing.
pub fn hash_backend() -> &'static str {
    if cfg!(all(
        target_arch = "arm",
        target_feature = "neon",
        not(feature = "force-scalar")
    )) {
        "ARMv7 NEON x4"
    } else if cfg!(all(
        target_arch = "aarch64",
        target_feature = "neon",
        not(feature = "force-scalar")
    )) {
        "AArch64 NEON x4"
    } else {
        "Scalar SHA-256"
    }
}

// ---------------------------------------------------------------------------
// Normative SHRINCS BIP parameters & derived constants
// ---------------------------------------------------------------------------

pub const N: usize = 16;

pub const WOTS_C_CHAIN_BITS: usize = 4;
pub const WOTS_TW_CHAIN_BITS: usize = 4;
pub const SPHX_LAYER_COUNT: usize = 5;
pub const SPHX_XMSS_HEIGHT: usize = 9;
pub const SPHX_FORS_HEIGHT: usize = 13;
pub const SPHX_FORS_COUNT: usize = 10;
pub const FXMSS_HEIGHT: u8 = 255;
pub const BXMSS_MAX_DEPTH: u8 = 64;
pub const FXMSS_INDEX_BITS: usize = 64;

pub const WOTS_TW_CHAIN_COUNT1: usize = 32; // ceildiv(128, 4)
pub const WOTS_TW_CHECKSUM_MAX: u32 = 480; // 32 * 15
pub const WOTS_TW_CHAIN_COUNT2: usize = 3; // ceildiv(9, 4)
pub const WOTS_TW_CHAIN_COUNT: usize = WOTS_TW_CHAIN_COUNT1 + WOTS_TW_CHAIN_COUNT2; // 35
pub const WOTS_TW_CHAINS_SIZE: usize = WOTS_TW_CHAIN_COUNT * N; // 560

pub const WOTS_C_CHAIN_COUNT: usize = 32; // ceildiv(128, 4)
pub const WOTS_C_CHAINS_SIZE: usize = WOTS_C_CHAIN_COUNT * N; // 512
pub const WOTS_C_CONSTANT_SUM: u32 = 240;

pub const SPHX_XMSS_SIGNATURE_SIZE: usize = WOTS_TW_CHAINS_SIZE + N * SPHX_XMSS_HEIGHT; // 704
pub const HYPERTREE_SIGNATURE_SIZE: usize = SPHX_LAYER_COUNT * SPHX_XMSS_SIGNATURE_SIZE; // 3520

pub const FXMSS_SIGNATURE_SIZE_MIN: usize = 2 + WOTS_C_CHAINS_SIZE + N; // 530
pub const FXMSS_SIGNATURE_SIZE_MAX: usize = 2 + WOTS_C_CHAINS_SIZE + N * (FXMSS_HEIGHT as usize); // 4594
pub const SHRINCS_SF_SIGNATURE_SIZE_MIN: usize = 1 + N + 1 + FXMSS_SIGNATURE_SIZE_MIN; // 548
pub const SHRINCS_SF_SIGNATURE_SIZE_MAX: usize = 1 + N + 8 + FXMSS_SIGNATURE_SIZE_MAX; // 4619

pub const FORS_DIGEST_SIZE: usize = 17; // ceildiv(10 * 13, 8)
pub const FORS_SIGNATURE_SIZE: usize = N * SPHX_FORS_COUNT * (SPHX_FORS_HEIGHT + 1); // 2240
pub const SPHX_TREE_INDEX_BITS: usize = SPHX_XMSS_HEIGHT * (SPHX_LAYER_COUNT - 1); // 36
pub const SPHX_DIGEST_TREE_INDEX_SIZE: usize = 5; // ceildiv(36, 8)
pub const SPHX_DIGEST_LEAF_INDEX_SIZE: usize = 2; // ceildiv(9, 8)
pub const SPHX_DIGEST_PREFIX_SIZE: usize =
    FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE + SPHX_DIGEST_LEAF_INDEX_SIZE; // 24
pub const SPHX_SIGNATURE_SIZE: usize = N + FORS_SIGNATURE_SIZE + HYPERTREE_SIGNATURE_SIZE; // 5776
pub const SHRINCS_SL_SIGNATURE_SIZE: usize = 1 + SPHX_SIGNATURE_SIZE; // 5777

pub const SHRINCS_SEED_SIZE: usize = 48;
pub const SHRINCS_PUBKEY_SIZE: usize = 48;
pub const SHRINCS_SECKEY_SIZE: usize = 82;

pub const FXMSS_SHAPE_UNBALANCED: u8 = 0;
pub const FXMSS_SHAPE_BALANCED: u8 = 1;

// ADRS type flags
const SL_WOTS_TW_HASH: u8 = 0;
const SL_WOTS_TW_PK: u8 = 1;
const SL_XMSS_TREE: u8 = 2;
const SL_FORS_TREE: u8 = 3;
const SL_FORS_ROOTS: u8 = 4;
const SL_WOTS_TW_PRF: u8 = 5;
const SL_FORS_PRF: u8 = 6;
const SF_WOTS_C_HASH: u8 = 16;
const SF_WOTS_C_PK: u8 = 17;
const SF_FXMSS_TREE: u8 = 18;
const SF_WOTS_C_PRF: u8 = 21;
const SF_WOTS_C_GRIND: u8 = 22;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShrincsError {
    InvalidFxmssStructure,
    WotsCGrindExhausted,
    ContextTooLong,
    InvalidCache,
    UnsupportedCacheStructure,
    StateExhausted,
    #[cfg(feature = "fault-checks")]
    ComputationFault,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TreeShape {
    Unbalanced,
    Balanced,
}

impl TreeShape {
    pub fn to_byte(self) -> u8 {
        match self {
            Self::Unbalanced => FXMSS_SHAPE_UNBALANCED,
            Self::Balanced => FXMSS_SHAPE_BALANCED,
        }
    }

    pub fn from_byte(b: u8) -> Result<Self, ShrincsError> {
        match b {
            FXMSS_SHAPE_UNBALANCED => Ok(Self::Unbalanced),
            FXMSS_SHAPE_BALANCED => Ok(Self::Balanced),
            _ => Err(ShrincsError::InvalidFxmssStructure),
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Unbalanced => "UXMSS",
            Self::Balanced => "BXMSS",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FxmssStructure {
    pub shape: TreeShape,
    pub depth: u8,
}

impl FxmssStructure {
    pub fn new(shape: TreeShape, depth: u8) -> Result<Self, ShrincsError> {
        if depth == 0 || (shape == TreeShape::Balanced && depth > BXMSS_MAX_DEPTH) {
            return Err(ShrincsError::InvalidFxmssStructure);
        }
        Ok(Self { shape, depth })
    }

    pub fn from_bytes(bytes: [u8; 2]) -> Result<Self, ShrincsError> {
        let shape = TreeShape::from_byte(bytes[0])?;
        Self::new(shape, bytes[1])
    }

    pub fn to_bytes(self) -> [u8; 2] {
        [self.shape.to_byte(), self.depth]
    }

    /// Total number of stateful one-time signature slots in this FXMSS tree.
    pub fn stateful_budget(self) -> u64 {
        if self.depth == 0 {
            return 0;
        }
        match self.shape {
            TreeShape::Unbalanced => (self.depth as u64) + 1,
            TreeShape::Balanced => {
                if self.depth >= 64 {
                    u64::MAX
                } else {
                    1u64 << self.depth
                }
            }
        }
    }

    pub fn is_balanced(self) -> bool {
        self.shape == TreeShape::Balanced
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignaturePath {
    Stateful {
        leaf_height: u8,
        leaf_index: u64,
        leaf_depth: u8,
    },
    Stateless,
}

// ---------------------------------------------------------------------------
// Self-contained FIPS 180-4 SHA-256 with midstate support
// ---------------------------------------------------------------------------

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[inline(always)]
fn sha256_round([a, b, c, d, e, f, g, h]: [u32; 8], k: u32, word: u32) -> [u32; 8] {
    let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let ch = (e & f) ^ ((!e) & g);
    let t1 = h
        .wrapping_add(s1)
        .wrapping_add(ch)
        .wrapping_add(k)
        .wrapping_add(word);
    let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    let t2 = s0.wrapping_add(maj);
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

#[inline(always)]
fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        let j = i * 4;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        [a, b, c, d, e, f, g, h] = sha256_round([a, b, c, d, e, f, g, h], SHA256_K[i], w[i]);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
    wipe(&mut w, 0);
}

struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Drop for Sha256 {
    fn drop(&mut self) {
        wipe(&mut self.state, 0);
        wipe(&mut self.buf, 0);
    }
}

impl Sha256 {
    #[inline]
    fn new() -> Self {
        Self {
            state: SHA256_IV,
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    #[inline]
    fn from_midstate(state: [u32; 8], total_len: u64) -> Self {
        Self {
            state,
            buf: [0u8; 64],
            buf_len: 0,
            total_len,
        }
    }

    #[inline]
    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u64;

        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                sha256_compress(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }

        while data.len() >= 64 {
            let block: &[u8; 64] = data[..64].try_into().unwrap();
            sha256_compress(&mut self.state, block);
            data = &data[64..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    #[inline]
    fn finalize(&mut self) -> [u8; 32] {
        let bit_len = self.total_len * 8;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;

        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            sha256_compress(&mut self.state, &self.buf);
            self.buf = [0u8; 64];
            self.buf_len = 0;
        } else {
            self.buf[self.buf_len..56].fill(0);
        }

        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        sha256_compress(&mut self.state, &self.buf);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    #[inline]
    fn finalize_16(&mut self) -> [u8; 16] {
        let mut full = self.finalize();
        let mut out = [0u8; 16];
        out.copy_from_slice(&full[..16]);
        wipe(&mut full, 0);
        out
    }
}

/// Precomputed SHA-256 midstate after absorbing `pk_seed || [0u8; 48]`.
#[derive(Clone, Copy)]
struct PkSeedMidstate {
    state: [u32; 8],
}

impl PkSeedMidstate {
    fn new(pk_seed: &[u8; N]) -> Self {
        let mut state = SHA256_IV;
        let mut block = [0u8; 64];
        block[..N].copy_from_slice(pk_seed);
        sha256_compress(&mut state, &block);
        Self { state }
    }

    /// Fast single-block hash for `adrs[22] || payload[<=33]` (total <= 55 bytes).
    #[inline(always)]
    fn hash_adrs_short(&self, adrs: &[u8; 22], payload: &[u8]) -> [u8; N] {
        debug_assert!(payload.len() <= 33);
        let mut state = self.state;
        let mut block = [0u8; 64];
        block[..22].copy_from_slice(adrs);
        block[22..22 + payload.len()].copy_from_slice(payload);
        let tail_len = 22 + payload.len();
        block[tail_len] = 0x80;
        let bit_len = ((64 + tail_len) as u64) * 8;
        block[56..64].copy_from_slice(&bit_len.to_be_bytes());
        sha256_compress(&mut state, &block);
        let mut out = [0u8; N];
        for i in 0..4 {
            out[i * 4..i * 4 + 4].copy_from_slice(&state[i].to_be_bytes());
        }
        wipe(&mut state, 0);
        wipe(&mut block, 0);
        out
    }

    /// Four independently addressed, one-block hashes. Every lane shares the
    /// public-seed midstate, and each lane has its own address and message.
    #[inline]
    fn hash_adrs_short4<const P: usize>(
        &self,
        addresses: &[[u8; 22]; 4],
        payloads: [&[u8; P]; 4],
    ) -> [[u8; N]; 4] {
        assert!(P <= 33);
        let mut blocks = neon::Blocks4([[0u8; 64]; 4]);
        for lane in 0..4 {
            blocks.0[lane][..22].copy_from_slice(&addresses[lane]);
            blocks.0[lane][22..22 + P].copy_from_slice(payloads[lane]);
            blocks.0[lane][22 + P] = 0x80;
            blocks.0[lane][56..].copy_from_slice(&(((64 + 22 + P) as u64) * 8).to_be_bytes());
        }
        let out = neon::compress4_16(self.state, &blocks);
        wipe(&mut blocks.0, [0; 64]);
        out
    }

    fn hash_grind4(&self, prefix: &[u8; 10], digest: &[u8; 32], first: u16) -> [[u8; N]; 4] {
        let mut blocks = neon::Blocks4([[0u8; 64]; 4]);
        for lane in 0..4 {
            blocks.0[lane][..10].copy_from_slice(prefix);
            blocks.0[lane][10..42].copy_from_slice(digest);
            blocks.0[lane][50..52].copy_from_slice(&(first + lane as u16).to_be_bytes());
            blocks.0[lane][52] = 0x80;
            blocks.0[lane][56..].copy_from_slice(&(116u64 * 8).to_be_bytes());
        }
        let out = neon::compress4_16(self.state, &blocks);
        wipe(&mut blocks.0, [0; 64]);
        out
    }

    /// Streaming hash for `adrs[22] || payload` of arbitrary length.
    #[inline]
    fn hash_adrs_slice(&self, adrs: &[u8; 22], payload: &[u8]) -> [u8; N] {
        let mut h = Sha256::from_midstate(self.state, 64);
        h.update(adrs);
        h.update(payload);
        h.finalize_16()
    }

    /// Fast single-block hash for `H_grind`:
    /// `pk_seed || zeros(48) || adrs[..10] || digest[32] || zeros(8) || counter[2]`.
    #[inline(always)]
    fn hash_grind(&self, adrs_prefix: &[u8; 10], digest: &[u8; 32], counter: u16) -> [u8; N] {
        let mut state = self.state;
        let mut block = [0u8; 64];
        block[..10].copy_from_slice(adrs_prefix);
        block[10..42].copy_from_slice(digest);
        // bytes 42..50 are already 0
        block[50..52].copy_from_slice(&counter.to_be_bytes());
        block[52] = 0x80;
        let bit_len: u64 = (64 + 52) * 8;
        block[56..64].copy_from_slice(&bit_len.to_be_bytes());
        sha256_compress(&mut state, &block);
        let mut out = [0u8; N];
        for i in 0..4 {
            out[i * 4..i * 4 + 4].copy_from_slice(&state[i].to_be_bytes());
        }
        out
    }
}

fn hmac_sha256(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    debug_assert!(key.len() <= 64);
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..key.len() {
        ipad[i] ^= key[i];
        opad[i] ^= key[i];
    }

    let mut inner = Sha256::new();
    inner.update(&ipad);
    wipe(&mut ipad, 0);
    for p in parts {
        inner.update(p);
    }
    let mut inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(&opad);
    wipe(&mut opad, 0);
    outer.update(&inner_hash);
    wipe(&mut inner_hash, 0);
    outer.finalize()
}

// ---------------------------------------------------------------------------
// Utilities & ADRS serialization
// ---------------------------------------------------------------------------

#[inline]
const fn ceildiv(a: usize, b: usize) -> usize {
    (a + b - 1) / b
}

/// Normative `base_2b` decomposition (handles 4-bit WOTS & 13-bit FORS).
fn base_2b(x: &[u8], b: usize, out_len: usize) -> Vec<u32> {
    let mut out = vec![0u32; out_len];
    let mut j: usize = 0;
    let mut bits: usize = 0;
    let mut total: u64 = 0;

    for slot in &mut out {
        let refills = if b > bits { ceildiv(b - bits, 8) } else { 0 };
        for _ in 0..refills {
            let byte = if j < x.len() { x[j] as u64 } else { 0 };
            total = (total << 8) + byte;
            j += 1;
            bits += 8;
        }
        bits -= b;
        *slot = (total >> bits) as u32;
        if bits == 0 {
            total = 0;
        } else {
            total &= (1u64 << bits) - 1;
        }
    }
    out
}

/// Fast specialized `base_2b` for `b = 4`, `out_len = 32` (16 bytes -> 32 nibbles).
#[inline(always)]
fn base_16_nibbles(x: &[u8; 16]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..16 {
        out[i * 2] = x[i] >> 4;
        out[i * 2 + 1] = x[i] & 0x0f;
    }
    out
}

#[inline(always)]
fn pack_adrs(height: u8, index: u64, adrs_type: u8, w1: u32, w2: u32, w3: u32) -> [u8; 22] {
    let mut buf = [0u8; 22];
    buf[0] = height;
    buf[1..9].copy_from_slice(&index.to_be_bytes());
    buf[9] = adrs_type;
    buf[10..14].copy_from_slice(&w1.to_be_bytes());
    buf[14..18].copy_from_slice(&w2.to_be_bytes());
    buf[18..22].copy_from_slice(&w3.to_be_bytes());
    buf
}

#[inline(always)]
fn pack_adrs_prefix(height: u8, index: u64, adrs_type: u8) -> [u8; 10] {
    let mut buf = [0u8; 10];
    buf[0] = height;
    buf[1..9].copy_from_slice(&index.to_be_bytes());
    buf[9] = adrs_type;
    buf
}

// ---------------------------------------------------------------------------
// Message digest & PRF_msg functions
// ---------------------------------------------------------------------------

fn h_msg_sl(
    r: &[u8; N],
    pk_seed: &[u8; N],
    sl_root: &[u8; N],
    ctx: &[u8],
    sf_root: &[u8; N],
    msg: &[u8],
) -> [u8; 32] {
    let prefix = [0u8, ctx.len() as u8];
    let mut inner = Sha256::new();
    inner.update(r);
    inner.update(pk_seed);
    inner.update(sl_root);
    inner.update(&prefix);
    inner.update(ctx);
    inner.update(sf_root);
    inner.update(msg);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(r);
    outer.update(pk_seed);
    outer.update(&inner_hash);
    outer.update(&[0u8; 4]);
    outer.finalize()
}

fn prf_msg_sl(
    sk_prf: &[u8; N],
    opt_rand: &[u8; N],
    ctx: &[u8],
    sf_root: &[u8; N],
    msg: &[u8],
) -> [u8; N] {
    let prefix = [0u8, ctx.len() as u8];
    let mut mac = hmac_sha256(sk_prf, &[opt_rand, &prefix, ctx, sf_root, msg]);
    let mut out = [0u8; N];
    out.copy_from_slice(&mac[..N]);
    wipe(&mut mac, 0);
    out
}

fn h_msg_sf(
    r: &[u8; N],
    pk_seed: &[u8; N],
    sf_root: &[u8; N],
    leaf_height: u8,
    leaf_index: u64,
    ctx: &[u8],
    sl_root: &[u8; N],
    msg: &[u8],
) -> [u8; 32] {
    let mut leaf = [0u8; 9];
    leaf[0] = leaf_height;
    leaf[1..9].copy_from_slice(&leaf_index.to_be_bytes());
    let prefix = [0u8, ctx.len() as u8];

    let mut inner = Sha256::new();
    inner.update(r);
    inner.update(pk_seed);
    inner.update(sf_root);
    inner.update(&leaf);
    inner.update(&prefix);
    inner.update(ctx);
    inner.update(sl_root);
    inner.update(msg);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(r);
    outer.update(pk_seed);
    outer.update(&inner_hash);
    outer.update(&leaf);
    outer.finalize()
}

fn prf_msg_sf(
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
    leaf_height: u8,
    leaf_index: u64,
    ctx: &[u8],
    sl_root: &[u8; N],
    msg: &[u8],
) -> [u8; N] {
    let mut key = [0xffu8; 64];
    key[..N].copy_from_slice(sk_prf);
    let mut leaf = [0u8; 9];
    leaf[0] = leaf_height;
    leaf[1..9].copy_from_slice(&leaf_index.to_be_bytes());
    let prefix = [0u8, ctx.len() as u8];

    let mut mac = hmac_sha256(&key, &[pk_seed, &leaf, &prefix, ctx, sl_root, msg]);
    wipe(&mut key, 0);
    let mut out = [0u8; N];
    out.copy_from_slice(&mac[..N]);
    wipe(&mut mac, 0);
    out
}

// ---------------------------------------------------------------------------
// WOTS-TW (Stateless SLH-DSA path)
// ---------------------------------------------------------------------------

#[inline]
fn wots_tw_chain_iter(
    mut node: [u8; N],
    start: u32,
    stop: u32,
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
    chain_index: u32,
) -> [u8; N] {
    for j in start..stop {
        let adrs = pack_adrs(
            layer,
            tree_address,
            SL_WOTS_TW_HASH,
            keypair_index,
            chain_index,
            j,
        );
        node = mid.hash_adrs_short(&adrs, &node);
    }
    node
}

fn wots_tw_message_to_indexes(message: &[u8; N]) -> [u8; WOTS_TW_CHAIN_COUNT] {
    let nibbles = base_16_nibbles(message);
    let sum: u32 = nibbles.iter().map(|&v| v as u32).sum();
    let checksum = WOTS_TW_CHECKSUM_MAX - sum;

    let mut out = [0u8; WOTS_TW_CHAIN_COUNT];
    out[..WOTS_TW_CHAIN_COUNT1].copy_from_slice(&nibbles);
    for i in 0..WOTS_TW_CHAIN_COUNT2 {
        out[WOTS_TW_CHAIN_COUNT1 + WOTS_TW_CHAIN_COUNT2 - 1 - i] =
            ((checksum >> (WOTS_TW_CHAIN_BITS * i)) & 0x0f) as u8;
    }
    out
}

/// Generate selected WOTS chain prefixes. Groups run up to four chains together,
/// with duplicate padding lanes for the final three WOTS-TW chains. Only a
/// single remaining chain uses scalar hashing. Chain stopping points
/// depend on the public message digest, and no extra secret material is retained.
fn wots_elements(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    prf_base: [u8; 22],
    hash_base: [u8; 22],
    stops: &[u8],
    out: &mut [u8],
) {
    assert_eq!(out.len(), stops.len() * N);
    let parallel = cfg!(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ));
    // Public-key generation accounts for almost all WOTS work. Every
    // chain goes to the tip, so all four lanes can advance in lockstep.
    #[cfg(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ))]
    if stops.iter().all(|&stop| stop == 15) {
        neon::wots_tips(&mid.state, &prf_base, &hash_base, sk_seed, out);
        return;
    }
    let mut first = 0;
    while first < stops.len() {
        let count = (stops.len() - first).min(4);
        if parallel && count > 1 {
            let mut adrs: [[u8; 22]; 4] = std::array::from_fn(|lane| {
                let mut a = prf_base;
                a[14..18].copy_from_slice(&((first + lane.min(count - 1)) as u32).to_be_bytes());
                a
            });
            let mut nodes = mid.hash_adrs_short4(&adrs, [sk_seed; 4]);
            let mut next = [[0; N]; 4];
            let max_stop = *stops[first..first + count].iter().max().unwrap();
            for step in 0..max_stop {
                for lane in 0..4 {
                    adrs[lane] = hash_base;
                    adrs[lane][14..18]
                        .copy_from_slice(&((first + lane.min(count - 1)) as u32).to_be_bytes());
                    adrs[lane][18..22].copy_from_slice(&(step as u32).to_be_bytes());
                }
                next = mid.hash_adrs_short4(&adrs, nodes.each_ref());
                for lane in 0..4 {
                    if step < stops[first + lane.min(count - 1)] {
                        nodes[lane] = next[lane];
                    }
                }
            }
            for lane in 0..count {
                out[(first + lane) * N..(first + lane + 1) * N].copy_from_slice(&nodes[lane]);
            }
            wipe(&mut nodes, [0; N]);
            wipe(&mut next, [0; N]);
            first += count;
        } else {
            let mut adrs = prf_base;
            adrs[14..18].copy_from_slice(&(first as u32).to_be_bytes());
            let mut node = mid.hash_adrs_short(&adrs, sk_seed);
            adrs = hash_base;
            adrs[14..18].copy_from_slice(&(first as u32).to_be_bytes());
            for step in 0..stops[first] {
                adrs[18..22].copy_from_slice(&(step as u32).to_be_bytes());
                node = mid.hash_adrs_short(&adrs, &node);
            }
            out[first * N..(first + 1) * N].copy_from_slice(&node);
            wipe(&mut node, 0);
            first += 1;
        }
    }
}

fn wots_tw_pubkey_gen(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
) -> [u8; N] {
    let mut wots_pk = [0u8; WOTS_TW_CHAINS_SIZE];
    wots_elements(
        sk_seed,
        mid,
        pack_adrs(layer, tree_address, SL_WOTS_TW_PRF, keypair_index, 0, 0),
        pack_adrs(layer, tree_address, SL_WOTS_TW_HASH, keypair_index, 0, 0),
        &[15; WOTS_TW_CHAIN_COUNT],
        &mut wots_pk,
    );
    let pk_adrs = pack_adrs(layer, tree_address, SL_WOTS_TW_PK, keypair_index, 0, 0);
    mid.hash_adrs_slice(&pk_adrs, &wots_pk)
}

fn wots_leaves(
    seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree: u64,
    first: u32,
) -> [[u8; N]; 4] {
    #[cfg(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ))]
    {
        let prf = pack_adrs(layer, tree, SL_WOTS_TW_PRF, first, 0, 0);
        let hash = pack_adrs(layer, tree, SL_WOTS_TW_HASH, first, 0, 0);
        let pk = pack_adrs(layer, tree, SL_WOTS_TW_PK, first, 0, 0);
        neon::leaf_keys(&mid.state, &prf, &hash, &pk, seed)
    }
    #[cfg(not(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    )))]
    std::array::from_fn(|i| wots_tw_pubkey_gen(seed, mid, layer, tree, first + i as u32))
}

/// Each WOTS-TW address must always sign the same value. Rebuild it from the
/// address and seeds, independently of the signature and its authentication
/// path. A fault in a shared sibling could otherwise pass final verification.
#[cfg(feature = "fault-checks")]
#[inline(never)]
fn recompute_wots_message(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
) -> [u8; N] {
    let mid = PkSeedMidstate::new(pk_seed);
    if layer > 0 {
        // Invert the address split used to advance to this layer.
        let child_tree = (tree_address << SPHX_XMSS_HEIGHT) | u64::from(keypair_index);
        return xmss_treehash(sk_seed, &mid, layer - 1, child_tree, None).0;
    }

    // The FORS public key depends only on the address and seeds. The target
    // leaf selects an authentication path, so any target gives the same root.
    let mut roots = [0u8; SPHX_FORS_COUNT * N];
    for (i, slot) in roots.chunks_exact_mut(N).enumerate() {
        let (mut preimage, _, root) =
            fors_tree_sign_and_root(sk_seed, &mid, 0, tree_address, keypair_index, i as u32, 0);
        wipe(&mut preimage, 0);
        slot.copy_from_slice(&root);
    }
    let adrs = pack_adrs(0, tree_address, SL_FORS_ROOTS, keypair_index, 0, 0);
    mid.hash_adrs_slice(&adrs, &roots)
}

fn wots_tw_sign(
    message: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
) -> Result<[u8; WOTS_TW_CHAINS_SIZE], ShrincsError> {
    #[cfg(feature = "fault-checks")]
    if recompute_wots_message(sk_seed, pk_seed, layer, tree_address, keypair_index) != *message {
        return Err(ShrincsError::ComputationFault);
    }
    let indexes = wots_tw_message_to_indexes(message);
    let mut sig = [0u8; WOTS_TW_CHAINS_SIZE];
    wots_elements(
        sk_seed,
        &PkSeedMidstate::new(pk_seed),
        pack_adrs(layer, tree_address, SL_WOTS_TW_PRF, keypair_index, 0, 0),
        pack_adrs(layer, tree_address, SL_WOTS_TW_HASH, keypair_index, 0, 0),
        &indexes,
        &mut sig,
    );
    Ok(sig)
}

fn wots_tw_pubkey_from_sig(
    signature: &[u8],
    message: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
) -> [u8; N] {
    let indexes = wots_tw_message_to_indexes(message);
    let mut wots_pk = [0u8; WOTS_TW_CHAINS_SIZE];
    for i in 0..WOTS_TW_CHAIN_COUNT {
        let mut node = [0u8; N];
        node.copy_from_slice(&signature[i * N..(i + 1) * N]);
        let tip = wots_tw_chain_iter(
            node,
            indexes[i] as u32,
            15,
            mid,
            layer,
            tree_address,
            keypair_index,
            i as u32,
        );
        wots_pk[i * N..(i + 1) * N].copy_from_slice(&tip);
    }
    let pk_adrs = pack_adrs(layer, tree_address, SL_WOTS_TW_PK, keypair_index, 0, 0);
    mid.hash_adrs_slice(&pk_adrs, &wots_pk)
}

// ---------------------------------------------------------------------------
// WOTS+C (Stateful FXMSS path)
// ---------------------------------------------------------------------------

#[inline]
fn wots_c_chain_iter(
    mut node: [u8; N],
    start: u32,
    stop: u32,
    mid: &PkSeedMidstate,
    node_height: u8,
    node_index: u64,
    chain_index: u32,
) -> [u8; N] {
    for j in start..stop {
        let adrs = pack_adrs(node_height, node_index, SF_WOTS_C_HASH, 0, chain_index, j);
        node = mid.hash_adrs_short(&adrs, &node);
    }
    node
}

fn wots_c_grind_to_constant_sum(
    mid: &PkSeedMidstate,
    message_digest: &[u8; 32],
    node_height: u8,
    node_index: u64,
) -> Result<(u16, [u8; WOTS_C_CHAIN_COUNT]), ShrincsError> {
    let prefix = pack_adrs_prefix(node_height, node_index, SF_WOTS_C_GRIND);
    let parallel = cfg!(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ));
    if parallel {
        for first in (0u32..65536).step_by(4) {
            let hashes = mid.hash_grind4(&prefix, message_digest, first as u16);
            // Lowest valid counter is mandatory, including inside a SIMD batch.
            for lane in 0..4 {
                let indexes = base_16_nibbles(&hashes[lane]);
                if indexes.iter().map(|&v| v as u32).sum::<u32>() == WOTS_C_CONSTANT_SUM {
                    return Ok(((first + lane as u32) as u16, indexes));
                }
            }
        }
    } else {
        for counter in 0u32..65536 {
            let hashed = mid.hash_grind(&prefix, message_digest, counter as u16);
            let indexes = base_16_nibbles(&hashed);
            if indexes.iter().map(|&v| v as u32).sum::<u32>() == WOTS_C_CONSTANT_SUM {
                return Ok((counter as u16, indexes));
            }
        }
    }
    Err(ShrincsError::WotsCGrindExhausted)
}

fn wots_c_map_digest(
    mid: &PkSeedMidstate,
    message_digest: &[u8; 32],
    node_height: u8,
    node_index: u64,
    counter: u16,
) -> Option<[u8; WOTS_C_CHAIN_COUNT]> {
    let prefix = pack_adrs_prefix(node_height, node_index, SF_WOTS_C_GRIND);
    let hashed = mid.hash_grind(&prefix, message_digest, counter);
    let indexes = base_16_nibbles(&hashed);
    let sum: u32 = indexes.iter().map(|&v| v as u32).sum();
    if sum == WOTS_C_CONSTANT_SUM {
        Some(indexes)
    } else {
        None
    }
}

fn wots_c_pubkey_gen(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    node_height: u8,
    node_index: u64,
    tree_balanced: bool,
    tree_depth: u8,
) -> [u8; N] {
    let word1 = ((tree_balanced as u32) << 24) | ((tree_depth as u32) << 16);
    let mut wots_pk = [0u8; WOTS_C_CHAINS_SIZE];
    wots_elements(
        sk_seed,
        mid,
        pack_adrs(node_height, node_index, SF_WOTS_C_PRF, word1, 0, 0),
        pack_adrs(node_height, node_index, SF_WOTS_C_HASH, 0, 0, 0),
        &[15; WOTS_C_CHAIN_COUNT],
        &mut wots_pk,
    );
    let pk_adrs = pack_adrs(node_height, node_index, SF_WOTS_C_PK, 0, 0, 0);
    mid.hash_adrs_slice(&pk_adrs, &wots_pk)
}

fn wots_c_sign(
    message_digest: &[u8; 32],
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    node_height: u8,
    node_index: u64,
    tree_balanced: bool,
    tree_depth: u8,
) -> Result<[u8; 2 + WOTS_C_CHAINS_SIZE], ShrincsError> {
    let (counter, indexes) =
        wots_c_grind_to_constant_sum(mid, message_digest, node_height, node_index)?;
    let word1 = ((tree_balanced as u32) << 24) | ((tree_depth as u32) << 16);
    let mut sig = [0u8; 2 + WOTS_C_CHAINS_SIZE];
    sig[..2].copy_from_slice(&counter.to_be_bytes());
    wots_elements(
        sk_seed,
        mid,
        pack_adrs(node_height, node_index, SF_WOTS_C_PRF, word1, 0, 0),
        pack_adrs(node_height, node_index, SF_WOTS_C_HASH, 0, 0, 0),
        &indexes,
        &mut sig[2..],
    );
    Ok(sig)
}

fn wots_c_pubkey_from_sig(
    signature: &[u8],
    message_digest: &[u8; 32],
    mid: &PkSeedMidstate,
    node_height: u8,
    node_index: u64,
) -> Option<[u8; N]> {
    let counter = u16::from_be_bytes([signature[0], signature[1]]);
    let indexes = wots_c_map_digest(mid, message_digest, node_height, node_index, counter)?;
    let mut wots_pk = [0u8; WOTS_C_CHAINS_SIZE];
    for i in 0..WOTS_C_CHAIN_COUNT {
        let mut node = [0u8; N];
        node.copy_from_slice(&signature[2 + i * N..2 + (i + 1) * N]);
        let tip = wots_c_chain_iter(
            node,
            indexes[i] as u32,
            15,
            mid,
            node_height,
            node_index,
            i as u32,
        );
        wots_pk[i * N..(i + 1) * N].copy_from_slice(&tip);
    }
    let pk_adrs = pack_adrs(node_height, node_index, SF_WOTS_C_PK, 0, 0, 0);
    Some(mid.hash_adrs_slice(&pk_adrs, &wots_pk))
}

// ---------------------------------------------------------------------------
// XMSS & Hypertree (Stateless path) — stack-safe single-pass treehash
// ---------------------------------------------------------------------------

/// Computes the root of a full XMSS tree (height `SPHX_XMSS_HEIGHT = 9`, 512 leaves),
/// optionally capturing the authentication path for `auth_leaf_idx`.
fn xmss_treehash(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    auth_leaf_idx: Option<u32>,
) -> ([u8; N], [[u8; N]; SPHX_XMSS_HEIGHT]) {
    xmss_subtree(
        sk_seed,
        mid,
        layer,
        tree_address,
        auth_leaf_idx,
        0,
        SPHX_XMSS_HEIGHT,
    )
}

// The subtree starts at an aligned global leaf index. Keep global indices
// for both the WOTS keys and the internal node addresses.
fn xmss_subtree(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    auth_leaf_idx: Option<u32>,
    first: u32,
    height: usize,
) -> ([u8; N], [[u8; N]; SPHX_XMSS_HEIGHT]) {
    let leaf_count = 1u32 << height;
    debug_assert_eq!(first % leaf_count, 0);
    let mut stack: [([u8; N], u32); SPHX_XMSS_HEIGHT + 1] = [([0u8; N], 0); SPHX_XMSS_HEIGHT + 1];
    let mut sp: usize = 0;
    let mut auth = [[0u8; N]; SPHX_XMSS_HEIGHT];

    debug_assert!(height >= 2);
    for base in (first..first + leaf_count).step_by(4) {
        let leaves = wots_leaves(sk_seed, mid, layer, tree_address, base);
        for (lane, mut node) in leaves.into_iter().enumerate() {
            let idx = base + lane as u32;
            let mut h: u32 = 0;
            let mut cur_idx = idx;

            if let Some(target) = auth_leaf_idx {
                if cur_idx == (target ^ 1) {
                    auth[0] = node;
                }
            }

            while sp > 0 && stack[sp - 1].1 == h {
                sp -= 1;
                let left = stack[sp].0;
                let parent_idx = cur_idx >> 1;
                let parent_h = h + 1;
                let mut combined = [0u8; 32];
                combined[..N].copy_from_slice(&left);
                combined[N..].copy_from_slice(&node);
                let adrs = pack_adrs(layer, tree_address, SL_XMSS_TREE, 0, parent_h, parent_idx);
                node = mid.hash_adrs_short(&adrs, &combined);
                cur_idx = parent_idx;
                h = parent_h;

                if let Some(target) = auth_leaf_idx {
                    if (h as usize) < height && cur_idx == ((target >> h) ^ 1) {
                        auth[h as usize] = node;
                    }
                }
            }

            stack[sp] = (node, h);
            sp += 1;
        }
    }

    (stack[0].0, auth)
}

fn xmss_pubkey_from_sig(
    keypair_index: u32,
    signature: &[u8],
    message: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
) -> [u8; N] {
    let wots_sig = &signature[..WOTS_TW_CHAINS_SIZE];
    let xmss_auth = &signature[WOTS_TW_CHAINS_SIZE..SPHX_XMSS_SIGNATURE_SIZE];
    let mut node =
        wots_tw_pubkey_from_sig(wots_sig, message, mid, layer, tree_address, keypair_index);

    for k in 0..SPHX_XMSS_HEIGHT {
        let parent_adrs = pack_adrs(
            layer,
            tree_address,
            SL_XMSS_TREE,
            0,
            (k + 1) as u32,
            keypair_index >> (k + 1),
        );
        let sibling = &xmss_auth[k * N..(k + 1) * N];
        let mut combined = [0u8; 32];
        if ((keypair_index >> k) & 1) == 1 {
            combined[..N].copy_from_slice(sibling);
            combined[N..].copy_from_slice(&node);
        } else {
            combined[..N].copy_from_slice(&node);
            combined[N..].copy_from_slice(sibling);
        }
        node = mid.hash_adrs_short(&parent_adrs, &combined);
    }
    node
}

// The layer immediately below the top has only 512 possible trees.
// Lazy, session-only entries are scoped to one validated TreeCache. Never
// import these roots from storage. Their reduction becomes a top WOTS message.
#[cfg(feature = "partial-cache")]
mod partial {
    use super::*;
    use std::sync::OnceLock;

    const HEIGHT: usize = 5;
    const ROOTS: usize = 1 << (SPHX_XMSS_HEIGHT - HEIGHT);
    pub(super) const LAYER: usize = SPHX_LAYER_COUNT - 2;
    type Roots = [[u8; N]; ROOTS];

    #[derive(Clone, Debug)]
    pub(super) struct Entry {
        roots: Roots,
        check: [u8; N],
    }

    pub(super) type Slot = OnceLock<Box<Entry>>;

    pub(super) fn empty() -> Vec<Slot> {
        (0..1 << SPHX_XMSS_HEIGHT)
            .map(|_| OnceLock::new())
            .collect()
    }

    // Protect against accidental corruption and swapped entries in RAM.
    // The reduced root commits to all 16 subtrees in their address order.
    fn checksum(key: &[u8; SHRINCS_PUBKEY_SIZE], tree: u64, root: &[u8; N]) -> [u8; N] {
        let mut h = Sha256::new();
        h.update(key);
        h.update(&tree.to_be_bytes());
        h.update(root);
        h.finalize_16()
    }

    pub(super) fn treehash(
        cache: &TreeCache,
        sk_seed: &[u8; N],
        mid: &PkSeedMidstate,
        tree: u64,
        target: u32,
        pending: &mut Option<Box<Entry>>,
    ) -> Result<([u8; N], [[u8; N]; SPHX_XMSS_HEIGHT]), ShrincsError> {
        let saved = cache.partial[tree as usize].get();
        let mut roots = saved.map_or([[0; N]; ROOTS], |entry| entry.roots);
        let selected = target as usize >> HEIGHT;
        let mut auth = [[0; N]; SPHX_XMSS_HEIGHT];
        for (i, root) in roots.iter_mut().enumerate() {
            if saved.is_some() && i != selected {
                continue;
            }
            let (computed, path) = xmss_subtree(
                sk_seed,
                mid,
                LAYER as u8,
                tree,
                Some(target),
                (i as u32) << HEIGHT,
                HEIGHT,
            );
            if i == selected {
                auth = path;
                if saved.is_some() && *root != computed {
                    return Err(ShrincsError::InvalidCache);
                }
            }
            *root = computed;
        }

        let mut nodes = roots;
        for level in HEIGHT..SPHX_XMSS_HEIGHT {
            auth[level] = nodes[((target as usize) >> level) ^ 1];
            for i in 0..(1 << (SPHX_XMSS_HEIGHT - level - 1)) {
                let adrs = pack_adrs(
                    LAYER as u8,
                    tree,
                    SL_XMSS_TREE,
                    0,
                    (level + 1) as u32,
                    i as u32,
                );
                nodes[i] = mid.hash_adrs_short(&adrs, nodes[2 * i..2 * i + 2].as_flattened());
            }
        }
        let check = checksum(&cache.pubkey, tree, &nodes[0]);
        if let Some(saved) = saved {
            if check != saved.check {
                return Err(ShrincsError::InvalidCache);
            }
        } else {
            *pending = Some(Box::new(Entry { roots, check }));
        }
        Ok((nodes[0], auth))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn partial_cache_agrees_on_boundaries_and_rejects_corruption() {
            let key = shrincs_keygen_cached(
                &[0x37; 48],
                FxmssStructure::new(TreeShape::Balanced, 8).unwrap(),
            )
            .unwrap();
            let seed = key.seckey[..N].try_into().unwrap();
            let mid = PkSeedMidstate::new(key.pubkey[..N].try_into().unwrap());
            let mut cache = key.cache;
            let tree = 511;
            for leaf in [0, 31, 32, 255, 256, 283, 480, 511] {
                let expected = xmss_treehash(seed, &mid, LAYER as u8, tree, Some(leaf));
                let mut pending = None;
                assert_eq!(
                    treehash(&cache, seed, &mid, tree, leaf, &mut pending).unwrap(),
                    expected
                );
                if leaf == 0 {
                    cache.partial[511].set(pending.unwrap()).unwrap();
                } else {
                    assert!(pending.is_none());
                }
            }
            let reject = |cache: &TreeCache, tree| {
                assert_eq!(
                    treehash(cache, seed, &mid, tree, 0, &mut None),
                    Err(ShrincsError::InvalidCache)
                );
            };
            cache.partial[511].get_mut().unwrap().roots[0][0] ^= 1;
            reject(&cache, tree);
            cache.partial[511].get_mut().unwrap().roots[0][0] ^= 1;
            cache.partial[511].get_mut().unwrap().roots[15][0] ^= 1;
            reject(&cache, tree);
            cache.partial[511].get_mut().unwrap().roots[15][0] ^= 1;
            cache.pubkey[17] ^= 1;
            reject(&cache, tree);
            cache.pubkey[17] ^= 1;
            cache.partial.swap(0, 511);
            reject(&cache, 0);
        }

        #[test]
        fn partial_cache_matches_full_signer_across_distinct_messages() {
            let mut key = shrincs_keygen_cached(
                &[0x37; 48],
                FxmssStructure::new(TreeShape::Balanced, 8).unwrap(),
            )
            .unwrap();
            let raw = key.cache.to_bytes(&key.seckey).unwrap();
            // These inputs select tree 176 at different leaves, 50 and 412.
            let sign = |cache: &TreeCache, i| {
                shrincs_sign_cached(&[i; 32], b"Comparison", &key.seckey, None, None, cache)
            };
            for i in [5, 9] {
                let (sig, path) = sign(&key.cache, i).unwrap();
                let expected =
                    shrincs_sign(&[i; 32], b"Comparison", &key.seckey, None, None).unwrap();
                assert!(shrincs_verify(&[i; 32], &sig, b"Comparison", &key.pubkey));
                assert_eq!((sig, path), expected);
                assert!(key.cache.partial[176].get().is_some());
                assert_eq!(
                    key.cache
                        .partial
                        .iter()
                        .filter(|s| s.get().is_some())
                        .count(),
                    1
                );
                assert_eq!(key.cache.to_bytes(&key.seckey).unwrap(), raw);
            }
            let mut restored =
                TreeCache::from_bytes(&raw, &key.seckey, key.cache.structure).unwrap();
            assert!(restored.partial.iter().all(|s| s.get().is_none()));
            restored.stateless_nodes[176][0] ^= 1;
            assert_eq!(sign(&restored, 5), Err(ShrincsError::InvalidCache));
            assert!(restored.partial[176].get().is_none());
            key.cache.partial[176].get_mut().unwrap().check[0] ^= 1;
            assert_eq!(sign(&key.cache, 9), Err(ShrincsError::InvalidCache));
        }
    }
}

fn hypertree_sign(
    mut message: [u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    mut tree_index: u64,
    mut leaf_index: u32,
    cache: Option<&TreeCache>,
    sig: &mut Vec<u8>,
) -> Result<(), ShrincsError> {
    let mid = PkSeedMidstate::new(pk_seed);
    #[cfg(feature = "partial-cache")]
    let mut pending = None;
    for j in 0..SPHX_LAYER_COUNT {
        // Both the cached top layer and freshly generated layers sign via
        // the same entry point, including the optional independent check.
        let mut wots_sig =
            wots_tw_sign(&message, sk_seed, pk_seed, j as u8, tree_index, leaf_index)?;
        sig.extend_from_slice(&wots_sig);
        wipe(&mut wots_sig, 0);
        if let Some(cached) = cache.filter(|_| j == SPHX_LAYER_COUNT - 1) {
            debug_assert_eq!(tree_index, 0);
            #[cfg(feature = "partial-cache")]
            if let Some(entry) = pending.take() {
                // Only retain a new tree when the signature of its root
                // reconstructs the trusted top-level WOTS public leaf.
                let wots = &sig[sig.len() - WOTS_TW_CHAINS_SIZE..];
                let pk =
                    wots_tw_pubkey_from_sig(wots, &message, &mid, j as u8, tree_index, leaf_index);
                if pk != *cached.stateless_node(0, leaf_index as usize) {
                    return Err(ShrincsError::InvalidCache);
                }
                let _ = cached.partial[leaf_index as usize].set(entry);
            }
            for level in 0..SPHX_XMSS_HEIGHT {
                sig.extend_from_slice(
                    cached.stateless_node(level, (leaf_index as usize >> level) ^ 1),
                );
            }
        } else {
            let full = || xmss_treehash(sk_seed, &mid, j as u8, tree_index, Some(leaf_index));
            #[cfg(feature = "partial-cache")]
            let (root, auth) = match cache.filter(|_| j == partial::LAYER) {
                Some(cache) => {
                    partial::treehash(cache, sk_seed, &mid, tree_index, leaf_index, &mut pending)?
                }
                None => full(),
            };
            #[cfg(not(feature = "partial-cache"))]
            let (root, auth) = full();
            sig.extend_from_slice(auth.as_flattened());
            message = root;
        }
        leaf_index = (tree_index & ((1u64 << SPHX_XMSS_HEIGHT) - 1)) as u32;
        tree_index >>= SPHX_XMSS_HEIGHT;
    }
    Ok(())
}

fn hypertree_verify(
    mut message: [u8; N],
    signature: &[u8],
    mid: &PkSeedMidstate,
    mut tree_index: u64,
    mut leaf_index: u32,
    sl_root: &[u8; N],
) -> bool {
    for j in 0..SPHX_LAYER_COUNT {
        let layer_sig =
            &signature[j * SPHX_XMSS_SIGNATURE_SIZE..(j + 1) * SPHX_XMSS_SIGNATURE_SIZE];
        message = xmss_pubkey_from_sig(leaf_index, layer_sig, &message, mid, j as u8, tree_index);
        leaf_index = (tree_index & ((1u64 << SPHX_XMSS_HEIGHT) - 1)) as u32;
        tree_index >>= SPHX_XMSS_HEIGHT;
    }
    &message == sl_root
}

// ---------------------------------------------------------------------------
// FXMSS (Stateful path) — stack-safe iterative implementation
// ---------------------------------------------------------------------------

/// Iterative FXMSS node computation (handles both unbalanced UXMSS up to depth 255
/// and balanced BXMSS trees without recursion stack overflow).
fn fxmss_node(
    sk_seed: &[u8; N],
    node_index: u64,
    node_height: u8,
    mid: &PkSeedMidstate,
    tree_balanced: bool,
    tree_depth: u8,
) -> [u8; N] {
    let node_depth = FXMSS_HEIGHT - node_height;

    if node_depth == tree_depth || (!tree_balanced && node_index == 1) {
        return wots_c_pubkey_gen(
            sk_seed,
            mid,
            node_height,
            node_index,
            tree_balanced,
            tree_depth,
        );
    }

    if !tree_balanced {
        // Unbalanced spine: node_index == 0 at node_depth < tree_depth.
        // Build bottom-up from depth `tree_depth` up to `node_depth`.
        let bottom_h = FXMSS_HEIGHT - tree_depth;
        let mut acc = wots_c_pubkey_gen(sk_seed, mid, bottom_h, 0, false, tree_depth);
        for d in (node_depth..tree_depth).rev() {
            let child_h = FXMSS_HEIGHT - (d + 1);
            let parent_h = FXMSS_HEIGHT - d;
            let right_leaf = wots_c_pubkey_gen(sk_seed, mid, child_h, 1, false, tree_depth);
            let mut combined = [0u8; 32];
            combined[..N].copy_from_slice(&acc);
            combined[N..].copy_from_slice(&right_leaf);
            let adrs = pack_adrs(parent_h, 0, SF_FXMSS_TREE, 0, 0, 0);
            acc = mid.hash_adrs_short(&adrs, &combined);
        }
        return acc;
    }

    // Balanced subtree of height `sub_h = tree_depth - node_depth` rooted at `(node_index, node_height)`.
    let sub_h = (tree_depth - node_depth) as usize;
    let leaf_h = FXMSS_HEIGHT - tree_depth;
    let leaf_base = node_index << sub_h;
    let leaf_count = 1u64 << sub_h;

    let mut stack: Vec<([u8; N], usize)> = Vec::with_capacity(sub_h + 1);
    for offset in 0..leaf_count {
        let leaf_idx = leaf_base + offset;
        let mut cur = wots_c_pubkey_gen(sk_seed, mid, leaf_h, leaf_idx, true, tree_depth);
        let mut cur_sub_h: usize = 0;
        let mut cur_idx = leaf_idx;

        while let Some(&(_, top_h)) = stack.last() {
            if top_h != cur_sub_h {
                break;
            }
            let (left, _) = stack.pop().unwrap();
            let parent_idx = cur_idx >> 1;
            let parent_sub_h = cur_sub_h + 1;
            let parent_fxmss_h = leaf_h + (parent_sub_h as u8);
            let mut combined = [0u8; 32];
            combined[..N].copy_from_slice(&left);
            combined[N..].copy_from_slice(&cur);
            let adrs = pack_adrs(parent_fxmss_h, parent_idx, SF_FXMSS_TREE, 0, 0, 0);
            cur = mid.hash_adrs_short(&adrs, &combined);
            cur_idx = parent_idx;
            cur_sub_h = parent_sub_h;
        }
        stack.push((cur, cur_sub_h));
    }

    stack[0].0
}

fn fxmss_sign(
    message_digest: &[u8; 32],
    sk_seed: &[u8; N],
    leaf_index: u64,
    leaf_height: u8,
    mid: &PkSeedMidstate,
    tree_balanced: bool,
    tree_depth: u8,
    cache: Option<&TreeCache>,
) -> Result<Vec<u8>, ShrincsError> {
    let leaf_depth = (FXMSS_HEIGHT - leaf_height) as usize;
    let wots_sig = wots_c_sign(
        message_digest,
        sk_seed,
        mid,
        leaf_height,
        leaf_index,
        tree_balanced,
        tree_depth,
    )?;

    let mut sig = Vec::with_capacity(2 + WOTS_C_CHAINS_SIZE + leaf_depth * N);
    sig.extend_from_slice(&wots_sig);

    for level in 0..leaf_depth {
        let sibling_index = leaf_index.checked_shr(level as u32).unwrap_or(0) ^ 1;
        let sibling_height = leaf_height + (level as u8);
        let node = if let Some(cached) = cache {
            *cached.stateful_node(level, sibling_index as usize)
        } else {
            fxmss_node(
                sk_seed,
                sibling_index,
                sibling_height,
                mid,
                tree_balanced,
                tree_depth,
            )
        };
        sig.extend_from_slice(&node);
    }

    Ok(sig)
}

fn fxmss_pubkey_from_sig(
    leaf_index: u64,
    leaf_height: u8,
    signature: &[u8],
    message_digest: &[u8; 32],
    mid: &PkSeedMidstate,
) -> Option<[u8; N]> {
    let leaf_depth = (FXMSS_HEIGHT - leaf_height) as usize;
    if signature.len() != 2 + WOTS_C_CHAINS_SIZE + leaf_depth * N {
        return None;
    }

    let wots_sig = &signature[..2 + WOTS_C_CHAINS_SIZE];
    let xmss_auth = &signature[2 + WOTS_C_CHAINS_SIZE..];

    let mut node = wots_c_pubkey_from_sig(wots_sig, message_digest, mid, leaf_height, leaf_index)?;

    for level in 0..leaf_depth {
        let ancestor_index = leaf_index.checked_shr(level as u32).unwrap_or(0);
        let parent_adrs = pack_adrs(
            leaf_height + (level as u8) + 1,
            ancestor_index >> 1,
            SF_FXMSS_TREE,
            0,
            0,
            0,
        );
        let sibling = &xmss_auth[level * N..(level + 1) * N];
        let mut combined = [0u8; 32];
        if (ancestor_index & 1) == 0 {
            combined[..N].copy_from_slice(&node);
            combined[N..].copy_from_slice(sibling);
        } else {
            combined[..N].copy_from_slice(sibling);
            combined[N..].copy_from_slice(&node);
        }
        node = mid.hash_adrs_short(&parent_adrs, &combined);
    }

    Some(node)
}

// ---------------------------------------------------------------------------
// FORS (Stateless SLH-DSA path) — stack-safe single-pass treehash
// ---------------------------------------------------------------------------

#[inline]
fn fors_sk_gen(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
    node_index: u32,
) -> [u8; N] {
    let adrs = pack_adrs(
        layer,
        tree_address,
        SL_FORS_PRF,
        keypair_index,
        0,
        node_index,
    );
    mid.hash_adrs_short(&adrs, sk_seed)
}

#[cfg(not(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
)))]
use self::fors_tree_sign_and_root_scalar as fors_tree_sign_and_root;

/// Level-at-a-time FORS treehash vectorizes both leaf and parent hashes. The
/// temporary heap buffer contains at most 8,192 public nodes (128 KiB), and is
/// reduced in place after each level. Only four secret preimages are live at
/// once. This materially benefits the stateless path on ARMv7 NEON.
#[cfg(all(
    any(target_arch = "arm", target_arch = "aarch64"),
    target_feature = "neon",
    not(feature = "force-scalar")
))]
fn fors_tree_sign_and_root(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
    tree_i: u32,
    target_local_leaf: u32,
) -> ([u8; N], [[u8; N]; SPHX_FORS_HEIGHT], [u8; N]) {
    let leaf_count = 1usize << SPHX_FORS_HEIGHT;
    let base = tree_i * leaf_count as u32;
    let prf = pack_adrs(layer, tree_address, SL_FORS_PRF, keypair_index, 0, 0);
    let tree = pack_adrs(layer, tree_address, SL_FORS_TREE, keypair_index, 0, 0);
    let mut auth = [[0u8; N]; SPHX_FORS_HEIGHT];
    let mut nodes = neon::fors_subtrees(
        &mid.state,
        &prf,
        &tree,
        sk_seed,
        base,
        target_local_leaf,
        &mut auth,
    );
    for level in SPHX_FORS_HEIGHT - 2..SPHX_FORS_HEIGHT {
        auth[level] = nodes[((target_local_leaf as usize) >> level) ^ 1];
        for i in 0..(1 << (SPHX_FORS_HEIGHT - level - 1)) {
            let address = pack_adrs(
                layer,
                tree_address,
                SL_FORS_TREE,
                keypair_index,
                (level + 1) as u32,
                (base >> (level + 1)) + i as u32,
            );
            nodes[i] = mid.hash_adrs_short(&address, nodes[2 * i..2 * i + 2].as_flattened());
        }
    }
    // Derive only the selected preimage again. This extra PRF per tree
    // keeps the other 8,191 preimages inside the fused batches.
    let selected_secret = fors_sk_gen(
        sk_seed,
        mid,
        layer,
        tree_address,
        keypair_index,
        base + target_local_leaf,
    );
    (selected_secret, auth, nodes[0])
}

fn fors_tree_sign_and_root_scalar(
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
    tree_i: u32,
    target_local_leaf: u32,
) -> ([u8; N], [[u8; N]; SPHX_FORS_HEIGHT], [u8; N]) {
    let leaves_per_tree = 1u32 << SPHX_FORS_HEIGHT;
    let base_leaf = tree_i * leaves_per_tree;
    let target_global = base_leaf + target_local_leaf;

    let mut stack: [([u8; N], u32); SPHX_FORS_HEIGHT + 1] = [([0u8; N], 0); SPHX_FORS_HEIGHT + 1];
    let mut sp: usize = 0;
    let mut auth = [[0u8; N]; SPHX_FORS_HEIGHT];
    let mut secret_preimage = [0u8; N];

    for local_idx in 0..leaves_per_tree {
        let global_idx = base_leaf + local_idx;
        let mut preimage =
            fors_sk_gen(sk_seed, mid, layer, tree_address, keypair_index, global_idx);
        if local_idx == target_local_leaf {
            secret_preimage = preimage;
        }
        let leaf_adrs = pack_adrs(
            layer,
            tree_address,
            SL_FORS_TREE,
            keypair_index,
            0,
            global_idx,
        );
        let mut node = mid.hash_adrs_short(&leaf_adrs, &preimage);
        wipe(&mut preimage, 0);
        let mut h: u32 = 0;
        let mut cur_idx = global_idx;

        if cur_idx == (target_global ^ 1) {
            auth[0] = node;
        }

        while sp > 0 && stack[sp - 1].1 == h {
            sp -= 1;
            let left = stack[sp].0;
            let parent_idx = cur_idx >> 1;
            let parent_h = h + 1;
            let mut combined = [0u8; 32];
            combined[..N].copy_from_slice(&left);
            combined[N..].copy_from_slice(&node);
            let adrs = pack_adrs(
                layer,
                tree_address,
                SL_FORS_TREE,
                keypair_index,
                parent_h,
                parent_idx,
            );
            node = mid.hash_adrs_short(&adrs, &combined);
            cur_idx = parent_idx;
            h = parent_h;

            if (h as usize) < SPHX_FORS_HEIGHT && cur_idx == ((target_global >> h) ^ 1) {
                auth[h as usize] = node;
            }
        }

        stack[sp] = (node, h);
        sp += 1;
    }

    (secret_preimage, auth, stack[0].0)
}

fn fors_sign_and_pk(
    message_digest: &[u8],
    sk_seed: &[u8; N],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
    sig: &mut Vec<u8>,
) -> [u8; N] {
    let index_set = base_2b(message_digest, SPHX_FORS_HEIGHT, SPHX_FORS_COUNT);
    let mut roots = [0u8; SPHX_FORS_COUNT * N];

    for i in 0..SPHX_FORS_COUNT {
        let (mut preimage, auth, root) = fors_tree_sign_and_root(
            sk_seed,
            mid,
            layer,
            tree_address,
            keypair_index,
            i as u32,
            index_set[i],
        );
        sig.extend_from_slice(&preimage);
        wipe(&mut preimage, 0);
        for level in 0..SPHX_FORS_HEIGHT {
            sig.extend_from_slice(&auth[level]);
        }
        roots[i * N..(i + 1) * N].copy_from_slice(&root);
    }

    let roots_adrs = pack_adrs(layer, tree_address, SL_FORS_ROOTS, keypair_index, 0, 0);
    mid.hash_adrs_slice(&roots_adrs, &roots)
}

fn fors_pubkey_from_sig(
    signature: &[u8],
    message_digest: &[u8],
    mid: &PkSeedMidstate,
    layer: u8,
    tree_address: u64,
    keypair_index: u32,
) -> [u8; N] {
    let index_set = base_2b(message_digest, SPHX_FORS_HEIGHT, SPHX_FORS_COUNT);
    let mut roots = [0u8; SPHX_FORS_COUNT * N];
    let stride = N * (SPHX_FORS_HEIGHT + 1);

    for i in 0..SPHX_FORS_COUNT {
        let offset = i * stride;
        let preimage = &signature[offset..offset + N];
        let tree_index = (i as u32) * (1u32 << SPHX_FORS_HEIGHT) + index_set[i];

        let leaf_adrs = pack_adrs(
            layer,
            tree_address,
            SL_FORS_TREE,
            keypair_index,
            0,
            tree_index,
        );
        let mut node = mid.hash_adrs_short(&leaf_adrs, preimage);

        for j in 0..SPHX_FORS_HEIGHT {
            let parent_adrs = pack_adrs(
                layer,
                tree_address,
                SL_FORS_TREE,
                keypair_index,
                (j + 1) as u32,
                tree_index >> (j + 1),
            );
            let sib_off = offset + N * (j + 1);
            let sibling = &signature[sib_off..sib_off + N];
            let mut combined = [0u8; 32];
            if ((tree_index >> j) & 1) == 1 {
                combined[..N].copy_from_slice(sibling);
                combined[N..].copy_from_slice(&node);
            } else {
                combined[..N].copy_from_slice(&node);
                combined[N..].copy_from_slice(sibling);
            }
            node = mid.hash_adrs_short(&parent_adrs, &combined);
        }
        roots[i * N..(i + 1) * N].copy_from_slice(&node);
    }

    let roots_adrs = pack_adrs(layer, tree_address, SL_FORS_ROOTS, keypair_index, 0, 0);
    mid.hash_adrs_slice(&roots_adrs, &roots)
}

// ---------------------------------------------------------------------------
// SLH-DSA stateless component
// ---------------------------------------------------------------------------

fn slh_dsa_digest_message(
    r: &[u8; N],
    pk_seed: &[u8; N],
    sl_root: &[u8; N],
    ctx: &[u8],
    sf_root: &[u8; N],
    message: &[u8],
) -> ([u8; FORS_DIGEST_SIZE], u64, u32) {
    let digest = h_msg_sl(r, pk_seed, sl_root, ctx, sf_root, message);

    let mut fors_digest = [0u8; FORS_DIGEST_SIZE];
    fors_digest.copy_from_slice(&digest[..FORS_DIGEST_SIZE]);

    let tree_slice = &digest[FORS_DIGEST_SIZE..FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE];
    let mut tree_val: u64 = 0;
    for &b in tree_slice {
        tree_val = (tree_val << 8) | (b as u64);
    }
    let tree_index = tree_val & ((1u64 << SPHX_TREE_INDEX_BITS) - 1);

    let leaf_slice =
        &digest[FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE..SPHX_DIGEST_PREFIX_SIZE];
    let mut leaf_val: u32 = 0;
    for &b in leaf_slice {
        leaf_val = (leaf_val << 8) | (b as u32);
    }
    let leaf_index = leaf_val & ((1u32 << SPHX_XMSS_HEIGHT) - 1);

    (fors_digest, tree_index, leaf_index)
}

fn slh_dsa_sign(
    message: &[u8],
    ctx: &[u8],
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
    sl_root: &[u8; N],
    sf_root: &[u8; N],
    opt_rand: Option<&[u8; N]>,
    cache: Option<&TreeCache>,
) -> Result<Vec<u8>, ShrincsError> {
    let mid = PkSeedMidstate::new(pk_seed);
    let rand_in = opt_rand.unwrap_or(pk_seed);
    let r = prf_msg_sl(sk_prf, rand_in, ctx, sf_root, message);
    let (fors_digest, tree_index, leaf_index) =
        slh_dsa_digest_message(&r, pk_seed, sl_root, ctx, sf_root, message);

    // One allocation for all fragments. A failed check must discard the
    // FORS preimages and any lower-layer WOTS signatures already produced.
    let mut out = Vec::with_capacity(SPHX_SIGNATURE_SIZE);
    out.extend_from_slice(&r);
    let fors_pk = fors_sign_and_pk(
        &fors_digest,
        sk_seed,
        &mid,
        0,
        tree_index,
        leaf_index,
        &mut out,
    );
    if let Err(error) = hypertree_sign(
        fors_pk, sk_seed, pk_seed, tree_index, leaf_index, cache, &mut out,
    ) {
        erase_secret(&mut out);
        return Err(error);
    }
    debug_assert_eq!(out.len(), SPHX_SIGNATURE_SIZE);
    Ok(out)
}

fn slh_dsa_verify(
    message: &[u8],
    signature: &[u8],
    ctx: &[u8],
    pk_seed: &[u8; N],
    sl_root: &[u8; N],
    sf_root: &[u8; N],
) -> bool {
    if signature.len() != SPHX_SIGNATURE_SIZE {
        return false;
    }
    let mid = PkSeedMidstate::new(pk_seed);
    let mut r = [0u8; N];
    r.copy_from_slice(&signature[..N]);
    let fors_sig = &signature[N..N + FORS_SIGNATURE_SIZE];
    let ht_sig = &signature[N + FORS_SIGNATURE_SIZE..SPHX_SIGNATURE_SIZE];

    let (fors_digest, tree_index, leaf_index) =
        slh_dsa_digest_message(&r, pk_seed, sl_root, ctx, sf_root, message);
    let fors_pk = fors_pubkey_from_sig(fors_sig, &fors_digest, &mid, 0, tree_index, leaf_index);
    hypertree_verify(fors_pk, ht_sig, &mid, tree_index, leaf_index, sl_root)
}

// ---------------------------------------------------------------------------
// Public-node cache. This is app-local precomputation, not a signature format.
// ---------------------------------------------------------------------------

const CACHE_MAGIC: &[u8; 8] = b"SHRCCH02";
const CACHE_SPEC: &[u8; 40] = b"4a01ad55578d83931ffa4b29f6a8931691725a12";
const CACHE_HEADER_LEN: usize = 110;
const CACHE_VERSION: u32 = 2;
pub const MAX_CACHED_BXMSS_DEPTH: u8 = 12;

// SK.seed || SK.prf is the private half of the identity. The remaining
// bytes are the public seed, both roots and the tree structure. Neither
// the next XMSS index nor the high-water mark belongs to this identity.
fn cache_owner(seckey: &[u8; SHRINCS_SECKEY_SIZE]) -> [u8; 32] {
    hmac_sha256(
        &seckey[..32],
        &[b"SHRINCS cache owner v2\0", CACHE_SPEC, &seckey[32..]],
    )
}

// The file header already contains the public seed, roots and structure.
// Authenticate all bytes, including the version, spec ID and node counts.
fn cache_mac(seckey: &[u8; SHRINCS_SECKEY_SIZE], body: &[u8]) -> [u8; 32] {
    hmac_sha256(&seckey[..32], &[b"SHRINCS cache file v2\0", body])
}

fn tags_match(expected: &[u8; 32], actual: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= expected[i] ^ actual[i];
    }
    std::hint::black_box(diff) == 0
}

/// Complete BXMSS and top stateless XMSS trees, stored leaves-first by level.
/// These nodes are public. Secret WOTS chain intermediates are never cached.
#[derive(Clone)]
pub struct TreeCache {
    // Session-only tag. Never serialize it or retain the MAC key here.
    owner: [u8; 32],
    pubkey: [u8; SHRINCS_PUBKEY_SIZE],
    structure: FxmssStructure,
    stateful_nodes: Vec<[u8; N]>,
    stateless_nodes: Vec<[u8; N]>,
    #[cfg(feature = "partial-cache")]
    partial: Vec<partial::Slot>,
}

pub struct GeneratedKey {
    pub seckey: [u8; SHRINCS_SECKEY_SIZE],
    pub pubkey: [u8; SHRINCS_PUBKEY_SIZE],
    pub cache: TreeCache,
    /// Includes all stateful public-node precomputation performed during keygen.
    pub stateful_us: u128,
    /// Includes all top stateless public-node precomputation during keygen.
    pub stateless_us: u128,
}

fn cache_node_count(depth: usize) -> usize {
    (1usize << (depth + 1)) - 1
}

fn level_offset(depth: usize, level: usize) -> usize {
    (1usize << (depth + 1)) - (1usize << (depth + 1 - level))
}

fn cached_parent_address(
    structure: FxmssStructure,
    stateful: bool,
    level: usize,
    index: usize,
) -> [u8; 22] {
    if stateful {
        pack_adrs(
            FXMSS_HEIGHT - structure.depth + level as u8,
            index as u64,
            SF_FXMSS_TREE,
            0,
            0,
            0,
        )
    } else {
        pack_adrs(
            (SPHX_LAYER_COUNT - 1) as u8,
            0,
            SL_XMSS_TREE,
            0,
            level as u32,
            index as u32,
        )
    }
}

fn append_cached_parents(
    nodes: &mut Vec<[u8; N]>,
    depth: usize,
    structure: FxmssStructure,
    stateful: bool,
    mid: &PkSeedMidstate,
) {
    for level in 1..=depth {
        let offset = level_offset(depth, level - 1);
        for index in 0..(1usize << (depth - level)) {
            let mut children = [0u8; 2 * N];
            children[..N].copy_from_slice(&nodes[offset + index * 2]);
            children[N..].copy_from_slice(&nodes[offset + index * 2 + 1]);
            let adrs = cached_parent_address(structure, stateful, level, index);
            nodes.push(mid.hash_adrs_short(&adrs, &children));
        }
    }
}

impl TreeCache {
    pub(crate) fn check_key(&self, seckey: &[u8; SHRINCS_SECKEY_SIZE]) -> Result<(), ShrincsError> {
        if self.pubkey != shrincs_pubkey_from_seckey(seckey)
            || self.structure.to_bytes() != seckey[64..66]
            || !tags_match(&cache_owner(seckey), &self.owner)
        {
            return Err(ShrincsError::InvalidCache);
        }
        Ok(())
    }

    #[cfg(feature = "partial-cache")]
    pub(crate) fn cached_subtrees(&self) -> u32 {
        self.partial
            .iter()
            .filter(|slot| slot.get().is_some())
            .count() as u32
    }

    fn stateful_node(&self, level: usize, index: usize) -> &[u8; N] {
        &self.stateful_nodes[level_offset(self.structure.depth as usize, level) + index]
    }

    fn stateless_node(&self, level: usize, index: usize) -> &[u8; N] {
        &self.stateless_nodes[level_offset(SPHX_XMSS_HEIGHT, level) + index]
    }

    /// Encoded file size, including key binding, format header and MAC.
    pub fn len_bytes(&self) -> usize {
        CACHE_HEADER_LEN + (self.stateful_nodes.len() + self.stateless_nodes.len()) * N + 32
    }

    pub fn payload_bytes(&self) -> usize {
        (self.stateful_nodes.len() + self.stateless_nodes.len()) * N
    }

    pub fn to_bytes(&self, seckey: &[u8; SHRINCS_SECKEY_SIZE]) -> Result<Vec<u8>, ShrincsError> {
        self.check_key(seckey)?;
        let mut bytes = Vec::with_capacity(self.len_bytes());
        bytes.extend_from_slice(CACHE_MAGIC);
        bytes.extend_from_slice(&CACHE_VERSION.to_le_bytes());
        bytes.extend_from_slice(CACHE_SPEC);
        bytes.extend_from_slice(&self.structure.to_bytes());
        bytes.extend_from_slice(&self.pubkey);
        bytes.extend_from_slice(&(self.stateful_nodes.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&(self.stateless_nodes.len() as u32).to_le_bytes());
        for node in self.stateful_nodes.iter().chain(&self.stateless_nodes) {
            bytes.extend_from_slice(node);
        }
        bytes.extend_from_slice(&cache_mac(seckey, &bytes));
        Ok(bytes)
    }

    /// Authenticate the file under the current private key, then independently
    /// recompute every parent up to the public roots in the saved key.
    pub fn from_bytes(
        bytes: &[u8],
        seckey: &[u8; SHRINCS_SECKEY_SIZE],
        structure: FxmssStructure,
    ) -> Result<Self, ShrincsError> {
        Self::check_structure(structure)?;
        let pubkey = shrincs_pubkey_from_seckey(seckey);
        let sf_count = cache_node_count(structure.depth as usize);
        let sl_count = cache_node_count(SPHX_XMSS_HEIGHT);
        let expected_len = CACHE_HEADER_LEN + (sf_count + sl_count) * N + 32;
        if bytes.len() != expected_len
            || &bytes[..8] != CACHE_MAGIC
            || bytes[8..12] != CACHE_VERSION.to_le_bytes()
            || &bytes[12..52] != CACHE_SPEC
            || bytes[52..54] != structure.to_bytes()
            || bytes[52..54] != seckey[64..66]
            || bytes[54..102] != pubkey
            || bytes[102..106] != (sf_count as u32).to_le_bytes()
            || bytes[106..110] != (sl_count as u32).to_le_bytes()
        {
            return Err(ShrincsError::InvalidCache);
        }
        let (body, tag) = bytes.split_at(expected_len - 32);
        if !tags_match(&cache_mac(seckey, body), tag.try_into().unwrap()) {
            return Err(ShrincsError::InvalidCache);
        }
        let split = CACHE_HEADER_LEN + sf_count * N;
        let decode = |data: &[u8]| -> Vec<[u8; N]> {
            data.chunks_exact(N)
                .map(|node| node.try_into().unwrap())
                .collect()
        };
        let cache = Self {
            owner: cache_owner(seckey),
            pubkey,
            structure,
            stateful_nodes: decode(&bytes[CACHE_HEADER_LEN..split]),
            stateless_nodes: decode(&bytes[split..expected_len - 32]),
            #[cfg(feature = "partial-cache")]
            partial: partial::empty(),
        };
        let pk_seed: &[u8; N] = pubkey[..N].try_into().unwrap();
        let mid = PkSeedMidstate::new(pk_seed);
        for (nodes, depth, stateful) in [
            (&cache.stateful_nodes, structure.depth as usize, true),
            (&cache.stateless_nodes, SPHX_XMSS_HEIGHT, false),
        ] {
            for level in 1..=depth {
                let child_offset = level_offset(depth, level - 1);
                let parent_offset = level_offset(depth, level);
                for index in 0..(1usize << (depth - level)) {
                    let mut children = [0u8; 2 * N];
                    children[..N].copy_from_slice(&nodes[child_offset + index * 2]);
                    children[N..].copy_from_slice(&nodes[child_offset + index * 2 + 1]);
                    let adrs = cached_parent_address(structure, stateful, level, index);
                    if mid.hash_adrs_short(&adrs, &children) != nodes[parent_offset + index] {
                        return Err(ShrincsError::InvalidCache);
                    }
                }
            }
        }
        if cache.stateful_nodes.last().unwrap().as_slice() != &pubkey[32..48]
            || cache.stateless_nodes.last().unwrap().as_slice() != &pubkey[16..32]
        {
            return Err(ShrincsError::InvalidCache);
        }
        Ok(cache)
    }

    fn check_structure(structure: FxmssStructure) -> Result<(), ShrincsError> {
        FxmssStructure::new(structure.shape, structure.depth)?;
        if structure.shape != TreeShape::Balanced || structure.depth > MAX_CACHED_BXMSS_DEPTH {
            return Err(ShrincsError::UnsupportedCacheStructure);
        }
        Ok(())
    }
}

/// Generate one composite SHRINCS key and retain the public nodes computed along
/// the way. The two timings cover actual tree generation, without filesystem I/O.
pub fn shrincs_keygen_cached(
    seed: &[u8; SHRINCS_SEED_SIZE],
    structure: FxmssStructure,
) -> Result<GeneratedKey, ShrincsError> {
    TreeCache::check_structure(structure)?;
    let sk_seed: &[u8; N] = seed[..16].try_into().unwrap();
    let pk_seed: &[u8; N] = seed[32..48].try_into().unwrap();
    let mid = PkSeedMidstate::new(pk_seed);

    let started = std::time::Instant::now();
    let mut sl_nodes = Vec::with_capacity(cache_node_count(SPHX_XMSS_HEIGHT));
    for index in 0..(1u32 << SPHX_XMSS_HEIGHT) {
        sl_nodes.push(wots_tw_pubkey_gen(
            sk_seed,
            &mid,
            (SPHX_LAYER_COUNT - 1) as u8,
            0,
            index,
        ));
    }
    append_cached_parents(&mut sl_nodes, SPHX_XMSS_HEIGHT, structure, false, &mid);
    let stateless_us = started.elapsed().as_micros();

    let started = std::time::Instant::now();
    let mut sf_nodes = Vec::with_capacity(cache_node_count(structure.depth as usize));
    for index in 0..(1u64 << structure.depth) {
        sf_nodes.push(wots_c_pubkey_gen(
            sk_seed,
            &mid,
            FXMSS_HEIGHT - structure.depth,
            index,
            true,
            structure.depth,
        ));
    }
    append_cached_parents(
        &mut sf_nodes,
        structure.depth as usize,
        structure,
        true,
        &mid,
    );
    let stateful_us = started.elapsed().as_micros();

    let mut seckey = [0u8; SHRINCS_SECKEY_SIZE];
    seckey[..48].copy_from_slice(seed);
    seckey[48..64].copy_from_slice(sl_nodes.last().unwrap());
    seckey[64..66].copy_from_slice(&structure.to_bytes());
    seckey[66..82].copy_from_slice(sf_nodes.last().unwrap());
    let pubkey = shrincs_pubkey_from_seckey(&seckey);
    let cache = TreeCache {
        owner: cache_owner(&seckey),
        pubkey,
        structure,
        stateful_nodes: sf_nodes,
        stateless_nodes: sl_nodes,
        #[cfg(feature = "partial-cache")]
        partial: partial::empty(),
    };
    Ok(GeneratedKey {
        seckey,
        pubkey,
        cache,
        stateful_us,
        stateless_us,
    })
}

// ---------------------------------------------------------------------------
// Top-level SHRINCS API (matches `SHRINCS/shrincs-bip` exactly)
// ---------------------------------------------------------------------------

/// `shrincs_keygen(seed, sf_structure) -> (seckey[82], pubkey[48])`.
pub fn shrincs_keygen(
    seed: &[u8; SHRINCS_SEED_SIZE],
    sf_structure: FxmssStructure,
) -> Result<([u8; SHRINCS_SECKEY_SIZE], [u8; SHRINCS_PUBKEY_SIZE]), ShrincsError> {
    FxmssStructure::new(sf_structure.shape, sf_structure.depth)?;
    let sk_seed: &[u8; N] = seed[..N].try_into().unwrap();
    let pk_seed: &[u8; N] = seed[32..48].try_into().unwrap();
    let mid = PkSeedMidstate::new(pk_seed);
    let (sl_root, _) = xmss_treehash(sk_seed, &mid, (SPHX_LAYER_COUNT - 1) as u8, 0, None);
    let sf_root = fxmss_node(
        sk_seed,
        0,
        FXMSS_HEIGHT,
        &mid,
        sf_structure.is_balanced(),
        sf_structure.depth,
    );

    let mut seckey = [0u8; SHRINCS_SECKEY_SIZE];
    seckey[..48].copy_from_slice(seed);
    seckey[48..64].copy_from_slice(&sl_root);
    seckey[64..66].copy_from_slice(&sf_structure.to_bytes());
    seckey[66..82].copy_from_slice(&sf_root);

    let mut pubkey = [0u8; SHRINCS_PUBKEY_SIZE];
    pubkey[0..16].copy_from_slice(pk_seed);
    pubkey[16..32].copy_from_slice(&sl_root);
    pubkey[32..48].copy_from_slice(&sf_root);

    Ok((seckey, pubkey))
}

/// `shrincs_pubkey_from_seckey(shrincs_seckey) -> pubkey[48]`.
pub fn shrincs_pubkey_from_seckey(seckey: &[u8; SHRINCS_SECKEY_SIZE]) -> [u8; SHRINCS_PUBKEY_SIZE] {
    let mut pk = [0u8; SHRINCS_PUBKEY_SIZE];
    pk[0..32].copy_from_slice(&seckey[32..64]);
    pk[32..48].copy_from_slice(&seckey[66..82]);
    pk
}

/// `shrincs_sf_leaf_select(sf_structure, state_ctr) -> Option<(leaf_index, leaf_height)>`.
pub fn shrincs_sf_leaf_select(
    sf_structure: FxmssStructure,
    state_ctr: Option<u64>,
) -> Option<(u64, u8)> {
    let ctr = state_ctr?;
    if sf_structure.depth == 0 {
        return None;
    }

    match sf_structure.shape {
        TreeShape::Unbalanced => {
            let depth = sf_structure.depth as u64;
            if ctr == depth {
                Some((0, FXMSS_HEIGHT - sf_structure.depth))
            } else if ctr < depth {
                Some((1, FXMSS_HEIGHT - 1 - (ctr as u8)))
            } else {
                None
            }
        }
        TreeShape::Balanced => {
            if (sf_structure.depth as usize) >= FXMSS_INDEX_BITS
                || ctr < (1u64 << sf_structure.depth)
            {
                Some((ctr, FXMSS_HEIGHT - sf_structure.depth))
            } else {
                None
            }
        }
    }
}

/// Predicts the exact signature byte length for a given structure & state counter.
pub fn expected_signature_size(sf_structure: FxmssStructure, state_ctr: Option<u64>) -> usize {
    match shrincs_sf_leaf_select(sf_structure, state_ctr) {
        None => SHRINCS_SL_SIGNATURE_SIZE,
        Some((_, leaf_height)) => {
            let leaf_depth = (FXMSS_HEIGHT - leaf_height) as usize;
            let leaf_index_size = ceildiv(leaf_depth.min(FXMSS_INDEX_BITS), 8);
            1 + N + leaf_index_size + 2 + WOTS_C_CHAINS_SIZE + leaf_depth * N
        }
    }
}

/// `shrincs_sign(message, ctx, seckey, state_ctr, opt_rand)`.
///
/// Caller MUST durably persist the incremented `state_ctr` BEFORE exposing the
/// returned stateful signature to any external party.
pub fn shrincs_sign(
    message: &[u8],
    ctx: &[u8],
    seckey: &[u8; SHRINCS_SECKEY_SIZE],
    state_ctr: Option<u64>,
    opt_rand: Option<&[u8; N]>,
) -> Result<(Vec<u8>, SignaturePath), ShrincsError> {
    shrincs_sign_impl(message, ctx, seckey, state_ctr, opt_rand, None)
}

/// Sign using validated public-tree precomputation. A supplied, exhausted state
/// is an error here, so the benchmark's XMSS button cannot silently use SLH-DSA.
/// The caller must reserve each state durably BEFORE invoking this function.
pub fn shrincs_sign_cached(
    message: &[u8],
    ctx: &[u8],
    seckey: &[u8; SHRINCS_SECKEY_SIZE],
    state_ctr: Option<u64>,
    opt_rand: Option<&[u8; N]>,
    cache: &TreeCache,
) -> Result<(Vec<u8>, SignaturePath), ShrincsError> {
    cache.check_key(seckey)?;
    if state_ctr.is_some() && shrincs_sf_leaf_select(cache.structure, state_ctr).is_none() {
        return Err(ShrincsError::StateExhausted);
    }
    shrincs_sign_impl(message, ctx, seckey, state_ctr, opt_rand, Some(cache))
}

fn shrincs_sign_impl(
    message: &[u8],
    ctx: &[u8],
    seckey: &[u8; SHRINCS_SECKEY_SIZE],
    state_ctr: Option<u64>,
    opt_rand: Option<&[u8; N]>,
    cache: Option<&TreeCache>,
) -> Result<(Vec<u8>, SignaturePath), ShrincsError> {
    if ctx.len() > 255 {
        return Err(ShrincsError::ContextTooLong);
    }

    let sk_seed: &[u8; N] = seckey[..16].try_into().unwrap();
    let sk_prf: &[u8; N] = seckey[16..32].try_into().unwrap();
    let pk_seed: &[u8; N] = seckey[32..48].try_into().unwrap();
    let sl_root: &[u8; N] = seckey[48..64].try_into().unwrap();
    let sf_structure = FxmssStructure::from_bytes([seckey[64], seckey[65]])?;
    let sf_root: &[u8; N] = seckey[66..82].try_into().unwrap();

    let leaf_position = shrincs_sf_leaf_select(sf_structure, state_ctr);

    let Some((leaf_index, leaf_height)) = leaf_position else {
        // Stateless fallback path
        let slh_sig = slh_dsa_sign(
            message, ctx, sk_seed, sk_prf, pk_seed, sl_root, sf_root, opt_rand, cache,
        )?;
        let mut sig = Vec::with_capacity(SHRINCS_SL_SIGNATURE_SIZE);
        sig.push(FXMSS_HEIGHT);
        sig.extend_from_slice(&slh_sig);
        return Ok((sig, SignaturePath::Stateless));
    };

    // Stateful FXMSS path
    let mid = PkSeedMidstate::new(pk_seed);
    let r = prf_msg_sf(
        sk_prf,
        pk_seed,
        leaf_height,
        leaf_index,
        ctx,
        sl_root,
        message,
    );
    let message_digest = h_msg_sf(
        &r,
        pk_seed,
        sf_root,
        leaf_height,
        leaf_index,
        ctx,
        sl_root,
        message,
    );
    let fxmss_sig = fxmss_sign(
        &message_digest,
        sk_seed,
        leaf_index,
        leaf_height,
        &mid,
        sf_structure.is_balanced(),
        sf_structure.depth,
        cache,
    )?;

    let leaf_depth = FXMSS_HEIGHT - leaf_height;
    let leaf_index_size = ceildiv((leaf_depth as usize).min(FXMSS_INDEX_BITS), 8);
    let leaf_index_be = leaf_index.to_be_bytes();

    let mut sig = Vec::with_capacity(1 + N + leaf_index_size + fxmss_sig.len());
    sig.push(leaf_height);
    sig.extend_from_slice(&r);
    sig.extend_from_slice(&leaf_index_be[8 - leaf_index_size..]);
    sig.extend_from_slice(&fxmss_sig);

    Ok((
        sig,
        SignaturePath::Stateful {
            leaf_height,
            leaf_index,
            leaf_depth,
        },
    ))
}

/// `shrincs_verify(message, signature, ctx, pubkey) -> bool`.
pub fn shrincs_verify(
    message: &[u8],
    signature: &[u8],
    ctx: &[u8],
    pubkey: &[u8; SHRINCS_PUBKEY_SIZE],
) -> bool {
    if ctx.len() > 255 || signature.is_empty() {
        return false;
    }

    let mut pk_seed = [0u8; N];
    let mut sl_root = [0u8; N];
    let mut sf_root = [0u8; N];
    pk_seed.copy_from_slice(&pubkey[0..16]);
    sl_root.copy_from_slice(&pubkey[16..32]);
    sf_root.copy_from_slice(&pubkey[32..48]);

    let indicator = signature[0];

    if indicator == FXMSS_HEIGHT {
        return slh_dsa_verify(message, &signature[1..], ctx, &pk_seed, &sl_root, &sf_root);
    }

    if !(SHRINCS_SF_SIGNATURE_SIZE_MIN..=SHRINCS_SF_SIGNATURE_SIZE_MAX).contains(&signature.len()) {
        return false;
    }

    let mut r = [0u8; N];
    r.copy_from_slice(&signature[1..17]);
    let leaf_height = indicator;
    let leaf_depth = (FXMSS_HEIGHT - leaf_height) as usize;
    let leaf_index_size = ceildiv(leaf_depth.min(FXMSS_INDEX_BITS), 8);
    if signature.len() < 17 + leaf_index_size {
        return false;
    }

    let mut leaf_index: u64 = 0;
    for &b in &signature[17..17 + leaf_index_size] {
        leaf_index = (leaf_index << 8) | (b as u64);
    }

    if leaf_depth < FXMSS_INDEX_BITS && leaf_index >= (1u64 << leaf_depth) {
        return false;
    }

    let fxmss_sig = &signature[17 + leaf_index_size..];
    if fxmss_sig.len() != 2 + WOTS_C_CHAINS_SIZE + leaf_depth * N {
        return false;
    }

    let message_digest = h_msg_sf(
        &r,
        &pk_seed,
        &sf_root,
        leaf_height,
        leaf_index,
        ctx,
        &sl_root,
        message,
    );
    let mid = PkSeedMidstate::new(&pk_seed);
    match fxmss_pubkey_from_sig(leaf_index, leaf_height, fxmss_sig, &message_digest, &mid) {
        Some(root) => root == sf_root,
        None => false,
    }
}

/// Inspects a signature's indicator byte to identify its path without needing the secret key.
pub fn inspect_signature_path(signature: &[u8]) -> Option<SignaturePath> {
    let &indicator = signature.first()?;
    if indicator == FXMSS_HEIGHT {
        if signature.len() == SHRINCS_SL_SIGNATURE_SIZE {
            Some(SignaturePath::Stateless)
        } else {
            None
        }
    } else if (SHRINCS_SF_SIGNATURE_SIZE_MIN..=SHRINCS_SF_SIGNATURE_SIZE_MAX)
        .contains(&signature.len())
    {
        let leaf_height = indicator;
        let leaf_depth = FXMSS_HEIGHT - leaf_height;
        let leaf_index_size = ceildiv((leaf_depth as usize).min(FXMSS_INDEX_BITS), 8);
        if signature.len() < 17 + leaf_index_size {
            return None;
        }
        let mut leaf_index: u64 = 0;
        for &b in &signature[17..17 + leaf_index_size] {
            leaf_index = (leaf_index << 8) | (b as u64);
        }
        Some(SignaturePath::Stateful {
            leaf_height,
            leaf_index,
            leaf_depth,
        })
    } else {
        None
    }
}

/// Helper SHA-256 for computing sighashes / fingerprints in the app.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "fault-checks")]
    #[test]
    fn stateless_signer_rejects_faulty_fors_key_before_first_layer() {
        let sk_seed = [0x21; N];
        let pk_seed = [0x43; N];
        let mid = PkSeedMidstate::new(&pk_seed);
        let (tree, leaf) = (0xabcdef123, 511);
        let mut sig = Vec::new();
        let mut fors_pk = fors_sign_and_pk(
            &[0xa5; FORS_DIGEST_SIZE],
            &sk_seed,
            &mid,
            0,
            tree,
            leaf,
            &mut sig,
        );
        let before = sig.len();
        fors_pk[0] ^= 1;
        assert_eq!(
            hypertree_sign(fors_pk, &sk_seed, &pk_seed, tree, leaf, None, &mut sig),
            Err(ShrincsError::ComputationFault)
        );
        assert_eq!(sig.len(), before);
    }

    #[cfg(feature = "fault-checks")]
    #[test]
    fn stateless_signer_rejects_faulty_root_before_each_upper_layer() {
        let sk_seed = [0x12; N];
        let pk_seed = [0x34; N];
        let mid = PkSeedMidstate::new(&pk_seed);
        let mut tree = 0xabcdef123;
        for layer in 1..SPHX_LAYER_COUNT as u8 {
            let (mut root, _) = xmss_treehash(&sk_seed, &mid, layer - 1, tree, Some(42));
            let leaf = (tree & ((1 << SPHX_XMSS_HEIGHT) - 1)) as u32;
            tree >>= SPHX_XMSS_HEIGHT;
            root[N - 1] ^= 1;
            assert!(matches!(
                wots_tw_sign(&root, &sk_seed, &pk_seed, layer, tree, leaf),
                Err(ShrincsError::ComputationFault)
            ));
        }
    }

    #[test]
    fn clear_fixed_and_variable_scratch() {
        let mut schedule = [0x5a5a_5a5au32; 64];
        wipe(&mut schedule, 0);
        assert_eq!(schedule, [0; 64]);
        let mut bytes = vec![0x5a; 82];
        erase_secret(&mut bytes);
        assert_eq!(bytes, [0; 82]);
    }

    #[test]
    fn public_wots_tips_match_scalar_chains() {
        let sk = std::array::from_fn(|i| (i * 17) as u8);
        let mid = PkSeedMidstate::new(&[0x59; N]);
        for (mut prf, mut hash, count) in [
            (
                pack_adrs(3, 0xabcdef123, SL_WOTS_TW_PRF, 511, 0, 0),
                pack_adrs(3, 0xabcdef123, SL_WOTS_TW_HASH, 511, 0, 0),
                WOTS_TW_CHAIN_COUNT,
            ),
            (
                pack_adrs(247, 255, SF_WOTS_C_PRF, 0x01080000, 0, 0),
                pack_adrs(247, 255, SF_WOTS_C_HASH, 0, 0, 0),
                WOTS_C_CHAIN_COUNT,
            ),
        ] {
            let mut tips = vec![0; count * N];
            wots_elements(&sk, &mid, prf, hash, &vec![15; count], &mut tips);
            for (i, tip) in tips.chunks_exact(N).enumerate() {
                prf[14..18].copy_from_slice(&(i as u32).to_be_bytes());
                hash[14..18].copy_from_slice(&(i as u32).to_be_bytes());
                let mut node = mid.hash_adrs_short(&prf, &sk);
                for step in 0u32..15 {
                    hash[18..22].copy_from_slice(&step.to_be_bytes());
                    node = mid.hash_adrs_short(&hash, &node);
                }
                assert_eq!(tip, node, "chain {i} of {count}");
            }
        }
    }

    #[test]
    fn parallel_short_hashes_and_grinding_match_scalar() {
        let mid = PkSeedMidstate::new(&[0x7b; N]);
        let addresses = std::array::from_fn(|lane| {
            pack_adrs(4, 0x12345678, SL_WOTS_TW_HASH, 12, lane as u32, 9)
        });
        let payloads: [[u8; 16]; 4] =
            std::array::from_fn(|lane| std::array::from_fn(|j| (lane * 37 + j * 5) as u8));
        let hashes = mid.hash_adrs_short4(&addresses, payloads.each_ref());
        for lane in 0..4 {
            assert_eq!(
                hashes[lane],
                mid.hash_adrs_short(&addresses[lane], &payloads[lane])
            );
        }
        let prefix = pack_adrs_prefix(247, 255, SF_WOTS_C_GRIND);
        let digest = sha256(b"four independent grinding counters");
        for first in [0, 4, 132, 65532] {
            let hashes = mid.hash_grind4(&prefix, &digest, first);
            for lane in 0..4 {
                assert_eq!(
                    hashes[lane],
                    mid.hash_grind(&prefix, &digest, first + lane as u16)
                );
            }
        }
    }

    #[cfg(all(
        any(target_arch = "arm", target_arch = "aarch64"),
        target_feature = "neon",
        not(feature = "force-scalar")
    ))]
    #[test]
    fn parallel_fors_tree_matches_scalar_stack_treehash() {
        let seed = [0xa5; N];
        let mid = PkSeedMidstate::new(&[0x59; N]);
        // Global indices 65,535 and 65,536 split across address words
        // in trees seven and eight. Exercise all four lanes and both sides
        // of each subtree, comparing the preimage, full path and root.
        let targets = [0, 1, 2, 4096, 4095, 0x1555, 0x0aaa, 8191, 0, 8191];
        for (tree, target) in (0..SPHX_FORS_COUNT as u32).zip(targets) {
            let scalar =
                fors_tree_sign_and_root_scalar(&seed, &mid, 0, 0x123456789, 511, tree, target);
            let batched = fors_tree_sign_and_root(&seed, &mid, 0, 0x123456789, 511, tree, target);
            assert_eq!(scalar, batched);
        }
    }

    #[test]
    fn cache_tags_match_independent_hmac_sha256() {
        // Python hmac.digest on the same synthetic byte sequence and labels.
        let secret = std::array::from_fn(|i| i as u8);
        assert_eq!(
            to_hex(&cache_owner(&secret)),
            "890b1dcc6ec03ee325da797a7d00a2300da2fd708fb1e69a4d8f6a18119c9e8c"
        );
        assert_eq!(
            to_hex(&cache_mac(&secret, b"example body")),
            "198b2e06ad3878fe43df8ac510eeb7c84a26ba7c2da721faa96620a6fea89934"
        );
    }

    #[test]
    fn cache_roundtrip_binds_every_node_and_has_expected_size() {
        let structure = FxmssStructure::new(TreeShape::Balanced, 8).unwrap();
        let generated = shrincs_keygen_cached(&[0x81; 48], structure).unwrap();
        assert_eq!(generated.cache.payload_bytes(), 24544);
        assert_eq!(generated.cache.len_bytes(), 24686);
        let bytes = generated.cache.to_bytes(&generated.seckey).unwrap();
        let decoded = TreeCache::from_bytes(&bytes, &generated.seckey, structure).unwrap();
        // Neither private seed is present in the embedded public key. Reject
        // a substitution even when all public fields and tree nodes match.
        for offset in [0, 15, 16, 31] {
            let mut other = generated.seckey;
            other[offset] ^= 1;
            assert_eq!(shrincs_pubkey_from_seckey(&other), generated.pubkey);
            assert!(matches!(
                TreeCache::from_bytes(&bytes, &other, structure),
                Err(ShrincsError::InvalidCache)
            ));
            assert_eq!(decoded.to_bytes(&other), Err(ShrincsError::InvalidCache));
            for index in [Some(0), None] {
                assert_eq!(
                    shrincs_sign_cached(b"x", b"", &other, index, None, &decoded),
                    Err(ShrincsError::InvalidCache)
                );
            }
        }
        for counter in [0, 127, 255] {
            let cached = shrincs_sign_cached(
                b"cache-test",
                b"",
                &generated.seckey,
                Some(counter),
                None,
                &decoded,
            )
            .unwrap();
            let uncached =
                shrincs_sign(b"cache-test", b"", &generated.seckey, Some(counter), None).unwrap();
            assert_eq!(cached, uncached);
            assert!(shrincs_verify(
                b"cache-test",
                &cached.0,
                b"",
                &generated.pubkey
            ));
        }
        assert_eq!(
            shrincs_sign_cached(b"x", b"", &generated.seckey, Some(256), None, &decoded),
            Err(ShrincsError::StateExhausted)
        );
        let mut tampered = bytes;
        tampered[CACHE_HEADER_LEN + N * 7] ^= 1;
        let end = tampered.len() - 32;
        // Even authenticated bytes must reconstruct the trusted roots.
        let tag = cache_mac(&generated.seckey, &tampered[..end]);
        tampered[end..].copy_from_slice(&tag);
        assert!(matches!(
            TreeCache::from_bytes(&tampered, &generated.seckey, structure),
            Err(ShrincsError::InvalidCache)
        ));
    }

    #[test]
    fn zero_depth_and_unbounded_cache_allocations_are_rejected() {
        assert!(FxmssStructure::new(TreeShape::Balanced, 0).is_err());
        assert!(FxmssStructure::new(TreeShape::Unbalanced, 0).is_err());
        assert!(shrincs_keygen_cached(
            &[0; 48],
            FxmssStructure {
                shape: TreeShape::Balanced,
                depth: 64
            }
        )
        .is_err());
    }

    fn to_hex(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use std::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    #[test]
    fn demo_profiles_match_the_setup_screen() {
        for (shape, depth, budget, first, last) in [
            (TreeShape::Unbalanced, 15, 16, 548, 773),
            (TreeShape::Unbalanced, 31, 32, 548, 1031),
            (TreeShape::Balanced, 5, 32, 612, 612),
        ] {
            let tree = FxmssStructure::new(shape, depth).unwrap();
            assert_eq!(tree.stateful_budget(), budget);
            assert_eq!(expected_signature_size(tree, Some(0)), first);
            assert_eq!(expected_signature_size(tree, Some(budget - 1)), last);
            assert_eq!(expected_signature_size(tree, Some(budget)), 5777);
            assert_eq!(expected_signature_size(tree, None), 5777);
        }
    }

    #[test]
    fn four_wots_leaves_agree_with_single_keys() {
        let mid = PkSeedMidstate::new(&[0x59; N]);
        for layer in 0..5 {
            for base in [0, 4, 124, 252, 256, 508] {
                let leaves = wots_leaves(&[0x37; N], &mid, layer, 0x123456789, base);
                let expected = std::array::from_fn(|i| {
                    wots_tw_pubkey_gen(&[0x37; N], &mid, layer, 0x123456789, base + i as u32)
                });
                assert_eq!(leaves, expected);
            }
        }
    }
    #[test]
    fn sha256_nist_vectors() {
        assert_eq!(
            to_hex(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            to_hex(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            to_hex(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn roundtrip_uxmss_and_stateless_fallback() {
        let mut seed = [0u8; 48];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = i as u8;
        }
        let structure = FxmssStructure::new(TreeShape::Unbalanced, 4).unwrap();
        let (sk, pk) = shrincs_keygen(&seed, structure).unwrap();
        assert_eq!(shrincs_pubkey_from_seckey(&sk), pk);

        let msg = sha256(b"passport-prime-tx-0");
        let ctx = b"bitcoin-tx";

        // Test all 5 stateful slots (0..=4)
        for ctr in 0u64..=4 {
            let (sig, path) = shrincs_sign(&msg, ctx, &sk, Some(ctr), None).unwrap();
            assert_eq!(sig.len(), expected_signature_size(structure, Some(ctr)));
            assert!(matches!(path, SignaturePath::Stateful { .. }));
            assert!(shrincs_verify(&msg, &sig, ctx, &pk));
            assert!(!shrincs_verify(&msg, &sig, b"wrong-ctx", &pk));
            let mut tampered = sig.clone();
            tampered[30] ^= 0x01;
            assert!(!shrincs_verify(&msg, &tampered, ctx, &pk));
        }

        // Counter 5 is exhausted -> automatic stateless fallback (5,777 bytes)
        let (sl_sig, sl_path) = shrincs_sign(&msg, ctx, &sk, Some(5), None).unwrap();
        assert_eq!(sl_sig.len(), SHRINCS_SL_SIGNATURE_SIZE);
        assert_eq!(sl_path, SignaturePath::Stateless);
        assert!(shrincs_verify(&msg, &sl_sig, ctx, &pk));
        assert!(!shrincs_verify(&msg, &sl_sig, b"wrong-ctx", &pk));

        // Explicit None (lost state / seed recovery) -> identical deterministic stateless sig
        let (sl_sig_none, _) = shrincs_sign(&msg, ctx, &sk, None, None).unwrap();
        assert_eq!(sl_sig, sl_sig_none);
    }

    #[test]
    fn roundtrip_bxmss() {
        let seed = [0x42u8; 48];
        let structure = FxmssStructure::new(TreeShape::Balanced, 3).unwrap();
        let (sk, pk) = shrincs_keygen(&seed, structure).unwrap();
        let msg = b"anchorwatch-shrincs-test";
        let ctx = b"bitcoin-tx";

        for ctr in [0u64, 3, 7] {
            let (sig, _) = shrincs_sign(msg, ctx, &sk, Some(ctr), None).unwrap();
            assert_eq!(sig.len(), 548 + 2 * 16);
            assert!(shrincs_verify(msg, &sig, ctx, &pk));
        }
    }

    #[test]
    fn bip_reference_kat_byte_exact() {
        // Golden KATs generated directly from SHRINCS/shrincs-bip/impl/shrincs.py (Dec 2, 2026).
        let mut seed_u = [0u8; 48];
        for (i, b) in seed_u.iter_mut().enumerate() {
            *b = i as u8;
        }
        let (sk_u, pk_u) = shrincs_keygen(
            &seed_u,
            FxmssStructure::new(TreeShape::Unbalanced, 4).unwrap(),
        )
        .unwrap();
        assert_eq!(
            to_hex(&pk_u),
            "202122232425262728292a2b2c2d2e2f017bd5a63a0ec4689a6e7ab02a58182b6626cd09bee2dc43dc0cdad10c2f911c"
        );
        assert_eq!(
            to_hex(&sk_u),
            "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f017bd5a63a0ec4689a6e7ab02a58182b00046626cd09bee2dc43dc0cdad10c2f911c"
        );

        let msg = sha256(b"passport-prime-tx-0");
        let ctx = b"bitcoin-tx";

        let (sig_sf0, _) = shrincs_sign(&msg, ctx, &sk_u, Some(0), None).unwrap();
        assert_eq!(sig_sf0.len(), 548);
        assert_eq!(
            to_hex(&sha256(&sig_sf0)),
            "d3b53e5c2035499b6de7995621a2edaf53399ed93d2884d758c224b29d29610e"
        );
        assert!(shrincs_verify(&msg, &sig_sf0, ctx, &pk_u));

        let (sig_sf4, _) = shrincs_sign(&msg, ctx, &sk_u, Some(4), None).unwrap();
        assert_eq!(sig_sf4.len(), 596);
        assert_eq!(
            to_hex(&sha256(&sig_sf4)),
            "794bc18d15a27e2f9fae939f75a5b1b5384f92e5fbff17982e5be7fdf8269c96"
        );
        assert!(shrincs_verify(&msg, &sig_sf4, ctx, &pk_u));

        let (sig_sl, _) = shrincs_sign(&msg, ctx, &sk_u, None, None).unwrap();
        assert_eq!(sig_sl.len(), 5777);
        assert_eq!(
            to_hex(&sha256(&sig_sl)),
            "ec2b7eae45c24ceb53be116100d5dc42a5cc8ba9624f8367995f5930716526b7"
        );
        assert!(shrincs_verify(&msg, &sig_sl, ctx, &pk_u));

        let seed_b = [0x42u8; 48];
        let (sk_b, pk_b) = shrincs_keygen(
            &seed_b,
            FxmssStructure::new(TreeShape::Balanced, 3).unwrap(),
        )
        .unwrap();
        assert_eq!(
            to_hex(&pk_b),
            "42424242424242424242424242424242f5ede8f0e21198a1a01d7ebd251ecb0931d6c7732c541c9cadadba796baf382e"
        );
        let (sig_b3, _) =
            shrincs_sign(b"anchorwatch-shrincs-test", ctx, &sk_b, Some(3), None).unwrap();
        assert_eq!(sig_b3.len(), 580);
        assert_eq!(
            to_hex(&sha256(&sig_b3)),
            "8c4af1ec788c7b9d8499eb4b5f8ea6c16339cdd63c4c428f8d91e72422cd410c"
        );
        assert!(shrincs_verify(
            b"anchorwatch-shrincs-test",
            &sig_b3,
            ctx,
            &pk_b
        ));
    }
}

// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

//! Test-only child of shrincs.rs, staged with its fixture by tools/check_sha256.py.
//! The signer has a byte API. Partial-byte inputs exercise the compressor
//! with test-only FIPS 180-4 padding, without adding a bit API to the app.

use super::{neon, sha256, sha256_compress, Sha256, SHA256_IV};

fn check(msg: &[u8], bits: usize, expected: Option<&[u8]>) -> Result<[u8; 32], &'static str> {
    // The production SIMD entry point returns only the first 16 bytes of
    // the final digest. Supply its shared chaining state using full scalar
    // compression for every preceding block, including two-block padding.
    let mut state = SHA256_IV;
    let (prefix, tail) = msg.split_at(bits / 512 * 64);
    for block in prefix.chunks_exact(64) {
        sha256_compress(&mut state, block.try_into().unwrap());
    }
    let remaining = bits % 512;
    let mut last = [0u8; 64];
    last[..tail.len()].copy_from_slice(tail);
    // CAVP left-aligns each partial byte and zeroes its unused low bits.
    last[remaining / 8] |= 0x80 >> (bits % 8);
    if remaining >= 448 {
        sha256_compress(&mut state, &last);
        last.fill(0);
    }
    last[56..].copy_from_slice(&(bits as u64).to_be_bytes());

    let digest = if bits % 8 == 0 {
        sha256(msg)
    } else {
        let mut words = state;
        sha256_compress(&mut words, &last);
        words
            .map(u32::to_be_bytes)
            .as_flattened()
            .try_into()
            .unwrap()
    };
    if let Some(md) = expected {
        if digest != md {
            return Err("scalar digest");
        }
        if bits % 8 == 0 {
            let mut stream = Sha256::new();
            for chunk in msg.chunks(37) {
                stream.update(chunk);
            }
            if stream.finalize() != md {
                return Err("chunked scalar digest");
            }
        }
    }

    // Different filler blocks make a lane shuffle or broadcast observable.
    let mut blocks = neon::Blocks4([last, [0x55; 64], [0xaa; 64], [0xcc; 64]]);
    for lane in 0..4 {
        let actual = neon::compress4_16(state, &blocks);
        if actual[lane] != digest[..16] {
            return Err(["lane 0", "lane 1", "lane 2", "lane 3"][lane]);
        }
        blocks.0.rotate_right(1);
    }
    Ok(digest)
}

fn take<'a>(data: &mut &'a [u8], size: usize) -> Result<&'a [u8], &'static str> {
    let (value, rest) = data
        .split_at_checked(size)
        .ok_or("truncated CAVP fixture")?;
    *data = rest;
    Ok(value)
}

pub fn run() -> Result<(), String> {
    let mut data: &[u8] = include_bytes!("sha256_cavp.bin");
    for (suite, block) in [("byte", 64), ("bit", 512)] {
        for (name, count) in [("ShortMsg", block + 1), ("LongMsg", block)] {
            for index in 0..count {
                let bits = u16::from_be_bytes(take(&mut data, 2)?.try_into().unwrap()) as usize;
                let msg = take(&mut data, bits.div_ceil(8))?;
                let expected = take(&mut data, 32)?;
                check(msg, bits, Some(expected))
                    .map_err(|e| format!("{suite} {name} {index} ({bits} bits): {e}"))?;
            }
        }

        // SHA-256 Monte Carlo per SHAVS. Compare all 1,000 steps in each
        // group to scalar, then compare its final result to the NIST digest.
        let mut seed: [u8; 32] = take(&mut data, 32)?.try_into().unwrap();
        for count in 0..100 {
            let mut msg = [seed; 3];
            for step in 0..1000 {
                let digest = check(msg.as_flattened(), 768, None)
                    .map_err(|e| format!("{suite} Monte {count}, step {step}: {e}"))?;
                msg = [msg[1], msg[2], digest];
            }
            seed = msg[2];
            if seed != take(&mut data, 32)? {
                return Err(format!("{suite} Monte {count}: checkpoint"));
            }
        }
    }
    if !data.is_empty() {
        return Err("unexpected trailing CAVP fixture data".into());
    }
    Ok(())
}

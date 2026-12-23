// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

//! Compare signing with and without public tree nodes. This module has no
//! storage or session handle. Only measurements leave a round.

use std::time::Instant;

use crate::model::{generate_key, micros, KeygenTimes};
use crate::shrincs::{
    erase_secret, expected_signature_size, shrincs_sign, shrincs_sign_cached, shrincs_verify,
    FxmssStructure, GeneratedKey, SignaturePath, TreeShape,
};

#[derive(Default, Debug)]
pub struct Report {
    pub depth: u8,
    pub rounds: u32,
    pub keygen: KeygenTimes,
    pub cache_bytes: usize,
    pub xmss: PathStats,
    pub slh: PathStats,
}

#[derive(Default, Debug)]
pub struct PathStats {
    pub uncached_us: u64,
    pub cached_us: u64,
    pub verify_us: u64,
    pub signature_bytes: usize,
}

impl PathStats {
    fn measure(
        &mut self,
        key: &GeneratedKey,
        tree: FxmssStructure,
        counter: Option<u64>,
        cached: bool,
    ) -> Result<(), String> {
        // Same 32-byte message (00..1f) and empty context as Jade's SHRINCS-BIP test.
        let message: [u8; 32] = std::array::from_fn(|i| i as u8);
        let started = Instant::now();
        let result = if cached {
            shrincs_sign_cached(&message, b"", &key.seckey, counter, None, &key.cache)
        } else {
            shrincs_sign(&message, b"", &key.seckey, counter, None)
        };
        let signing_us = micros(started);
        let (signature, path) = result.map_err(|e| format!("Benchmark signing failed: {e:?}"))?;
        let correct_path = match path {
            SignaturePath::Stateful {
                leaf_index,
                leaf_depth,
                ..
            } => counter == Some(leaf_index) && leaf_depth == tree.depth,
            SignaturePath::Stateless => counter.is_none(),
        };
        if !correct_path || signature.len() != expected_signature_size(tree, counter) {
            return Err("Unexpected benchmark signature type or length.".into());
        }

        let started = Instant::now();
        let verified = shrincs_verify(&message, &signature, b"", &key.pubkey);
        let verify_us = micros(started);
        if !verified {
            return Err("Benchmark signature failed verification. Results discarded.".into());
        }
        if cached {
            self.cached_us += signing_us;
        } else {
            self.uncached_us += signing_us;
        }
        self.verify_us += verify_us;
        self.signature_bytes = signature.len();
        Ok(())
    }
}

pub fn run(
    depth: u8,
    rounds: u32,
    mut random: impl FnMut(&mut [u8]) -> Result<(), String>,
    mut progress: impl FnMut(u32, u32, &str),
) -> Result<Report, String> {
    if !matches!(depth, 8 | 10) || !matches!(rounds, 1 | 3) {
        return Err("Choose depth 8 or 10 and one or three runs.".into());
    }
    let tree = FxmssStructure::new(TreeShape::Balanced, depth)
        .map_err(|e| format!("Invalid benchmark tree: {e:?}"))?;
    let mut report = Report {
        depth,
        rounds,
        ..Report::default()
    };
    let total = rounds * 5;
    for round in 0..rounds {
        let step = round * 5;
        progress(step, total, "Generating a temporary key and both trees");
        let (mut key, times) = generate_key(tree, &mut random)?;
        report.keygen.seed_us += times.seed_us;
        report.keygen.xmss_us += times.xmss_us;
        report.keygen.slh_us += times.slh_us;
        report.keygen.total_us += times.total_us;
        report.cache_bytes = key.cache.len_bytes();

        // This key never persists and no signature is exported. Use distinct
        // one-time leaves, then erase the key even if a measurement failed.
        let result = (|| {
            progress(step + 1, total, "Signing with XMSS without the cache");
            report.xmss.measure(&key, tree, Some(0), false)?;
            progress(step + 2, total, "Signing with XMSS using the cache");
            report.xmss.measure(&key, tree, Some(1), true)?;
            progress(step + 3, total, "Signing with SLH-DSA without the cache");
            report.slh.measure(&key, tree, None, false)?;
            progress(step + 4, total, "Signing with SLH-DSA using the cache");
            report.slh.measure(&key, tree, None, true)
        })();
        erase_secret(&mut key.seckey);
        result?;
    }
    progress(total, total, "All signatures verified");

    let n = u64::from(rounds);
    report.keygen.seed_us /= n;
    report.keygen.xmss_us /= n;
    report.keygen.slh_us /= n;
    report.keygen.total_us /= n;
    for path in [&mut report.xmss, &mut report.slh] {
        path.uncached_us /= n;
        path.cached_us /= n;
        path.verify_us /= 2 * n;
    }
    Ok(report)
}

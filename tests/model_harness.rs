// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

#![allow(dead_code)]
#![cfg_attr(
    all(
        target_arch = "arm",
        target_feature = "neon",
        not(feature = "force-scalar")
    ),
    feature(stdarch_arm_neon_intrinsics)
)]

#[path = "../src/benchmark.rs"]
mod benchmark;
#[path = "../src/model.rs"]
mod model;
#[path = "../src/shrincs.rs"]
mod shrincs;

#[test]
fn benchmark_reports_both_paths_for_each_supported_tree() {
    // Sizes are per key and per signature, even for a multi-round mean.
    for (depth, rounds, cache_bytes, xmss_bytes) in [(8, 3, 24_686, 660), (10, 1, 49_262, 693)] {
        let mut seeds = 0;
        let mut saw_progress = false;
        let report = benchmark::run(
            depth,
            rounds,
            |seed| {
                assert_eq!(seed.len(), shrincs::SHRINCS_SEED_SIZE);
                seeds += 1;
                seed.fill(seeds as u8);
                Ok(())
            },
            |done, total, stage| {
                assert!(total > 0 && done <= total);
                assert!(!stage.is_empty());
                saw_progress = true;
            },
        )
        .unwrap();
        assert_eq!(seeds, rounds);
        assert!(saw_progress);
        assert_eq!((report.depth, report.rounds), (depth, rounds));
        assert_eq!(report.cache_bytes, cache_bytes);
        assert_eq!(report.xmss.signature_bytes, xmss_bytes);
        assert_eq!(report.slh.signature_bytes, 5_777);
        let key = report.keygen;
        assert!(key.xmss_us > 0 && key.slh_us > 0);
        assert!(key.total_us >= key.seed_us + key.xmss_us + key.slh_us);
        for path in [report.xmss, report.slh] {
            assert!(path.cached_us > 0 && path.uncached_us > 0 && path.verify_us > 0);
        }
    }
}

#[test]
fn benchmark_rejects_unsupported_settings_before_generating_keys() {
    for (depth, rounds) in [(0, 1), (9, 1), (255, 1), (8, 0), (8, 2), (10, u32::MAX)] {
        let result = benchmark::run(
            depth,
            rounds,
            |_| panic!("invalid settings reached key generation"),
            |_, _, _| {},
        );
        assert!(result.is_err());
    }
}

#[test]
fn benchmark_aborts_on_seed_failure_instead_of_reporting_a_partial_mean() {
    let mut attempts = 0;
    let result = benchmark::run(
        8,
        3,
        |seed| {
            attempts += 1;
            if attempts == 2 {
                return Err("injected RNG failure".into());
            }
            seed.fill(0x37);
            Ok(())
        },
        |_, _, _| {},
    );
    assert_eq!(attempts, 2);
    assert!(result.err().unwrap().contains("injected RNG failure"));
}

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

#[path = "../src/model.rs"]
mod model;
#[path = "../src/shrincs.rs"]
mod shrincs;

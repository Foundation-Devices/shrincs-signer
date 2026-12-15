#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
# SPDX-License-Identifier: MIT
"""Compare cached signing on the host using synthetic keys and fresh inputs."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile
import zipfile


APP = Path(__file__).resolve().parents[1]
DRIVER = r"""
#![cfg_attr(all(target_arch = "arm", target_feature = "neon"), feature(stdarch_arm_neon_intrinsics))]
#[path = ENGINE]
mod shrincs;
use shrincs::*;
use std::io::{self, BufRead, Write};
use std::time::Instant;

fn main() {
    let tree = FxmssStructure::new(TreeShape::Balanced, 8).unwrap();
    let key = shrincs_keygen_cached(&[0x37; 48], tree).unwrap();
    let ctx = b"SHRINCS benchmark v1";
    let stateful = std::env::args().nth(1).as_deref() == Some("--xmss");
    for (index, line) in io::stdin().lock().lines().enumerate() {
        let digest = sha256(line.unwrap().as_bytes());
        let counter = stateful.then_some(index as u64);
        let start = Instant::now();
        let (sig, path) = shrincs_sign_cached(&digest, ctx, &key.seckey, counter, None, &key.cache).unwrap();
        let elapsed = start.elapsed().as_nanos();
        assert_eq!(matches!(path, SignaturePath::Stateful { .. }), stateful);
        assert!(shrincs_verify(&digest, &sig, ctx, &key.pubkey));
        println!("{elapsed} {:02x?} {:02x?}", key.pubkey, sig);
        io::stdout().flush().unwrap();
    }
}
"""


def baseline_engine(path, temp):
    if path.is_dir():
        return (path if (path / "shrincs.rs").is_file() else path / "src") / "shrincs.rs"
    with zipfile.ZipFile(path) as archive:
        for name in ("shrincs.rs", "neon.rs", "sha256x4.S"):
            entry = "sdk/examples/shrincs-signer/src/" + name
            if name == "sha256x4.S" and entry not in archive.namelist():
                continue  # Before the dedicated ARMv7 implementation.
            (temp / name).write_bytes(archive.read(entry))
    return temp / "shrincs.rs"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="standalone app or src folder, or restored source ZIP")
    parser.add_argument("--fault-checks", action="store_true", help="also time current with fault checks")
    parser.add_argument("--scalar", action="store_true", help="also compare with the portable scalar signer")
    parser.add_argument("--partial-cache", action="store_true", help="also compare the session subtree cache")
    parser.add_argument("--xmss", action="store_true", help="use a different synthetic XMSS index for each input")
    parser.add_argument("--rounds", type=int, default=9, help="measured rounds after one warm-up")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    if args.xmss and args.rounds > 255:
        parser.error("the depth-8 key has 256 indices including the warm-up")
    if args.xmss and (args.fault_checks or args.partial_cache):
        parser.error("independent WOTS-TW checks and subtree caching apply only to stateless signing")

    with tempfile.TemporaryDirectory(prefix="shrincs-bench-") as directory, ExitStack() as stack:
        temp = Path(directory)
        current = APP / "src/shrincs.rs"
        variants = []
        if args.baseline:
            variants.append(("baseline", baseline_engine(args.baseline.resolve(), temp), []))
        variants.append(("current", current, []))
        if args.fault_checks:
            variants.append(("checked", current, ["--cfg", 'feature="fault-checks"']))
        if args.scalar:
            variants.append(("scalar", current, ["--cfg", 'feature="force-scalar"']))
        if args.partial_cache:
            variants.append(("partial", current, ["--cfg", 'feature="partial-cache"']))

        workers = []
        times = {}
        for name, engine, flags in variants:
            driver = temp / (name + ".rs")
            driver.write_text(DRIVER.replace("ENGINE", json.dumps(str(engine), ensure_ascii=False)))
            binary = temp / name
            subprocess.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", *flags,
                            driver, "-o", binary], check=True)
            command = [binary, "--xmss"] if args.xmss else [binary]
            worker = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            workers.append((name, stack.enter_context(worker)))
            times[name] = []

        for i in range(args.rounds + 1):
            outputs = set()
            for name, worker in workers:
                worker.stdin.write(f"SHRINCS benchmark input {i}\n".encode())
                worker.stdin.flush()
                elapsed, _, result = worker.stdout.readline().partition(b" ")
                if not result:
                    raise RuntimeError(f"{name} failed on input {i}")
                outputs.add(result)
                if i:
                    times[name].append(int(elapsed) / (1e3 if args.xmss else 1e6))
            if len(outputs) != 1:
                raise RuntimeError(f"Public key or signature mismatch on input {i}")
            workers.append(workers.pop(0))

    path = "XMSS" if args.xmss else "SLH-DSA"
    print(f"Verified all {path} signatures. Host signing times over {args.rounds} measured rounds")
    unit = "µs" if args.xmss else "ms"
    for name, samples in times.items():
        print(f"{name:10} median {median(samples):.2f} {unit}, range {min(samples):.2f}–{max(samples):.2f} {unit}")


if __name__ == "__main__":
    main()

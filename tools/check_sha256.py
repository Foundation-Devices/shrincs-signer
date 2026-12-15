#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
# SPDX-License-Identifier: MIT
"""Run both NIST SHA-256 CAVP suites. Omitted ZIPs are fetched from NIST."""

import argparse
import hashlib
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import zipfile

APP = Path(__file__).resolve().parents[1]
# FIPS 180-4 vectors linked from https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing
BASE = "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/"
SHA256 = {
    "byte": "929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8",
    "bit": "cd7b9f11680c6e0ccdbe13b28403f2017b5ff48789152162461e0a24fb4c5d45",
}


def suite(kind, path):
    directory = f"sha{kind}testvectors"
    if path:
        data = path.read_bytes()
    else:
        # Use the system trust store, including on python.org macOS builds.
        data = subprocess.check_output([
            "curl", "--fail", "--silent", "--show-error", "--location", "--max-time", "60",
            "--proto", "=https", BASE + directory + ".zip",
        ])
    if hashlib.sha256(data).hexdigest() != SHA256[kind]:
        raise SystemExit(f"Unexpected SHA-256 for {directory}.zip")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        def rsp(name):
            return archive.read(f"{directory}/SHA256{name}.rsp").decode("ascii").replace("\r", "")

        block = 64 if kind == "byte" else 512
        for name, count in (("ShortMsg", block + 1), ("LongMsg", block)):
            rows = re.findall(r"Len = (\d+)\nMsg = (\w+)\nMD = (\w+)", rsp(name))
            if len(rows) != count:
                raise ValueError(f"Incomplete {kind} {name} vectors")
            for length, message, digest in rows:
                bits = int(length)
                # CAVP uses a one-byte 00 placeholder for empty input.
                raw = bytes.fromhex(message) if bits else b""
                if len(raw) != (bits + 7) // 8 or len(digest) != 64:
                    raise ValueError(f"Malformed {kind} {name} record of length {bits}")
                yield bits.to_bytes(2, "big") + raw + bytes.fromhex(digest)

        # Cross-check the Monte Carlo recurrence independently before
        # embedding the official seed and 100 checkpoints.
        monte = rsp("Monte")
        seed = bytes.fromhex(re.search(r"Seed = (\w+)", monte)[1])
        yield seed
        checkpoints = re.findall(r"COUNT = (\d+)\nMD = (\w+)", monte)
        if len(checkpoints) != 100:
            raise ValueError("Incomplete Monte Carlo vectors")
        for index, (count, digest) in enumerate(checkpoints):
            a = b = c = seed
            for _ in range(1000):
                a, b, c = b, c, hashlib.sha256(a + b + c).digest()
            if index != int(count) or c.hex() != digest:
                raise ValueError(f"{kind} Monte Carlo oracle mismatch at {index}")
            yield bytes.fromhex(digest)
            seed = c


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--byte-zip", type=Path, help="local shabytetestvectors.zip")
    parser.add_argument("--bit-zip", type=Path, help="local shabittestvectors.zip")
    parser.add_argument("--force-scalar", action="store_true", help="exercise scalar batch fallback")
    args = parser.parse_args()
    output = APP / "target/experiments/nist/host"
    src = output / "src"
    src.mkdir(parents=True, exist_ok=True)
    fixtures = b"".join(suite("byte", args.byte_zip)) + b"".join(suite("bit", args.bit_zip))
    (src / "sha256_cavp.bin").write_bytes(fixtures)

    # A child module can call the private compressor without exposing a new
    # API in the application. Only the scratch copy includes the vectors.
    shutil.copyfile(APP / "src/neon.rs", src / "neon.rs")
    shutil.copyfile(APP / "src/sha256x4.S", src / "sha256x4.S")
    shutil.copyfile(APP / "tests/support/sha256_cavp.rs", src / "sha256_cavp.rs")
    engine = (APP / "src/shrincs.rs").read_text()
    (src / "shrincs.rs").write_text(engine + '\n#[path = "sha256_cavp.rs"] pub mod sha256_cavp;\n')
    (src / "main.rs").write_text("""
#![cfg_attr(all(target_arch = "arm", target_feature = "neon"), feature(stdarch_arm_neon_intrinsics))]
mod shrincs;
fn main() {
    shrincs::sha256_cavp::run().unwrap();
    println!("PASS SHA-256 CAVP, scalar and all four lanes ({})", shrincs::hash_backend());
    println!("Byte: 65 short, 64 long, 100 Monte Carlo checkpoints");
    println!("Bit: 513 short, 512 long, 100 Monte Carlo checkpoints");
}
""")
    flags = ["--cfg", 'feature="force-scalar"'] if args.force_scalar else []
    binary = output / ("cavp-scalar" if args.force_scalar else "cavp")
    subprocess.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", *flags,
                    src / "main.rs", "-o", binary], check=True)
    subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()

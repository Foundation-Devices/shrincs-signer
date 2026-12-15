#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
# SPDX-License-Identifier: MIT
"""Compare the actual cached signer and state transitions with Lean SHRINCS.

Requires Python 3, Git, rustc and the Lean toolchain in proofs/lean-toolchain.
Lake fetches the locked dependencies on first build. All fixtures are synthetic
and temporary. No application state, hardware or Bitcoin keys are used.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


APP = Path(__file__).resolve().parents[1]
PROOFS = APP / "proofs"
SUFFIX = ".exe" if os.name == "nt" else ""


def build_reference():
    manifest = json.loads((PROOFS / "lake-manifest.json").read_text())
    revisions = {p["name"].strip("«»"): p["rev"] for p in manifest["packages"]}
    subprocess.run(["lake", "build", "passportInterop"], cwd=PROOFS, check=True)
    for name in ("lean-shrincs", "fips-pub-180-4"):
        package = PROOFS / ".lake" / "packages" / name
        revision = revisions[name]
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package, text=True)
        changes = subprocess.check_output(["git", "status", "--porcelain"], cwd=package)
        if head.strip() != revision or changes:
            raise SystemExit(f"Expected a clean {name} checkout at {revision}")
        print(f"{name} {revision}", flush=True)
    return PROOFS / ".lake" / "build" / "bin" / ("passportInterop" + SUFFIX)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--force-scalar", action="store_true", help="disable ARM SIMD")
    parser.add_argument("--partial-cache", action="store_true", help="enable subtree caching")
    args = parser.parse_args()
    lean = build_reference()
    target = APP / "target"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lean-interop-", dir=target) as tmp:
        rust = Path(tmp) / ("driver" + SUFFIX)
        command = [args.rustc, "--edition=2021", "-O"]
        if args.force_scalar:
            command.extend(["--cfg", 'feature="force-scalar"'])
        if args.partial_cache:
            command.extend(["--cfg", 'feature="partial-cache"'])
        command.extend([APP / "tests" / "lean_interop.rs", "-o", rust])
        subprocess.run(command, check=True)
        subprocess.run([rust, "create", tmp], check=True)
        subprocess.run([lean, tmp], check=True)
        subprocess.run([rust, "verify", tmp], check=True)
    print("PASS Rust and Lean cross-verification and tamper rejection")


if __name__ == "__main__":
    main()

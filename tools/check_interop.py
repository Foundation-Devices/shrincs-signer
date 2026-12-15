#!/usr/bin/env python3
"""Compare the actual app engine to the pinned normative SHRINCS Python code.

Requires Python >=3.10 and rustc. No pip, Cargo or network dependencies.
The reference checkout is supplied explicitly and is never downloaded silently.
"""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


UPSTREAM = "https://github.com/SHRINCS/shrincs-bip"
UPSTREAM_COMMIT = "4a01ad55578d83931ffa4b29f6a8931691725a12"
APP = Path(__file__).resolve().parents[1]


def import_reference(checkout):
    commit = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if commit != UPSTREAM_COMMIT:
        raise SystemExit(f"Expected reference {UPSTREAM_COMMIT}, found {commit}")
    path = checkout / "impl" / "shrincs.py"
    expected = subprocess.check_output(
        ["git", "-C", str(checkout), "show", f"{UPSTREAM_COMMIT}:impl/shrincs.py"]
    )
    if path.read_bytes() != expected:
        raise SystemExit("The reference implementation has uncommitted modifications")
    spec = importlib.util.spec_from_file_location("shrincs_pinned_reference", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class Driver:
    def __init__(self, binary):
        self.process = subprocess.Popen(
            [str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, bufsize=1,
        )

    def command(self, *fields):
        self.process.stdin.write("\t".join(str(x) for x in fields) + "\n")
        self.process.stdin.flush()
        response = self.process.stdout.readline()
        if not response:
            raise AssertionError(f"Rust driver stopped during {fields[0]}")
        return response.rstrip("\n").split("\t")

    def close(self):
        if self.process.poll() is None:
            self.process.stdin.write("quit\n")
            self.process.stdin.flush()
            self.process.stdin.close()
        code = self.process.wait(timeout=30)
        if code != 0:
            raise AssertionError(f"Rust driver exited with {code}")


def assert_bytes(actual, expected, description):
    if actual != expected:
        first = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), min(len(actual), len(expected)))
        raise AssertionError(f"{description}: differs at byte {first}, lengths {len(actual)} / {len(expected)}")


def run(driver, ref):
    digest = hashlib.sha256(b"passport-prime-synthetic-transaction").digest()
    message = b"SHRINCS benchmark transaction"
    context = b"passport-prime-bench"
    specs = [
        ("balanced", 3, bytes(range(48)), True, [
            ("first-empty", 0, b"", b"", None),
            ("middle", 3, digest, b"bitcoin-tx", bytes(range(16))),
            ("last-long-message-max-context", 7, bytes(range(256)) + b"\x00", bytes(range(255)), None),
            ("stateless-deterministic", None, message, context, None),
            ("stateless-randomized", None, message, context, bytes(reversed(range(16)))),
            ("exhausted-fallback", 8, message, context, None),
        ]),
        ("balanced", 8, bytes((i * 73 + 11) & 255 for i in range(48)), True, [
            ("first", 0, digest, context, None),
            ("middle", 128, digest + b"\x80", context, None),
            ("last", 255, digest + b"\xff", context, None),
        ]),
        ("unbalanced", 4, bytes([0x42]) * 48, False, [
            ("first", 0, digest, context, None),
            ("middle", 2, digest + b"\x02", context, None),
            ("last", 4, digest + b"\x04", context, None),
        ]),
        ("unbalanced", 255, bytes((255 - i) for i in range(48)), False, [
            ("first", 0, digest, context, None),
            ("middle", 127, digest + b"\x7f", context, None),
            ("penultimate", 254, digest + b"\xfe", context, None),
            ("last", 255, digest + b"\xff", context, None),
        ]),
    ]
    report = {"reference": UPSTREAM, "reference_commit": UPSTREAM_COMMIT, "cases": [], "keys": []}
    for shape, depth, seed, cached, cases in specs:
        label = f"{shape}-{depth}"
        print(f"Key generation: {label}", flush=True)
        structure = bytes([1 if shape == "balanced" else 0, depth])
        expected_sk, expected_pk = ref.shrincs_keygen(seed, structure)
        response = driver.command("key", shape, depth, seed.hex(), "cached" if cached else "plain")
        assert response[0] == "key"
        actual_sk, actual_pk = bytes.fromhex(response[1]), bytes.fromhex(response[2])
        assert_bytes(actual_sk, expected_sk, label + " secret key")
        assert_bytes(actual_pk, expected_pk, label + " public key")
        report["keys"].append({"tree": label, "cache_file_bytes": int(response[3]), "public_key": actual_pk.hex()})
        for name, ctr, msg, ctx, rnd in cases:
            start = time.monotonic()
            expected_sig = ref.shrincs_sign(msg, ctx, expected_sk, ctr, rnd)
            assert isinstance(expected_sig, bytes), expected_sig
            response = driver.command("sign", "-" if ctr is None else ctr, msg.hex(), ctx.hex(), "-" if rnd is None else rnd.hex())
            assert response[0] == "signature"
            actual_sig = bytes.fromhex(response[1])
            assert_bytes(actual_sig, expected_sig, f"{label}/{name}")
            assert ref.shrincs_verify(msg, actual_sig, ctx, expected_pk), "Python rejected Rust signature"
            assert driver.command("verify", msg.hex(), ctx.hex(), expected_pk.hex(), expected_sig.hex()) == ["verify", "true"], "Rust rejected Python signature"
            tampered = bytearray(actual_sig)
            tampered[len(tampered) // 2] ^= 1
            assert not ref.shrincs_verify(msg, bytes(tampered), ctx, expected_pk)
            assert not ref.shrincs_verify(msg + b"\x01", actual_sig, ctx, expected_pk)
            assert driver.command("verify", msg.hex(), ctx.hex(), expected_pk.hex(), bytes(tampered).hex()) == ["verify", "false"]
            elapsed = time.monotonic() - start
            row = {"tree": label, "case": name, "counter": ctr, "signature_bytes": len(actual_sig), "signature_sha256": hashlib.sha256(actual_sig).hexdigest(), "check_seconds": round(elapsed, 3)}
            report["cases"].append(row)
            print(f"  PASS {name}: {len(actual_sig)} bytes ({elapsed:.2f}s)", flush=True)
    print(f"PASS: {len(report['keys'])} keys and {len(report['cases'])} signatures match the normative implementation byte for byte.", flush=True)
    print("PASS: cache reload/equivalence/corruption, malformed sizes, message/context/key/signature tampering, depth zero and exhaustion.", flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", required=True, type=Path, help="SHRINCS/shrincs-bip checkout pinned to the documented commit")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"), help="rustc executable (an absolute toolchain path also works)")
    parser.add_argument("--report", type=Path, help="optional JSON result file, with only public deterministic fixtures")
    args = parser.parse_args()
    ref = import_reference(args.reference.resolve())
    with tempfile.TemporaryDirectory(prefix="shrincs-interop-") as temp:
        binary = Path(temp) / "interop-driver"
        subprocess.run([args.rustc, "--edition=2021", "-O", str(APP / "tests" / "interop_driver.rs"), "-o", str(binary)], check=True)
        driver = Driver(binary)
        try:
            report = run(driver, ref)
        except BaseException:
            # Preserve the useful comparison error if the worker has already
            # panicked, rather than masking it with a second exit-code error.
            if driver.process.poll() is None:
                driver.process.kill()
            driver.process.wait(timeout=30)
            raise
        else:
            driver.close()
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()

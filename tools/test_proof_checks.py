#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Negative controls for the Rust and Thumb translation checks, using scratch copies."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import check_rust_proofs as rust

ROOT = Path(__file__).resolve().parents[1]


class NegativeControls(unittest.TestCase):
    def test_scalar_change_is_not_silent(self):
        original = rust.SOURCE.read_text()
        model = rust.lift(original)
        for before, after in [
            ("0x428a2f98", "0x428a2f99"),
            ("e.rotate_right(6)", "e.rotate_right(7)"),
            ("w[..16].iter_mut()", "w[..15].iter_mut()"),
            ("w[i - 15].rotate_right(7)", "w[i - 14].rotate_right(7)"),
            ("wrapping_add(k)", "wrapping_sub(k)"),
        ]:
            with self.subTest(change=after):
                self.assertIn(before, original)
                try:
                    updated = rust.lift(original.replace(before, after, 1))
                except ValueError:
                    continue  # unsupported syntax is a rejection
                self.assertNotEqual(updated, model)

    def test_instruction_change_is_not_silent(self):
        original = (ROOT / "src/sha256x4.S").read_text()
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "check.S"
            obj = Path(tmp) / "check.o"
            for before, after, message in [
                ("vadd.i32 q7,q7,q8", "vadd.i32 q7,q7,q9", "digest mismatch mode 5"),
                ("#0x300", "#0x200", "digest mismatch mode 16"),
                ("vshr.u32 q8,q8,#16", "vshr.u32 q8,q8,#15", "digest mismatch mode 18"),
                ("vadd.i32 q7,q7,q15", "vadd.i32 q7,q7,q14", "state mismatch mode 8"),
                (r"veor \q,\q,\q", r"vorr \q,\q,\q", "live scratch vectors"),
            ]:
                with self.subTest(change=after):
                    self.assertEqual(original.count(before), 1)
                    src.write_text(original.replace(before, after))
                    subprocess.run([os.getenv("CLANG", "clang"), "--target=armv7a-none-eabi",
                                    "-mthumb", "-mfpu=neon", "-c", src, "-o", obj], check=True)
                    test = subprocess.run([sys.executable, ROOT / "tools/check_arm_proofs.py", obj],
                                          capture_output=True, text=True)
                    self.assertNotEqual(test.returncode, 0)
                    self.assertIn(message, test.stderr)


if __name__ == "__main__":
    unittest.main()

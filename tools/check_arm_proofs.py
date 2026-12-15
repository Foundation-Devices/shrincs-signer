#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Validate the two Thumb/NEON functions and reproduce their Lean arithmetic lemmas.

Capstone decodes each ELF symbol. Branches and addresses are concrete for
each ABI mode. Each distinct input word is a separate indeterminate. Compare
the complete live-out expression DAGs, without probabilistic fingerprints.
See proofs/README.md for the trusted parts and limitations.
"""
import argparse
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re

import capstone
from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "proofs/Passport/Thumb.lean"
NAMES = ("shrincs_sha256x4_regs", "shrincs_chain4")
MASK = 0xffffffff
LANES = range(4)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def decode(path, signed):
    decoder = capstone.Cs(capstone.CS_ARCH_ARM, capstone.CS_MODE_THUMB)
    code, entries = {}, []
    with path.open("rb") as f:
        elf = ELFFile(f)
        require(elf["e_machine"] == "EM_ARM" and elf.little_endian, "expected ARM LE ELF")
        for name in NAMES:
            sym, = elf.get_section_by_name(".symtab").get_symbol_by_name(name)
            require(sym["st_value"] & 1, "expected Thumb code")
            section = elf.get_section(sym["st_shndx"])
            start = sym["st_value"] - 1
            entries.append(start)
            offset = start - section["sh_addr"]
            raw = section.data()[offset:offset + sym["st_size"]]
            require(len(raw) == sym["st_size"] > 0, name)
            if signed is not None:
                signed_start = signed.find(raw)
                require(signed_start >= 0 and signed.count(raw) == 1, name + " missing or duplicated")
                if len(entries) == 1:
                    delta = signed_start - start
                require(signed_start - start == delta, "inconsistent relative placement")
            end = start
            for ins in decoder.disasm(raw, start):
                require(ins.address == end and end not in code, name)
                code[end] = ins
                end += ins.size
            require(end == start + len(raw), "incomplete disassembly")
    return code, entries


@dataclass(frozen=True, eq=False)
class Expr:
    op: str
    args: tuple


@cache
def expr(op, *args):
    # Keep operands ordered. Only these local identities are simplified.
    if op == "veor" and args[0] == args[1]:
        return 0
    if op == "vorr":
        if args[0] == args[1]:
            return args[0]
        if all(isinstance(a, int) for a in args):
            return args[0] | args[1]
    return Expr(op, args)


def vec(name):
    return tuple(f"{name}_{lane}" for lane in LANES)


def vectors(name, count):
    return [vec(f"{name}{i}") for i in range(count)]


def splat(x):
    return (x,) * 4


def imm(arg):
    require(arg.startswith("#"), arg)
    return int(arg[1:], 0)


def qnum(arg):
    require(re.fullmatch(r"q([0-9]|1[0-5])", arg), arg)
    return int(arg[1:])


# Distinct aligned regions. The private ABI permits only the mode-0 r0/r1 alias.
IV, PRF, HASH, RING, TABLE, INDEX, SEED = range(0x1000, 0x8000, 0x1000)


class Trace:
    def __init__(self, mode):
        self.reg = {"r0": IV, "r1": IV if mode == 0 else PRF, "r2": RING,
                    "r3": mode, "r4": TABLE, "r5": HASH, "sl": INDEX, "r8": SEED}
        self.q = vectors("unknown", 16)
        self.mem = {}
        self.writable = set()
        self.flags = None

    def put(self, base, words, writable=False):
        for i, x in enumerate(words):
            p = base + 4*i
            require(p not in self.mem, "region overlap")
            self.mem[p] = x
            if writable:
                self.writable.add(p)

    def putv(self, base, vs, writable=False):
        self.put(base, (x for v in vs for x in v), writable)

    def transfer(self, op, args):
        registers, pointer, inc = re.fullmatch(r"\{(.*)\}, \[(\w+)\](!?)", args).groups()
        address = self.reg[pointer]
        broadcast = "[]" in registers
        ds = [int(d.removesuffix("[]")[1:]) for d in registers.split(", ")]
        require(ds == list(range(ds[0], ds[0]+len(ds))) and not ds[0] % 2
                and len(ds) in (2, 4) and ds[-1] < 32, args)
        if broadcast:
            require(len(ds) == 2 and op == "vld1.32", args)
            self.q[ds[0]//2] = splat(self.mem[address])
            address += 4
        else:
            for d in ds[::2]:
                slots = [address + 4*j for j in LANES]
                if op == "vst1.32":
                    require(self.writable.issuperset(slots), f"illegal store {address:#x}")
                    self.mem.update(zip(slots, self.q[d//2]))
                else:
                    self.q[d//2] = tuple(self.mem[p] for p in slots)
                address += 16
        if inc:
            self.reg[pointer] = address

    def value(self, arg):
        return imm(arg) if arg.startswith("#") else self.reg[arg]

    def vector(self, op, args):
        if op in ("vld1.8", "vld1.32", "vst1.32"):
            self.transfer(op, args)
            return
        dst, *src = args.split(", ")
        d = qnum(dst)
        if op == "vmov.i32":
            self.q[d] = splat(imm(src[0]))
        elif op == "vdup.32":
            x, = src
            if x.startswith("d"):
                a, i = map(int, re.fullmatch(r"d(\d+)\[([01])\]", x).groups())
                self.q[d] = splat(self.q[a//2][2*(a%2)+i])
            else:
                self.q[d] = splat(self.reg[x])
        else:
            arity = {"vadd.i32": 2, "vorr": 2, "veor": 2, "vshl.i32": 2,
                     "vshr.u32": 2, "vsri.32": 2, "vbsl": 2, "vrev32.8": 1, "vorr.i32": 1}
            require(len(src) == arity[op], args)
            inputs = [splat(imm(x)) if x.startswith("#") else self.q[qnum(x)] for x in src]
            if op in ("vbsl", "vsri.32", "vorr.i32"):
                inputs.insert(0, self.q[d])
            self.q[d] = tuple(expr(op.removesuffix(".i32") if op == "vorr.i32" else op, *xs)
                              for xs in zip(*inputs))

    def execute(self, code, pc, visited):
        # Only public mode, counters and pointers can reach the scalar core.
        for count in range(1, 100001):
            visited.add(pc)
            ins = code[pc]
            op, args = ins.mnemonic.removesuffix(".w"), ins.op_str
            pc += ins.size
            if op == "bx" and args == "lr":
                return count
            if op.startswith("v"):
                self.vector(op, args)
                continue
            if op in ("it", "ite"):
                # Capstone has already attached the IT condition to each move.
                require((op, args) in (("ite", "eq"), ("it", "lo")), args)
                continue
            if op in ("b", "beq", "bne", "bhs"):
                if op == "b" or self.cond(op[1:]):
                    pc = imm(args)
                continue
            a, *rhs = args.split(", ")
            if op == "cmp":
                self.flags = self.reg[a], self.value(rhs[0])
            elif op in ("mov", "movs", "moveq", "movne", "movlo"):
                if op in ("mov", "movs") or self.cond(op[3:]):
                    self.reg[a] = self.value(rhs[0])
                    if op == "movs":
                        self.flags = self.reg[a], 0
            elif op in ("subs", "sub", "add"):
                x = self.reg[a] if len(rhs) == 1 else self.value(rhs[0])
                y = self.value(rhs[-1])
                self.reg[a] = (x+y if op == "add" else x-y) & MASK
                if op == "subs":
                    self.flags = x, y
            else:
                raise ValueError(f"unexpected instruction {op} {args}")
        raise ValueError("unexpected loop")

    def cond(self, code):
        a, b = self.flags
        return {"eq": a == b, "ne": a != b, "hs": a >= b, "lo": a < b}[code]


# Terms for the reference execution. Keep the same primitive operations as
# the decoded instructions. The generated lemmas check them against Lean.
def add(x, y):
    return expr("vadd.i32", x, y)


def shift(x, n):
    return expr("vshl.i32" if n > 0 else "vshr.u32", x, abs(n))


def insert(d, x, n):
    return expr("vsri.32", d, x, n)


def sigma(x, a, b, c):
    def rotate(n):
        return insert(shift(x, 32-n), x, n) if n > 0 else shift(x, n)
    return expr("veor", expr("veor", rotate(a), rotate(b)), rotate(c))


def step(state, k, w):
    a, b, c, d, e, f, g, h = state
    ch = expr("vbsl", e, f, g)
    maj = expr("vbsl", expr("veor", a, b), c, a)
    u = add(add(add(h, ch), k if w == 0 else add(k, w)), sigma(e, 6, 11, 25))
    return [add(add(u, maj), sigma(a, 2, 13, 22)), a, b, c, add(d, u), e, f, g]


def expand(i, x, y, z, w):
    terms = []
    if i < 26 or i > 30:
        terms.append(x)
    if i == 16 or i > 21:
        terms.append(z)
    if 19 <= i < 25 or i > 29:
        terms.append(sigma(y, 7, 18, -3))
    if i == 18 or i >= 20:
        terms.append(sigma(w, 17, 19, -10))
    v = terms[0]
    for term in terms[1:]:
        v = add(v, term)
    return v


def payload(index, n, fors, x):
    # n=0 is PRF, n=1 is the first hash.
    lo = shift(index, 16) if fors else max(n-1, 0) << 16
    return [shift(index, -16 if fors else 16), insert(lo, x[0], 16),
            *(insert(shift(a, 16), b, 16) for a, b in zip(x, x[1:])),
            expr("vorr", shift(x[3], 16), 0x8000), 0, 0, 0, 0, 0, 816]


def compress(initial, prefix, ring, fixed, full):
    if prefix is None:
        s = initial[:]
    else:
        s = prefix[:]
        for j in (0, 4):
            s[j] = add(s[j], ring[4])
    for i in range(0 if prefix is None else 5, 64):
        if i >= 16:
            ring.append(expand(i if fixed else 32, ring[i-16], ring[i-15], ring[i-7], ring[i-2]))
        s = step(s, f"k{i}", ring[i])
    return [add(s[j], initial[j]) for j in range(8 if full else 4)]


def column(vectors, lane):
    return [v[lane] for v in vectors]


def validate(code, entries, visited, mode):
    t = Trace(mode)
    chain = mode in (16, 18)
    initial = vectors("h", 8) if mode == 8 else [splat(f"h{i}") for i in range(8)]
    prefixes = [vectors(f"pre{j}_", 8) for j in range(2)]
    terms = [vectors(f"terms{j}_", 4) for j in range(2)]
    ring, index, seed = vectors("m", 16), vec("idx"), vec("seed")
    t.put(TABLE, [f"k{i}" for i in range(64)])
    if mode == 8:
        t.putv(IV, initial, writable=True)
    else:
        t.put(IV, column(initial, 0))
    if mode == 5:
        t.putv(PRF, prefixes[0])
    if chain:
        for j, ptr in enumerate((PRF, HASH)):
            t.putv(ptr+16, prefixes[j])
            t.putv(ptr+144, terms[j])
        t.put(INDEX, index)
        t.put(SEED, seed)
    t.putv(RING, ring, writable=True)
    count = t.execute(code, entries[int(chain)], visited)
    for lane in LANES:
        h = column(initial, lane)
        if chain:
            result = [expr("vrev32.8", x) for x in seed]
            for n in range(2 if mode == 18 else 16):
                j = min(n, 1)
                m = column(terms[j], lane) + payload(index[lane], n, mode == 18, result)
                result = compress(h, column(prefixes[j], lane), m, True, False)
        else:
            prefix = column(prefixes[0], lane) if mode == 5 else None
            result = compress(h, prefix, column(ring, lane), False, mode == 8)
        for i, x in enumerate(result):
            where = f"mode {mode}, lane {lane}, word {i}"
            if i < 4:
                require(t.q[i][lane] == x, "digest mismatch " + where)
            if mode == 8:
                require(t.mem[IV+16*i+4*lane] == x, "state mismatch " + where)
    require(t.q[4:] == [splat(0)]*12, "live scratch vectors at return")
    print(f"PASS mode {mode}, {count} instructions, 4 symbolic lanes, q4-q15 cleared")
    expr.cache_clear()


def lean(x, bindings=None):
    if bindings and x in bindings:
        return bindings[x]
    if not isinstance(x, Expr):
        return str(x)
    a, *xs = [lean(v, bindings) for v in x.args]
    if x.op in ("vbsl", "vsri.32"):
        name = "select" if x.op == "vbsl" else "sri"
        return f"({name} {a} {xs[0]} {xs[1]})"
    symbol = {"vshl.i32": "<<<", "vshr.u32": ">>>", "vadd.i32": "+",
              "veor": "^^^", "vorr": "|||"}[x.op]
    return f"({a} {symbol} {xs[0]})"


def certificate():
    # Render the same interned term constructors used in the DAG comparison.
    out = ["""-- SPDX-License-Identifier: MIT
-- Generated by tools/check_arm_proofs.py. Check against the assembled object before use.
import Passport.Compression

namespace Passport.Thumb
open SHA SHS.SHA256

theorem erase (x : W) : x ^^^ x = 0 := by simp
theorem copy (x : W) : x ||| x = x := by simp
theorem length : (0x300 : W) ||| 0x30 = 816 := by decide

theorem splice (x y : W) :
    sri (x <<< 16) y 16 = (x <<< 16) ||| (y >>> 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sri, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not]
  have h : i - 16 < 32 := by omega
  by_cases h' : i < 16 <;> simp [hi, h, h']

"""]
    for j, ns in enumerate(((2, 13, 22), (6, 11, 25))):
        out.append(f"""theorem sigma{j} (x : W) :
    {lean(sigma("x", *ns))} = bigSigma{j} x := by
  simp [bigSigma{j}, ← rotate, BitVec.xor_assoc]

""")
    bindings = {sigma("s[0]", 2, 13, 22): "(bigSigma0 s[0])",
                sigma("s[4]", 6, 11, 25): "(bigSigma1 s[4])"}
    for word in ("w", 0):
        v = step([f"s[{i}]" for i in range(8)], "k", word)
        out.append(f"""theorem {"normal" if word else "omitted"} (s : State) (k{" w" if word else ""} : W) :
    #v[{", ".join(lean(t, bindings) for t in v)}] = scalar s k {word} := by
  {"exact SHA.round_correct s k w" if word else "rw [← SHA.round_correct]; simp [SHA.round]"}

""")
    for i in range(16, 33):
        v = expand(i, "x", "y", "z", "w")
        rules = ["expand"]
        if "<<< 25" in lean(v):
            rules.append("smallSigma0")
        if "<<< 15" in lean(v):
            rules.append("smallSigma1")
        if len(rules) > 1:
            rules += ["SHS.SHR", "← rotate", "BitVec.xor_assoc"]
        out.append(f"""theorem expansion{i} (x y z w : W) :
    {lean(v)} = expand {i} x y z w := by
  simp [{", ".join(rules)}]

""")
    return "".join(out) + "end Passport.Thumb\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path, help="unstripped ARM ELF or relocatable kernel object")
    parser.add_argument("--signed", type=Path, help="also locate the same instructions in this image")
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in Lean lemmas")
    args = parser.parse_args()
    code, entries = decode(args.elf, args.signed.read_bytes() if args.signed else None)
    visited = set()
    for mode in (0, 5, 8, 16, 18):
        validate(code, entries, visited, mode)
    require(visited == set(code), "unvisited instructions")
    print(f"PASS complete coverage of {len(code)} decoded instructions")
    source = certificate()
    if args.write:
        CERT.write_text(source)
    else:
        require(source == CERT.read_text(), "Thumb.lean differs, review changes before --write")


if __name__ == "__main__":
    main()

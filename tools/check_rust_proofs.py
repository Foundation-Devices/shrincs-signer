#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
# SPDX-License-Identifier: MIT
"""Lift the scalar Rust SHA-256 compressor into Lean and check for drift.

Parse the compressor's word expressions, constants, and byte reads, lowering
u32 operations to BitVec 32. Accept only the checked loop shapes, signatures,
and streaming, address and HMAC templates. Abstract live slices as lists.
This translator is trusted. It does not verify Rust name resolution, machine
code, or the effects of wiping memory. No Rust text is executed or emitted as
free-form Lean code. The default checks for drift. Use --write to regenerate,
then build Passport.Rust to check the mathematical proofs.
"""
import argparse
import difflib
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/shrincs.rs"
MODEL = ROOT / "proofs/Passport/RustSource.lean"
REGS = "abcdefgh"
TOKEN = re.compile(r"//[^\n]*|\s+|\w+|\.\.|::|->|>>|==|>=|<=|\+=|\^=|.", re.ASCII)


def tokens(text):
    return [t for t in TOKEN.findall(text) if not (t.isspace() or t.startswith("//"))]


def section(text):
    # Demand a unique, contiguous, unconditional set of ordinary declarations.
    for decl in ("const SHA256_IV", "const SHA256_K", "fn sha256_round", "fn sha256_compress"):
        if len(re.findall(r"\b" + decl.replace(" ", r"\s+") + r"\b", text)) != 1:
            raise ValueError(f"missing or duplicate declaration: {decl}")
    start = text.index("const SHA256_IV")
    end = text.index("#[derive(", text.index("struct Sha256", start))
    before = re.sub(r'//[^\n]*|"(?:[^"\\\n]|\\.)*"', "", text[:start])
    if ('"' in before or "/*" in before or before.count("{") != before.count("}")
            or not before.rstrip().endswith("}")):
        raise ValueError("unsupported context before scalar SHA-256 declarations")
    return text[start:end]


class Parser:
    def __init__(self, text):
        self.items = tokens(text)
        self.pos = 0

    def peek(self):
        return self.items[self.pos] if self.pos < len(self.items) else ""

    def take(self, pattern):
        value = self.peek()
        if not value or not re.fullmatch(pattern, value):
            near = " ".join(self.items[self.pos:self.pos + 8])
            raise ValueError(f"expected {pattern} near {near or 'end of section'}")
        self.pos += 1
        return value

    def need(self, syntax):
        for token in tokens(syntax):
            self.take(re.escape(token))

    def number(self, limit):
        n = int(self.take(r"[0-9]+"))
        if n > limit:
            raise ValueError(f"operand {n} exceeds supported maximum {limit}")
        return n

    def constants(self, name, n):
        self.need(f"const SHA256_{name}: [u32; {n}] = [")
        values = []
        for _ in range(n):
            values.append(self.take(r"0x[0-9a-fA-F]{8}"))
            self.need(",")
        self.need("];")
        return ",\n     ".join(", ".join(values[j:j + 4]) for j in range(0, n, 4))

    def expr(self, names, schedule, minimum=0):
        # Rust binding order, high to low: method, !, >>, &, ^.
        if self.peek() == "!":
            self.need("!")
            left = f"(~~~{self.expr(names, schedule, 4)})"
        elif self.peek() == "(":
            self.need("(")
            left = self.expr(names, schedule)
            self.need(")")
        elif self.peek() == "w" and schedule:
            self.need("w[i -")
            n = self.number(16)
            self.need("]")
            left = f"(w[i-{n}]'(by omega))"
        elif self.peek() in names:
            left = self.take("[a-z][a-z0-9]*")
        else:
            raise ValueError(f"unexpected operand: {self.peek()!r}")

        while self.peek() == ".":
            self.need(".")
            method = self.take("rotate_right|wrapping_add")
            self.need("(")
            if method == "rotate_right":
                left = f"(BitVec.rotateRight {left} {self.number(31)})"
            else:
                left = f"({left} + {self.expr(names, schedule)})"
            self.need(")")

        ops = {">>": (3, ">>>"), "&": (2, "&&&"), "^": (1, "^^^")}
        while self.peek() in ops:
            priority, symbol = ops[self.peek()]
            if priority < minimum:
                break
            op = self.peek()
            self.need(op)
            right = self.number(31) if op == ">>" else self.expr(names, schedule, priority + 1)
            left = f"({left} {symbol} {right})"
        return left

    def bindings(self, names, variables, schedule=False):
        result = []
        for variable in variables:
            self.need(f"let {variable} =")
            value = self.expr(names, schedule)
            self.need(";")
            result.append(f"  let {variable} := {value}")
            names.add(variable)
        return "\n".join(result)

    def round(self):
        self.need("#[inline(always)] fn sha256_round([a,b,c,d,e,f,g,h]:[u32;8],"
                  "k:u32,word:u32) -> [u32;8] {")
        names = set(REGS) | {"k", "word"}
        body = self.bindings(names, ("s1", "ch", "t1", "s0", "maj", "t2"))
        self.need("[")
        out = []
        for i in range(8):
            if i:
                self.need(",")
            out.append(self.expr(names, False))
        self.need("] }")
        return body, ", ".join(out)

    def load(self):
        self.need("#[inline(always)] fn sha256_compress(state:&mut [u32;8],block:&[u8;64]) {"
                  "let mut w=[0u32;64]; for (i,word) in w[..16].iter_mut().enumerate() { let j=i*4;"
                  "*word=u32::from_be_bytes([")
        reads = []
        for i in range(4):
            if i:
                self.need(",")
            self.need("block[j")
            offset = 0
            if self.peek() == "+":
                self.need("+")
                offset = self.number(3)
            self.need("]")
            reads.append(f"  let b{i} := (block[j+{offset}]'(by unfold j; omega)).toUInt32")
        self.need("]); }")
        return "\n".join(reads)

    def extend(self):
        self.need("for i in 16..64 {")
        names = set()
        body = self.bindings(names, ("s0", "s1"), schedule=True)
        self.need("w[i] =")
        out = self.expr(names, True)
        self.need("; }")
        return body, out

    def feed(self):
        self.need("let [mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut h]=*state;"
                  "for i in 0..64 { [a,b,c,d,e,f,g,h] = "
                  "sha256_round([a,b,c,d,e,f,g,h],SHA256_K[i],w[i]); }")
        out = []
        for i in range(8):
            self.need(f"state[{i}]=state[{i}].wrapping_add(")
            reg = self.take("[a-h]")
            out.append(f"state[{i}] + work[{REGS.index(reg)}]")
            self.need(");")
        self.need("wipe(&mut w,0); }")
        return ",\n     ".join(out)

    def streaming(self):
        # Fixed translations of the three structured loops. Only the padding
        # byte and bit multiplier are operands here. Other variants are rejected.
        self.need("""
            struct Sha256 {
                state:[u32;8],buf:[u8;64],buf_len:usize,total_len:u64,
            }
            impl Drop for Sha256 {
                fn drop(&mut self) { wipe(&mut self.state,0); wipe(&mut self.buf,0); }
            }
            impl Sha256 {
                #[inline] fn new() -> Self {
                    Self { state: SHA256_IV,buf:[0u8;64],buf_len:0,total_len:0, }
                }
                #[inline] fn from_midstate(state:[u32;8],total_len:u64) -> Self {
                    Self { state,buf:[0u8;64],buf_len:0,total_len, }
                }
                #[inline] fn update(&mut self,mut data:&[u8]) {
                    self.total_len += data.len() as u64;
                    if self.buf_len > 0 {
                        let take=(64-self.buf_len).min(data.len());
                        self.buf[self.buf_len..self.buf_len+take].copy_from_slice(&data[..take]);
                        self.buf_len += take;
                        data=&data[take..];
                        if self.buf_len == 64 {
                            sha256_compress(&mut self.state,&self.buf);
                            self.buf_len=0;
                        }
                    }
                    while data.len() >= 64 {
                        let block:&[u8;64]=data[..64].try_into().unwrap();
                        sha256_compress(&mut self.state,block);
                        data=&data[64..];
                    }
                    if !data.is_empty() {
                        self.buf[..data.len()].copy_from_slice(data);
                        self.buf_len=data.len();
                    }
                }
                #[inline] fn finalize(&mut self) -> [u8;32] {
                    let bit_len=self.total_len *
        """)
        bits = self.number(64)
        self.need("; self.buf[self.buf_len]=")
        marker = self.take("0x[0-9a-fA-F]{2}")
        self.need("""
                    ; self.buf_len += 1;
                    if self.buf_len > 56 {
                        self.buf[self.buf_len..64].fill(0);
                        sha256_compress(&mut self.state,&self.buf);
                        self.buf=[0u8;64];
                        self.buf_len=0;
                    } else {
                        self.buf[self.buf_len..56].fill(0);
                    }
                    self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
                    sha256_compress(&mut self.state,&self.buf);
                    let mut out=[0u8;32];
                    for (i,word) in self.state.iter().enumerate() {
                        out[i*4..i*4+4].copy_from_slice(&word.to_be_bytes());
                    }
                    out
                }
                #[inline] fn finalize_16(&mut self) -> [u8;16] {
                    let mut full=self.finalize();
                    let mut out=[0u8;16];
                    out.copy_from_slice(&full[..16]);
                    wipe(&mut full,0);
                    out
                }
            }
        """)
        if self.peek():
            raise ValueError("unexpected tokens after impl Sha256")
        return bits, marker



def helpers(text):
    # Scalar methods only. The distinct four-lane functions are outside this lift.
    for name in ("hash_adrs_short", "hash_adrs_slice", "hash_grind", "hmac_sha256"):
        if len(re.findall(r"\bfn\s+" + name + r"\b", text)) != 1:
            raise ValueError(f"missing or duplicate {name}")
    Parser(text[text.index("pub const N:"):]).need("pub const N:usize=16;")
    p = Parser(text[text.index("struct PkSeedMidstate {"):])
    p.need("""
        struct PkSeedMidstate { state:[u32;8], }
        impl PkSeedMidstate {
            fn new(pk_seed:&[u8;N])->Self {
                let mut state=SHA256_IV;
                let mut block=[0u8;64];
                block[..N].copy_from_slice(pk_seed);
                sha256_compress(&mut state,&block);
                Self { state }
            }
            #[inline(always)]
            fn hash_adrs_short(&self,adrs:&[u8;22],payload:&[u8])->[u8;N] {
                debug_assert!(payload.len()<=33);
                let mut state=self.state;
                let mut block=[0u8;64];
                block[..22].copy_from_slice(adrs);
                block[22..22+payload.len()].copy_from_slice(payload);
                let tail_len=22+payload.len();
                block[tail_len]=0x80;
                let bit_len=((64+tail_len) as u64)*8;
                block[56..64].copy_from_slice(&bit_len.to_be_bytes());
                sha256_compress(&mut state,&block);
                let mut out=[0u8;N];
                for i in 0..4 {
                    out[i*4..i*4+4].copy_from_slice(&state[i].to_be_bytes());
                }
                wipe(&mut state,0);
                wipe(&mut block,0);
                out
            }
    """)
    p = Parser(text[text.index("fn hash_adrs_slice("):])
    p.need("""
            fn hash_adrs_slice(&self,adrs:&[u8;22],payload:&[u8])->[u8;N] {
                let mut h=Sha256::from_midstate(self.state,64);
                h.update(adrs);
                h.update(payload);
                h.finalize_16()
            }
            #[inline(always)]
            fn hash_grind(&self,adrs_prefix:&[u8;10],digest:&[u8;32],counter:u16)->[u8;N] {
                let mut state=self.state;
                let mut block=[0u8;64];
                block[..10].copy_from_slice(adrs_prefix);
                block[10..42].copy_from_slice(digest);
                block[50..52].copy_from_slice(&counter.to_be_bytes());
                block[52]=0x80;
                let bit_len:u64=(64+52)*8;
                block[56..64].copy_from_slice(&bit_len.to_be_bytes());
                sha256_compress(&mut state,&block);
                let mut out=[0u8;N];
                for i in 0..4 {
                    out[i*4..i*4+4].copy_from_slice(&state[i].to_be_bytes());
                }
                out
            }
        }
        fn hmac_sha256(key:&[u8],parts:&[&[u8]])->[u8;32] {
            debug_assert!(key.len()<=64);
            let mut ipad=[
    """)
    ipad = p.take("0x[0-9A-Fa-f]{2}u8")[:-2]
    p.need(";64];let mut opad=[")
    opad = p.take("0x[0-9A-Fa-f]{2}u8")[:-2]
    p.need("""
            ;64];
            for i in 0..key.len() { ipad[i]^=key[i]; opad[i]^=key[i]; }
            let mut inner=Sha256::new();
            inner.update(&ipad);
            wipe(&mut ipad,0);
            for p in parts { inner.update(p); }
            let mut inner_hash=inner.finalize();
            let mut outer=Sha256::new();
            outer.update(&opad);
            wipe(&mut opad,0);
            outer.update(&inner_hash);
            wipe(&mut inner_hash,0);
            outer.finalize()
        }
    """)
    return ipad, opad


def lift(text):
    p = Parser(section(text))
    iv, k = p.constants("IV", 8), p.constants("K", 64)
    body, result = p.round()
    reads = p.load()
    extend, new_word = p.extend()
    final = p.feed()
    bits, marker = p.streaming()
    ipad, opad = helpers(text)
    if len(re.findall(r"\bfn\s+sha256\b", text)) != 1:
        raise ValueError("missing or duplicate sha256 wrapper")
    Parser(text[text.index("pub fn sha256("):]).need("""
        pub fn sha256(data:&[u8]) -> [u8;32] {
            let mut h=Sha256::new();
            h.update(data);
            h.finalize()
        }
    """)
    registers = "\n".join(f"  let {reg} := state[{i}]" for i, reg in enumerate(REGS))
    return f"""-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
-- SPDX-License-Identifier: MIT
-- Generated from src/shrincs.rs by tools/check_rust_proofs.py --write.
-- Models the returned state. The final wipe has no output data dependency.
import Init

namespace Passport.Rust

abbrev Word := BitVec 32
abbrev State := Vector Word 8
abbrev Bytes := Vector UInt8 64
abbrev Words := Vector Word 64

def iv : State :=
  #v[{iv}]

def constants : Words :=
  #v[{k}]

def round (state : State) (k word : Word) : State :=
{registers}
{body}
  #v[{result}]

def load (block : Bytes) (i : Fin 16) : Word :=
  let j := i.val * 4
{reads}
  ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3).toBitVec

def extend (w : Words) (i : Nat) (lo : 16 ≤ i) (hi : i < 64) : Words :=
{extend}
  w.set i {new_word} hi

def schedule (block : Bytes) : Words :=
  let w := Fin.foldl 16 (fun w i => w.set i.val (load block i) (by omega))
    (Vector.replicate 64 (0 : Word))
  Fin.foldl 48 (fun w i => extend w (16+i.val) (by omega) (by omega)) w

def feed (state work : State) : State :=
  #v[{final}]

def compress (state : State) (block : Bytes) : State :=
  let w := schedule block
  let work := Fin.foldl 64 (fun s i => round s constants[i.val] w[i.val]) state
  feed state work

/-- Only initialized buffer bytes that can be read on the next call are live. -/
structure Context where
  state : State
  buf : List UInt8
  total : UInt64

def fromMidstate (s : State) (n : UInt64) : Context := ⟨s, [], n⟩
def new : Context := fromMidstate iv 0

def block (xs : List UInt8) : Bytes := Vector.ofFn fun i => xs[i.val]!

def run (s : State) (xs : List UInt8) : Nat → State
  | 0 => s
  | n+1 => run (compress s (block xs)) (xs.drop 64) n

def finishUpdate (s : State) (buf data : List UInt8) (total : UInt64) : Context :=
  let n := data.length / 64
  let tail := data.drop (n*64)
  ⟨run s data n, if tail.isEmpty then buf else tail, total⟩

def update (ctx : Context) (data : List UInt8) : Context :=
  let total := ctx.total + data.length.toUInt64
  if ctx.buf.length > 0 then
    let n := Min.min (64 - ctx.buf.length) data.length
    let buf := ctx.buf ++ data.take n
    let rest := data.drop n
    if buf.length = 64 then
      finishUpdate (compress ctx.state (block buf)) [] rest total
    else finishUpdate ctx.state buf rest total
  else finishUpdate ctx.state [] data total

def be32 (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

def be64 (w : UInt64) : List UInt8 :=
  [(w >>> 56).toUInt8, (w >>> 48).toUInt8, (w >>> 40).toUInt8, (w >>> 32).toUInt8,
   (w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

def output (s : State) : List UInt8 := s.toList.flatMap (fun x => be32 (UInt32.ofBitVec x))

def finalize (ctx : Context) : List UInt8 :=
  let bits := ctx.total * {bits}
  let mark := ctx.buf ++ [{marker}]
  let last := if mark.length > 56 then
      (compress ctx.state (block (mark ++ List.replicate (64-mark.length) 0)), List.replicate 56 0)
    else (ctx.state, mark ++ List.replicate (56-mark.length) 0)
  output (compress last.1 (block (last.2 ++ be64 bits)))

def finalize16 (ctx : Context) : List UInt8 := (finalize ctx).take 16

def hash (data : List UInt8) := finalize (update new data)

def seedState (seed : List UInt8) : State :=
  compress iv (block (seed ++ List.replicate 48 0))

def hashAdrsShort (s : State) (addr payload : List UInt8) : List UInt8 :=
  let n := 22 + payload.length
  let bytes := addr ++ payload ++ [0x80] ++ List.replicate (55-n) 0 ++
    be64 ((64+n).toUInt64 * 8)
  (output (compress s (block bytes))).take 16

def hashAdrsSlice (s : State) (addr payload : List UInt8) : List UInt8 :=
  finalize16 (update (update (fromMidstate s 64) addr) payload)

def hashGrind (s : State) (adrs digest : List UInt8) (counter : UInt16) : List UInt8 :=
  let bytes := adrs ++ digest ++ List.replicate 8 (0 : UInt8) ++
    [(counter >>> 8).toUInt8, counter.toUInt8, 128, 0, 0, 0] ++ be64 ((64+52)*8)
  (output (compress s (block bytes))).take 16

def keyPad (mask : UInt8) (key : List UInt8) : List UInt8 :=
  key.map (fun x => mask ^^^ x) ++ List.replicate (64-key.length) mask

def hmac (key : List UInt8) (parts : List (List UInt8)) : List UInt8 :=
  let inner := parts.foldl update (update new (keyPad {ipad} key))
  finalize (update (update new (keyPad {opad} key)) (finalize inner))

end Passport.Rust
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate RustSource.lean")
    args = parser.parse_args()
    try:
        model = lift(SOURCE.read_text(encoding="utf-8"))
    except ValueError as error:
        raise SystemExit(f"unsupported scalar SHA-256 syntax: {error}") from error
    if args.write:
        MODEL.write_text(model, encoding="utf-8")
    else:
        previous = MODEL.read_text(encoding="utf-8")
        if model != previous:
            sys.stderr.writelines(difflib.unified_diff(
                previous.splitlines(True), model.splitlines(True),
                fromfile=MODEL.name, tofile="fresh extraction"))
            raise SystemExit("SHA-256 extraction changed. Regenerate and recheck the Lean proofs.")
    print("PASS scalar SHA-256 extraction (IV, K, round, block loading, schedule, "
          "feed-forward, update, finalize, truncation, addresses, grind and HMAC)")


if __name__ == "__main__":
    main()

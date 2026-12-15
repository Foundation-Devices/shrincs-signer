-- SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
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
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def constants : Words :=
  #v[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
     0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
     0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
     0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
     0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
     0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
     0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
     0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
     0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
     0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
     0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
     0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
     0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
     0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
     0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def round (state : State) (k word : Word) : State :=
  let a := state[0]
  let b := state[1]
  let c := state[2]
  let d := state[3]
  let e := state[4]
  let f := state[5]
  let g := state[6]
  let h := state[7]
  let s1 := (((BitVec.rotateRight e 6) ^^^ (BitVec.rotateRight e 11)) ^^^ (BitVec.rotateRight e 25))
  let ch := ((e &&& f) ^^^ ((~~~e) &&& g))
  let t1 := ((((h + s1) + ch) + k) + word)
  let s0 := (((BitVec.rotateRight a 2) ^^^ (BitVec.rotateRight a 13)) ^^^ (BitVec.rotateRight a 22))
  let maj := (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c))
  let t2 := (s0 + maj)
  #v[(t1 + t2), a, b, c, (d + t1), e, f, g]

def load (block : Bytes) (i : Fin 16) : Word :=
  let j := i.val * 4
  let b0 := (block[j+0]'(by unfold j; omega)).toUInt32
  let b1 := (block[j+1]'(by unfold j; omega)).toUInt32
  let b2 := (block[j+2]'(by unfold j; omega)).toUInt32
  let b3 := (block[j+3]'(by unfold j; omega)).toUInt32
  ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3).toBitVec

def extend (w : Words) (i : Nat) (lo : 16 ≤ i) (hi : i < 64) : Words :=
  let s0 := (((BitVec.rotateRight (w[i-15]'(by omega)) 7) ^^^ (BitVec.rotateRight (w[i-15]'(by omega)) 18)) ^^^ ((w[i-15]'(by omega)) >>> 3))
  let s1 := (((BitVec.rotateRight (w[i-2]'(by omega)) 17) ^^^ (BitVec.rotateRight (w[i-2]'(by omega)) 19)) ^^^ ((w[i-2]'(by omega)) >>> 10))
  w.set i ((((w[i-16]'(by omega)) + s0) + (w[i-7]'(by omega))) + s1) hi

def schedule (block : Bytes) : Words :=
  let w := Fin.foldl 16 (fun w i => w.set i.val (load block i) (by omega))
    (Vector.replicate 64 (0 : Word))
  Fin.foldl 48 (fun w i => extend w (16+i.val) (by omega) (by omega)) w

def feed (state work : State) : State :=
  #v[state[0] + work[0],
     state[1] + work[1],
     state[2] + work[2],
     state[3] + work[3],
     state[4] + work[4],
     state[5] + work[5],
     state[6] + work[6],
     state[7] + work[7]]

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
  let bits := ctx.total * 8
  let mark := ctx.buf ++ [0x80]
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
  let inner := parts.foldl update (update new (keyPad 0x36 key))
  finalize (update (update new (keyPad 0x5c key)) (finalize inner))

end Passport.Rust

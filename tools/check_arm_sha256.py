#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
# SPDX-License-Identifier: MIT
"""Check the private Thumb-2 SHA-256 kernel in an unstripped ARMv7 ELF.

Requires pyelftools and unicorn. For --nist run tools/check_sha256.py first.
"""
import argparse
import hashlib
from pathlib import Path
import random
from struct import pack, unpack

from elftools.elf.elffile import ELFFile
import unicorn as uc
from unicorn import arm_const as arm

APP = Path(__file__).resolve().parents[1]
# r3 selects the kernel path. Only the streaming path returns all eight words.
PLAIN, PREFIX, STREAM = 0, 5, 8
MODES = (PLAIN, PREFIX, STREAM)
MASK = 0xffffffff
IV = (
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
)
K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)


def ror(x, n):
    return (x >> n) | ((x << (32 - n)) & MASK)


def rounds(state, words):
    a, b, c, d, e, f, g, h = state
    for w, k in zip(words, K):
        s1 = ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)
        s0 = ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)
        t1 = h + s1 + ((e & f) ^ (~e & g)) + k + w
        t2 = s0 + ((a & b) ^ (b & c) ^ (a & c))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return a, b, c, d, e, f, g, h


def compress(state, block):
    words = list(unpack(">16I", block))
    for i in range(16, 64):
        x, y = words[i - 15], words[i - 2]
        s0 = ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
        s1 = ror(y, 17) ^ ror(y, 19) ^ (y >> 10)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & MASK)
    return tuple((x + y) & MASK for x, y in zip(state, rounds(state, words)))


def vectors(lanes):
    """Transpose four arrays of words to little-endian NEON vectors."""
    return b"".join(pack("<4I", *v) for v in zip(*lanes))


def expanded_prefix(words):
    # Only the public summands of W16..19. The fourth word varies by lane.
    def s0(x):
        return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
    def s1(x):
        return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)
    w0, w1, w2, w3 = words
    w17 = (w1 + s0(w2) + s1(816)) & MASK
    return ((w0 + s0(w1)) & MASK, w17, (w2 + s0(w3)) & MASK, (w3 + s1(w17)) & MASK)


def check_chains(cpu, entry, end, inputs, writable, sp):
    """Verify fused WOTS and FORS chains against full hashlib digests."""
    rng = random.Random(9091)
    guard = bytes([0x5a]) * 4096
    # Both WOTS address patterns use the same entry and mode.
    for mode, adjacent in ((16, False), (16, True), (18, False)):
        fors = mode == 18
        for case in range(96):
            public = rng.randbytes(16) + bytes(48)
            state = compress(IV, public)
            seed = rng.randbytes(16)
            tree = rng.randrange(1 << 36)
            layer = 0 if fors else case % 5
            leaf = (0, 252, 256, 508)[case % 4] if adjacent else rng.randrange(512)
            first = (0, 8191, 65532, 65536, 81916)[case % 5] if fors else 4 * (case % 9)
            indices = [first + i if fors else min(34, first + i) for i in range(4)]
            if adjacent:
                indices = [case % 35] * 4

            def prefix(kind):
                addresses = [pack(">BQBI", layer, tree, kind, leaf + (i if adjacent else 0)) for i in range(4)]
                words = [unpack(">4I", a + bytes(2)) for a in addresses]
                # Four words, eight working vectors and four schedule vectors.
                work = vectors(rounds(state, w + (0,)) for w in words)
                schedule = vectors(expanded_prefix(w) for w in words)
                return addresses, pack("<4I", *words[0]) + work + schedule

            prf, prf_data = prefix(6 if fors else 5)
            chain, hash_data = prefix(3 if fors else 0)
            offset = 16 + (case % 2) * 8
            cpu.mem_write(writable, guard)
            assert len(prf_data) == len(hash_data) == 208
            seed_ptr = inputs + 768 + case % 16
            cpu.mem_write(inputs + 256, pack("<8I", *state))
            cpu.mem_write(inputs + 288, prf_data + hash_data)
            cpu.mem_write(inputs + 704, pack("<4I", *indices))
            cpu.mem_write(seed_ptr, seed)
            regs = [inputs + 256, inputs + 288, writable + offset, mode, inputs, inputs + 496,
                    6, 7, seed_ptr, 9, inputs + 704, 11]
            for i, value in enumerate(regs):
                cpu.reg_write(arm.UC_ARM_REG_R0 + i, value)
            for i in range(16):
                cpu.reg_write(arm.UC_ARM_REG_Q0 + i, (i + 1) << 100)
            cpu.reg_write(arm.UC_ARM_REG_SP, sp)
            cpu.reg_write(arm.UC_ARM_REG_LR, end | 1)
            cpu.emu_start(entry | 1, end, count=100000)
            assert cpu.reg_read(arm.UC_ARM_REG_PC) == end and cpu.reg_read(arm.UC_ARM_REG_SP) == sp
            for i in (2, 5, 6, 7, 9, 10, 11):
                assert cpu.reg_read(arm.UC_ARM_REG_R0 + i) == regs[i], ("chain ABI", mode, i)
            page = cpu.mem_read(writable, 4096)
            page[offset:offset + 256] = guard[offset:offset + 256]
            assert page == guard, "chain write outside schedule"
            q = [cpu.reg_read(arm.UC_ARM_REG_Q0 + i) for i in range(16)]
            assert not any(q[4:]), "chain register wipe"
            for lane, index in enumerate(indices):
                addr = pack(">II", 0, index) if fors else pack(">II", index, 0)
                node = hashlib.sha256(public + prf[lane] + addr + seed).digest()[:16]
                for step in range(1 if fors else 15):
                    suffix = addr if fors else pack(">II", index, step)
                    node = hashlib.sha256(public + chain[lane] + suffix + node).digest()[:16]
                got = pack(">4I", *((word >> (32 * lane)) & MASK for word in q[:4]))
                assert got == node, ("chain", mode, case, lane)
        print(f"PASS chain mode {mode}, adjacent={adjacent}, 96 batches x 4 lanes against hashlib, ABI and clearing")


def kernel(path):
    with path.open("rb") as file:
        elf = ELFFile(file)
        table = elf.get_section_by_name(".symtab")
        symbols = table.get_symbol_by_name("shrincs_sha256x4_regs") if table else None
        if not symbols:
            raise SystemExit("Expected an unstripped ELF containing shrincs_sha256x4_regs")
        symbol, = symbols
        section = elf.get_section(symbol["st_shndx"])
        start = (symbol["st_value"] & ~1) - section["sh_addr"]
        chain, = table.get_symbol_by_name("shrincs_chain4")
        assert chain["st_shndx"] == symbol["st_shndx"]
        chain_offset = (chain["st_value"] & ~1) - section["sh_addr"] - start
        # Both routines share branches. Preserve the linked displacement.
        assert chain_offset >= symbol["st_size"]
        size = chain_offset + chain["st_size"]
        code = section.data()[start:start + size]

    # Only the schedule and streaming state are writable. Leave SP unmapped.
    entry, end, inputs, writable, sp = 0x10000, 0x20000, 0x30000, 0x40000, 0x50000
    cpu = uc.Uc(uc.UC_ARCH_ARM, uc.UC_MODE_ARM)
    cpu.ctl_set_cpu_model(arm.UC_CPU_ARM_CORTEX_A7)
    cpu.reg_write(arm.UC_ARM_REG_C1_C0_2, 0xf << 20)
    cpu.reg_write(arm.UC_ARM_REG_FPEXC, 0x40000000)
    cpu.mem_map(entry, end - entry, uc.UC_PROT_EXEC)
    cpu.mem_write(entry, code)
    cpu.mem_map(inputs, 4096, uc.UC_PROT_READ)
    cpu.mem_write(inputs, pack("<64I", *K))
    cpu.mem_map(writable, 4096, uc.UC_PROT_READ | uc.UC_PROT_WRITE)

    check_chains(cpu, entry + chain_offset, end, inputs, writable, sp)

    def run(states, blocks, mode, case):
        # Cover both possible 8-byte alignments for the state and schedule.
        offset = 16 + 8 * (case % 2)
        pos = 512 + 8 * ((case // 2) % 2)
        ring = writable + offset
        guard = bytes([0xa5]) * 4096
        cpu.mem_write(writable, guard)
        cpu.mem_write(ring, vectors(unpack(">16I", block) for block in blocks))
        if mode == STREAM:
            initial, working = writable + pos, 0  # r1 must be ignored.
            cpu.mem_write(initial, vectors(states))
        else:
            assert all(state == states[0] for state in states)
            initial = working = inputs + 260
            cpu.mem_write(initial, pack("<8I", *states[0]))
            if mode == PREFIX:
                # Each lane has its own address. Round 4 uses a zero W[4].
                # The kernel restores its value by adding W[4] to a and e.
                working = inputs + 304 + 8 * (case % 2)
                lane_states = [rounds(states[0], unpack(">4I", b[:16]) + (0,)) for b in blocks]
                cpu.mem_write(working, vectors(lane_states))
        for i, value in enumerate([initial, working, ring, mode, inputs]):
            cpu.reg_write(arm.UC_ARM_REG_R0 + i, value)
        saved = {arm.UC_ARM_REG_R0 + i: 0x12345600 + i for i in range(5, 12)}
        saved.update({arm.UC_ARM_REG_R2: ring, arm.UC_ARM_REG_SP: sp})
        for reg, value in saved.items():
            cpu.reg_write(reg, value)
        for i in range(16):
            cpu.reg_write(arm.UC_ARM_REG_Q0 + i, (i + 1) << 100)
        cpu.reg_write(arm.UC_ARM_REG_LR, end | 1)
        cpu.emu_start(entry | 1, end, count=10000)
        assert cpu.reg_read(arm.UC_ARM_REG_PC) == end, "kernel did not return"
        assert all(cpu.reg_read(reg) == value for reg, value in saved.items()), "ABI violation"
        q = [cpu.reg_read(arm.UC_ARM_REG_Q0 + i) for i in range(16)]
        assert not any(q[4:]), "uncleared q4-q15"
        q = q[:4]
        page = cpu.mem_read(writable, 4096)
        page[offset:offset + 256] = guard[offset:offset + 256]
        if mode == STREAM:
            q = [int.from_bytes(page[i:i + 16], "little") for i in range(pos, pos + 128, 16)]
            page[pos:pos + 128] = guard[pos:pos + 128]
        assert page == guard, "out-of-bounds kernel write"
        return [tuple((v >> (32 * lane)) & MASK for v in q) for lane in range(4)]

    return run


def nist_vectors():
    # Layout shared with tests/support/sha256_cavp.rs. Python advances to the
    # last input of each Monte Carlo group. The kernel checks the final block.
    with (APP / "target/experiments/nist/host/src/sha256_cavp.bin").open("rb") as f:
        for count in (129, 1025):
            for _ in range(count):
                bits, = unpack(">H", f.read(2))
                yield bits, f.read((bits + 7) // 8), f.read(32)
            seed = f.read(32)
            for _ in range(100):
                a = b = c = seed
                for _ in range(999):
                    a, b, c = b, c, hashlib.sha256(a + b + c).digest()
                seed = f.read(32)
                yield 768, a + b + c, seed
        assert not f.read(1), "unexpected fixture data"


def check_nist(run):
    for case, (bits, data, expected) in enumerate(nist_vectors()):
        msg = bytearray(data)
        if bits % 8:
            msg[-1] |= 128 >> (bits % 8)
        else:
            assert hashlib.sha256(data).digest() == expected
            msg.append(128)
        msg.extend(bytes((56 - len(msg)) % 64) + pack(">Q", bits))
        state, streamed = IV, [IV] * 4
        for pos in range(0, len(msg) - 64, 64):
            block = msg[pos:pos + 64]
            state = compress(state, block)
            streamed = run(streamed, [block] * 4, STREAM, case)
            assert streamed == [state] * 4, ("streaming midstate", case, pos)
        last = bytes(msg[-64:])
        assert pack(">8I", *compress(state, last)) == expected
        for mode in MODES:
            # Distinct filler blocks expose lane swaps and broadcasts.
            blocks = [last] + [bytes([v]) * 64 for v in (0x55, 0xaa, 0xcc)]
            for lane in range(4):
                got = run(streamed, blocks, mode, case)[lane]
                words = 8 if mode == STREAM else 4
                assert pack(f">{words}I", *got) == expected[:4 * words], (case, lane, mode)
                blocks = blocks[-1:] + blocks[:-1]
    print("PASS 1,354 NIST results in all lanes and modes, including full streaming states")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--nist", action="store_true", help="use the fixture from tools/check_sha256.py")
    run_args = parser.parse_args()
    run = kernel(run_args.elf)
    rng = random.Random(421)
    for mode in MODES:
        for case in range(96):
            states = [unpack(">8I", rng.randbytes(32)) for _ in range(4)]
            if mode != STREAM:
                states = [states[0]] * 4
            blocks = [rng.randbytes(64) for _ in range(4)]
            if case == 0:
                states, blocks = [(MASK,) * 8] * 4, [bytes([0xff]) * 64] * 4
            words = 8 if mode == STREAM else 4
            expected = [compress(s, b)[:words] for s, b in zip(states, blocks)]
            assert run(states, blocks, mode, case) == expected, (mode, case)
    print("PASS 288 four-lane batches against scalar, ABI, bounds, stack and register checks")
    if run_args.nist:
        check_nist(run)


if __name__ == "__main__":
    main()

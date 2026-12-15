// SPDX-FileCopyrightText: 2026 Foundation Devices, Inc. <hello@foundation.xyz>
// SPDX-License-Identifier: MIT

// Four independent SHA-256 blocks in Thumb-2 NEON. Private calling
// convention with neon::arm_block. r2 points to a writable 16-vector
// schedule. r4 points to the 64 round constants. r3 selects the mode.
//   0  r0 and r1 point to the same eight initial words.
//   5  r0 points to eight initial words, r1 to eight working vectors
//      after round 4 with W[4] omitted. Add W[4] before round 5.
//   8  r0 holds the address of eight writable chaining vectors, updated
//      with all eight sums. r1 is unused on entry.
// Returns four digest vectors in q0-q3. Clears q4-q15. No stack accesses.
// q0-q7 rotate as a-h. q8-q15 hold temporaries and the current W and K.
// The caller owns the rolling schedule and erases it after the last block.
.syntax unified
.fpu neon
.thumb
.pushsection .text.shrincs_sha256x4_regs,"ax",%progbits
.p2align 4
.global shrincs_sha256x4_regs
.hidden shrincs_sha256x4_regs
.type shrincs_sha256x4_regs,%function

// r2 points at the 16-vector ring. Fixed offsets avoid masks in the loop.
.macro loadw lo,hi,i
    add.w r1, r2, #((\i) & 15)*16
    vld1.32 {\lo, \hi}, [r1]
.endm

// Retain W[i-2] and W[i-1] in q14 and q15, alternating each round.
// Expand W[i] = W[i-16] + sigma0(W[i-15]) + W[i-7] + sigma1(W[i-2]).
// The assembler uses i=16..31 only for the first expansion of chain
// blocks. Their first four slots contain AddressPrefix.schedule, and
// slots 10..14 stand for zero and must never be read. All generic blocks
// use i=32..47 modulo 16, so they always evaluate the entire formula.
.macro expand i,y,lo,hi
    .set .Lsigma0, ((\i >= 19) && (\i < 25)) || (\i > 29)
    .set .Lsigma1, (\i == 18) || (\i >= 20)
    .set .Lminus7, (\i == 16) || (\i > 21)
    .set .Lminus16, (\i < 26) || (\i > 30)
    .if .Lsigma0
        loadw d16,d17,(\i+1)
    .endif
    .if !.Lminus16
        loadw d26,d27,(\i+9)
        add.w r1, r2, #((\i) & 15)*16
    .else
        .if .Lminus7
            loadw d24,d25,(\i+9)
        .endif
        loadw d26,d27,\i
    .endif
    .if .Lsigma0
        vshl.i32 q9, q8, #25
        vshl.i32 q10, q8, #14
        vshr.u32 q11, q8, #3
    .endif
    .if .Lminus7 && .Lminus16
        vadd.i32 q13, q13, q12
    .endif
    .if .Lsigma0
        vsri.32 q9, q8, #7
        vsri.32 q10, q8, #18
    .endif
    .if .Lsigma1
        vshl.i32 q8, \y, #15
        vshl.i32 q12, \y, #13
    .endif
    .if .Lsigma0
        veor q9, q9, q10
    .endif
    .if .Lsigma1
        vshr.u32 q10, \y, #10
        vsri.32 q8, \y, #17
        vsri.32 q12, \y, #19
    .endif
    .if .Lsigma0
        veor q9, q9, q11
    .endif
    .if .Lsigma1
        veor q8, q8, q12
    .endif
    .if .Lsigma0
        vadd.i32 q13, q13, q9
    .endif
    vld1.32 {d24[],d25[]}, [r4]!
    .if !.Lsigma1
        vmov \y, q13
    .else
        veor q8, q8, q10
        vadd.i32 \y, q13, q8
    .endif
    vst1.32 {\lo,\hi}, [r1]
.endm

// Only d and h change. The next invocation renames these e and a.
.macro step i,a,b,c,d,e,f,g,h,zero=0
    .if \i < 16
        .if !\zero
            loadw d26,d27,\i
        .endif
        vld1.32 {d24[],d25[]}, [r4]!
    .elseif (\i & 1)
        expand \i,q15,d30,d31
    .else
        expand \i,q14,d28,d29
    .endif
    vshl.i32 q8, \e, #26
    vshl.i32 q9, \e, #21
    vshl.i32 q10, \e, #7
    vmov q11, \e
    vsri.32 q8, \e, #6
    vsri.32 q9, \e, #11
    vsri.32 q10, \e, #25
    vbsl q11, \f, \g
    .if \i < 16
        .if !\zero
            vadd.i32 q12, q12, q13
        .endif
    .elseif (\i & 1)
        vadd.i32 q12, q12, q15
    .else
        vadd.i32 q12, q12, q14
    .endif
    veor q8, q8, q9
    vadd.i32 \h, \h, q11
    vshl.i32 q13, \a, #30
    vshl.i32 q11, \a, #19
    vshl.i32 q9, \a, #10
    veor q8, q8, q10
    vadd.i32 \h, \h, q12
    vsri.32 q13, \a, #2
    vsri.32 q11, \a, #13
    vsri.32 q9, \a, #22
    veor q10, \a, \b
    vadd.i32 \h, \h, q8
    veor q13, q13, q11
    vbsl q10, \c, \a
    vadd.i32 \d, \d, \h
    veor q13, q13, q9
    vadd.i32 \h, \h, q10
    vadd.i32 \h, \h, q13
.endm

.macro first4 i
    step (\i+0), q0,q1,q2,q3,q4,q5,q6,q7
    step (\i+1), q7,q0,q1,q2,q3,q4,q5,q6
    step (\i+2), q6,q7,q0,q1,q2,q3,q4,q5
    step (\i+3), q5,q6,q7,q0,q1,q2,q3,q4
.endm
.macro last4 i
    step (\i+4), q4,q5,q6,q7,q0,q1,q2,q3
    .if \i == 0
.Lafter5:
    .endif
    step (\i+5), q3,q4,q5,q6,q7,q0,q1,q2
    step (\i+6), q2,q3,q4,q5,q6,q7,q0,q1
    step (\i+7), q1,q2,q3,q4,q5,q6,q7,q0
.endm

.macro prefix5 chain
    // At entry to round 5, q3 and q7 are a and e. Both get the actual
    // message word, omitted when constructing the shared prefix.
    vld1.32 {d6-d9}, [r1]!
    vld1.32 {d10-d13}, [r1]!
    vld1.32 {d14-d15}, [r1]!
    vld1.32 {d0-d3}, [r1]!
    vld1.32 {d4-d5}, [r1]
    .if !\chain
        loadw d16,d17,4
    .endif
    add.w r4,r4,#20
    vadd.i32 q3,q3,q8
    vadd.i32 q7,q7,q8
.endm

.thumb_func
shrincs_sha256x4_regs:
    mov r12,r3
    cmp r3,#8
    bne .Lshared
    mov r1,r0
    vld1.32 {d0-d3}, [r1]!
    vld1.32 {d4-d7}, [r1]!
    vld1.32 {d8-d11}, [r1]!
    vld1.32 {d12-d15}, [r1]
    b .Lstart
.Lshared:
    cmp r3,#0
    beq .Linitial
    prefix5 0
    b .Lafter5
.Linitial:
    vld1.32 {d0[],d1[]}, [r1]!
    vld1.32 {d2[],d3[]}, [r1]!
    vld1.32 {d4[],d5[]}, [r1]!
    vld1.32 {d6[],d7[]}, [r1]!
    vld1.32 {d8[],d9[]}, [r1]!
    vld1.32 {d10[],d11[]}, [r1]!
    vld1.32 {d12[],d13[]}, [r1]!
    vld1.32 {d14[],d15[]}, [r1]
.Lstart:
    first4 0
    last4 0
    first4 8
    last4 8
    loadw d28,d29,14
    loadw d30,d31,15
    movs r3,#3
    b.w .Lexpand
.Lfixed:
    // Chain-specific first expansion, then two full passes around the ring.
    first4 16
    last4 16
    first4 24
    last4 24
    movs r3,#2
.Lexpand:
    first4 32
    last4 32
    first4 40
    last4 40
    subs r3, #1
    bne .Lexpand

    cmp r12,#8
    bne .Lshort
    mov r1,r0
    vld1.32 {d16-d19}, [r1]!
    vld1.32 {d20-d23}, [r1]!
    vld1.32 {d24-d27}, [r1]!
    vld1.32 {d28-d31}, [r1]
    vadd.i32 q0,q0,q8
    vadd.i32 q1,q1,q9
    vadd.i32 q2,q2,q10
    vadd.i32 q3,q3,q11
    vadd.i32 q4,q4,q12
    vadd.i32 q5,q5,q13
    vadd.i32 q6,q6,q14
    vadd.i32 q7,q7,q15
    vst1.32 {d0-d3}, [r0]!
    vst1.32 {d4-d7}, [r0]!
    vst1.32 {d8-d11}, [r0]!
    vst1.32 {d12-d15}, [r0]
    b .Lwipe
.Lshort:
    // Only the first four independent feed-forward sums are returned.
    vld1.32 {d16[],d17[]}, [r0]!
    vld1.32 {d18[],d19[]}, [r0]!
    vld1.32 {d20[],d21[]}, [r0]!
    vld1.32 {d22[],d23[]}, [r0]
    vadd.i32 q0,q0,q8
    vadd.i32 q1,q1,q9
    vadd.i32 q2,q2,q10
    vadd.i32 q3,q3,q11
    cmp r12,#16
    bhs.w .Lnext_chain
.Lwipe:
    .irp q,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15
        veor \q,\q,\q
    .endr
    bx lr
.size shrincs_sha256x4_regs,.-shrincs_sha256x4_regs

// Four WOTS chains (mode 16) or four FORS leaves (mode 18).
// r0 initial, r1 PRF prefix, r2 schedule, r3 mode, r4 K, r5 hash prefix,
// r10 indices, r8 seed. Keep intermediate outputs in q0-q3 and jump
// back from .Lshort. Only public tips return to Rust via .Lwipe.
.p2align 4
.global shrincs_chain4
.hidden shrincs_chain4
.type shrincs_chain4,%function
.thumb_func
shrincs_chain4:
    mov r12,r3
    vld1.8 {d8-d9}, [r8]
    // r8 counts iterations in the high halfword, ready for W[5].
    // WOTS runs 16 compressions. FORS uses just the last two slots,
    // with the leaf index in the address on both passes.
    cmp r12,#18
    ite eq
    moveq.w r8,#0xe0000
    movne.w r8,#0
    vrev32.8 q4,q4
    vdup.32 q0,d8[0]
    vdup.32 q1,d8[1]
    vdup.32 q2,d9[0]
    vdup.32 q3,d9[1]
    b .Lchain
.Lnext_chain:
    cmp r8,#0xf0000
    beq.w .Lwipe
    add.w r8,r8,#0x10000
    // Undo the feed-forward pointer increments and rewind K.
    sub.w r0,r0,#12
    sub.w r4,r4,#256
    mov r1,r5
.Lchain:
    // Read the four vectors of schedule terms from AddressPrefix.
    add.w r3,r1,#144
    add.w r1,r1,#16
    vld1.32 {d8-d11}, [r3]!
    vld1.32 {d12-d15}, [r3]
    vld1.32 {d16-d17}, [r10]
    cmp r12,#18
    beq .Lfors_leaf
.Lwots:
    // PRF and step zero use the same step field, with distinct prefixes.
    subs.w r3,r8,#0x10000
    it cc
    movcc r3,#0
    vshl.i32 q8,q8,#16
    vdup.32 q9,r3
    b .Lpayload
.Lfors_leaf:
    vshl.i32 q9,q8,#16
    vshr.u32 q8,q8,#16
.Lpayload:
    mov r3,r2
    vst1.32 {d8-d11}, [r3]!
    vst1.32 {d12-d15}, [r3]!
    vshl.i32 q10,q0,#16
    vshl.i32 q11,q1,#16
    vshl.i32 q12,q2,#16
    vshl.i32 q13,q3,#16
    vmov.i32 q14,#0x8000
    vsri.32 q9,q0,#16
    vsri.32 q10,q1,#16
    vsri.32 q11,q2,#16
    vsri.32 q12,q3,#16
    vorr q13,q13,q14
    vst1.32 {d16-d19}, [r3]!
    vst1.32 {d20-d23}, [r3]!
    vst1.32 {d24-d27}, [r3]!
    // W[10] through W[14] are zero. Skip their loads, stores and additions.
    // W[15] counts the 64-byte seed block, 22-byte address and 16-byte input.
    vmov.i32 q14,#0
    vmov.i32 q15,#0x300
    add.w r3,r2,#240
    vorr.i32 q15,#0x30
    vst1.32 {d30-d31}, [r3]
    prefix5 1
    step 5, q3,q4,q5,q6,q7,q0,q1,q2
    step 6, q2,q3,q4,q5,q6,q7,q0,q1
    step 7, q1,q2,q3,q4,q5,q6,q7,q0
    step 8, q0,q1,q2,q3,q4,q5,q6,q7
    step 9, q7,q0,q1,q2,q3,q4,q5,q6
    step 10, q6,q7,q0,q1,q2,q3,q4,q5,1
    step 11, q5,q6,q7,q0,q1,q2,q3,q4,1
    step 12, q4,q5,q6,q7,q0,q1,q2,q3,1
    step 13, q3,q4,q5,q6,q7,q0,q1,q2,1
    step 14, q2,q3,q4,q5,q6,q7,q0,q1,1
    step 15, q1,q2,q3,q4,q5,q6,q7,q0
    b.w .Lfixed
.size shrincs_chain4,.-shrincs_chain4
.purgem prefix5
.purgem first4
.purgem last4
.purgem step
.purgem loadw
.purgem expand
.popsection

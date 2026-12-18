#!/usr/bin/env python3
"""Stage-2 producer adapted from the supplied batch_gen_stage2.py.

Every sign, Turing count and band enclosure must be checked in Lean.
The two Turing buffers undergo the same geometric coverage checks as the
target intervals. Inner windows are glued without duplicating an aggregate
window, and an unprocessed remainder is never silently dropped.
"""
import json
from emit_q40 import emit_q40
from fast_windows import FastWindows
import argparse
import math
import time
from dataclasses import dataclass
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Dict, List, Optional, Tuple

getcontext().prec = 80

TWO_PI_DEC = Decimal("6.28318530717958647692528676655900576839433879875021164194989")
PI_DEC = TWO_PI_DEC / Decimal(2)
TWO_PI_F = 2.0 * math.pi

# Exact OSFFTKernel constants (bit-for-bit identical to Opt/OSFFTKernel.lean)
B48 = 1 << 60
B48_2 = 2 * B48
B48_SQ_PLUS_Q = (1 << 120) + (1 << 108)
B48_Q48 = 1 << 108
Q48 = 1 << 48
B48_ONE = B48 + Q48
Q80 = 1 << 80
Q96 = 1 << 96
Q128 = 1 << 128

def configure_precision(bits: int):
    global PRECISION, QSHIFT, DSHIFT, KRON_SUB, KRON_SLOT, SUB_MASK, SLOT_MASK
    global KRON_BA, KRON_BC, KRON_LO_A, KRON_LO_C, KRON_HI_A, KRON_HI_C
    global ZERO_A_SLOT, DECODE_BIAS
    if bits not in (30,40):
        raise ValueError(bits)
    PRECISION = bits
    QSHIFT,DSHIFT = 48-bits,2*bits-48
    KRON_SUB = 2*bits+28
    KRON_SLOT = 3*KRON_SUB
    SUB_MASK = (1 << KRON_SUB)-1
    SLOT_MASK = (1 << KRON_SLOT)-1
    center = B48 >> QSHIFT
    KRON_BA,KRON_BC = 64 << bits,2 << bits
    KRON_LO_A,KRON_HI_A = center-KRON_BA,center+KRON_BA
    KRON_LO_C,KRON_HI_C = center-KRON_BC,center+KRON_BC
    ZERO_A_SLOT = KRON_BA + (KRON_BA << KRON_SUB)
    DECODE_BIAS = B48 << DSHIFT


configure_precision(30)

STEP_PI128_96N = 1944551666501805353363452692
INV_STEP_PI128_96N = 3228045746235693038907713516669
INV6_48N = 46912496118443
INV24_48N = 11728124029611
INV120_48N = 2345624805922
TWO_PI_Q96 = 497805226624462170461043889244

SMALL_LOGS_96 = {
    2: 54916777467707473351141471128, 3: 87041032946764879767665216853,
    5: 127512808482947240738988467478, 7: 154170885527510703318127384271,
    11: 189980836365455518885312199061, 13: 203216224533820523568940310292,
    17: 224470287260468208355274622744, 19: 233282489954733330934590005870,
    23: 248419445302170508208679951947, 29: 266784661251772981523965533707,
    31: 272068496308853448385427162894,
}

COS_SIN_TAB64 = [
    (281474976710656, 0), (281390201710184, 6907741726938), (281135927774060, 13811322488556), (280712308067394, 20706583825946),
    (280119597762857, 27589372291508), (279358153886975, 34455541950835), (278428435105065, 41300956880066), (277331001444957, 48121493657216),
    (276066513959654, 54913043845964), (274635734329132, 61671516470431), (273039524401543, 68392840479422), (271278845674059, 75072967198682),
    (269354758713711, 81707872769660), (267268422518537, 88293560573336), (265021093819447, 94826063637631), (262614126323218, 101301447026966),
    (260048969897066, 107715810212518), (257327169695306, 114065289421750), (254450365228604, 120346059965811), (251420289376400, 126554338543377),
    (248238767343086, 132686385519577), (244907715558569, 138738507178603), (241429140523890, 144707057948671), (237805137602576, 150588442597977),
    (234037889758477, 156379118400326), (230129666240828, 162075597269143), (226082821217338, 167674447858562), (221899792356128, 173172297630342),
    (217583099357370, 178565834885359), (213135342435515, 183851810758447), (208559200753021, 189027041175397), (203857430806525, 194088408770919),
    (199032864766430, 199032864766430), (194088408770919, 203857430806525), (189027041175397, 208559200753021), (183851810758447, 213135342435515),
    (178565834885359, 217583099357370), (173172297630342, 221899792356128), (167674447858562, 226082821217338), (162075597269143, 230129666240828),
    (156379118400326, 234037889758477), (150588442597977, 237805137602576), (144707057948671, 241429140523890), (138738507178603, 244907715558569),
    (132686385519577, 248238767343086), (126554338543377, 251420289376400), (120346059965811, 254450365228604), (114065289421750, 257327169695306),
    (107715810212518, 260048969897066), (101301447026966, 262614126323218), (94826063637631, 265021093819447), (88293560573336, 267268422518537),
    (81707872769660, 269354758713711), (75072967198682, 271278845674059), (68392840479422, 273039524401543), (61671516470431, 274635734329132),
    (54913043845964, 276066513959654), (48121493657216, 277331001444957), (41300956880066, 278428435105065), (34455541950835, 279358153886975),
    (27589372291508, 280119597762857), (20706583825946, 280712308067394), (13811322488556, 281135927774060), (6907741726938, 281390201710184),
]

# Tuned Gaussian-sinc tiers matching `SincTier` in `Opt/Stage2TopWindowGlue.lean`
def n48_add(x: int, y: int) -> int:
    return x + y - B48

def n48_sub(x: int, y: int) -> int:
    return x + B48 - y

def n48_neg(x: int) -> int:
    return B48_2 - x

def n48_mul(x: int, y: int) -> int:
    return ((x * y + B48_SQ_PLUS_Q) - ((x + y) << 60)) >> 48

def cn48_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    p1 = n48_mul(a[0], b[0])
    p2 = n48_mul(a[1], b[1])
    p3 = n48_mul(n48_add(a[0], a[1]), n48_add(b[0], b[1]))
    return (n48_sub(p1, p2), n48_sub(n48_sub(p3, p1), p2))

def scale_cn48(cs: Tuple[int, int], inv_sq48: int) -> Tuple[int, int]:
    s_b = B48 + inv_sq48
    return (n48_mul(cs[0], s_b), n48_mul(cs[1], s_b))

def cos_sin_pos48(x96: int) -> Tuple[int, int]:
    q = (x96 * INV_STEP_PI128_96N) >> 192
    q_adj = q if q * STEP_PI128_96N <= x96 else q - 1
    r96 = x96 - q_adj * STEP_PI128_96N
    r48 = r96 >> 48
    r2 = (r48 * r48) >> 48
    r4 = (r2 * r2) >> 48
    c0 = (Q48 - (r2 >> 1)) + ((r4 * INV24_48N) >> 48)
    r3 = (r48 * r2) >> 48
    r5 = (r48 * r4) >> 48
    s0 = (r48 - ((r3 * INV6_48N) >> 48)) + ((r5 * INV120_48N) >> 48)
    m256 = q_adj & 255
    quad = m256 >> 6
    tr, ti = COS_SIN_TAB64[m256 & 63]
    re_pos = (tr * c0 + B48_Q48 - ti * s0) >> 48
    im_pos = B48 + ((ti * c0 + tr * s0) >> 48)
    if quad == 0:
        return (re_pos, im_pos)
    if quad == 1:
        return (n48_neg(im_pos), re_pos)
    if quad == 2:
        return (n48_neg(re_pos), n48_neg(im_pos))
    return (im_pos, n48_neg(re_pos))

def cos_sin_neg48(x96: int) -> Tuple[int, int]:
    r, i = cos_sin_pos48(x96)
    return (r, n48_neg(i))

def direct_small_log96(n: int) -> int:
    acc = 0
    for _ in range(6):
        if n <= 1:
            return acc
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if n % p == 0:
                acc += SMALL_LOGS_96[p]
                n //= p
                break
    return acc

def log1p_inv96(m: int) -> int:
    steps = 8 if m >= 4096 else (12 if m >= 512 else (16 if m >= 64 else 20))
    p = Q96
    acc = 0
    for k in range(1, steps + 1):
        p //= m
        term = p // k
        if k & 1:
            acc += term
        else:
            acc -= term
    return acc


@dataclass
class OrderPackState:
    cur_chunk: int
    chunks_rev: List[int]
    sum_a_re: int
    sum_a_im: int
    l1_a: int

    @staticmethod
    def empty() -> "OrderPackState":
        return OrderPackState(0, [], 0, 0, 0)

    def copy(self) -> "OrderPackState":
        return OrderPackState(self.cur_chunk, list(self.chunks_rev), self.sum_a_re, self.sum_a_im, self.l1_a)

    def strip(self) -> "OrderPackState":
        return OrderPackState(self.cur_chunk, [], self.sum_a_re, self.sum_a_im, self.l1_a)

    def push_bin(self, sh: int, flush: bool, v: Tuple[int, int], pre: Tuple[int, int]) -> "OrderPackState":
        zr, zi = cn48_mul(v, pre)
        rr, ii = zr >> QSHIFT, zi >> QSHIFT
        if not (KRON_LO_A <= rr <= KRON_HI_A and KRON_LO_A <= ii <= KRON_HI_A):
            raise ValueError(f"push_bin out of Q{PRECISION} range: rr={rr}, ii={ii}")
        ar, ai = rr - KRON_LO_A, ii - KRON_LO_A
        abs_r = ar - KRON_BA if ar >= KRON_BA else KRON_BA - ar
        abs_i = ai - KRON_BA if ai >= KRON_BA else KRON_BA - ai
        slot = ar + (ai << KRON_SUB)
        ch = self.cur_chunk + (slot << sh)
        sr, si, l1 = self.sum_a_re + ar, self.sum_a_im + ai, self.l1_a + abs_r + abs_i
        if flush:
            return OrderPackState(0, [ch] + self.chunks_rev, sr, si, l1)
        return OrderPackState(ch, list(self.chunks_rev), sr, si, l1)

    def push_zero_bin(self, sh: int, flush: bool) -> "OrderPackState":
        ch = self.cur_chunk + (ZERO_A_SLOT << sh)
        sr, si = self.sum_a_re + KRON_BA, self.sum_a_im + KRON_BA
        if flush:
            return OrderPackState(0, [ch] + self.chunks_rev, sr, si, self.l1_a)
        return OrderPackState(ch, list(self.chunks_rev), sr, si, self.l1_a)


@dataclass
class PackBundle:
    k_idx: int
    slot_in_chunk: int
    sh_in_chunk: int
    chirp_z: Tuple[int, int]
    chirp_w: Tuple[int, int]
    sts: List[OrderPackState]

    @staticmethod
    def init(beta96: int) -> "PackBundle":
        return PackBundle(0, 0, 0, (B48_ONE, B48), cos_sin_neg48(beta96), [OrderPackState.empty() for _ in range(8)])

    def copy(self) -> "PackBundle":
        return PackBundle(self.k_idx, self.slot_in_chunk, self.sh_in_chunk, self.chirp_z, self.chirp_w, [s.copy() for s in self.sts])

    def strip(self) -> "PackBundle":
        return PackBundle(self.k_idx, self.slot_in_chunk, self.sh_in_chunk, self.chirp_z, self.chirp_w, [s.strip() for s in self.sts])

    def advance_chirp(self, beta96: int, step2_neg: Tuple[int, int]):
        kn, sn = self.k_idx + 1, self.slot_in_chunk + 1
        if sn == 64:
            return kn, 0, 0, cos_sin_neg48(beta96 * kn * kn), cos_sin_neg48(beta96 * (2 * kn + 1))
        if PRECISION == 40:
            return kn, sn, self.sh_in_chunk+KRON_SLOT, cos_sin_neg48(beta96*kn*kn), cos_sin_neg48(beta96*(2*kn+1))
        return kn, sn, self.sh_in_chunk + KRON_SLOT, cn48_mul(self.chirp_z, self.chirp_w), cn48_mul(self.chirp_w, step2_neg)

    def commit_bin(self, R: int, beta96: int, step2_neg: Tuple[int, int], cur: List[int]) -> "PackBundle":
        flush, sh, pre = (self.slot_in_chunk == 63), self.sh_in_chunk, self.chirp_z
        kn, sn, shn, zn, wn = self.advance_chirp(beta96, step2_neg)
        new_sts = [self.sts[r].push_bin(sh, flush, (cur[2 * r], cur[2 * r + 1]), pre) if r < R else self.sts[r].copy() for r in range(8)]
        return PackBundle(kn, sn, shn, zn, wn, new_sts)

    def commit_zero(self, R: int, beta96: int, step2_neg: Tuple[int, int]) -> "PackBundle":
        flush, sh = (self.slot_in_chunk == 63), self.sh_in_chunk
        kn, sn, shn, zn, wn = self.advance_chirp(beta96, step2_neg)
        new_sts = [self.sts[r].push_zero_bin(sh, flush) if r < R else self.sts[r].copy() for r in range(8)]
        return PackBundle(kn, sn, shn, zn, wn, new_sts)


@dataclass
class SieveState:
    n: int
    prev_lg: int
    k_rem: int
    uk96: int
    nonempty: bool
    cur: List[int]
    pb: PackBundle

    def copy(self) -> "SieveState":
        return SieveState(self.n, self.prev_lg, self.k_rem, self.uk96, self.nonempty, list(self.cur), self.pb.copy())

    def strip(self) -> "SieveState":
        return SieveState(self.n, self.prev_lg, self.k_rem, self.uk96, self.nonempty, list(self.cur), self.pb.strip())


def bin_acc_add_term(cur: List[int], R: int, x48: int, rot: Tuple[int, int]) -> List[int]:
    out = list(cur)
    ar, ai = rot
    for r in range(R):
        out[2 * r] = n48_add(out[2 * r], ar)
        out[2 * r + 1] = n48_add(out[2 * r + 1], ai)
        if r + 1 < R:
            ar, ai = n48_mul(ar, x48), n48_mul(ai, x48)
    return out


def sieve_direct_step_inplace(st: SieveState, tc_num: int, t_shift: int, R: int, beta96: int,
                              step2_neg: Tuple[int, int], du96: int, max_gap96: int, inv_half_du48: int) -> None:
    n = st.n
    if n == 1:
        lg, rot = 0, (B48_ONE, B48)
    else:
        lg = direct_small_log96(n) if n <= 32 else (st.prev_lg + log1p_inv96(n - 1))
        inv_sq48 = Q96 // math.isqrt(n << 96)
        ang96 = (tc_num * lg) >> t_shift
        rot = scale_cn48(cos_sin_neg48(ang96), inv_sq48)
    # advanceBinPack
    while not (lg <= st.uk96 + max_gap96 and st.uk96 <= lg + max_gap96):
        if st.k_rem == 0:
            raise ValueError(f"Bin overflow at n={n}, lg={lg}, uk96={st.uk96}")
        if st.nonempty:
            st.pb = st.pb.commit_bin(R, beta96, step2_neg, st.cur)
        else:
            st.pb = st.pb.commit_zero(R, beta96, step2_neg)
        st.k_rem -= 1
        st.uk96 += du96
        st.nonempty = False
        st.cur = [B48] * 16
    if st.uk96 <= lg:
        x48 = B48 + (((lg - st.uk96) * inv_half_du48) >> 96)
    else:
        x48 = B48 - (((st.uk96 - lg) * inv_half_du48) >> 96)
    st.cur = bin_acc_add_term(st.cur, R, x48, rot)
    st.n += 1
    st.prev_lg = lg
    st.nonempty = True


def sieve_direct_finish(st: SieveState, R: int, beta96: int, step2_neg: Tuple[int, int]) -> PackBundle:
    pb = st.pb.commit_bin(R, beta96, step2_neg, st.cur) if st.nonempty else st.pb.commit_zero(R, beta96, step2_neg)
    for _ in range(st.k_rem):
        pb = pb.commit_zero(R, beta96, step2_neg)
    return pb


def pack_bottom_up(sh: int, xs: List[int]) -> int:
    cur = list(xs)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            if i + 1 < len(cur):
                nxt.append(cur[i] + (cur[i + 1] << sh))
            else:
                nxt.append(cur[i])
        cur = nxt
        sh <<= 1
    return cur[0] if cur else 0


def build_bluestein_core(alpha96: int, K: int, M: int, c_idx: int) -> Tuple[int, Tuple[int, int], List[int], int, int]:
    beta96 = alpha96 >> 1
    step2_neg = cos_sin_neg48(alpha96)
    step2_pos = cos_sin_pos48(alpha96)
    L = K + M - 1
    offset = c_idx + K - 1
    chunks: List[int] = []
    j = 0
    while j < L:
        blk = min(64, L - j)
        d_abs = j - offset if j >= offset else offset - j
        z = cos_sin_pos48(beta96 * d_abs * d_abs)
        w = cos_sin_pos48(beta96 * (2 * d_abs + 1)) if j >= offset else cos_sin_neg48(beta96 * (2 * d_abs - 1))
        ch = 0
        sh = 0
        for a in range(blk):
            if PRECISION == 40:
                z = cos_sin_pos48(beta96*(j+a-offset)**2)
            rr, ii = z[0] >> QSHIFT, z[1] >> QSHIFT
            assert KRON_LO_C <= rr <= KRON_HI_C and KRON_LO_C <= ii <= KRON_HI_C
            slot = (rr - KRON_LO_C) + ((ii - KRON_LO_C) << KRON_SUB)
            ch += slot << sh
            sh += KRON_SLOT
            if PRECISION == 30:
                z = cn48_mul(z, w)
                w = cn48_mul(w, step2_pos)
        chunks.append(ch)
        j += blk
    p_conv = pack_bottom_up(64 * KRON_SLOT, chunks)
    ones_k = ((1 << (K * KRON_SLOT)) - 1) // SLOT_MASK
    w_conv = ones_k * p_conv
    return beta96, step2_neg, chunks, p_conv, w_conv


def zpow48_hi(z48: int, R: int, acc: int = Q48) -> int:
    for _ in range(R):
        acc = ((acc * z48) >> 48) + 1
    return acc


def decode_slot_cn48(k_ba_bc2: int, s_r: int, s_i: int, w_re: int, w_im: int, raw: int) -> Tuple[int, int]:
    rr = raw & SUB_MASK
    ri = (raw >> KRON_SUB) & SUB_MASK
    ii = raw >> (2*KRON_SUB)
    c_re = (rr - ii + (s_i-s_r)*KRON_BC + (w_im-w_re)*KRON_BA + DECODE_BIAS)
    c_im = (ri + k_ba_bc2 + DECODE_BIAS - (s_r+s_i)*KRON_BC - (w_re+w_im)*KRON_BA)
    assert min(c_re,c_im)>=0
    return c_re >> DSHIFT, c_im >> DSHIFT


def extract_combine_orders(sh_bits: int, k_ba_bc2: int, w_re: int, w_im: int,
                           z_neg: bool, z_mag48: int, bigs: List[int], sums: List[Tuple[int, int]]) -> Tuple[int, int]:
    s_neg = False
    s_mag = Q48
    acc_re, acc_im = B48, B48
    for r, (big, (sr, si)) in enumerate(zip(bigs, sums)):
        raw = (big >> sh_bits) & SLOT_MASK
        cr, ci = decode_slot_cn48(k_ba_bc2, sr, si, w_re, w_im, raw)
        s_b = (B48 - s_mag) if s_neg else (B48 + s_mag)
        mod4 = r & 3
        if mod4 == 0:
            dr, di = n48_mul(s_b, cr), n48_mul(s_b, ci)
        elif mod4 == 1:
            dr, di = n48_mul(s_b, ci), n48_neg(n48_mul(s_b, cr))
        elif mod4 == 2:
            dr, di = n48_neg(n48_mul(s_b, cr)), n48_neg(n48_mul(s_b, ci))
        else:
            dr, di = n48_neg(n48_mul(s_b, ci)), n48_mul(s_b, cr)
        acc_re, acc_im = n48_add(acc_re, dr), n48_add(acc_im, di)
        s_mag = ((s_mag * z_mag48) >> 48) // (r + 1)
        s_neg = (s_neg != z_neg)
    return (acc_re, acc_im)


def finalize_pb_and_grid(t0_num: int, h_num: int, t_shift: int, M: int, K: int, c_idx: int,
                         nu: int, R: int, du_num: int, du_shift: int, max_gap80: int,
                         p_conv: int, w_conv: int, pb: PackBundle, *, head_only=False):
    """Run exact Kronecker convolution for all R orders and extract exact CN48 centered S_tilde(t_m)."""
    has_partial = (pb.slot_in_chunk != 0)
    bigs: List[int] = []
    sums: List[Tuple[int, int]] = []
    max_l1 = 0
    max_conv_err48 = 84992 if PRECISION == 40 else 0
    for r in range(R):
        st = pb.sts[r]
        chunks = ([st.cur_chunk] + st.chunks_rev) if has_partial else list(st.chunks_rev)
        chunks.reverse()
        pk_a = pack_bottom_up(64 * KRON_SLOT, chunks)
        bigs.append(pk_a * p_conv)
        sums.append((st.sum_a_re, st.sum_a_im))
        max_l1 = max(max_l1, st.l1_a)
        if PRECISION == 40:
            conv_err48 = 4*(st.l1_a >> 32) + 2*K*256 + 1024
        else:
            conv_err48 = ((st.l1_a * 29) >> 12) + ((st.l1_a * 31) >> 20) + (2 * K * (1 << 18)) + 1024
        max_conv_err48 = max(max_conv_err48, conv_err48)

    h96 = h_num << (96 - t_shift)
    du96 = du_num << (96 - du_shift)
    half_du96 = du96 >> 1
    alpha96 = (du96 * h96) >> 96
    half_alpha96 = alpha96 >> 1
    max_gap96 = max_gap80 << 16
    tc_num = t0_num + c_idx * h_num
    tc_int = tc_num >> t_shift
    max_delta_idx = max(c_idx, (M - 1) - c_idx)
    max_gap_z48 = (((h96 * max_delta_idx) * max_gap96) >> 144) + 2
    z_pow_hi = zpow48_hi(max_gap_z48, R, Q48)
    taylor_rad48 = ((4 * (math.isqrt(nu) + 1) * z_pow_hi) // math.factorial(R)) + 4
    sieve_err48 = (nu << 12) + (((tc_int * nu) * (math.isqrt(nu) + 1)) >> 38) + 4096
    base_err48 = taylor_rad48 + 6 * max_conv_err48 + sieve_err48
    raw_err48 = (base_err48 + 1) >> 1
    eps_grid48 = raw_err48 + 8
    k_ba_bc2 = 2 * K * KRON_BA * KRON_BC

    log_nu_dec = Decimal(nu).ln()
    t0_dec = Decimal(t0_num) / Decimal(1 << t_shift)
    h_dec = Decimal(h_num) / Decimal(1 << t_shift)
    du_half_dec = Decimal(half_du96) / Decimal(Q96)
    beta_dec = Decimal(half_alpha96) / Decimal(Q96)

    s_grid: List[Tuple[int, int]] = []
    z_vals: List[float] = []
    for m in range(M):
        slot = m + (K - 1)
        sh_bits = slot * KRON_SLOT
        w_raw = (w_conv >> sh_bits) & SLOT_MASK
        w_re, w_im = w_raw & SUB_MASK, w_raw >> KRON_SUB
        d_neg = (m < c_idx)
        d_abs = (c_idx - m) if d_neg else (m - c_idx)
        z_mag48 = ((h96 * d_abs) * half_du96) >> 144
        raw_r, raw_i = extract_combine_orders(sh_bits, k_ba_bc2, w_re, w_im, d_neg, z_mag48, bigs, sums)
        # Rotate rawC by exp(i * ((log nu / 2) * t_m - (z_m + beta * d^2)))
        t_m_dec = t0_dec + Decimal(m) * h_dec
        d_int = m - c_idx
        delta_dec = Decimal(d_int) * h_dec
        phi_dec = (log_nu_dec / Decimal(2)) * t_m_dec - (delta_dec * du_half_dec + beta_dec * Decimal(d_int * d_int))
        phi_mod = float(phi_dec - (phi_dec / TWO_PI_DEC).to_integral_value() * TWO_PI_DEC)
        c_p, s_p = math.cos(phi_mod), math.sin(phi_mod)
        rr_f, ri_f = (raw_r - B48) / float(Q48), (raw_i - B48) / float(Q48)
        sr_f = c_p * rr_f - s_p * ri_f
        si_f = s_p * rr_f + c_p * ri_f
        s_grid.append((B48 + int(round(sr_f * Q48)), B48 + int(round(si_f * Q48))))

        if head_only:
            continue
        rot_ph_dec = (th_mod_dec(t_m_dec) - (log_nu_dec / Decimal(2)) * t_m_dec)
        rot_mod = float(rot_ph_dec - (rot_ph_dec / TWO_PI_DEC).to_integral_value() * TWO_PI_DEC)
        # Only the sign endpoints have to be in the same RS band.
        # The padded complex grid is a polynomial for the chosen nu.
        if int((t_m_dec/TWO_PI_DEC).sqrt()) != nu:
            z_vals.append(0.0)
            continue
        _, corr_val = rs_correction_c0(t_m_dec, nu)
        z_vals.append(2.0 * (math.cos(rot_mod) * sr_f - math.sin(rot_mod) * si_f) + corr_val)

    return {
        "s_grid": s_grid, "z_vals": z_vals, "raw_err48": raw_err48,
        "eps_grid48": eps_grid48, "base_err48": base_err48,
        "max_l1": max_l1, "max_conv_err48": max_conv_err48,
        "taylor48": taylor_rad48, "sieve48": sieve_err48,
    }


def rs_theta_dec(t: Decimal) -> Decimal:
    u = t / TWO_PI_DEC
    inv_t = Decimal(1) / t
    inv_t3 = inv_t * inv_t * inv_t
    inv_t5 = inv_t3 * inv_t * inv_t
    return (t / Decimal(2)) * (u.ln() - Decimal(1)) - PI_DEC / Decimal(8) + inv_t / Decimal(48) + Decimal(7) * inv_t3 / Decimal(5760) + Decimal(31) * inv_t5 / Decimal(80640)


def th_mod_dec(t: Decimal) -> Decimal:
    th = rs_theta_dec(t)
    return th - (th / TWO_PI_DEC).to_integral_value() * TWO_PI_DEC


def rs_theta_mod2pi(t: Decimal) -> float:
    return float(th_mod_dec(t))


def eval_c0(p: float) -> float:
    d = math.cos(TWO_PI_F * p)
    if abs(d) < 1e-4:
        u = p - (0.25 if p < 0.5 else 0.75)
        s = 1.0 if p < 0.5 else -1.0
        if abs(u) < 1e-10:
            return 0.5 * (1.0 - 2.0 * s * u)
        return math.sin(TWO_PI_F * (u * u - 0.5 * s * u)) / (-s * math.sin(TWO_PI_F * u))
    return math.cos(TWO_PI_F * (p * p - p - 0.0625)) / d


def rs_correction_c0(t_dec: Decimal, nu_expected: Optional[int] = None) -> Tuple[int, float]:
    T = t_dec / TWO_PI_DEC
    u = T.sqrt()
    nu = int(u)
    if nu_expected is not None:
        assert nu == nu_expected, f"nu mismatch at t={t_dec}: {nu} != {nu_expected}"
    p = float(u - Decimal(nu))
    c0 = eval_c0(p)
    t_m14 = float(T) ** (-0.25)
    sgn = -1.0 if (nu % 2 == 0) else 1.0
    return nu, sgn * t_m14 * c0


def gauss_sinc(sig: float, x: float) -> float:
    if abs(x) < 1e-14:
        return 1.0
    px = math.pi * x
    return math.exp(-(x * x) / (2.0 * sig * sig)) * (math.sin(px) / px)


def grid_candidates(gl, gh, t0, h, nu, samples, rate, poly16=False, first_order=False):
    """Untrusted sign search on the same complex samples used by Lean.

    Use local coordinates so that the ulp of a float at large absolute height
    never limits a bisection. Neither the scan rate nor a guessed initial count
    is a mathematical premise. A missed pair must fail independent Turing checks.
    """
    if rate < 16 or rate > 8192:
        raise ValueError("Choose 16 <= --scan-rate <= 8192")
    t = Decimal(gl)
    log_nu = Decimal(nu).ln()
    phase = rs_theta_dec(t) - log_nu*t/2
    phi0 = float(phase % TWO_PI_DEC)
    phi1 = float(((t/TWO_PI_DEC).ln()-log_nu)/2)
    u0 = float((t-t0)/h)
    inv_h = 1/float(h)
    grid = [complex((r-B48)/Q48,(i-B48)/Q48) for r,i in samples]
    sgn = 1 if nu % 2 else -1
    bw = [(-1)**(15-j)*math.comb(15,j)/math.factorial(15) for j in range(16)]
    if first_order:
        from rs1 import linear
    def z(dt):
        u = u0 + dt*inv_h
        m = math.floor(u)-12
        if m<0 or m+26>len(grid):
            raise ValueError("Sinc search outside padded grid")
        if poly16:
            base=m+5
            if u==int(u):
                a=grid[int(u)]
            else:
                v=[u-base-j for j in range(16)]
                a=math.prod(v)*sum(grid[base+j]*bw[j]/v[j] for j in range(16))
        else:
            a = 0j
            for j in range(m,m+26):
                a += grid[j]*gauss_sinc(2.12,u-j)
        angle = phi0 + dt*(phi1+dt*(1/(4*gl)-dt/(12*gl*gl)))
        q = math.sqrt((gl+dt)/TWO_PI_F)
        correction=eval_c0(q-nu)
        if first_order:
            correction+=linear(q-nu)/q
        return 2*(a.real*math.cos(angle)-a.imag*math.sin(angle)) + sgn*correction/math.sqrt(q)
    guesses = []
    prev = z(0)
    for j in range(1,(gh-gl)*rate+1):
        now = z(j/rate)
        if (prev<0) != (now<0):
            a,b=(j-1)/rate,j/rate
            for _ in range(25):
                mid=(a+b)/2
                if (z(mid)<0)==(prev<0):
                    a=mid
                else:
                    b=mid
            guesses.append(t+Decimal(str((a+b)/2)))
        prev=now
    if not guesses:
        raise RuntimeError("No sign changes in the scanned interval")
    # At the kth change, theta/pi + 1 is a smooth estimate of k - 1/2.
    base = round(sum(rs_theta_dec(v)/PI_DEC + Decimal('0.5')-i
                     for i,v in enumerate(guesses))/len(guesses))
    return [(base+i+1,v) for i,v in enumerate(guesses)]


def find_smooth_anchor(t_center_dec: Decimal) -> Dict[str, int]:
    """Find smooth integer u0 = 2^a2 * 3^a3 closest to 1/16 + (t_center/2)^2."""
    u_target = Decimal("0.0625") + (t_center_dec / Decimal(2)) ** 2
    ln_u = float(u_target.ln())
    ln2, ln3 = math.log(2.0), math.log(3.0)
    best = (1e9, 0, 0, 1)
    max_a3 = int(ln_u / ln3) + 2
    for a3 in range(max_a3):
        rem = ln_u - a3 * ln3
        if rem < -0.5:
            break
        a2 = max(0, int(round(rem / ln2)))
        err = abs(a2 * ln2 + a3 * ln3 - ln_u)
        if err < best[0]:
            best = (err, a2, a3, (1 << a2) * (3 ** a3))
    _, a2, a3, u0 = best
    u0_dec = Decimal(u0)
    log_u0_dec = u0_dec.ln()
    inv_u0_q80 = int((Decimal(Q80) / u0_dec).to_integral_value())
    log_u0_q80 = int((log_u0_dec * Decimal(Q80)).to_integral_value())
    return {
        "a2": a2, "a3": a3, "u0": u0,
        "inv_u0_q80": inv_u0_q80, "log_u0_q80": log_u0_q80,
        "rel_err": float(abs(u_target - u0_dec) / u0_dec),
    }


def gv_box_weighted_err_q30(H: int, t_max_num: int, den: int, lo_num: int, hi_num: int) -> int:
    """Bit-for-bit replica of `Stage3BandlimitedKernel.gvBoxWeightedErrQ30`."""
    w_num = hi_num - lo_num
    t1 = ((w_num * t_max_num * 2) << 30) // lo_num + 1
    t2 = ((w_num * t_max_num * 2) << 30) // (den * H) + 1
    t3 = ((w_num * den * 4) << 30) // (lo_num * lo_num) + 1
    t4 = ((w_num * 200) << 30) // (den * H * H) + 1
    return t1 + t2 + t3 + t4


def compute_mid_err_band(rows: List[Tuple[int, int]], den: int, base_num: int, H_cutoff: int, t_max_num: int = 44) -> Dict[str, int]:
    """Compute exact Q20 & lossless Q80 (s = 2^60) MidErrBand parameters + Q30 bound."""
    count = len(rows)
    max_w = max((b - a for a, b in rows), default=0)
    v_lo = base_num
    v_hi = base_num + count * max_w
    q30 = gv_box_weighted_err_q30(H_cutoff, t_max_num, den, v_lo, v_hi)
    # Exact check that Q80 scaling s = 2^60 preserves gvBoxWeightedErrQ30 identically
    s80 = 1 << 60
    q30_80 = gv_box_weighted_err_q30(H_cutoff, t_max_num, den * s80, v_lo * s80, v_hi * s80)
    assert q30 == q30_80
    return {"base_num": base_num, "max_w": max_w, "count": count, "q30": q30, "v_lo": v_lo, "v_hi": v_hi}


def select_tight_even_odd_brackets(z_vals: List[float], eps_z: float) -> Tuple[List[Tuple[int, int]], List[int], List[int], bool]:
    """
    Find every tight coarse-grid sign-change bracket `(m_l, m_r)` (typically width = 1 grid step h = 3/64!).
    Split into strictly-increasing alternating `even_idxs` (brackets 0,2,4,...) and `odd_idxs` (1,3,5,...),
    both sharing the exact same OS-FFT `core` and `fullPb` with ZERO extra sieve work!
    """
    M = len(z_vals)
    valid = [m for m in range(M) if abs(z_vals[m]) > 3.0 * eps_z]
    tight: List[Tuple[int, int]] = []
    for i in range(len(valid) - 1):
        m1, m2 = valid[i], valid[i + 1]
        if (z_vals[m1] < 0.0) != (z_vals[m2] < 0.0):
            tight.append((m1, m2))
    even_idxs: List[int] = []
    odd_idxs: List[int] = []
    for k, (a, b) in enumerate(tight):
        if k % 2 == 0:
            even_idxs.extend([a, b])
        else:
            odd_idxs.extend([a, b])
    # Verify strict monotonicity & alternating signs
    for arr in (even_idxs, odd_idxs):
        for i in range(len(arr) - 1):
            assert arr[i] < arr[i + 1], f"Non-increasing tight idxs at {i}: {arr[i]} >= {arr[i+1]}"
            assert (z_vals[arr[i]] < 0.0) != (z_vals[arr[i + 1]] < 0.0), f"Non-alternating at {i}"
    init_neg = (z_vals[even_idxs[0]] < 0.0)
    return tight, even_idxs, odd_idxs, init_neg


def build_turing_lower_steps(lo_int: int, n_lo: int, den: int,
                             avail_gains: List[Tuple[int, int]],
                             margin_target: float = 11.5,
                             max_step_frac: float = 0.06) -> Tuple[int, List[Tuple[int, List[Tuple[int, int]]]]]:
    """
    Build optimal `List TuringStep` for `checkTuringLowerGains a den aN (lo * den) nLo steps`.
    Subdivides wide empty gaps into <= `max_step_frac` chunks so left-endpoint theta approximation
    loses < 0.1 per unit height, crossing -margin_target in ~13 units of height.
    """
    b_n = lo_int * den
    step_n = max(1, int(round(max_step_frac * den)))
    # Keep non-overlapping gains strictly <= b_n, working from right to left
    gains = sorted(g for g in avail_gains if g[1] <= b_n)
    steps_rev: List[Tuple[int, List[Tuple[int, int]]]] = []
    acc = 0.0
    g_after = 0
    x_right = b_n

    def _add_empty_gap_rev(x_lo_target: int) -> None:
        nonlocal x_right, acc
        while x_right > x_lo_target:
            x_prev = max(x_lo_target, x_right - step_n)
            t_l = Decimal(x_prev) / Decimal(den)
            width = (x_right - x_prev) / float(den)
            th_pi = float(rs_theta_dec(t_l) / PI_DEC)
            acc += width * ((n_lo - 2 - g_after) - th_pi)
            steps_rev.append((x_right, []))
            x_right = x_prev

    for g in reversed(gains):
        g_l, g_r = g
        if g_r > x_right or g_l >= g_r:
            continue
        _add_empty_gap_rev(g_r)
        # Gain step [g_l, g_r]
        t_l = Decimal(g_l) / Decimal(den)
        width = (g_r - g_l) / float(den)
        th_pi = float(rs_theta_dec(t_l) / PI_DEC)
        acc += width * ((n_lo - 2 - g_after) - th_pi)
        steps_rev.append((g_r, [g]))
        g_after += 1
        x_right = g_l
        if acc < -margin_target and g_after >= 10:
            break
    if acc >= -10.3:
        raise RuntimeError(f"Lower Turing integral failed to drop below -10.3 at lo={lo_int}: acc={acc:.3f} with {g_after} gains, {len(steps_rev)} steps")
    a_n = x_right
    steps = list(reversed(steps_rev))
    return a_n, steps


def build_turing_upper_steps(hi_int: int, k_hi: int, den: int,
                             avail_gains: List[Tuple[int, int]],
                             margin_target: float = 11.5,
                             max_step_frac: float = 0.06) -> Tuple[int, List[Tuple[int, List[Tuple[int, int]]]]]:
    """
    Build optimal `List TuringStep` for `checkTuringUpperGains a den hiUpN kHi steps`.
    Starts at `hiUpN = hi * den + 1` (> `hi * den`) and subdivides wide empty gaps into <= `max_step_frac`.
    """
    a_n = hi_int * den + 1
    step_n = max(1, int(round(max_step_frac * den)))
    gains = sorted(g for g in avail_gains if g[0] >= a_n)
    if not gains:
        raise RuntimeError(f"No gains available above hi={hi_int} for upper Turing check")
    steps: List[Tuple[int, List[Tuple[int, int]]]] = []
    acc = 0.0
    g_cur = 0
    x_cur = a_n

    def _add_empty_gap_fwd(x_hi_target: int) -> None:
        nonlocal x_cur, acc
        while x_cur < x_hi_target:
            x_next = min(x_hi_target, x_cur + step_n)
            t_r = Decimal(x_next) / Decimal(den)
            width = (x_next - x_cur) / float(den)
            th_pi = float(rs_theta_dec(t_r) / PI_DEC)
            acc += width * ((k_hi + g_cur) - th_pi)
            steps.append((x_next, []))
            x_cur = x_next

    for g in gains:
        g_l, g_r = g
        if g_l < x_cur or g_r <= g_l:
            continue
        _add_empty_gap_fwd(g_l)
        t_r = Decimal(g_r) / Decimal(den)
        width = (g_r - x_cur) / float(den)
        th_pi = float(rs_theta_dec(t_r) / PI_DEC)
        acc += width * ((k_hi + g_cur) - th_pi)
        steps.append((g_r, [g]))
        g_cur += 1
        x_cur = g_r
        if acc > margin_target and g_cur >= 10:
            break
    if acc <= 10.3:
        raise RuntimeError(f"Upper Turing integral failed to exceed +10.3 at hi={hi_int}: acc={acc:.3f} with {g_cur} gains, {len(steps)} steps")
    return a_n, steps


def _fmt_hex_list(xs: List[int]) -> str:
    if not xs:
        return "[]"
    return "[" + ", ".join(hex(x) for x in xs) + "]"


def _fmt_order_state(st: OrderPackState) -> str:
    return f"⟨{hex(st.cur_chunk)}, {_fmt_hex_list(st.chunks_rev)}, {st.sum_a_re}, {st.sum_a_im}, {st.l1_a}⟩"


def _fmt_pack_bundle(pb: PackBundle) -> str:
    lines = [
        "{",
        f"  kIdx := {pb.k_idx}, slotInChunk := {pb.slot_in_chunk}, shInChunk := {pb.sh_in_chunk},",
        f"  chirpZ := ⟨{pb.chirp_z[0]}, {pb.chirp_z[1]}⟩, chirpW := ⟨{pb.chirp_w[0]}, {pb.chirp_w[1]}⟩,",
    ]
    for r in range(8):
        comma = "," if r < 7 else ""
        lines.append(f"  st{r} := {_fmt_order_state(pb.sts[r])}{comma}")
    lines.append("}")
    return "\n".join(lines)


def _fmt_sieve_state(st: SieveState) -> str:
    ne = "true" if st.nonempty else "false"
    cur_s = ", ".join(str(x) for x in st.cur)
    return (
        "{\n"
        f"  n := {st.n}, prevLg := {hex(st.prev_lg)}, kRem := {st.k_rem}, uk96 := {hex(st.uk96)},\n"
        f"  nonempty := {ne},\n"
        f"  cur := ⟨{cur_s}⟩,\n"
        f"  pb := {_fmt_pack_bundle(st.pb)}\n"
        "}"
    )


def _fmt_pair_list(xs: List[Tuple[int, int]], per_line: int = 8) -> str:
    if not xs:
        return "[]"
    rows = []
    for i in range(0, len(xs), per_line):
        rows.append("  " + ", ".join(f"({a}, {b})" for a, b in xs[i:i + per_line]))
    return "[\n" + ",\n".join(rows) + "\n]"


def _fmt_turing_steps(steps: List[Tuple[int, List[Tuple[int, int]]]]) -> str:
    rows = []
    for x_next, gains in steps:
        gs = ", ".join(f"({a}, {b})" for a, b in gains)
        rows.append(f"  ⟨{x_next}, [{gs}]⟩")
    return "[\n" + ",\n".join(rows) + "\n]"


def find_smooth_log_rep(n: int) -> Tuple[int, int, bool, int, int]:
    """Represent integer `n = 2^a2 * 3^a3 * (1 +/- num / den)` with `num / den < 0.06`."""
    ln_n = math.log(n)
    ln2, ln3 = math.log(2.0), math.log(3.0)
    best = (1e9, 0, 0, 1)
    for a3 in range(int(ln_n / ln3) + 2):
        rem = ln_n - a3 * ln3
        if rem < -0.5:
            break
        a2 = max(0, int(round(rem / ln2)))
        base = (1 << a2) * (3 ** a3)
        rel = abs(n - base) / float(base)
        if rel < best[0]:
            best = (rel, a2, a3, base)
    _, a2, a3, base = best
    g = math.gcd(abs(n - base), base)
    neg = (n < base)
    num = abs(n - base) // g
    den = base // g
    return a2, a3, neg, num, den


def emit_top_osfft_pure_init(
    out_dir: Path, mod_prefix: str, ns_prefix: str,
    t0_num: int, h_num: int, t_shift: int, M: int, K: int, c_idx: int, nu: int, R: int,
    du_num: int, du_shift: int, max_gap80: int, anchor80: Dict[str, int],
    even_idxs: List[int], odd_idxs: List[int], init_neg: bool,
    p_chunks: List[int], beta96: int, step2_neg: Tuple[int, int],
    chunk_records: List[Tuple[int, int, int, SieveState, SieveState]],
    st_fin_in: SieveState, pb_fin_out: PackBundle,
) -> List[Path]:
    """Emit pure-`Init` Spec.lean, Core.lean (with tight even/odd 1-grid-step sampleIdxs)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    written: List[Path] = []
    # 1. Spec.lean
    even_lines = ["  " + ", ".join(str(x) for x in even_idxs[i:i + 20]) for i in range(0, len(even_idxs), 20)]
    odd_lines = ["  " + ", ".join(str(x) for x in odd_idxs[i:i + 20]) for i in range(0, len(odd_idxs), 20)]
    spec_path = out_dir / "Spec.lean"
    spec_path.write_text(
        "import Opt.OSFFTChunkedKernel\n\n"
        f"namespace {ns_prefix}\n"
        "open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked\n"
        "set_option maxRecDepth 262144\n"
        "set_option maxHeartbeats 0\n\n"
        "def sampleIdxs : List Nat := [\n" + ",\n".join(even_lines) + "\n]\n\n"
        "def sampleIdxsOdd : List Nat := [\n" + ",\n".join(odd_lines) + "\n]\n\n"
        "def cert : OSWindowCert where\n"
        f"  t0Num := {t0_num}\n  hNum := {h_num}\n  tShift := {t_shift}\n"
        f"  M := {M}\n  K := {K}\n  cIdx := {c_idx}\n  ν := {nu}\n"
        f"  sieveDepth := 9\n  R := {R}\n"
        f"  duNum := {du_num}\n  duShift := {du_shift}\n"
        f"  maxGap80 := {max_gap80}\n  taylorRad80 := {1 << 60}\n"
        "  anchor := {\n"
        f"    u0 := F80.ofNat {anchor80['u0']}\n"
        f"    invU0 := ⟨{anchor80['inv_u0_q80']}, 2⟩\n"
        f"    logU0 := ⟨{anchor80['log_u0_q80']}, 2⟩\n"
        "  }\n"
        "  sampleIdxs := sampleIdxs\n"
        f"  initNeg := {'true' if init_neg else 'false'}\n\n"
        "def certOdd : OSWindowCert := { cert with sampleIdxs := sampleIdxsOdd, initNeg := !cert.initNeg }\n\n"
        "def tcNum : Nat := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)\n"
        "def h96 : Nat := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)\n"
        "def du96 : Nat := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)\n"
        "def halfDu96 : Nat := Nat.shiftRight du96 1\n"
        "def alpha96 : Nat := Nat.shiftRight (Nat.mul du96 h96) 96\n"
        "def beta96 : Nat := Nat.shiftRight alpha96 1\n"
        "def step2Neg : CN48 := cosSinNeg48 alpha96\n"
        "def maxGap96 : Nat := Nat.shiftLeft cert.maxGap80 16\n"
        "def invHalfDu48 : Nat := Nat.div (Nat.shiftLeft 1 144) halfDu96\n\n"
        f"end {ns_prefix}\n"
    )
    written.append(spec_path)
    # 2. Core.lean
    core_path = out_dir / "Core.lean"
    pchunks_s = ",\n  ".join(hex(c) for c in p_chunks)
    core_path.write_text(
        f"import Opt.OSFFTV4Kernel\nimport {mod_prefix}.Spec\n\n"
        f"namespace {ns_prefix}.Core\n"
        f"open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSV4 {ns_prefix}\n"
        "set_option maxRecDepth 262144\nset_option maxHeartbeats 0\n\n"
        f"def pChunks : List Nat := [{pchunks_s}]\n"
        "def pConvFast : Nat := packBottomUpAux 16 (Nat.mul 64 KRON_SLOT) pChunks\n"
        "def onesKFast : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cert.K KRON_SLOT)) 1) KRON_MASK264\n"
        "def core : BluesteinCore :=\n"
        f"  {{ K := {K}, M := {M}, cIdx := {c_idx}, beta96 := {beta96},\n"
        f"    step2Neg := ⟨{step2_neg[0]}, {step2_neg[1]}⟩,\n"
        "    pConv := pConvFast, wConv := Nat.mul onesKFast pConvFast }\n\n"
        "theorem core_ok : checkBluesteinCore alpha96 cert.K cert.M cert.cIdx core = true := by decide +kernel\n"
        f"end {ns_prefix}.Core\n"
    )
    written.append(core_path)
    return written


def emit_top_osfft_chunks_and_p3(
    out_dir: Path, mod_prefix: str, ns_prefix: str,
    chunk_records: List[Tuple[int, int, int, SieveState, SieveState]],
    st_fin_in: SieveState, pb_fin_out: PackBundle,
    chunks_per_file: int = 4,
) -> Tuple[List[Path], List[Tuple[int, int]]]:
    """Emit pure-`Init` C0..Cf.lean, Phase3Base.lean, P3.lean. Returns (paths, file_chunk_map)."""
    written: List[Path] = []
    file_map: List[Tuple[int, int]] = []  # (chunk_idx, file_idx)
    n_files = (len(chunk_records) + chunks_per_file - 1) // chunks_per_file
    for fi in range(n_files):
        lo_c = fi * chunks_per_file
        hi_c = min(len(chunk_records), lo_c + chunks_per_file)
        is_last = (fi == n_files - 1)
        body = [
            "import Opt.OSFFTV4Kernel",
            f"import {mod_prefix}.Spec",
            "",
            f"namespace {ns_prefix}.C{fi}",
            f"open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked Buthe.StageTwo.Opt.OSV4 {ns_prefix}",
            "set_option maxRecDepth 262144",
            "set_option maxHeartbeats 0",
            "",
        ]
        for ci in range(lo_c, hi_c):
            file_map.append((ci, fi))
            c_idx_rec, count, prev_s, st_in, st_out = chunk_records[ci]
            body.append(f"def stIn_{ci} : SieveState :=\n{_fmt_sieve_state(st_in)}\n")
            body.append(f"def stOut_{ci} : SieveState :=\n{_fmt_sieve_state(st_out)}\n")
            body.append(
                f"theorem chunk_{ci}_ok : checkSieveChunkV4 tcNum cert.tShift cert.R beta96 step2Neg "
                f"du96 maxGap96 invHalfDu48 {count} {prev_s} stIn_{ci} stOut_{ci} = true := by decide +kernel\n"
            )
        if is_last:
            body.append(f"def stFinIn : SieveState :=\n{_fmt_sieve_state(st_fin_in)}\n")
            body.append(f"def pbFinOut : PackBundle :=\n{_fmt_pack_bundle(pb_fin_out)}\n")
            body.append(
                "theorem fin_ok : checkSieveFinish cert.R beta96 step2Neg stFinIn pbFinOut = true := by decide +kernel\n"
            )
        body.append(f"end {ns_prefix}.C{fi}\n")
        p = out_dir / f"C{fi}.lean"
        p.write_text("\n".join(body))
        written.append(p)

    # Phase3Base.lean
    p3b = [f"import {mod_prefix}.C{fi}" for fi in range(n_files)]
    p3b += [
        f"import {mod_prefix}.Core",
        "",
        f"namespace {ns_prefix}.Phase3",
        f"open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked Buthe.StageTwo.Opt.OSV4 {ns_prefix}",
        "set_option maxRecDepth 262144",
        "set_option maxHeartbeats 0",
        "",
        "theorem link_init : sieveStateBeq (initSieveState cert.K halfDu96 beta96) C0.stIn_0 = true := by decide +kernel",
    ]
    for ci in range(len(chunk_records) - 1):
        f_cur = file_map[ci][1]
        f_nxt = file_map[ci + 1][1]
        p3b.append(f"theorem link_{ci}_{ci+1} : sieveStateBeq C{f_cur}.stOut_{ci}.stripChunks C{f_nxt}.stIn_{ci+1} = true := by decide +kernel")
    last_ci = len(chunk_records) - 1
    last_f = file_map[last_ci][1]
    p3b.append(f"theorem link_{last_ci}_fin : sieveStateBeq C{last_f}.stOut_{last_ci}.stripChunks C{last_f}.stFinIn = true := by decide +kernel\n")
    p3b.append(f"def acc0 : PackBundle := C0.stOut_0.pb")
    for ci in range(1, len(chunk_records)):
        fc = file_map[ci][1]
        p3b.append(f"def acc{ci} : PackBundle := prependBundleChunks acc{ci-1} C{fc}.stOut_{ci}.pb")
    p3b.append(f"def fullPb : PackBundle := prependBundleChunks acc{last_ci} C{last_f}.pbFinOut")
    p3b.append(f"end {ns_prefix}.Phase3\n")
    p3b_path = out_dir / "Phase3Base.lean"
    p3b_path.write_text("\n".join(p3b))
    written.append(p3b_path)

    # P3.lean (pure-Init v5.3 Phase-3 verification!)
    p3_path = out_dir / "P3.lean"
    p3_path.write_text(
        f"import {mod_prefix}.Phase3Base\nimport Opt.OSFFTV53Phase3\n\n"
        f"namespace {ns_prefix}.P3\n"
        f"open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSV4 Buthe.StageTwo.Opt.OSV53P3 {ns_prefix}\n"
        f"open {ns_prefix}.Core {ns_prefix}.Phase3\n"
        "set_option maxRecDepth 262144\nset_option maxHeartbeats 0\n\n"
        "theorem p3_v53_ok : checkOSWindowWithCoreV53 cert core fullPb = true := by decide +kernel\n"
        "theorem p3_v53_odd_ok : checkOSWindowWithCoreV53 certOdd core fullPb = true := by decide +kernel\n"
        f"end {ns_prefix}.P3\n"
    )
    written.append(p3_path)
    return written, file_map


def emit_top_osfft_sinc_turing_and_glue(
    out_dir: Path, mod_prefix: str, ns_prefix: str,
    t0_num: int, h_num: int, t_shift: int, nu: int, den: int, eps_grid48: int,
    anchor128: Dict[str, int],
    win_specs: List[Dict[str, object]],
    fast: FastWindows,
    chunk_records: List[Tuple[int, int, int, SieveState, SieveState]],
    file_map: List[Tuple[int, int]],
    H_cutoff: int = 31500000000, t_max_num: int = 44, tail_height: int = 3000100000000,
) -> List[Path]:
    """
    Emit `SincTuring.lean` (reflected `decide +kernel` checks for stencils, sinc close-pair
    fallback brackets, Turing lower/upper gains, MidErrBand, and ordering) and `ClosedWindow.lean`
    (full Mathlib glue proving individual closed windows + multi-window `closedTopWindow_append`!).
    """
    written: List[Path] = []
    # Smooth log(nu) representation: nu = 2^a2 * 3^a3 * (1 +/- num / den)
    la2, la3, lneg, lnum, lden = find_smooth_log_rep(nu)
    l_neg_s = "true" if lneg else "false"

    # log1p128 checks D * absBound <= Q. Account for rational
    # rounding at the endpoint. A smaller D enlarges only its rigorous
    # remainder, which is propagated by the interval checker.
    log_d = next((d for d in (32,16,8,4,2) if d*lnum < lden),None)
    if log_d is None:
        raise ValueError("log(nu) representation exceeds certified range")
    log_n = {32:48,16:48,8:52,4:80,2:160}[log_d]
    # 1. SincTuring.lean
    st_lines = [
        f"import {mod_prefix}.P3",
        "import Psi094.Stage2.TabGlue",
        "",
        f"namespace {ns_prefix}.SincTuring",
        "open Buthe.StageTwo.Opt",
        "open Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked",
        "open Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSV4 Buthe.StageTwo.Opt.OSV53P3 Buthe.Opt.OSFFTSincNarrow",
        "open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue",
        "open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd",
        f"open {ns_prefix} {ns_prefix}.Core {ns_prefix}.Phase3",
        "set_option maxRecDepth 262144",
        "set_option maxHeartbeats 0",
        "",
        f"def anchorU0 : Nat := {anchor128['u0']}",
        "def anchor128 : ThetaAnchor :=",
        f"  {{ u0 := F128.ofInt anchorU0,",
        f"    invU0 := F128.ofRat false 1 anchorU0,",
        f"    logU0 := (log2F.smul {anchor128['a2']}).add (log3F.smul {anchor128['a3']}) }}",
        "",
        f"def logNuDelta : F128 := (log1p128 {log_d} {log_n} (F128.ofRat {l_neg_s} {lnum} {lden})).getD F128.zero",
        f"def logNu128 : F128 := ((log2F.smul {la2}).add (log3F.smul {la3})).add logNuDelta",
        f"theorem logNuDelta_ok : log1p128 {log_d} {log_n} (F128.ofRat {l_neg_s} {lnum} {lden}) = some logNuDelta := by decide +kernel",
        "",
        f"def epsGrid48 : Nat := {eps_grid48}",
        f"def den : Nat := {den}",
        "",
        fast.declarations(),
    ]
    st_lines.append(
        "def allEvenRat : List (Nat × Nat) := (adjacentPairs cert.sampleIdxs).map (osGridPairAt cert 0)\n"
        "def allOddRat : List (Nat × Nat) := (adjacentPairs certOdd.sampleIdxs).map (osGridPairAt cert 0)\n"
        "def allCoarseRat : List (Nat × Nat) := mergeBracketLists allEvenRat allOddRat\n"
        "def allCertGains : List (Nat × Nat) := mergeBracketLists allCoarseRat allFastRat\n"
    )
    # Per-window tables & reflected checks
    for w in win_specs:
        wid = w["name"]
        st_lines.append(f"def {wid}_coarseEven : List (Nat × Nat) := {_fmt_pair_list(w['even_pairs'])}\n")
        st_lines.append(f"def {wid}_coarseOdd : List (Nat × Nat) := {_fmt_pair_list(w['odd_pairs'])}\n")
        st_lines.append(f"def {wid}_coarseRat : List (Nat × Nat) := mergeBracketLists ({wid}_coarseEven.map (osGridPairAt cert 0)) ({wid}_coarseOdd.map (osGridPairAt cert 0))\n")
        st_lines.append(f"def {wid}_fallback : List (Nat × Nat) := {_fmt_pair_list(w['fallback_pairs'])}\n")
        st_lines.append(f"def {wid}_merged : List (Nat × Nat) := mergeBracketLists {wid}_coarseRat {wid}_fallback\n")
        st_lines.append(
            f"def {wid}_band : MidErrBand := {{ base := {w['band']['base_num']}, width := {w['band']['max_w']}, count := {w['band']['count']}, rows := {wid}_merged }}\n"
        )
        st_lines.append(f"def {wid}_stepsLo : List TuringStep := {_fmt_turing_steps(w['steps_lo'])}\n")
        st_lines.append(f"def {wid}_stepsHi : List TuringStep := {_fmt_turing_steps(w['steps_hi'])}\n")
        st_lines.append(
            f"theorem {wid}_even_sub_ok : checkSubseqPairs ({wid}_coarseEven.map (osGridPairAt cert 0)) allEvenRat = true := by decide +kernel\n"
            f"theorem {wid}_odd_sub_ok : checkSubseqPairs ({wid}_coarseOdd.map (osGridPairAt cert 0)) allOddRat = true := by decide +kernel\n"
            f"theorem {wid}_fb_sub_ok : checkSubseqPairs {wid}_fallback allFastRat = true := by decide +kernel\n"
            f"theorem {wid}_geom_ok : checkOneShotGeomAux ({w['lo']} * den) ({w['hi']} * den) {wid}_band.rows = true := by decide +kernel\n"
            f"theorem {wid}_band_ok : checkMidErrBandRows den {wid}_band.base {wid}_band.width {wid}_band.count {wid}_band.rows = true := by decide +kernel\n"
            f"theorem {wid}_q30_ok : checkGVMidErrWeightedRatQ30 {H_cutoff} {t_max_num} den {w['band']['q30']} [{wid}_band.virtualBox] = true := by decide +kernel\n"
            f"theorem {wid}_stepsLo_sub_ok : checkStepsGainsSubseq {wid}_stepsLo allCertGains = true := by decide +kernel\n"
            f"theorem {wid}_stepsHi_sub_ok : checkStepsGainsSubseq {wid}_stepsHi allCertGains = true := by decide +kernel\n"
            f"theorem {wid}_turingLo_ok : checkTuringLowerGains anchor128 den {w['lo_start_n']} ({w['lo']} * den) {w['n_lo']} {wid}_stepsLo = true := by decide +kernel\n"
            f"theorem {wid}_turingHi_ok : checkTuringUpperGains anchor128 den {w['hi_up_n']} ({w['n_lo']} + {wid}_merged.length) {wid}_stepsHi = true := by decide +kernel\n"
        )
    # Multi-window seam & combined Q30 checks for `closedTopWindow_append`
    sub_wins = [w for w in win_specs if w.get("in_chain")]
    if len(sub_wins) >= 2:
        cur_bs = f"[{sub_wins[0]['name']}_band]"
        cur_q30_sum = sub_wins[0]["band"]["q30"]
        for idx, wn in enumerate(sub_wins[1:], start=1):
            mid_i = wn["lo"]
            nxt_b = f"[{wn['name']}_band]"
            cur_q30_sum += wn["band"]["q30"]
            st_lines.append(
                f"theorem chain_{idx}_seam1_ok : (({cur_bs}).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 ({mid_i} * den)) = true := by decide +kernel\n"
                f"theorem chain_{idx}_seam2_ok : (({nxt_b}).flatMap MidErrBand.rows).all (fun p => Nat.blt ({mid_i} * den) p.1) = true := by decide +kernel\n"
                f"theorem chain_{idx}_mid_ok : checkGVMidErrWeightedRatQ30 {H_cutoff} {t_max_num} den {cur_q30_sum} (({cur_bs} ++ {nxt_b}).map MidErrBand.virtualBox) = true := by decide +kernel\n"
            )
            cur_bs = f"{cur_bs} ++ {nxt_b}"
    st_lines.append(f"end {ns_prefix}.SincTuring\n")
    st_path = out_dir / "SincTuring.lean"
    st_path.write_text("\n".join(st_lines))
    written.append(st_path)
    return written


def emit_top_osfft_closed_window_lean(
    out_dir: Path, mod_prefix: str, ns_prefix: str,
    nu: int, anchor128: Dict[str, int],
    win_specs: List[Dict[str, object]],
    chunk_records: List[Tuple[int, int, int, SieveState, SieveState]],
    file_map: List[Tuple[int, int]],
    H_cutoff: int = 31500000000, t_max_num: int = 44, tail_height: int = 3000100000000,
) -> Path:
    """Emit `ClosedWindow.lean` connecting `P3` + `SincTuring` via `Opt.Stage2TopWindowGlue`."""
    la2, la3, lneg, lnum, lden = find_smooth_log_rep(nu)
    l_neg_s = "true" if lneg else "false"
    a2, a3, u0 = anchor128["a2"], anchor128["a3"], anchor128["u0"]
    last_ci = len(chunk_records) - 1
    last_f = file_map[last_ci][1]

    lines = [
        f"import {mod_prefix}.SincTuring",
        "import Opt.OSFFTV4Bridge",
        "",
        f"namespace {ns_prefix}.ClosedWindow",
        "open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt Native Enclosure",
        "open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSChunked Buthe.StageTwo.Opt.OSV4",
        "open Buthe.StageTwo.Opt.OSV4Bridge Buthe.StageTwo.Opt.OSChunkedBridge Buthe.StageTwo.Opt.AdjacentOSFFTUnion",
        "open Buthe.StageTwo.Opt.OSV53P3 Buthe.StageTwo.Opt.OSV53Bridge Buthe.Opt.OAIRHBridge",
        "open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OneShotZeroBracket",
        "open Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue",
        "open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd",
        f"open {ns_prefix} {ns_prefix}.Core {ns_prefix}.Phase3 {ns_prefix}.P3 {ns_prefix}.SincTuring",
        "set_option maxRecDepth 262144",
        "",
        "private theorem hCore : buildBluesteinCore alpha96 cert.K cert.M cert.cIdx = some core :=",
        "  checkBluesteinCore_sound core_ok",
        "",
        "private theorem hSieve :",
        "    sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48",
        "      cert.ν cert.K halfDu96 = some fullPb := by",
        "  have s0 : sieveDirectSteps tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48",
        f"      {chunk_records[0][1]} (initSieveState cert.K halfDu96 beta96) = some C0.stOut_0 := by",
        "    rw [eq_of_sieveStateBeq link_init]; exact checkSieveChunkV4_sound C0.chunk_0_ok",
    ]
    cum = chunk_records[0][1]
    for ci in range(1, len(chunk_records)):
        fc = file_map[ci][1]
        cnt = chunk_records[ci][1]
        cum += cnt
        prev_var = f"s{ci-1}"
        if ci == 1:
            lines.append(
                f"  have s{ci} := sieveDirectSteps_chain {prev_var} "
                f"(by rw [eq_of_sieveStateBeq link_{ci-1}_{ci}]; exact checkSieveChunkV4_sound C{fc}.chunk_{ci}_ok)"
            )
        else:
            lines.append(
                f"  have s{ci} := sieveDirectSteps_chain {prev_var} "
                f"(by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_{ci-1}_{ci}]; exact checkSieveChunkV4_sound C{fc}.chunk_{ci}_ok)"
            )
    fin_rw = "stripChunks_prependChunks, " if last_ci >= 1 else ""
    lines += [
        f"  exact sieveDirectFull_of_chain (by simpa using s{last_ci})",
        f"    (by rw [{fin_rw}eq_of_sieveStateBeq link_{last_ci}_fin]; exact checkSieveFinish_sound C{last_f}.fin_ok)",
        "",
        "private theorem hAnchorLogE : anchor128.logU0.Encloses (Real.log (anchorU0 : ℝ)) := by",
        f"  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ {a2} * (3 : ℝ) ^ {a3} := by unfold anchorU0; norm_num",
        f"  have hsum := F128.add_encloses (by simpa using F128.smul_encloses {a2} log2F_encloses)",
        f"    (by simpa using F128.smul_encloses {a3} log3F_encloses)",
        f"  have hl : ({a2} : ℝ) * Real.log 2 + ({a3} : ℝ) * Real.log 3 = Real.log (anchorU0 : ℝ) := by",
        "    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl",
        *(["  simp only [zero_mul] at hl"] if 0 in (a2, a3) else []),
        *(["  simp only [one_mul] at hl"] if 1 in (a2, a3) else []),
        "  rw [hl] at hsum; exact hsum",
        "",
        "private theorem hAnchor128Valid : anchor128.Valid := by",
        "  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor128] using F128.ofInt_encloses anchorU0, ?_, hAnchorLogE⟩⟩",
        "  simpa [anchor128, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)",
        "",
        "private theorem hCertValid : cert.Valid := by",
        "  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, ?_, ?_⟩, by unfold cert; norm_num⟩",
        "  · unfold OSKernel.F80.Encloses",
        "    have hsh : ((anchorU0 : Int) <<< BITS80) = (anchorU0 : Int) * (2 : Int) ^ (80 : Nat) := Int.shiftLeft_eq _ 80",
        "    have h2 : ((2 ^ 80 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'",
        "    change |(anchorU0 : ℝ) - (((anchorU0 : Int) <<< BITS80 : Int) : ℝ) / ((2 ^ 80 : Nat) : ℝ)| ≤ ((0 : Nat) : ℝ) / ((2 ^ 80 : Nat) : ℝ)",
        "    rw [hsh, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,",
        "      show (2 : ℝ) ^ (80 : Nat) = ((2 ^ 80 : Nat) : ℝ) by norm_cast, mul_div_cancel_right₀ _ h2,",
        "      sub_self, abs_zero, Nat.cast_zero, zero_div]",
        "  · exact f80_encloses_of_f128 hAnchorLogE (by decide +kernel)",
        "",
        "private theorem hLogNu : logNu128.Encloses (Real.log (cert.ν : ℝ)) := by",
        f"  have hνEq : (cert.ν : ℝ) = ((2 : ℝ) ^ {la2} * (3 : ℝ) ^ {la3}) * (1 + sfrac {l_neg_s} {lnum} {lden}) := by",
        "    unfold sfrac cert; norm_num",
        f"  have h1p : (0 : ℝ) < 1 + sfrac {l_neg_s} {lnum} {lden} := by unfold sfrac; norm_num",
        f"  have hdE := log1p128_encloses (F128.ofRat_encloses (by decide : 0 < {lden}) {l_neg_s} (a := {lnum})) logNuDelta_ok",
        f"  have hbE := F128.add_encloses (by simpa using F128.smul_encloses {la2} log2F_encloses) (by simpa using F128.smul_encloses {la3} log3F_encloses)",
        "  have hsum := F128.add_encloses hbE hdE",
        f"  have hlog : (({la2} : ℝ) * Real.log 2 + ({la3} : ℝ) * Real.log 3) + Real.log (1 + sfrac {l_neg_s} {lnum} {lden}) = Real.log (cert.ν : ℝ) := by",
        "    rw [hνEq, Real.log_mul (by positivity) h1p.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl",
        *(["  simp only [zero_mul] at hlog"] if 0 in (la2, la3) else []),
        *(["  simp only [one_mul] at hlog"] if 1 in (la2, la3) else []),
        "  rw [hlog] at hsum; exact hsum",
        "",
        "private theorem hV53Guards : V53CertGuards cert :=",
        "  ⟨by decide +kernel, Or.inl (by decide +kernel)⟩",
        "",
        "private theorem hV53GuardsOdd : V53CertGuards certOdd :=",
        "  ⟨by decide +kernel, Or.inl (by decide +kernel)⟩",
        "",
        "private theorem hGridStencils :",
        "    ∀ st ∈ stencils, ∀ (j : Nat) (hj : j < st.2.length),",
        "      ‖cn48Val (st.2[j]'hj) - centeredMainPoly cert.ν (((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) + ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)))‖ ≤ (epsGrid48 : ℝ) / Q48R :=",
        "  checkGridStencilsOSFFT_sound hLogNu hCore (pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) stencils_ok",
        "",
        "private theorem hAllEvenGains :",
        "    ∀ (g : Nat × Nat), g ∈ allEvenRat →",
        "      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by",
        "  have hEven := checkOSWindowWithCoreV53_zeros hCertValid hV53Guards hCore",
        "    (pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) p3_v53_ok",
        "  have hdenEq : ((den : Nat) : ℝ) = ((2 ^ (cert.tShift + 0) : Nat) : ℝ) := by unfold den cert; norm_num",
        "  intro g hg",
        "  rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩",
        "  obtain ⟨t, ht1, ht2, hζ⟩ := hEven.2.2 p hp",
        "  have hval := osGridPairAt_val cert 0 p",
        "  refine ⟨t, ⟨?_, ?_⟩, hζ⟩",
        "  · rw [hdenEq, hval.1]; exact ht1",
        "  · rw [hdenEq, hval.2]; exact ht2",
        "",
        "private theorem hAllOddGains :",
        "    ∀ (g : Nat × Nat), g ∈ allOddRat →",
        "      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by",
        "  have hOdd := checkOSWindowWithCoreV53_zeros (cert := certOdd) hCertValid hV53GuardsOdd hCore",
        "    (pbSpec_of_sieveDirectFull (cert := certOdd) rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) p3_v53_odd_ok",
        "  have hdenEq : ((den : Nat) : ℝ) = ((2 ^ (cert.tShift + 0) : Nat) : ℝ) := by unfold den cert; norm_num",
        "  intro g hg",
        "  rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩",
        "  obtain ⟨t, ht1, ht2, hζ⟩ := hOdd.2.2 p hp",
        "  have hval := osGridPairAt_val cert 0 p",
        "  refine ⟨t, ⟨?_, ?_⟩, hζ⟩",
        "  · rw [hdenEq, hval.1]; exact ht1",
        "  · rw [hdenEq, hval.2]; exact ht2",
        "",
        "private theorem hAllCoarseGains :",
        "    ∀ (g : Nat × Nat), g ∈ allCoarseRat →",
        "      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by",
        "  intro g hg",
        "  rcases (mergeBracketLists_mem _ _ g).mp hg with h1 | h2",
        "  · exact hAllEvenGains g h1",
        "  · exact hAllOddGains g h2",
        "",
        "private theorem hAllFallbackZeros :",
        "    ∀ (p : Nat × Nat), p ∈ allFastRat →",
        "      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=",
        "  _root_.Psi094.Stage2.fallback_sound",
        "    (Buthe.Opt.OSFFTSincTabQ48.checkSincWindowAnchor_sound hAnchor128Valid hLogNu winAnchor_ok)",
        "    tabs_ok nudges_ok hGridStencils",
        "",
        "private theorem hAllCertGains :",
        "    ∀ g ∈ allCertGains,",
        "      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by",
        "  intro g hg",
        "  rcases (mergeBracketLists_mem _ _ g).mp hg with h1 | h2",
        "  · exact hAllCoarseGains g h1",
        "  · exact hAllFallbackZeros g h2",
        "",
    ]
    for w in win_specs:
        wid = w["name"]
        lo_i, hi_i = w["lo"], w["hi"]
        q30 = w["band"]["q30"]
        lines += [
            f"theorem {wid}_closed :",
            f"    ValidWideZeroList {lo_i} {hi_i} ({wid}_band.rows.map (wideBoxOfRat den)) ∧",
            f"    ZetaWindow.count ({lo_i} : ℝ) ({hi_i} : ℝ) = {wid}_band.rows.length ∧",
            f"    {wid}_band.Good den ∧",
            f"    gvMidErrConstWeighted (({H_cutoff} : ℕ) : ℝ) (([{wid}_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ ({q30} : ℝ) / (2 : ℝ) ^ 30 ∧",
            f"    Buthe.CriticalLineOn {hi_i} {tail_height} := by",
            f"  have hCount : ZetaWindow.count ({lo_i} : ℝ) ({hi_i} : ℝ) ≤ {wid}_band.rows.length :=",
            f"    windowCount_le_of_turingGains (lo := {lo_i}) (hi := {hi_i}) (den := den)",
            f"      (loStartN := {w['lo_start_n']}) (hiUpN := {w['hi_up_n']}) (nLo := {w['n_lo']}) (m := {wid}_band.rows.length)",
            f"      (by unfold den; decide) (by omega) (by unfold den; omega)",
            f"      hAnchor128Valid hAnchor128Valid",
            f"      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound {wid}_stepsLo_sub_ok st hst g hg))",
            f"      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound {wid}_stepsHi_sub_ok st hst g hg))",
            f"      {wid}_turingLo_ok {wid}_turingHi_ok",
            f"  have hHasZero : ∀ p ∈ {wid}_band.rows,",
            f"      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),",
            f"        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by",
            f"    intro p hp",
            f"    rcases (mergeBracketLists_mem _ _ p).mp hp with hC | hF",
            f"    · rcases (mergeBracketLists_mem _ _ p).mp hC with hE | hO",
            f"      · exact hAllEvenGains p (checkSubseqPairs_mem {wid}_even_sub_ok p hE)",
            f"      · exact hAllOddGains p (checkSubseqPairs_mem {wid}_odd_sub_ok p hO)",
            f"    · exact hAllFallbackZeros p (checkSubseqPairs_mem {wid}_fb_sub_ok p hF)",
            f"  exact closedStage2Window_of_oneShot_with_band (lo := {lo_i}) (hi := {hi_i}) (den := den)",
            f"    (H := {H_cutoff}) (tMaxNum := {t_max_num}) (limQ30 := {q30}) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := {wid}_band)",
            f"    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44",
            f"    {wid}_geom_ok hHasZero hCount {wid}_band_ok {wid}_q30_ok {tail_height}",
            "",
            f"theorem {wid}_closed_q80 :",
            f"    let bandS := scaleBand (2 ^ 60) {wid}_band",
            f"    ValidWideZeroList {lo_i} {hi_i} (bandS.rows.map (wideBoxOfRat (den * 2 ^ 60))) ∧",
            f"    ZetaWindow.count ({lo_i} : ℝ) ({hi_i} : ℝ) = bandS.rows.length ∧",
            f"    bandS.Good (den * 2 ^ 60) ∧",
            f"    gvMidErrConstWeighted (({H_cutoff} : ℕ) : ℝ) (([bandS].flatMap MidErrBand.rows).map (wideBoxOfRat (den * 2 ^ 60))) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ ({q30} : ℝ) / (2 : ℝ) ^ 30 ∧",
            f"    Buthe.CriticalLineOn {hi_i} {tail_height} :=",
            f"  closedTopWindow_scaleBand (by decide : 0 < 2 ^ 60) {wid}_closed",
            "",
        ]
    # If >= 2 consecutive sub-windows exist (e.g. w0, w1, w2), glue them via `closedTopWindow_append`!
    sub_wins = [w for w in win_specs if w.get("in_chain")]
    if len(sub_wins) >= 2:
        w0 = sub_wins[0]
        cur_lo = w0["lo"]
        cur_bs = f"[{w0['name']}_band]"
        cur_q30_sum = w0["band"]["q30"]
        cur_thm = f"{w0['name']}_closed"
        for idx, wn in enumerate(sub_wins[1:], start=1):
            mid_i = wn["lo"]
            hi_i = wn["hi"]
            nxt_b = f"[{wn['name']}_band]"
            cur_q30_sum += wn["band"]["q30"]
            new_thm = f"chain_glue_{idx}" if idx + 1 < len(sub_wins) else "multiwindow_batch_closed"
            if idx == 1:
                h_vw1 = f"(by simpa using {cur_thm}.1)"
                h_cnt1 = f"(by simpa using {cur_thm}.2.1)"
                h_good1 = f"(fun b hb => by simpa [List.mem_singleton.mp hb] using {cur_thm}.2.2.1)"
            else:
                h_vw1 = f"{cur_thm}.1"
                h_cnt1 = f"{cur_thm}.2.1"
                h_good1 = f"{cur_thm}.2.2.1"
            h_vw2 = f"(by simpa using {wn['name']}_closed.1)"
            h_cnt2 = f"(by simpa using {wn['name']}_closed.2.1)"
            h_good2 = f"(fun b hb => by simpa [List.mem_singleton.mp hb] using {wn['name']}_closed.2.2.1)"
            lines += [
                f"theorem {new_thm} :",
                f"    ValidWideZeroList {cur_lo} {hi_i} ((({cur_bs} ++ {nxt_b}).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧",
                f"    ZetaWindow.count ({cur_lo} : ℝ) ({hi_i} : ℝ) = (({cur_bs} ++ {nxt_b}).flatMap MidErrBand.rows).length ∧",
                f"    (∀ b ∈ {cur_bs} ++ {nxt_b}, b.Good den) ∧",
                f"    gvMidErrConstWeighted (({H_cutoff} : ℕ) : ℝ) ((({cur_bs} ++ {nxt_b}).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ ({cur_q30_sum} : ℝ) / (2 : ℝ) ^ 30 ∧",
                f"    Buthe.CriticalLineOn {hi_i} {tail_height} :=",
                f"  closedTopWindow_append (lo := {cur_lo}) (mid := {mid_i}) (hi := {hi_i}) (den := den)",
                f"    (H := {H_cutoff}) (tMaxNum := {t_max_num}) (limQ30 := {cur_q30_sum}) (tailHeight := {tail_height})",
                f"    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := {cur_bs}) (bs2 := {nxt_b})",
                f"    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44",
                f"    (by omega) (by omega)",
                f"    {h_vw1} {h_vw2} {h_cnt1} {h_cnt2} {h_good1} {h_good2}",
                f"    chain_{idx}_seam1_ok chain_{idx}_seam2_ok chain_{idx}_mid_ok",
                "",
            ]
            cur_bs = f"{cur_bs} ++ {nxt_b}"
            cur_thm = new_thm
    lines.append("#print axioms " + ("multiwindow_batch_closed" if len(sub_wins)>=2 else "w0_closed"))
    lines.append(f"end {ns_prefix}.ClosedWindow\n")
    out_p = out_dir / "ClosedWindow.lean"
    out_p.write_text("\n".join(lines))
    return out_p


def run_top_osfft_pipeline(args, *, head_terms=None):
    t_start = time.perf_counter()
    sharp=getattr(args,'tight',False)
    first_order=sharp or getattr(args,'rs1',False)
    if first_order:
        if head_terms is not None:
            raise ValueError('Use the RS cutoff for first-order windows')
        args.q40=args.direct=args.poly16=True
    configure_precision(40 if args.q40 else 30)
    direct = getattr(args,'direct',False)
    relax_to = getattr(args,'relax_to',None)
    if direct and not args.q40:
        raise ValueError('Use --q40 with --direct')
    if relax_to is not None and not (args.max_width and 0 < args.max_width <= relax_to):
        raise ValueError('--relax-to requires a positive initial width no larger than the cap')
    t_lo, t_hi, w_width, buf = args.t_lo, args.t_hi, args.window_width, args.buffer_width
    if not (0 < t_lo < t_hi and 0 < w_width and buf >= (1 if head_terms else 14)):
        raise ValueError("Need a nonempty positive range, positive integer width and buffer >= 14")
    sub_bounds = [(a,min(a+w_width,t_hi)) for a in range(t_lo,t_hi,w_width)]
    if len(sub_bounds)>args.max_windows:
        raise ValueError("Window count exceeds --max-windows, split the batch explicitly")
    span_lo = sub_bounds[0][0]
    span_hi = sub_bounds[-1][1]

    # Grid covering [span_lo - buf, span_hi + buf] with h = 3/64 (tShift = 20, hNum = 49152)
    t_shift = 20
    den = 1 << t_shift
    h_num = 49152  # 3/64 * 2^20
    h_dec = Decimal(h_num) / Decimal(den)
    grid_t0_int = span_lo - buf
    total_span = (span_hi + buf) - grid_t0_int
    m_need = int(math.ceil(total_span / (3.0 / 64.0)))
    M = 1
    while M < m_need:
        M <<= 1
    K = max(2048, M // 2) if M >= 4096 else M
    if not (K <= 65536 and M <= 65536):
        raise ValueError('OS-FFT grid exceeds certified K or M')
    c_idx = M // 2
    t0_num = grid_t0_int * den
    t0_dec = Decimal(grid_t0_int)
    tc_dec = t0_dec + Decimal(c_idx) * h_dec
    nu = int((t0_dec / TWO_PI_DEC).sqrt())
    nu_end = int(((t0_dec + Decimal(M - 1) * h_dec) / TWO_PI_DEC).sqrt())
    if head_terms is not None:
        if not args.q40 or not 4 <= head_terms <= 80000:
            raise ValueError("Euler–Maclaurin head grid requires Q40 and a valid head length")
        nu = head_terms
    elif direct:
        nu = int((Decimal(span_lo-buf+1)/TWO_PI_DEC).sqrt())
        nu_end = int((Decimal(span_hi+buf-1)/TWO_PI_DEC).sqrt())
        if nu!=nu_end:
            raise ValueError(f'Sign window crosses RS band {nu} -> {nu_end}. Use a separate bridge for the seam.')
    else:
        assert nu == nu_end, f"OS-FFT grid crosses nu jump: {nu} -> {nu_end}"
    if nu>80000:
        raise ValueError("The wider sinc theorem requires nu <= 80000")
    R = 8 if args.q40 else 7
    du_shift = 36
    # Choose duNum so K * du covers [0, log(nu)] cleanly with ~0.5% margin
    log_nu_f = math.log(nu)
    du_f = (log_nu_f * 1.002) / K
    du_num = int(math.ceil(du_f * (1 << du_shift)))
    du96 = du_num << (96 - du_shift)
    half_du96 = du96 >> 1
    # maxGap80 = floor((halfDu96 + halfDu96/1024) >> 16) - 1 (safe margin!)
    max_gap80 = ((half_du96 + (half_du96 >> 10)) >> 16) - 2
    max_gap96 = max_gap80 << 16
    h96 = h_num << (96 - t_shift)
    alpha96 = (du96 * h96) >> 96
    beta96 = alpha96 >> 1
    step2_neg = cos_sin_neg48(alpha96)
    inv_half_du48 = (1 << 144) // half_du96
    tc_num = t0_num + c_idx * h_num

    print(f"=== Top-Height OS-FFT Stage-2 Batch Generator ===")
    print(f"  Search: grid only | Closed span: ({span_lo}, {span_hi}] ({len(sub_bounds)} sub-window(s), W={w_width})")
    print(f"  OS-FFT Grid: [{grid_t0_int}, {float(t0_dec + Decimal(M)*h_dec):.3f}], M={M}, K={K}, cIdx={c_idx}, nu={nu}, R={R}")

    # 1. Exact Q96 log sieve + chunk checkpoints matching OSFFTV4Kernel
    t1 = time.perf_counter()
    n_chunks = max(4, args.sieve_chunks)
    # Chunk boundaries (more frequent early where bins advance fast, larger late!)
    chunk_counts: List[int] = []
    if getattr(args, 'reuse_head', False):
        # Exact IA partition, then three blocks of 16,384. The last
        # few thousand terms still use ordinary v4 checkpoints.
        assert args.q40 and 65535 <= nu <= 81919
        tail = nu-65535
        np = (tail+1023)//1024
        chunk_counts = [1023]*15 + [1038] + [1024]*48
        if tail:
            chunk_counts += [1024]*(np-1) + [tail-1024*(np-1)]
    elif nu >= 20000 and n_chunks >= 8:
        early = ([10, 40, 250, 1100] if getattr(args, 'balance_early', False)
                 else [10, 40, 250, 1200, 3500])
        rem = nu - sum(early)
        n_late = n_chunks - len(early)
        base_c = rem // n_late
        chunk_counts = early + [base_c] * (n_late - 1) + [rem - base_c * (n_late - 1)]
    else:
        base_c = nu // n_chunks
        chunk_counts = [base_c] * (n_chunks - 1) + [nu - base_c * (n_chunks - 1)]
    assert sum(chunk_counts) == nu

    st = SieveState(1, 0, K - 1, half_du96, False, [B48] * 16, PackBundle.init(beta96))
    full_pb_chunks_rev = [[] for _ in range(8)]
    chunk_records: List[Tuple[int, int, int, SieveState, SieveState]] = []
    for ci, cnt in enumerate(chunk_counts):
        st_in = st.strip()
        prev_s = 0 if st_in.n <= 1 else math.isqrt((st_in.n - 1) << 96)
        st_work = st_in.copy()
        for _ in range(cnt):
            sieve_direct_step_inplace(st_work, tc_num, t_shift, R, beta96, step2_neg, du96, max_gap96, inv_half_du48)
        chunk_records.append((ci, cnt, prev_s, st_in, st_work.copy()))
        for r in range(8):
            full_pb_chunks_rev[r] = st_work.pb.chunks_rev[r] if False else (st_work.pb.sts[r].chunks_rev + full_pb_chunks_rev[r])
        st = st_work
    st_fin_in = st.strip()
    pb_fin_out = sieve_direct_finish(st_fin_in, R, beta96, step2_neg)
    full_pb = pb_fin_out.copy()
    for r in range(8):
        full_pb.sts[r].chunks_rev = pb_fin_out.sts[r].chunks_rev + full_pb_chunks_rev[r]
    print(f"  Sieve ({nu:,} terms, {len(chunk_records)} chunks): {time.perf_counter() - t1:.2f}s")

    # 2. Exact Bluestein core + Kronecker grid evaluation
    t2 = time.perf_counter()
    _, _, p_chunks, p_conv, w_conv = build_bluestein_core(alpha96, K, M, c_idx)
    grid_res = finalize_pb_and_grid(t0_num, h_num, t_shift, M, K, c_idx, nu, R, du_num, du_shift, max_gap80, p_conv, w_conv, full_pb, head_only=head_terms is not None)
    s_grid, z_vals = grid_res["s_grid"], grid_res["z_vals"]
    eps_grid48 = grid_res["eps_grid48"]
    print(f"  BluesteinCore + Kronecker grid (M={M}): {time.perf_counter() - t2:.2f}s | epsGrid = {eps_grid48/Q48:.3e}")

    print(f"  Q{PRECISION} grid terms in Q48 (before division by two): Taylor {grid_res['taylor48']} + conv {6*grid_res['max_conv_err48']} + sieve {grid_res['sieve48']}")
    if head_terms is not None:
        out_dir = Path(args.out_dir)
        mod_prefix = args.module_prefix
        ns_prefix = f"Generated.{mod_prefix}"
        anchor = find_smooth_anchor((Decimal(t_lo)+Decimal(t_hi))/2)
        files = emit_top_osfft_pure_init(
            out_dir, mod_prefix, ns_prefix, t0_num, h_num, t_shift, M, K, c_idx,
            nu, R, du_num, du_shift, max_gap80, anchor, [], [], False, p_chunks,
            beta96, step2_neg, chunk_records, st_fin_in, pb_fin_out)
        chunks, fmap = emit_top_osfft_chunks_and_p3(
            out_dir, mod_prefix, ns_prefix, chunk_records, st_fin_in, pb_fin_out, chunks_per_file=(8 if head_terms==8191 else 4))
        glue = emit_top_osfft_closed_window_lean(
            out_dir, mod_prefix, ns_prefix, nu, anchor, [], chunk_records, fmap)
        files = emit_q40([*files, *chunks, glue], mod_prefix)
        return files, anchor, grid_res, t0_num, h_num

    # 3. Select tight 1-grid-step alternating even/odd coarse brackets & certify every target window
    eps_z = 2.0 * (eps_grid48 / float(Q48)) + 2e-5
    if direct and t_lo <= 100000:
        eps_z = max(0.0030,eps_z)
    tight_brackets, even_idxs, odd_idxs, init_neg = select_tight_even_odd_brackets(z_vals, eps_z)
    if args.q40:
        even_idxs,odd_idxs=[],[]
    anchor128 = find_smooth_anchor(tc_dec)
    guard = buf-1
    gl,gh = span_lo-guard,span_hi+guard
    t3 = time.perf_counter()
    zeros = grid_candidates(gl,gh,t0_dec,h_dec,nu,s_grid,args.scan_rate,args.poly16,first_order)
    print(f"  Search time {time.perf_counter()-t3:.3f}s")
    gt_full = [g for _, g in zeros if Decimal(span_lo) < g <= Decimal(span_hi)]
    fast = FastWindows(tight_brackets, s_grid, t0_num, h_num, t_shift, nu,
                       eps_grid48,gl,gh,zeros,all_stencils=args.q40,poly16=args.poly16,first_order=first_order,sharp=sharp)
    before=fast.partition(gl,span_lo)
    after=fast.partition(span_hi,gh)
    pre_specs=[]
    for i,(wl,wh) in enumerate(sub_bounds):
        w=fast.partition(wl,wh,args.max_width,relax_to)
        w.update(name=f'w{i}',in_chain=True,band=compute_mid_err_band(w['merged'],den,wl*den,args.H_cutoff,args.t_max_num))
        pre_specs.append(w)
    slices=[before]+pre_specs+[after]
    for w,v in zip(slices,slices[1:]):
        assert w['hi']==v['lo'] and w['n_lo']+len(w['merged'])==v['n_lo']
    tight_cert_gains=[row for w in slices for row in w['merged']]
    assert all(a[1]<b[0] for a,b in zip(tight_cert_gains,tight_cert_gains[1:]))
    assert sum(len(w['merged']) for w in pre_specs)==len(gt_full)
    print('Guard brackets',len(before['merged']),len(after['merged']))
    win_specs: List[Dict[str, object]] = []
    for sp in pre_specs:
        wl, wh, n_lo_idx, merged_w = sp["lo"], sp["hi"], sp["n_lo"], sp["merged"]
        lo_start_n, steps_lo = build_turing_lower_steps(wl, n_lo_idx, den, tight_cert_gains)
        hi_up_n, steps_hi = build_turing_upper_steps(wh, n_lo_idx + len(merged_w), den, tight_cert_gains)
        sp["lo_start_n"] = lo_start_n
        sp["hi_up_n"] = hi_up_n
        sp["steps_lo"] = steps_lo
        sp["steps_hi"] = steps_hi
        n_coarse = len(sp["even_pairs"]) + len(sp["odd_pairs"])
        print(f"  Window {sp['name']} ({wl}, {wh}]: zeros={len(merged_w)} (coarse={n_coarse}, sinc_fb={len(sp['fallback_pairs'])}, close_pair_zeros={sp['n_cp']}) | Turing steps=({len(steps_lo)}, {len(steps_hi)}) | maxW={sp['band']['max_w']/den:.5f} | Q30={sp['band']['q30']}")
        win_specs.append(sp)
    if args.emit_lean:
        out_dir = Path(args.out_dir)
        mod_prefix = args.module_prefix or ".".join(out_dir.parts)
        ns_prefix = f"Generated.{mod_prefix}"
        files = emit_top_osfft_pure_init(
            out_dir, mod_prefix, ns_prefix,
            t0_num, h_num, t_shift, M, K, c_idx, nu, R, du_num, du_shift, max_gap80,
            anchor128, even_idxs, odd_idxs, init_neg, p_chunks, beta96, step2_neg, chunk_records, st_fin_in, pb_fin_out,
        )
        cfiles, fmap = emit_top_osfft_chunks_and_p3(out_dir, mod_prefix, ns_prefix, chunk_records, st_fin_in, pb_fin_out, chunks_per_file=4)
        files.extend(cfiles)
        st_files = emit_top_osfft_sinc_turing_and_glue(
            out_dir, mod_prefix, ns_prefix, t0_num, h_num, t_shift, nu, den, eps_grid48,
            anchor128, win_specs, fast, chunk_records, fmap,
            H_cutoff=args.H_cutoff, t_max_num=args.t_max_num, tail_height=args.tail_height,
        )
        files.extend(st_files)
        cw = emit_top_osfft_closed_window_lean(
            out_dir, mod_prefix, ns_prefix, nu, anchor128, win_specs, chunk_records, fmap,
            H_cutoff=args.H_cutoff, t_max_num=args.t_max_num, tail_height=args.tail_height,
        )
        files.append(cw)
        if nu > 70805 or args.poly16 or direct:
            for f in [*st_files, cw]:
                s=f.read_text()
                s=s.replace("import Psi094.Stage2.TabGlue","import Psi094.Stage2.WideGlue")
                s=s.replace("Buthe.Opt.OSFFTSincTabQ48","Psi094.Stage2.Wide")
                for name in ("grids","fallback"):
                    s=s.replace("_root_.Psi094.Stage2."+name,"_root_.Psi094.Stage2.WideGlue."+name)
                if args.poly16:
                    s=s.replace("import Psi094.Stage2.WideGlue","import Psi094.Interp.Bracket")
                    s=s.replace("_root_.Psi094.Stage2.WideGlue.fallback_sound",
                                "_root_.Psi094.Interp.fallback_sound")
                if direct:
                    s=s.replace('Psi094.Stage2.WideGlue','Psi094.Direct.Glue')
                    s=s.replace('Psi094.Stage2.Wide','Psi094.Direct')
                    s=s.replace('import Psi094.Interp.Bracket','import Psi094.Direct.Bracket')
                    s=s.replace('_root_.Psi094.Interp.', '_root_.Psi094.Direct.Poly.')
                    s=''.join(l for l in s.splitlines(keepends=True)
                              if not l.strip().startswith(('p0_96 :=','p1_96 :=','p2_128 :=')))
                if first_order:
                    s=s.replace('import Psi094.Direct.Bracket','import Psi094.RS.Batch')
                    if f==cw:
                        for spec in win_specs:
                            key=spec["name"]
                            start=s.index(f"theorem {key}_closed :")
                            a=s.index("  have hHasZero :",start)
                            b=s.index("  exact closedStage2Window_of_oneShot_with_band",a)
                            proof=s[a:b].replace("  have hHasZero :",f"theorem {key}_roots :")
                            s=s[:start]+proof+"\n"+s[start:a]+s[b:].replace("hHasZero hCount",key+"_roots hCount",1)
                    s=s.replace('_root_.Psi094.Direct.Poly.checkBracket','_root_.Psi094.RS.Batch.checkBracket')
                    s=s.replace('_root_.Psi094.Direct.Poly.fallback_sound','_root_.Psi094.RS.Batch.fallback_sound')
                    if sharp:s=s.replace('Psi094.RS.Batch','Psi094.RS.TightBatch')
                f.write_text(s)
        if args.q40:
            files=emit_q40(files,mod_prefix)
        manifest = dict(interval=[span_lo,span_hi], count=len(gt_full), den=den,
            search="grid-only", precision=PRECISION, R=R,
            windows=[{k:w[k] for k in ('name','lo','hi','n_lo','band','merged')} for w in win_specs],
            grid=dict(M=M,K=K,nu=nu,eps_grid48=eps_grid48,taylor48=grid_res["taylor48"],sieve48=grid_res["sieve48"],conv48=6*grid_res["max_conv_err48"]), H=args.H_cutoff,
            modules=[mod_prefix+'.'+f.stem for f in files])
        if direct:
            manifest["correction"]="rs1" if first_order else "direct"
            if sharp:manifest["tight"]=True
            manifest["requested_width"]=args.max_width
            manifest["width_cap"]=relax_to or args.max_width
            manifest["width_histogram"]={}
            for w in win_specs:
                for a,b in w['merged']:
                    hist=manifest["width_histogram"]
                    hist[b-a]=hist.get(b-a,0)+1
            seen=0
            for a,b in fast.certs:
                for c in [a,b]:
                    v=math.isqrt(c*10**20*(1<<192)//(den*628318530717958647692))-(nu<<96)
                    u=v>>48
                    seen+=int(min(abs(u-Q48//4),abs(u-Q48*3//4))*1550<=Q48)
            manifest["quarter_endpoints"]=seen
            manifest["num_touch"]=sum(b["kind"]=="touch" for b in fast.certs.values())
            manifest["num_interp"]=len(fast.certs)-manifest["num_touch"]
        if args.poly16:
            manifest["interpolation"]="poly16"
            manifest["point_error48"]=(eps_grid48*7>>2)+14000
        (out_dir/'manifest.json').write_text(json.dumps(manifest,indent=1)+'\n')
        print("Wrote",len(files),"modules to",out_dir)
    print(f"Done in {time.perf_counter() - t_start:.2f}s.")


def main():
    ap = argparse.ArgumentParser(description="Production Stage-2 Closed-Window .lean Certificate Batch Generator")
    ap.add_argument("--q40", action="store_true", help="Direct chirps, 324-bit packing, and independent stencil checks")
    ap.add_argument("--tight",action="store_true",help="Use certified 0.84 remainder with nu >= 100 (implies --rs1)")
    ap.add_argument("--rs1",action="store_true",help="Use both correction terms for 16-point stencils (enables --q40 --direct --poly16)")
    ap.add_argument("--direct",action="store_true",help="Integer square root and both removable RS singularities")
    ap.add_argument("--relax-to",type=int,help="Double width for a failed row up to this cap, with the resulting width rechecked")
    ap.add_argument("--poly16",action="store_true",help="Checked 16-point polynomial interpolation")
    ap.add_argument("--scan-rate", type=int, default=128, help="Grid search samples per unit height")
    ap.add_argument("--t-lo", type=int, required=True, help="Start height (integer)")
    ap.add_argument("--t-hi", type=int, required=True, help="End height (integer)")
    ap.add_argument("--out-dir", type=Path, default=Path("Psi094/Stage2/Trial"))
    ap.add_argument("--module-prefix", type=str, default="")
    ap.add_argument("--window-width", type=int, default=48, help="Sub-window width (integer)")
    ap.add_argument("--buffer-width", type=int, default=16, help="Turing buffer width on each side")
    ap.add_argument("--max-width",type=int,help="Max bracket width in Q20 units")
    ap.add_argument("--max-windows", type=int, default=8, help="Max consecutive windows to generate")
    ap.add_argument("--sieve-chunks", type=int, default=12, help="Number of pure-Init sieve chunks")
    ap.add_argument("--H-cutoff", type=int, default=31500000000)
    ap.add_argument("--t-max-num", type=int, default=44)
    ap.add_argument("--tail-height", type=int, default=3000100000000)
    ap.add_argument("--emit-lean", action="store_true", help="Emit standalone compilable .lean modules")
    args = ap.parse_args()
    run_top_osfft_pipeline(args)


if __name__ == "__main__":
    main()

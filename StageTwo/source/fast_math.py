"""Decimal candidates adapted from tools/bench_fast_topwindow.py. All acceptance checks run in Lean."""
from __future__ import annotations
import decimal
from decimal import Decimal
import math
decimal.getcontext().prec = 80
Q48 = 1 << 48
B48 = 1 << 60
Q96 = 1 << 96
Q128 = 1 << 128
MASK48 = (1 << 48) - 1
MASK64 = (1 << 64) - 1
MASK96 = (1 << 96) - 1

EPS_WEIGHT_TAB48 = 2815000

def dec_pi() -> Decimal:
    # Machin-like high-precision pi
    def atan(x: Decimal) -> Decimal:
        x2 = x * x
        term = x
        s = x
        k = 1
        while True:
            term = -term * x2
            add = term / (2 * k + 1)
            if abs(add) < Decimal("1e-75"):
                break
            s += add
            k += 1
        return s
    return Decimal(4) * (Decimal(4) * atan(Decimal(1) / Decimal(5)) - atan(Decimal(1) / Decimal(239)))

PI = dec_pi()
TWO_PI = Decimal(2) * PI

def dec_cos_sin(x: Decimal) -> tuple[Decimal, Decimal]:
    # reduce mod 2pi
    k = int((x / TWO_PI).to_integral_value())
    x = x - Decimal(k) * TWO_PI
    c = Decimal(1)
    s = x
    t_c = Decimal(1)
    t_s = x
    x2 = x * x
    for n in range(1, 50):
        t_c = -t_c * x2 / Decimal((2 * n - 1) * (2 * n))
        t_s = -t_s * x2 / Decimal((2 * n) * (2 * n + 1))
        c += t_c
        s += t_s
        if abs(t_c) < Decimal("1e-75") and abs(t_s) < Decimal("1e-75"):
            break
    return c, s

def dec_atan(x: Decimal) -> Decimal:
    x2 = x * x
    term = x
    s = x
    k = 1
    while True:
        term = -term * x2
        add = term / (2 * k + 1)
        if abs(add) < Decimal("1e-75"):
            break
        s += add
        k += 1
    return s

def theta_approx_2_0(t: Decimal) -> Decimal:
    a = Decimal(1) / Decimal(16) + t * t / Decimal(4)
    term1 = (t / Decimal(4)) * a.ln()
    term2 = -(t / Decimal(2)) * (Decimal(1) + PI.ln())
    term3 = -(Decimal(1) / Decimal(4)) * (PI / Decimal(2) - dec_atan(Decimal(1) / (Decimal(2) * t)))
    term4 = -(t / Decimal(2)) / (Decimal(12) * a)
    term5 = (Decimal(3) * (Decimal(1) / Decimal(16)) * (t / Decimal(2)) - (t / Decimal(2)) ** 3) / (Decimal(360) * a ** 3)
    return term1 + term2 + term3 + term4 + term5

def hardy_z_err_rs0(t: Decimal) -> Decimal:
    # hardyZErrorBoundRS₀ t = 0.0053 * t^(-5/4) + 0.011 * t^(-15/4) + 0.00044 * t^(-3/4) (approx; check exact!)
    # Wait: compute generous safe upper bound matching Opt/OSFFTSincTabQ48.lean & FastStage2!
    # In FastStage2, computeRSGeom computes exact errBound; at t=3e10, hardyZErrorBoundRS0 ~ 1.7e-8 (~4.8e6 / 2^48).
    t_q = t.sqrt().sqrt()  # t^(1/4)
    return (Decimal("0.0053") / (t * t_q) + Decimal("0.011") / (t**3 * t_q**3) +
            Decimal("0.00044") / (t_q**3) + Decimal("1e-6"))  # placeholder; will read exact formula

def n48_sub(x: int, y: int) -> int:
    return x + B48 - y

def n48_add(x: int, y: int) -> int:
    return x + y - B48

def n48_mul(x: int, y: int) -> int:
    neg = False
    if x < B48:
        ax = B48 - x
        neg = not neg
    else:
        ax = x - B48
    if y < B48:
        ay = B48 - y
        neg = not neg
    else:
        ay = y - B48
    p = (ax * ay) >> 48
    return B48 - p if neg else B48 + p

def n48_abs48(x: int) -> int:
    return (B48 - x) if x < B48 else (x - B48)

def n48_val(x: int) -> Decimal:
    return Decimal(x - B48) / Decimal(Q48)

def hardy_z_err_rs0_exact(t: Decimal) -> Decimal:
    T = t / TWO_PI
    s = T.sqrt()
    q = s.sqrt()
    t34 = Decimal(1) / (q * s)
    t54 = Decimal(1) / (q * T)
    t154 = t34 / (T * T * T)
    return (Decimal(25) / Decimal(4)) * t54 + (Decimal(1) / Decimal(32)) * t154 + (Decimal(13) / Decimal(10)) * t34

def correction_exact(p: Decimal) -> Decimal:
    # The quotient has removable singularities at both quarters.
    if p==Decimal('0.25') or p==Decimal('0.75'):
        return Decimal('0.5')
    num, _ = dec_cos_sin(TWO_PI * (p * p - p - Decimal(1) / Decimal(16)))
    den, _ = dec_cos_sin(TWO_PI * p)
    return num / den

def gauss_sinc_exact(x: Decimal) -> Decimal:
    g_alpha = Decimal(625) / Decimal(5618)
    e = (-g_alpha * x * x).exp()
    if x == 0:
        return e
    _, s = dec_cos_sin(PI * x)
    return (s / (PI * x)) * e

def build_window_anchor(NU, T0_NUM, H_NUM, T_SHIFT, DEN, EPS_GRID48, P_LO_WIN, P_HI_WIN) -> dict:
    t_lo = Decimal(P_LO_WIN) / Decimal(DEN)
    t_hi = Decimal(P_HI_WIN) / Decimal(DEN)
    log_nu = Decimal(NU).ln()
    T_lo = t_lo / TWO_PI
    T_hi = t_hi / TWO_PI
    u_lo = T_lo.sqrt()
    u_hi = T_hi.sqrt()
    assert int(u_lo) == NU and int(u_hi) == NU, (int(u_lo), int(u_hi))

    tnq_lo = Decimal(1) / u_lo.sqrt()
    tnq_hi = Decimal(1) / u_hi.sqrt()
    tnq_mid = (tnq_lo + tnq_hi) / Decimal(2)
    tNegQuarter48 = int((tnq_mid * Decimal(Q48)).to_integral_value())
    # error across window plus F128 rounding margin
    tnq_spread = max(abs(Decimal(tNegQuarter48) / Decimal(Q48) - tnq_lo),
                     abs(Decimal(tNegQuarter48) / Decimal(Q48) - tnq_hi))
    tNegQuarterErr48 = int(math.ceil(float(tnq_spread * Decimal(Q48)))) + 1000

    err_rs0 = hardy_z_err_rs0_exact(t_lo)
    errRS0_48 = int(math.ceil(float(err_rs0 * Decimal(Q48)))) + 2000

    # Phase anchor: thetaApprox(2, 0, tLo) - (log(nu)/2) * tLo, in turns mod 1
    theta_lo = theta_approx_2_0(t_lo)
    phi0_turns = (theta_lo - (log_nu / Decimal(2)) * t_lo) / TWO_PI
    phi0_frac = phi0_turns - Decimal(int(math.floor(phi0_turns)))
    if phi0_frac < 0:
        phi0_frac += Decimal(1)
    phi0T96 = int((phi0_frac * Decimal(Q96)).to_integral_value()) & MASK96

    # phi1 = (log(nu)/2 + log(1 + pLo/nu)) / (2*pi) = log(u_lo / sqrt(nu)) / (2*pi)
    p_lo = u_lo - Decimal(NU)
    phi1_turns = (log_nu / Decimal(2) + (Decimal(1) + p_lo / Decimal(NU)).ln()) / TWO_PI
    phi1T96 = int((phi1_turns * Decimal(Q96)).to_integral_value())

    # phi2 = 1 / (4 * t_lo * 2*pi)
    phi2_turns = Decimal(1) / (Decimal(4) * t_lo * TWO_PI)
    phi2T128 = int((phi2_turns * Decimal(Q128)).to_integral_value())

    # This is a proposed bound only. checkSincWindowAnchor recomputes the
    # full F128 enclosure, and the bound is charged to the sign tests.
    # At 3.75e10 the older allowance of 50000 fails (required 77973).
    span = int(t_hi - t_lo) + 1
    allowance = 50000 if NU <= 70805 else 120000
    phiErr48 = allowance + (Q48 * span**3) // (12 * int(t_lo)**2) + Q48 // (4 * int(t_lo))

    # p(t) = sqrt(t/(2pi)) - nu = p0 + p1*dt - p2*dt^2
    p0_96 = int((p_lo * Decimal(Q96)).to_integral_value())
    p1 = Decimal(1) / (Decimal(4) * PI * u_lo)
    p1_96 = int((p1 * Decimal(Q96)).to_integral_value())
    p2 = Decimal(1) / (Decimal(32) * PI * PI * u_lo * u_lo * u_lo)
    p2_128 = int((p2 * Decimal(Q128)).to_integral_value())

    # lipSlope48: (floor(sqrt(nu))+1) * log(nu) / den
    sqrt_nu_hi = math.isqrt(NU) + 1
    lip_val = Decimal(sqrt_nu_hi) * log_nu / Decimal(DEN)
    lipSlope48 = int(math.ceil(float(lip_val * Decimal(Q48)))) + 100

    return dict(
        ν=NU, t0Num=T0_NUM, hNum=H_NUM, tShift=T_SHIFT, den=DEN,
        pLoWin=P_LO_WIN, pHiWin=P_HI_WIN, epsGrid48=EPS_GRID48,
        tNegQuarter48=tNegQuarter48, tNegQuarterErr48=tNegQuarterErr48,
        errRS0_48=errRS0_48, phi0T96=phi0T96, phi1T96=phi1T96, phi2T128=phi2T128,
        phiErr48=phiErr48, p0_96=p0_96, p1_96=p1_96, p2_128=p2_128,
        lipSlope48=lipSlope48,
    )

def eval_tab_endpoint_budget(wa: dict, pNum: int, uFloor: int, sGrid: list[tuple[int, int]]) -> tuple[int, Decimal]:
    """Mirror checkSincTabQ48Endpoint error budget + compute approximate Z(t)."""
    pShift = pNum << wa["tShift"]
    diff = pShift - wa["t0Num"] * wa["den"]
    hDen = wa["hNum"] * wa["den"]
    loU = uFloor * hDen
    remU = diff - loU
    assert 0 <= remU < hDen
    uFrac48 = (remU << 48) // hDen
    u_frac_dec = Decimal(uFrac48) / Decimal(Q48)

    # Exact weights at stencil j = 0..25 (u - (uFloor - 12 + j) = u_frac + 12 - j)
    w_list = []
    for j in range(26):
        x = u_frac_dec + Decimal(12 - j)
        w_dec = gauss_sinc_exact(x)
        w_n48 = B48 + int((w_dec * Decimal(Q48)).to_integral_value())
        w_list.append(w_n48)

    sumS48 = sum(n48_abs48(r) + n48_abs48(im) for r, im in sGrid)
    sumW48 = sum(n48_abs48(w) for w in w_list)
    # Approximate sHat
    sHat_re = sum(n48_val(r) * n48_val(w) for (r, _), w in zip(sGrid, w_list))
    sHat_im = sum(n48_val(im) * n48_val(w) for (_, im), w in zip(sGrid, w_list))
    sHatAbs48 = int(math.ceil(float((abs(sHat_re) + abs(sHat_im)) * Decimal(Q48)))) + 50000

    tR = Decimal(pNum) / Decimal(wa["den"])
    pR = (tR / TWO_PI).sqrt() - Decimal(wa["ν"])
    corrRaw = correction_exact(pR)
    corrRawAbs48 = int(math.ceil(float(abs(corrRaw) * Decimal(Q48)))) + (1 << 29)

    rotErr48 = wa["phiErr48"] + 137
    sumPhi48 = sumW48 + 26 * EPS_WEIGHT_TAB48
    tGrid = ((2 * wa["epsGrid48"] * sumPhi48) >> 48) + 2
    tWeight = ((2 * EPS_WEIGHT_TAB48 * sumS48) >> 48) + 110
    # Direct and Wide both use 240 even for small nu. This also dominates
    # the original 222 legacy threshold, without relying on the mode here.
    tTrunc = (240 * Q48) // 10000000 + 2
    tRot = ((2 * rotErr48 * sHatAbs48) >> 48) + 2
    epsCorr48 = (((wa["tNegQuarter48"] * (1 << 28)) >> 48) + 2) + \
                ((((corrRawAbs48 + (1 << 28)) * wa["tNegQuarterErr48"]) >> 48) + 2) + 1
    tRS = epsCorr48 + wa["errRS0_48"]
    totErr = tGrid + tWeight + tTrunc + tRot + tRS + 50_000_000  # tiny ~1.8e-7 safety margin for LUT rounding

    # Approximate Z(t)
    phi = theta_approx_2_0(tR) - (Decimal(wa["ν"]).ln() / Decimal(2)) * tR
    c_rot, s_rot = dec_cos_sin(phi)
    sgn = Decimal(-1) if (wa["ν"] % 2 == 0) else Decimal(1)
    tnq = Decimal(1) / ((tR / TWO_PI).sqrt().sqrt())
    z_approx = Decimal(2) * (c_rot * sHat_re - s_rot * sHat_im) + sgn * tnq * corrRaw
    return totErr, z_approx

def eval_touch_nudge_budget(wa: dict, m: int, pNum: int, dUlp: int, sVal: tuple[int, int],
                            padding=50_000_000) -> tuple[int, Decimal]:
    tR = Decimal(pNum) / Decimal(wa["den"])
    pR = (tR / TWO_PI).sqrt() - Decimal(wa["ν"])
    corrRaw = correction_exact(pR)
    corrRawAbs48 = int(math.ceil(float(abs(corrRaw) * Decimal(Q48)))) + (1 << 29)
    sAbs48 = n48_abs48(sVal[0]) + n48_abs48(sVal[1])
    rotErr48 = wa["phiErr48"] + 137
    epsPoly48 = wa["epsGrid48"] + dUlp * wa["lipSlope48"]
    tPoly = 2 * epsPoly48
    tRot = ((2 * rotErr48 * sAbs48) >> 48) + 2
    epsCorr48 = (((wa["tNegQuarter48"] * (1 << 28)) >> 48) + 2) + \
                ((((corrRawAbs48 + (1 << 28)) * wa["tNegQuarterErr48"]) >> 48) + 2) + 1
    totErr = tPoly + tRot + epsCorr48 + wa["errRS0_48"] + 4 + padding

    phi = theta_approx_2_0(tR) - (Decimal(wa["ν"]).ln() / Decimal(2)) * tR
    c_rot, s_rot = dec_cos_sin(phi)
    sgn = Decimal(-1) if (wa["ν"] % 2 == 0) else Decimal(1)
    tnq = Decimal(1) / ((tR / TWO_PI).sqrt().sqrt())
    z_approx = Decimal(2) * (c_rot * n48_val(sVal[0]) - s_rot * n48_val(sVal[1])) + sgn * tnq * corrRaw
    return totErr, z_approx


def eval_poly16(wa, p, start, grid, *, first_order=False, sharp=False):
    """Propose integer weights and sign for the checked 16-point transfer."""
    step = 49152
    assert len(grid)==16 and wa["hNum"]==step and wa["den"]==1<<20 and wa["tShift"]==20
    off = p-(wa["t0Num"]+start*step)
    assert 7*step<=off<8*step
    D=math.factorial(15)*step**15
    ds=[step*j-off for j in range(16)]
    common=math.prod(ds)
    if not common:
        weights=[0 if d else D for d in ds]
    else:
        weights=[common//d*(-1)**j*math.comb(15,j) for j,d in enumerate(ds)]
    assert sum(weights)==D and 4*sum(map(abs,weights))<=7*D
    assert abs(common)*400000<=D*(1<<20)
    v=tuple(sum(w*s[k] for w,s in zip(weights,grid))//D for k in (0,1))
    assert min(v)>0
    if first_order:
        from rs1 import propose
        return propose(wa,p,v,sharp=sharp)
    a={**wa,"epsGrid48": (7*wa["epsGrid48"]>>2)+14000, "t0Num":p}
    return eval_touch_nudge_budget(a,0,p,0,v,padding=4096)

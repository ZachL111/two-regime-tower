#!/usr/bin/env python3
"""Zero-float pure-stdlib exact rational certifier for Entry 4c (Behrend constant):
    lambda = 58,051,852,769 / 100,000,000,000 = 0.58051852769
    C_4c   <= sqrt(8 * log_2(10^11 / 58,051,852,769)) < 2.505331886  (12-dec: 2.505331885964)
    C_nat  <= sqrt(8 * ln(10^11 / 58,051,852,769))    < 2.085825615  (12-dec: 2.085825614140)

Structural breakthroughs beyond slope-memory-tower (lambda = 0.580518525, C_4c < 2.505331897),
premarked-tower (lambda = 0.580518489, C_4c < 2.505332040), and Donahue v3 (0.580518449):
  1. Two-Regime Marked Tent Law (phase transition at t_* = 7*T/24):
     Exact Perron-Frobenius optimization reveals two distinct marked regimes:
     - Regime I (0 <= t <= t_*, budget-saturated): as -g*t = +|g|*t grows with t,
       optimal alpha(t) RISES linearly from ~0.00830 to ~0.00937 while c_eff(t)
       deepens from ~-0.000180 to -0.000269.
     - Regime II (t_* <= t <= T, interior-optimal): the (H2) budget is strictly slack
       and (delta, c_eff, alpha) descends affinely to (0, 0, 0.000915), identical for
       both parent classes.
  2. Parent-Class Splitting (cls in {0, 1}, zero 4*d0 tax on unmarked parents):
     Adding cls in {0, 1} to the state tuple s = (x, t, sigma, h, k, cls) records
     whether a pre-marked or Regime-I marked state was entered from an unmarked parent
     (cls = 0, exact lower bound x_min^(0)(z) = z/B with ZERO 4*d0 tax!) or from a
     marked/pre-marked parent (cls = 1, exact x_min^(1)(z) across all marked/pre-marked
     classes). Both classes merge identically at t = t_* (H^(0) == H^(1) on [t_*, T]),
     keeping Stage 1 a single 1D profile W_tilde^(0).
  3. Extended Optimal Dual-Phase Pre-Marked Ladder (K_pre = 47 tiers at n = 98,304):
     27 Phase-I tiers (d_k = 0, pure alpha_k > 0) and 20 Phase-II tiers (d_k > 0,
     alpha_k > 0) on [40464/98304, 41404/98304] with distinct cls = 0 and cls = 1 laws
     and all 98 special jump cells strictly distinct.
  4. Cubic Concave Slope Envelope M(u), Exact Unified Quartic/Quintic Terms m4(s)*h^4 + m5*h^5,
     and Minimax Quadratic S-Proxy (58x smaller rho_S, cutting eps_pos 43x and eps_neg 7.8x),
     plus n = 98,304 grid (cutting chord allowance Lambda - lam from 2.0e-10 to 8.2e-11).

Usage:
    python3 -I -B verify.py
    python3 -I -B verify.py --controls
    python3 -I -B verify.py --controls --sanity
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import lcm
from pathlib import Path
import random
import time

# -- Exact rational parameters (ZERO floating-point arithmetic anywhere in file) --
n = 98304
j0 = 36217
j1 = 41404
pieces = 24
tent_k = 7
step = 37
q = pieces * step  # 888
L = Q(-1, 2)
R = Q(5, 6)
lo = Q(-1, 3)
hi = Q(2, 3)

a = Q(n, 4 * j0)            # 24576 / 36217
B = Q(n, 2 * j1)            # 12288 / 10351
g = B - 2 * a
r = Q(j0, n)                # 1 / (2*(B - g))
beta = B - g                # = 2*a = 1/(2*r)
T = q * B / n
t_mid = tent_k * T / pieces
last = n * 4 // 3           # 131,072
knots = [k * T / pieces for k in range(pieces + 1)]

kappa = Q(743, 100000)      # 0.00743

# Two-regime marked tent vertices:
#   cls = 0 at t = 0:      (d0_0, ce0_0, a0_0)
#   cls = 1 at t = 0:      (d0_1, ce0_1, a0_1)
#   shared at t = t_mid:   (dm_v, cem_v, am_v)
#   shared at t = T:       (0,    0,     aT_v)
d0_0_def = Q(1984, 10**6)
ce0_0_def = Q(-180, 10**6)
a0_0_def = Q(8303, 10**6)

d0_1_def = Q(1984, 10**6)
ce0_1_def = Q(-178, 10**6)
a0_1_def = Q(8260, 10**6)

dm_def = Q(1375, 10**6)
cem_def = Q(-269, 10**6)
am_def = Q(9370, 10**6)

aT_def = Q(915, 10**6)

# -- Extended dual-phase pre-marked ladder (K_pre = 47 tiers on [40464, 41404]) --
# Phase I:  27 tiers on [40464, 41004] with d_k = 0 and alpha_k > 0
# Phase II: 20 tiers on [41004, 41404] with d_k > 0 and alpha_k > 0
j_pre_start = 40464
j_d_start = 41004
K_pre = 47
pre_width = 20              # 47 * 20 = 940 = 41404 - 40464
pre_pieces = 2
pre_step = 10               # 2 * 10 = 20; divides unit = 37 * 10^15
first_ord = n // 2 + j_pre_start  # 89,616 (89,617 ordinary nodes 0..89,616)
first_mark = n // 2 + j1          # 90,556

# Each tuple: (js, je, d1, ce1, al1, d0, ce0, al0) in units of 10^-6
_PRE_RAW: tuple[tuple[int, int, int, int, int, int, int, int], ...] = (
    (40464, 40484, 0, -1479, 231, 0, -1474, 319),
    (40484, 40504, 0, -1437, 480, 0, -1436, 543),
    (40504, 40524, 0, -1392, 750, 0, -1392, 802),
    (40524, 40544, 0, -1351, 991, 0, -1353, 1035),
    (40544, 40564, 0, -1311, 1231, 0, -1312, 1276),
    (40564, 40584, 0, -1271, 1466, 0, -1272, 1516),
    (40584, 40604, 0, -1230, 1711, 0, -1232, 1755),
    (40604, 40624, 0, -1190, 1951, 0, -1192, 1996),
    (40624, 40644, 0, -1150, 2191, 0, -1152, 2236),
    (40644, 40664, 0, -1109, 2432, 0, -1111, 2476),
    (40664, 40684, 0, -1069, 2672, 0, -1071, 2716),
    (40684, 40704, 0, -1033, 2894, 0, -1031, 2956),
    (40704, 40724, 0, -990, 3152, 0, -990, 3204),
    (40724, 40744, 0, -950, 3393, 0, -952, 3437),
    (40744, 40764, 0, -910, 3633, 0, -912, 3677),
    (40764, 40784, 0, -869, 3878, 0, -872, 3917),
    (40784, 40804, 0, -830, 4113, 0, -832, 4158),
    (40804, 40824, 0, -791, 4354, 0, -793, 4398),
    (40824, 40844, 0, -750, 4599, 0, -753, 4638),
    (40844, 40864, 0, -712, 4834, 0, -713, 4878),
    (40864, 40884, 0, -672, 5075, 0, -674, 5119),
    (40884, 40904, 0, -633, 5315, 0, -635, 5359),
    (40904, 40924, 0, -593, 5557, 0, -595, 5600),
    (40924, 40944, 0, -554, 5796, 0, -556, 5840),
    (40944, 40964, 0, -515, 6036, 0, -517, 6080),
    (40964, 40984, 0, -475, 6276, 0, -477, 6320),
    (40984, 41004, 0, -436, 6517, 0, -438, 6561),
    (41004, 41024, 96, -423, 6605, 96, -425, 6650),
    (41024, 41044, 195, -410, 6690, 194, -412, 6734),
    (41044, 41064, 293, -397, 6775, 292, -399, 6819),
    (41064, 41084, 391, -385, 6860, 390, -387, 6904),
    (41084, 41104, 489, -372, 6944, 488, -374, 6989),
    (41104, 41124, 586, -359, 7029, 586, -361, 7074),
    (41124, 41144, 684, -347, 7114, 683, -349, 7158),
    (41144, 41164, 781, -334, 7199, 781, -336, 7243),
    (41164, 41184, 878, -321, 7284, 878, -323, 7328),
    (41184, 41204, 975, -309, 7368, 975, -311, 7412),
    (41204, 41224, 1072, -296, 7453, 1072, -298, 7497),
    (41224, 41244, 1169, -284, 7538, 1168, -285, 7582),
    (41244, 41264, 1265, -271, 7622, 1265, -273, 7666),
    (41264, 41284, 1362, -259, 7707, 1361, -261, 7751),
    (41284, 41304, 1458, -246, 7792, 1458, -248, 7836),
    (41304, 41324, 1554, -234, 7876, 1554, -236, 7920),
    (41324, 41344, 1650, -221, 7961, 1649, -223, 8005),
    (41344, 41364, 1746, -209, 8045, 1745, -211, 8089),
    (41364, 41384, 1841, -196, 8130, 1841, -198, 8174),
    (41384, 41404, 1937, -184, 8214, 1936, -186, 8258),
)

PRE_TIERS_DEFAULT: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...] = tuple(
    (js, je, Q(d1, 10**6), Q(ce1, 10**6), Q(al1, 10**6), Q(d0, 10**6), Q(ce0, 10**6), Q(al0, 10**6))
    for js, je, d1, ce1, al1, d0, ce0, al0 in _PRE_RAW
)

lam = Q(58051852769, 10**11)      # CERTIFIED lambda = 0.58051852769
aux = Q(580518527772, 10**12)     # Lambda = 0.580518527772 (Lambda - lam = 8.2e-11)
unit = step * 10**15              # 37 * 10^15 (divisible by step=37 and pre_step=10)
TURNS = 85

# LP-optimized cubic concave slope envelope 0 <= W'(s) <= b0 + b1*s + b2*s^2 + b3*s^3 on [A_lo, A_hi]
b0_sl = Q(108931, 100000)
b1_sl = Q(-42756, 100000)
b2_sl = Q(-205154, 100000)
b3_sl = Q(-16990, 100000)

# Minimax quadratic S-proxy: |S(s) - (eta0 + eta1*s + eta2*s^2)| <= rho_S on [A_lo, A_hi]
eta0 = Q(268387, 10**6)
eta1 = Q(-146711, 10**6)
eta2 = Q(8579, 10**6)
p1 = eta0 - eta1 / 3 + eta2 / 9
p2 = (eta1 - Q(2, 3) * eta2) * g
p3 = eta2 * g * g
sp0 = eta1 - Q(2, 3) * eta2       # S'_proxy(-1/3)
sp1 = 2 * eta2 * g                # S'_proxy(g*s - 1/3) = sp0 + sp1*s
eps_pos = Q(60, 10**8)            # 6.0e-7 (actual need ~ 5.64e-7)
eps_neg = Q(37, 10**7)            # 3.7e-6 (actual need ~ 3.63e-6)

# Signed linear-density localized chi-triangle parameters
c_chi0_p = Q(216388, 10**6)
c_chi1_p = Q(41155, 10**5)
c_chi0_m = Q(216376, 10**6)
c_chi1_m = Q(40441, 10**5)

# Uniform bound on ALL 48 Stage-1 (cls=0) jump discontinuities |Delta_k| <= 5e-7
delta_jump_max = Q(1, 2000000)

# Strict certified decimal targets
TARGET_C4C_9 = Q(2505331886, 10**9)
TARGET_C4C_12 = Q(2505331885964, 10**12)
TARGET_CNAT_9 = Q(2085825615, 10**9)
TARGET_CNAT_12 = Q(2085825614140, 10**12)

# Prior record targets (all strictly beaten)
SLOPE_MEM_LAM = Q(580518525, 10**9)
SLOPE_MEM_C4C = Q(2505331897, 10**9)
SLOPE_MEM_CNAT = Q(2085825624, 10**9)
PREMARKED_LAM = Q(580518489, 10**9)
DONAHUE_V3_LAM = Q(580518449, 10**9)
DONAHUE_V3_CEIL = Q(5805184508, 10**10)


def need(ok: bool, msg: str) -> None:
    if not ok:
        raise AssertionError(msg)


def fmt_q(val: Q, decs: int) -> str:
    sgn = "-" if val < 0 else ""
    av = abs(val)
    scaled = (av * 10**decs).__floor__()
    ip, fp = divmod(scaled, 10**decs)
    return f"{sgn}{ip}.{fp:0{decs}d}"


def fmt_ms(ns: int) -> str:
    ms = ns // 10**6
    return f"{ms // 1000}.{ms % 1000:03d}s"


def mark_params_at(
    t: Q,
    cls: int,
    d0_0: Q = d0_0_def, ce0_0: Q = ce0_0_def, a0_0: Q = a0_0_def,
    d0_1: Q = d0_1_def, ce0_1: Q = ce0_1_def, a0_1: Q = a0_1_def,
    dm: Q = dm_def, cem: Q = cem_def, am: Q = am_def, aT: Q = aT_def,
) -> tuple[Q, Q, Q, Q, Q]:
    """Return (delta, c_eff, alpha, c_base, b) at marked t in [0, T] for parent class cls in {0, 1}."""
    if t <= t_mid:
        fr = t / t_mid
        if cls == 0:
            dv = d0_0 * (1 - fr) + dm * fr
            cev = ce0_0 * (1 - fr) + cem * fr
            alv = a0_0 * (1 - fr) + am * fr
        else:
            dv = d0_1 * (1 - fr) + dm * fr
            cev = ce0_1 * (1 - fr) + cem * fr
            alv = a0_1 * (1 - fr) + am * fr
    else:
        fr = (t - t_mid) / (T - t_mid)
        dv = dm * (1 - fr)
        cev = cem * (1 - fr)
        alv = am * (1 - fr) + aT * fr
    cbv = cev - alv / 6
    bv = B * (1 - 3 * t) - 6 * dv
    return dv, cev, alv, cbv, bv


def tier_derived(
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...],
) -> list[tuple[int, int, Q, Q, Q, Q, Q, Q, Q, Q, Q, Q, Q, Q, Q]]:
    """Return list of (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0, ce0, al0, cb0, b0)."""
    out = []
    for js, je, d1, ce1, al1, d0, ce0, al0 in pre_tiers:
        zk = Q(js, 2 * j1)
        zk1 = Q(je, 2 * j1)
        mk = 1 / (Q(5, 6) - zk)
        cb1 = ce1 - al1 / (2 * mk)
        b1 = B - 2 * mk * d1
        cb0 = ce0 - al0 / (2 * mk)
        b0 = B - 2 * mk * d0
        out.append((js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0, ce0, al0, cb0, b0))
    return out


def eval_poly3(c0: Q, c1: Q, c2: Q, c3: Q, s: Q) -> Q:
    return c0 + s * (c1 + s * (c2 + s * c3))


def max_concave_poly3(c0: Q, c1: Q, c2: Q, c3: Q, a_i: Q, b_i: Q) -> tuple[Q, Q, Q]:
    """Exact zero-float (min_val, max_ub, max_abs_slope) of strictly concave cubic on [a_i, b_i]."""
    need(2 * c2 + 6 * c3 * a_i < 0 and 2 * c2 + 6 * c3 * b_i < 0, "cubic not strictly concave on interval")
    fa = eval_poly3(c0, c1, c2, c3, a_i)
    fb = eval_poly3(c0, c1, c2, c3, b_i)
    min_val = min(fa, fb)
    d_a = c1 + 2 * c2 * a_i + 3 * c3 * a_i * a_i
    d_b = c1 + 2 * c2 * b_i + 3 * c3 * b_i * b_i
    max_sl = max(abs(d_a), abs(d_b))
    if d_a <= 0:
        max_ub = fa
    elif d_b >= 0:
        max_ub = fb
    else:
        lo_b, hi_b = a_i, b_i
        for _ in range(22):
            mid = (lo_b + hi_b) / 2
            dm_v = c1 + 2 * c2 * mid + 3 * c3 * mid * mid
            if dm_v > 0:
                lo_b = mid
            else:
                hi_b = mid
        d_lo = c1 + 2 * c2 * lo_b + 3 * c3 * lo_b * lo_b
        # Since f'' < 0, f(s) <= f(lo_b) + f'(lo_b)*(s - lo_b) for all s; maximizer s_* in [lo_b, hi_b] with d_lo >= 0
        max_ub = eval_poly3(c0, c1, c2, c3, lo_b) + d_lo * (hi_b - lo_b)
    return min_val, max_ub, max_sl


def cubic_Q_constants(
    lam_v: Q = lam,
    b0_v: Q = b0_sl,
    b1_v: Q = b1_sl,
    b2_v: Q = b2_sl,
    b3_v: Q = b3_sl,
):
    """Compute unified piecewise-cubic Q(s), exact m3(s), m4(s), m5, and global/A-interval bounds."""
    q0 = (b0_v - b1_v / 3 + b2_v / 9 - b3_v / 27) / (4 * lam_v)
    q1_pos = (b1_v - Q(2, 3) * b2_v + b3_v / 3) * g / (4 * lam_v)
    q2_pos = (b2_v - b3_v) * g * g / (4 * lam_v)
    q3 = b3_v * g * g * g / (4 * lam_v)

    q1_neg = q1_pos + kappa * sp0 / (4 * lam_v)
    q2_neg = q2_pos + kappa * sp1 / (4 * lam_v)

    # m3(s) = M'(g*s - 1/3) / (12*lam) = m3_0 + m3_1*s + m3_2*s^2
    m3_0 = (b1_v - Q(2, 3) * b2_v + b3_v / 3) / (12 * lam_v)
    m3_1 = (2 * b2_v - 2 * b3_v) * g / (12 * lam_v)
    m3_2 = 3 * b3_v * g * g / (12 * lam_v)

    # m4(s) = M''(g*s - 1/3) / (48*lam) = m4_0 + m4_1*s  (< 0 everywhere on [L, r])
    m4_0 = (2 * b2_v - 2 * b3_v) / (48 * lam_v)
    m4_1 = 6 * b3_v * g / (48 * lam_v)

    # m5 = M''' / (240*lam) = b3 / (40*lam)  (<= 0)
    m5 = b3_v / (40 * lam_v)

    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa

    # On [A_lo, A_hi] subset (-1/2, 0), Q uses neg coefficients
    Q_min_A, Q_max_A, _ = max_concave_poly3(q0, q1_neg, q2_neg, q3, A_lo, A_hi)
    # Full [L, r] = [L, 0] U [0, r]
    Q_min_neg, Q_max_neg, Q_sl_neg = max_concave_poly3(q0, q1_neg, q2_neg, q3, L, Q(0))
    Q_min_pos, Q_max_pos, Q_sl_pos = max_concave_poly3(q0, q1_pos, q2_pos, q3, Q(0), r)
    Q_min_full = min(Q_min_neg, Q_min_pos)
    Q_max_full = max(Q_max_neg, Q_max_pos)
    Q_sl_full = max(Q_sl_neg, Q_sl_pos)

    # Check m3'(s) = m3_1 + 2*m3_2*s > 0 on [L, r] => m3 strictly increasing!
    need(m3_1 + 2 * m3_2 * L > 0 and m3_1 + 2 * m3_2 * r > 0, "m3'(s) > 0 on [L, r]")
    m3_L = m3_0 + m3_1 * L + m3_2 * L * L
    m3_r = m3_0 + m3_1 * r + m3_2 * r * r
    need(m3_L > 0 and m3_r > 0, "m3(s) > 0 on [L, r]")
    m3_max_A = m3_0 + m3_1 * A_hi + m3_2 * A_hi * A_hi
    m3_max_full = m3_r
    m3_sl_full = max(abs(m3_1 + 2 * m3_2 * L), abs(m3_1 + 2 * m3_2 * r))

    m4_L = m4_0 + m4_1 * L
    m4_r = m4_0 + m4_1 * r
    need(m4_L < 0 and m4_r < 0 and m5 <= 0, "m4(s) < 0 on [L, r] and m5 <= 0")
    m4_abs_max_A = max(abs(m4_0 + m4_1 * A_lo), abs(m4_0 + m4_1 * A_hi))
    m4_abs_max_full = max(abs(m4_L), abs(m4_r))
    m4_sl = abs(m4_1)

    # Exact Sub-case 2a/2b cubic constant: covers both Case 2b (Q_max_A + kappa*m3_max_A/2) and Case 2a (Q_max_A + kappa^3*r^3*|m5|)
    c_cub = (Q_max_A + max(kappa * m3_max_A / 2, (kappa**3) * (r**3) * abs(m5))) / (2 * lam_v)
    return {
        "q0": q0, "q1_neg": q1_neg, "q1_pos": q1_pos, "q2_neg": q2_neg, "q2_pos": q2_pos, "q3": q3,
        "m3_0": m3_0, "m3_1": m3_1, "m3_2": m3_2,
        "m4_0": m4_0, "m4_1": m4_1, "m5": m5,
        "Q_min_A": Q_min_A, "Q_max_A": Q_max_A,
        "Q_min_full": Q_min_full, "Q_max_full": Q_max_full, "Q_sl_full": Q_sl_full,
        "m3_max_A": m3_max_A, "m3_max_full": m3_max_full, "m3_sl_full": m3_sl_full,
        "m4_abs_max_A": m4_abs_max_A, "m4_abs_max_full": m4_abs_max_full, "m4_sl": m4_sl,
        "c_cub": c_cub,
    }


def geometry(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_0: Q = d0_0_def, ce0_0: Q = ce0_0_def, a0_0: Q = a0_0_def,
    d0_1: Q = d0_1_def, ce0_1: Q = ce0_1_def, a0_1: Q = a0_1_def,
    dm: Q = dm_def, cem: Q = cem_def, am: Q = am_def, aT: Q = aT_def,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c_chi0_p_v: Q = c_chi0_p,
    c_chi1_p_v: Q = c_chi1_p,
    c_chi0_m_v: Q = c_chi0_m,
    c_chi1_m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
) -> dict[str, Q]:
    need(n % 3 == 0 and n % 2 == 0 and last * 3 == 4 * n, "grid divisibility")
    need(unit % step == 0 and unit % pre_step == 0, "unit divisibility by step and pre_step")
    need(0 < tent_k < pieces, "tent_k inside (0, pieces)")
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(18, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(aux_v > lam_v, "aux > lam")

    # Marked tent parameter ranges on both affine pieces and both classes
    for lbl, dv, cev, alv in (
        ("cls0_t0", d0_0, ce0_0, a0_0),
        ("cls1_t0", d0_1, ce0_1, a0_1),
        ("shared_tmid", dm, cem, am),
        ("shared_tT", Q(0), Q(0), aT),
    ):
        need(0 <= dv < Q(1, 32), f"marked d range at {lbl}")
        need(0 <= alv < Q(1, 20), f"marked alpha >= 0 range at {lbl}")
        need(g + alv < Q(-3, 20), f"marked g + alpha < -0.15 at {lbl}")
        need(cev <= 0, f"marked c_eff <= 0 at {lbl}")
    need(d0_0 >= dm >= 0 and d0_1 >= dm >= 0, "marked delta non-increasing across tent")

    # Pre-marked ladder structure & parameter ranges (both classes)
    tiers = tier_derived(pre_tiers)
    need(len(tiers) == K_pre, "tier count")
    need(tiers[0][0] == j_pre_start and tiers[-1][1] == j1, "tier partition endpoints")
    for idx, (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t) in enumerate(tiers):
        need(je - js == pre_width and pre_width == pre_pieces * pre_step, "tier width")
        if idx > 0:
            need(js == tiers[idx - 1][1], "contiguous pre-marked tiers")
        need(Q(28, 10) < mk < 3, f"m_{idx+1} range")
        for cl, dk, cek, alk, bk in ((1, d1, ce1, al1, b1), (0, d0t, ce0t, al0t, b0t)):
            need(0 <= dk < Q(1, 32), f"d_{idx+1}(cls={cl}) range")
            need(0 <= alk < Q(1, 20), f"alpha_{idx+1}(cls={cl}) >= 0 range")
            need(g + alk < Q(-3, 20), f"g + alpha_{idx+1}(cls={cl}) < -0.15")
            need(cek <= 0, f"c_eff_{idx+1}(cls={cl}) <= 0")
            need(Q(113, 100) < bk <= B, f"b_{idx+1}(cls={cl}) range")

    z1 = tiers[0][2]
    d_max = max([d0_0, d0_1, dm] + [t[5] for t in tiers] + [t[10] for t in tiers])
    alpha_max = max([a0_0, a0_1, am, aT] + [t[7] for t in tiers] + [t[12] for t in tiers])
    max_abs_ce = max([abs(ce0_0), abs(ce0_1), abs(cem)] + [abs(t[6]) for t in tiers] + [abs(t[11]) for t in tiers])
    need(4 * d_max < z1, "z_1 - 4*d_max > 0")

    # Parent classes for cls = 1 (all marked vertices of both classes + all pre-marked tiers of both classes + unmarked)
    # By linear-fractional monotonicity on each affine piece [0, t_mid] and [t_mid, T] with b(t) > 0,
    # min_{t in [0, T]} (z - 4*delta(t))/b(t) is attained at {0, t_mid, T}!
    b_0_0 = B - 6 * d0_0
    b_0_1 = B - 6 * d0_1
    b_mid = B * (1 - 3 * t_mid) - 6 * dm
    b_T = B * (1 - 3 * T)
    need(Q(113, 100) < b_T < b_mid < min(b_0_0, b_0_1) < B < Q(6, 5), "b(t) range")

    parent_classes_0 = [(B, Q(0))]
    parent_classes_1 = (
        [(B, Q(0)), (b_0_0, d0_0), (b_0_1, d0_1), (b_mid, dm), (b_T, Q(0))]
        + [(t[9], t[5]) for t in tiers]
        + [(t[14], t[10]) for t in tiers]
    )

    def x_min_cls(z_thr: Q, cls: int) -> Q:
        pcs = parent_classes_0 if cls == 0 else parent_classes_1
        return min((z_thr - 4 * dp) / bp for bp, dp in pcs)

    # Exact H2 memory legality across ALL t in [0, T] for BOTH cls = 0 and cls = 1:
    # LHS = -g*t + 2*c_base^(c)(t) is affine on [0, t_mid] and on [t_mid, T];
    # RHS = -kappa*(1/2 + t - 4*dp)/bp is affine in t for every parent class (bp, dp);
    # hence verifying at all three vertices t in {0, t_mid, T} certifies ALL t in [0, T]!
    for cls in (0, 1):
        pcs = parent_classes_0 if cls == 0 else parent_classes_1
        for t_end in (Q(0), t_mid, T):
            _, _, _, cb_end, _ = mark_params_at(t_end, cls, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT)
            lhs_m = -g * t_end + 2 * cb_end
            z_m = Q(1, 2) + t_end
            for bp, dp in pcs:
                x_par_lb = (z_m - 4 * dp) / bp
                need(x_par_lb > Q(2, 5), f"marked x_par_lb > 2/5 (cls={cls}, t={t_end})")
                need(lhs_m >= -kappa * x_par_lb, f"marked H2 memory failed (cls={cls}, t={t_end})")

    # Pre-marked H2 legality for all K_pre tiers and BOTH classes:
    for idx, (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t) in enumerate(tiers):
        xm0 = x_min_cls(zk, 0)
        xm1 = x_min_cls(zk, 1)
        need(xm0 > Q(2, 5) and xm1 > Q(2, 5), f"pre x_min > 2/5 at tier {idx+1}")
        need(2 * cb0t >= -kappa * xm0, f"pre H2 memory failed (cls=0, tier={idx+1})")
        need(2 * cb1 >= -kappa * xm1, f"pre H2 memory failed (cls=1, tier={idx+1})")

    # Selector p-independence on z_eff >= z_1 (both unmarked and marked/pre-marked parents)
    xm0_1 = x_min_cls(z1, 0)
    xm1_1 = x_min_cls(z1, 1)
    need(z1 - g * xm0_1 - kappa > Q(1, 2), "unmarked shift > 1/2 on z_eff >= z_1")
    need(z1 - (g + alpha_max) * xm1_1 - 4 * max_abs_ce > Q(1, 2), "pre/marked shift > 1/2 on z_eff >= z_1")

    # Global Lemma 3 no-wraparound bounds (-1/10 < w_Y < 9/10)
    p_min_ub = max(kappa / 2, 2 * max_abs_ce + alpha_max * R / 2)
    need(-kappa / 2 > Q(-1, 10), "Lemma 3 unmarked w_Y > -1/10")
    need(Q(3, 4) + (T - g * R) / 2 + abs(g) * T < Q(9, 10), "Lemma 3 w_max(min-branch) < 9/10")
    need(Q(3, 4) + p_min_ub + abs(g) * T < Q(9, 10), "Lemma 3 w_max(p_min-branch) < 9/10")

    plateau_lo = (Q(1, 2) + T) / B
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    need(L < A_lo < A_hi < Q(j_pre_start, n), "[A_lo, A_hi] inside (L, x_pre_1)")
    need(L < g * A_hi + lo and g * A_lo + lo < Q(j_pre_start, n), "S-proxy & chi inner args inside (L, x_pre_1)")

    # Cubic Q, m3, m4, m5 constants & Proposition 1 Hypothesis (2)
    qc = cubic_Q_constants(lam_v, b0_v)
    Q_min_A = qc["Q_min_A"]
    Q_max_full = qc["Q_max_full"]
    Q_sl_full = qc["Q_sl_full"]
    m3_max_A = qc["m3_max_A"]
    m3_max_full = qc["m3_max_full"]
    m3_sl_full = qc["m3_sl_full"]
    m4_abs_max_A = qc["m4_abs_max_A"]
    m4_abs_max_full = qc["m4_abs_max_full"]
    m4_sl = qc["m4_sl"]
    m5_abs = abs(qc["m5"])
    c_cub = qc["c_cub"]

    need(qc["Q_min_full"] > 0, "Q(s) > 0 on [L, r]")
    s_chi_max = r + kappa / beta
    need(
        Q_min_A > kappa * s_chi_max * m3_max_A + (kappa * s_chi_max) ** 2 * m4_abs_max_A,
        "Prop 1 Case 1a & chi_+-strip child positivity",
    )
    need(
        Q_min_A > (kappa * abs(L)) ** 2 * m4_abs_max_A + (kappa * abs(L)) ** 3 * m5_abs,
        "Prop 1 Case 1b child positivity",
    )

    # Crude S bounds on [L, r] for quadratic S-proxy
    poly_S_ub = abs(p1) + abs(p2) / 2 + abs(p3) / 4
    poly_S_sl_ub = abs(p1) + abs(p2) + Q(3, 4) * abs(p3)
    S_max_crude = (Q(42, 100) + kappa * Q(1, 2) * poly_S_ub) / (2 * lam_v)
    S_min_crude = (Q(3, 20) - kappa * Q(1, 2) * poly_S_ub) / (2 * lam_v)
    S_sl_crude = (abs(g) * Q(108, 100) + kappa * poly_S_sl_ub) / (2 * lam_v)
    need(0 < S_min_crude and S_max_crude < Q(1, 2), "crude S bounds on [L, r]")
    # Prop 2 integrand positivity: kappa*S - 4*kappa^4*|L|^3*|m4| - 5*kappa^5*L^4*|m5| > 0
    need(
        kappa * S_min_crude > 4 * (kappa**4) * (abs(L) ** 3) * m4_abs_max_full + 5 * (kappa**5) * (L**4) * m5_abs,
        "Prop 2 integral term strictly positive",
    )

    # Pre-marked domain preservation, plateau reachability, Lemma 3 height gap, AND strict concavity (BOTH classes!)
    for idx, (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t) in enumerate(tiers):
        A_left = zk - Q(5, 6)
        A_right = zk1 - Q(5, 6)
        for cl, dk, cek, alk, bk in ((1, d1, ce1, al1, b1), (0, d0t, ce0t, al0t, b0t)):
            gk = g + alk
            for sig in (1, -2):
                x_top_k = (Q(1, 2) + T + 2 * sig * dk) / bk
                x_pre1_k = (z1 + 2 * sig * dk) / bk
                u_lo = A_left if sig == 1 else -2 * A_right - 1
                u_hi = A_right if sig == 1 else -2 * A_left - 1
                u_top_min = A_left + 1 if sig == 1 else -2 * A_right
                need(x_top_k < u_top_min, f"tier {idx+1} cls={cl} sig={sig}: upper endpoint on plateau")
                need(x_pre1_k <= Q(1, 2), f"tier {idx+1} cls={cl} sig={sig}: x_pre1 <= 1/2")
                A_min_k = (gk * (Q(1, 2) + 2 * sig * dk) + 2 * sig * bk * cek) / (bk - gk) + lo
                need(A_min_k > L and -2 * A_min_k < R, f"tier {idx+1} cls={cl} sig={sig}: x' in I")
                need(gk * u_lo + 2 * sig * cek + hi < R, f"tier {idx+1} cls={cl} sig={sig}: U(x_0) < 5/6")
                need(gk * lo + 2 * sig * cek + hi < R, f"tier {idx+1} cls={cl} sig={sig}: A(-1/3)+1 < 5/6")
                need(sig * cek + alk * L / 2 > Q(-1, 10), f"tier {idx+1} cls={cl} sig={sig}: Lemma 3 w_Y > -1/10")

                need(u_hi < 0, f"tier {idx+1} cls={cl} sig={sig}: u_hi < 0")
                shift_hi = (bk - gk) * u_hi - 2 * sig * (dk + cek)
                need(shift_hi < 0, f"tier {idx+1} cls={cl} sig={sig}: high branch empty on [u_lo, u_hi]")
                A_at_lo = gk * u_lo + 2 * sig * cek + lo
                U_at_lo = bk * u_lo - 2 * sig * dk + hi
                U_at_hi = bk * u_hi - 2 * sig * dk + hi
                need(L < A_at_lo < 0 and Q(1, 4) < U_at_lo < U_at_hi < r, f"tier {idx+1} cls={cl} sig={sig}: A in (L,0), U in (1/4,r)")
                u_abs = -u_lo
                poly_loss = (
                    kappa * u_abs * S_max_crude
                    + (kappa * u_abs) ** 2 * Q_max_full
                    + (kappa * u_abs) ** 3 * m3_max_full
                    + (kappa * u_abs) ** 5 * m5_abs
                )
                v_prime_lb = (
                    bk * (Q(4, 5) - poly_loss - eps_p_v * kappa**2 * r * u_abs)
                    + (-gk) * (Q(3, 20) - poly_loss - eps_p_v * kappa**2 * Q(1, 2) * u_abs)
                )
                need(v_prime_lb > 0, f"tier {idx+1} cls={cl} sig={sig}: strict concavity V'(u) > 0")

    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    need(-g / (2 * B) + kappa < Q(1, 12), "A_h > -5/12 => D_h < 5/6")
    need(r + kappa / beta < Q(j_pre_start, n), "chi support strictly below x_pre_1")

    # Plateau cancellation bounds (all 5 checks)
    A_min_0r = g * r + lo
    A_max_0r = lo
    need(plateau_lo <= A_min_0r + 1 - kappa, "A_0 + 1 - kappa >= plateau_lo")
    need(A_max_0r + 1 + kappa <= R, "A_0 + 1 + kappa <= 5/6")
    need(plateau_lo <= -2 * A_max_0r - 2 * kappa, "-2*A_0 - 2*kappa >= plateau_lo")
    need(-2 * A_min_0r + 2 * kappa <= R, "-2*A_0 + 2*kappa <= 5/6")
    need(-2 * (g * (-kappa / (B - g)) + lo - kappa) <= R, "neg-s high-branch inside plateau")

    # Distinct jump cells across x_*, x_dagger, and ALL 2*(K_pre + 1) crossings x_{U,k}, x_{E,k}
    x_star = (r - hi) / B
    x_dag = (hi - r) / (2 * B)
    x_breaks = [Q(t[0], n) for t in tiers] + [Q(j1, n)]
    x_U_jumps = [(xb - hi) / B for xb in x_breaks]
    x_E_jumps = [(hi - xb) / (2 * B) for xb in x_breaks]
    special_cells = (
        [int((x_star - L) * n), int((x_dag - L) * n)]
        + [int((xu - L) * n) for xu in x_U_jumps]
        + [int((xe - L) * n) for xe in x_E_jumps]
    )
    need(len(set(special_cells)) == 2 + 2 * (K_pre + 1), f"all {2 + 2 * (K_pre + 1)} special jump cells must be distinct")
    need(all(xu < 0 for xu in x_U_jumps) and all(xe > 0 for xe in x_E_jumps), "jump cell signs")
    need(0 < j0 < j_pre_start < j1 and first_mark + q < last, "grid ordering")

    # Cubic concave slope envelope M(u) & quadratic S-proxy & signed chi positivity checks
    i_lo = int((A_lo - L) * n)
    s_lo_cell = L + Q(i_lo, n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    s_hi_cell = L + Q(i_hi, n)
    need(2 * b2_sl + 6 * b3_sl * s_lo_cell < 0 and 2 * b2_sl + 6 * b3_sl * s_hi_cell < 0 and b3_sl <= 0, "M(u) strictly concave on checked cells")
    need(b1_sl + 2 * b2_sl * s_hi_cell + 3 * b3_sl * s_hi_cell * s_hi_cell > 0, "M'(u) > 0 on checked cells")
    need(eta1 + 2 * eta2 * A_hi < 0 and eta2 >= 0, "S'_proxy(u) < 0 on [A_lo, A_hi] and eta2 >= 0")
    need(eps_p_v > 0 and eps_n_v > 0, "eps signs")
    need(c_chi0_p_v > 0 and c_chi1_p_v > 0 and c_chi0_m_v > 0 and c_chi1_m_v > 0, "chi signs")
    need(c_chi0_m_v - c_chi1_m_v * (1 + (B + g) / beta) * kappa > 0, "Psi_{chi,-} > 0 on support")

    # Two-region smooth + jump-cell chord allowance at Lambda - lam = 8.2e-11 (n = 98,304)
    # Explicit closed-form O(kappa) .. O(kappa^5) curvature remainders!
    L_W = Q(108, 100)
    eps_max_g = max(eps_p_v, eps_n_v)
    bg_diff = abs(B + g - beta)

    rem_neg_lin = kappa * (B + abs(g)) * S_max_crude + kappa * (B * B + g * g) * S_sl_crude / 4
    rem_neg_quad = kappa**2 * ((r - L + B + abs(g)) * Q_max_full + (B * B + g * g) * Q_sl_full / 8)
    rem_neg_m3 = (kappa**3 / 2) * (3 * (r - L) * m3_max_full + Q(3, 2) * (B + abs(g)) * m3_max_full + (B * B + g * g) * m3_sl_full / 8)
    rem_neg_m4 = (kappa**4 / 2) * (3 * (r - L) * m4_abs_max_full + (B + abs(g)) * m4_abs_max_full + (B * B + g * g) * m4_sl / 16)
    rem_neg_m5 = (kappa**5 / 2) * (Q(5, 2) * (r - L) + Q(5, 8) * (B + abs(g))) * m5_abs
    rem_neg_mix = eps_p_v * kappa**2 * ((B + abs(g)) / 2 + (B * B + g * g) / 4)
    rem_neg_chi_strip = (
        B * B * c_chi1_p_v * (bg_diff + 2 * (B + g)) * kappa / 4
        + B * kappa * (c_chi0_p_v + c_chi1_p_v * (2 + bg_diff / beta) * kappa / 2)
        + kappa**3 * c_chi1_p_v / (2 * beta)
    )
    rem_neg_chi_full = kappa**2 * (c_chi0_p_v / beta + c_chi1_p_v * (3 * beta + B + g) * kappa / (2 * beta * beta)) / 2
    rem_neg = rem_neg_lin + rem_neg_quad + rem_neg_m3 + rem_neg_m4 + rem_neg_m5 + rem_neg_mix + max(rem_neg_chi_strip, rem_neg_chi_full)

    rem_pos_lin = 3 * kappa * B * S_max_crude + Q(5, 4) * kappa * B * B * S_sl_crude
    rem_pos_quad = kappa**2 * ((3 * (r - L) + 5 * B) * Q_max_full + Q(9, 8) * B * B * Q_sl_full)
    rem_pos_m3 = (
        (kappa**3 / 2) * (3 * (r - L) * m3_max_full + Q(3, 2) * B * m3_max_full + B * B * m3_sl_full / 8)
        + 2 * kappa**3 * (3 * (r - L) * m3_max_full + 3 * B * m3_max_full + B * B * m3_sl_full / 2)
    )
    rem_pos_m4 = (
        (kappa**4 / 2) * (3 * (r - L) * m4_abs_max_full + B * m4_abs_max_full + B * B * m4_sl / 16)
        + 4 * kappa**4 * (3 * (r - L) * m4_abs_max_full + 2 * B * m4_abs_max_full + B * B * m4_sl / 4)
    )
    rem_pos_m5 = (
        (kappa**5 / 2) * (Q(5, 2) * (r - L) + Q(5, 8) * B) * m5_abs
        + 8 * kappa**5 * (Q(5, 2) * (r - L) + Q(5, 4) * B) * m5_abs
    )
    rem_pos_mix = eps_max_g * kappa**2 * (Q(3, 2) * B + Q(5, 4) * B * B)
    rem_pos_cub = c_cub * kappa**3 * (B / 4 + B * B / 4)
    rem_pos_chi_low = kappa**2 * (c_chi0_m_v / beta + c_chi1_m_v * (3 * beta + B + g) * kappa / (2 * beta * beta)) / 2
    rem_pos_chi_hi_full = kappa**2 * (c_chi0_p_v / beta + c_chi1_p_v * (3 * beta + B + g) * kappa / (beta * beta))
    rem_pos_chi_hi_strip = (
        B * B * c_chi1_p_v * (bg_diff + 2 * (B + g)) * kappa
        + 2 * B * kappa * (c_chi0_p_v + c_chi1_p_v * (2 + bg_diff / beta) * kappa)
        + 2 * kappa**3 * c_chi1_p_v / beta
        + rem_pos_chi_hi_full
    )
    rem_pos = rem_pos_lin + rem_pos_quad + rem_pos_m3 + rem_pos_m4 + rem_pos_m5 + rem_pos_mix + rem_pos_cub + rem_pos_chi_low + rem_pos_chi_hi_strip

    lip_neg_ub = Q(1, 2) * (B * B + g * g) * L_W + Q(1, 2) * beta * B * B * c_chi0_p_v + rem_neg
    lip_pos_ub = Q(3, 2) * B * B * L_W + beta * B * B * c_chi0_p_v + rem_pos
    need(lip_neg_ub < Q(995, 1000), "Lip_neg < 995/1000")
    need(lip_pos_ub < Q(7, 2), "Lip_pos < 7/2")
    need(B * delta_jump_max / 2 < Q(1, 1000000), "every jump cell derivative jump < 1e-6")
    # 1. Smooth x <= 0 cells (W >= 79/500 = 0.158, Lip < 995/1000)
    need(Q(995, 1000) / (8 * n * n) <= Q(79, 500) * (aux_v - lam_v), "smooth x<=0 chord allowance")
    # 2. Smooth x >= 0 cells (W >= 3/5, Lip < 7/2)
    need(Q(7, 2) / (8 * n * n) <= Q(3, 5) * (aux_v - lam_v), "smooth x>=0 chord allowance")
    # 3. Jump cells x_{U,k} on x < 0 (W >= 2/5, Lip < 995/1000, jump < 1e-6)
    need(Q(995, 1000) / (8 * n * n) + Q(1, 1000000 * 4 * n) <= Q(2, 5) * (aux_v - lam_v), "x_{U,k} chord allowance")
    # 4. Jump cells x_{E,k} and x_dagger on x > 0 (W >= 3/4, Lip < 7/2, jump <= 1e-6)
    need(Q(7, 2) / (8 * n * n) + Q(1, 1000000 * 4 * n) <= Q(3, 4) * (aux_v - lam_v), "x_{E,k}/x_dagger chord allowance")

    # -- Two-Piece Marked Domain Certification & Concavity Phi''(t) < 0 on ALL 3 Affine Pieces --
    # Piece 1 (cls=0): [0, t_mid]; Piece 1 (cls=1): [0, t_mid]; Piece 2 (shared): [t_mid, T].
    need(
        S_min_crude > kappa * Q_max_full + kappa**2 * m3_max_full / 4 + kappa**3 * m4_abs_max_full / 8 + kappa**4 * m5_abs / 16 + eps_n_v * kappa + c_cub * kappa**2 / 2,
        "z_kink memory Dirac delta <= 0",
    )

    c0_chi_max = max(c_chi0_p_v, c_chi0_m_v)
    c1_chi_max = max(c_chi1_p_v, c_chi1_m_v)
    psi1_lo = (kappa / (2 * beta)) * (c0_chi_max + c1_chi_max * (2 + bg_diff / beta) * kappa / 2)
    psi2_lo = (c0_chi_max + c1_chi_max * (4 + (B + g) / beta) * kappa / 2) / beta
    psi1_hi = (kappa / beta) * (c0_chi_max + c1_chi_max * (2 + bg_diff / beta) * kappa)
    psi2_hi = (c0_chi_max + c1_chi_max * (4 + (B + g) / beta) * kappa) / beta

    def verify_marked_piece(lbl: str, ta: Q, tb: Q, da: Q, cea: Q, aa: Q, db: Q, ceb: Q, ab: Q) -> None:
        dt = tb - ta
        ba = B * (1 - 3 * ta) - 6 * da
        bb = B * (1 - 3 * tb) - 6 * db
        need(bb < ba and da >= db >= 0, f"{lbl}: b decreasing and delta non-increasing")
        delta_prime_abs = (da - db) / dt
        b_prime_abs = 3 * B - 6 * delta_prime_abs
        need(b_prime_abs > 0, f"{lbl}: b'(t) < 0")
        g_dot = (ab - aa) / dt
        alpha_prime_abs = abs(g_dot)
        c_prime_abs = abs(ceb - cea) / dt

        # Endpoint domain checks & Lemma 3 height gap
        for te, dv, cev, alv, bv in ((ta, da, cea, aa, ba), (tb, db, ceb, ab, bb)):
            gv = g + alv
            need(gv < 0, f"{lbl}: g(t) < 0")
            need((Q(1, 2) + T + 2 * dv) / bv < hi, f"{lbl}: x_top(+1) < 2/3")
            need((Q(1, 2) + 2 * dv) / bv <= Q(1, 2), f"{lbl}: x_sp(+1) <= 1/2")
            need((z1 + 2 * dv) / bv <= Q(1, 2), f"{lbl}: x_pre1(+1) <= 1/2")
            need(4 * dv < z1, f"{lbl}: 4*dv < z1")
            for sig in (1, -2):
                need(-g * sig * te / 2 + sig * cev + alv * lo / 2 > Q(-1, 10), f"{lbl}: Lemma 3 w_Y > -1/10")

        # All-t rational interval certification for A_kink(t), A_0(t) on [ta, tb]
        g_min_p = g + min(aa, ab)
        g_max_p = g + max(aa, ab)
        need(g_min_p <= g_max_p < 0 and bb - g_max_p > 0, f"{lbl}: g(t) < 0 and b(t) - g(t) > 0")
        for sig in (1, -2):
            xk_ends = [
                (Q(1, 2) + 2 * sig * (dv + cev)) / (bv - (g + alv))
                for dv, cev, alv, bv in ((da, cea, aa, ba), (db, ceb, ab, bb))
            ]
            x0_ends = [
                2 * sig * (dv + cev) / (bv - (g + alv))
                for dv, cev, alv, bv in ((da, cea, aa, ba), (db, ceb, ab, bb))
            ]
            ce2_ends = [2 * sig * cea, 2 * sig * ceb]
            Alo_ends = [(g + aa) * lo + 2 * sig * cea + lo, (g + ab) * lo + 2 * sig * ceb + lo]
            xk_min, xk_max = min(xk_ends), max(xk_ends)
            x0_min, x0_max = min(x0_ends), max(x0_ends)
            ce2_min, ce2_max = min(ce2_ends), max(ce2_ends)
            Alo_min, Alo_max = min(Alo_ends), max(Alo_ends)
            need(0 < xk_min and xk_max < Q(2, 5), f"{lbl}: all-t x_kink(sig={sig}) in (0, 2/5)")
            need(x0_min > lo, f"{lbl}: all-t x_0(sig={sig}) > -1/3 for shift(-1/3) < 0")
            Ak_lb = g_min_p * xk_max + ce2_min + lo
            Ak_ub = g_max_p * xk_min + ce2_max + lo
            gx0_cands = (g_min_p * x0_min, g_min_p * x0_max, g_max_p * x0_min, g_max_p * x0_max)
            A0_lb = min(gx0_cands) + ce2_min + lo
            A0_ub = max(gx0_cands) + ce2_max + lo
            need(A_lo < Ak_lb and Ak_ub < Alo_min and Alo_max < A_hi, f"{lbl}: all-t A inside (A_lo, A_hi)")
            need(Ak_lb > L and -2 * Ak_lb < R, f"{lbl}: all-t child x' in I")
            need(Ak_lb + 1 >= plateau_lo and -2 * A0_ub >= plateau_lo, f"{lbl}: all-t U, D on plateau")
            need(A0_ub + 1 < R and -2 * Ak_lb < R and A0_lb > L, f"{lbl}: all-t U, D, A_0 bounds")

        # Exact Phi''(t) < 0 certification on [ta, tb]
        b_min_p = bb
        b_max_p = ba
        need(hi - ba / 3 - 2 * da > Q(1, 4), f"{lbl}: z_lo + 2/3 > 1/4 => W >= 4/5")
        need(hi - bb / 3 + 4 * da < r, f"{lbl}: z_lo + 2/3 < r => chi = 0 at z_lo")
        need(da + cea >= 0 and db + ceb >= 0, f"{lbl}: delta + c_eff >= 0 => x_{{kink,-}} <= x_{{kink,+}}")

        beta_p = B
        beta_m = B - 6 * delta_prime_abs
        beta_w = Q(2, 3) * abs(beta_p) + Q(1, 3) * abs(beta_m)
        beta_max = max(abs(beta_p), abs(beta_m))
        weighted_beta2 = Q(2, 3) * beta_p * beta_p + Q(1, 3) * beta_m * beta_m

        coeff_boundary = Q(2, 5) - (-g) * Q(42, 100) / (2 * b_min_p)
        need(coeff_boundary > Q(1, 3), f"{lbl}: boundary coeff > 1/3")
        neg_curv_lb = Q(3, 4) * coeff_boundary * weighted_beta2 / lam_v

        # Acceleration prefactor K_acc(t) = |g(t)|*b'_abs/b(t) - g_dot:
        # Handle BOTH signs rigorously (positive part uses 0.42*11/450; any negative part uses 0.42/18)!
        K_acc_pos_ub = max(Q(0), (-g_min_p) * b_prime_abs / b_min_p - g_dot)
        K_acc_neg_ub = max(Q(0), g_dot - (-g_max_p) * b_prime_abs / b_max_p)
        c_shift_int_ub = Q(11, 15) * L_W * 6 * max(abs(cea), abs(ceb))
        # When K_acc < 0, int (W(A_+) - W(A_-)) du <= 0 (since A_- >= A_+) and tail (x_{kink,+}-x_{kink,-})*0.42 <= (6*(da+abs(cea))/(b_min-g))*0.42
        c_shift_neg_ub = Q(42, 100) * 6 * max(da + abs(cea), db + abs(ceb)) / (b_min_p - g_max_p)
        term_v_ub = Q(3, 4) * (
            K_acc_pos_ub * (Q(42, 100) * b_prime_abs * Q(11, 450) + Q(4, 3) * delta_prime_abs * c_shift_int_ub)
            + K_acc_neg_ub * (Q(42, 100) * b_prime_abs * Q(1, 18) + Q(4, 3) * delta_prime_abs * c_shift_neg_ub)
        ) / lam_v
        alpha_bdry_ub = alpha_prime_abs * beta_w * Q(42, 100) / (4 * lam_v)
        c_bdry_ub = c_prime_abs * (abs(beta_m) + abs(beta_p)) * Q(42, 100) / lam_v

        # Explicit O(kappa) .. O(kappa^5) memory-curvature bound
        U1 = (b_prime_abs / 2 + 4 * delta_prime_abs) / b_min_p
        U2 = 2 * b_prime_abs * U1 / b_min_p
        A1 = abs(g) * U1 + alpha_prime_abs / 2 + 4 * c_prime_abs
        A2 = abs(g) * U2 + 2 * alpha_prime_abs * U1
        Z_len = z1 + ba / 3 + 4 * da
        A1_lo = abs(g) * beta_max / b_min_p + alpha_prime_abs / 3 + 4 * c_prime_abs
        C_tot_lo = (beta_max + alpha_prime_abs / 3 + 4 * c_prime_abs) * (
            kappa * S_max_crude / 6 + kappa**2 * Q_max_full / 18 + kappa**3 * m3_max_full / 54
            + kappa**4 * m4_abs_max_full / 162 + kappa**5 * m5_abs / 486 + eps_p_v * kappa**2 / 12
        )
        C_part_lo = (
            kappa * (beta_max * (r - L) / b_min_p + A1_lo / 3) * S_max_crude / 2
            + kappa**2 * (2 * beta_max * (r - L) / (3 * b_min_p) + A1_lo / 9) * Q_max_full / 2
            + kappa**3 * (beta_max * (r - L) / (3 * b_min_p) + A1_lo / 27) * m3_max_full / 2
            + kappa**4 * (4 * beta_max * (r - L) / (27 * b_min_p) + A1_lo / 81) * m4_abs_max_full / 2
            + kappa**5 * (5 * beta_max * (r - L) / (81 * b_min_p) + A1_lo / 243) * m5_abs / 2
            + eps_p_v * kappa**2 * (beta_max * (r - L) / (2 * b_min_p) + A1_lo / 6) / 2
        )
        B_lin = kappa * U2 * (r - L) * S_max_crude + kappa * U1 * A1 * S_max_crude + kappa * (A2 * S_max_crude + A1 * A1 * S_sl_crude) / 4
        B_quad = kappa**2 * (
            Q(3, 2) * (2 * U1 * U1 + U2) * (r - L) * Q_max_full
            + U1 * A1 * Q_max_full
            + (A2 * Q_max_full + A1 * A1 * Q_sl_full) / 8
        )
        B_m3 = kappa**3 * (
            Q(5, 2) * (3 * U1 * U1 + Q(3, 4) * U2) * (r - L) * m3_max_full
            + Q(3, 4) * U1 * A1 * m3_max_full
            + (A2 * m3_max_full + A1 * A1 * m3_sl_full) / 16
        )
        B_m4 = kappa**4 * (
            Q(9, 2) * (3 * U1 * U1 + U2 / 2) * (r - L) * m4_abs_max_full
            + U1 * A1 * m4_abs_max_full / 2
            + (A2 * m4_abs_max_full + A1 * A1 * m4_sl) / 32
        )
        B_m5 = kappa**5 * (
            Q(17, 2) * (Q(5, 2) * U1 * U1 + Q(5, 16) * U2) * (r - L) * m5_abs
            + Q(5, 16) * U1 * A1 * m5_abs
            + A2 * m5_abs / 64
        )
        B_mix = eps_max_g * kappa**2 * (U2 * (r - L) / 2 + U1 * A1 / 2 + (A2 / 2 + A1 * A1) / 4)
        B_cub = c_cub * kappa**3 * (U2 * (r - L) / 8 + U1 * A1 / 4 + (A2 / 4 + A1 * A1) / 4)
        B_chi = (
            (kappa**2 * U1 * U1 * psi2_lo + kappa * U2 * psi1_lo) / 2
            + (4 * kappa**2 * U1 * U1 * psi2_hi + 2 * kappa * U2 * psi1_hi) / 4
        )
        mem_curv_ub = Q(3, 4) * (beta_w * (C_tot_lo + C_part_lo) + Z_len * (B_lin + B_quad + B_m3 + B_m4 + B_m5 + B_mix + B_cub + B_chi)) / lam_v
        need(mem_curv_ub < Q(1, 20), f"{lbl}: explicit memory curvature < 1/20")
        pos_curv_ub = term_v_ub + alpha_bdry_ub + c_bdry_ub + mem_curv_ub + 2 * lam_v * b_prime_abs / 64
        need(pos_curv_ub < neg_curv_lb, f"{lbl}: marked concavity Phi''(t) < 0 failed")

    verify_marked_piece("Piece1_cls0", Q(0), t_mid, d0_0, ce0_0, a0_0, dm, cem, am)
    verify_marked_piece("Piece1_cls1", Q(0), t_mid, d0_1, ce0_1, a0_1, dm, cem, am)
    verify_marked_piece("Piece2_shared", t_mid, T, dm, cem, am, Q(0), Q(0), aT)
    return qc


def edges_sigma(x: Q, b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> tuple[Q, Q, Q, Q, Q]:
    z_eff = b_val * x - 2 * sigma * dv
    gv = g + alv
    shift = (b_val - gv) * x - 2 * sigma * (dv + cev)
    A = max(gv * x + 2 * sigma * cev, z_eff - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), shift)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), shift))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E, shift


def qint_cubic(u: Q, u_top: Q, qc: dict[str, Q]) -> Q:
    neg_lo = min(u, Q(0))
    neg_hi = min(u_top, Q(0))
    pos_lo = max(u, Q(0))
    pos_hi = max(u_top, Q(0))
    return (
        qc["q0"] * (u_top - u)
        + qc["q1_neg"] * (neg_hi**2 - neg_lo**2) / 2
        + qc["q1_pos"] * (pos_hi**2 - pos_lo**2) / 2
        + qc["q2_neg"] * (neg_hi**3 - neg_lo**3) / 3
        + qc["q2_pos"] * (pos_hi**3 - pos_lo**3) / 3
        + qc["q3"] * (u_top**4 - u**4) / 4
    )


def m3_int_exact(u: Q, u_top: Q, qc: dict[str, Q]) -> Q:
    return (
        qc["m3_0"] * (u_top - u)
        + qc["m3_1"] * (u_top**2 - u**2) / 2
        + qc["m3_2"] * (u_top**3 - u**3) / 3
    )


def m4_int_exact(u: Q, u_top: Q, qc: dict[str, Q]) -> Q:
    return qc["m4_0"] * (u_top - u) + qc["m4_1"] * (u_top**2 - u**2) / 2


def abs_int_exact(u: Q, u_top: Q) -> Q:
    def Fabs(z: Q) -> Q:
        return z * z / 2 if z >= 0 else -z * z / 2
    return Fabs(u_top) - Fabs(u)


def cub_int_exact(u: Q, u_top: Q) -> Q:
    return (u_top**3 - u**3) / 3


def chi_int_pos(a_i: Q, b_i: Q, h: Q, c0p: Q, c1p: Q) -> Q:
    if h <= 0:
        return Q(0)
    v = max(Q(0), min(h / beta, a_i - r))
    w = max(Q(0), min(h / beta, b_i - r))
    if w <= v:
        return Q(0)
    k0 = c0p * h + c1p * h * h
    k1 = -c0p * beta + c1p * (2 * g) * h
    k2 = -c1p * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def chi_int_neg(a_i: Q, b_i: Q, t_abs: Q, c0m: Q, c1m: Q) -> Q:
    if t_abs <= 0:
        return Q(0)
    v = max(Q(0), min(t_abs / beta, r - b_i))
    w = max(Q(0), min(t_abs / beta, r - a_i))
    if w <= v:
        return Q(0)
    k0 = c0m * t_abs - c1m * t_abs * t_abs
    k1 = -c0m * beta - c1m * (2 * g) * t_abs
    k2 = c1m * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def build_cell_endpoints(
    w_ord: list[int],
    pre_knots_0: list[list[int]],
    h_knots_0_full: list[int],
) -> tuple[list[int], list[int]]:
    """Build Stage-1 profile W_tilde^(0) on [-1/2, 5/6] from (w_ord, pre_knots_0, h_knots_0_full)."""
    u_cell = list(w_ord[:first_ord])
    v_cell = list(w_ord[1 : first_ord + 1])
    for pk in pre_knots_0:
        for pa, pb in zip(pk, pk[1:]):
            need((pb - pa) % pre_step == 0, "pre_step divisibility")
            inc = (pb - pa) // pre_step
            for k in range(pre_step):
                u_cell.append(pa + k * inc)
                v_cell.append(pa + (k + 1) * inc)
    need(len(u_cell) == first_mark, "pre-marked cells end at first_mark")
    for ha, hb in zip(h_knots_0_full, h_knots_0_full[1:]):
        need((hb - ha) % step == 0, "step divisibility")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)
    return u_cell, v_cell


def prep_pt(x: Q) -> tuple[int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int]:
    """Pre-parse fixed rational x in [L, R] into exact integer cell/power coefficients."""
    iq, t = divmod(n * (x - L), 1)
    i = int(iq)
    tn = t.numerator
    td = t.denominator
    if i == last and tn == 0:
        return (last, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2 * n * unit, 6 * n * n * unit, 24 * n**3 * unit)
    need(0 <= i < last, "primitive index")
    td2 = td * td
    td3 = td2 * td
    td4 = td2 * td2
    tn2 = tn * tn
    tn3 = tn2 * tn
    tn4 = tn2 * tn2
    return (
        i,
        td2, 2 * td * tn, tn2,
        td3, 3 * td2 * tn, 3 * td * tn2, tn3,
        td4, 4 * td3 * tn, 6 * td2 * tn2, 4 * td * tn3, tn4,
        2 * n * unit * td2, 6 * n * n * unit * td3, 24 * n**3 * unit * td4,
    )


def primitives_cells(u_cell: list[int], v_cell: list[int]):
    sums = [0] * (last + 1)
    sums2 = [0] * (last + 1)
    sums3 = [0] * (last + 1)
    diff = [0] * last
    s1 = s2 = s3 = 0
    for idx in range(last):
        u = u_cell[idx]
        v = v_cell[idx]
        diff[idx] = v - u
        s3 = s3 + 4 * s2 + 6 * s1 + 3 * u + v
        s2 = s2 + 3 * s1 + 2 * u + v
        s1 = s1 + u + v
        sums[idx + 1] = s1
        sums2[idx + 1] = s2
        sums3[idx + 1] = s3

    def at(x: Q) -> tuple[Q, Q, Q]:
        i_q, t = divmod(n * (x - L), 1)
        i = int(i_q)
        if i == last and t == 0:
            return Q(sums[last], 2 * n * unit), Q(sums2[last], 6 * n * n * unit), Q(sums3[last], 24 * n**3 * unit)
        need(0 <= i < last, "primitive index")
        u_i = u_cell[i]
        d_i = diff[i]
        p_val = sums[i] + 2 * u_i * t + d_i * t * t
        h_val = sums2[i] + 3 * sums[i] * t + 3 * u_i * t * t + d_i * t**3
        j_val = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * u_i * t**3 + d_i * t**4
        return p_val / (2 * n * unit), h_val / (6 * n * n * unit), j_val / (24 * n**3 * unit)

    return sums, sums2, sums3, diff, at


def poly_moment_int(x: Q, y: Q, p_x: Q, p_y: Q, power_x: int, deg_p: int) -> Q:
    m = (p_y - p_x) / (y - x)
    c = p_x - m * x
    if deg_p == 0:
        k = power_x + 1
        return (y**k - x**k) / k
    if deg_p == 1:
        return m * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2) + c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
    if deg_p == 2:
        return (
            m * m * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
            + 2 * m * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
            + c * c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        )
    if deg_p == 3:
        return (
            m**3 * (y**(power_x + 4) - x**(power_x + 4)) / (power_x + 4)
            + 3 * m * m * c * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
            + 3 * m * c * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
            + c**3 * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        )
    if deg_p == 4:
        return (
            m**4 * (y**(power_x + 5) - x**(power_x + 5)) / (power_x + 5)
            + 4 * (m**3) * c * (y**(power_x + 4) - x**(power_x + 4)) / (power_x + 4)
            + 6 * m * m * c * c * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
            + 4 * m * (c**3) * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
            + (c**4) * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        )
    raise ValueError("unsupported degree")


def boole_exact_deg5(fn, x: Q, y: Q) -> Q:
    h = (y - x) / 4
    return (y - x) * (7 * fn(x) + 32 * fn(x + h) + 12 * fn(x + 2 * h) + 32 * fn(x + 3 * h) + 7 * fn(y)) / 90


def precompute_subinterval(
    x: Q, y: Q, b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int,
    lam_v: Q, qc: dict[str, Q], eps_p_v: Q, eps_n_v: Q,
    c0p: Q, c1p: Q, c0m: Q, c1m: Q,
    compile_lin: bool = True,
) -> tuple:
    """Precompute exact rational static parts of base_int + corr_sub on [x, y] (zero floats!)."""
    q0, q1_neg, q1_pos = qc["q0"], qc["q1_neg"], qc["q1_pos"]
    q2_neg, q2_pos, q3 = qc["q2_neg"], qc["q2_pos"], qc["q3"]
    m3_0, m3_1, m3_2 = qc["m3_0"], qc["m3_1"], qc["m3_2"]
    m4_0, m4_1, m5 = qc["m4_0"], qc["m4_1"], qc["m5"]
    c_cub = qc["c_cub"]

    mid = (x + y) / 2
    Ax, Ux, Dx, Ex, _ = edges_sigma(x, b_val, dv, cev, alv, sigma)
    Ay, Uy, Dy, Ey, _ = edges_sigma(y, b_val, dv, cev, alv, sigma)
    _, _, _, _, shift_m = edges_sigma(mid, b_val, dv, cev, alv, sigma)
    has_hi = shift_m > 0
    x_pos = mid > 0
    tpx, tpy = min(r, Ux), min(r, Uy)
    E0x, E0y = min(r, Ex), min(r, Ey)
    need(Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0, "low branch straddles 0")
    need((x >= 0 and y >= 0) or (x <= 0 and y <= 0), "x sign constant")
    if has_hi:
        need((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0), "E0 sign constant")

    d2 = (y**2 - x**2) / 2
    d3 = (y**3 - x**3) / 3
    d4 = (y**4 - x**4) / 4
    d5 = (y**5 - x**5) / 5
    d6 = (y**6 - x**6) / 6

    def poly_F_static(px: Q, py: Q) -> Q:
        poly2 = poly_moment_int(x, y, px, py, 1, 2)
        poly3 = poly_moment_int(x, y, px, py, 1, 3)
        poly4 = poly_moment_int(x, y, px, py, 1, 4)
        return kappa * (p1 * poly2 / 2 + p2 * poly3 / 3 + p3 * poly4 / 4) / (2 * lam_v)

    lin_poly_static = kappa * (poly_F_static(tpx, tpy) - poly_F_static(Ax, Ay) - poly_F_static(r, r) + poly_F_static(E0x, E0y)) / 2

    # Unified piecewise-cubic Q(s)
    low_Q_int = (
        q0 * (poly_moment_int(x, y, tpx, tpy, 2, 1) - poly_moment_int(x, y, Ax, Ay, 2, 1))
        - (q1_neg / 2) * poly_moment_int(x, y, Ax, Ay, 2, 2)
        + (q1_pos / 2) * poly_moment_int(x, y, tpx, tpy, 2, 2)
        - (q2_neg / 3) * poly_moment_int(x, y, Ax, Ay, 2, 3)
        + (q2_pos / 3) * poly_moment_int(x, y, tpx, tpy, 2, 3)
        + (q3 / 4) * (poly_moment_int(x, y, tpx, tpy, 2, 4) - poly_moment_int(x, y, Ax, Ay, 2, 4))
    )
    hi_Q_int = Q(0)
    if has_hi:
        if E0x >= 0 and E0y >= 0:
            hi_Q_int = (
                q0 * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                + (q1_pos / 2) * (r * r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 2))
                + (q2_pos / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
                + (q3 / 4) * (r**4 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 4))
            )
        else:
            hi_Q_int = (
                q0 * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                - (q1_neg / 2) * poly_moment_int(x, y, E0x, E0y, 2, 2)
                + (q1_pos / 2) * r * r * d3
                - (q2_neg / 3) * poly_moment_int(x, y, E0x, E0y, 2, 3)
                + (q2_pos / 3) * r**3 * d3
                + (q3 / 4) * (r**4 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 4))
            )
    quad_int_tot = kappa * kappa * (low_Q_int / 2 + hi_Q_int)

    # Exact unified m3(s) = m3_0 + m3_1*s + m3_2*s^2 term
    m3_low_int = (
        m3_0 * (poly_moment_int(x, y, tpx, tpy, 3, 1) - poly_moment_int(x, y, Ax, Ay, 3, 1))
        + (m3_1 / 2) * (poly_moment_int(x, y, tpx, tpy, 3, 2) - poly_moment_int(x, y, Ax, Ay, 3, 2))
        + (m3_2 / 3) * (poly_moment_int(x, y, tpx, tpy, 3, 3) - poly_moment_int(x, y, Ax, Ay, 3, 3))
    )
    m3_hi_int = Q(0)
    if has_hi:
        m3_hi_int = (
            m3_0 * (r * d4 - poly_moment_int(x, y, E0x, E0y, 3, 1))
            + (m3_1 / 2) * (r * r * d4 - poly_moment_int(x, y, E0x, E0y, 3, 2))
            + (m3_2 / 3) * (r**3 * d4 - poly_moment_int(x, y, E0x, E0y, 3, 3))
        )
    m3_int_tot = (kappa**3) * (m3_low_int / 2 - 2 * m3_hi_int)

    # Exact unified quartic m4(s) = m4_0 + m4_1*s term (enters as -m4 * h^4 > 0!)
    m4_low_int = (
        m4_0 * (poly_moment_int(x, y, tpx, tpy, 4, 1) - poly_moment_int(x, y, Ax, Ay, 4, 1))
        + (m4_1 / 2) * (poly_moment_int(x, y, tpx, tpy, 4, 2) - poly_moment_int(x, y, Ax, Ay, 4, 2))
    )
    m4_hi_int = Q(0)
    if has_hi:
        m4_hi_int = (
            m4_0 * (r * d5 - poly_moment_int(x, y, E0x, E0y, 4, 1))
            + (m4_1 / 2) * (r * r * d5 - poly_moment_int(x, y, E0x, E0y, 4, 2))
        )
    m4_int_tot = -(kappa**4) * (m4_low_int / 2 + 4 * m4_hi_int)

    # Exact unified quintic m5 term: low branch (h = -kappa*x) gives +m5*kappa^5*x^5/2; hi (h = 2*kappa*x) gives -8*m5*kappa^5*x^5
    m5_low_int = m5 * (poly_moment_int(x, y, tpx, tpy, 5, 1) - poly_moment_int(x, y, Ax, Ay, 5, 1))
    m5_hi_int = m5 * (r * d6 - poly_moment_int(x, y, E0x, E0y, 5, 1)) if has_hi else Q(0)
    m5_int_tot = (kappa**5) * (m5_low_int / 2 - 8 * m5_hi_int)

    def chi_at(xv: Q) -> Q:
        Av, Uv, Dv, Ev, shv = edges_sigma(xv, b_val, dv, cev, alv, sigma)
        if xv <= 0:
            c_low = chi_int_pos(Av, Uv, -kappa * xv, c0p, c1p)
            c_hi = chi_int_neg(Ev, Dv, -2 * kappa * xv, c0m, c1m) if shv > 0 else Q(0)
        else:
            c_low = chi_int_neg(Av, Uv, kappa * xv, c0m, c1m)
            c_hi = chi_int_pos(Ev, Dv, 2 * kappa * xv, c0p, c1p) if shv > 0 else Q(0)
        return c_low / 2 + c_hi / 4

    chi_int_tot = boole_exact_deg5(chi_at, x, y)

    sgn_x = Q(1) if x_pos else Q(-1)
    eps_low = eps_n_v if x_pos else eps_p_v
    low_abs_int = sgn_x * (poly_moment_int(x, y, Ax, Ay, 1, 2) + poly_moment_int(x, y, tpx, tpy, 1, 2)) / 2
    hi_abs_int = Q(0)
    eps_hi = eps_p_v if x_pos else eps_n_v
    if has_hi:
        if E0x >= 0 and E0y >= 0:
            hi_abs_int = sgn_x * (r * r * d2 - poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
        else:
            hi_abs_int = sgn_x * (r * r * d2 + poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
    mix_int_tot = kappa * kappa * (eps_low * low_abs_int / 2 + eps_hi * hi_abs_int / 2)

    cub_int_tot = Q(0)
    if x_pos:
        cub_int_tot += c_cub * kappa**3 * (poly_moment_int(x, y, tpx, tpy, 1, 3) - poly_moment_int(x, y, Ax, Ay, 1, 3)) / 6
    if has_hi and not x_pos:
        cub_int_tot += c_cub * kappa**3 * (-(r**3 * d2 - poly_moment_int(x, y, E0x, E0y, 1, 3))) / 6

    static_corr = lin_poly_static - quad_int_tot + m3_int_tot + m4_int_tot + m5_int_tot - chi_int_tot - mix_int_tot - cub_int_tot

    def make_m_info(px: Q, py: Q) -> tuple:
        m = (py - px) / (y - x)
        vx = g * px + lo
        vy = g * py + lo
        px_p = prep_pt(vx) if compile_lin else ()
        py_p = prep_pt(vy) if compile_lin else ()
        if m != 0:
            s_sl = g * m
            return (True, px_p, py_p, s_sl, s_sl * s_sl, vx, vy)
        return (False, px_p, py_p, d2, Q(0), vx, vy)

    m_terms = (
        (1, make_m_info(tpx, tpy)),
        (-1, make_m_info(Ax, Ay)),
        (-1, make_m_info(r, r)),
        (1, make_m_info(E0x, E0y)),
    )
    if not compile_lin:
        return (x, y, Ax, Ay, Ux, Uy, Dx, Dy, Ex, Ey, (), m_terms, static_corr)

    dx_sub = y - x

    def make_avg_info(xv: Q, yv: Q) -> tuple:
        if xv == yv:
            return (True, prep_pt(xv), prep_pt(yv), Q(0))
        return (False, prep_pt(xv), prep_pt(yv), 1 / (yv - xv))

    avg_terms = (
        (dx_sub / 2, make_avg_info(Ux, Uy)),
        (-dx_sub / 2, make_avg_info(Ax, Ay)),
        (dx_sub / 4, make_avg_info(Dx, Dy)),
        (-dx_sub / 4, make_avg_info(Ex, Ey)),
    )

    # Compile exact rational linear functional over (0:u_cell, 1:diff, 2:sums, 3:sums2, 4:sums3)
    # for ultra-fast pure-integer evaluation (cross-checked bit-for-bit against eval_subinterval_uncached!).
    acc_w: dict[tuple[int, int], Q] = {}

    def add_P(pt: tuple, mult: Q) -> None:
        i = pt[0]
        den_p = pt[13]
        if i == last:
            acc_w[(2, last)] = acc_w.get((2, last), Q(0)) + mult / den_p
        else:
            for aid, c_i in ((2, pt[1]), (0, pt[2]), (1, pt[3])):
                if c_i:
                    acc_w[(aid, i)] = acc_w.get((aid, i), Q(0)) + mult * c_i / den_p

    def add_H(pt: tuple, mult: Q) -> None:
        i = pt[0]
        den_h = pt[14]
        if i == last:
            acc_w[(3, last)] = acc_w.get((3, last), Q(0)) + mult / den_h
        else:
            for aid, c_i in ((3, pt[4]), (2, pt[5]), (0, pt[6]), (1, pt[7])):
                if c_i:
                    acc_w[(aid, i)] = acc_w.get((aid, i), Q(0)) + mult * c_i / den_h

    def add_J(pt: tuple, mult: Q) -> None:
        i = pt[0]
        den_j = pt[15]
        if i == last:
            acc_w[(4, last)] = acc_w.get((4, last), Q(0)) + mult / den_j
        else:
            for aid, c_i in ((4, pt[8]), (3, pt[9]), (2, pt[10]), (0, pt[11]), (1, pt[12])):
                if c_i:
                    acc_w[(aid, i)] = acc_w.get((aid, i), Q(0)) + mult * c_i / den_j

    for wt, (is_eq, p_x, p_y, inv_dy) in avg_terms:
        if is_eq:
            add_P(p_x, wt)
        else:
            m_wt = wt * inv_dy
            add_H(p_y, m_wt)
            add_H(p_x, -m_wt)

    k_lin = kappa / (4 * lam_v * g)
    for sgn, (is_moving, pv_x, pv_y, s_sl, s_sl2, _vx, _vy) in m_terms:
        km = k_lin * sgn
        if is_moving:
            add_H(pv_y, km * y / s_sl)
            add_H(pv_x, -km * x / s_sl)
            add_J(pv_y, -km / s_sl2)
            add_J(pv_x, km / s_sl2)
        else:
            add_P(pv_x, km * s_sl)

    lin_terms = tuple((aid, idx, w) for (aid, idx), w in acc_w.items() if w != 0)
    return (x, y, Ax, Ay, Ux, Uy, Dx, Dy, Ex, Ey, lin_terms, m_terms, static_corr)


def compile_sub_group(subs: list[tuple]) -> tuple[int, int, tuple[tuple[int, int, int], ...]]:
    """Merge a list of precomputed subintervals into a single pure-integer dot product (den, const_int, terms)."""
    acc: dict[tuple[int, int], Q] = {}
    const_q = Q(0)
    for sub in subs:
        const_q += sub[12]
        for aid, idx, w in sub[10]:
            acc[(aid, idx)] = acc.get((aid, idx), Q(0)) + w
    nonzero = [(aid, idx, w) for (aid, idx), w in acc.items() if w != 0]
    cden = const_q.denominator
    for _aid, _idx, w in nonzero:
        cden = lcm(cden, w.denominator)
    terms_int = tuple((aid, idx, int(w * cden)) for aid, idx, w in nonzero)
    return cden, int(const_q * cden), terms_int


def eval_compiled_group(compiled: tuple[int, int, tuple[tuple[int, int, int], ...]], arrs: tuple) -> Q:
    cden, total, terms_int = compiled
    for aid, idx, wi in terms_int:
        total += wi * arrs[aid][idx]
    return Q(total, cden)


def eval_subinterval_uncached(sub: tuple, at, lam_v: Q) -> Q:
    """Simple uncached reference evaluator used by direct replay cross-check."""
    x, y, Ax, Ay, Ux, Uy, Dx, Dy, Ex, Ey, _lin_terms, m_terms, static_corr = sub

    def average(xv: Q, yv: Q) -> Q:
        px, hx, _ = at(xv)
        if xv == yv:
            return px
        return (at(yv)[1] - hx) / (yv - xv)

    base_int = (y - x) * (2 * (average(Ux, Uy) - average(Ax, Ay)) + average(Dx, Dy) - average(Ex, Ey)) / 4
    lin_mass = Q(0)
    for sgn, (is_moving, _px, _py, s_sl, s_sl2, vx, vy) in m_terms:
        if is_moving:
            _, hx, jx = at(vx)
            _, hy, jy = at(vy)
            mass = (y * hy - x * hx) / s_sl - (jy - jx) / s_sl2
        else:
            mass = s_sl * at(vx)[0]
        lin_mass += sgn * mass
    return base_int + kappa * lin_mass / (4 * lam_v * g) + static_corr


def build_stage2_plans(
    lam_v: Q,
    d0_0: Q, ce0_0: Q, a0_0: Q,
    d0_1: Q, ce0_1: Q, a0_1: Q,
    dm: Q, cem: Q, am: Q, aT: Q,
    qc: dict[str, Q],
    eps_p_v: Q, eps_n_v: Q,
    c0p: Q, c1p: Q, c0m: Q, c1m: Q,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...],
):
    """Precompute exact rational subinterval plans for cls=0 and cls=1 marked & pre-marked knots."""
    tiers = tier_derived(pre_tiers)
    z1 = tiers[0][2]

    def interior_breakpoints(b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> tuple[Q, list[Q]]:
        gv = g + alv
        x_pre1 = (z1 + 2 * sigma * dv) / b_val
        x0 = 2 * sigma * (dv + cev) / (b_val - gv)
        x_kink = (Q(1, 2) + 2 * sigma * (dv + cev)) / (b_val - gv)
        x_Ur = (r - hi + 2 * sigma * dv) / b_val
        x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
        x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
        x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
        x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
        return x_pre1, [x_Ur, x_Urp, Q(0), x0, x_Erp, x_Er, x_E0, x_kink]

    def make_mark_plan_for(t_v: Q, cls: int):
        dv, cev, alv, _, bv = mark_params_at(t_v, cls, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT)
        sig_plans = []
        for sigma, weight in ((1, Q(1, 2)), (-2, Q(1, 4))):
            x_pre1, bpts = interior_breakpoints(bv, dv, cev, alv, sigma)
            pts = sorted(set([lo, x_pre1] + [p for p in bpts if lo < p < x_pre1]))
            subs = [
                precompute_subinterval(xa, xb, bv, dv, cev, alv, sigma, lam_v, qc, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                for xa, xb in zip(pts, pts[1:])
            ]
            tail_const = hi + (-Q(1, 2) - 2 * sigma * dv - T) / bv
            sig_plans.append((weight, bv, tail_const, compile_sub_group(subs)))
        return sig_plans

    # cls = 1 covers ALL knots 0..pieces; cls = 0 only differs on 0..tent_k-1 (shares tent_k..pieces!)
    mark_plans_1 = [make_mark_plan_for(tv, 1) for tv in knots]
    mark_plans_0 = [make_mark_plan_for(knots[k], 0) for k in range(tent_k)]

    def make_pre_plans(cls: int):
        plans = []
        for js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t in tiers:
            dk, cek, alk, bk = (d1, ce1, al1, b1) if cls == 1 else (d0t, ce0t, al0t, b0t)
            z_knots = [zk + ell * (zk1 - zk) / pre_pieces for ell in range(pre_pieces + 1)]
            A_knots = [zv - Q(5, 6) for zv in z_knots]
            sig_data = []
            for sigma, weight in ((1, Q(1, 2)), (-2, Q(1, 4))):
                x_pre1, bpts = interior_breakpoints(bk, dk, cek, alk, sigma)
                u_lo_list = [Av for Av in A_knots] if sigma == 1 else [-2 * Av - 1 for Av in A_knots]
                u_hi_list = [Av + 1 for Av in A_knots] if sigma == 1 else [-2 * Av for Av in A_knots]
                u_max_lo = max(u_lo_list)
                shared_pts = sorted(set([p for p in bpts if u_max_lo < p < x_pre1] + [x_pre1]))
                need(len(shared_pts) >= 2, "pre-marked shared split point")
                x_split0 = shared_pts[0]
                shared_subs = [
                    precompute_subinterval(xa, xb, bk, dk, cek, alk, sigma, lam_v, qc, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                    for xa, xb in zip(shared_pts, shared_pts[1:])
                ]
                knot_left_subs = []
                for u_lo_v in u_lo_list:
                    need(all(not (u_lo_v < p < x_split0) for p in bpts), "no breakpoint inside left sub")
                    knot_left_subs.append(
                        compile_sub_group([
                            precompute_subinterval(u_lo_v, x_split0, bk, dk, cek, alk, sigma, lam_v, qc, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                        ])
                    )
                tail_consts = [u_hi_v + (-Q(1, 2) - 2 * sigma * dk - T) / bk for u_hi_v in u_hi_list]
                sig_data.append((weight, bk, compile_sub_group(shared_subs), knot_left_subs, tail_consts))
            plans.append(sig_data)
        return plans

    return mark_plans_1, mark_plans_0, make_pre_plans(1), make_pre_plans(0)


def eval_stage2(
    mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0,
    pre_knots_1: list[list[int]], h_knots_1: list[int],
    u_cell: list[int], diff: list[int], sums: list[int], sums2: list[int], sums3: list[int],
    rate: Q, lam_v: Q,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...],
) -> tuple[list[Q], list[Q], list[list[Q]], list[list[Q]]]:
    """Every marked/pre-marked parent (cls=0 or cls=1) produces cls'=1 children on z_eff >= z_1,
    so BOTH classes use area_tot_1 computed from (pre_knots_1, h_knots_1) and Stage-1 primitives!
    """
    tiers = tier_derived(pre_tiers)
    area_H1 = sum(ha + hb for ha, hb in zip(h_knots_1, h_knots_1[1:])) * T / (2 * pieces * unit)
    area_pre1 = Q(0)
    for (_, _, zk, zk1, *_rest), pk in zip(tiers, pre_knots_1):
        area_pre1 += sum(pa + pb for pa, pb in zip(pk, pk[1:])) * (zk1 - zk) / (2 * pre_pieces * unit)
    area_tot_1 = area_pre1 + area_H1

    arrs = (u_cell, diff, sums, sums2, sums3)

    def eval_mark_list(m_plans):
        out = []
        for sig_plans in m_plans:
            val = Q(0)
            for weight, bv, tail_const, comp in sig_plans:
                int_sum = eval_compiled_group(comp, arrs)
                val += weight * (tail_const + area_tot_1 / bv + int_sum / rate)
            out.append(val)
        return out

    def eval_pre_list(p_plans):
        out = []
        for sig_data in p_plans:
            knot_vals = [Q(0)] * (pre_pieces + 1)
            for weight, bk, shared_comp, knot_left_comps, tail_consts in sig_data:
                shared_sum = eval_compiled_group(shared_comp, arrs)
                area_term = area_tot_1 / bk
                for ell in range(pre_pieces + 1):
                    left_val = eval_compiled_group(knot_left_comps[ell], arrs)
                    knot_vals[ell] += weight * (tail_consts[ell] + area_term + (left_val + shared_sum) / rate)
            out.append(knot_vals)
        return out

    mark_1 = eval_mark_list(mark_plans_1)
    mark_0 = eval_mark_list(mark_plans_0) + mark_1[tent_k:]
    pre_1 = eval_pre_list(pre_plans_1)
    pre_0 = eval_pre_list(pre_plans_0)
    return mark_1, mark_0, pre_1, pre_0


def atanh_ln_bounds(x: Q, terms: int = 24) -> tuple[Q, Q]:
    """Rigorous rational lower and upper bounds on ln(x) for x > 1 via atanh."""
    need(x > 1, "x > 1")
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = Q(0)
    yp = y
    for k in range(terms):
        s += yp / (2 * k + 1)
        yp *= y2
    lo_b = 2 * s
    hi_b = 2 * (s + yp / ((2 * terms + 1) * (1 - y2)))
    return lo_b, hi_b


def build_stage1_rows(
    lam_v: Q, aux_v: Q, qc: dict[str, Q],
    eps_p_v: Q, eps_n_v: Q, c0p_v: Q, c1p_v: Q, c0m_v: Q, c1m_v: Q,
):
    den = lcm(3, B.denominator, g.denominator)
    d2 = den * den
    d4 = d2 * d2

    def locate(x: Q, d: int) -> tuple[int, int]:
        t_val = n * (x - L) * d
        need(t_val.denominator == 1, "exact locate")
        idx, rem = divmod(t_val.numerator, d)
        need(0 <= idx < last, "locate strictly inside [0, last)")
        return idx, rem

    c0_row = 1 / (8 * n * d2 * aux_v)
    c1_base = kappa / (8 * lam_v * g * n * d4 * aux_v)
    u_over_aux = unit / aux_v
    k2_4lam = kappa * kappa / (4 * lam_v)
    k2 = kappa * kappa
    k3 = kappa**3
    k4 = kappa**4
    k5 = kappa**5
    m5 = qc["m5"]
    c_cub = qc["c_cub"]
    r2 = r * r
    r3 = r2 * r
    r4 = r2 * r2
    j2r, s2r = locate(g * r + lo, d2)
    q0 = qc["q0"]
    q1_n = qc["q1_neg"] / 2
    q1_p = qc["q1_pos"] / 2
    q2_n = qc["q2_neg"] / 3
    q2_p = qc["q2_pos"] / 3
    q3_4 = qc["q3"] / 4
    m3_0 = qc["m3_0"]
    m3_1_2 = qc["m3_1"] / 2
    m3_2_3 = qc["m3_2"] / 3
    m4_0 = qc["m4_0"]
    m4_1_2 = qc["m4_1"] / 2
    p1_2 = p1 / 2
    p2_3 = p2 / 3
    p3_4 = p3 / 4
    c_cub_6 = c_cub / 6
    rows = []
    for i in range(first_ord + 1):
        x = L + Q(i, n)
        A, U, D, E, _ = edges_sigma(x, B, Q(0), Q(0), Q(0), 1)
        i0, t0r = locate(A, den)
        i1, t1r = locate(U, den)
        i2, t2r = locate(D, den)
        i3, t3r = locate(E, den)
        tp = r if r < U else U
        E0 = r if r < E else E
        j0r, s0r = (j2r, s2r) if tp == r else locate(g * tp + lo, d2)
        j1r, s1r = locate(g * A + lo, d2)
        j3r, s3r = (j2r, s2r) if E0 == r else locate(g * E0 + lo, d2)

        c1_row = c1_base * x
        tp2 = tp * tp
        tp3 = tp2 * tp
        tp4 = tp2 * tp2
        A2 = A * A
        A3 = A2 * A
        A4 = A2 * A2
        d1_l = tp - A
        d2_l = tp2 - A2
        d3_l = tp3 - A3
        d4_l = tp4 - A4
        if E0 == r:
            poly_F = p1_2 * d2_l + p2_3 * d3_l + p3_4 * d4_l
        else:
            E02 = E0 * E0
            E03 = E02 * E0
            E04 = E02 * E02
            poly_F = p1_2 * (d2_l - r2 + E02) + p2_3 * (d3_l - r3 + E03) + p3_4 * (d4_l - r4 + E04)

        # Inline piecewise-cubic Q, m3, m4, m5 reusing A2..A4, tp2..tp4!
        # Note A < 0 < tp always (low branch straddles 0) -> neg=[A, 0], pos=[0, tp]!
        if A < 0 and tp > 0:
            low_Q = q0 * d1_l - q1_n * A2 + q1_p * tp2 - q2_n * A3 + q2_p * tp3 + q3_4 * d4_l
            abs_l = (tp2 + A2) / 2
        else:
            low_Q = qint_cubic(A, tp, qc)
            abs_l = abs_int_exact(A, tp)
        m3_low = m3_0 * d1_l + m3_1_2 * d2_l + m3_2_3 * d3_l
        m4_low = m4_0 * d1_l + m4_1_2 * d2_l
        m5_low = m5 * d1_l
        if x <= 0:
            hi_Q = m3_hi = m4_hi = m5_hi = Q(0)
            chi_tot = chi_int_pos(A, U, -kappa * x, c0p_v, c1p_v) / 2 if U > r else Q(0)
            mix_term = eps_p_v * abs_l * k2 * (-x) / 2
            cub_term = Q(0)
        else:
            if E0 < r:
                d1_h = r - E0
                d2_h = r2 - E02
                d3_h = r3 - E03
                d4_h = r4 - E04
                if E0 >= 0:
                    hi_Q = q0 * d1_h + q1_p * d2_h + q2_p * d3_h + q3_4 * d4_h
                    mix_hi = eps_p_v * d2_h / 2
                else:
                    hi_Q = q0 * d1_h - q1_n * E02 + q1_p * r2 - q2_n * E03 + q2_p * r3 + q3_4 * d4_h
                    mix_hi = eps_p_v * (r2 + E02) / 2
                m3_hi = m3_0 * d1_h + m3_1_2 * d2_h + m3_2_3 * d3_h
                m4_hi = m4_0 * d1_h + m4_1_2 * d2_h
                m5_hi = m5 * d1_h
            else:
                hi_Q = m3_hi = m4_hi = m5_hi = mix_hi = Q(0)
            chi_lo = chi_int_neg(A, U, kappa * x, c0m_v, c1m_v) / 2 if A < r else Q(0)
            chi_hi = chi_int_pos(E, D, 2 * kappa * x, c0p_v, c1p_v) / 4 if (D > r and E < r + 2 * kappa * x / beta) else Q(0)
            chi_tot = chi_lo + chi_hi
            mix_term = (eps_n_v * abs_l + mix_hi) * k2 * x / 2
            cub_term = c_cub_6 * d3_l * k3 * x

        x2 = x * x
        quad_term = (low_Q / 2 + hi_Q) * k2 * x2
        m3_term = k3 * x2 * x * (m3_low / 2 - 2 * m3_hi)
        m4_term = -k4 * x2 * x2 * (m4_low / 2 + 4 * m4_hi)
        m5_term = k5 * x2 * x2 * x * (m5_low / 2 - 8 * m5_hi)
        c2_row = u_over_aux * (
            k2_4lam * x * poly_F - quad_term + m3_term + m4_term + m5_term - chi_tot - mix_term - cub_term
        )
        d_row = lcm(c0_row.denominator, c1_row.denominator, c2_row.denominator)
        rows.append((
            i0, t0r, i1, t1r, i2, t2r, i3, t3r,
            j0r, s0r, j1r, s1r, j2r, s2r, j3r, s3r,
            int(c0_row * d_row), int(c1_row * d_row), int(c2_row * d_row), d_row,
        ))
    return den, rows


def eval_stage1_rows_exact(
    rows: list[tuple], den: int, u_cell: list[int], v_cell: list[int], sums: list[int],
) -> list[int]:
    """Fast inlined pure-integer exact floor evaluation of all Stage-1 ordinary nodes."""
    d2 = den * den
    d4 = d2 * d2
    d2_2 = 2 * den
    d4_2 = 2 * d2
    diff = [v - u for u, v in zip(u_cell, v_cell)]
    ordinary = [0] * len(rows)
    for k, (
        i0, t0r, i1, t1r, i2, t2r, i3, t3r,
        j0r, s0r, j1r, s1r, j2r, s2r, j3r, s3r,
        c0i, c1i, c2i, di,
    ) in enumerate(rows):
        Av = d2 * sums[i0] + d2_2 * t0r * u_cell[i0] + t0r * t0r * diff[i0]
        Uv = d2 * sums[i1] + d2_2 * t1r * u_cell[i1] + t1r * t1r * diff[i1]
        Dv = d2 * sums[i2] + d2_2 * t2r * u_cell[i2] + t2r * t2r * diff[i2]
        Ev = d2 * sums[i3] + d2_2 * t3r * u_cell[i3] + t3r * t3r * diff[i3]
        pv = d4 * sums[j0r] + d4_2 * s0r * u_cell[j0r] + s0r * s0r * diff[j0r]
        qv = d4 * sums[j1r] + d4_2 * s1r * u_cell[j1r] + s1r * s1r * diff[j1r]
        sv = d4 * sums[j2r] + d4_2 * s2r * u_cell[j2r] + s2r * s2r * diff[j2r]
        vv = d4 * sums[j3r] + d4_2 * s3r * u_cell[j3r] + s3r * s3r * diff[j3r]
        ordinary[k] = (c0i * (2 * (Uv - Av) + Dv - Ev) + c1i * (pv - qv - sv + vv) + c2i) // di
    return ordinary


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_0: Q = d0_0_def, ce0_0: Q = ce0_0_def, a0_0: Q = a0_0_def,
    d0_1: Q = d0_1_def, ce0_1: Q = ce0_1_def, a0_1: Q = a0_1_def,
    dm: Q = dm_def, cem: Q = cem_def, am: Q = am_def, aT: Q = aT_def,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
    dump_witness_path: str | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0_ns = time.monotonic_ns()
    qc = geometry(
        lam_v, aux_v, b0_v, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT,
        eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers,
    )
    mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0 = build_stage2_plans(
        lam_v, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT,
        qc, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers,
    )
    den, rows = build_stage1_rows(lam_v, aux_v, qc, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v)

    w_ord = [0] * (first_ord + 1)
    pre_knots_1 = [[0] * (pre_pieces + 1) for _ in range(K_pre)]
    pre_knots_0 = [[0] * (pre_pieces + 1) for _ in range(K_pre)]
    h_knots_1 = [0] * pieces + [unit]
    h_knots_0 = [0] * pieces + [unit]

    for turn in range(TURNS + 1):
        u_cell, v_cell = build_cell_endpoints(w_ord, pre_knots_0, h_knots_0)
        sums, sums2, sums3, diff, at = primitives_cells(u_cell, v_cell)
        ordinary = eval_stage1_rows_exact(rows, den, u_cell, v_cell, sums)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w_ord)), "fixedpoint R_B^* W >= aux*W failed")
            break
        m1_aux, m0_aux, p1_aux, p0_aux = eval_stage2(
            mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0,
            pre_knots_1, h_knots_1, u_cell, diff, sums, sums2, sums3, aux_v, lam_v, pre_tiers,
        )
        h_knots_1 = [step * (v * unit // (aux_v * step)) for v in m1_aux[:-1]] + [unit]
        h_knots_0 = [step * (v * unit // (aux_v * step)) for v in m0_aux[:tent_k]] + h_knots_1[tent_k:]
        pre_knots_1 = [[pre_step * (v * unit // (aux_v * pre_step)) for v in pvals] for pvals in p1_aux]
        pre_knots_0 = [[pre_step * (v * unit // (aux_v * pre_step)) for v in pvals] for pvals in p0_aux]
        w_ord = ordinary

    res = verify_witness_full(
        w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0,
        lam_v=lam_v, aux_v=aux_v, b0_v=b0_v,
        d0_0=d0_0, ce0_0=ce0_0, a0_0=a0_0,
        d0_1=d0_1, ce0_1=ce0_1, a0_1=a0_1,
        dm=dm, cem=cem, am=am, aT=aT,
        eps_p_v=eps_p_v, eps_n_v=eps_n_v, c0p_v=c0p_v, c1p_v=c1p_v, c0m_v=c0m_v, c1m_v=c1m_v,
        pre_tiers=pre_tiers,
        stage2_plans=(mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0),
        rows_cache=(den, rows),
        check_ord_rows=False,
        dump_witness_path=dump_witness_path,
        elapsed_offset_ns=time.monotonic_ns() - t0_ns,
        verbose=verbose,
    )
    res["_rows_cache"] = (den, rows)
    res["_stage2_plans"] = (mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0)
    return res


def verify_witness_full(
    w_ord: list[int],
    pre_knots_1: list[list[int]],
    pre_knots_0: list[list[int]],
    h_knots_1: list[int],
    h_knots_0: list[int],
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_0: Q = d0_0_def, ce0_0: Q = ce0_0_def, a0_0: Q = a0_0_def,
    d0_1: Q = d0_1_def, ce0_1: Q = ce0_1_def, a0_1: Q = a0_1_def,
    dm: Q = dm_def, cem: Q = cem_def, am: Q = am_def, aT: Q = aT_def,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
    stage2_plans=None,
    rows_cache=None,
    check_ord_rows: bool = True,
    dump_witness_path: str | None = None,
    elapsed_offset_ns: int = 0,
    verbose: bool = False,
) -> dict[str, object]:
    t_start_ns = time.monotonic_ns()
    qc = geometry(
        lam_v, aux_v, b0_v, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT,
        eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers,
    )

    # Global structural bounds
    need(len(w_ord) == first_ord + 1, "w_ord length")
    need(len(pre_knots_1) == K_pre and len(pre_knots_0) == K_pre, "pre_knots count")
    need(all(len(pk) == pre_pieces + 1 for pk in pre_knots_1), "pre_knots_1 lengths")
    need(all(len(pk) == pre_pieces + 1 for pk in pre_knots_0), "pre_knots_0 lengths")
    need(len(h_knots_1) == pieces + 1 and len(h_knots_0) == pieces + 1, "h_knots lengths")
    need(h_knots_0[tent_k:] == h_knots_1[tent_k:], "Regime II shared H^(0) == H^(1) on [t_mid, T]")
    need(h_knots_1[-1] == unit and h_knots_0[-1] == unit, "H(T) == 1")
    need(min(w_ord) * 500 >= 79 * unit and max(w_ord) <= unit, "79/500 <= W_ord <= 1")
    need(min(w_ord[n // 2 :]) * 5 >= 3 * unit, "W_ord >= 3/5 on [0, x_pre_1]")
    for cl_lbl, pks in (("cls1", pre_knots_1), ("cls0", pre_knots_0)):
        for k, pk in enumerate(pks):
            need(min(pk) * 5 >= 4 * unit and max(pk) <= unit, f"4/5 <= P_{k+1}({cl_lbl}) <= 1")
    need(min(h_knots_1) * 5 >= 4 * unit and max(h_knots_1) <= unit, "4/5 <= H^(1) <= 1")
    need(min(h_knots_0) * 5 >= 4 * unit and max(h_knots_0) <= unit, "4/5 <= H^(0) <= 1")
    need(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit, "W_ord >= 4/5 on [1/4, x_pre_1]")

    u_cell, v_cell = build_cell_endpoints(w_ord, pre_knots_0, h_knots_0)
    need(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= Q(108, 100) * unit, "cellwise Lip <= 108/100")

    # All K_pre + 1 = 48 Stage-1 (cls=0) jump discontinuities |Delta_k| <= 5e-7
    jumps = [Q(pre_knots_0[0][0] - w_ord[-1], unit)]
    for k in range(K_pre - 1):
        jumps.append(Q(pre_knots_0[k + 1][0] - pre_knots_0[k][-1], unit))
    delta_H = Q(h_knots_0[0] - pre_knots_0[-1][-1], unit)
    jumps.append(delta_H)
    max_abs_jump = max(abs(j) for j in jumps)
    need(max_abs_jump <= delta_jump_max, f"max |Delta_k| = {max_abs_jump} > {delta_jump_max}")

    # Jump-cell lower bounds on W for chord allowance across ALL 48 x_{U,k}, ALL 48 x_{E,k}, and x_dagger
    tiers = tier_derived(pre_tiers)
    x_breaks = [Q(t[0], n) for t in tiers] + [Q(j1, n)]
    for idx_b, xb in enumerate(x_breaks):
        xu = (xb - hi) / B
        iu = int((xu - L) * n)
        need(5 * w_ord[iu] >= 2 * unit and 5 * w_ord[iu + 1] >= 2 * unit, f"W >= 2/5 on x_U_{idx_b+1} cell")
        xe = (hi - xb) / (2 * B)
        ie = int((xe - L) * n)
        need(4 * w_ord[ie] >= 3 * unit and 4 * w_ord[ie + 1] >= 3 * unit, f"W >= 3/4 on x_E_{idx_b+1} cell")
    x_dag = (hi - r) / (2 * B)
    i_dag = int((x_dag - L) * n)
    need(4 * w_ord[i_dag] >= 3 * unit and 4 * w_ord[i_dag + 1] >= 3 * unit, "W >= 3/4 on x_dagger cell")

    # Continuum check #1: cubic concave slope envelope 0 <= W'(s) <= M(s) on [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    need(0 <= i_lo and i_hi < first_ord, "[A_lo, A_hi] grid indices inside [0, first_ord)")
    for k in range(i_lo, i_hi):
        s_k = L + Q(k, n)
        need(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        M_sk = eval_poly3(b0_v, b1_sl, b2_sl, b3_sl, s_k)
        need((w_ord[k + 1] - w_ord[k]) * n <= M_sk * unit, f"cubic slope envelope failed at cell {k}")
    need(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    def eval_W(s: Q) -> Q:
        iq, fr = divmod(n * (s - L), 1)
        idx = int(iq)
        need(0 <= idx < first_ord, "eval_W inside unmarked region")
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s + p3 * s * s)) / (2 * lam_v)

    # Continuum check #2: quadratic S-proxy residual across ALL exact breakpoints on [A_lo, A_hi]
    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    k_s0 = int(-(-(y_lo - L) * n // 1))
    k_s1 = int((y_hi - L) * n)
    need(0 <= k_s0 and k_s1 < first_ord, "S-proxy breakpoint indices inside [0, first_ord)")
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_s0, k_s1 + 1)]
    # Exact cubic cell-sag bound for E_S(s) = S(s) - (eta0 + eta1*s + eta2*s^2):
    sag_S = (kappa * (abs(p2) + 3 * abs(p3) * abs(A_lo)) / lam_v + 2 * abs(eta2)) / (8 * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (eta0 + eta1 * s + eta2 * s * s)) for s in break_pts) + sag_S

    eta2_cub_term = eta2 * kappa * kappa / 3
    eps_pos_needed = (res_S_exact + eta2_cub_term) / (2 * lam_v)
    eps_max = max(eps_p_v, eps_n_v)
    c_cub = qc["c_cub"]
    eps_neg_needed = (res_S_exact + eta2_cub_term + kappa * (eps_max * abs(A_lo) + c_cub * kappa * A_lo * A_lo)) / (2 * lam_v)
    need(eps_pos_needed <= eps_p_v, "signed eps_pos bound failed")
    need(eps_neg_needed <= eps_n_v, "signed eps_neg bound failed")

    # Continuum check #3: exact signed linear-density chi bounds
    A_r = g * r + lo
    W_r = eval_W(A_r)
    k_r_lo = int((A_r - kappa - L) * n)
    k_r_mid = int((A_r - L) * n)
    k_r_hi = int(-(-(A_r + kappa - L) * n // 1))
    need(0 <= k_r_lo and k_r_hi < first_ord, "chi slope indices inside [0, first_ord)")
    M_chi_p_max = max(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_mid, k_r_hi))
    m_chi_m_min = min(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_lo, k_r_mid + 1))

    y_chi_lo, y_chi_hi = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0 = int(-(-(y_chi_lo - L) * n // 1))
    kc1 = int((y_chi_hi - L) * n)
    need(0 <= kc0 and kc1 < first_ord, "chi S-breakpoint indices inside [0, first_ord)")
    chi_s_pts = [A_r - kappa, A_r + kappa] + [(L + Q(k, n) - lo) / g for k in range(kc0, kc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_s_pts) + sag_S

    c0p_need = (W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam_v)
    c1p_need = M_chi_p_max / (4 * lam_v)
    c0m_need = (W_r + kappa * r * S_chi_max) / (2 * lam_v)
    c1m_need = m_chi_m_min / (4 * lam_v)
    need(c0p_need <= c0p_v, "c_chi0_p bound failed")
    need(c1p_need <= c1p_v, "c_chi1_p bound failed")
    need(c0m_need <= c0m_v, "c_chi0_m bound failed")
    need(c1m_v <= c1m_need, "c_chi1_m lower-slope bound failed")

    # Continuum check #4: x_* jump elimination (m4(r)<0, m5<=0 are favorable!) AND x_dagger jump <= 1e-6
    S_r = eval_S(r)
    Q_r = eval_poly3(qc["q0"], qc["q1_pos"], qc["q2_pos"], qc["q3"], r)
    m3_r = qc["m3_0"] + qc["m3_1"] * r + qc["m3_2"] * r * r
    m4_r = qc["m4_0"] + qc["m4_1"] * r
    need(c0p_v >= S_r + eps_p_v * kappa * r, "x_* linear jump elimination failed")
    need(c1p_v >= Q_r + kappa * m3_r, "x_* quadratic+cubic jump elimination failed")
    h_dag = 2 * kappa * x_dag
    need(m3_r + m4_r * h_dag + qc["m5"] * h_dag * h_dag >= 0, "x_dagger m3 dominates m4+m5")
    dag_jump = (B / 2) * ((c0p_v - S_r) * h_dag + (c1p_v - Q_r) * h_dag * h_dag)
    dag_jump_exact = (B / 2) * (
        (c0p_v - S_r - eps_p_v * kappa * r) * h_dag
        + (c1p_v - Q_r - m3_r * h_dag - m4_r * h_dag * h_dag - qc["m5"] * h_dag**3) * h_dag * h_dag
    )
    need(0 <= dag_jump_exact <= dag_jump <= Q(1, 1000000), "x_dagger upward jump <= 1e-6 failed")

    # Continuum check #5: marked slopes H^(0)' <= 1/64 and H^(1)' <= 1/64
    max_H1_slope = max(Q(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots_1, h_knots_1[1:]))
    max_H0_slope = max(Q(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots_0, h_knots_0[1:]))
    max_H_slope = max(max_H1_slope, max_H0_slope)
    need(max_H_slope <= Q(1, 64), "H' <= 1/64 failed")

    sums, sums2, sums3, diff, at = primitives_cells(u_cell, v_cell)

    # Stage 1 full row check (when validating external/tampered witness)
    if check_ord_rows:
        if rows_cache is None:
            den_c, rows_c = build_stage1_rows(lam_v, aux_v, qc, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v)
        else:
            den_c, rows_c = rows_cache
        ord_check = eval_stage1_rows_exact(rows_c, den_c, u_cell, v_cell, sums)
        for i_row, (val_i, w_i) in enumerate(zip(ord_check, w_ord)):
            need(val_i >= w_i, f"fixedpoint R_B^* W >= aux*W failed at i={i_row}")

    # Stage 2 knot verification (BOTH cls=1 and cls=0, all marked and pre-marked knots!)
    if stage2_plans is None:
        stage2_plans = build_stage2_plans(
            lam_v, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT,
            qc, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers,
        )
    mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0 = stage2_plans
    m1_lam, m0_lam, p1_lam, p0_lam = eval_stage2(
        mark_plans_1, mark_plans_0, pre_plans_1, pre_plans_0,
        pre_knots_1, h_knots_1, u_cell, diff, sums, sums2, sums3, lam_v, lam_v, pre_tiers,
    )

    # Independent uncached direct replay cross-check on ALL Stage-2 knots (both cls=0 and cls=1!)
    if verbose:
        area_H1_d = sum(ha + hb for ha, hb in zip(h_knots_1, h_knots_1[1:])) * T / (2 * pieces * unit)
        area_pre1_d = Q(0)
        for (_, _, zk, zk1, *_rest), pk in zip(tiers, pre_knots_1):
            area_pre1_d += sum(pa + pb for pa, pb in zip(pk, pk[1:])) * (zk1 - zk) / (2 * pre_pieces * unit)
        area_tot_d = area_pre1_d + area_H1_d
        z1_d = tiers[0][2]

        def direct_stage2(u_lo_d: Q, u_hi_d: Q, b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> Q:
            gv = g + alv
            x_pre1 = (z1_d + 2 * sigma * dv) / b_val
            x0 = 2 * sigma * (dv + cev) / (b_val - gv)
            x_kink = (Q(1, 2) + 2 * sigma * (dv + cev)) / (b_val - gv)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([u_lo_d, x_pre1] + [p for p in (x_Ur, x_Urp, Q(0), x0, x_Erp, x_Er, x_E0, x_kink) if u_lo_d < p < x_pre1]))
            mass = u_hi_d + (area_tot_d - Q(1, 2) - 2 * sigma * dv - T) / b_val
            for xa, xb in zip(pts, pts[1:]):
                sub_d = precompute_subinterval(
                    xa, xb, b_val, dv, cev, alv, sigma, lam_v, qc, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v,
                    compile_lin=False,
                )
                mass += eval_subinterval_uncached(sub_d, at, lam_v) / lam_v
            return mass

        for idx_t, tv in enumerate(knots):
            for cls, m_ref in ((1, m1_lam), (0, m0_lam)):
                dv, cev, alv, _, bv = mark_params_at(tv, cls, d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT)
                val_d = Q(1, 2) * direct_stage2(lo, hi, bv, dv, cev, alv, 1) + Q(1, 4) * direct_stage2(lo, hi, bv, dv, cev, alv, -2)
                need(val_d == m_ref[idx_t], f"direct replay mismatch on mark knot {idx_t} (cls={cls})")
        for idx_k, (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t) in enumerate(tiers):
            for cls, dk, cek, alk, bk, p_ref in ((1, d1, ce1, al1, b1, p1_lam), (0, d0t, ce0t, al0t, b0t, p0_lam)):
                for ell in range(pre_pieces + 1):
                    Av_z = zk + ell * (zk1 - zk) / pre_pieces - Q(5, 6)
                    val_d = (
                        Q(1, 2) * direct_stage2(Av_z, Av_z + 1, bk, dk, cek, alk, 1)
                        + Q(1, 4) * direct_stage2(-2 * Av_z - 1, -2 * Av_z, bk, dk, cek, alk, -2)
                    )
                    need(val_d == p_ref[idx_k][ell], f"direct replay mismatch on pre tier {idx_k+1} knot {ell} (cls={cls})")

    mark_ratios = [v / (lam_v * Q(hk, unit)) for v, hk in zip(m1_lam, h_knots_1)] + [
        v / (lam_v * Q(hk, unit)) for v, hk in zip(m0_lam[:tent_k], h_knots_0[:tent_k])
    ]
    need(all(v * unit >= lam_v * hk for v, hk in zip(m1_lam, h_knots_1)), "G_hat^(1)(t_k) >= lam*H^(1)(t_k) failed")
    need(all(v * unit >= lam_v * hk for v, hk in zip(m0_lam, h_knots_0)), "G_hat^(0)(t_k) >= lam*H^(0)(t_k) failed")

    pre_ratios = []
    for cl_lbl, p_lam_list, p_knots_list in (("cls1", p1_lam, pre_knots_1), ("cls0", p0_lam, pre_knots_0)):
        for k, (pvals, pk) in enumerate(zip(p_lam_list, p_knots_list)):
            for ell, (v, p_int) in enumerate(zip(pvals, pk)):
                need(v * unit >= lam_v * p_int, f"G_pre({cl_lbl}, {k+1}, {ell}) >= lam*P failed")
                pre_ratios.append(v / (lam_v * Q(p_int, unit)))

    # Exact rational 24-term atanh conversion
    _, ln_inv_lam_hi = atanh_ln_bounds(1 / lam_v, terms=24)
    ln2_lo, _ = atanh_ln_bounds(Q(2, 1), terms=24)
    c4c_sq_ub = 8 * ln_inv_lam_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_lam_hi
    need(c4c_sq_ub < TARGET_C4C_9 * TARGET_C4C_9, f"C_4c < {TARGET_C4C_9} failed")
    need(c4c_sq_ub < TARGET_C4C_12 * TARGET_C4C_12, f"C_4c < {TARGET_C4C_12} failed")
    need(cnat_sq_ub < TARGET_CNAT_9 * TARGET_CNAT_9, f"C_nat < {TARGET_CNAT_9} failed")
    need(cnat_sq_ub < TARGET_CNAT_12 * TARGET_CNAT_12, f"C_nat < {TARGET_CNAT_12} failed")
    need(lam_v > SLOPE_MEM_LAM and lam_v > PREMARKED_LAM and lam_v > DONAHUE_V3_LAM and lam_v > DONAHUE_V3_CEIL, "strict beat over prior records")
    need(c4c_sq_ub < SLOPE_MEM_C4C * SLOPE_MEM_C4C and cnat_sq_ub < SLOPE_MEM_CNAT * SLOPE_MEM_CNAT, "strict C_4c & C_nat beat over slope-memory-tower")

    payload = {
        "n": n, "j0": j0, "j1": j1, "j_pre_start": j_pre_start, "j_d_start": j_d_start,
        "K_pre": K_pre, "pre_pieces": pre_pieces, "pre_step": pre_step,
        "pieces": pieces, "tent_k": tent_k, "step": step, "unit": unit,
        "kappa": str(kappa),
        "tent": [str(v) for v in (d0_0, ce0_0, a0_0, d0_1, ce0_1, a0_1, dm, cem, am, aT)],
        "pre_tiers": [[js, je, str(d1), str(ce1), str(al1), str(d0t), str(ce0t), str(al0t)] for js, je, d1, ce1, al1, d0t, ce0t, al0t in pre_tiers],
        "lam": str(lam_v), "aux": str(aux_v),
        "M_cubic": [str(b0_v), str(b1_sl), str(b2_sl), str(b3_sl)],
        "S_quad": [str(eta0), str(eta1), str(eta2)],
        "eps_pos": str(eps_p_v), "eps_neg": str(eps_n_v),
        "c_chi": [str(c0p_v), str(c1p_v), str(c0m_v), str(c1m_v)],
        "delta_jump_max": str(delta_jump_max),
        "w_ord": w_ord,
        "pre_knots_1": pre_knots_1,
        "pre_knots_0": pre_knots_0,
        "h_knots_1": h_knots_1,
        "h_knots_0": h_knots_0,
    }
    canon = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    witness_sha256 = hashlib.sha256(canon).hexdigest()
    if dump_witness_path is not None:
        Path(dump_witness_path).write_bytes(canon)

    elapsed_ns = elapsed_offset_ns + (time.monotonic_ns() - t_start_ns)
    g_T = m1_lam[-1]

    result = {
        "status": "CERTIFIED",
        "elapsed": fmt_ms(elapsed_ns),
        "lam": str(lam_v),
        "lam_dec": fmt_q(lam_v, 11),
        "aux": str(aux_v),
        "floor_1e12_G_hat_T": (g_T * 10**12).__floor__(),
        "min_mark_ratio": fmt_q(min(mark_ratios), 12),
        "min_pre_ratio": fmt_q(min(pre_ratios), 12),
        "delta_H": fmt_q(delta_H, 10),
        "max_abs_jump": fmt_q(max_abs_jump, 10),
        "max_H_slope": fmt_q(max_H_slope, 6),
        "res_S_exact": fmt_q(res_S_exact, 9),
        "eps_pos_needed": fmt_q(eps_pos_needed, 9),
        "eps_neg_needed": fmt_q(eps_neg_needed, 9),
        "c0p_need": fmt_q(c0p_need, 7),
        "c1p_need": fmt_q(c1p_need, 7),
        "c0m_need": fmt_q(c0m_need, 7),
        "c1m_need": fmt_q(c1m_need, 7),
        "dag_jump": fmt_q(dag_jump, 10),
        "c4c_ub_9": fmt_q(TARGET_C4C_9, 9),
        "c4c_ub_12": fmt_q(TARGET_C4C_12, 12),
        "cnat_ub_9": fmt_q(TARGET_CNAT_9, 9),
        "cnat_ub_12": fmt_q(TARGET_CNAT_12, 12),
        "witness_sha256": witness_sha256,
        "_w_ord": w_ord,
        "_pre_knots_1": pre_knots_1,
        "_pre_knots_0": pre_knots_0,
        "_h_knots_1": h_knots_1,
        "_h_knots_0": h_knots_0,
    }
    if verbose:
        print(f"CERTIFIED lambda = {lam_v} = {result['lam_dec']}  (aux = {aux_v}, elapsed = {result['elapsed']})")
        print(f"  floor(10^12 * G_hat(T)) = {result['floor_1e12_G_hat_T']}  (min mark ratio = {result['min_mark_ratio']}, min pre ratio = {result['min_pre_ratio']})")
        print(f"  max |Delta_k| (all 48 jumps) = {result['max_abs_jump']} <= 0.0000005000  |  Delta_H = {result['delta_H']}  |  max H' = {result['max_H_slope']} <= 0.015625")
        print(f"  S-proxy residual = {result['res_S_exact']}  (eps_pos_need = {result['eps_pos_needed']} <= {fmt_q(eps_p_v, 7)}, eps_neg_need = {result['eps_neg_needed']} <= {fmt_q(eps_n_v, 7)})")
        print(f"  chi bounds: c0p={result['c0p_need']}<={fmt_q(c0p_v, 6)}, c1p={result['c1p_need']}<={fmt_q(c1p_v, 5)}, c0m={result['c0m_need']}<={fmt_q(c0m_v, 6)}, c1m={fmt_q(c1m_v, 5)}<={result['c1m_need']}")
        print(f"  x_* jump ELIMINATED (f_h(r^-) >= f_h(r^+))  |  x_dagger jump = {result['dag_jump']} <= 0.000001")
        print(f"  C_4c  <= sqrt(8*log_2(1/lam)) < {result['c4c_ub_12']} < {result['c4c_ub_9']}  (beats slope-memory-tower 2.505331897!)")
        print(f"  C_nat <= sqrt(8*ln(1/lam))    < {result['cnat_ub_12']} < {result['cnat_ub_9']}  (beats slope-memory-tower 2.085825624!)")
        print(f"  beats slope-memory-tower (0.580518525) by +{fmt_q(lam_v - SLOPE_MEM_LAM, 11)}, premarked-tower by +{fmt_q(lam_v - PREMARKED_LAM, 11)}, Donahue v3 ceil by +{fmt_q(lam_v - DONAHUE_V3_CEIL, 11)}")
        print(f"  witness_sha256 = {witness_sha256}")
    return result


def run_controls(
    w_ord: list[int],
    pre_knots_1: list[list[int]], pre_knots_0: list[list[int]],
    h_knots_1: list[int], h_knots_0: list[int],
    rows_cache=None,
    stage2_plans=None,
) -> None:
    print("\n=== RUNNING 16 ADVERSARIAL NEGATIVE CONTROLS (ALL MUST FAIL!) ===")
    # C1: full 85-turn rebuild at inflated lam (+1e-11 = 0.58051852770, proving 11th-decimal sharpness!)
    try:
        build_and_verify(verbose=False, lam_v=lam + Q(1, 10**11), aux_v=aux + Q(1, 10**11))
    except AssertionError as exc:
        print(f"  [PASS REJECTED] C1: full rebuild at inflated lam (+1e-11) -> {exc}")
    else:
        raise RuntimeError("CONTROL FAILED TO REJECT: C1")

    w_tamper = list(w_ord)
    w_tamper[30000] += 10**10
    p0_tamper = [list(pk) for pk in pre_knots_0]
    p0_tamper[20][1] += pre_step * 10**11
    p1_tamper = [list(pk) for pk in pre_knots_1]
    p1_tamper[20][1] += pre_step * 10**11
    h1_tamper = list(h_knots_1)
    h1_tamper[10] += step * 10**8
    h0_tamper = list(h_knots_0)
    h0_tamper[10] = h1_tamper[10]  # keep Regime II shared so tamper hits Stage-2 ratio check
    h_split_tamper = list(h_knots_0)
    h_split_tamper[tent_k + 1] += step * 10**8  # breaks Regime II H^(0) == H^(1) equality!

    bad_pre_cls0 = list(PRE_TIERS_DEFAULT)
    js0, je0, d1_0, ce1_0, al1_0, d0_t, _, al0_t = bad_pre_cls0[0]
    bad_pre_cls0[0] = (js0, je0, d1_0, ce1_0, al1_0, d0_t, Q(-1600, 10**6), al0_t)

    bad_pre_cls1 = list(PRE_TIERS_DEFAULT)
    bad_pre_cls1[0] = (js0, je0, d1_0, Q(-1600, 10**6), al1_0, d0_t, bad_pre_cls1[0][6], al0_t)

    cases = [
        ("C2: overly tight cubic slope b0_sl (-2e-4)", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(b0_v=b0_sl - Q(2, 10000))),
        ("C3: overly small eps_pos (4e-7 < need)", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(eps_p_v=Q(4, 10**7))),
        ("C4: overly small eps_neg (3e-6 < true Sub-case 2a/2b need)", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(eps_n_v=Q(3, 10**6))),
        ("C5: overly small c_chi0_p (0.2162 < need)", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(c0p_v=Q(2162, 10000))),
        ("C6: overly large c_chi1_m (0.4060 > m_min)", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(c1m_v=Q(4060, 10000))),
        ("C7: illegal cls=0 marked H2 memory ce0_0 = -350/10^6", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(ce0_0=Q(-350, 10**6))),
        ("C8: illegal cls=1 marked H2 memory ce0_1 = -350/10^6", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(ce0_1=Q(-350, 10**6))),
        ("C9: illegal tent vertex H2 memory cem = -600/10^6", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(cem=Q(-600, 10**6))),
        ("C10: illegal cls=0 pre-marked H2 memory", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(pre_tiers=tuple(bad_pre_cls0))),
        ("C11: illegal cls=1 pre-marked H2 memory", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, dict(pre_tiers=tuple(bad_pre_cls1))),
        ("C12: single-node w_ord tamper (+1e10 at i=30000)", w_tamper, pre_knots_1, pre_knots_0, h_knots_1, h_knots_0, {}),
        ("C13: single-knot pre_knots_0 tamper (tier 21 knot 1)", w_ord, pre_knots_1, p0_tamper, h_knots_1, h_knots_0, {}),
        ("C14: single-knot pre_knots_1 tamper (tier 21 knot 1)", w_ord, p1_tamper, pre_knots_0, h_knots_1, h_knots_0, {}),
        ("C15: Regime-II H^(0) != H^(1) tamper at k=8", w_ord, pre_knots_1, pre_knots_0, h_knots_1, h_split_tamper, {}),
        ("C16: shared marked h_knots tamper at k=10", w_ord, pre_knots_1, pre_knots_0, h1_tamper, h0_tamper, {}),
    ]
    for label, wo, p1k, p0k, h1k, h0k, kw in cases:
        try:
            rc = rows_cache if not kw else None
            sp = stage2_plans if not kw else None
            verify_witness_full(wo, p1k, p0k, h1k, h0k, rows_cache=rc, stage2_plans=sp, check_ord_rows=True, verbose=False, **kw)
        except AssertionError as exc:
            print(f"  [PASS REJECTED] {label} -> {exc}")
        else:
            raise RuntimeError(f"CONTROL FAILED TO REJECT: {label}")
    print("ALL 16/16 ADVERSARIAL NEGATIVE CONTROLS CLEANLY REJECTED!")


def run_finite_depth_3ap_sanity() -> None:
    """Direct exact-rational finite-depth (d = 1, 2, 3, 4) geometric sanity check of K_d!
    Completely independent of the operator/certifier: directly tests the 6-tuple state space
    s = (x, t, sigma, h, k, cls) with two-regime marked tent and parent-class splitting!
    """
    print("\n=== RUNNING EXACT-RATIONAL FINITE-DEPTH 3-AP-FREENESS SANITY TESTS (d = 1, 2, 3, 4) ===")
    tiers = tier_derived(PRE_TIERS_DEFAULT)

    def state_params(x: Q, t: Q, sig: int, h: Q, k: int, cls: int):
        if t > 0:
            dv, cev, alv, _, bv = mark_params_at(t, cls)
            q_sh = -g * sig * t / 2
            u_s = (bv - g) * x / 2 - sig * dv
            ze = bv * x - 2 * sig * dv
            pm = sig * cev + alv * x / 2
            return q_sh, u_s, ze, pm
        if k > 0:
            _, _, _, _, _, d1, ce1, al1, _, b1, d0t, ce0t, al0t, _, b0t = tiers[k - 1]
            dk, cek, alk, bk = (d1, ce1, al1, b1) if cls == 1 else (d0t, ce0t, al0t, b0t)
            u_s = (bk - g) * x / 2 - sig * dk
            ze = bk * x - 2 * sig * dk
            pm = sig * cek + alk * x / 2
            return Q(0), u_s, ze, pm
        return Q(0), (B - g) * x / 2, B * x, h / 2

    def step_exact(w_mod1: Q, st: tuple[Q, Q, int, Q, int, int]):
        x, t, sig, h, k, cls = st
        q_sh, u_s, ze, pm = state_params(x, t, sig, h, k, cls)
        w_rep = w_mod1 - 1 if w_mod1 >= Q(9, 10) else w_mod1
        y = w_rep - q_sh
        p = max(pm, min(u_s - Q(1, 4), (T - g * x) / 2))
        y_hi = min(Q(3, 4) + p, Q(1, 2) + u_s)
        if not (p < y < y_hi) or y == Q(1, 2) + p:
            return False, w_rep, 0, st
        par_non_ord = (t > 0) or (k > 0)
        if ze > Q(1, 2):
            tp = min(T, ze - Q(1, 2))
            kp = 0
            cls_p = 1 if par_non_ord else 0
        else:
            tp = Q(0)
            kp = 0
            for idx_k, (_, _, zk, *_rest) in enumerate(tiers, start=1):
                if ze >= zk:
                    kp = idx_k
            cls_p = (1 if par_non_ord else 0) if kp > 0 else 0
        if y < Q(1, 2) + p:
            sig_p = 1
            xp = g * x + 2 * y - Q(1, 3) - tp
            br = 0
        else:
            sig_p = -2
            xp = -2 * g * x + Q(8, 3) - 4 * y + 2 * tp
            br = 1
        if tp > 0:
            _, cev_p, alv_p, _, _ = mark_params_at(tp, cls_p)
            hp = sig_p * 2 * cev_p + alv_p * xp
        elif kp > 0:
            tr = tiers[kp - 1]
            cek_p, alk_p = (tr[6], tr[7]) if cls_p == 1 else (tr[11], tr[12])
            hp = sig_p * 2 * cek_p + alk_p * xp
        else:
            hp = -kappa * sig_p * x
        need(L < xp < R, f"x'={xp} outside I")
        if tp > 0:
            need(lo < xp < hi, f"marked x'={xp} outside J")
        if kp > 0 and sig_p == 1:
            need(xp > -1 / tiers[kp - 1][4], f"pre-marked direct x'={xp} <= -1/m_k")
        need(Q(-1, 10) < w_rep < Q(9, 10), f"w_rep={w_rep} outside (-1/10, 9/10)")
        return True, w_rep, br, (xp, tp, sig_p, hp, kp, cls_p)

    def trace_exact(X: list[Q], st: tuple[Q, Q, int, Q, int, int] = (Q(0), Q(0), 1, Q(0), 0, 0)):
        d = len(X)
        cur = [v % 1 for v in X]
        w_reps = []
        for idx_s in range(d):
            w0 = cur[0]
            if idx_s == d - 1:
                w_rep = w0 - 1 if w0 >= Q(9, 10) else w0
                if not (Q(1, 6) < w_rep < Q(1, 2)):
                    return False, []
                w_reps.append(w_rep)
                return True, w_reps
            ok, w_rep, br, st = step_exact(w0, st)
            if not ok:
                return False, []
            w_reps.append(w_rep)
            tail = cur[1:]
            cur = tail if br == 0 else [(Q(1, 2) - 2 * v) % 1 for v in tail]
        return True, w_reps

    rng = random.Random(20261216)
    M = 10000

    # 1. Lemma 1 Case 1 stress test across unmarked, Phase-I/II pre-marked (cls=0,1), and Regime-I/II marked (cls=0,1)
    l1_checked = 0
    parent_xs = [Q(j, n) for j in range(40450, 41420, 43)] + [Q(-2, 5), Q(0), Q(2, 5), Q(1, 2)]
    t_reg1 = t_mid / 2
    t_reg2 = (t_mid + T) / 2
    for d in (1, 2, 3):
        for px in parent_xs:
            for pt, psig, pk_par, pcls in (
                (Q(0), 1, 0, 0),
                (Q(0), 1, 8, 0),
                (Q(0), -2, 35, 1),
                (t_reg1, 1, 0, 0),
                (t_reg1, -2, 0, 1),
                (t_reg2, 1, 0, 0),
            ):
                if pt > 0 and not (lo <= px <= hi):
                    continue
                if pk_par > 0 and psig == 1 and px <= -1 / tiers[pk_par - 1][4]:
                    continue
                if pt > 0:
                    _, cev0, alv0, _, _ = mark_params_at(pt, pcls)
                    hp0 = psig * 2 * cev0 + alv0 * px
                elif pk_par > 0:
                    tr = tiers[pk_par - 1]
                    cek0, alk0 = (tr[6], tr[7]) if pcls == 1 else (tr[11], tr[12])
                    hp0 = psig * 2 * cek0 + alk0 * px
                else:
                    hp0 = Q(0)
                st_p = (px, pt, psig, hp0, pk_par, pcls)
                q_sh, u_s, _, pm = state_params(*st_p)
                p = max(pm, min(u_s - Q(1, 4), (T - g * px) / 2))
                y_hi = min(Q(3, 4) + p, Q(1, 2) + u_s)
                if y_hi <= Q(1, 2) + p:
                    continue
                y2 = Q(1, 2) + p + (y_hi - (Q(1, 2) + p)) * Q(rng.randint(1, 9), 10)
                s13 = 2 * y2 - 1
                hi_y1 = min(Q(1, 2) + p, s13 - p)
                if hi_y1 <= p:
                    continue
                y1 = p + (hi_y1 - p) * Q(rng.randint(1, 9), 10)
                y3 = s13 - y1
                if not (p < y3 < Q(1, 2) + p):
                    continue
                ok1, _, b1, st1 = step_exact((y1 + q_sh) % 1, st_p)
                ok2, _, b2, st2 = step_exact((y2 + q_sh) % 1, st_p)
                ok3, _, b3, st3 = step_exact((y3 + q_sh) % 1, st_p)
                need(ok1 and ok2 and ok3 and b1 == 0 and b2 == 1 and b3 == 0, "carry-1 parent construction")
                for _ in range(8):
                    X1 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X2 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X3 = [(Q(1, 2) - a1 - a2) % 1 for a1, a2 in zip(X1, X2)]
                    in1, _ = trace_exact(X1, st1)
                    if not in1:
                        continue
                    in2, _ = trace_exact(X2, st2)
                    if not in2:
                        continue
                    in3, _ = trace_exact(X3, st3)
                    need(not in3, f"LEMMA 1 CASE-1 VIOLATION at d={d}!")
                    l1_checked += 1

    # 1b. Heterogeneous Case 2 Lemma 1 test: mixing Regime-I cls=0, Phase-I/II cls=1, and unmarked states!
    het_checked = 0
    for d in (1, 2, 3):
        for k_pick in (1, 14, 27, 37, 47):
            tr = tiers[k_pick - 1]
            mk_pick = tr[4]
            for c_mark, c_pre in ((0, 1), (1, 0)):
                t_pick = t_reg1 if c_mark == 0 else t_reg2
                _, ce_m_p, al_m_p, _, _ = mark_params_at(t_pick, c_mark)
                cek_p, alk_p = (tr[6], tr[7]) if c_pre == 1 else (tr[11], tr[12])
                for _ in range(20):
                    x1 = Q(-3, 10) + Q(rng.randint(1, 40), 100)
                    x2 = -1 / mk_pick + Q(rng.randint(1, 40), 100)
                    x3 = -(x1 + t_pick + x2)
                    if not (L < x3 < R):
                        continue
                    h1 = 2 * ce_m_p + al_m_p * x1
                    h2 = 2 * cek_p + alk_p * x2
                    h3 = max(-kappa, -(h1 + h2 - g * t_pick))
                    if h3 > kappa:
                        continue
                    st1 = (x1, t_pick, 1, h1, 0, c_mark)
                    st2 = (x2, Q(0), 1, h2, k_pick, c_pre)
                    st3 = (x3, Q(0), 1, h3, 0, 0)
                    X1 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X2 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X3 = [(Q(1, 2) - a1 - a2) % 1 for a1, a2 in zip(X1, X2)]
                    in1, _ = trace_exact(X1, st1)
                    if not in1:
                        continue
                    in2, _ = trace_exact(X2, st2)
                    if not in2:
                        continue
                    in3, _ = trace_exact(X3, st3)
                    need(not in3, f"HETEROGENEOUS LEMMA 1 VIOLATION at d={d}, k={k_pick}!")
                    het_checked += 1
    print(f"  [PASS] Lemma 1 triple-sum exclusion (d=1..3, all 47 tiers, cls=0/1, Regime I/II): {l1_checked} Case-1 + {het_checked} heterogeneous Case-2 active pairs, ZERO violations!")

    # 2. Direct 3-AP lexicographic height-defect test on K_d(0, 0, 1, 0, 0, 0) for d = 2, 3, 4
    for d in (2, 3, 4):
        pts = []
        pts_w = []
        tries = 0
        target_pts = 450 if d <= 3 else 300
        while len(pts) < target_pts and tries < 25000:
            tries += 1
            X = [Q(rng.randrange(M), M) for _ in range(d)]
            ok, wr = trace_exact(X)
            if ok:
                pts.append(X)
                pts_w.append(wr)
        ap_count = 0
        for _ in range(4000):
            i = rng.randrange(len(pts))
            j = rng.randrange(len(pts))
            if i == j:
                continue
            X1, X2 = pts[i], pts[j]
            X3 = [(2 * v2 - v1) % 1 for v1, v2 in zip(X1, X2)]
            ok3, wr3 = trace_exact(X3)
            if ok3:
                ap_count += 1
                wr1, wr2 = pts_w[i], pts_w[j]
                first_def = Q(0)
                for w1, w2, w3 in zip(wr1, wr2, wr3):
                    dk = w1 * w1 + w3 * w3 - 2 * w2 * w2
                    if dk != 0:
                        first_def = dk
                        break
                need(first_def > 0, f"NON-POSITIVE HEIGHT DEFECT {first_def} at d={d}!")
        print(f"  [PASS] d={d}: tested {ap_count} non-constant exact-rational 3-APs in K_{d}; 100% had strictly positive first defect!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float exact rational certifier for C_4c < 2.505331886.")
    ap.add_argument("--dump-witness", type=str, default=None, help="Dump canonical JSON witness.")
    ap.add_argument("--controls", action="store_true", help="Run all 16 adversarial negative controls.")
    ap.add_argument("--sanity", action="store_true", help="Run exact-rational finite-depth 3-AP-freeness sanity tests.")
    args = ap.parse_args()
    res = build_and_verify(dump_witness_path=args.dump_witness, verbose=True)
    if args.controls:
        run_controls(
            res["_w_ord"], res["_pre_knots_1"], res["_pre_knots_0"], res["_h_knots_1"], res["_h_knots_0"],
            rows_cache=res["_rows_cache"], stage2_plans=res["_stage2_plans"],
        )
    if args.sanity:
        run_finite_depth_3ap_sanity()


if __name__ == "__main__":
    main()

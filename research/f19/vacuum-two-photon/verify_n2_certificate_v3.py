#!/usr/bin/env python3
"""
verify_n2_certificate_v3.py
Independent, fast, zero-float-trust exact rational verifier for n2_certificate.json.

P0 fixes over v2:
1. Fixed infinite recursion in `arcsin_bounds(0, 0)` and added explicit domain
   validation `-SCALE <= r_lo <= r_hi <= SCALE`.
2. Enforced strict `type(...) is int` checks for `M`, `nt`, and `nw` (rejecting
   floats like `400.5` or booleans silently coerced by `int(...)`).
3. Upgraded per-box margin check from `> 0` to `> Fraction(1, 500)` and printed
   the exact rational minimum certified gap `num / den`.
"""

import json
import math
import sys
from fractions import Fraction


SCALE = 1 << 48
MIN_REQUIRED_MARGIN = Fraction(1, 500)


def frac_to_lo(x: Fraction) -> int:
    """Exact floor(x * SCALE)."""
    return (x.numerator * SCALE) // x.denominator


def frac_to_hi(x: Fraction) -> int:
    """Exact ceil(x * SCALE)."""
    num = x.numerator * SCALE
    den = x.denominator
    return -((-num) // den)


def mul_lo(a: int, b: int) -> int:
    """Exact floor((a/SCALE)*(b/SCALE)*SCALE) for a, b >= 0."""
    return (a * b) // SCALE


def mul_hi(a: int, b: int) -> int:
    """Exact ceil((a/SCALE)*(b/SCALE)*SCALE) for a, b >= 0."""
    return (a * b + SCALE - 1) // SCALE


def div_lo(a: int, b: int) -> int:
    """Exact floor((a/SCALE)/(b/SCALE)*SCALE) for a >= 0, b > 0."""
    return (a * SCALE) // b


def div_hi(a: int, b: int) -> int:
    """Exact ceil((a/SCALE)/(b/SCALE)*SCALE) for a >= 0, b > 0."""
    return (a * SCALE + b - 1) // b


def isqrt_scaled(x_int: int) -> tuple[int, int]:
    """Exact outward-rounded (lo, hi) for sqrt(x_int / SCALE) * SCALE (x_int >= 0)."""
    if x_int <= 0:
        return 0, 0
    val = x_int * SCALE
    r = math.isqrt(val)
    return r, (r if r * r == val else r + 1)


def pow_interval(lo: int, hi: int, k: int) -> tuple[int, int]:
    """Outward-rounded integer power [lo, hi]^k in fixed-point SCALE (0 <= lo <= hi)."""
    res_lo, res_hi = SCALE, SCALE
    b_lo, b_hi = lo, hi
    e = k
    while e > 0:
        if e & 1:
            res_lo = mul_lo(res_lo, b_lo)
            res_hi = mul_hi(res_hi, b_hi)
        e >>= 1
        if e > 0:
            b_lo = mul_lo(b_lo, b_lo)
            b_hi = mul_hi(b_hi, b_hi)
    return res_lo, res_hi


def _arctan_inv_int_bounds(q: int, terms: int = 20) -> tuple[Fraction, Fraction]:
    """Rigorous (lo, hi) bounds for arctan(1/q) (q >= 2) via alternating Taylor series."""
    s = Fraction(0)
    q2 = q * q
    denom_pow = q
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * denom_pow)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        denom_pow *= q2
    next_term = Fraction(1, (2 * terms + 1) * denom_pow)
    if terms % 2 == 0:
        return s, s + next_term
    return s - next_term, s


def compute_pi_bounds() -> tuple[int, int]:
    """Self-contained Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a5_lo, a5_hi = _arctan_inv_int_bounds(5, terms=22)
    a239_lo, a239_hi = _arctan_inv_int_bounds(239, terms=10)
    pi_lo_f = 16 * a5_lo - 4 * a239_hi
    pi_hi_f = 16 * a5_hi - 4 * a239_lo
    return frac_to_lo(pi_lo_f), frac_to_hi(pi_hi_f)


PI_LO, PI_HI = compute_pi_bounds()
SQRT2_LO, SQRT2_HI = isqrt_scaled(2 * SCALE)
if not (SQRT2_LO * SQRT2_LO < 2 * SCALE * SCALE < SQRT2_HI * SQRT2_HI):
    raise ValueError("Internal sqrt(2) envelope check failed")
if not (PI_LO < PI_HI):
    raise ValueError("Internal pi envelope check failed")


def exp_neg_bounds(x: Fraction) -> tuple[int, int]:
    """
    Rigorous fixed-point (lo, hi) bounds for exp(-x) (x >= 0) via range reduction
    x = k * y with 0 <= y <= 1/2 and alternating Taylor T_15(y) <= exp(-y) <= T_16(y).
    On y <= 1/2, T_16(y) - T_15(y) = y^16 / 16! <= (1/2)^16 / 16! ~ 7.29e-19.
    """
    if x < 0:
        raise ValueError(f"exp_neg_bounds requires x >= 0, got {x}")
    if x == 0:
        return SCALE, SCALE
    k = max(1, int(2 * x) + 1)
    y = x / k
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, 16):
        term = -term * y / j
        s += term
    lo_y_f = s
    term = -term * y / 16
    hi_y_f = lo_y_f + term
    lo_y = frac_to_lo(lo_y_f)
    hi_y = frac_to_hi(hi_y_f)
    if lo_y <= 0:
        raise ValueError("Underflow in exp_neg_bounds single step")
    return pow_interval(lo_y, hi_y, k)


def _arcsin_pos_small(r_lo: int, r_hi: int) -> tuple[int, int]:
    """
    Non-recursive rigorous bounds for arcsin(r) on 0 <= r_lo <= r_hi <= (3/4)*SCALE
    via positive-coefficient power series with geometric tail bound.
    """
    if r_lo < 0 or r_hi > (3 * SCALE) // 4 or r_lo > r_hi:
        raise ValueError("r out of range [0, 3/4] for _arcsin_pos_small")
    if r_lo == 0 and r_hi == 0:
        return 0, 0
    N = 28
    s_lo, s_hi = 0, 0
    coeff_num, coeff_den = 1, 1
    r2_lo, r2_hi = mul_lo(r_lo, r_lo), mul_hi(r_hi, r_hi)
    rp_lo, rp_hi = r_lo, r_hi
    for k in range(N + 1):
        denom_k = coeff_den * (2 * k + 1)
        t_lo = (rp_lo * coeff_num) // denom_k
        t_hi = (rp_hi * coeff_num + denom_k - 1) // denom_k
        s_lo += t_lo
        s_hi += t_hi
        coeff_num *= (2 * k + 1)
        coeff_den *= (2 * k + 2)
        rp_lo = mul_lo(rp_lo, r2_lo)
        rp_hi = mul_hi(rp_hi, r2_hi)
    denom_next = coeff_den * (2 * N + 3)
    next_hi = (rp_hi * coeff_num + denom_next - 1) // denom_next
    one_minus_r2_lo = SCALE - r2_hi
    if one_minus_r2_lo <= 0:
        raise ValueError("Invalid geometric ratio in _arcsin_pos_small")
    tail_hi = div_hi(next_hi, one_minus_r2_lo)
    return s_lo, s_hi + tail_hi


def _arcsin_nonneg(r_lo: int, r_hi: int) -> tuple[int, int]:
    """Non-recursive helper for 0 <= r_lo <= r_hi <= SCALE with fixed threshold 3/4."""
    if r_lo == 0 and r_hi == 0:
        return 0, 0
    thresh = (3 * SCALE) // 4
    if r_hi <= thresh:
        return _arcsin_pos_small(r_lo, r_hi)
    if r_lo >= thresh:
        c2_lo = max(0, SCALE - mul_hi(r_hi, r_hi))
        c2_hi = max(0, SCALE - mul_lo(r_lo, r_lo))
        c_lo, _ = isqrt_scaled(c2_lo)
        _, c_hi = isqrt_scaled(c2_hi)
        a_lo, a_hi = _arcsin_pos_small(c_lo, c_hi)
        return (PI_LO // 2) - a_hi, ((PI_HI + 1) // 2) - a_lo
    lo1, _ = _arcsin_pos_small(r_lo, r_lo)
    c2_lo = max(0, SCALE - mul_hi(r_hi, r_hi))
    c_lo, _ = isqrt_scaled(c2_lo)
    a_lo, _ = _arcsin_pos_small(c_lo, c_lo)
    hi2 = ((PI_HI + 1) // 2) - a_lo
    return lo1, hi2


def arcsin_bounds(r_lo: int, r_hi: int) -> tuple[int, int]:
    """Rigorous non-recursive bounds for arcsin(r) on [-SCALE, SCALE]."""
    if not (-SCALE <= r_lo <= r_hi <= SCALE):
        raise ValueError(f"arcsin_bounds domain error: r_lo={r_lo}, r_hi={r_hi}")
    if r_lo == 0 and r_hi == 0:
        return 0, 0
    if r_lo >= 0:
        return _arcsin_nonneg(r_lo, r_hi)
    if r_hi <= 0:
        lo, hi = _arcsin_nonneg(-r_hi, -r_lo)
        return -hi, -lo
    # r_lo < 0 < r_hi
    _, hi_neg_abs = _arcsin_nonneg(0, -r_lo)
    _, hi_pos = _arcsin_nonneg(0, r_hi)
    return -hi_neg_abs, hi_pos


def K_upper(a_lo: int, b_hi: int) -> int:
    """
    Rigorous fixed-point upper bound on K(a, b) = (J(a, b) - a) / 2
    for any a >= a_lo and 0 <= b <= b_hi.
    """
    if b_hi < 0:
        raise ValueError(f"K_upper requires b_hi >= 0, got {b_hi}")
    if a_lo >= b_hi:
        return 0
    if a_lo <= -b_hi:
        return -a_lo
    a_abs = -a_lo if a_lo < 0 else a_lo
    diff_sq_hi = max(0, mul_hi(b_hi, b_hi) - mul_lo(a_abs, a_abs))
    _, sq_hi = isqrt_scaled(diff_sq_hi)
    if a_lo >= 0:
        r_lo = div_lo(a_lo, b_hi)
        r_hi = min(SCALE, div_hi(a_lo, b_hi))
        _, as_hi = arcsin_bounds(r_lo, r_hi)
        a_as_hi = mul_hi(a_lo, as_hi)
    else:
        r_abs_lo = div_lo(a_abs, b_hi)
        r_abs_hi = min(SCALE, div_hi(a_abs, b_hi))
        _, as_abs_hi = arcsin_bounds(r_abs_lo, r_abs_hi)
        a_as_hi = mul_hi(a_abs, as_abs_hi)
    num_hi = sq_hi + a_as_hi
    j_half_hi = div_hi(num_hi, PI_LO)
    half_a_lo = a_lo // 2
    return max(0, j_half_hi - half_a_lo)


def F_trunc_lower(x_lo: int, M: int) -> int:
    """Rigorous fixed-point lower bound on F_M(x) for x >= x_lo / SCALE >= 0."""
    s = SCALE
    x2_lo = mul_lo(x_lo, x_lo)
    xp_lo = SCALE
    c = Fraction(1)
    for k in range(1, M + 1):
        c = c * (Fraction(1, 2) - (k - 1)) / k
        c2 = c * c
        xp_lo = mul_lo(xp_lo, x2_lo)
        s += (xp_lo * c2.numerator) // c2.denominator
    return s


def min_8t2_minus_8t(p: Fraction, q: Fraction) -> Fraction:
    vals = [8 * p * p - 8 * p, 8 * q * q - 8 * q]
    if p <= Fraction(1, 2) <= q:
        vals.append(Fraction(-2))
    return min(vals)


def _require_strict_int(box: dict, key: str) -> int:
    val = box.get(key)
    if type(val) is not int:
        raise ValueError(f"Field '{key}' must be an exact int, got {type(val).__name__}: {val!r}")
    return val


def verify_box(box: dict) -> Fraction:
    l = Fraction(box["l"])
    u = Fraction(box["u"])
    M = _require_strict_int(box, "M")
    nt = _require_strict_int(box, "nt")
    nw = _require_strict_int(box, "nw")
    R = Fraction(box["R_wigner"])
    W = Fraction(box["W_husimi"])

    if not (Fraction(0) < l < u <= Fraction(12)):
        raise ValueError(f"Invalid interval [{l}, {u}]")
    if M < 0 or nt <= 0 or nw <= 0 or R <= 0 or W <= 0:
        raise ValueError(f"Invalid grid parameters: M={M}, nt={nt}, nw={nw}, R={R}, W={W}")

    dt = R / nt
    N_bar = 0
    for i in range(nt):
        p = i * dt
        q = (i + 1) * dt
        a_min_f = l * l + 1 + min_8t2_minus_8t(p, q)
        a_min_lo = frac_to_lo(a_min_f)
        b_max_hi = mul_hi(4 * SQRT2_HI, frac_to_hi(u * q))
        _, ep_hi = exp_neg_bounds(2 * p)
        eq_lo, _ = exp_neg_bounds(2 * q)
        weight_hi = max(0, ep_hi - eq_lo)
        N_bar += 2 * mul_hi(weight_hi, K_upper(a_min_lo, b_max_hi))
    _, e2R_hi = exp_neg_bounds(2 * R)
    N_bar += mul_hi(frac_to_hi(16 * R + 8), e2R_hi)

    dw = W / nw
    u_lo = frac_to_lo(u)
    u_hi = frac_to_hi(u)
    H_low = 0
    for i in range(nw):
        w0 = i * dw
        w1 = (i + 1) * dw
        s2_w0_lo = mul_lo(SQRT2_LO, frac_to_lo(w0))
        s2_w1_hi = mul_hi(SQRT2_HI, frac_to_hi(w1))
        if s2_w1_hi <= u_lo:
            ratio_lo = div_lo(s2_w0_lo, u_hi)
            val_min = mul_lo(u_lo, F_trunc_lower(ratio_lo, M))
        elif s2_w0_lo >= u_hi:
            ratio_lo = div_lo(u_lo, s2_w1_hi)
            val_min = mul_lo(s2_w0_lo, F_trunc_lower(ratio_lo, M))
        else:
            val_min = u_lo
        ew0_lo, _ = exp_neg_bounds(w0)
        _, ew1_hi = exp_neg_bounds(w1)
        weight_lo = max(0, ew0_lo - ew1_hi)
        H_low += mul_lo(weight_lo, val_min)

    d = max(Fraction(0), Fraction(H_low, SCALE) - u)
    margin = d * (2 * l + d) - 1 - Fraction(N_bar, SCALE)
    if margin <= MIN_REQUIRED_MARGIN:
        raise ValueError(
            f"Box [{l}, {u}] failed margin > {MIN_REQUIRED_MARGIN}: "
            f"exact margin = {margin.numerator}/{margin.denominator} (~{float(margin):.10f})"
        )
    return margin


def main():
    # Self-test edge case arcsin_bounds(0, 0) and K_upper(0, SCALE)
    if arcsin_bounds(0, 0) != (0, 0):
        raise ValueError("Self-test failed: arcsin_bounds(0, 0) != (0, 0)")
    if K_upper(0, SCALE) <= 0:
        raise ValueError("Self-test failed: K_upper(0, SCALE) <= 0")

    path = sys.argv[1] if len(sys.argv) > 1 else "n2_certificate.json"
    with open(path) as f:
        cert = json.load(f)
    boxes = cert.get("boxes")
    if not isinstance(boxes, list) or len(boxes) == 0:
        raise ValueError("Certificate contains no boxes")
    if Fraction(boxes[0]["l"]) != Fraction(1, 8):
        raise ValueError(f"First box must start at 1/8, got {boxes[0]['l']}")
    if Fraction(boxes[-1]["u"]) != Fraction(12, 1):
        raise ValueError(f"Last box must end at 12, got {boxes[-1]['u']}")

    min_margin = None
    min_idx = -1
    for idx, box in enumerate(boxes):
        if idx > 0 and Fraction(boxes[idx - 1]["u"]) != Fraction(box["l"]):
            raise ValueError(f"Coverage gap before box {idx}: {boxes[idx-1]['u']} != {box['l']}")
        m = verify_box(box)
        if min_margin is None or m < min_margin:
            min_margin = m
            min_idx = idx

    print(f"Python version: {sys.version.split()[0]}")
    print(f"VERIFIED ALL {len(boxes)} BOXES covering [1/8, 12] with margin > {MIN_REQUIRED_MARGIN}.")
    print(
        f"Minimum certified exact rational margin: "
        f"{min_margin.numerator}/{min_margin.denominator} "
        f"(~{float(min_margin):.16f}) at box #{min_idx + 1} "
        f"[{boxes[min_idx]['l']}, {boxes[min_idx]['u']}]"
    )


if __name__ == "__main__":
    main()

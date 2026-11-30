#!/usr/bin/env python3
"""
generate_n2_certificate_v2.py
Search heuristic (floating-point) that generates a candidate monotone-box
certificate (n2_certificate.json) for Regime II (s in [1/8, 12]) of the
vacuum-two-photon F19 inequality H_2(s)^2 - A_2(s) > 0.

IMPORTANT: Floating-point values here are used ONLY to find candidate boxes.
Mathematical certification is performed independently by verify_n2_certificate_v2.py
using exact fixed-denominator outward-rounded integer arithmetic (zero float trust).
"""

import json
import math
from fractions import Fraction


def K_float(a: float, b: float) -> float:
    """Floating-point estimate of K(a,b) = (J(a,b) - a) / 2."""
    if a >= b:
        return 0.0
    if a <= -b:
        return -a
    r = max(-1.0, min(1.0, a / b))
    j = (2.0 / math.pi) * (math.sqrt(max(0.0, b * b - a * a)) + a * math.asin(r))
    return 0.5 * (j - a)


def min_8t2_minus_8t(p: float, q: float) -> float:
    """Exact minimum of 8t^2 - 8t on [p, q] (vertex at t = 1/2)."""
    vals = [8 * p * p - 8 * p, 8 * q * q - 8 * q]
    if p <= 0.5 <= q:
        vals.append(-2.0)
    return min(vals)


def wigner_neg_upper_float(l: float, u: float, R: float = 20.0, nt: int = 400) -> float:
    """Floating-point estimate of monotone-box upper bound on N(s) for s in [l, u]."""
    dt = R / nt
    total = 0.0
    for i in range(nt):
        p = i * dt
        q = (i + 1) * dt
        a_min = l * l + 1.0 + min_8t2_minus_8t(p, q)
        b_max = 4.0 * math.sqrt(2.0) * u * q
        total += 2.0 * (math.exp(-2.0 * p) - math.exp(-2.0 * q)) * K_float(a_min, b_max)
    tail = (16.0 * R + 8.0) * math.exp(-2.0 * R)
    return total + tail


def F_trunc_float(x: float, M: int) -> float:
    """Floating-point estimate of positive-coefficient truncation F_M(x) for x in [0, 1]."""
    s = 1.0
    c = 1.0
    x2 = x * x
    xp = 1.0
    for k in range(1, M + 1):
        c *= (0.5 - (k - 1)) / k
        xp *= x2
        s += (c * c) * xp
    return s


def husimi_lower_float(u: float, M: int = 8, W_max: float = 30.0, nw: int = 300) -> float:
    """Floating-point estimate of lower bound on H_2(u)."""
    dw = W_max / nw
    total = 0.0
    for i in range(nw):
        w0 = i * dw
        w1 = (i + 1) * dw
        s2_w0 = math.sqrt(2.0) * w0
        s2_w1 = math.sqrt(2.0) * w1
        if s2_w1 <= u:
            val_min = u * F_trunc_float(s2_w0 / u, M)
        elif s2_w0 >= u:
            val_min = s2_w0 * F_trunc_float(u / s2_w1, M)
        else:
            val_min = u
        total += (math.exp(-w0) - math.exp(-w1)) * val_min
    return total


def certify_interval(l_frac: Fraction, u_frac: Fraction, depth: int = 0, max_depth: int = 16):
    l = float(l_frac)
    u = float(u_frac)
    for M, nt, nw in [(4, 300, 300), (8, 500, 500), (16, 800, 800)]:
        N_bar = wigner_neg_upper_float(l, u, R=20.0, nt=nt)
        H_low = husimi_lower_float(u, M=M, W_max=30.0, nw=nw)
        d = max(0.0, H_low - u)
        margin = d * (2.0 * l + d) - 1.0 - N_bar
        if margin > 1e-4:
            return [{
                "l": f"{l_frac.numerator}/{l_frac.denominator}",
                "u": f"{u_frac.numerator}/{u_frac.denominator}",
                "M": M,
                "R_wigner": 20,
                "nt": nt,
                "W_husimi": 30,
                "nw": nw,
                "float_margin_hint": round(margin, 8),
            }]
    if depth >= max_depth:
        raise RuntimeError(f"Failed to certify [{l_frac}, {u_frac}] at max_depth={max_depth}")
    mid = (l_frac + u_frac) / 2
    return certify_interval(l_frac, mid, depth + 1, max_depth) + certify_interval(mid, u_frac, depth + 1, max_depth)


def main():
    boxes = certify_interval(Fraction(1, 8), Fraction(12, 1))
    cert = {
        "family": "span{|0>, |2>} vacuum-two-photon",
        "regime": "Regime II: [1/8, 12]",
        "total_boxes": len(boxes),
        "boxes": boxes,
    }
    with open("n2_certificate.json", "w") as f:
        json.dump(cert, f, indent=2)
    print(f"Generated n2_certificate.json with {len(boxes)} boxes.")


if __name__ == "__main__":
    main()

from fractions import Fraction
import itertools
from typing import List,Optional,Tuple

def odd_primes(n: int) -> List[int]:
    out: List[int] = []
    cand = 3
    while len(out) < n:
        ok = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                ok = False
                break
            d += 1
        if ok:
            out.append(cand)
        cand += 2
    return out


def make_support(k: int, exclude: Optional[int] = None) -> List[int]:
    ps = odd_primes(k + (1 if exclude is not None else 0))
    if exclude is not None and exclude in ps:
        ps.remove(exclude)
    return ps[:k]


def make_caps_exact(k: int) -> List[Fraction]:
    base = [
        Fraction(3, 2), Fraction(53, 32), Fraction(3, 2), Fraction(7, 4),
        Fraction(15, 8), Fraction(35, 16), Fraction(37, 16), Fraction(5, 2),
        Fraction(21, 8), Fraction(11, 4),
    ]
    while len(base) < k - 2:
        base.append(base[-1] + Fraction(1, 8))
    return base[: k - 2]


def list_trees(h: int) -> List[Tuple[str, int, int]]:
    L_h = (3**h + 1) // 2
    out = []
    for bits in itertools.product((0, 1), repeat=h - 2):
        l0, l1 = 2 * (3 ** (h - 2)), 3 ** (h - 1)
        for k, b in enumerate(bits):
            sz = 3 ** (h - 3 - k)
            if b == 0:
                l0 -= sz
            else:
                l1 -= sz
        assert l0 + l1 == L_h
        out.append((f"h{h}_({l0}+{l1})", l0, l1))
    return out


def make_alpha_tree_exact(
    h: int, l0: int, l1: int, m0: Fraction
) -> Tuple[List[Fraction], List[List[Fraction]]]:
    L_h = l0 + l1
    assert L_h == (3**h + 1) // 2
    assert 0 < m0 < 1
    m1 = 1 - m0
    a0 = (m0 * L_h) / l0
    a1 = (m1 * L_h) / l1
    u0 = [m0] + [min(m0, a0 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    u1 = [m1] + [min(m1, a1 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    assert a0 * l0 + a1 * l1 == L_h
    return [m0, m1], [u0, u1]



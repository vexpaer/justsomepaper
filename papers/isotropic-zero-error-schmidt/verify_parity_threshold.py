"""Independent rational checks of fidelity brackets and equality seeds."""
from fractions import Fraction as Q
from math import comb


def sign_at(n, fidelity):
    """Sign of 1 - sqrt(2 O(t)) - sqrt(E(t)), without radicals."""
    if isinstance(fidelity, Q):
        a, b = fidelity.numerator, fidelity.denominator
    else:
        a, b = fidelity
    # Scale each term by a**n, which is positive.
    c = b - a
    odd = sum(comb(n, j) * a ** (n-j) * c ** j for j in range(1, n+1, 2))
    even = sum(comb(n, j) * a ** (n-j) * c ** j for j in range(2, n+1, 2))
    h = a**n - 2*odd - even
    if h < 0:
        return -1
    delta = h*h - 8*odd*even
    return (delta > 0) - (delta < 0)


def probability_brackets(n, f_lo, f_hi):
    """Bound each count from a strict rational interval around the root."""
    lo, hi = 1 / f_hi - 1, 1 / f_lo - 1
    mlo = [comb(n, j) * lo**j for j in range(n+1)]
    mhi = [comb(n, j) * hi**j for j in range(n+1)]
    odd = range(1, n+1, 2)
    even = range(2, n+1, 2)
    odd_hi = sum(mhi[j] for j in odd)
    odd_lo = sum(mlo[j] for j in odd)
    even_lo = sum(mlo[j] for j in even)
    wl = {j: 2*mlo[j]/odd_hi for j in odd}
    vu = {j: mhi[j]/even_lo for j in even}
    wu_n = 2*mhi[n]/odd_lo if n % 2 else Q(0)
    for j in range(4, n+1, 2):
        wl[1] -= vu[j]
        wl[j-1] -= vu[j]
    if n % 2:
        wl[n-2] -= wu_n
    assert all(wl[j] > 0 for j in odd if j < n)


def equality_seed(n, s, t, z):
    """Reconstruct the seed from diagonal entries, then Walsh transform."""
    d = 1 << n

    def character(a, x):
        return (-1)**((a & x).bit_count() % 2)

    p = [int(character(s, x) == character(t, x) == 1) for x in range(d)]
    pt = list(reversed(p))
    assert sum(p) == d//4 and sum(x*y for x, y in zip(p, pt)) == 0
    # Scale the matrix by sqrt(d)*(3+z)/2.
    entries = [1+z - (1+z)*x + (1-z)*y for x, y in zip(p, pt)]
    assert entries.count(0) == d//4
    assert entries.count(2) == d//4 and entries.count(1+z) == d//2
    c = [sum(character(mask, x)*v for x, v in enumerate(entries))/d
         for mask in range(d)]
    assert c[0] == (2+z)/2
    assert c[s] == c[t] == -Q(1, 2) and c[s ^ t] == -z/2
    assert sum(bool(v) for v in c) == 4
    norm = sum(v*v for v in c)
    assert norm == sum(v*v for v in entries)/d
    lam = (2+z)/(3+z)
    b = (1-z)*lam/z
    assert (c[0]**2 - b*c[s ^ t]**2)/norm == lam


def main():
    tested = (2, 3, 4, 5, 8, 16, 32, 64, 128, 256)
    scale = 10**13
    for n in tested:
        lo, hi = scale//2, scale
        while hi - lo > 1:
            mid = (lo + hi)//2
            if sign_at(n, (mid, scale)) < 0:
                lo = mid
            else:
                hi = mid
        f_lo, f_hi = Q(lo, scale), Q(hi, scale)
        assert sign_at(n, f_lo) < 0 < sign_at(n, f_hi)
        assert f_hi**n < Q(3, 4)
        probability_brackets(n, f_lo, f_hi)
        print(f"n={n:3d} | {lo}/{scale} < F_n < {hi}/{scale} | allocation OK")
    cases = 0
    for n in range(2, 7):
        odd = [m for m in range(1 << n) if m.bit_count() % 2]
        for i, s in enumerate(odd):
            for t in odd[i+1:]:
                for z in (Q(1, 7), Q(2, 5), Q(5, 7)):
                    equality_seed(n, s, t, z)
                    cases += 1
    print(f"Exact Walsh / eigenvalue / witness checks: {cases}")


if __name__ == "__main__":
    main()

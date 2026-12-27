"""Exact residue checks and independent finite evidence for the zeta matrix."""
from fractions import Fraction as F
from math import isqrt
import mpmath as mp


def isprime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def angle(p, a, k, s):
    return F(k*s, p) + (F(k, p**a) if a >= 2 else 0)


def distance(x):
    frac = x-x.numerator//x.denominator
    return min(frac, 1-frac)


def main():
    exact = 0
    for p in (257, 1031, 4099, 65537, 262147, 1048583, 4000037):
        assert isprime(p), p
        for R in sorted({4, min(12,isqrt(p//16)), min(60,isqrt(p//16))}):
            assert p >= 16*R*R
            I = range(R//2+1, R+1)
            for a in (1, 2, 4, 9):
                s_star = p//(4*R)
                for r in I:
                    s = p//r
                    u = s if a == 1 else 1+p**(a-1)*s
                    assert u % p
                    if a >= 2:
                        assert (u-1) % p**(a-1) == 0
                    residue_set = set()
                    for k in I:
                        assert F(1,16) <= angle(p,a,k,s_star) <= F(1,3)
                        x = angle(p,a,k,s)
                        if k == r:
                            assert F(1,2*p) <= distance(x) <= F(R,p)
                        else:
                            assert abs(x-F(k,r)) <= F(2*R,p)
                            assert distance(x) >= distance(F(k,r))/2
                            assert k % r and k % r not in residue_set
                            residue_set.add(k % r)
                        exact += 1
    mp.mp.dps = 60
    analytic = 0
    worst_ratio = mp.mpf(0)
    # Replay the residual by log-derivative of theta1 independently of
    # its sine-series form. Numeric checks are not the proof of dominance.
    max_error = mp.mpf(0)
    for tau in (mp.mpc('0.31','0.48'), mp.mpc('0','1.07'), mp.mpc('0.5','0.88')):
        nome=mp.exp(mp.pi*1j*tau)
        square=nome**2
        def theta(x):
            z=mp.pi*x
            return mp.pi*mp.jtheta(1,z,nome,1)/mp.jtheta(1,z,nome)
        def sine_series(x):
            return mp.pi*mp.cot(mp.pi*x)+4*mp.pi*mp.fsum(
                square**n/(1-square**n)*mp.sin(2*mp.pi*n*x) for n in range(1,55))
        for p,R in ((1031,4),(4099,7),(65537,11)):
            I=range(R//2+1,R+1)
            for a in (1,2,7):
                for r in I:
                    vals=[]
                    for k in I:
                        x=angle(p,a,k,p//r)
                        y=angle(p,a,k,p//(4*R))
                        mx=mp.mpf(x.numerator)/x.denominator
                        my=mp.mpf(y.numerator)/y.denominator
                        v=theta(mx)-theta(my)
                        w=sine_series(mx)-sine_series(my)
                        max_error=max(max_error,abs(v-w))
                        vals.append(abs(v))
                        analytic+=1
                    diag=vals[r-I.start]
                    ratio=(sum(vals)-diag)/diag
                    assert ratio < 1
                    worst_ratio=max(worst_ratio,ratio)
    assert max_error < mp.mpf('1e-54')
    print(f"Exact comparisons: {exact}; independent analytic entries: {analytic}")
    print(f"Maximum theta-versus-sine error: {mp.nstr(max_error,8)}")
    print(f"Maximum off-diagonal row sum / diagonal: {mp.nstr(worst_ratio,8)}")


if __name__ == "__main__":
    main()

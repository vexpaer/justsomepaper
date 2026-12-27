from fractions import Fraction as F

def log_ratio_bounds(x, terms=20):
    assert x >= 1
    t = (x-1)/(x+1)
    lo = 2*sum((t**(2*j+1)/F(2*j+1) for j in range(terms)), F(0))
    return lo, lo + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))

rho = F(2, 3)
ln2lo, ln2hi = log_ratio_bounds(F(2))
ln3lo, ln3hi = log_ratio_bounds(F(3))
S = 32
upper = (sum((3*(s-1)*rho**s*log_ratio_bounds(F(s,s-1))[1]
              for s in range(2,S+1)), F(0)) + 3*rho**(S+1)/(1-rho))/ln2lo
refined = upper-F(2,3)-F(2,27)*(ln3lo/ln2hi-1)
assert upper < F(117,25)
assert refined < F(397,100)
print(f"strict upper endpoints: {float(upper):.12f} and {float(refined):.12f}")


"""Exact supporting arithmetic, not the proof of norm analyticity."""
from fractions import Fraction as Q

# 4L^2=9sqrt(2) C < 13 C; bound the remaining constants by 8.
assert 2*9**2 < 13**2
assert 18 < 5**2  # 6/sqrt(2) < 5
print("Uniform quartic coefficient bounds verified.")
for d in range(2, 4097):
    c = {2:0, 3:6, 4:44, 5:72}.get(d, 8*d)
    r = Q(1, 32*(c+1))
    assert r * (13*c+8) < Q(1, 2)
    for s in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
        assert (1-s)**2/2 + r*s*(13*c+8) <= Q(1, 2)
print("Exact plateau constant verified on d=2..4096 and five weight checks.")

# 1/(2q)=(1-theta)/2+theta/4 gives q=2/(2-theta).
for theta in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
    q = 2/(2-theta)
    assert 1/(2*q) == (1-theta)/2+theta/4
    assert 2/q-2 == -theta  # fourth-power slope of a single simple wedge
print("Interpolation exponents and simple-wedge equality agree.")

for n in range(1, 13):
    for count in range(n+1):
        for threshold in range(n+1):
            r = Q(1, 224)
            assert (r**(count-threshold) >= 1) == (count <= threshold)
print("Spectral test domination orientation checked exactly.")

for d in range(2, 4097):
    xdminus2, xdplus2 = Q(d-1, 2*d), Q(d+1, 2*d)
    rs = Q(1, d+1)
    assert xdminus2 + rs*xdplus2 == Q(1, 2)
    assert rs-1 != 0
print("Exact two-site obstruction threshold: rs = 1/(d+1).")

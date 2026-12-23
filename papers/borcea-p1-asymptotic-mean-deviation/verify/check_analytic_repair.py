"""Exact rational inequalities used by analytic-repair.tex; not the full conjecture."""
from fractions import Fraction as F
from math import isqrt

def check():
    # Worst quadratic coefficients for n>=100.
    B=F(101,100); C=F(101,198); x=F(4,5)
    assert B*B-F(16,25)==F(3801,10000)
    assert 1-F(16,25)/C**2<=-F(145,100)
    assert 2*F(16,25)/F(1,2)-2==F(56,100)
    assert F(3801,10000)-F(145,100)*x*x+F(56,100)*x<0
    assert -2*F(145,100)*x+F(56,100)<0
    # Rouche: 3(a-1)(a-2)-(2a+1)(a+1)=a^2-12a+5>0 for a>1000.
    assert 1000**2-12*1000+5>0 and 2*1000-12>0
    assert 2000*F(1,20)**2==5
    # Mean-deviation suppression: n/sqrt(n-2)>=sqrt(n-1).
    for n in range(17,10017):
        assert n*n >= (n-2)*(n-1)
        assert n-1>=16
    assert F(9,128)*2>F(13,100)
    # Radical kernel: r/(1-r)<(1-r)/(1+r) when 3r<1.
    for i in range(1,100):
        r=F(i,300)
        assert r/(1-r)<(1-r)/(1+r)
    r=F(1,2000)
    assert 1/(2*(1+r)**2)>F(4995,10000)
    assert F(3,2)+r/(3*(1-r))<F(15002,10000)
    r=F(4,100)
    assert F(3,2)+r/(3*(1-r))<F(1514,1000)
    # Case 2 ratio with remainder.
    assert F(599,1000)-F(501,1000000)/F(1196,1000)>F(1,2)
    assert F(598,1000)/F(1196,1000)==F(1,2)
    print("PASS: exact arithmetic bounds; 10,000 median and 99 radial controls.")
if __name__=="__main__":
    check()

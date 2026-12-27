"""Exact arithmetic replay for analytic constants. No floating-point tests or Lean claim."""
from fractions import Fraction as F
q=F
n=0
def check(label,a,b):
    global n
    assert a < b, (label,a,b)
    n+=1
    print(label, "PASS")
k=q("0.001")
# Rational square-root and pi bounds used in estimates.
check("sqrt3 lower",q("1.732")**2,3)
check("sqrt3 upper",3,q("1.733")**2)
check("sqrt6 lower",q("2.449")**2,6)
check("sqrt2 upper",2,q("1.415")**2)
# pi < 22/7 is classical. For Taylor powers, square both sides.
check("q min",q(".997"),1-2*k-6*k*k)
check("qmin^-5/2",1,q("1.01")**2*q(".997")**5)
check("r bound",5+8*k+6*k*k,6)
check("S remainder",3+q(3,8)*q("1.01")*q("2.006")**2,5)
check("c normalization",5/(1-5*k*k),6)
check("S sup",1+k+5*k*k,q("1.002"))
check("rho remainder",5+6*q("1.002"),12)
check("eta integration",12*q(22,7)/2,19)
check("eta sup",q(".5")+19*k,q(".52"))
check("psi derivative",1/(1-q("1.012")*k),q("1.002"))
check("psi derivative error",q("1.012")/(1-q("1.012")*k),q("1.014"))
check("u error",2*(19+q(".52")),40)
check("u derivative error",(24+4*q(".52"))*q("1.002")+2*q("1.014"),30)
check("w derivative error",q("4.06")/(1-q("2.03")*k),q("4.07"))
check("g error",80+2*q("2.08"),85)
check("g derivative error",60+4*q("2.08")+q("2.03")*q("4.07"),77)
check("root sign",85*k,q("2.449")/2)
check("root derivative",77*k,q("2.449"))
check("root shift",85/q("2.449"),35)
check("shifted derivative",77+4*q("1.733")*35,320)
check("Jordan",320*q(22,7)/2,503)
check("g sup",q("1.733")+85*k,q("1.82"))
check("g derivative sup",2*q("1.733")+77*k,q("3.55"))
check("H sup",2*q("1.733")+503*k,4)
check("Q remainder",q("1.82")**2/2+503+k*q("1.82")**2*4/6,505)
check("Q squared remainder",12+2*(1+q(".003466"))*505+q(".505")**2,1026)
check("C derivative min",q(".996"),1-k*q("3.55"))
check("W remainder",(1026+12+320)/q(".996"),1364)
check("W contraction",2+1364*k,2*q("1.732"))
check("T forward norm squared",1+k*q("2.03"),q("1.002")**2)
check("T inverse norm squared",1/(1-k*q("2.03")),q("1.002")**2)
check("telescoping norm",(1+q("1.002"))**2,q("4.01"))
check("joint norm",2*q("1.415")*q("4.01")+k,12)
check("right inverse lower",q("2.03")/(1-k*q("2.03")),q("2.04"))
# Exact algebraic orbit average of sin squared: Re(exp(2ix) sum of 3rd roots)=0.
# Work in Q[z]/(z^2+z+1), treating z as a primitive cube root.
def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
one=(1,0); z=(0,1); z2=mul(z,z)
assert mul(z2,z)==one
assert tuple(i+j+l for i,j,l in zip(one,z,z2))==(0,0)
print("three-rotation weight identity PASS")
print(f"{n} exact rational inequalities + exact polynomial root-of-unity check PASS")

# Independent checks of the exact algebra used before the estimates.
checks=0
for j in range(1,21):
    t=q(j,20000)  # all inside k <= .001
    for a in (q(1),q(5,4),q(21,16),q(3,2)):
        lam=q(3,4)-a*t*t
        P=4*t*t*lam*lam+4*(1-t*t)*lam-3*(1-2*t*t+t**4)
        poly=16*t**4*a*a-(16+8*t*t)*a+21-12*t*t
        assert 4*P==t*t*poly
        for z in range(-20,21):
            x=q(z,20)
            expanded=1-2*t*x+t*t*(4*(a-1)-3*x*x+4*t*(2*a-1)*x+4*t*t*a*x*x)
            direct=4*(1+t*x)*(1-t*t-lam*(1+t*x))
            assert direct==expanded and direct>q(".997")
            checks+=1
print(f"{checks} exact substitution cross-checks PASS")

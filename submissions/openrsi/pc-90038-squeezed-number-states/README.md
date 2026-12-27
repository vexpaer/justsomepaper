# [PC-90038] Partial solution: Gaussian images of the first eight number states

**Contributor:** Ximing Wang (GitHub: @vexpaer), South China University of Technology.  
**Disclosure:** AI-assisted research and preparation. The interval certificate below is reproducible with Python 3 and uses exact integers or rational numbers for all assertions. This is a written partial solution, not a Lean proof or a full resolution.

## Result

In the conventions of [PC-90038](https://github.com/OpenRSI-Foundation/physics-commons/issues/826), let
\(G(\rho)=(8\pi)^{-1/2}\int_{\mathbb R^2}\sqrt{Q_\rho}\) and \(N(\rho)=\int_{\mathbb R^2}|W_\rho|\). Then \(G(\rho)^2\ge N(\rho)\) for every finite convex mixture of projectors onto one-mode Gaussian-unitary images of individual number states \(|0\rangle,\ldots,|7\rangle\). Equality holds exactly at coherent projectors. There is no restriction on the magnitude of squeezing or displacement. This is not a statement about arbitrary superpositions in the span of \(|0\rangle,\ldots,|7\rangle\).

The new scope relative to [the previous baseline submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/940) is the coherent non-Gaussian squeezing sector. With nonzero squeezing, the Bargmann polynomial acquires a nonconstant quadratic exponential and has infinitely many Fock coefficients of the same parity. These states are not in the undisplaced Fock-diagonal or vanishing-excited-coherence sectors, and are not the displaced finite Fock or vacuum–number superposition families considered in [the technical note](https://zenodo.org/records/24658460) and [the vacuum–number result](https://the-omega-institute.github.io/trureturing-mdbook/Library/ContinuousObservables/gagatsos2026wignerhusimi.html). Even undoing an arbitrary displacement cannot turn a nonconstant quadratic exponential into a polynomial. The original general conjecture of [Gagatsos](https://arxiv.org/abs/2611.30969) remains open.

## Proof

Displacements and rotations preserve both integrals. A real squeeze preserves \(N\) by the symplectic covariance of the Wigner transform and its unit Jacobian. Write \(c=\cosh r\), \(t=\tanh r\ge0\); the other sign is equivalent by rotation. In the usual normalized Bargmann representation, \(G=(2\pi)^{-1}\int |f(z)|e^{-|z|^2/2}\,d^2z\). The squeezed vacuum has function \(c^{-1/2}e^{-tz^2/2}\). Applying the squeezed creation operator \(cz+\sinh r\,\partial_z\) repeatedly and conjugating out the exponential leaves \(z/c+\sinh r\,\partial_z\). Its exponential on \(1\) is \(e^{zu/c+tu^2/2}\), so
\[
 f_n(z)=\frac{e^{-tz^2/2}}{\sqrt{c\,n!}}\left.\partial_u^n e^{zu/c+tu^2/2}\right|_{u=0}.
\]
Circularize the absolute Gaussian with \(z=\Re w/\sqrt{1+t}+i\Im w/\sqrt{1-t}\), which has Jacobian \(c\). Then \(z/c=a w+b\bar w\), with \(a=\sqrt{(1+c^{-1})/2}\), \(b=-\sqrt{(1-c^{-1})/2}\), \(2ab=-t\). Let \(x=|w|^2/2\). In the polynomial before the normalization by \(\sqrt{n!}\), the angular Fourier coefficient of mode \(n\) is \(H_n=a^n(2x)^{n/2}\). For \(n\ge2\), mode \(n-2\) receives contributions only from \((aw+b\bar w)^n\) and \(\frac{n(n-1)}2t(aw+b\bar w)^{n-2}\). Its sum is \(B_n=\frac n2a^{n-2}t(2x)^{(n-2)/2}(n-1-2x)\). Each absolute Fourier coefficient is at most the angular mean absolute value, whence
\[
 G^2\ \ge\ \frac c{n!}\left[\int_0^\infty e^{-x}\max\{H_n,|B_n|\}\,dx\right]^2 .
\]

Mode \(n\) alone yields \(G^2\ge c[(1+c^{-1})/2]^n G(|n\rangle)^2\), with \(G(|n\rangle)^2=2^n\Gamma(1+n/2)^2/n!\). For \(n=0\), \(G^2=c\) and \(N=1\). For \(n=1,2\), the factor is at least \(1\) on \(c\ge1\); \(G(|1\rangle)^2=\pi/2\), \(G(|2\rangle)^2=2\). For \(n=3\), subtracting \(27/32\) from that factor gives \((c-2)^2(4c+1)/(32c^2)\), so \(G^2\ge81\pi/128>99/50\). For \(n\ge4\) and \(c\ge2^n-n\) the factor is at least \(1\) by Bernoulli, and the unsqueezed comparison is included in the exact certificate.

For \(n=4\), select mode 2 on \(0\le x\le1\) and mode 4 on \(x\ge1\), or select mode 4 everywhere. This gives the integral lower bound \(\max\{8a^4,(16/e-4)a^2t+(20/e)a^4\}\). Round the two coefficients down to \(1.886,7.357\); check \(1\le c\le12\) in hundredths using the left endpoint for \(c,t\) and the right for \(a\). For \(n=5,6,7\) use the displayed two-mode bound on \(1\le c\le2^n-n\), retaining only \(0\le x\le20\). On each rectangular grid cell, \(e^{-x}\) is rounded down at the right endpoint, \(x^{1/2}\) at the left, and \(|n-1-2x|\) by its minimum on the interval. All terms are nonnegative. The fixed-point scale is \(10^{10}\), every product or square root is rounded down, and \(0.9950124791<e^{-1/200}\) by the degree-three alternating Taylor bound. These are interval bounds, not approximations at sampled squeezing values.

For \(N\), polar integration gives \(\int_0^\infty e^{-x}|(-1)^n L_n(2x)|\,dx\). For \(n=1\) this is \(4e^{-1/2}-1<3/2\). For \(2\le n\le7\), compute the unique polynomial \(q\) with \(q'-q=(-1)^n L_n(2x)\). The code brackets all \(n\) roots by sign changes in disjoint rational intervals; these exhaust the roots by degree. Splitting the integral at the roots expresses it as a signed sum of the values \(e^{-x}q(x)\), including the boundary value \(q(0)=-1\). Termwise rational bounds for \(q\) and the positive exponential Taylor series with geometric-tail bounds give a rigorous upper endpoint. The certificate verifies \(N\) lies below, and \(G^2\) above, the same thresholds \(1.9,1.98,2.2,2.45,2.65,2.75\) for \(n=2,\ldots,7\).

Finally \(N\) is convex and \(G^2\) is concave under mixtures: the latter follows by integrating \(\sqrt{Q_\rho(x)Q_\rho(y)}\), the concave geometric mean of two nonnegative affine functions, over \(x,y\). If any component has a strict bound, the mixture is strict. If every component is coherent, distinct coherent \(Q\)'s are positive and have a nonconstant ratio, yielding strict concavity along the mixture; equality therefore requires a single coherent projector.

## Exact replay

Save the following as `certificate.py` and run `python3 certificate.py`. The floating-point displays are for readability only; no acceptance check uses them.

```python
#!/usr/bin/env python3
"""Exact replay for the sharp Wigner--Husimi bound on squeezed number states.
Only Python standard library. No floating point used for assertions."""
from fractions import Fraction as F
from math import factorial, isqrt

S=10**10
EXP=9950124791
DR=200
assert F(EXP,S)<1-F(1,200)+F(1,2*200**2)-F(1,6*200**3)
def dn(a,b):
    return a*b//S
def power(a,n):
    b=S
    for _ in range(n): b=dn(b,a)
    return b
def wigner(n,roots):
    p=[F((-1)**n)]
    for i in range(1,n+1): p.append(-p[-1]*F(2*(n-i+1),i*i))
    q=[F(0)]*(n+1)
    for i in reversed(range(n+1)): q[i]=-p[i]+((i+1)*q[i+1] if i<n else 0)
    assert q[0]==-1
    def horner(cs,x):
        r=F(0)
        for c in reversed(cs): r=x*r+c
        return r
    U=F((-1)**n)
    assert len(roots)==n and all(x+1<y for x,y in zip(roots,roots[1:]))
    for i,k in enumerate(roots):
        a,b=F(k,10**6),F(k+1,10**6)
        assert (-1)**(n+i)*horner(p,a)>0 and (-1)**(n+i)*horner(p,b)<0
        ql,qh=map(sum,zip(*[sorted((c*a**j,c*b**j)) for j,c in enumerate(q)]))
        def ex(x): return sum(x**j/factorial(j) for j in range(51))
        assert b<52
        low=ex(a); high=ex(b)+b**51/factorial(51)/(1-b/52)
        candidates=[v/d for v in [ql,qh] for d in [low,high]]
        U+=2*max((-1)**(n+i)*x for x in candidates)
    return U
def husimi(n,cutoff=None):
    if cutoff is None: cutoff=2**n-n
    radial=[]; e=S
    for j in range(20*DR):
        e=dn(e,EXP); x=S*j//DR; X=S*(j+1)//DR
        r=isqrt(2*x*S)
        d=max((n-1)*S-2*X,2*x-(n-1)*S,0)
        radial.append((dn(e,power(r,n)),dn(dn(e,power(r,n-2)),d)))
    best=None
    k=DR
    while k<DR*cutoff:
        step=1 if k<1600 else 4 if k<4000 else 10
        l=S*k//DR; h=S*min(DR*cutoff,k+step)//DR
        A=isqrt((S+S*S//h)*S//2)
        T=isqrt(max(0,S-(S**3+l*l-1)//(l*l))*S)
        AA=power(A,n); BB=n*dn(power(A,n-2),T)//2
        I=sum(max(dn(y,AA),dn(z,BB)) for y,z in radial)//DR
        L=dn(l,dn(I,I))//factorial(n)
        if best is None or L<best[0]: best=(L,k)
        k+=step
    return best
roots={
    1:[500000], # exact boundary separately
    2:[292893,1707106],
    3:[207887,1147140,3144972],
    4:[161273,872880,2268310,4697535],
    5:[131780,706701,1798212,3542905,6320400],
    6:[111423,594466,1496368,2887571,4918733,7991436],
    7:[96521,513332,1283938,2450176,4091076,6367090,9697863]}
theta={2:F(19,10),3:F(99,50),4:F(11,5),5:F(49,20),6:F(53,20),7:F(11,4)}
def run(n):
    U=wigner(n,roots[n]); assert U<theta[n]
    if n==2: L=F(2)
    elif n==3: L=F(81*157,128*50) # pi>157/50
    elif n==4:
        # Split radial integral at x=1; use e<2.718282.
        # The certified comparison below keeps operation count low.
        assert sum(F(1,factorial(j)) for j in range(12))+F(1,factorial(12))/(1-F(1,13))<F(2718282,10**6)
        assert F(16)*F(10**6,2718282)-4>F(1886,1000)
        assert F(20)*F(10**6,2718282)>F(7357,1000)
        ls=[]
        for k in range(100,1200):
            l,h=F(k,100),F(k+1,100)
            a=(1+1/h)/2
            t_sq=(1-1/l**2)*10**12
            t=F(isqrt(t_sq.numerator//t_sq.denominator),10**6)
            ls.append(l/24*max(8*a*a,F(1886,1000)*a*t+F(7357,1000)*a*a)**2)
        L=min(ls)
    else: L=F(husimi(n)[0],S)
    m=n//2
    gamma2=F(factorial(m)**2) if n%2==0 else F(157,50)*F(factorial(2*m+2),4**(m+1)*factorial(m+1))**2
    assert 2**n * gamma2 / factorial(n)>theta[n]
    assert L>theta[n]
    print(f"n={n}: W upper {float(U):.10f}; G^2 lower {float(L):.10f}")
if __name__=='__main__':
    # e^(1/2) > sum of the first four Taylor terms > 8/5,
    # so W_1=4 e^(-1/2)-1 < 3/2 < pi/2.
    assert sum(F(1,2**i*factorial(i)) for i in range(4))>F(8,5)
    def arct(x,m): return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(m))
    assert 16*arct(F(1,5),6)-4*arct(F(1,239),3)>F(157,50)
    for n in range(2,8): run(n)
```

## Licensing

This written submission and `log.md` are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), attributed to Ximing Wang. The original Python certificate, including the inline copy above, is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), copyright 2026 Ximing Wang. These terms do not change the licenses of any external references or other repository files.

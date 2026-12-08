"""Exact finite checks for an infinite family needing spread 8192/2187."""
from fractions import Fraction as F
from snug_optimize import interval_solve, solve
from snug_general import minimum

N=591400663683884607830
A0=7487812485248974848
B0=28047626830891450368
C=F(B0,A0)
T=B0//3
P=3**40


def weights(t):
    p=1
    out=[]
    while p<=t:
        w=p
        while w<=t:
            out.append(w)
            w*=2
        p*=3
    a=sorted(out)
    assert len(a)==len(set(a))
    return a


def uniform_cutoff(n,a,b):
    """Different orientation from interval_solve: low 3-rows, not high 2-residue carries."""
    if not n or a>n:
        return False
    s=1<<(a-1).bit_length()
    u=v=0
    p=1
    while p<=b:
        prev=s
        while s>1 and s//2*p>=a:
            s//=2
        w=s*p
        B=0
        g=w
        while g<=b:
            g*=2
            B=2*B+1
        assert B+1>=prev//s
        assert (n-u)%p==0
        d=((n-u)//p*pow(s,-1,3))%3
        u+=d*w
        v+=B*w
        v-=(((v-u)//w)%3)*w
        if u>v or u>n:
            return False
        p*=3
    assert s==1
    assert (n-u)%p==0
    return u<=n<=v


def residue_exclusion(n, P, lower_weight, upper_weight, lower_sum):
    coins=weights(upper_weight)
    checked=0
    trial=0
    for a in coins:
        if a<lower_weight:
            continue
        b=min(upper_weight,(C.numerator*a-1)//C.denominator)
        mass=sum(w for w in coins if a<=w<=b)
        for x in range(n%P,mass+1,P):
            if x<max(a,lower_sum):
                continue
            # Converse directions use two independent exact carry encodings.
            assert not uniform_cutoff(x,a,b)
            assert interval_solve(3,2,x,a,b) is None
            trial+=1
        checked+=1
    return checked,trial


def canonical_cutoff(n,t):
    s=1<<(t-1).bit_length()
    minimal=0
    w=1
    while w<s:
        z=w
        while z<t:
            z*=3
        assert t<=z<3*t
        if (n-minimal)% (2*w):
            minimal+=z
        w*=2
    assert minimal%s==n%s
    assert minimum(3,2,t,n)[0]==minimal
    return s,minimal


def bounded(n,c,closed):
    return any(uniform_cutoff(n,a,(c.numerator*a-(not closed))//c.denominator)
               for a in weights(n))


def main():
    assert C==F(8192,2187) and B0==3*T and T>A0
    assert P//3<=F(2*A0,3)<P
    assert sum(weights(T))==538260509250112573572<N
    s,m=canonical_cutoff(N,T+1)
    assert m>N
    opt, rep=solve(3,2,N)
    assert opt==C and rep[0]==A0 and rep[-1]==B0
    assert uniform_cutoff(N,A0,B0)
    lower=residue_exclusion(N,P,A0//3+1,B0,N)
    higher=residue_exclusion(N,P,A0+1,int(C*T),0)
    assert lower[0]==141 and higher[0]==91
    print(f'Exact lift seed: cutoff modulus {s}, canonical minimum {m}, smaller capped total.')
    print(f'Lower/upper modular searches: {sum((lower[0],higher[0]))} cutoffs, {sum((lower[1],higher[1]))} candidate sums.')
    # Exact independent finite spot checks of the infinite theorem.
    n=N
    b=B0
    for k in range(9):
        if k in (0,1,2,4,8):
            assert not bounded(n,C,False) and bounded(n,C,True)
        b*=2
        q=1
        while q*3<=b:
            q*=3
        n=2*n+q
    small=47097914007979
    candidate=F(3**22,2**33)
    assert bounded(small,candidate,True) and not bounded(small,candidate,False)
    print(f'Five exact lift spot checks and a smaller explicit counterexample ({small}).')

if __name__=='__main__':
    main()

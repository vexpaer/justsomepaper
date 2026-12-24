"""Exact A382837 lower-density certificate: first cofactor and forced-divisor DP.
No third-party dependencies. Two algorithms use forward and backward DP.
Run with --cutoff 250 or 1000, --independent for the second algorithm.
"""
import argparse
from math import lcm, gcd, prod
from fractions import Fraction
from collections import Counter

def check(M, independent=False):
    B = 58
    assert M >= 100
    L = lcm(*range(1,B+1))
    D = lcm(*range(1,M+2))
    ps = []
    t = L
    for p in range(2,B+1):
        if t%p==0:
            e=0
            while t%p==0:
                t//=p;e+=1
            ps.append((p,e))
    assert t==1
    def omitted_ratio(k):
        t=k
        for p,_ in ps:
            while t%p==0:
                t//=p
        numerator=denominator=t
        p=2
        while p*p<=t:
            if t%p==0:
                numerator=numerator//p*(p-1)
                while t%p==0:
                    t//=p
            p+=1
        if t>1:numerator=numerator//t*(t-1)
        return numerator,denominator
    candidates=[(d,gcd(d,L),D//d,*omitted_ratio(d)) for d in range(B+1,M+1)]
    small=[(d,D//d) for d in range(2,B+1)]
    inf=D*100
    term=D//(M+1)
    def forward(g,S,odd):
        e,o=(inf,S) if odd else (S,inf)
        for d,gd,t,_,_ in candidates:
            if g%gd:continue
            e1,o1=(o-t if o!=inf else inf,e+t if e!=inf else inf)
            if g%d==0:e,o=e1,o1
            else:e,o=min(e,e1),min(o,o1)
        return min(e,o-term)
    def backward(g,S,odd):
        # Minimal suffix contribution for each current parity; final tail
        # is 0 for even, -1/(M+1) for odd. Reverse recursion is independent.
        e,o=0,-term
        for d,gd,t,_,_ in reversed(candidates):
            if g%gd:continue
            e1,o1=t+o,-t+e
            if g%d==0:e,o=e1,o1
            else:e,o=min(e,e1),min(o,o1)
        return S+(o if odd else e)
    if independent:
        ds=[1]
        for p,c in ps:
            ds=[g*p**e for g in ds for e in range(c+1)]
        def phi(n):
            prs=[p for p,_ in ps if n%p==0]
            return n*prod(p-1 for p in prs)//prod(prs)
        states=((g,phi(g),g,phi(L//g)) for g in ds)
    else:
        states=[(1,1,1,1)]
        for p,c in ps:
            states=[(g*p**e,n*(p-1 if e else 1),d*(p if e else 1),
                       w*((p-1)*p**(c-e-1) if e<c else 1))
                    for g,n,d,w in states for e in range(c+1)]
    counts,weights=Counter(),Counter()
    for g,num,den,w in states:
        if independent:
            divs=[d for d in range(2,B+1) if g%d==0]
            odd=bool(len(divs)%2)
            S=sum(D//x-D//y for x,y in zip(divs[::2],divs[1::2]))
            if odd:S+=D//divs[-1]
        else:
            S=0;sgn=1
            for d,t in small:
                if g%d==0:S+=sgn*t;sgn=-sgn
            odd=sgn<0
        if (S-(D//(B+1) if odd else 0))*den>D*num:
            z="old"
        else:
            z="no"
            if independent:
                delta=Fraction(S,D)-Fraction(num,den)
                if odd and delta>Fraction(1,M+1):
                    upto=int(1/delta)
                    assert upto<=M
                    if all(g%gd or Fraction(S,D)-Fraction(1,d)>
                              Fraction(num*un,den*ud)
                           for d,gd,_,un,ud in candidates[:max(0,upto-B)]):
                        z="corr"
                if z=="no" and backward(g,S,odd)*den>D*num:z="forcedDP"
            else:
                diff=S*den-D*num
                if odd and diff>0 and diff*(M+1)>D*den:
                    upto=D*den//diff
                    assert upto<=M
                    if all(g%gd or (S-t)*den*ud>D*num*un
                           for d,gd,t,un,ud in candidates[:max(0,upto-B)]):
                        z="corr"
                if z=="no" and forward(g,S,odd)*den>D*num:z="forcedDP"
        counts[z]+=1;weights[z]+=w
    assert sum(counts.values())==884736 and sum(weights.values())==L
    assert counts["old"]==686741 and weights["old"]==10097863566220317942768
    assert counts["corr"]==933 and weights["corr"]==280218196757926593024
    W=L-weights["no"]
    lower=Fraction(W,L)
    assert 10000*W>636*L
    if M==1000:
        assert counts=={"old":686741,"corr":933,"forcedDP":1344,"no":195718}
        assert weights=={"old":10097863566220317942768,"corr":280218196757926593024,
                         "forcedDP":73160878197236509152,"no":153798116083862344394256}
        assert lower==Fraction(6598006717913813791,103692776972877415050)
    if M==250:
        assert counts=={"old":686741,"corr":933,"forcedDP":1191,"no":195871}
        assert weights=={"old":10097863566220317942768,"corr":280218196757926593024,
                         "forcedDP":72205073663568065568,"no":153799071888396012837840}
        assert lower==Fraction(130759344802825483,2055172156219192010)
    print("PASS",M,"backward" if independent else "forward",dict(counts),dict(weights),lower)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--cutoff",type=int,default=1000)
    p.add_argument("--independent",action="store_true")
    a=p.parse_args()
    check(a.cutoff,a.independent)

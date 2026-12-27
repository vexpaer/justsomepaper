"""Exact residue certificates for the #845 third atom and an explicit scale jump."""
from fractions import Fraction as F
from itertools import pairwise
from verify_populations import row
from verify_atoms import locked

def audit(C,h,R,L,U,upper_closed=True,phase_upper_included=True):
    assert 0<=R<3**h and L<U
    E0=2*h+12
    D=2**E0
    assert F(2)**(-E0-1)*3**(h-1)<L
    assert 2**3>C*U
    coins=[(w,j) for j in range(h) for e in range(-E0,3)
           if L<=(w:=F(2)**e*3**j)<=C*U]
    walls=sorted({L,U}|{a for w,j in coins for a in (w,w/C) if L<a<U})
    samples=walls[:-1]+(walls[-1:] if phase_upper_included else [])
    samples += [(a+b)/2 for a,b in pairwise(walls)]
    stops=[]
    for x in samples:
        S={0}; left=right=0; prev=int(D*row(x,C,3,2,0,upper_closed)[0])
        for j in range(h):
            M=3**j
            digits={0}
            for w,k in coins:
                if k==j and x<=w and (w<C*x or upper_closed and w==C*x):
                    weight=w*D
                    assert weight.denominator==1
                    digits |= {s+int(weight) for s in digits}
            S={s+d for s in S for d in digits if (s+d-R*D)%(3*M)==0}
            ss,B=row(x,C,3,2,j,upper_closed); s=int(D*ss)
            step=M*s
            assert prev%s==0 and B+1>=prev//s
            assert digits=={i*step for i in range(B+1)}
            assert (R*D-left)%M==0
            u=((R*D-left)//M*pow(s,-1,3))%3
            right+=B*step;left+=u*step
            right-=((right-left)//step)%3*step
            assert S==set(range(left,right+1,3*step))
            prev=s
            if not S:
                stops.append(j+1)
                break
        else:
            raise AssertionError(f'survives: phase {x}')
    return len(coins),len(samples),max(stops)

def main():
    C=F(8192,2187); R=4284596748320; h=27
    a,b=F(889,1000),F(891,1000)
    inner=(F(17781,20000),F(17819,20000))
    x=F(2187,4096); R0=R%3**23
    assert R0==48153701105
    assert x<a<inner[0]<inner[1]<b<(C-2)*x
    assert (inner[1]-inner[0])/(2*inner[1])>F(1,1000)
    assert audit(C,h,R,a/(C-2),b,upper_closed=False)==(73,57,27)
    assert locked(C,x,23,R0)==4
    print(f'Third atom: C={C}, 73 coins, 57 cells, mod 3^{h}, residue {R}; lock at row 23.')

    C=F(3)**46/F(2)**71
    R=1343203533503323523479193132241080; h=70
    x=F(27,64); a,b=F(528,1000),F(532,1000)
    inner=(F(529,1000),F(531,1000))
    assert x<a<inner[0]<inner[1]<b<(C-2)*x
    assert x*C==F(3)**49/F(2)**77 and C>F(3753,1000)
    assert (inner[1]-inner[0])/(2*inner[1])>F(1,600)
    assert audit(C,h,R,a/(C-2),b,upper_closed=False)==(189,189,70)
    assert locked(C,x,70,R)==6
    print(f'Fourth atom: C={C}, 189 coins, 189 cells, mod 3^{h}, residue {R}; lock at row 70.')

    C=F(18,5); h=14; R=859430
    x=F(5,9); a=F(13,25)
    assert a<x<(C-2)*x
    n,m,k=audit(C,h,R,a/(C-2),x,phase_upper_included=False)
    lifts=(859430,10425368,19991306)
    for r in lifts:
        assert r%3**14==R and locked(C,x,16,r)==4
    assert C*(C-2)==F(144,25)
    print(f'Scale jump: C={C}, t={x}, {n} coins, {m} cells, death by row {k}; at least 3^{-15}.')

if __name__=='__main__':
    main()

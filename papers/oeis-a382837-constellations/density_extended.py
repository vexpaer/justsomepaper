from math import lcm,prod
from fractions import Fraction
from itertools import product

def certificate(B):
    L=lcm(*range(1,B+1))
    D=lcm(*range(1,B+2))
    ps=[];tmp=L
    for p in range(2,B+1):
        if tmp%p==0:
            c=0
            while tmp%p==0:tmp//=p;c+=1
            ps.append((p,c))
    assert tmp==1
    states=[(1,1,1,1)]
    for p,c in ps:
        states=[(g*p**e,num*(p-1 if e else 1),den*(p if e else 1),w*((p-1)*p**(c-e-1) if e<c else 1)) for g,num,den,w in states for e in range(c+1)]
    ds=[(d,D//d) for d in range(2,B+1)]
    count=total=0
    for g,num,den,w in states:
        a=0;s=1
        for d,c in ds:
            if g%d==0:a+=s*c;s=-s
        if s<0:a-=D//(B+1)
        if a*den>D*num:count+=1;total+=w
    assert sum(w for _,_,_,w in states)==L
    print(B,L,len(states),count,total,Fraction(total,L),float(Fraction(total,L)),flush=True)
    return Fraction(total,L)
if __name__=="__main__":
    assert certificate(53)==Fraction(920935350625927485,15208273956022020874)
    print('extended',certificate(58))

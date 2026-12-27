"""Exact branch replays of both guard constructions at rational spreads."""
from fractions import Fraction as F
from hashlib import sha256
from verify_optimal_ratio import row_bounds, power_mod, samples

def replay(c,up):
    x=2/c if up else F(1,2)
    if up:
        L=(max(x/2,2*x/c)+x/(c-2))/2
        U=F(1,2)
        low=F(1,2)
        guard=F(2)
    else:
        L=2/c
        U=((c-2)/2+c/4)/2
        low=F(2)
        guard=F(1,2)
    L0,U0=L,U
    prev=row_bounds(0,x)
    N=1
    for y,want in [(L,low),(U,low),(x,guard),((x+F(1,2)+(0 if up else L-x))/2,None)]:
        if want is None: y=(F(1,2)+2/c)/2
        term=row_bounds(0,y); vals=[]
        for d in range(4 if 2*term<=c*y else 2):
            if power_mod(d*term,3)==2: vals.append(d*term)
        assert vals==([want] if want is not None else [])
    trims=alternates=0
    for j in range(1,15000):
        b0=row_bounds(j,L)
        b=row_bounds(j,x); rad=int(prev/b)
        Q=4 if 2*b<=c*x else 2
        width=rad*(N-1)+Q
        if b0>c*U/2 and b0<2*L:
            choices=[2*b0]; mode="kill"
        elif c*U/4<b0<U and b0<=(1-(4-c)/32)*U:
            choices=[b0]; mode="trim"
        else:
            choices=[row_bounds(j,U)]
            if Q==2:
                common=b/2 if up else b
                assert common==choices[0]
                choices.append(2*common)
            mode="wait"
        if mode!="wait": assert Q==4
        for num,w in enumerate(choices):
            z=power_mod((low+w-guard)/b,3)
            if z<width: break
        else:
            raise AssertionError("guard died")
        alternates+=num
        for phase in samples(c,j,L,U):
            m=row_bounds(j,phase)
            found=[d*m for d in range(4 if 2*m<=c*phase else 2)
                   if power_mod((d*m-w)/(3**j),3)==0]
            protected=mode=="wait" or (mode=="trim" and phase<=b0)
            assert found==([w] if protected else [])
        guard+=z*b
        low+=w;N=1+(width-1-z)//3;prev=b
        if mode=="trim": U=b0;trims+=1
        if mode=="kill":
            res=power_mod(low,3**(j+1))
            print(c,"left" if up else "right","height",j+1,"trims",trims,
                  "guard population",N,"alternate waits",alternates,
                  "SHA256",sha256(str(res).encode()).hexdigest(),flush=True)
            return
    raise AssertionError((c,L0,U0,"finite replay depth exceeded"))

for C in (F(13,4),F(15,4),F(2**21,3**12)):
    replay(C,True)
    replay(C,False)

"""Independent integer interval proof. All bias endpoints are dyadic."""
from math import isqrt
from itertools import product
D=2**20; D2=D*D
bn,bd=434515,388476; gn,gd=3672157,648000
import sys
tn,td=int(sys.argv[1]) if len(sys.argv)>1 else 2890,100
TN=(20,21,22,23,24,25,26,28,30,32,35,40,50,60,80)
def ceildiv(n,d):
    assert n>=0 and d>0
    return (n+d-1)//d
def ceilroot(n):
    assert n>=0
    x=isqrt(n);return x+(x*x<n)
def ss(x):return sum(a*a for a in x)
S=[([0]*4,[5*D]*4)]
nodes=direct=empty=shift=projector=0
while S:
    l,h=S.pop();nodes+=1
    # Propagate sorted biases and Ky Fan prefix bounds.
    for i in range(2,-1,-1):l[i]=max(l[i],l[i+1])
    for i in range(1,4):h[i]=min(h[i],h[i-1])
    for i,cap in enumerate((5,8,9,12)):
        for j in range(i+1):h[j]=min(h[j],cap*D-sum(l[:i+1])+l[j])
    if any(a>b for a,b in zip(l,h)) or ss(l)>36*D2:
        empty+=1;continue
    a_lo=ss(l)
    V={(x,y) for x,y in product((l[0],h[0]),(l[1],h[1])) if x+y<=8*D}
    V.update((x,8*D-x) for x in (l[0],h[0]) if l[1]<=8*D-x<=h[1])
    V.update((8*D-y,y) for y in (l[1],h[1]) if l[0]<=8*D-y<=h[0])
    assert V
    a_hi=min(36*D2,max(x*x+y*y for x,y in V)+ss(h[2:]))
    # Parity q lower.
    ql,qh=0,2*D
    while ql<qh:
        mid=(ql+qh+1)//2
        if 856*D2+32*D*mid+18*mid*mid<=25*a_lo:ql=mid
        else:qh=mid-1
    q=max(ql,sum(l)-9*D,0)
    def close(q):
        return td*(gd*a_hi-gn*q*q)<=tn*gd*D2
    if close(q):
        direct+=1;continue
    # On hypothetical V(m)>tn/td, bound A3 from above by rank-five profile.
    gap=max(0,8*D-l[0]-l[1])
    imbalance=max(0,l[0]-h[1]-2*D); ge=max(0,gap*gap-imbalance*imbalance)
    E=4*ceilroot(gap*D)
    zb=max(0,2*l[0]+l[1]-12*D); db=0
    if gap<=2*D and l[1]>=3*D:
        dhi=max(0,h[0]-l[1])
        l0=((2*D-gap)**2-dhi*dhi)//2; lh=2*(D2-(4*D-l[1])**2)
        if min(l0,lh)>=0:
            dr=max(0,min(isqrt(l0),isqrt(lh)-ceilroot(2*gap*gap)))
            db=dr

    if gap<=D//2:
        dlo=max(0,l[0]-h[1])
        b0=D2-2*gap*D+(3*gap*gap+dlo*dlo)//2-ss(h[2:])
        bh=D2+max(0,dlo-gap)**2//2-sum((v+gap)**2 for v in h[2:])
        zb=max(zb,isqrt(max(0,min(b0,bh)))-ceilroot(3*gap*gap))
    q=max(q,isqrt(zb*zb+db*db))
    q=max(q,D-ceilroot(2*gap*gap))
    if gap<=2*D:q=max(q,min(D-gap,isqrt(max(0,D2-ceildiv(gap*gap,16)))-ceildiv(5*gap,4)))
    if gap==0:q=max(q,D)
    elif gap<D:
        L=0;H=D-gap-1
        while L<H:
            mid=(L+H+1)//2
            km=max(imbalance,l[0]-h[1]-2*mid-2*gap); gm=max(0,gap*gap-km*km)
            if (16*(mid+gap)**2+10*gm)*(mid+2*gap)+9*gm*mid<16*D2*(mid+2*gap):L=mid
            else:H=mid-1
        q=max(q,L)

    if 0<gap<D:
        L=0;H=D-gap-1
        while L<H:
            mid=(L+H+1)//2
            km=max(imbalance,l[0]-h[1]-2*mid-2*gap); gm=max(0,gap*gap-km*km)
            n,d=2,1
            if (n*((mid+gap)**2-D2)+d*gm)*((2*n-d)*mid+2*n*gap)+d*d*gm*mid<0:L=mid
            else:H=mid-1
        q=max(q,L)

    if 0<gap<D:
        L=0;H=D-gap-1
        while L<H:
            mid=(L+H+1)//2
            K=max(0,l[0]-h[1]-2*mid-2*gap); G=max(0,gap*gap-K*K)
            if (2*((mid+gap)**2-D2)+G)*(3*mid+4*gap+4*K)+G*mid<0:L=mid
            else:H=mid-1
        q=max(q,L)

    E4=EO=E
    if gap<=D//2:
        E4=min(E,2*ceilroot(gap*(2*D-gap))+2*ceilroot(2*gap*gap))
        EO=min(E,ceilroot(gap*(8*D-3*gap))+2*gap)
    cross=ceildiv(11*gap*ceilroot(2*gap*D),2)
    E4=min(E4,ceilroot(8*gap*D+4*gap*gap+cross))
    EO=min(EO,ceilroot(8*gap*D+gap*gap+cross))
    R1new=min(4*D2,max(max(ceildiv((x-y)**2,2)+2*(8*D-x-y)*D+ss(h[2:]),2*(4*D-y)**2+sum((v+8*D-x-y)**2 for v in h[2:])) for x,y in V))
    dist=max((x-4*D)**2+(y-4*D)**2 for x,y in V)+ss(h[2:])
    for _ in range(6):
        top=td*gd*a_hi-tn*gd*D2-td*gn*q*q
        if top<=0:break
        a3=ceildiv(top*bd,td*gd*bn)
        o=min(8*D2,(ceilroot(dist+a3)+EO)**2)
        a1r=min(R1new,o,(ceilroot(dist)+E)**2)
        q=max(q,isqrt(max(D2,9*D2-a1r-ceildiv(o,2)))-E4)
    A3lo=sum(max(0,v-gap)**2 for v in l[2:])
    if td*(bd*(gd*a_hi-gn*q*q)-gd*bn*A3lo)<=tn*bd*gd*D2:
        projector+=1;continue
    # Shift y = t*(l+h)/(40D); G clipped at 8.
    u=[a+b for a,b in zip(l,h)]
    mags=sorted(abs(u[0]+sum(s*y for s,y in zip(sgn,u[1:]))) for sgn in product((-1,1),repeat=3))
    for t in TN:
        ys=[t*x for x in u]
        G=ss(t*v for v in mags[:3])+ss(max(0,t*v-320*D) for v in mags[3:])
        def f(i,z):return (bd+bn)*1600*z*z-80*bn*z*ys[i]
        num=max(f(0,x)+f(1,y) for x,y in V)+sum(max(f(i,l[i]),f(i,h[i])) for i in (2,3))
        upper=gd*(8*num+8*bn*ss(ys)-bn*G)-12800*bd*gn*q*q
        if td*upper<=tn*12800*bd*gd*D2:
            shift+=1;break
    else:
        i=max(range(4),key=lambda i:(h[i]-l[i],-i))
        m=(l[i]+h[i])//2
        assert m>l[i],('unresolved',l,h)
        h1=h.copy();h1[i]=m;l2=l.copy();l2[i]=m
        S.extend(((l2,h.copy()),(l.copy(),h1)))
assert nodes==2*(direct+empty+shift+projector)-1
print(f'PASS target={tn}/{td}, {nodes} nodes; direct={direct}, projector={projector}, shift={shift}, empty={empty}')

from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache

def fall(n,k):
    if k<0 or k>n:return 0
    return prod(range(n-k+1,n+1))

def sqrt_upper(x,scale=10**12):
    assert x>=0
    return F(isqrt(x.numerator*scale**2//x.denominator)+1,scale)

def pattern_options(mask):
    s=tuple(mask>>i&1 for i in range(8))
    edges=[i for i in range(7) if s[i]!=s[i+1]]
    options=[]
    for sub in range(1,1<<len(edges)):
        used=0;match=[]
        for j,i in enumerate(edges):
            if (sub>>j)&1:
                if used&(3<<i):break
                used|=3<<i;match.append(i)
        else:
            attaches=[0,0]; cross=[[],[]]
            for side in (0,1):
                m=0;ok=True
                for i in match:
                    x=i if s[i]==side else i+1
                    y=x-1 if x==i else x+1
                    if not (0<=y<8 and s[y]==side and not (used>>y&1) and not (m>>y&1)):
                        ok=False;break
                    m|=1<<y
                attaches[side]=m if ok else 0
                free=[]
                for i in match:
                    x=i if s[i]==side else i+1
                    y=x-1 if x==i else x+1
                    if 0<=y<8 and s[y]!=side and not (used>>y&1):
                        free.append(y)
                free=sorted(set(free))
                for sub2 in range(1,1<<len(free)):
                    u=sum(1<<y for j,y in enumerate(free) if sub2>>j&1)
                    cross[side].append((u,u.bit_count()))
            options.append((len(match),used,attaches,cross))
    return s,options

P=[pattern_options(mask) for mask in range(256)]

def caps(n,a,Z):
    b=n-a;d=F(n,2)-1;W=(a*b-Z**2)/2
    za=max(F(0),Z-a+1);zb=max(F(0),Z-b+1);eps=F(n,2)-Z
    CA=min(d,W,(b-Z*za-(1-za)*(1-za*za)/2+(eps-(1-za)/2)*sqrt_upper(1-za*za))/2)
    CB=min(d,W,(a-Z*zb-(1-zb)*(1-zb*zb)/2+(eps-(1-zb)/2)*sqrt_upper(1-zb*zb))/2)
    DA=d-max(F(0),F(b-a,2));DB=d-max(F(0),F(a-b,2))
    assert min(CA,CB,DA,DB)>=0
    return W,CA,CB,DA,DB

def group_bound(n,a,Z):
    b=n-a;d=F(n,2)-1
    W,CA,CB,DA,DB=caps(n,a,Z)
    total=F(0);states=0;choices=0
    for s,opts in P:
        A=s.count(0);B=8-A
        if A>a or B>b:continue
        @lru_cache(None)
        def suffix(used):
            if used==255:return F(1)
            ua=sum(1 for i in range(8) if (used>>i&1) and s[i]==0)
            ub=used.bit_count()-ua
            v=[]
            for i in range(8):
                if used>>i&1:continue
                c=[]
                for j in (i-1,i+1):
                    if 0<=j<8 and used>>j&1:
                        c.append((DB if s[j] else DA) if s[j]==s[i] else (CB if s[j] else CA))
                if c:
                    v.append(min(c+[b-ub if s[i] else a-ua])*suffix(used|1<<i))
            return min(v)
        best=F(fall(a,A)*fall(b,B))
        for i in range(8):
            best=min(best,(b if s[i] else a)*suffix(1<<i))
        for t,used,attaches,cross in opts:
            if t>a or t>b:continue
            ra=fall(a,t)*(W/a)**t;rb=fall(b,t)*(W/b)**t
            best=min(best,min(ra,rb)*suffix(used))
            fa=min(F(a-t),d-W/a) if W/a<=d/2 else F(a-t)
            fb=min(F(b-t),d-W/b) if W/b<=d/2 else F(b-t)
            if attaches[0]:
                best=min(best,ra*fa**t*suffix(used|attaches[0]))
            if attaches[1]:
                best=min(best,rb*fb**t*suffix(used|attaches[1]))
            for u,k in cross[0]:
                best=min(best,ra*min(F(b-t),CA*F(b-1,b))**k*suffix(used|u))
            for u,k in cross[1]:
                best=min(best,rb*min(F(a-t),CB*F(a-1,a))**k*suffix(used|u))
            if attaches[0] and attaches[1]:
                fa2=fa if W/a<=d/3 else F(a-t)
                fb2=fb if W/b<=d/3 else F(b-t)
                best=min(best,sqrt_upper(ra*rb*(fa2*fb2)**(2*t))*suffix(used|attaches[0]|attaches[1]))
            choices+=1
        states+=suffix.cache_info().currsize
        total+=best
    return total,states,choices

if __name__=='__main__':
    for n,Z in [(13,F(5682,1000)),(14,F(6165,1000)),(15,F(6600,1000)),(16,F(7094,1000))]:
        J=Z.numerator//Z.denominator;h=2*J+2*(Z-J)**2
        target=F(fall(n,8),128)
        print('n=',n,'Z=',Z,'h=',h,'target=',target,flush=True)
        for a in range(-(-Z.numerator//Z.denominator),n-(-(-Z.numerator//Z.denominator))+1):
            S,states,choices=group_bound(n,a,Z)
            print('  a=',a,'upper=',float(S),'ceil=',-(-S.numerator//S.denominator),'states=',states,'anchors=',choices,flush=True)
            print('  exact:',S,flush=True)
            assert S<target

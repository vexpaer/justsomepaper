#!/usr/bin/env python3
"""Directed rational certificates for all six boundary faces."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

O=("420","411","330","321","222")
N=(6,3,3,6,1)
A=tuple(tuple(F(x.count(str(i)),3) for i in range(5)) for x in O)
pairs=list(product((0,3),(1,2,4)))

def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,x):return (a[0]*x,a[1]*x) if x>=0 else (a[1]*x,a[0]*x)
def sig(xs):
    s=(F(0),F(0))
    for a in xs:s=add(s,a)
    return s

def ln_between_1_and_2(x):
    assert 1<=x<=2
    y=(x-1)/(x+1)
    l=2*sum((y**(2*j+1)/F(2*j+1) for j in range(19)),F(0))
    return l,l+2*y**39/(39*(1-y*y))

L2=ln_between_1_and_2(F(2))

@lru_cache(None)
def lg(x):
    if x<1:return scale(lg(1/x),F(-1))
    k=0
    while x>=2:k+=1;x/=2
    l,u=ln_between_1_and_2(x)
    return k+l/L2[1],k+u/L2[0]

l3=lg(F(3))
GG=(scale(lg(F(15)),F(2)),scale(add(scale(l3,F(12)),(F(4),F(4))),F(1,5)),
    scale(lg(F(20)),F(2)),scale(add(scale(l3,F(13)),(F(6),F(6))),F(1,5)),
    scale(add(scale(l3,F(12)),(F(8),F(8))),F(1,5)))

def mean(q,z=range(5)):
    return tuple(sum(q[j]*A[i][v] for j,i in enumerate(z)) for v in range(5))
def cross(v,b):
    return sig(scale(lg(bb),-vv) for vv,bb in zip(v,b) if vv)

def product_q(w):
    x=[N[i]*w[int(k[0])]*w[int(k[1])]*w[int(k[2])] for i,k in enumerate(O)]
    return tuple(z/sum(x) for z in x)

w0=tuple(map(F,("12","3",".843","1","1")))
w1=tuple(map(F,("49","5.6",".786","1","1")))
T=(F(0),F(1,12),F(1,8))
B=(
 ((35897,54612,9491),(35897,54612,9491),(33333,33334,33333),
  (60920,34034,5046),(60920,34034,5046),(43844,28078,28078)),
 ((45007,43885,11108),(33994,56677,9329),(30716,40977,28307),
  (64876,34976,148),(72537,27463,0),(46679,22737,30584)),
 ((49456,38844,11700),(33051,57704,9245),(29323,44835,25842),
  (64228,35772,0),(75219,24781,0),(47847,20340,31813)),
 )
done=0
for jj,w in enumerate((w0,w1)):
 q=product_q(w); m=mean(q)
 for e in (jj,jj+1):
  t=T[e]; low=add(cross(m,m),scale(sig(scale(g,z) for g,z in zip(GG,q)),t))[0]
  ups=[]
  for removed,b in zip(pairs,B[e]):
   assert sum(b)==100000
   z=[i for i in range(5) if i not in removed]
   ref=mean([F(x,100000) for x in b],z)
   assert all(all(not a or bb>0 for a,bb in zip(A[i],ref)) for i in z)
   ups += [add(cross(A[i],ref),scale(GG[i],t))[1] for i in z]
   done+=3
  gap=low-max(ups)
  assert gap>F(1,2000),float(gap)
  print("interval",jj,"endpoint",str(t),"certified gap >",gap.numerator*10**8//gap.denominator,"e-8")
assert done==72

# Fixed point in r=q1/q0, s=q2/q0 for the exposed high-exponent face.
# All stated bounds and signs use the same directed rational logarithm.
def sub(x,y):return add(x,scale(y,-1))
def r_test(r,s,t):
    return sub(sub(scale(lg(2*r),2),lg(1+s)),scale(sub(GG[1],GG[0]),3*t))
def s_test(s,r,t):
    return sub(sub(scale(lg(2*s),2),lg(1+r)),scale(sub(GG[2],GG[0]),3*t))

assert sub(GG[2],GG[0])[0]>0
assert add(sub(GG[1],GG[0]),scale(sub(GG[2],GG[0]),F(1,2)))[1]<0
assert add(sub(GG[4],GG[0]),scale(sub(GG[2],GG[0]),F(1,2)))[1]<0
assert sub(add(GG[4],add(GG[1],GG[2])),add(GG[0],scale(GG[3],2)))[0]>0

for t,rl,rh,sl,sh,sign in (
  ("0.166123","0.37180482","0.37180485","0.67589892","0.67589895",1),
  ("0.166124","0.37180361","0.37180364","0.67589920","0.67589924",-1),
):
    t,rl,rh,sl,sh=map(F,(t,rl,rh,sl,sh))
    assert r_test(rl,sl,t)[1]<0<r_test(rh,sh,t)[0]
    assert s_test(sl,rl,t)[1]<0<s_test(sh,rh,t)[0]
    b=scale(sub(GG[4],GG[0]),t)
    dl=add(scale(lg((1+rl)*(1+sl)),F(1,3)),b)[0]
    dh=add(scale(lg((1+rh)*(1+sh)),F(1,3)),b)[1]
    assert (dl>0 if sign>0 else dh<0)
    print("threshold sign at", t, "fenced in", float(dl), float(dh))

# Exact penalized transition d_3=0, and other-face exclusion before it.
c3=sub(GG[3],scale(add(GG[1],GG[2]),F(1,2)))
assert add(c3,scale(sub(GG[2],GG[0]),F(1,4)))[1]<0
t_lo,t_hi,t_end=map(F,("0.155099","0.155100","0.166124"))
for t,rl,rh,sl,sh,sign in (
    (t_lo,".38538233",".38538238",".67280379",".67280385",1),
    (t_hi,".38538107",".38538112",".67280407",".67280413",-1),
):
    rl,rh,sl,sh=map(F,(rl,rh,sl,sh))
    assert r_test(rl,sl,t)[1]<0<r_test(rh,sh,t)[0]
    assert s_test(sl,rl,t)[1]<0<s_test(sh,rh,t)[0]
    low=add(scale(lg((1+rl)*(1+sl)),F(1,6)),scale(c3,t))[0]
    high=add(scale(lg((1+rh)*(1+sh)),F(1,6)),scale(c3,t))[1]
    assert (low>0 if sign>0 else high<0)
    print('penalized threshold sign at',str(t),float(low),float(high))
    if t==t_lo:
        assert add(scale(lg((1+rh)*(1+sh)),F(1,3)),scale(sub(GG[4],GG[0]),t))[1] < lg(F(26,25))[0]
rl,rh,sl,sh=map(F,(".370",".389",".665",".683"))
assert r_test(rl,sl,t_end)[1]<0<r_test(rh,sh,t_lo)[0]
assert s_test(sl,rl,t_lo)[1]<0<s_test(sh,rh,t_end)[0]
assert rl/(1+rl+sh)>F(9,50)
assert sl/(1+rh+sl)>F(3,10)
assert F(1,25)/(24*F(2,25)*F(1,5))<F(2,9)

face=(0,1,2)
qface=tuple(F(x,1000) for x in (486,187,327))
bface=mean(qface,face)
for t in (F(1,8),t_hi):
    flo=add(cross(bface,bface),scale(sig(scale(GG[i],q) for i,q in zip(face,qface)),t))[0]
    for (i,j),counts in zip(pairs,B[-1]):
        if (i,j)==(3,4):continue
        z=tuple(k for k in range(5) if k not in (i,j))
        ref=mean([F(a,100000) for a in counts],z)
        upp=max(add(cross(A[k],ref),scale(GG[k],t))[1] for k in z)
        assert flo-upp>F(1,8)
        print('non-transition face',str(t),(i,j),'gap >',float(flo-upp))

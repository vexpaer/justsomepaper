from fractions import Fraction as F
from itertools import product
BETA=F(434515,388476); GAMMA=F(3672157,648000); TARGET=F(320001,10000)
TS=[F(x,20) for x in (20,21,22,23,24,25,26,28,30,32,35,40,50,60,80)]
D=1048576
stack=[([0]*4,[5*D]*4)]
nodes=empty=trivial=shift=0
def ss(x): return sum(t*t for t in x)
while stack:
 l,h=stack.pop();nodes+=1
 for j in reversed(range(1,4)):l[j-1]=max(l[j-1],l[j])
 for j in range(1,4):h[j]=min(h[j],h[j-1])
 for j,cap in enumerate((5,8,9,12)):
  sl=sum(l[:j+1])
  for i in range(j+1):h[i]=min(h[i],cap*D-sl+l[i])
 if any(a>b for a,b in zip(l,h)) or ss(l)>36*D*D:
  empty+=1;continue
 a_lo=F(ss(l),D*D);a_hi=min(F(36),F(ss(h),D*D))
 # Only use the parity inequality for a valid lower bound on q.
 ql,qh=0,2*D
 while ql<qh:
  mid=(ql+qh+1)//2
  if 856*D*D+32*D*mid+18*mid*mid<=25*ss(l):ql=mid
  else:qh=mid-1
 q=max(F(ql,D),F(sum(l),D)-9,F(0))
 if a_hi-GAMMA*q*q<=TARGET:trivial+=1;continue
 ll=[F(t,D) for t in l];hh=[F(t,D) for t in h]
 mid=[(a+b)/2 for a,b in zip(ll,hh)]
 # Independent exact list of vertices of rectangle intersected with x1+x2<=8.
 V={(x,y) for x in (ll[0],hh[0]) for y in (ll[1],hh[1]) if x+y<=8}
 V.update((x,8-x) for x in (ll[0],hh[0]) if ll[1]<=8-x<=hh[1])
 V.update((8-y,y) for y in (ll[1],hh[1]) if ll[0]<=8-y<=hh[0])
 assert V
 for t in TS:
  y=[t*x for x in mid]
  mags=sorted(abs(y[0]+sum(s*b for s,b in zip(sgn,y[1:]))) for sgn in product([-1,1],repeat=3))
  G=(ss(mags[:3])+ss(max(F(0),v-8) for v in mags[3:]))/8
  def f(i,x):return (1+BETA)*x*x-2*BETA*x*y[i]
  upper=max(f(0,x)+f(1,z) for x,z in V)+sum(max(f(i,ll[i]),f(i,hh[i])) for i in (2,3))+BETA*(ss(y)-G)-GAMMA*q*q
  if upper<=TARGET:shift+=1;break
 else:
  i=max(range(4),key=lambda j:(h[j]-l[j],-j))
  m=(l[i]+h[i])//2
  if m==l[i]:raise AssertionError('unresolved box')
  lh=h.copy();lh[i]=m;rl=l.copy();rl[i]=m
  stack.append((rl,h.copy()));stack.append((l.copy(),lh))
assert nodes==2*(trivial+shift+empty)-1
print(f'PASS target={TARGET}, nodes={nodes}, trivial={trivial}, shift={shift}, empty={empty}')

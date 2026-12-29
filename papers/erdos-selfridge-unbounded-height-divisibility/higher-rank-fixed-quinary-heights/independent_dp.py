from fractions import Fraction as F
from itertools import product
from math import lcm
import json
def f(x):return F(int(x['num']),int(x['den']))
D=json.load(open('certificates_r27.json'))
cnt=0
for th in D['theorems']:
 for m in th['masks']:
  h=m['h3']; m0=f(m['m0']); mb=[m0,1-m0]; lb=[m['l0'],m['l1']]; u=[[mb[b]]+[min(mb[b],mb[b]*F(3**(h-1-j),lb[b])) for j in range(1,h)]+[F(0)] for b in range(2)]
  a=m['v5_exact']; r=[F(4,3),F(4,3) if not m['theta'] else F(20,11)]
  thrs=[[r[b]/5**e for e in range(1,a+1)] for b in range(2)]
  points=sorted({F(0),F(1),*thrs[0],*thrs[1]}); qp={}
  for lo,hi in zip(points,points[1:]):
   k=tuple(1+sum(x>=hi for x in thrs[b]) for b in range(2))
   qp[k]=qp.get(k,F(0))+hi-lo
  ell=[[u[b][j-1]-u[b][j] for j in range(1,h+1)] for b in range(2)]; L=lcm(*(x.denominator for row in ell for x in row)); ell=[[int(x*L) for x in row] for row in ell]
  avec=list(product(range(2),repeat=h)); AP=[[sum(x==0 for x in a[:j]) for j in range(1,h+1)] for a in avec]
  dist={1:F(1)}; mean=F(1)
  for st in m['stages']:
   p=st['p']; c=f(st['c']); sig=F(1,p-1); cs=c*sig; cc=1-c; den=lcm(cs.denominator,cc.denominator); csi=int(cs*den); ci=int(cc*den)
   tail=mean-sum(k*v for k,v in dist.items())
   assert tail==f(st['tail_mean_U'])
   assert cs*(h+1)*sum(v*max(k) for k,v in qp.items())*tail==f(st['tail_bound'])
   joint=[(U*k[0],U*k[1],q*v) for U,v in dist.items() for k,q in qp.items()]
   PD=lcm(*(v.denominator for _,_,v in joint)); joint=[(u0,u1,int(v*PD)) for u0,u1,v in joint]
   best=0
   for A in AP:
    accum=0
    for v0,v1,w in joint:
     vmin=min(v0,v1); dp=[0]
     for j in range(1,h+1):
      a0=A[j-1]; dp2=[]
      for j0 in range(j+1):
       L0=ell[0][j-1]*max(0,ci+csi*(v0+(v0-vmin)*j+a0+(vmin-1)*j0))
       L1=ell[1][j-1]*max(0,ci+csi*(v1+(v1-vmin)*j+j-a0+(vmin-1)*(j-j0)))
       dp2.append(L0+L1+max(dp[j0] if j0<len(dp) else -1,dp[j0-1] if j0>0 else -1))
      dp=dp2
     accum+=w*max(dp)
    best=max(best,accum)
   assert F(best,L*den*PD)==f(st['stage_loss']), (th['code'],m['tree'],p)
   cnt+=1
   nd={}
   trans=[(1,1-c/p)]+[(1+e,c*F(p-1,p**(e+1))) for e in range(1,6)]
   for k,w in dist.items():
    for v,q in trans:nd[k*v]=nd.get(k*v,F(0))+w*q
   dist=dict(sorted(nd.items(),key=lambda kv:kv[0]*kv[1],reverse=True)[:35]);mean*=1+cs
 print(th['code'], cnt, 'stage matches',flush=True)
print('PASS',cnt)

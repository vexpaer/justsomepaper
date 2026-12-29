from fractions import Fraction as F
from itertools import product
from math import lcm
import json
def f(x):return F(int(x['num']),int(x['den']))
D=json.load(open('certificates_r28.json'))
cnt=masks=0
for th in D['theorems']:
 print(th['id'],flush=True)
 h=th['v3_exact']; a=th['K5']; mode=th['v5_mode']
 # independently reconstruct tree splits and both masks
 Lh=(3**h+1)//2
 expect={(2*3**(h-2)-sum(3**(h-3-j) for j,b in enumerate(bits) if b==0),
          3**(h-1)-sum(3**(h-3-j) for j,b in enumerate(bits) if b==1),bs)
         for bits in product(range(2),repeat=h-2) for bs in range(2)}
 assert {(m['l0'],m['l1'],m['b_star']) for m in th['masks']}==expect
 for m in th['masks']:
  m0=f(m['m0']); mb=[m0,1-m0]; lb=[m['l0'],m['l1']]; bs=m['b_star'];theta=f(m['theta'])
  assert m0==(F(lb[0],Lh) if not theta else F(15*lb[0],15*lb[0]+11*lb[1]))
  r=[F(4,3),F(4,3) if not theta else F(20,11)]
  u=[[mb[b]]+[min(mb[b],mb[b]*F(3**(h-1-j),lb[b])) for j in range(1,h)]+[F(0)] for b in range(2)]
  assert [[f(x) for x in l] for l in m['u_b']]==[row[:-1] for row in u]
  sums=[r[b]*(F(1,4) if mode=='ge2' else sum(F(1,5**e) for e in range(1,a+1))) for b in range(2)]
  loss=(1-theta)*F(4,15)*mb[bs]+max((sums[b]-r[b]/5)*mb[b] for b in range(2))
  loss+=sum(max(sums[b]*u[b][j] for b in range(2)) for j in range(1,h))
  assert loss==f(m['loss_35'])
  thrs=[[r[b]/5**e for e in range(1,a+1)] for b in range(2)]
  points=sorted({F(0),F(1),*thrs[0],*thrs[1]}); qp={}
  for lo,hi in zip(points,points[1:]):
   k=tuple(1+sum(x>=hi for x in thrs[b]) for b in range(2))
   qp[k]=qp.get(k,F(0))+hi-lo
  tail5=F(0) if mode=='finite' else (h+1)*max(r[b]/(4*5**a) for b in range(2))
  ell=[[u[b][j-1]-u[b][j] for j in range(1,h+1)] for b in range(2)]; L=lcm(*(x.denominator for row in ell for x in row)); ell=[[int(x*L) for x in row] for row in ell]
  avec=list(product(range(2),repeat=h)); AP=[[sum(x==0 for x in v[:j]) for j in range(1,h+1)] for v in avec]
  dist={1:F(1)}; mean=F(1)
  for st in m['stages']:
   p=st['p']; c=f(st['c']); height=st['a_height']; sig=F(1,p-1) if height is None else sum(F(1,p**e) for e in range(1,height+1))
   cs=c*sig; cc=1-c; den=lcm(cs.denominator,cc.denominator); csi=int(cs*den); ci=int(cc*den)
   tail=mean-sum(k*v for k,v in dist.items())
   assert tail==f(st['tail_mean_U'])
   assert cs*(h+1)*sum(v*max(k) for k,v in qp.items())*tail==f(st['tail_bound'])
   assert cs*mean*tail5==f(st['tail5_bound'])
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
   assert F(best,L*den*PD)==f(st['stage_loss']), (th['id'],m['tree_label'],p)
   loss+=F(best,L*den*PD)+f(st['tail_bound'])+f(st['tail5_bound'])
   cnt+=1
   nd={}
   if height is None:trans=[(1,1-c/p)]+[(1+e,c*F(p-1,p**(e+1))) for e in range(1,6)]
   else:trans=[(1,1-c/p)]+[(1+e,c*F(p-1,p**(e+1))) for e in range(1,height)]+[(1+height,c*F(1,p**height))]
   for k,w in dist.items():
    for v,q in trans:nd[k*v]=nd.get(k*v,F(0))+w*q
   dist=dict(sorted(nd.items(),key=lambda kv:kv[0]*kv[1],reverse=True)[:35]);mean*=1+cs
  assert loss==f(m['total_loss'])<1
  masks+=1
 print(th['id'], masks,cnt,'stage matches',flush=True)
print('PASS masks',masks,'stages',cnt)

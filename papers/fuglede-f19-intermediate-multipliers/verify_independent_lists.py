from verify_k8_to_k12_f19 import load_all_profiles
from verify_sec8_p19 import compute_pencil_stats
P=19;profiles=load_all_profiles();count=0;checks=0
def lists(weights,H,exact,need):
 def f(i,s,a,c):
  if s==H:
   if c>=need:yield tuple(a)
   return
  if len(a)==P:return
  for t in range(i,len(weights)):
   w=weights[t]
   if w+s>H:break
   yield from f(t,s+w,a+[w],c+(w in exact))
 yield from f(0,0,[],0)
for k in range(8,13):
 H=k*(19-k)//2
 for d in range(k+2,18):
  rho=18-d;by=[]
  if rho<1 or any(i not in profiles[k] for i in range(1,rho+1)):continue
  for j in range(1,rho+1):
   E=set(w for w in profiles[k][j] if 0<w<H);W=sorted(set(w for t in range(1,j+1) for w in profiles[k][t] if 0<w<H))
   L=list(lists(W,H,E,j+2));count+=len(L);by.append(L)
  a=compute_pencil_stats(P,k,d,profiles[k])
  if not by[-1]:assert a is None;continue
  ll=by[-1];alll=[x for y in by for x in y];union=sorted(set(w for t in range(1,rho+1) for w in profiles[k][t] if 0<w<H))
  vals=dict(ao=min(map(len,ll)),bo=max(map(len,ll)),Vo=max(sum(x*x for x in l) for l in ll),a=min(map(len,alll)),b=max(map(len,alll)),V=max(sum(x*x for x in l) for l in alll),m_min=min(union),m_max=max(union))
  assert vals==a,(k,d,vals,a);checks+=len(vals)
print('independent explicit lists',count,'statistic equalities',checks)

"""Independent exact cyclotomic algebra & pinned census coverage, R411–413."""
import json,sys,ast,itertools
from pathlib import Path
N=0
def ck(t):
 global N
 if not t:raise AssertionError(N)
 N+=1
def diff_eq(a,b):return len(set(x-y for x,y in zip(a,b)))==1
def cnt(p,terms):
 a=[0]*p
 for s,c in terms:a[s%p]+=c
 return a
def mult_phase(p,x,y):return ((x[1]*y[0]-x[0]*y[1])*pow(2,-1,p))%p
for p in [5,11,17,23,29]:
 inv6=pow(6,-1,p)
 Q=lambda a,b:inv6*(a*a+a*b+b*b)%p
 S=[[] for _ in range(p)]
 for a,b in itertools.product(range(p),repeat=2):S[Q(a,b)].append((a,b))
 ck(len(S[0])==1 and all(len(t)==p+1 for t in S[1:]))
 for s in range(p):
  g=S[s][0]
  for t in range(p):
   # p*U A_t coefficient at D_g, using convolution directly.
   a=cnt(p,[(Q(g[0]-u,g[1]-v)+mult_phase(p,(g[0]-u,g[1]-v),(u,v)),-1) for u,v in S[t]])
   b=cnt(p,[(((k-3)*pow(k+1,-1,p)*s-k*t),1) for k in range(p-1)]+([(t,-p)] if s==0 else []))
   ck(diff_eq(a,b))
 # Weyl covariance F(a,b)=(b,-a-b) for U as defined.
 for a,b in itertools.product(range(p),repeat=2):
  g=(a,b);F=(b,(-a-b)%p)
  for x,y in [(0,0),(1,0),(0,1),(a,b),(2,3)]:
   l=(Q(x-a,y-b)+mult_phase(p,(x-a,y-b),g))%p
   r=(Q(x-F[0],y-F[1])+mult_phase(p,F,(x-F[0],y-F[1])))%p
   ck(l==r)
for p in [7,13,19,31,37,43]:
 for lam in range(2,p):
  if (lam*lam+lam+1)%p:continue
  mu=(lam+1)*pow(2*(lam-1),-1,p)%p
  t=pow(2,-1,p);ck((12*mu*mu+1)%p==0)
  S=[[(0,0)],[(a,0) for a in range(1,p)],[(0,b) for b in range(1,p)]]+[[(a,r*pow(a,-1,p)%p) for a in range(1,p)] for r in range(1,p)]
  for i in range(p+2):
   c,d=S[i][0]
   for j in range(p+2):
    a=cnt(p,[(-mu*(c-x)*(d-y)+mult_phase(p,(c-x,d-y),(x,y)),1) for x,y in S[j]])
    if j==0:b=cnt(p,[(-mu*(i-2) if i>=3 else 0,1)])
    elif i==0:b=cnt(p,[(-mu*(j-2) if j>=3 else 0,p-1)])
    elif i==j and i<=2:b=cnt(p,[(0,p-1)])
    elif i<=2 or j<=2:
     b=cnt(p,[(-mu*(max(i,j)-2) if max(i,j)>=3 else 0,-1)])
    else:
     s,r=i-2,j-2
     b=cnt(p,[(-mu*(s+r)+(mu+t)*s*z+(mu-t)*r*pow(z,-1,p),1) for z in range(1,p)])
    ck(diff_eq(a,b))
# Recover all 21 and 10 cases from actual verifier source literal AST.
def constant_from(src,name):
 for n in ast.walk(ast.parse(Path(src).read_text())):
  if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets):
   return ast.literal_eval(n.value)
 raise ValueError(name)
a=constant_from('verify_round411.py','CLEARED_21')
b=constant_from('verify_round412.py','CASES')
old=json.load(open('baseline31.json'))
A={(x[0],x[1]) for x in a};B={(x[0],x[1]) for x in b};O={(x[0],x[1]) for x in old}
ck(len(A)==21 and len(B)==10 and A.isdisjoint(B) and A|B==O)
for m,x in O:
 ck(4<=m<=20000 and m%2==0 and x%2==1 and 3*m*m>x*x)
# All size>=3 subsets and the 65 named pairs contain a certified pair.
pr=[7,13,19,31,37,43,61,67,73,79,97,103]
pairs=set(itertools.combinations(pr,2))-{(7,13)}
bad=[]
for k in range(13):
 for v in itertools.combinations(pr,k):
  if not any(e in pairs for e in itertools.combinations(v,2)):bad.append(v)
ck(len(bad)==14 and set(bad)=={(),(7,13)}|{(p,) for p in pr})
print('EXACT CHECKS:',N,'; R411+R412 31/31 pinned residuals; R413 certified base coverage 4082/4096')

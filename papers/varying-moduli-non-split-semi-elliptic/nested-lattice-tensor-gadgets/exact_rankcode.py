import itertools,subprocess
from fractions import Fraction
from collections import Counter

def reps(p,k,ternary=False):
 R=range(-1,2)if ternary else range(p)
 for v in itertools.product(R,repeat=k):
  if not any(v):continue
  first=next(x for x in v if x)
  if first>0 and first<=p//2:yield v

def matrix(p,k):
 W=list(reps(p,k,True));F=list(reps(p,k))
 M=[[sum(x*y for x,y in zip(u,v))%p for v in F]for u in W]
 M=[[x if x!=p-1 else -1 for x in row]for row in M]
 masks=[sum((1<<i)for i in range(len(W))if M[i][j]in (-1,0,1))for j in range(len(F))]
 return W,F,M,masks

def rank(A):
 A=[list(map(Fraction,row))for row in A];h=len(A);w=len(A[0])if h else 0;i=0
 for j in range(w):
  z=next((z for z in range(i,h)if A[z][j]),None)
  if z is None:continue
  A[i],A[z]=A[z],A[i];d=A[i][j]
  for z in range(i+1,h):
   if A[z][j]:
    m=A[z][j]/d
    for l in range(j+1,w):A[z][l]-=m*A[i][l]
    A[z][j]=0
  i+=1
  if i==h:break
 return i

def run(p,k,cut):
 W,F,M,masks=matrix(p,k)
 proc=subprocess.run(['./closure'],input=f'{len(W)} {cut} {len(masks)}\n'+' '.join(map(str,masks)),text=True,capture_output=True,check=True)
 best=0
 for s in map(int,proc.stdout.split()):
  I=[i for i in range(len(W))if s>>i&1];J=[j for j,m in enumerate(masks)if s&m==s]
  B=[[M[i][j]for j in J]for i in I]
  assert all(x in (-1,0,1)for row in B for x in row)
  best=max(best,rank(B))
 print('p',p,'k',k,'cut',cut,proc.stderr.strip(),'max candidate rank',best,flush=True)
 assert best<cut
# p=5 rank3 cannot have rational rank>=7; rank4 cannot have rational rank>=12.
run(5,3,7);run(5,4,12)

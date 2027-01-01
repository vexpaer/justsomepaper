from fractions import Fraction as F
from itertools import combinations
from math import comb
from subprocess import check_output,check_call
from pathlib import Path
import sys
P,K,N,r,H=19,6,114,13,39

def S(b):
 vals=[]
 for a in range(1,min(K,b)+1):
  c=min(a,b-a)
  if c:
   q,s=divmod(N-a,c)
   vals.append(F(a*(a-1)+q*c*(c-1)+s*(s-1),N))
 return max(vals)
def R(b,l,delta):
 s=S(b); B=l*(P-1)-F(r,P)*comb(l,2)
 c=F(r)*(F(P-l+1,P)-(b-l)*s/(P*s+r))
 assert c>0
 return B+F((b-l)*(P*P-K-r*l))*s/(P*s+r)-c*delta
assert S(7)==F(115,57) and S(8)==F(169,57)
assert max(R(7,l,F(0)) for l in range(8))<113
print('degree <=7 impossible, max R7',max(R(7,l,F(0)) for l in range(8)))

# Independent affine cap search: noncollinear sets have a normalized triangle.
base=((0,0),(1,0),(0,1))
def d(a,b):
 dx=(a[0]-b[0])%P
 return ((a[1]-b[1])*pow(dx,-1,P))%P if dx else P
def cap(q):
 best=3; nodes=0
 for add in combinations(range(1,P-1),q-3):
  D={0,P-1,P,*add}
  pts=[(x,y) for x in range(P) for y in range(P) if (x,y) not in base and all(d((x,y),b) in D for b in base)]
  def dfs(S,J):
   nonlocal best,nodes
   nodes+=1;best=max(best,len(S)+3)
   for i,pt in enumerate(J):
    dfs(S+[pt],[v for v in J[i+1:] if d(pt,v) in D])
  dfs([],pts)
 return best,nodes
for q,exp in [(3,3),(4,5)]:
 got=cap(q); assert got[0]==exp;print('cap',q,got)
def part(n,maxv,q):
 if n==0:yield ();return
 if q==0:return
 for x in range(1,min(n,maxv)+1):
  for y in part(n-x,x,q-1):yield (x,)+y
def bound(t):
 return 0 if t<=1 else 1 if t<=3 else (t+4)//2
parts=list(part(19,19,4))
minimum=min(sum(map(bound,x)) for x in parts)
assert minimum==10
print(len(parts),'partitions, minimum quotient directions',minimum)
minimum2=min(sum((a*x*x+b*x+c)%P for x in range(P)) for a in range(1,P) for b in range(P) for c in range(P))
assert minimum2==133>N
# all non-full profiles have degree >=3, giving >=5 unbalanced normals on any pencil without full normal.
mu=F(4*5*8*(P*P+P+1)-(1+(5+8-1)*(P+1))**2,4)
assert mu==F(2879,4)>8*(15-5)*(15-8)
print('d8 requires full normal, incidence minimum',mu)
# full/non-full dual polarity (d=8 or 9) and d8 against dY>=10
for b in (8,9):
 assert max(R(b,l,F(5)) for l in range(6,b+1))<113
mmax=max(H-(j+1)*(9-j) for j in range(3,9))
assert mmax==30
assert [l for l in range(9) if R(8,l,F(max(0,l-1)*(H-mmax),H))>=113]==list(range(5))
assert mu>4*(19-5)*(19-8)
print('(8,>=10) impossible')
# d8 with dY=8,9. Both sides' full-normal duality and respective f<=1.
# f<=1 at d8 established by degree8 grid; d>=9 by previous verified supplement.
cnt=0
for a in range(9):
 for l in range(a,9):
  for inj in range(l-a+1):
   non=l-a-inj
   delta=F(max(0,a-1)+non)
   incidence=a*(19-5)*(19-8)+inj*(14-5)*(14-8)+non*(15-5)*(15-8)
   assert R(8,l,delta)<113 or incidence<mu
   cnt+=1
print(cnt,'exact factor/deficit/incidence cases, no survivors')
check_output([sys.executable,'verify_cubic_all_weights.py'],text=True)
check_output([sys.executable,'verify_degree9_one_full_normal.py'],text=True)
check_call(['g++','-O3','-std=c++17','verify_degree8_two_full_normals.cpp','-o','grid'])
out=check_output(['./grid'],text=True)
assert 'total_valid_matrices=6' in out and 'max_balanced_slopes=0' in out
print(out)
print('PASS: universal 9 <= d_X,d_Y <=14 for k=6 (not k=6 exclusion)')

from itertools import product,combinations_with_replacement
p=19; h=pow(2,-1,p)
# Integer coefficient vectors modulo z^19-1; exact vanishing at a primitive 19th root
# iff all coefficients are equal (Phi_19=1+...+z^18).
zero=(0,)*p
def mon(e,n=1):
 a=[0]*p;a[e%p]=n;return tuple(a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,n):return tuple(n*x for x in a)
def shift(a,n):return tuple(a[(k-n)%p] for k in range(p))
def conj(a):return tuple(a[(-k)%p] for k in range(p))
def mul(a,b):
 r=[0]*p
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:r[(i+j)%p]+=x*y
 return tuple(r)
def sumv(seq):
 r=zero
 for v in seq:r=add(r,v)
 return r
def ztest(a):return len(set(a))==1
def eq(a,b):return ztest(add(a,scale(b,-1)))
def matmul(A,B):return [[sumv(mul(A[i][k],B[k][j]) for k in range(p)) for j in range(p)] for i in range(p)]
G=sumv(mon(x*x) for x in range(p))
U=[[scale(shift(G,h*x*x+x*y),-1) for y in range(p)] for x in range(p)]
U2=matmul(U,U);U3=matmul(U,U2)
assert all(eq(U3[i][j],mon(0,p**3 if i==j else 0)) for i,j in product(range(p),repeat=2))
assert eq(sumv(U[i][i] for i in range(p)),mon(0,p))
P=[[sumv((mon(0,p*p if i==j else 0),scale(U[i][j],p),U2[i][j])) for j in range(p)] for i in range(p)]
def rankmod(M,q=191):
 z=next(a for a in range(2,q) if pow(a,p,q)==1)
 A=[[sum(c*pow(z,k,q) for k,c in enumerate(a))%q for a in row] for row in M]
 m=len(A);n=len(A[0]);r=0;piv=[]
 for j in range(n):
  i=next((i for i in range(r,m) if A[i][j]),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r];inv=pow(A[r][j],-1,q);A[r]=[(x*inv)%q for x in A[r]]
  for i in range(r+1,m):
   a=A[i][j]
   if a:A[i]=[(x-a*y)%q for x,y in zip(A[i],A[r])]
  piv.append(j);r+=1
  if r==m:break
 return piv
blocks=[]
for sign in [1,-1]:
 S=[[add(P[i][j],scale(P[(-i)%p][j],sign)) for j in range(p)] for i in range(p)]
 dim=4 if sign==1 else 3
 assert eq(sumv(S[i][i] for i in range(p)),mon(0,dim*6*p*p))
 piv=rankmod(S);assert len(piv)==dim
 blocks.append([[S[i][j] for i in range(p)] for j in piv])
 print('parity',sign,'rank',dim,'independent columns',piv)
units=[(v,w) for block in blocks for v in block for w in block]
# Matrix unit is v w*, trace(v w* D)=w* D v. These span the complex block algebra.
# For parity-preserving rho the traces at u and -u coincide, so on Hermitian rho
# f_u=trace(rho D_u)^2, and homogeneous complex extension is valid.
unseen={(a,b) for a,b in product(range(p),repeat=2) if (a,b)!=(0,0)};reps=[]
while unseen:
 a,b=min(unseen);orb=set()
 for _ in range(3):
  orb|={(a%p,b%p),(-a%p,-b%p)};a,b=-b,a-b
 assert len(orb)==6
 reps.append(min(orb));unseen-=orb
assert len(reps)==60
c=[];traces=[]
for a,b in reps:
 q=(a*a-a*b+b*b)%p;c.append(add(mon(6*q),mon(-6*q,-1)))
 rows=[]
 for v,w in units:
  tr=sumv(shift(mul(conj(w[(y+a)%p]),v[y]),h*a*b+b*y) for y in range(p))
  rows.append(tr)
 traces.append(rows)
assert ztest(sumv(c))
n=0
for i,j in combinations_with_replacement(range(len(units)),2):
 s=sumv(mul(c[k],mul(t[i],t[j])) for k,t in enumerate(traces))
 assert ztest(s),(i,j,s)
 n+=1
print('exact parity syzygy:',n,'cyclotomic coefficient equalities; sum weights zero; root/cube/trace/rank exact')

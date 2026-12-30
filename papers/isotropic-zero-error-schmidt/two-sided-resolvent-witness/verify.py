from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import random
c1,c2,c3,c4,d=map(F,['2.021','2.183','2.398','4','4.653'])
c=(-d,c1,c2,c3,c4)
p=5*d/11
D=(p,c1,c2,c3,c4)
K=tuple(1/c1-1/x for x in D)
T=55/c1-121/d
lo=K[2]*(55-F(856,25)); lin=K[2]*F(32,25); quad=K[4]-K[2]*(1+F(18,25))
Smin=lo-lin**2/(4*quad)
C=55/c1-Smin
m=5*(121/C-d)/16
f=F(1869,2500)
g=sum(c[j]*comb(4,j)*f**(4-j)*(1-f)**j for j in range(5))
assert 0<quad and Smin==F(10737809213040,14142590685271)
assert C==F(374142194591960,14142590685271)
assert m==-F(185188490741243,7482843891839200) and g==-F(118256394478751,39062500000000000)
assert g/m>F(61,500)
assert T==F(22000,18189)
assert 19*K[2]+F(123,50)*(K[4]-K[2])>T
assert 19*K[2]+F(25,2)*(K[3]-K[2])>T
assert all(c[i]<c[i+1] for i in range(4))
assert c1-4*(c1+d)/16>0
n=10
def solve(A,b):
 a=[list(row)+[bb] for row,bb in zip(A,b)]
 for i in range(len(a)):
  assert a[i][i]
  t=a[i][i]
  a[i]=[x/t for x in a[i]]
  for j in range(len(a)):
   if j==i: continue
   t=a[j][i]
   a[j]=[x-t*y for x,y in zip(a[j],a[i])]
 return [row[-1] for row in a]
def walsh(x,y):return (-1)**((x&y).bit_count())
diag=[sum(D[t.bit_count()]*walsh(x,t) for t in range(16))/16 for x in range(16)]
diagE=[sum(walsh(x,t)/D[t.bit_count()] for t in range(16))/16 for x in range(16)]
# Diagonal supports: Pauli profile, exact trace minimizer and inverse-compression bound.
maxa=0; neg=0; profiles=set()
for s in combinations(range(16),5):
 A=[sum(sum(walsh(x,z) for x in s)**2 for z in range(16) if z.bit_count()==j) for j in range(5)]
 assert sum(A)==80 and A[0]==25; n+=2
 assert A[1]<=36;maxa=max(maxa,A[1]); n+=1
 profiles.add(tuple(A))
 S=sum(K[j]*A[j] for j in range(2,5))
 # only diagonal entries survive in the trace Riesz vector: conjugation by Z leaves P and D invariant
 alpha=sum(solve([[diag[x^y] for y in s] for x in s],[F(1)]*5))
 Ec=sum(diagE[x^y] for x in s for y in s)
 assert Ec==sum(F(A[j],16)/D[j] for j in range(5))
 assert alpha<=Ec and alpha>0; n+=3
 assert (S<T or 1/alpha>=(p+d)/16);n+=1
 assert 5*min(F(0),1/alpha-(p+d)/16)>=m;n+=1
 neg+=int(1/alpha<(p+d)/16)
assert maxa==36 and neg==0
print('4368 diagonal supports,',len(profiles),'profiles, A1 maximum',maxa,'negative compression witnesses',neg)
# Independent exact complex rational projector sample and non-Hermitian rank-five seeds.
# Gaussian rational represented directly by sympy, using sparse Pauli traces.
import sympy as sp
I=sp.I
def pauli_word(word):
 # W|i> = phase[i]|i xor flip>
 flip=0; ph=[]
 for j,w in enumerate(word):
  if w in (1,2):flip|=1<<j
 for x in range(16):
  v=sp.S.One
  for j,w in enumerate(word):
   b=(x>>j)&1
   if w==2:v*=I*(-1)**b
   if w==3:v*=(-1)**b
  ph.append(v)
 return flip,ph,sum(w!=0 for w in word)
words=[pauli_word(w) for w in product(range(4),repeat=4)]
def sections(M):
 A=[sp.S.Zero]*5
 for flip,ph,j in words:
  v=sp.expand(sum(ph[x]*M[x,x^flip] for x in range(16)))
  A[j]+=sp.expand(v*sp.conjugate(v))
 return A
def apply_E(M):
 out=sp.zeros(16)
 for flip,ph,j in words:
  v=sp.expand(sum(ph[x]*M[x,x^flip] for x in range(16)))/(16*sp.Rational(D[j].numerator,D[j].denominator))
  for x in range(16):out[x^flip,x]+=v*ph[x]
 return sp.simplify(out)
rng=random.Random(91399)
def unitary():
 U=sp.eye(16)
 for _ in range(6):
  x,y=rng.sample(range(16),2)
  a,b=sp.Rational(3,5),sp.Rational(4,5)*rng.choice([1,-1,I,-I])
  oldx,oldy=U[:,x],U[:,y]
  U[:,x]=a*oldx+b*oldy; U[:,y]=-sp.conjugate(b)*oldx+a*oldy
 return U
def frac(x):return F(int(x.p),int(x.q))
def norm(M):return sp.expand(sp.trace(M.conjugate().T*M))
for k in range(24):
 U=unitary(); V=unitary()
 P=sp.expand(U[:,:5]*U[:,:5].conjugate().T)
 assert sp.expand(P*P-P)==sp.zeros(16)
 A=[frac(x) for x in sections(P)]
 assert A[0]==25 and sum(A)==80 and A[1]<=36;n+=4
 # exact square form of the existing parity envelope
 rhs=A[1]-F(856,25)-F(18,25)*A[4]
 assert rhs<=0 or rhs**2<=F(32,25)**2*A[4];n+=1
 E=apply_E(P);y=sp.expand((sp.eye(16)-P)*E)
 leak=frac(norm(y));comm=sp.expand(P*E-E*P)
 assert frac(norm(comm))/2+frac(norm(sp.expand((sp.eye(16)-P)*E*(sp.eye(16)-P))))==leak;n+=1
 assert frac(sp.expand(sp.trace(P*E)))==sum(A[j]/(16*D[j]) for j in range(5));n+=1
 L=sp.expand(U[:,:5]*sp.diag(*[rng.randint(1,5) for _ in range(5)])*V[:,:5].conjugate().T)
 assert sp.expand(P*L-L)==sp.zeros(16);n+=1
 a=[frac(x) for x in sections(L)];Q=sum(c[j]*a[j] for j in range(5))/16
 N=frac(norm(L))
 assert sum(a)==16*N and Q>=m*N;n+=2
 S=sum(K[j]*A[j] for j in range(2,5))
 if S+16*c1*leak>=T:
  assert Q>=0;n+=1
print('24 complex rational projection/seed pairs, exact Pauli and leakage checks')
print('S_min =',Smin,'global lower =',m,'target mean =',g,'outside mass > 61/500')
print('PASS',n,'exact assertions')

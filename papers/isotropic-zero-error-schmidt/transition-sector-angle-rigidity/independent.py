from itertools import product
import sympy as S
from random import Random
R=Random(2531); Q=S.Rational; I=S.I
pa=[S.eye(2),S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
P={n:[(sum(x!=0 for x in a),S.kronecker_product(*(pa[i] for i in a))) for a in product(range(4),repeat=n)] for n in (3,4)}
J=S.kronecker_product(pa[2],pa[2],pa[2])
cnt=0
def ck(x):
 global cnt
 assert x
 cnt+=1
def clean(x):return S.expand(x)
def mag(x):return clean(x*S.conjugate(x))
def ip(u,v):return clean((u.H*v)[0])
def theta(u):return J*u.conjugate()
def ulist():
 U=S.eye(8)
 for _ in range(6):
  a,b=R.sample(range(8),2); c,s=R.choice([(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(4,5),I*Q(3,5))])
  T=S.eye(8);T[a,a]=T[b,b]=c;T[a,b]=s;T[b,a]=-S.conjugate(s);U=(U*T).applyfunc(S.expand)
 return [U[:,j] for j in range(8)]
def sl(B):
 s=[0]*4
 for j,p in P[3]:s[j]+=mag(S.trace(B*p))
 return list(map(clean,s))
def psi(P0):
 return clean(sum({1:100,3:-131,4:-514}[j]*mag(S.trace(P0*p)) for j,p in P[4] if j in (1,3,4)))
def join(u,v):return u.col_join(v)
Z=S.zeros(8,1);U0=Q(1988779,745)
for trial in range(8):
 U=ulist();V=[theta(u) for u in U] if trial%2 else ulist()
 pairs=[(U[a],V[a]) for a in range(2)]
 B_i=[(u*v.H).applyfunc(clean) for u,v in pairs]
 lam=[Q(9,25),Q(25,169)] if trial%3 else [Q(16,25),Q(16,25)]
 a=[S.sqrt(1-l) for l in lam];d=[S.sqrt(l) for l in lam];c=[x*y for x,y in zip(a,d)];b=[x*x for x in c]
 base=[join(U[2],Z),join(U[3],Z),join(Z,V[4])]
 def proj(vecs):return sum((v*v.H for v in vecs),S.zeros(16)).applyfunc(clean)
 Pr=proj(base+[join(a[i]*U[i],d[i]*V[i]) for i in range(2)])
 ck(Pr.trace()==5);ck((Pr*Pr-Pr).applyfunc(clean)==S.zeros(16))
 v=psi(Pr);avg=0
 for bits in product(range(2),repeat=2):
  pr=proj(base+[join(Z,V[i]) if bits[i] else join(U[i],Z) for i in range(2)])
  w=S.prod(lam[i] if bits[i] else 1-lam[i] for i in range(2));p=psi(pr);ck(p<=U0);avg+=w*p
 B=sum((c[i]*B_i[i] for i in range(2)),S.zeros(8)).applyfunc(clean)
 def f(B):
  s=sl(B);return 400*s[0]-524*s[2]-2056*s[3]
 def diag(R,S0):return S.diag(R,-S0)
 rhs=avg+f(B)-sum(b[i]*psi(diag(U[i]*U[i].H,V[i]*V[i].H)) for i in range(2))
 ck(clean(v-rhs)==0)
 O=sum(b[i]*mag(ip(U[i],V[i])) for i in range(2));T=sum(b[i]*mag(ip(U[i],theta(V[i]))) for i in range(2))
 ck(v<=U0+13220*sum(b)-14064*T)
 if B.trace()==0:ck(v<=U0+11372*sum(b)-12216*T)
 if trial%2:ck(T==sum(b));ck(v<=U0-844*sum(b))
 for i in range(2):
  l=sl(B_i[i]);o=mag(ip(U[i],V[i]));t=mag(ip(U[i],theta(V[i])))
  ck(l[2]==4*(1-t)-o);ck(l[1]<=3)
  for j in range(4):ck(l[j]>=0)
print("independent matrix assertions",cnt)
# Equal two-angle concrete witness, no dominance.
E=[S.eye(8)[:,j] for j in range(8)]
# computational basis label 001 = 1, 010=2, 011=3
V=[theta(E[0]),theta(E[1])]
Pex=proj([join(E[0]/S.sqrt(2),V[0]/S.sqrt(2)),join(E[1]/S.sqrt(2),V[1]/S.sqrt(2)),join(E[2],Z),join(E[3],Z),join(Z,E[1])])
ck(Pex.trace()==5);ck((Pex*Pex-Pex).applyfunc(clean)==S.zeros(16));ck(psi(Pex)<=U0-422)
print("including equal-angle example",cnt,"exact witness",psi(Pex))

"""Independent Fraction replay of the mixed triple certificates.

y=2/(b-1).  The first local dimension of the pencil is infinite;
the other two are b.  The physical argument takes this limit at
fixed b and then uses monotonicity in the largest/smallest dims.
No optimizer or symbolic pencil generator is used in this file.
"""
if not __debug__:
    raise RuntimeError("Run with assertion checking enabled (no -O).")
from fractions import Fraction as F
from math import comb,prod
from collections import defaultdict
from itertools import permutations, product
from functools import lru_cache
from pathlib import Path
import json
P=tuple(permutations(range(3)));I=P[0];B=P[1];A=P[2];C=(1,2,0)
index={g:j for j,g in enumerate(P)}
mul=lambda p,q:tuple(p[q[i]] for i in range(3))
inv=lambda u:tuple(u.index(j)for j in range(3))
cyc=lambda u:3 if u==I else 2 if inv(u)==u else 1
def orbit(h):
 out=[]
 for l,r in product((I,B),repeat=2):
  for e in (False,True):
   c=tuple(mul(l,mul(inv(q)if e else q,r))for q in h)
   out.extend((c,(c[0],c[2],c[1])))
 return min(out)
LAB=sorted({orbit(h)for h in product(P,repeat=3)})
assert len(LAB)==28
WW=[[]for _ in LAB]
for h in product(P,repeat=3):WW[LAB.index(orbit(h))].append(h)
def trace3(y,g):return (y+2)**cyc(g)*y**(3-cyc(g))
def ev(p,x):
 w=F(0)
 for a in reversed(p):w=w*x+F(a)
 return w
def kron(A0,B0):
 return [[v*w for v in row for w in row2]for row in A0 for row2 in B0]
def KAK(K,A):
 n=len(K);d=len(A)
 if not n:return []
 u=[[sum(K[a][r]*A[r][c]for r in range(d))for c in range(d)]for a in range(n)]
 return [[sum(u[a][c]*K[b][c]for c in range(d))for b in range(n)]for a in range(n)]
def local(y,lab,k,p):
 g=1+y
 if lab=='reg':
  if k<2:return [[g*(1 if k==0 or cyc(p)!=2 else -1)]]
  E=((2,0),(-1,1),(-1,-1))
  return [[g*sum(E[p[r]][i]*E[r][j]for r in range(3))for j in range(2)]for i in range(2)]
 assert lab in ('A','B','LA')
 if lab=='B':p=mul(A,mul(p,A))
 i=index[p]
 if k<2:return [[g*((-1)**(i*k))if i<=1 else 0]]
 if i<=1:return [[y,0],[0,(-1)**i * g*y]]
 u=(1,(-1)**(i//4));v=(1,(-1)**(i%2))
 return [[g*a*b for b in v]for a in u]
def objective(y):
 t=y+2;base=[]
 for orb0 in WW:
  v=F(0)
  for (a,b,c) in orb0:
   u=int(a==I);w=u-int(a==A)
   e,f=trace3(y,b),trace3(y,c)
   g=e-trace3(y,mul(A,b));h=f-trace3(y,mul(A,c))
   v+=4*u*e*f-t*w*g*h
  base.append(v)
 return base
def orth(y):
 return [sum(int(a==A)*trace3(y,mul(A,b))*trace3(y,mul(A,c))for a,b,c in o) for o in WW]
def comm():
 rows=[]
 for p in LAB:
  u=[0]*len(LAB)
  for s in P:
   u[LAB.index(orbit(tuple(mul(s,g)for g in p)))]+=1
   u[LAB.index(orbit(tuple(mul(g,s)for g in p))) ]-=1
  rows.append(u)
 return rows
@lru_cache(None)
def group_at(kind,sel,y):
 if kind.startswith('newton'):
  _,a,b=kind.split('-',2);probe=int(a);other=int(b);t=y+2;x=y;raw=[F(0)]*28
  assert probe in (1,2) and other in (-1,0,1,2) and other != probe and not sel
  for j,w in enumerate(WW):
   for h in w:
    for s in P:
     z=[mul(a,s)for a in h];a=z[probe]
     v=(t+x)*trace3(y,mul(a,B))-x*trace3(y,a)-t*trace3(y,mul(a,C))
     for k in range(3):
      if k==probe:continue
      T=lambda g:int(g==I)if k==0 else trace3(y,g)
      v*=sum(map(T,P))if k==other else T(z[k])
     raw[j]+=v
  return [[[t]]for t in raw]
 assert len(sel)==3 and all(k in (0,1,2) for k in sel)
 out=None
 for h in product(P,repeat=3):
  X=kron(kron(local(0,kind,sel[0],h[0]),local(y,kind,sel[1],h[1])),local(y,kind,sel[2],h[2]));d=len(X)
  if out is None:out=[[[F(0)]*d for _ in range(d)]for _ in LAB]
  # Real symmetric Gram matrices only see the symmetric part.
  X=[[(X[i][j]+X[j][i])*F(1,2)for j in range(d)]for i in range(d)]
  row=LAB.index(orbit(h));coeff={row:1}
  if kind=='LA':
   coeff={row:-2}
   for g in P:
    v=LAB.index(orbit(tuple(mul(g,p)for p in h)));coeff[v]=coeff.get(v,0)+3
  for r,c in coeff.items():
   if not c:continue
   for i in range(d):
    for j in range(d):out[r][i][j]+=c*X[i][j]
 return out
def span_check(rows,B):
 C=[list(map(F,r))for r in rows]
 pivot={}
 for a in C:
  for j,v in pivot.items():
   w=a[j]
   if w:a=[z-w*u for z,u in zip(a,v)]
  j=next((i for i,x in enumerate(a)if x),None)
  if j is not None:pivot[j]=[x/a[j]for x in a]
 for a in B:
  a=list(a)
  for j,v in pivot.items():
   w=a[j]
   if w:a=[z-w*u for z,u in zip(a,v)]
  if any(a):return False
 return True
def bern(lo,u,v):
 assert 0<=v<=u
 return comb(u,v)*lo**v*(1-lo)**(u-v)
def convolution(a, b):
    out = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

def quotient(dividend, divisor):
    """Exact polynomial division, ascending coefficients."""
    r = list(map(F, dividend))
    d = list(map(F, divisor))
    assert d and d[-1]
    q = [F(0)] * (len(r)-len(d)+1)
    for i in reversed(range(len(q))):
        q[i] = r[i+len(d)-1]/d[-1]
        for j,x in enumerate(d):
            r[i+j] -= q[i]*x
    assert not any(r)
    return q

def main():
    data = json.loads(Path(__file__).with_name('mixed-three-certificate.json').read_text())
    m, G, E = data['degree'], data['groups'], data['equalities']
    assert type(m) is int and m == 4
    terms = defaultdict(list)
    for kind, j, v, k, a in data['terms']:
        assert kind in ('den','gram','eq') and type(k) is int and 0 <= k <= m
        a = F(a)
        if kind != 'eq':
            assert a > 0
        if kind != 'gram':
            assert not v
        if kind == 'gram':
            assert 0 <= j < len(G) and v
            assert all(type(i) is int and 0 <= i < len(G[j]['K']) for i,_ in v)
            v = [(i,F(x)) for i,x in v]
        if kind == 'eq':
            assert 0 <= j < len(E)
        terms[kind].append((j,v,k,a))
    denominator = [sum(a for _,_,j,a in terms['den'] if j==i) for i in range(m+1)]
    assert all(a == F(1,5) for a in denominator)
    assert all(len(row)==28 for row in E) and len(E)==6
    for row in E[:-1]:
        assert all(len(z)==1 for z in row)
        assert span_check(comm(), [[F(z[0]) for z in row]])
    last = E[-1]
    orth_deg = 6+max(len(z)-1 for z in last)
    for n in range(orth_deg+1):
        y = F(n, max(1,orth_deg))
        p, q = orth(y), [ev(w,y) for w in last]
        k = next(i for i,x in enumerate(p) if x)
        assert all(p[k]*b == q[k]*a for a,b in zip(p,q,strict=True))
    # The actual orthogonality row is never zero on [0,1]: its
    # orbit containing (A,A,A) has a positive trace summand.
    D = convolution((1,2,1),(4,4,1))
    deg = 6+len(D)-1
    payloads = {}
    for j,g in enumerate(G):
        kind, select, K = g['typ'], tuple(g['sf']), g['K']
        assert K and K[0] and all(len(row)==len(K[0]) for row in K)
        divisor = list(map(F,g['div']))
        assert divisor[0]>0 and min(divisor)>=0
        q = quotient(D,divisor)
        kd = max(len(a)-1 for row in K for a in row)
        basedeg = 7 if kind.startswith('newton') else 4
        deg = max(deg,m+basedeg+2*kd+len(q)-1)
        payloads[j] = kind,select,K,q
    deg = max(deg,m+len(D)-1+max(len(z)-1 for row in E for z in row))
    for n in range(deg+1):
        y = F(n,deg)
        w = [bern(y,m,k) for k in range(m+1)]
        v = [x*ev(D,y)/5 for x in objective(y)]
        acc = [F(0)]*28
        for j,vector,k,a in terms['gram']:
            typ,s,K,q = payloads[j]
            dim = len(K[0])
            coeff = [F(0)]*dim
            for i,x in vector:
                for h,p in enumerate(K[i]):
                    coeff[h] += x*ev(p,y)
            blocks = group_at(typ,s,y)
            assert len(blocks)==28
            t = a*w[k]*ev(q,y)
            for i,A in enumerate(blocks):
                assert len(A)==dim and all(len(row)==dim for row in A)
                acc[i] += t*sum(coeff[h]*A[h][l]*coeff[l] for h,l in product(range(dim), repeat=2))
        for j,_,k,a in terms['eq']:
            t=a*w[k]*ev(D,y)
            acc=[z+t*ev(p,y) for z,p in zip(acc,E[j],strict=True)]
        assert acc==v,(n,y)
    print(f'Exact mixed triple identity verified at {deg+1} rational nodes for a polynomial of degree <= {deg}; {len(terms["gram"])} positive Bernstein rays.')
if __name__ == '__main__':
    main()

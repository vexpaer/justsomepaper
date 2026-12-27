"""Exact finite graph-signing certificates. Python standard library only."""
from itertools import product
from math import isqrt, comb
from pathlib import Path
import json

def make(p,q,mode):
 i=next(i for i in range(1,q) if i*i%q==q-1)
 r=next(i for i in range(1,q) if i*i%q==p%q)
 rr=pow(r,-1,q)
 def mul(A,B):
  a,b,c,d=A;e,f,g,h=B
  return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
 def canon(A):
  B=tuple((-x)%q for x in A)
  return (A,1) if A<B else (B,-1)
 V=sorted({canon((a,b,c,d))[0] for a,b,c,d in product(range(q),repeat=4) if (a*d-b*c)%q==1})
 idx={v:j for j,v in enumerate(V)}
 mat=[]
 for a,b,c,d in product(range(-isqrt(p),isqrt(p)+1),repeat=4):
  if a*a+b*b+c*c+d*d!=p or a%2!=1 or any(x%2 for x in (b,c,d)):continue
  if (mode=='mod4' and a%4!=1) or (mode=='pos' and a<0):continue
  mat.append(tuple(rr*x%q for x in (a+i*b,c+i*d,-c+i*d,a-i*b)))
 assert len(mat)==p+1
 edges=[]
 for v in V:
  row=[]
  for g in mat:
   w,s=canon(mul(v,g));row.append((idx[w],s))
  assert len({j for j,s in row})==p+1 and idx[v] not in {j for j,s in row}
  edges.append(row)
 assert all((j,s) in edges[k] for j,row in enumerate(edges) for k,s in row)
 return edges,idx[canon((1,0,0,1))[0]]


def action(E,v):
    return [sum(s*v[k] for k,s in row) for row in E]

def squared(E,v):
    return action(E,action(E,v))

def basis(E,j):
    v=[0]*len(E);v[j]=1
    return v

def shifted_coeffs(C,t):
    d=len(C)-1
    return [sum(C[i]*comb(d-i,j)*t**(d-i-j) for i in range(d-j+1))
            for j in range(d+1)]

certs=json.loads(Path(__file__).with_name('certificates.json').read_text())
for pair,c in certs.items():
    p,q=map(int,pair.split(','))
    E,j=make(p,q,'mod4')
    assert len(E)==q*(q*q-1)//2
    C,t=c['poly'],c['threshold']
    assert C[0]==1 and t<4*p and all(a>0 for a in shifted_coeffs(C,t))
    # Horner evaluation P(S^2)e. Left translation of odd functions hence
    # of every coordinate line gives P(S^2)=0 on the entire signed space.
    v=basis(E,j)
    for a in C[1:]:
        v=squared(E,v);v[j]+=a
    assert not any(v)
    print(f'({p},{q}): {len(E)} vertices, degree {len(C)-1}: signed norm^2 < {t} < {4*p} PASS')
for p,q,k in [(13,17,5),(13,29,12)]:
    E,j=make(p,q,'pos')
    v=basis(E,j)
    for _ in range(k):v=squared(E,v)
    w=action(E,v)
    num=sum(x*x for x in w);den=sum(x*x for x in v)
    assert den>0 and num>4*p*den
    print(f'({p},{q}): positive-scalar signing Rayleigh witness k={k}, numerator={num}, denominator={den}: > {4*p} PASS')
print('All finite certificates passed (integer arithmetic only).')

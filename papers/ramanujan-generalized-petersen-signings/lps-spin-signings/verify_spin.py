#!/usr/bin/env python3
"""Exact integer checks only: quaternion words, signed trace and cusp CRT cancellation.
Finite data audit the identities, not Deligne's theorem.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt,lcm
from functools import lru_cache

I=(1,0,0,0)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def norm(x): return sum(a*a for a in x)
def mod(x,q): return tuple(a%q for a in x)
def gens(p):
    m=isqrt(p); s=[]
    for x in product(range(-m,m+1),repeat=4):
        if x[0]%4==1 and all(a%2==0 for a in x[1:]) and norm(x)==p: s.append(x)
    assert len(s)==p+1 and {conj(x) for x in s}==set(s)
    return s

def count_primitive(p,q,k):
    # Independent enumeration of integer scalar residues, imag triples 2q multiples.
    N=p**k; m=isqrt(N); v=2*q
    two=Counter(a*a+b*b for a in range(-m//v,m//v+1) for b in range(-m//v,m//v+1)
                if (a*a+b*b)*v*v<=N)
    def three(t):
        return sum(two[t-d*d] for d in range(-isqrt(t),isqrt(t)+1))
    def total(N,c):
        m=isqrt(N); ans=0
        for a in range(-m,m+1):
            if a%4!=1 or a%q!=c or (N-a*a)%(v*v): continue
            ans+=three((N-a*a)//(v*v))
        return ans
    r=next(a for a in range(1,q) if a*a%q==p%q)
    c=pow(r,k,q)
    plus=total(N,c); minus=total(N,-c%q)
    if k>=2:
        c2=pow(r,k-2,q)
        plus-=total(p**(k-2),c2)
        minus-=total(p**(k-2),-c2%q)
    return plus,minus

def check_walk(p,q,K):
    S=gens(p); r=next(a for a in range(1,q) if a*a%q==p%q); ri=pow(r,-1,q)
    G=[tuple(ri*a%q for a in s) for s in S]; negI=(q-1,0,0,0)
    assert all(norm(g)%q==1 for g in G)
    assert len(set(G))==len({min(g,mod(tuple(-a for a in g),q)) for g in G})==p+1
    assert {mod(conj(g),q) for g in G}==set(G) and not(set(G)&{I,negI})
    # Enumerate full connected group and precompute transitions by BFS.
    idx={I:0}; st=[I]; adj=[]
    for x in st:
        row=[]
        for g in G:
            y=mod(mul(x,g),q)
            if y not in idx: idx[y]=len(st); st.append(y)
            row.append(idx[y])
        adj.append(row)
    assert len(st)==q*(q*q-1) and negI in idx
    assert all(i in adj[j] for i,row in enumerate(adj) for j in row)
    # Recurrence for all nonbacktracking walk counts on the full group.
    prev=[0]*len(st); prev[0]=1; cur=prev
    for k in range(1,K+1):
        nxt=[0]*len(st)
        for i,row in enumerate(adj):
            a=cur[i]
            if a:
                for j in row: nxt[j]+=a
        if k>=2:
            fac=p+1 if k==2 else p
            nxt=[a-fac*b for a,b in zip(nxt,prev)]
        assert min(nxt)>=0 and sum(nxt)==(p+1)*p**(k-1)
        a,b=nxt[0],nxt[idx[negI]]
        assert (a,b)==count_primitive(p,q,k),(p,q,k,(a,b),count_primitive(p,q,k))
        print(p,q,k,a,b,'difference',a-b)
        prev,cur=cur,nxt
    return len(st)*(p+1)*K

def check_cusp(q):
    # Histograms of the exact exponent a² mod k agree under CRT lift.
    z=0
    for k in range(1,101):
        m=lcm(k,4*q)
        for c in range(1,q):
            a=Counter(i*i%k for i in range(m) if i%4==1 and i%q==c)
            b=Counter(i*i%k for i in range(m) if i%4==1 and i%q==(-c)%q)
            assert a==b,(q,k,c); z+=1
    return z
cases=[(5,11,8),(5,19,8),(5,29,7),(5,31,7),(13,17,6),(13,23,6),(17,13,6),(17,19,6)]
steps=sum(check_walk(*x) for x in cases)
cusp=sum(check_cusp(q) for q in {x[1] for x in cases})
print(f'PASS: {sum(x[2] for x in cases)} exact norm/word pairs; {steps} directed transition-round checks; {cusp} exact cusp exponent histograms.')

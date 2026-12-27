from math import comb,factorial
from fractions import Fraction
from collections import defaultdict
from random import Random
from itertools import combinations
def row(s):
    w=0;a=[]
    for v in s:
        if v=="1":w+=1;a.append(0)
        else:
            for j in range(1,w+1):a[j-1]=(w+1-j)*a[j-1]+w*comb(w,j)
    return a
def direct(w,j,Z):
    # coefficient of the rational run-sum generating function, column by column.
    acc=[0]*(Z+1)
    for s in range(j,w+1):
        b=s*comb(s,j)
        p=[0]+[b*comb(s+z-2,s-1) for z in range(1,Z+1)]
        for a in range(s+1-j,w+2-j):
            for z in range(1,Z+1):p[z]+=a*p[z-1]
        for z in range(Z+1):acc[z]+=p[z]
    return acc
def recurrence(W,Z):
    R={}
    for w in range(1,W+1):
      for j in range(1,w+1):
        v=[0]*(Z+1)
        for z in range(1,Z+1):
            v[z]=(R[w-1,j][z] if j<w else 0)+(w+1-j)*v[z-1]+w*comb(w,j)*comb(z+w-2,w-1)
        R[w,j]=v
    return R
def den(w,j):
    d=[1]
    for a in [1]*(w+1 if j==w else w)+list(range(2,w+2-j)):
        r=[0]*(len(d)+1)
        for i,t in enumerate(d):r[i]+=t;r[i+1]-=a*t
        d=r
    return d
def evalpoly(a,t):
    v=Fraction(0)
    for u in reversed(a):v=v*t+u
    return v
W,Z=20,80;R=recurrence(W,Z);checks=0;poles=0
for (w,j),v in R.items():
    assert direct(w,j,Z)==v;checks+=len(v)
    d=den(w,j)
    num=[sum(d[i]*v[z-i] for i in range(min(z,len(d)-1)+1)) for z in range(Z+1)]
    assert all(x==0 for x in num[len(d):])
    assert evalpoly(num,Fraction(1))!=0
    poles+=1
    for a in range(2,w+2-j):
      assert evalpoly(num,Fraction(1,a))!=0
      poles+=1
    if j==w:
      assert v==[w*comb(z+w-1,w) for z in range(Z+1)]
    else:
      a=w+1-j
      limit=a**(w-1)*sum((Fraction(s*comb(s,j),(a-1)**s*factorial(w-s)) for s in range(j,w+1)),Fraction(0))
      # Evaluate residue using fully cleared exact numerator/other denominator.
      other=[1]
      for q in [1]*w+list(range(2,a)):
        x=[0]*(len(other)+1)
        for i,y in enumerate(other):x[i]+=y;x[i+1]-=q*y
        other=x
      assert evalpoly(num,Fraction(1,a))/evalpoly(other,Fraction(1,a))==limit
print('rational coefficients',checks,'noncancelled poles',poles)
agg=defaultdict(lambda:None);count=0
for n in range(1,1<<15):
    s=bin(n)[2:];w=s.count("1");z=len(s)-w;a=row(s);key=w,z
    if agg[key] is None:agg[key]=[0]*w
    agg[key]=[x+y for x,y in zip(agg[key],a)];count+=1
    assert row("1"+"0"*z+"1"*(w-1))[0]==z
    assert all(x<=y for x,y in zip(row("1"+"0"*z+"1"*(w-1)),a))
    assert all(x<=y for x,y in zip(a,row("1"*w+"0"*z)))
for (w,z),a in agg.items():assert a==[R[w,j][z] for j in range(1,w+1)]
print('binary words',count,'aggregate rows',len(agg))
rng=Random(20261227);swaps=0
for _ in range(2000):
    s="1"+''.join(rng.choice("01") for _ in range(rng.randrange(2,150)))
    poss=[i for i in range(len(s)-1) if s[i:i+2]=="01"]
    if not poss:continue
    i=rng.choice(poss);t=s[:i]+"10"+s[i+2:];a,b=row(s),row(t)
    assert all(x<=y for x,y in zip(a,b)) and a[0]<b[0]
    swaps+=1
print('adjacent swaps',swaps,'ALL EXACT CHECKS PASSED')

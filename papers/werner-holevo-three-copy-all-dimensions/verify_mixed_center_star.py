from fractions import Fraction as Q
from itertools import product
from math import prod
nchecks=0
for L in range(2,7):
 for ds in product(range(2,6),repeat=L):
  q=[1-Q(1,d) for d in ds];G=prod(q);n=L+1
  spec=[(G-prod(-x if e else Q(1,d) for x,d,e in zip(q,ds,u,strict=True)))/2**n for u in product((0,1),repeat=L)]
  assert min(spec)>=0
  target=G* (2 if L%2 else 1+Q(1,min(ds)-1))/2**n
  assert max(spec)==target
  d=sorted(ds)+[prod(ds)]
  p=1
  if n%2:p=Q(1,2);d=d[1:]
  for k in range(0,len(d),2):p*=Q(d[k]-1,2*d[k])
  assert target<p
  nchecks+=1
print('exact mixed-center star spectral comparisons',nchecks)
# Independent exact reduction of the original tensor in a product basis.
from itertools import combinations
from collections import defaultdict
def original(ds,extra):
    L=len(ds);r=prod(ds);dims=(r+extra,*ds);n=len(dims)
    states=[(i,*a) for i,a in enumerate(product(*(range(d) for d in ds)))]
    ls=tuple(product(*(range(d) for d in dims)))
    M=[[0]*len(ls) for _ in ls]
    for m in range(n+1):
        for A in combinations(range(n),m):
            B=[j for j in range(n) if j not in A]; data=defaultdict(list)
            for a in states:data[tuple(a[j] for j in B)].append(tuple(a[j]for j in A))
            E=defaultdict(int)
            for u in data.values():
                for i,j in product(u,repeat=2):E[i,j]+=1
            U=[tuple(a[j]for j in A)for a in ls];V=[tuple(a[j]for j in B)for a in ls]
            for i,j in product(range(len(ls)),repeat=2):
                if V[i]==V[j]:M[i][j]+=(-1)**m*E[U[i],U[j]]
    return r,ls,M
nexplicit=0
for ds,extra in [((2,2),0),((2,3),1),((2,2,2),1),((2,2,3),0)]:
    r,ls,M=original(ds,extra)
    order=list(product(*(range(d)for d in ds)));Gnum=prod(d-1 for d in ds)
    for i,j in product(range(len(ls)),repeat=2):
        a,b=ls[i],ls[j]
        z=Gnum*int(i==j)
        if a[0]<r and b[0]<r:
            A,B=order[a[0]],order[b[0]]
            z-=prod(int(x==y and c==f)-int(x==c and y==f)
                    for x,y,c,f in zip(A,B,a[1:],b[1:],strict=True))
        assert M[i][j]==z,(ds,extra,a,b,M[i][j],z)
        nexplicit+=1
print('explicit signed marginal entries of mixed-center contraction',nexplicit)
def match(ds):
    if not ds: return [Q(1)]
    return [Q(min(ds[0],ds[j])-1,2*min(ds[0],ds[j]))*v
            for j in range(1,len(ds)) for v in match(ds[1:j]+ds[j+1:])]
for n0 in range(2,8):
    for d0 in __import__('itertools').combinations_with_replacement(range(2,6),n0):
        vals=match(d0) if n0%2==0 else [v/2 for j in range(n0) for v in match(d0[:j]+d0[j+1:])]
        off=n0%2
        assert max(vals)==Q(1,2)**off*prod(Q(d0[i]-1,2*d0[i]) for i in range(off,n0,2))
print('mixed pairing prescription: all sorted tuples of size 2 through 7 with dimensions 2 through 5')

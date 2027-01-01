import itertools
D={}
for l in open('def26.txt'):
 s=l.split();n=int(s[1][2:]);R=int(s[2][2:]);r=int(s[3][5:]);fs=list(map(int,s[5:]))
 if R!=26:continue
 c=min(tuple(sorted(sum(1<<p[i] for i in range(n) if m>>i&1) for m in fs)) for p in itertools.permutations(range(n)))
 D.setdefault(c,[n,0,r])[1]+=1
for fs,(n,k,r) in D.items():
 facets=[m for m in fs if not any(m!=h and m&h==m for h in fs)]
 if n==5:
  assert r==24 and sum(m.bit_count()==2 for m in fs)==10
  continue
 assert r==25
 found=False
 for m in facets:
  F=set(fs)-{m}
  for A in range(1,1<<(n-1)):
   B=((1<<n)-1)^A;L={x&A for x in F};R={x&B for x in F}
   if len(L)==len(R)==5 and {x|y for x in L for y in R}==F:found=True
 if not found:
  assert n==6 and sum(m.bit_count()==2 for m in fs)==15
  triangles=[m for m in fs if m.bit_count()==3]
  assert len(triangles)==4 and __import__('functools').reduce(int.__and__,triangles).bit_count()==2
 print(n,k,r,'join-extension' if found else 'K6-double-anchor',facets)
print('R26 types',len(D),'presentations',sum(v[1] for v in D.values()),'PASS')

from pathlib import Path
# Greedy independent: no use of wave phase recurrence in generation.
m=3; nmax=1_000_000
a=[]; banned=set()
x=1
while len(a)<nmax:
    if x not in banned:
        a.append(x)
        if len(a)>=m:banned.add(sum(a[-m:]))
    x+=1
d=[(4*n-1)//3-a[n-1] for n in range(1,nmax+1)]
assert all(x in (0,1) for x in d)
for k in range(2,8):
    r=9**(k-2)
    Eprev=(15*r+9)//8 if k>2 else 3
    S=(7*9*r+1)//8
    A=(r-1)//4; B=r; C=3*A
    w=[1,0,0]*A+[1,1,0]*B+[1,0,0]*C+[1]
    if S-1>nmax:break
    assert d[Eprev:S-1]==w
    assert len(w)==6*r-2 and sum(w)==3*r
    print(f'k={k}, gap [{Eprev+1},{S-1}], A={A}, B={B}, C={C}, length={len(w)}, ones={sum(w)} PASS')

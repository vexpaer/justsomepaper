"""Independent finite replay for the A386970 period and nonuniformity claim.
Usage: python verify_a386970_data.py path/to/b386970.txt
The unbounded result is in the archived Lean theorem, not this replay.
"""
from pathlib import Path
from sys import argv
from itertools import product

def bfile(path):
    return {int(a[0]):int(a[1]) for row in Path(path).read_text().splitlines()
            if len(a:=row.split())>=2 and not row.startswith('#')}

def sparse_period(m,cap,opposite=False,initial_black=False,limit=None):
    x=y=d=0; changed=set(); mx=0
    for t in range(1,cap+1):
        cell=(x,y); black=(cell in changed)^initial_black
        d=(d+(1 if black==opposite else -1))%4
        if cell in changed: changed.remove(cell)
        else: changed.add(cell)
        if d==0:y=(y-1)%3
        elif d==1:x=(x+1)%m
        elif d==2:y=(y+1)%3
        else:x=(x-1)%m
        mx=max(mx,len(changed))
        if limit is not None and t<cap:
            assert 0<len(changed)<3*m and len(changed)<=limit,(m,t,changed)
        if not changed and x==y==d==0:return t,mx
    return None,mx

def bit_period(m,cap):
    # Independent representation and rotation: direction is a vector.
    x=y=0; dx,dy=0,-1; mask=0
    for t in range(1,cap+1):
        i=3*x+y; old=(mask>>i)&1
        dx,dy=(dy,-dx) if old else (-dy,dx)
        mask^=1<<i
        x=(x+dx)%m;y=(y+dy)%3
        if (x,y,dx,dy,mask)==(0,0,0,-1,0):return t
    return None

if __name__=='__main__':
    data=bfile(argv[1]);checked=0
    for m,p in sorted(data.items()):
        if p<=2_000_000:
            assert bit_period(m,p)==p,(m,p)
            assert sparse_period(m,p)[0]==p
            checked+=1
    print(f'{checked} published b-file periods up to 2 million steps: two independent implementations PASS')
    ncases=steps=mx=0
    for n in range(2,181):
        m=3*n+1;expected=96*n+16
        if m in data:assert data[m]==expected
        for opposite,black in product([False,True],repeat=2):
            p,b=sparse_period(m,expected,opposite,black,11)
            assert p==expected,(m,opposite,black,p)
            mx=max(mx,b);ncases+=1;steps+=p
        assert bit_period(m,expected)==expected
        steps+=expected
    print(f'{ncases} sparse cases plus 179 independent bitset cases; {steps} steps; max changed cells {mx}; exact first return and absence of intermediate uniform states PASS')

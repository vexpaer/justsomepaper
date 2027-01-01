# All arithmetic in the finite reduction is integer and all loops explicit.
L=[0]*74
for m in range(2,len(L)):
    L[m]=max(L[m-b]+L[b]+b for b in range(1,m//2+1))
def Q(k,r):
    if k==2:
        if r<8:return 0
        if r in (8,9):return r-7
        d=(r-2)//2
        return 2**d-2*d-2
    assert k in (5,6,7)
    d=r//k-1
    return 0 if d<(5 if k==5 else 6) else 2**d-k*(d+1)
def D(k,m):
    if m<=0:return 0
    return next(r for r in range(m+1) if r+Q(k,r)>=m)
def ceil_log(n):return (n-1).bit_length()
def G(k,m,v):
    if k==1:return v+1
    u=m-v-1
    assert u>=0
    tail=0 if u==0 else (ceil_log(u)+1 if k==2 else D(k-1,u))
    return max(D(k,m),min(m,v+1+tail))
cases=[[],[]]
for typ in (0,1):
    for s in range(1,8):
        m=65+s-typ;target=57+s
        for t in range(max(s+1,17-typ),m//2+1):
            a=m-t
            if a>=56 or a+8>=target:continue
            for v in range(8,1+(L[a]+L[t]+t)//t):
                if v>m-1:continue
                if t>v and 2*(v+1)+D(6,m-2*(v+1))>=target:continue
                if v+1+D(7,m-v-1)>=target:continue
                for b in range(ceil_log(t),min(v,t)):
                    h=v-1-b
                    if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
                    rank=max(min(a,G(8-l,a,v-1)+l)+min(t,G(l,t,b)+8-l) for l in (1,2))
                    if rank<target:cases[typ].append((m,t,v,b,a,target,rank))
assert cases==[[(72,23,8,6,49,64,63)],[(71,16,8,4,55,64,63),(71,22,8,6,49,64,63),(71,23,8,6,48,64,63)]],cases
print('Residual cases:',cases)
for u in range(8,16):
    a=55-u
    if u<=11:
        assert min(a,49)+min(7,u)>=51
    else:
        assert min(a,min(a,42)+1)+min(u,7+ceil_log(u))>=51
print('55-face low-degree cases passed')
# Entropy caps for the finite core enumeration, with integer powers:
assert 72**72 < 2**(2*7*32)
assert 55**55 < 2**(2*7*24)
for d in range(7,1007):
    assert 2**(d-1)>=8*(d+1)
    for s in range(8):
        r=8*(d+1)+s
        assert r + (2**d-8*(d+1)) == 2**d+s
print('8000 plateau identities passed')

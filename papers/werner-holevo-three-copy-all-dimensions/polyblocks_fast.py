"""Exact orbit compression using multivariate polynomial coefficients.

Each local test matrix is inserted into a formal sum over six permutations.
The coefficient of a count multi-index is already summed over all site
permutations. Integer keys encode counts in radix n+1 without carry.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod

P = tuple(permutations(range(3)))
I, B, A = P[:3]
IX = {p: j for j, p in enumerate(P)}
@lru_cache(None)
def mul(p, q):
    return tuple(p[q[i]] for i in range(3))
@lru_cache(None)
def inv(p):
    return tuple(p.index(i) for i in range(3))
def cyc(p):
    return 3 if p == I else 2 if p == inv(p) else 1
@lru_cache(None)
def _orbit_actions(full):
    G=P if full else (I,B)
    out=set()
    for b,l,r in product((False,True),G,G):
        t=tuple(IX[mul(l,mul(inv(v) if b else v,r))] for v in P)
        out.add(tuple(t.index(j) for j in range(6)))
    return tuple(sorted(out))

@lru_cache(None)
def _orbit_counts(c,full):
    # Lexical order of sorted fixed-length words reverses that of counts.
    d=max(tuple(c[j] for j in t) for t in _orbit_actions(full))
    return tuple(j for j,k in enumerate(d) for _ in range(k))

def orbit(p,full=False):
    c=[0]*6
    for j in p:c[j]+=1
    return _orbit_counts(tuple(c),full)

@lru_cache(None)
def index(n, full=False):
    u = tuple((n+1)**j for j in range(6))
    hist = tuple(combinations_with_replacement(range(6), n))
    tags = {sum(u[j] for j in p): orbit(p, full) for p in hist}
    labels = tuple(sorted(set(tags.values())))
    tid = {x: i for i, x in enumerate(labels)}
    runs = {k: tid[v] for k, v in tags.items()}
    return u, hist, labels, runs

def concat(a, b):
    out = {}
    for u, v in a.items():
        for x, y in b.items():
            z = u + x
            out[z] = out.get(z, 0) + v*y
    return {z:c for z,c in out.items() if c}

def times(a, v):
    return {k:v*x for k,x in a.items() if v*x}

def plus(a, b):
    out = dict(a)
    for k,v in b.items():
        out[k] = out.get(k,0)+v
    return {k:c for k,c in out.items() if c}

def probes(n, numerator, denominator, full=False):
    """Return orbit sums with all local test matrices multiplied by g=1+y."""
    keys, _, labels, runs = index(n, full)
    y0 = numerator-denominator
    y = y0*denominator
    gy = numerator*y0
    g = numerator*denominator
    E = ((2,0),(-1,1),(-1,-1))
    r0 = tuple(g for p in P)
    r1 = tuple(g*(-1)**(3-cyc(p)) for p in P)
    r2 = tuple(tuple(tuple(g*sum(E[p[k]][i]*E[k][j] for k in range(3))
                           for j in range(2)) for i in range(2)) for p in P)
    a0 = (g,g,0,0,0,0)
    a1 = (g,-g,0,0,0,0)
    a, b = (1,1),(1,-1)
    outer = lambda v,w:tuple(tuple(g*i*j for j in w) for i in v)
    a2 = (((y,0),(0,gy)),((y,0),(0,-gy)),
          outer(a,a),outer(a,b),outer(b,a),outer(b,b))
    reorder = tuple(IX[mul(A,mul(p,A))] for p in P)
    tab = {'reg':(r0,r1,r2),'A':(a0,a1,a2),
           'B':tuple(tuple(x[j] for j in reorder) for x in (a0,a1,a2))}
    pol = lambda terms:{k:x for k,x in zip(keys,terms) if x}

    @lru_cache(None)
    def scalars(lab,c0,c1):
        m = {0:1}
        for j,c in enumerate((c0,c1)):
            f = pol(tab[lab][j])
            for _ in range(c):m=concat(m,f)
        return m

    @lru_cache(None)
    def w(lab,k,r):
        mat = tab[lab][2]
        q = {(i,j):pol([p[i][j] for p in mat]) for i,j in product(range(2),repeat=2)}
        H=times(plus(concat(q[0,0],q[1,1]),times(concat(q[0,1],q[1,0]),-1)),2)
        det={0:1}
        for _ in range(r):det=concat(det,H)
        m=k-2*r
        @lru_cache(None)
        def power(i,j,c):
            return {0:1} if c==0 else concat(power(i,j,c-1),q[i,j])
        R=[]
        for i in range(m+1):
            row=[]
            for j in range(m+1):
                zz={}
                for a in range(max(0,i+j-m),min(i,j)+1):
                    exps=(m-i-j+a,j-a,i-a,a)
                    coeff=factorial(m)//prod(factorial(t) for t in exps)
                    u={0:1}
                    for (x,y0),b0 in zip(product(range(2),repeat=2),exps):
                        u=concat(u,power(x,y0,b0))
                    zz=plus(zz,times(u,coeff))
                row.append(concat(det,zz))
            R.append(row)
        return R

    def obtain(lab,sel,r):
        m=scalars(lab,sel.count(0),sel.count(1))
        ns=w(lab,sel.count(2),r)
        D=len(ns)
        C=[[[0]*D for _ in range(D)] for _ in labels]
        for i,j in product(range(D),repeat=2):
            for k,v in concat(m,ns[i][j]).items():
                C[runs[k]][i][j]+=v
        return C
    return obtain

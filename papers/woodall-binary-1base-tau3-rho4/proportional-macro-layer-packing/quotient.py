"""Exact constructive macro-balanced quotient examples; parallel edges distinct."""
from itertools import product
from math import gcd
from collections import Counter
from source2 import exact_min_dicut,is_dijoin

def run(s, left, sizes, layers, expected, exhaustive=True):
    nmac=len(sizes); offsets=[]; n=0
    for a in sizes:
        assert s%a==0
        offsets.append(n);n+=s//a
    d=[0]*nmac
    for u,v,h in sum(layers,[]):
        assert u<left<=v
        d[u]+=1;d[v]+=1
    g=len(layers); r=min(sizes)
    assert all(all(Counter(x for u,v,h in layer for x in (u,v))[i]*g==d[i] for i in range(nmac)) for layer in layers)
    arcs=[]; colors=[[] for _ in range(g*r)]
    checks=0
    for j,layer in enumerate(layers):
      for u,v,h in layer:
        # vertices g mod index, i.e. cosets of the cyclic subgroup of order a
        A=s//sizes[u];B=s//sizes[v]
        c=gcd(A,B); a=A//c;b=B//c; multiplicity=s//(A*B//c)
        incidence={}
        for x in range(s):
            i=x%A; k=(x+h)%B
            assert (k-h-i)%c==0; checks+=1
            edge=(offsets[u]+i,offsets[v]+k,len(arcs))
            arcs.append(edge); incidence.setdefault((i,k),[]).append(edge)
        for (i,k),copies in incidence.items():
            assert len(copies)==multiplicity;checks+=1
            for t,e in enumerate(copies):
                color=t*min(a,b)+(i//c+(k-h)%B//c)%min(a,b)
                assert color<min(sizes[u],sizes[v]);checks+=1
                if color<r: colors[j*r+color].append(e)
    assert len({e[2] for C in colors for e in C})==sum(map(len,colors));checks+=1
    for C in colors: assert is_dijoin(n,arcs,C);checks+=1
    if exhaustive: assert exact_min_dicut(n,arcs)==expected;checks+=1
    assert len(colors)==expected
    print("group",s,"macro degrees",d,"orders",sizes,"colors",len(colors),"checks",checks)
    return checks

# k-regular four blocks, all cyclic label components permit full r-coloring.
# mixed abelian subgroup orders 3 and 4, quotient gcd only k.
cases=0
for p in range(6):
 cases+=run(12,2,[3,4,4,3], [[(0,2,p),(1,3,p+1)],[(0,3,p+2),(1,2,p+3)]],6)
# nonregular K_{2,4}: left macro degree 4, right macro degree 2;
# right order 3, left order 4, hence delta=6 but gcd total degrees=2.
for p in range(6):
 layers=[[(0,2,p),(0,3,p+1),(1,4,p+2),(1,5,p+3)],[(1,2,p+1),(1,3,p+2),(0,4,p+3),(0,5,p+4)]]
 cases+=run(12,2,[4,4,3,3,3,3],layers,6)
print("ALL quotient assertions",cases)

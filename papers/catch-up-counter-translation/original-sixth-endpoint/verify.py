"""Independent exact symbolic certificate checker; Python 3 stdlib only."""
import json, hashlib, pathlib, random
P = pathlib.Path(__file__).with_name("certificate.json")
data = json.loads(P.read_text())
rows = data["nodes"]
J,K,M,N0 = (data[k] for k in ("J","K","Lmax","minN"))
assert (J,K,M,N0)==(5,13,12,26)
assert N0>K+M
def bits(mask):
    return {i for i in range(mask.bit_length()) if mask>>i & 1}
nodes={}
for H,L,r,i,C in rows:
    assert all(isinstance(x,int) for x in (H,L,r,i,*C))
    assert H>=0 and L>=0
    assert bits(H)<=set(range(K+1)) and bits(L)<=set(range(2,M+1))
    assert 0<=r<=i<=K and i not in bits(H)
    assert len(C)==len(set(C)) and set(C)<=set(range(2,M+1))-bits(L)
    assert sum(C)==i-r
    key=(H,L,r)
    assert key not in nodes
    nodes[key]=(i,C)
root=(1<<J,0,J+1)
def children(t):
    H,L,r=t
    i,C=nodes[t]
    return [(H|(1<<i)|(1<<j),L|sum(1<<c for c in C),j)
            for j in range(i) if j not in bits(H)]
seen=set()
edges=leaves=0
def visit(t):
    global edges,leaves
    assert t in nodes
    if t in seen:return
    seen.add(t)
    cs=children(t)
    edges+=len(cs)
    leaves+=not cs
    for u in cs:
        assert u[0].bit_count()==t[0].bit_count()+2
        visit(u)
visit(root)
assert seen==set(nodes)
print("PASS exact symbolic nodes, edges, leaves:",len(nodes),edges,leaves)
# Independent numerical instantiations are supplemental, not the proof.
rng=random.Random(1005)
tests=list(range(N0,101))+[1000,10**12]+[rng.randrange(N0,10**15) for _ in range(100)]
checks=0
for n in tests:
    for (H,L,r),(i,C) in nodes.items():
        high={n-j for j in bits(H)}
        low=bits(L)
        A={n-i,*C}
        assert high.isdisjoint(low) and A.isdisjoint(high|low)
        assert min(A)>=2 and max(A)<=n and len(A)==len(C)+1
        assert sum(A)==n-r and n-i==max(A)
        forced={w for w in range(max(A)+1,n+1) if w not in high|low}
        assert forced=={n-u[2] for u in children((H,L,r))}
        for u in children((H,L,r)):
            assert {n-j for j in bits(u[0])}|bits(u[1]) == high|low|A|{n-u[2]}
        checks+=1
print("PASS independent instantiated node checks:",checks)
print("certificate SHA256:",hashlib.sha256(P.read_bytes()).hexdigest())

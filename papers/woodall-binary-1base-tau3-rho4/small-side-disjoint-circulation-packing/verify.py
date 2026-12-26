#!/usr/bin/env python3
"""Independent exact template and sign-certificate verification (Python standard library)."""
from itertools import combinations, product
from collections import defaultdict
import json
def component_types(p,q):
    # Every degree <=2 bipartite graph is a union of paths and even cycles.
    out=[(1,0,()),(0,1,())]
    for a in range(1,p+1):
        for b in range(1,q+1):
            if abs(a-b)>1:continue
            seq=[(0 if a>=b else 1)^ (i%2) for i in range(a+b)]
            v=[0,0];nodes=[]
            for s in seq:
                nodes.append((s,v[s]));v[s]+=1
            assert v==[a,b]
            E=tuple((u[1],z[1]) if u[0]==0 else (z[1],u[1]) for u,z in zip(nodes,nodes[1:]))
            out.append((a,b,E))
            if a==b and a>=2:out.append((a,b,E+((nodes[0][1],nodes[-1][1]),)))
    return out

def graphs(p,q):
    C=component_types(p,q)
    def rec(a,b,k,E):
        if a==p and b==q:yield frozenset(E);return
        for i in range(k,len(C)):
            x,y,F=C[i]
            if a+x<=p and b+y<=q:
                yield from rec(a+x,b+y,i,E+tuple((u+a,v+b) for u,v in F))
    yield from rec(0,0,0,())

def maximal(p,q,H):
    # Determine by exhausting every nonempty size-1/2 subset on both sides.
    X=[]
    for i in range(p):
        for A in [(i,),*((i,k) for k in range(i+1,p))]:
            B=tuple(j for j in range(q) if all((u,j) in H for u in A))
            if B and tuple(u for u in range(p) if all((u,v) in H for v in B))==A:X.append((frozenset(A),frozenset(B)))
    assert len(X)==len(set(X))
    return X

def redundant(p,q,H):
    P=frozenset((i,j) for i in range(p) for j in range(q) if (i,j) not in H)
    mixed={frozenset((i,j) for i,j in P if i not in A and j not in B) for A,B in maximal(p,q,H)}
    stars={frozenset(e for e in P if e[0]==i) for i in range(p)}|{frozenset(e for e in P if e[1]==j) for j in range(q)}
    if frozenset() in mixed|stars:return P,[],True
    cuts=sorted((A for A in mixed if not any(B<A for B in mixed) and not any(B<=A for B in stars)),key=lambda A:sorted(A))
    return P,cuts,False

def signs_possible(p,q,P,cuts):
    certificates=[]
    for bit in range(1,1<<len(cuts)):
        selected=[cuts[k] for k in range(len(cuts)) if bit>>k&1]
        result=None
        for rem in product([-1,1],repeat=len(selected)-1):
            sg=(1,)+rem
            fixed={};zero=[[] for _ in range(p+q)]
            feasible=True
            for i,j in sorted(P):
                v=sum(s for s,A in zip(sg,selected) if (i,j) in A); j+=p
                if abs(v)>1:feasible=False;break
                if v==0:zero[i].append(j);zero[j].append(i)
                else:
                    for x in (i,j):
                        if x in fixed and fixed[x]!=-v:feasible=False;break
                        fixed[x]=-v
                if not feasible:break
            if not feasible:continue
            assign={}
            for k in list(fixed)+list(range(p+q)):
                if k in assign:
                    if k in fixed and assign[k]!=fixed[k]:feasible=False;break
                    continue
                assign[k]=fixed.get(k,1); stack=[k]
                while stack and feasible:
                    x=stack.pop()
                    if x in fixed and assign[x]!=fixed[x]:feasible=False;break
                    for y in zero[x]:
                        if y in assign:
                            if assign[y]!=-assign[x]:feasible=False;break
                        else:assign[y]=-assign[x];stack.append(y)
                if not feasible:break
            if feasible:
                result=(bit,sg,tuple(assign[k] for k in range(p+q)));break
        if result is None:return None
        certificates.append(result)
    return certificates

def partition_family(p,q,H):
    sets={frozenset(i for i in range(p) if (i,j) not in H) for j in range(q)}
    if frozenset() in sets:return True
    sets.discard(frozenset(range(p)))
    return all(not A&B for A,B in __import__('itertools').combinations(sets,2))

def disjoint(p,q,H):
    return all(not A&C and not B&D for (A,B),(C,D) in __import__('itertools').combinations(maximal(p,q,H),2))

def classify():
    results=[];rows={}
    for p in [3,4]:
      for q in range(p,2*p+2):
        hist=defaultdict(int)
        for H in graphs(p,q):
            if sum(all((i,j) not in H for j in range(q)) for i in range(p))>1:continue
            if sum(all((i,j) not in H for i in range(p)) for j in range(q))>1:continue
            P,cuts,z=redundant(p,q,H)
            cert=signs_possible(p,q,P,cuts) if not z else []
            if z:cat='zero'
            elif disjoint(p,q,H):cat='disjoint'
            elif partition_family(p,q,H) or partition_family(q,p,{(j,i) for i,j in H}):cat='partition'
            elif cert is not None:cat='TU'
            else:cat='unresolved'
            hist[cat]+=1
            results.append(dict(p=p,q=q,H=sorted(H),cat=cat,cuts=[sorted(e) for e in cuts],cert=cert if cat=='TU' else []))
        rows[p,q]=dict(hist)
        print((p,q),dict(hist))
    json.dump(results,open('templates.json','w'),indent=2)
    hist=defaultdict(int)
    for r in results:hist[r['cat']]+=1
    print(dict(hist))
    return results

def check(results):
    hist=defaultdict(int); checks=0
    for r in results:
        hist[r['cat']]+=1
        p,q=r['p'],r['q']; H=set(map(tuple,r['H'])); P,cuts,z=redundant(p,q,H)
        if r['cat']=='TU':
            assert len(r['cert'])==(1<<len(cuts))-1
            assert {c[0] for c in r['cert']}==set(range(1,1<<len(cuts)))
            for bit,sg,vs in r['cert']:
                selected=[cuts[k] for k in range(len(cuts)) if bit>>k&1]
                for i,j in P:
                    val=sum(s for s,A in zip(sg,selected) if (i,j) in A)
                    for a,b in product([0,1],repeat=2):
                        assert abs(val+a*vs[i]+b*vs[p+j])<=1;checks+=1
    assert dict(hist)=={'zero':6,'disjoint':52,'partition':3,'TU':6,'unresolved':65}
    E=[(0,2),(0,2),(1,0),(1,0),(2,1),(2,1),(0,3),(1,3),(2,3)]
    H={(0,0),(0,1),(1,1),(1,2),(2,2),(2,0)}
    stars=[{i for i,e in enumerate(E) if e[0]==s} for s in range(3)]+[{i for i,e in enumerate(E) if e[1]==t} for t in range(4)]
    mixed=[{i for i,e in enumerate(E) if e[0] not in A and e[1] not in B} for A,B in maximal(3,4,H)]
    assert min(map(len,stars))==2 and min(map(len,mixed))==1
    paircuts=[{i for i,e in enumerate(E) if e[0] not in A and e[1] not in B} for A,B in maximal(3,4,H) if len(A)==1]
    assert sorted(paircuts,key=lambda x:sorted(x))==[{6,7},{6,8},{7,8}]
    for cols in product([0,1],repeat=9):assert not all(len({cols[i] for i in C})==2 for C in paircuts)
    print('PASS:',checks,'partial endpoint-column checks; 512 parity colorings; min cut = 1')
if __name__=='__main__':check(classify())

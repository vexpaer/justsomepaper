import ast,itertools,math,json
cases=json.load(open('cases.json'))
def system(q,s,sizes,gens,pl,ph,ct,lab):
    n=len(sizes)
    assert sum(sizes)==q and all(sorted(g)==list(range(n)) and all(sizes[i]==sizes[g[i]] for i in range(n)) for g in gens or [])
    G={tuple(range(n))};Q=list(G)
    while Q:
        f=Q.pop()
        for g in gens or []:
            h=tuple(g[f[i]] for i in range(n))
            if h not in G:G.add(h);Q.append(h)
    def norm(x):return min(tuple(x[j] for j in g) for g in G)
    allkeys=list(itertools.product(*(range(a+1) for a in sizes)))
    orbits={norm(x) for x in allkeys}
    # f0 is free unless explicit pin_low=1. f1(all ones)=0.
    keys=sorted(k for k in orbits if k!=tuple(sizes) and not (pl and sum(k)<=pl) and not (ph and sum(k)>=q-ph))
    idx={k:i for i,k in enumerate(keys)}
    rows=[]
    for T in sorted(orbits):
        if sum(T)<=s:continue
        row=[0]*len(keys)
        for U in itertools.product(*(range(t+1) for t in T)):
            i=idx.get(norm(U))
            if i is not None:row[i]+=(-1)**(sum(T)-sum(U))*math.prod(math.comb(t,u) for t,u in zip(T,U))
        lb=1 if T==tuple(sizes) else 0
        rows.append((row,lb))
        if T==tuple(sizes) and ct is not None:rows.append(([-x for x in row],-ct))
    return keys,rows,len(G)
if __name__=='__main__':
    for case in cases:
        keys,rows,g=system(*case)
        print(case[-1],len(keys),len(rows),g)

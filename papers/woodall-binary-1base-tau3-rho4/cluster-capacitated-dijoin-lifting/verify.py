import random,itertools
R=random.Random(20261228)
def cut(n,arcs):
    v=(1<<n)-1; best=len(arcs)+1; count=0
    for U in range(1,v):
        if any((U>>b&1) and not (U>>a&1) for a,b in arcs):continue
        z=sum((U>>a&1) and not (U>>b&1) for a,b in arcs)
        if z:best=min(best,z);count+=1
    return best,count
def expand(H,sizes,d):
    offs=[];n=0
    for s in sizes:offs.append(n);n+=s
    arcs=[];weights=[];ks=[]
    for u,v in H:
        X=list(range(offs[u],offs[u]+sizes[u]));Y=list(range(offs[v],offs[v]+sizes[v]));E=list(itertools.product(X,Y));R.shuffle(E);deleted=set();deg=[0]*n
        for x,y in E:
            if deg[x]<d and deg[y]<d and R.random()<.5:deleted.add((x,y));deg[x]+=1;deg[y]+=1
        E=[e for e in E if e not in deleted];arcs+=E;weights.append(len(E));ks.append(min(sum(x==a or x==b for a,b in E) for x in X+Y))
    return n,arcs,weights,ks
shapes=[([(0,2),(1,2),(1,3)],4), ([(0,2),(0,3),(1,2),(1,3)],4), ([(0,2),(0,3),(1,2),(1,3),(1,4)],5), ([(0,1),(0,2)],3)]
counts=0;cases=0;cyc=0
for H,N in shapes:
    for d in [0,1,2]:
        for trial in range(16):
            sizes=[2*d+1+R.randrange(0,2) for _ in range(N)]
            if sum(sizes)>17:continue
            n,A,W,K=expand(H,sizes,d);tau,ct=cut(n,A);counts+=ct
            macro,_=cut(N,[e for e,w in zip(H,W) for _ in range(w)])
            delta=min(sum(x==a or x==b for a,b in A) for x in range(n))
            assert tau==min(delta,macro),(H,sizes,d,tau,delta,macro)
            if N==4 and len(H)==4:
                t,_=cut(N,[e for e,k in zip(H,K) for _ in range(k)])
                assert t==min(K[0],K[3])+min(K[1],K[2]);cyc+=1
            cases+=1
ineq=0
for d in range(1,100):
    for s in range(max(2*d+1,3*d-2),max(2*d+1,3*d-2)+10):
      k=s-d
      for a in range(1,d+1):
        for b in range(1,d+1):
          # no feasible first inequality except restricted large-side cases dealt with analytically
          if s-a>b*((s-a+k-1)//k):continue
          # second inequality harder with larger k, use minimum k; check entire possible quotient up to 5
          for L in range(s,max(s+1,b+5*k+1)):
            assert L-b>a*((L-b+k-1)//k),(d,s,k,a,b,L)
            ineq+=1
print('Exact graph/cut-formula cases',cases,'dicuts',counts,'cycle weighted checks',cyc,'tightened threshold pair checks',ineq)

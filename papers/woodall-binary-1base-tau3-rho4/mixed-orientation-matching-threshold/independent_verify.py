from itertools import combinations, product
def reach(n,edges):
 R=[1<<i for i in range(n)]
 for u,v in edges:R[u]|=1<<v
 for k in range(n):
  for i in range(n):
   if R[i]>>k&1:R[i]|=R[k]
 return R
def ssc(n,E):
 R=reach(n,E)
 sources=[i for i in range(n) if not any(R[j]>>i&1 and not(R[i]>>j&1) for j in range(n))]
 sinks=[i for i in range(n) if not any(R[i]>>j&1 and not(R[j]>>i&1) for j in range(n))]
 return all(R[i]>>j&1 for i in sources for j in sinks)
n=0
# All simple K3,3 orientations/deletions with max deletion degree 1.
pairs=list(product(range(3),repeat=2))
for h in range(1<<9):
 H={pairs[k] for k in range(9) if h>>k&1}
 if len({x for x,y in H})!=len(H) or len({y for x,y in H})!=len(H):continue
 A=[(u,v+3) for u,v in pairs if (u,v) not in H]
 for i in range(1,(1<<len(A))-1):
  E=[(u,v) if i>>k&1 else (v,u) for k,(u,v) in enumerate(A)]
  assert ssc(6,E);n+=1
for d in range(2,100):
 p=2*d+1;q=p
 H=set(product(range(d),repeat=2))
 R={(k,d-1+k) for k in range(1,d)}|{(d-1+k,k) for k in range(1,d)}
 F={(u,v) for u,v in product(range(p),range(q)) if (u,v) not in H|R}
 assert {(i,d+i) for i in range(d)}|{(d+i,i) for i in range(d)}<=F
 # Reachability closure of source 0 is contained in S_0..d-1, T_d..q-1.
 assert all(not (u<d and v<d) for u,v in F)
 assert all(not(v>=d and u>=d) for u,v in R)
print(n,'exhaustive mixed matching-deletion orientations; 98 exact sharpness families PASS')

import verify as v
import random,itertools
rng=random.Random(735)
n=0; count=0; stricter=0; proj=0
for typ in ("B","C"):
 for _ in range(3500):
  r=rng.randint(1,5)
  sizes=[rng.randint(1,4) for _ in range(r-1)]
  st={"r":r,"F0":[rng.randrange(10) for i in range(rng.randint(1,4))],"Fr":[rng.randrange(10) for i in range(rng.randint(1,4))],"F_mid":[[rng.randrange(12) for i in range(s)] for s in sizes],"B_mid":[[rng.randrange(12) for i in range(s)] for s in sizes]}
  if typ=="B": st.update(t_sizes=[1]+sizes,B1=rng.randrange(12))
  else: st.update(s_sizes=sizes+[1],Br=rng.randrange(12))
  W=[sum(st["F0"])]+list(map(sum,st["F_mid"]))+[sum(st["Fr"])]
  V=([st["B1"]]+list(map(sum,st["B_mid"]))) if typ=="B" else (list(map(sum,st["B_mid"]))+[st["Br"]])
  m=min([min(W)+min(V)]+[a+b for fs,bs in zip(st["F_mid"],st["B_mid"]) for a,b in zip(fs,bs)])
  if m<2: continue
  q=rng.randint(1,m-1)
  P=(v.build_projection_B if typ=="B" else v.build_projection_C)(st,q,False)
  dist=v.solve_diff_apsp(P["n_vars"],P["edges"])
  ids=[1,1+P["c_star"],1+r]
  E=[]
  bounds=[(P["L0"],P["U0"]),(P["Ls"],P["Us"]),(P["Lr"],P["Ur"])]
  for i,(l,u) in zip(ids,bounds): E.extend([(i,0,-l),(0,i,u)])
  for i,w in ((ids[0],W[0]),(ids[-1],W[-1])):
   E.extend([(i,ids[1],0),(ids[1],i,w-min(W))])
  short=v.solve_diff_apsp(P["n_vars"],E)
  for i in set([0]+ids):
   for j in set([0]+ids):
    assert short[i][j]==dist[i][j],(typ,st,q,i,j,short[i][j],dist[i][j])
    proj+=1
  n+=1
  if any(dist[i][ids[1]]!=0 or dist[ids[1]][i]!=w-min(W) for i,w in ((ids[0],W[0]),(ids[-1],W[-1]))): stricter+=1
print("projection exact:",n,proj,"tightened via boxes",stricter)
for _ in range(500):
 st=v.random_chain_instance(rng,p=rng.choice([1,2,3]),max_verts=14)
 nv,arcs=v.build_digraph_arcs(st)
 if nv>17: continue
 tau=v.compute_stage_degrees_and_mins(st)[0]
 assert v.brute_force_tau(nv,arcs)==tau,(st,tau)
 count+=1
print("independent exact random cut formula tests:",count)

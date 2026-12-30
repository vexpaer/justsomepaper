import importlib.util
from itertools import permutations,combinations,product
s=importlib.util.spec_from_file_location('m','gemini_r21_verify.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
S4=list(permutations(range(4)));idx={p:i for i,p in enumerate(S4)}
def mul(a,b):return idx[tuple(S4[a][S4[b][i]] for i in range(4))]
C4=m.gen_sub_idx(mul,[idx[(1,2,3,0)]]);C3=m.gen_sub_idx(mul,[idx[(1,2,0,3)]])
n,E=m.build_group_Q(24,mul,C4,C3,phis=(0,1));k=6
F,*stats=m.improve_cut_connectivity(n,E,k,[{i for i in range(len(E)) if i%k==c} for c in range(k)])
owner=[next(c for c in range(k) if i in F[c]) for i in range(len(E))]
def phi(g):return sum(m.sccs_of_aug(n,E,x)[0]-1 for x in g)
assert phi(F)==1;checks=0;success=[]
for a,b in combinations(range(len(E)),2):
 for ca,cb in product(range(k),repeat=2):
  oa,ob=owner[a],owner[b]
  if ca==oa or cb==ob:continue
  g=[x.copy() for x in F];g[oa].remove(a);g[ob].remove(b);g[ca].add(a);g[cb].add(b);checks+=1
  if phi(g)==0:
   success.append((a,oa,ca,b,ob,cb))
print(n,len(E),'checks',checks,'successes',len(success),'examples',success[:5])
if success:
 a,oa,ca,b,ob,cb=success[0];g=[x.copy() for x in F];g[oa].remove(a);g[ob].remove(b);g[ca].add(a);g[cb].add(b);m.verify_exact_partition(n,E,g);print('verified 2-transfer',success[0], 'sizes',list(map(len,g)))
bad=next(c for c in range(k) if m.sccs_of_aug(n,E,F[c])[0]>1)
cnt=0;win=None
for a in range(k):
 if a==bad:continue
 for b in range(k):
  if b in (bad,a):continue
  for e,f,g in product(F[a],F[bad],F[b]):
   cnt+=1
   if all(m.sccs_of_aug(n,E,q)[0]==1 for q in [(F[bad]-{f})|{e},(F[a]-{e})|{g},(F[b]-{g})|{f}]):
    win=(e,a,bad,f,bad,b,g,b,a);break
  if win:break
 if win:break
print('3-cycle checks',cnt,'win',win)
if win:
 g=[x.copy() for x in F]
 for i in range(0,9,3):
  e,a,b=win[i:i+3];g[a].remove(e);g[b].add(e)
 m.verify_exact_partition(n,E,g);print('verified three-cycle sizes',list(map(len,g)))
n1=0
for e in range(len(E)):
 for c in range(k):
  a=owner[e]
  if a==c:continue
  g=[x.copy() for x in F];g[a].remove(e);g[c].add(e);n1+=1
  assert phi(g)>0
assert n1==240
moves=((2,2,0),(6,0,2),(34,0,1));g=[x.copy() for x in F]
for e,a,b in moves:
 assert owner[e]==a;g[a].remove(e);g[b].add(e)
m.verify_exact_partition(n,E,g)
assert phi(g)==0 and list(map(len,g))==[8]*6
print('exact all',n1,'single transfers excluded; 3-transfer witness',moves,'sizes',list(map(len,g)))

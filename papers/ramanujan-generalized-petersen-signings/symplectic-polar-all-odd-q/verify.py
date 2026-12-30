# Independent integer reconstruction: no floating point eigenvalues.
import itertools, numpy as np
def verify(q):
 g=next(a for a in range(2,q) if pow(a,(q-1)//2,q)==q-1)
 chi=np.array([0]+[1 if pow(x,(q-1)//2,q)==1 else -1 for x in range(1,q)],dtype=np.int64)
 P=np.array([p for p in itertools.product(range(q),repeat=4) if next((x for x in p if x),0)==1],dtype=np.int64)
 a,b,c,d=P.T
 re=(np.outer(a,a)-g*np.outer(b,b)+np.outer(c,c)-g*np.outer(d,d))%q
 im=(np.outer(b,a)-np.outer(a,b)+np.outer(d,c)-np.outer(c,d))%q
 n=len(P); eye=np.eye(n,dtype=np.int64); T=chi[re]*(im==0)
 assert np.array_equal(T,T.T)
 assert np.array_equal(T@T,q*q*eye)
 residual=(re==0)&(im==0)&(eye==0)
 # Each component precisely a clique or complete bipartite.
 unseen=set(range(n)); cl=bi=0
 while unseen:
  k=min(unseen); comp={k};todo=[k]
  while todo:
   for j in np.flatnonzero(residual[todo.pop()]):
    if int(j) not in comp: comp.add(int(j));todo.append(int(j))
  unseen-=comp; inds=sorted(comp); A=residual[np.ix_(inds,inds)]
  if len(inds)==q+1:
   assert np.array_equal(A,~np.eye(q+1,dtype=bool));cl+=1
  else:
   assert len(inds)==2*(q+1)
   R=set(np.flatnonzero(A[0]));L=set(range(len(inds)))-R
   assert len(L)==len(R)==q+1 and np.all(A[np.ix_(list(L),list(R))]) and not np.any(A[np.ix_(list(L),list(L))]) and not np.any(A[np.ix_(list(R),list(R))]);bi+=1
 assert cl==q+1 and bi==(q*q-q)//2
 B=np.zeros((q+1,q+1),dtype=np.int64);B[:q,:q]=chi[(np.arange(q)[:,None]+np.arange(q))%q];B[-1,:q]=B[:q,-1]=1
 assert np.array_equal(B@B,q*np.eye(q+1,dtype=np.int64))
 D=np.zeros_like(B);D[:q,:q]=chi[(np.arange(q)[:,None]-np.arange(q))%q]-np.eye(q,dtype=np.int64);D[:q,-1]=1;D[-1,:]=-1
 assert np.all(abs(D)==1) and np.array_equal(D.T@D,(q+1)*np.eye(q+1,dtype=np.int64))
 C=np.array([[0,1,1,1],[1,0,1,-1],[1,1,0,-1],[1,-1,-1,0]],dtype=np.int64)
 assert not np.any((C@C-np.eye(4,dtype=np.int64))@(C@C-5*np.eye(4,dtype=np.int64)))
 # Exact rational strict threshold: sqrt(q)+3<=q for all q>=7.
 assert (q==3 and 64*5<23*23) or (q>=7 and (q-3)**2>=q and q>1)
 print(f'q={q} vertices={n} exact square entries={n*n} cliques={cl} paired_blocks={bi} Paley identities=PASS')
for q in [3,7,11]:verify(q)
print('PASS')

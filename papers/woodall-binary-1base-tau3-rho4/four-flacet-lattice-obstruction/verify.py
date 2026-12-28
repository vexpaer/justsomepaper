from itertools import combinations,product,permutations
H=[frozenset(x) for x in [[0,1,4,5],[0,2,4,6],[0,1,2,3],[0,3,5,6]]]
S=set(range(8))
def rank(X,r=4,H=H):return min(len(X),r)-(len(X)==r and frozenset(X) in H)
W=[lambda a:all(a),lambda a:sum(a[i] for i in [0,1,3])>=2,lambda a:(a[0] and a[1])or(a[1] and a[2])or(a[2] and a[3]),lambda a:sum(a[i] for i in [0,2,3])>=2,lambda a:(a[0] and a[2])or(a[1] and a[2])or(a[1] and a[3]),lambda a:any(a)]
weights=[2,1,1,1,1,2]
for a in product([0,1],repeat=4):assert sum(c*f(a) for c,f in zip(weights,W))==2*sum(a)
for r in range(4,21):
 A=set(range(8,r+4));Hs=[h|A for h in H];Sr=S|A
 outs=[{v for v in Sr if not f(tuple(v not in h for h in Hs))} for f in W]
 assert sum(c*(r-rank(O,r,Hs)-1) for c,O in zip(weights,outs))==-2
for k in [2,3,4]:
 for X in combinations(S,k):assert rank(set(X))+rank(S-set(X))-4 >= min(k,3)
assert {frozenset(7-v for v in h) for h in H}=={frozenset(S-h) for h in H}
def det(M):
 return sum(((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:]))*__import__('math').prod(M[i][p[i]] for i in range(4)) for p in permutations(range(4)))
def check(cols,p,ids):
 for ss in combinations(ids,4):
  d=det([[cols[k][j] for k in ss] for j in range(4)])
  if (d%p==0)!=(frozenset(ss) in H):return False
 return True
I={0:(1,0,0,0),1:(0,1,0,0),2:(0,0,1,0),4:(0,0,0,1),3:(1,1,1,0)}
q5=0;free=0;witness=None
for c,e,f in product(range(1,5),repeat=3):
 A=I|{5:(c,4,0,1),6:(e,0,1,f)}
 if not check(A,5,range(7)):continue
 q5+=1;print("GF5 models",c,e,f)
 for v in product(range(1,5),repeat=3):
  B=A|{7:(1,*v)}
  if check(B,5,range(8)):free+=1;witness=B
print('16 Boolean cells; ranks 4..20; connectivity and duality checked; GF5 normalized restriction models',q5,'free extensions',free,'witness',witness)
Aq={0:(1,0,0,0),1:(0,1,0,0),2:(0,0,1,0),4:(0,0,0,1),3:(1,1,1,0),5:(1,-1,0,1),6:(-1,0,1,1),7:(1,2,7,13)}
A7=Aq|{5:(1,6,0,1),6:(3,0,1,1),7:(1,2,3,4)}
assert check(Aq,1000003,range(8))
assert all((det([[Aq[k][j] for k in ss] for j in range(4)])==0)==(frozenset(ss) in H) for ss in combinations(S,4))
assert check(A7,7,range(8))
print('70 exact rational and 70 GF7 minors verified')

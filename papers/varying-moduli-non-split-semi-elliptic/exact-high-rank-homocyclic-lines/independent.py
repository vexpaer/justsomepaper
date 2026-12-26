from itertools import product
from collections import defaultdict
def gf4(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return z
def gf8(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&8:a^=11
 return z
def matprod(A,B):
 C=[]
 for row in A:
  d=defaultdict(int)
  for j,x in row.items():
   for k,y in B[j].items():d[k]+=x*y
  C.append({k:v for k,v in d.items() if v})
 return C
def signed_star(C,L,m,mul):
 assert len(C)==L
 N=L*L; X=[]
 for s in list(range(m-1))+[None]:
  # partition by y-s*x or x, points on each line indexed by x or y
  lines=[[None for _ in range(L)] for _ in range(L)]
  for x,y in product(range(L),repeat=2):
   if s is None: line,t=x,y
   else:line,t=y^mul(s,x),x
   assert lines[line][t] is None
   lines[line][t]=x*L+y
  M=[{} for _ in range(N)]
  for line in lines:
   for i,j in product(range(L),repeat=2):
    if C[i][j]:M[line[i]][line[j]]=C[i][j]
  X.append(M)
 square=matprod(X[0],X[0]);ell=next(iter(square[0].values()))
 for Y in X:
  assert matprod(Y,Y)==[{i:ell} for i in range(N)]
 for i,j in product(range(m),repeat=2):
  if i!=j:
   Z=matprod(X[i],X[j]);assert all(abs(v)==1 for z in Z for v in z.values())
 # Verify the signed whole block and Schur result using sparse rows; unit operations reduce to exact scalar diagonal.
 total=(m+1)*N;M=[{} for _ in range(total)]
 for i in range(N):
  M[i][i]=1
  for j in range(m):
   for k,v in X[j][i].items():M[i][(j+1)*N+k]=v;M[(j+1)*N+i][k]=v
 for i,j in product(range(m),repeat=2):
  if i==j:continue
  for a,r in enumerate(matprod(X[i],X[j])):
   for b,v in r.items():M[(i+1)*N+a][(j+1)*N+b]=v
 assert all(abs(v)==1 for row in M for v in row.values())
 for i in range(N,total):
  row=M[i].copy()
  for j,v in tuple(row.items()):
   if j<N:
    for k,w in M[j].items():
     row[k]=row.get(k,0)-v*w
  row={k:v for k,v in row.items() if v}
  assert row=={i:-ell}
 print('L',L,'m',m,'matrix',total,'unit',N,'nonunit',m*N,'scalar',ell,'entries',sum(map(len,M)),'EXACT SCHUR PASS')
# 4x4 signed Hadamard block with square 2.
H=[[1,1],[1,-1]]
C=[[H[i%2][j%2] if i//2==j//2 else 0 for j in range(4)]for i in range(4)]
for m in range(2,6):signed_star(C,4,m,gf4)
# skew conference, check skew square -3, double to square +3 (order8)
B=[[0,1,1,1],[-1,0,1,-1],[-1,-1,0,1],[-1,1,-1,0]]
C=[[0 if (i<4)==(j<4) else (B[i%4][j%4] if i<4 else -B[i%4][j%4]) for j in range(8)]for i in range(8)]
for m in (3,5,9):signed_star(C,8,m,gf8)

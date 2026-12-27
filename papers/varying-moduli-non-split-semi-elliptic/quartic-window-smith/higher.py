from verify import *
def perm(M):
 return [next(i for i in range(M.rows) if M[i,j]) for j in range(M.cols)]
checks=0;entries=0
for k,l in [(2,2),(2,3),(3,3),(3,4),(4,5)]:
 for s,t in [(2,3),(-2,2)]:
  X,Z=axes(k,l,s,t);N=X.rows;Y=X*Z;B=X**2*Z
  D=Matrix.diag(X,Z);YY=Matrix.diag(Y,Y)
  A=Matrix.vstack(Matrix.hstack(-X.inv(),zeros(N)),Matrix.hstack(B,-Z.inv()))
  for r in range(3,9):
   terms=[Y*B*X**(2+i)*Z**(r-1-i) for i in range(r-2)]
   C0=terms[0];p0=perm(C0);tau=perm(X*Z.inv())
   tt=list(range(N));M=zeros(N)
   for C in terms:
    assert perm(C)==[p0[tt[j]] for j in range(N)]
    tt=[tau[i] for i in tt];M+=C
   K=Matrix.vstack(Matrix.hstack(Y*X**r,zeros(N)),Matrix.hstack(M,Y*Z**r))
   assert K==(-1)**r*YY*D*A.inv()**(r-2)*D
   # All offdiagonal support stays in relative permutation orbits.
   ids=[-1]*N;nc=0
   for i in range(N):
    if ids[i]>=0:continue
    j=i;sz=0
    while ids[j]<0:ids[j]=nc;sz+=1;j=tau[j]
    assert sz==lcm(k,l);nc+=1
   assert nc==gcd(k,l)
   inv0={p0[i]:i for i in range(N)}
   assert all(ids[inv0[i]]==ids[j] for i in range(N) for j in range(N) if M[i,j])
   checks+=1;entries+=4*N*N
print(checks,'higher-power exact reductions and orbit decompositions;',entries,'entries')

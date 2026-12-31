import sympy as s
from itertools import combinations
from random import Random
rng=Random(23122026)
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def calc(S):
 n=S.rows;ed=list(combinations(range(n),2));N=len(ed);one=s.ones(n,1);u=s.ones(N,1);I=s.eye(n);P=s.eye(N)-u*u.T/N;Pn=I-one*one.T/n
 d=S*one;D0=s.diag(*d);T=D0*S*D0;V=T/n
 ds=s.zeros(n,N);A=s.zeros(n,N)
 for k,(i,j) in enumerate(ed):ds[i,k]=S[i,j];ds[j,k]=-S[i,j];A[i,k]=A[j,k]=1
 M=2*s.eye(N)-A.T*A/n;B=P/2+A.T*Pn*A/(2*(n+2));C=ds*P;Ks=S+D0
 G=C*B*C.T
 ck(G==n*Pn/2-d*d.T/(2*N)+Ks*Pn*Ks.T/(2*(n+2)))
 gh=2*D0*G*D0/n+d*d.T/n
 R=(-2*V*V.T+V*D0-D0*V)/(n+2)+I/(n*(n+2))-(s.Rational(1,n*N)+s.Rational(4,n*n*(n+2)))*one*one.T
 ck(gh==I+V*V.T+R)
 gi=(G+one*one.T/n).inv()-one*one.T/n
 lam=gi*d;y=-B*C.T*lam;My=M*y
 ck(My==-C.T*lam);ck((ds*(u+y))==s.zeros(n,1));ck((u.T*y)[0]==0)
 a=(I+V*V.T).inv()*one;b=V.T*a;alpha=D0*a;beta=D0*b
 U=s.Matrix([S[i,j]*(alpha[i]-alpha[j]) for i,j in ed]);W=s.Matrix([beta[i]+beta[j] for i,j in ed])
 ck(A*U==D0*alpha+n*beta)
 meanU=(u.T*U)[0]/N;meanb=(one.T*beta)[0]/n
 ck(-2*B*U==-U-W+meanU*u+(2*W-A.T*Pn*D0*alpha+2*n*meanb*u)/(n+2))
 # odd-polynomial decomposition identity at all edge signs
 for k,(i,j) in enumerate(ed):
  aa=d[j]*a[i]-d[i]*a[j]
  ck(U[k]*(U[k]+W[k])**2==T[i,j]*(aa**3+aa*W[k]**2)+2*aa**2*W[k])
 ell=M*P*y.multiply_elementwise(y)+2*y.multiply_elementwise(My)
 L=B-B*C.T*gi*C*B;z0=-L*ell/2;v=y+z0
 ck(ds*(u+v)==s.zeros(n,1));ck((u.T*v)[0]==0);ck((y.T*M*z0)[0]==0)
 f=2*v+P*v.multiply_elementwise(v)
 cost=(f.T*M*f)[0]/(1+(v.T*v)[0]/N)**2
 return cost
for n in (6,8,10):
 d=s.Matrix([(-1)**(i+1) for i in range(n)]);K=s.Matrix(n,n,lambda i,j:(1 if i<j else -1 if i>j else 0));S=s.diag(*d)*K*s.diag(*d)
 base=calc(S)
 for p in [0,n-5]:
  T=K.copy()
  for i,j in [(p,p+1),(p,p+4),(p+1,p+4)]:T[i,j]=-T[i,j];T[j,i]=-T[j,i]
  S1=s.diag(*d)*T*s.diag(*d);ck(S1*s.ones(n,1)==d)
  val=calc(S1)
  print(n,p,'exact comparison sign',s.sign(val-base))
print('PASS',checks,'exact algebra checks')

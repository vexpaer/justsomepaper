from verify_unequal import *
from math import factorial
def sc(x):
 assert x.norm()<1
 s=I(0);c=I(0);z=I(1)
 for j in range(20):
  if j%2==0:c=c+((-1)**(j//2))*z/factorial(j)
  else:s=s+((-1)**((j-1)//2))*z/factorial(j)
  z=z*x
 rem=x.norm()**20/F(factorial(20))*2
 return s+I(-rem,rem),c+I(-rem,rem)
def block(A,B,C,D):return [a+b for a,b in zip(A,B)]+[c+d for c,d in zip(C,D)]
def herm_lift(A,B):return block(A,mscale(B,I(-1)),B,A)
def phase(Y,gamma):
 pairs=[[sc(gamma*x) for x in row] for row in Y]
 return [[c-1 for s,c in row] for row in pairs],[[s for s,c in row] for row in pairs]
L=4;count=0
for h in [16,32,64,128]:
 q=h-1;gamma=F(-1,q*(L-1))
 SR,SI=phase(Y,gamma);TR,TI=phase(Yp,gamma)
 # B is conjugate of second original cluster.
 AR=madd(R,mscale(SR,I(q*(L-1))));DR=madd(Rp,mscale(TR,I(q*(L-1))))
 J=[[I(q*L) for j in range(4)]for i in range(4)]
 AR=madd(AR,J);DR=madd(DR,J)
 AI=madd(Y,mscale(SI,I(q*(L-1))));DI=mscale(madd(Yp,mscale(TI,I(q*(L-1)))),I(-1))
 BR=[[q*L*(1-C0[i][j]*C0[i][j]/(L*h)).sqrt() for j in range(4)] for i in range(4)]
 BI=mscale(C0,-I(1)/I(h).sqrt())
 Ha=block(AR,BR,tr(BR),DR);Hb=block(AI,BI,mscale(tr(BI),I(-1)),DI)
 Ld=chol(herm_lift(Ha,Hb));lo0=min((Ld[i][i]*Ld[i][i]).lo() for i in range(16))
 los=[]
 for sign in [-1,1]:
  AR=madd(R,mscale(SR,I(-q)));AI=madd(Y,mscale(SI,I(-q)))
  DR=madd(Rp,mscale(TR,I(-q)));DI=mscale(madd(Yp,mscale(TI,I(-q))),I(-1))
  Z=zero(4,4);BI=mscale(C0,-I(sign)/I(h).sqrt())
  Ha=block(AR,Z,Z,DR);Hb=block(AI,BI,mscale(tr(BI),I(-1)),DI)
  Ld=chol(herm_lift(Ha,Hb));los.append(min((Ld[i][i]*Ld[i][i]).lo() for i in range(16)))
 count+=48
 print('L,h',L,h,'N',8*L*q,'rank_bound',4*L*(q-1)+8*L,'pivot min',float(lo0),[float(x) for x in los])
print('exact finite-block positive Cholesky pivots',count)

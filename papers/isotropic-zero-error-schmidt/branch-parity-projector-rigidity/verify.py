"""Exact rational checks for parity deficit and star/double branch certificates."""
from fractions import Fraction as F
from itertools import combinations

count=0
def ck(x):
 global count
 assert x
 count+=1
def qmin(poly,lo,hi):
 a,b,c=poly
 vals=[a+b*lo+c*lo*lo,a+b*hi+c*hi*hi]
 if c>0 and lo<=-b/(2*c)<=hi:vals.append(a-b*b/(4*c))
 return min(vals)
def system(lo,hi,top2):
 C=[((-1,1,0,0),0,0),((0,-1,1,0),0,0),((0,0,-1,1),0,0),((0,0,0,-1),0,0),((1,0,-1,-1),0,0),((1,0,0,0),5,0),((1,1,0,0),*top2),((1,1,1,0),9,0),((1,1,1,1),9,1)]
 vertices=[]
 for ids in combinations(range(len(C)),4):
  M=[[F(x) for x in (*C[i][0],C[i][1],C[i][2])] for i in ids]
  for j in range(4):
   k=next((k for k in range(j,4) if M[k][j]),None)
   if k is None:break
   M[j],M[k]=M[k],M[j]
   z=M[j][j];M[j]=[x/z for x in M[j]]
   for k in range(4):
    if k!=j:
     z=M[k][j];M[k]=[a-z*b for a,b in zip(M[k],M[j])]
  else:
   V=[row[4:] for row in M]
  if k is None:continue
  l,h=F(lo),F(hi)
  for row,b,t in C:
   a=sum(F(row[j])*V[j][0] for j in range(4))-b
   d=sum(F(row[j])*V[j][1] for j in range(4))-t
   if d>0:h=min(h,-a/d)
   elif d<0:l=max(l,-a/d)
   elif a>0:l,h=1,0;break
  if l>h:continue
  poly=[sum(x[0]**2 for x in V),sum(2*x[0]*x[1] for x in V),sum(x[1]**2 for x in V)]
  vertices.append((l,h,poly))
 return vertices
vs0=system(0,1,(8,0)); vs1=system(1,3,(9,-1))
for l,h,p in vs0:ck(qmin([27-p[0],-p[1],F(5,3)-p[2]],l,h)>=0)
for l,h,p in vs1:
 ck(qmin([27-p[0],-p[1],F(7,4)-p[2]],l,h)>=0)
 pass
print('vertex pairs',len(vs0),len(vs1),'checks',count)
# Exact scalar proof of eta lower and universal witness
from random import Random
a,b=F(19,50),F(3,25)
ck(a+b==F(1,2))
ck(b-F(4,5)*a*a>=0)
ck(2*b-F(4,5)*(a+b)**2>=0)
ck(35-2*a==F(856,25))
ck(4*a-2*b==F(32,25))
ck(1-2*a+4*b==F(18,25))
ck(-2*b==F(-6,25))
ck(F(856,25)+F(32,25)+F(18,25)>36)
# Verify quadratic bound for all t in [0,1] via convex tangent.
L=F(91,50); alpha_B=F(57,40)
# d_B+L*t^2 = 44/25 -32/25*t + (L-18/25)*t^2 + 6/25*t^3.
t=F(1,2)
ck(-F(32,25)+2*(L-F(18,25))*t+F(18,25)*t*t==0)
ck(F(44,25)-F(32,25)*t+(L-F(18,25))*t*t+F(6,25)*t**3==alpha_B)
ck(L>=F(7,4) and L>=alpha_B)
# Endpoint targets and exact consequences, no numerical rounding.
lo=F(74767439,10**8);hi=F(74767440,10**8)
ck((2*lo)**4<5<(2*hi)**4)
A1lo=320*lo**3*(1-hi);A4hi=80*(1-lo)**4
delta_hi=36-A1lo
WA=(delta_hi+L*A4hi-alpha_B)/(9-alpha_B)
ck(WA<F(3,16))
a,b,g=100,131,514
K=F(4*g*(a+b),a+b+g)
ck(a<=b and a+b<=g<=3*(a+b) and K<=F(4*(a+b)*(2*a-b),a))
U=max(37*a-3*b-K,36*a-4*b-g)
V=F(856*a,25)+F(32*a,25)**2/(4*(g-F(18*a,25)))
VA=27*a
ck(g>=F(7*a,4))
T=a*A1lo-b*320*hi*(1-lo)**3-g*A4hi
ck(T>F(2704599,1000))
ck(T>U+F(3,16)*(VA-U)+(V-U)/26)
# Also sharpen unrestricted nonclassical fraction to >9/196.
ck(T>U+F(9,196)*(V-U))
print('WA upper',WA, float(WA), 'U',U,'VA',VA,'V',V,'T lower',float(T))
# Test exact energy bound for random outside pair deviations; here the maximal
# |g| cross expression is upper-bounded algebraically by rational Cauchy.
rng=Random(20261230)
for _ in range(2000):
 # Pick a_j=u_j^2, b_j=v_j^2 so square roots are rational.
 X=[F(rng.randint(0,15),20) for j in range(7)]
 Y=[F(rng.randint(0,15),20) for j in range(7)]
 aa=[x*x for x in X];bb=[y*y for y in Y];gg=[x*y for x,y in zip(X,Y)]
 x=sum(aa[:2]);y=sum(bb[:2]);u=sum(aa[2:]);v=sum(bb[2:]);eta=x+y+u+v
 Q=(x-u)**2+(y-v)**2-sum(z*z for z in aa+bb)+2*sum(gg)**2-2*sum(z*z for z in gg)
 ck(Q<=F(1,2)*(x+y)**2+F(4,5)*(u+v)**2<=F(4,5)*eta*eta)
# Construct rank-five projections on disjoint supports, including two
# exactly cancelling transverse one-bit coherences, test diagonal formulas.
M=[tuple((-1)**((i>>j)&1) for j in range(4)) for i in range(16)]
W=[i.bit_count() for i in range(16)]
for rep in range(2000):
 bit=rng.randrange(4); mask=1<<bit
 e=[i for i in range(16) if not i&mask]; rng.shuffle(e)
 aa,bb=e[:2]; pairs=[(aa,aa^mask),(bb,bb^mask)]
 r=F(rng.randint(1,15),rng.randint(1,15));ch=(1-r*r)/(1+r*r);sh=2*r/(1+r*r)
 ck(ch*ch+sh*sh==1)
 diag=[F(0)]*16
 for i,j in pairs:diag[i]=ch*ch;diag[j]=sh*sh
 rem=[i for i in range(16) if i not in sum((list(i) for i in pairs),[])];rng.shuffle(rem)
 for k in range(3):
  i=rem.pop();opts=[j for j in rem if W[i^j]>=2]
  if opts and rng.randrange(4):
   j=rng.choice(opts);rem.remove(j)
   r=F(rng.randint(1,15),rng.randint(1,15));a1=(1-r*r)/(1+r*r);b1=2*r/(1+r*r)
   ck(a1*a1+b1*b1==1);diag[i]=a1*a1;diag[j]=b1*b1
  else:diag[i]=1
 ck(sum(diag)==5)
 m=sorted([abs(sum(diag[i]*M[i][k] for i in range(16))) for k in range(4)],reverse=True)
 A1=sum(x*x for x in m);t=abs(sum((-1)**W[i]*diag[i] for i in range(16)))
 if t<=1:ck(A1<=35+t*t-2*(1-t)**2*(F(19,50)+F(3,25)*t))
 ck(A1<=F(856,25)+F(32,25)*t+F(18,25)*t*t)
 if m[0]<=m[2]+m[3]:ck(A1<=27+F(7,4)*t*t)
 else:ck(36-A1+L*t*t>=alpha_B)
print('new exact assertions',count)
ck(5-delta_hi/(2*(1-F(3,16)))>F(18,5))
print('type B conditional mean maximum Bloch coordinate >18/5')

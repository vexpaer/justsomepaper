from fractions import Fraction as F
from math import ceil, floor
from collections import Counter
P=19;N=114;H=39;W=F(355,13);Q=381;S1=int(W*H);pairs=N*(N-1)//2
checks=0
def ck(b):
 global checks
 if not b:raise ArithmeticError(checks)
 checks+=1
def parts(s,lo=2,cur=()):
 if s==0:
  if len(cur)>=9:yield cur
  return
 for x in range(lo,s+1):
  yield from parts(s-x,x,cur+(x,))
allp=list(parts(H))
extreme=sorted([x for x in allp if max(x)>=22])
ck(set(extreme)=={(2,)*8+(23,), (2,)*7+(3,22)})
high9=[x for x in allp if len(x)==9 and max(x)==21]
ck(set(high9)=={(2,)*7+(4,21), (2,)*6+(3,3,21)})
high20=[x for x in allp if len(x)==9 and max(x)==20]
ck(set(high20)=={(2,)*7+(5,20),(2,)*6+(3,4,20),(2,)*5+(3,3,3,20)})
low=[x for x in allp if max(x)<=19]
high=[x for x in allp if max(x)<=21 and len(x)>=10]
ck(max(sum(y*y for y in x) for x in low)==425)
ck(max(sum(y*y for y in x) for x in high)==477)
print("low <=19 max squared 425; high length >=10 max squared 477")
def energy(U):return P*floor(U)+S1*S1-Q*H*H-2*H*pairs
def lower(U):
 E=energy(U)
 if E<=0:return Q+1
 return ceil(F(pairs*pairs,E))
# IMPORTANT: both z=20 and z=21 can occur in high pencils with length >=10.
# The weighted incidence sum is the NUMBER of high directions, since every
# positive direction has total opposite weight 1 and each pencil has at most one high.
for tX in range(28):
 U_X=tX*477+(W-tX)*425
 E_Y=F(min(11,tX)*21+(11-min(11,tX))*19,39)
 for tY in range(28):
  U_Y=tY*477+(W-tY)*425
  E_X=F(min(11,tY)*21+(11-min(11,tY))*19,39)
  ZX=Q-ceil(9*W+tX-3*E_X)
  ZY=Q-ceil(9*W+tY-3*E_Y)
  ck(ZX<lower(U_Y) or ZY<lower(U_X))
print("(11,11), f=F=0: all 784 weighted cases excluded, including weight 20")
for f in [0,1]:
 ZX=Q-ceil(f+(W-f)*10-(F(210,39)-f)*4)
 ck(ZX<lower(477*W))
 print("(10,11), f=",f,"F=0: Z_X<=",ZX,"<",lower(477*W))
U=H*H+(W-1)*477
D_min=lower(U);ck(D_min==130)
ZX9=Q-ceil(W*10-4*(1+F(8*21,39)));ck(ZX9==129)
# For l=10 exceptional factors: if no full opposite normal, E<=210/39
# so impossible. Otherwise 39 + nine weights <=21, whose sum >=177.
# All integer partitions of the deficit from nine 21's are enumerated.
def deficits(left,start=1,cur=()):
 yield cur
 if len(cur)==9:return
 for a in range(start,left+1):
  yield from deficits(left-a,a,cur+(a,))
maxZ=0;cases=0
s2=P*U+S1*S1-Q*H*H-2*H*pairs
for d in deficits(12):
 vals=[39]+[21]*(9-len(d))+[21-a for a in d]
 E=F(sum(vals),39)
 ZX=Q-ceil(10*W-4*E)
 if ZX<D_min:continue
 cases+=1
 # By the line cap, r_Y(Q) <= N*(6-1)/2=285; Cauchy on other chords
 allowed=[r for r in range(286) if F(r*r)+F((pairs-r)**2,ZX-1)<=s2]
 if not allowed:continue
 cap=H+max(allowed)
 cmax=0;tot=0
 for x in sorted(vals):
  if tot+x<=cap:
   tot+=x;cmax+=1
 forced=sum(vals[i]+vals[j]>=32 for i in range(10) for j in range(i+1,10))
 ck(cmax>0)
 overlap=ceil(F(2*forced,cmax))
 z=min(ZX,140-overlap);maxZ=max(maxZ,z)
 ck(z<D_min)
ck(maxZ==125)
print("(10,11), f=0,F=1: l<=9 gives 129; l=10",cases,"cases, max",maxZ,"<130")
E=F(47,13);ZX=Q-ceil(1+(W-1)*10-4*(E-1))
ck(ZX==127<D_min)
print("(10,11), f=F=1 nonperpendicular: Z_X<=127<130")
print("PASS",checks,"exact independent inequalities")

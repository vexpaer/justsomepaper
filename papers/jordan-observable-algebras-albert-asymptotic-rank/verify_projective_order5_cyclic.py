from fractions import Fraction as F
from itertools import product

n=31
D=(0,1,3,8,12,18)
rows={
 0:(10,-17,9,-10,-19,-28,-11,10,-8,0,5,11,10,-17,5),
 1:(9,9,-1,-11,-15,-25,10,-27,-4,13,12,-2,-9,10,-19),
}
assert sorted((a-b)%n for a in D for b in D if a!=b)==list(range(1,n))
assert { (5*d+3)%n for d in D }==set(D)
assert {0,3,18,1,8,12}==set(D)
assert [(5*d+3)%n for d in (0,3,18,1,8,12)]==[3,18,0,8,12,1]
route=0
mins=0
for s,row in rows.items():
 E={(d-s)%n for d in D}
 def a(j):
  j=j%n
  return 100 if not j else row[min(j,n-j)-1]
 B=[[a(j-i) for j in range(n)] for i in range(n)]
 assert all(sum(r)==0 for r in B)
 assert min(row)>=-50
 C=[sum(a(z-e) for e in E) for z in range(n)]
 assert C[0]==150 and all(C[z]==70 for z in E-{0})
 assert all(C[z]>=-100 for z in set(range(n))-E)
 assert all(a(z)>=9 for z in E-{0})
 G=[r[:-1] for r in B[:-1]]
 prev=1
 for k in range(n-1):
  pivot=G[k][k]
  assert pivot>0
  for i in range(k+1,n-1):
   for j in range(k+1,n-1):
    num=pivot*G[i][j]-G[i][k]*G[k][j]
    assert num%prev==0
    G[i][j]=num//prev
  prev=pivot
  mins+=1

# All shortest endpoint route types; one origin per type by translation.
# Link distances in units pi/3.
def dist(i,u,j,v,E):
 return (0 if i==j else 2) if u==v else (1 if ((j-i if u==0 else i-j)%n in E) else 3)
for s in D:
 E={(d-s)%n for d in D}
 for u,v,j in product(range(2),range(2),range(n)):
  if j==0:continue
  for t in (F(0),F(1,10),F(1,4),F(2,5),F(1,2)):
   cand=min(t+dist(0,u,j,v,E)+t, t+dist(0,u,j,1-v,E)+1-t,
            1-t+dist(0,1-u,j,v,E)+t, 1-t+dist(0,1-u,j,1-v,E)+1-t)
   if u!=v and (j if u==0 else -j)%n in E:
    assert cand==1+2*t
   else:assert cand>=2
   route+=1

# z = sqrt(5)*M_* = (20*sqrt(15)-15)/42.
def z_gt(b):
 return F(6000)>(42*b+15)**2
assert z_gt(F(37,25)) and not z_gt(F(3,2))
# Forward tuple interpolation at theta_* exceeds zero even at the lower z bracket.
u=(F(37,25)-F(5,6))/(F(3,2)-F(5,6))
assert (1-u)*F(-1,30)+u*F(9,100)>0
print(f"{route} exact route checks; {mins} positive leading minors; two exact endpoint Grams")

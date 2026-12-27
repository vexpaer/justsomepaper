from fractions import Fraction as F
from itertools import product

n=57
D=(0,12,14,25,30,33,34,40)
rows={0:[134,49,161,-314,-385,-371,-32,-279,-124,392,3,172,307,130,19,-184,97,-280,-392,148,-201,-66,223,239,89,-124,240,-351],14:[-288,183,22,-162,273,-96,-110,-328,56,-282,159,-172,-318,167,-57,173,185,-183,178,159,120,181,-220,36,-155,171,-211,-181],25:[-381,98,-198,235,202,-77,-206,169,114,-78,124,-270,285,-246,212,-162,109,-309,166,42,-105,-131,-172,185,84,-392,-60,62],33:[196,-30,99,248,171,-251,317,252,-46,-297,-152,217,-253,-198,-290,-97,-120,-392,84,-25,84,-219,-273,158,-52,48,-102,223]}
assert sorted((a-b)%n for a in D for b in D if a!=b)==list(range(1,n))
P=lambda x:(7*x+30)%n
assert [(x,P(x),P(P(x))) for x in (0,14,25,33)]==[(0,30,12),(14,14,14),(25,34,40),(33,33,33)]
assert all(P(P(P(x)))==x for x in D)

route=mins=0
for s,row in rows.items():
 E={(d-s)%n for d in D}
 def a(j):
  j=j%n
  return 1400 if not j else row[min(j,n-j)-1]
 B=[[a(j-i) for j in range(n)] for i in range(n)]
 assert all(sum(r)==0 for r in B)
 assert min(row)>=-700
 C=[sum(a(z-e) for e in E) for z in range(n)]
 assert C[0]==2590 and all(C[z]==1030 for z in E-{0})
 assert all(C[z]>=-1400 for z in set(range(n))-E)
 assert all(a(z)>=84 for z in E-{0})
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

def z_gt(b):
 return F(42**2*21)>(86*b+35)**2
assert z_gt(F(9,5)) and not z_gt(F(37,20))
u=(F(9,5)-F(7,8))/(F(37,20)-F(7,8))
assert (1-u)*F(-1,56)+u*F(3,50)>0
print(f"{route} exact route checks; {mins} positive leading minors; four exact endpoint Grams")

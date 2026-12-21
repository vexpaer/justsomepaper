from fractions import Fraction as F
from itertools import product

n=73
D=(0,16,17,28,36,42,46,49,51)
rows={0:[-147, -238, -10, -29, 108, 138, -91, -181, 113, -140, 114, 206, -131, -281, 85, 141, 93, -71, -205, 45, 57, 153, -242, 120, 33, -234, 105, 148, -44, -169, 101, -134, 177, 40, -269, 139]}
assert sorted((a-b)%n for a in D for b in D if a!=b)==list(range(1,n))
P=lambda x:(2*x+17)%n
orbit=[0]
for _ in range(8): orbit.append(P(orbit[-1]))
assert sorted(orbit)==list(D) and P(orbit[-1])==0

route=mins=0
for s,row in rows.items():
 E={(d-s)%n for d in D}
 def a(j):
  j=j%n
  return 1000 if not j else row[min(j,n-j)-1]
 B=[[a(j-i) for j in range(n)] for i in range(n)]
 assert all(sum(r)==0 for r in B)
 assert min(row)>=-500
 C=[sum(a(z-e) for e in E) for z in range(n)]
 assert C[0]==2000 and all(C[z]==750 for z in E-{0})
 assert all(C[z]>=-900 for z in set(range(n))-E)
 assert all(a(z)>=93 for z in E-{0})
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
 return F(56**2*6)>(57*b+24)**2
assert z_gt(F(39,20)) and not z_gt(F(2))
u=(F(39,20)-F(8,9))/(2-F(8,9))
assert (1-u)*F(-1,72)+u*F(93,1000)>0
assert (route,mins)==(12960,72)
print(f"{route} exact route checks; {mins} positive leading minors; one rational endpoint Gram")

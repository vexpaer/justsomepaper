from fractions import Fraction as F
from itertools import product

n=91
D=(0,8,11,24,28,33,34,70,72,84)
rows={0: [180000, [-15389, -9376, -36301, 8122, -40275, -38165, 22804, 22799, 22788, -16064, 22797, -34598, 16386, -2364, 13868, -4842, 8610, -40818, 22800, -15168, 22800, -28238, -6640, 22800, -24902, 25344, -15122, 22800, -8476, 39760, -58140, -18356, 22800, 22800, -3926, -53290, 30046, -2986, -28414, 18784, 41590, 34270, 4204, -19068, -38054]], 8: [90000, [3496, 2432, 11399, 8113, -3213, -18183, -452, 11401, 32396, -9114, 13252, 30173, 4199, -11890, 11400, 11400, 6037, 7056, -18662, 11400, 1638, -29026, -7865, 1051, 11400, 11400, 11400, 693, 11400, -2821, -36951, -23631, -8268, -22053, -6397, 1582, 2937, 21344, -18790, -12332, -2007, -4543, -31169, -15307, -1325]], 28: [90000, [6025, -36903, -13667, 11401, 11399, 11400, 5519, -15735, -15551, 11045, 31227, 9959, -29179, -25407, 14189, 9790, 11400, -23949, -30920, 11400, 20376, 3870, -11234, -8558, -24044, -10831, 16785, 11400, -9287, -26149, -794, 36281, -6902, -27807, 11400, 3157, -5916, 203, 18678, -8959, -3358, 11400, 15547, 11400, -15101]]}
assert sorted((a-b)%n for a in D for b in D if a!=b)==list(range(1,n))
def orbit(s):
 o=[s]
 while 3*o[-1]%n!=s:o.append(3*o[-1]%n)
 return o
assert [orbit(s) for s in rows]==[[0],[8,24,72,34,11,33],[28,84,70]]
assert sorted(x for s in rows for x in orbit(s))==list(D)

route=mins=0
for s,(scale,row) in rows.items():
 E={(d-s)%n for d in D}
 def a(j):
  j=j%n
  return scale if not j else row[min(j,n-j)-1]
 B=[[a(j-i) for j in range(n)] for i in range(n)]
 assert all(sum(r)==0 for r in B)
 assert 2*min(row)>=-scale
 C=[sum(a(z-e) for e in E) for z in range(n)]
 assert 50*C[0]==107*scale and all(450*C[z]==343*scale for z in E-{0})
 assert all(2*C[z]>=-3*scale for z in set(range(n))-E)
 assert all(20*a(z)>scale for z in E-{0})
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
 return F(216**2*3)>(146*b+63)**2
assert z_gt(F(213,100)) and not z_gt(F(107,50))
u=(F(213,100)-F(9,10))/(F(107,50)-F(9,10))
assert (1-u)*F(-1,90)+u*F(1,20)>0
assert (route,mins)==(18000,270)
print(f"{route} exact route checks; {mins} positive leading minors; three rational endpoint Grams")

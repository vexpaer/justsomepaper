from fractions import Fraction as F
from itertools import product
N=0
for j in range(1,1001):
 s=1+F(j,1000)*F(205363263,10**9)
 t=2*(s**3-s-2)/(s*(s*s-2));c=t*(1-1/s**2);a=t/(2*s);y2=a*(2-a)
 assert 4<t<6 and 0<c<2 and 0<a<2 and y2>0
 assert 4*y2/s**2==c*(2-c)
 R=[[t,0,-a,-a],[0,t,-a,-a],[-a,-a,t,-c],[-a,-a,-c,t]]
 S=[[0,0,1,-1],[0,0,1,-1],[-1,-1,0,2/s],[1,1,-2/s,0]]
 p=[1,1,s,s]
 for i in range(4):
  assert sum(R[i][k]*p[k] for k in range(4))==0
  assert sum(S[i][k]*p[k] for k in range(4))==0
  for k in range(4):
   if i!=k:assert (1+R[i][k])**2+y2*S[i][k]**2==1
 al=(t+c)/2;be=(2*t-c)/(2*(s*s+1));g=2/s**2
 z=[0,0,1,-1];v=[s,s,-1,-1];l=[1,-1,0,0]
 k2=(sum(z[i]*S[i][k]*v[k] for i,k in product(range(4),repeat=2)))**2*y2/(2*(2*s*s+2)*(t+c)*(2*t-c))
 assert 0<k2<1
 scale=(1-k2)*al*be/(al*be+g*g)
 D=[[(t*l[i]*l[k]/2)**2+scale*(al*z[i]*z[k]+be*v[i]*v[k]+g*(z[i]*v[k]-v[i]*z[k]))**2 for k in range(4)] for i in range(4)]
 def add(a,b):return (a[0]+b[0],a[1]+b[1])
 def sub(a,b):return (a[0]-b[0],a[1]-b[1])
 def mul(a,b):return (a[0]*b[0]-y2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
 def div(a,b):assert b[1]==0;return(a[0]/b[0],a[1]/b[0])
 def top(i,k):
  if i<4 and k<4:return F(R[i][k]),F(S[i][k])
  if i>=4 and k>=4:return F(R[i-4][k-4]),-F(S[i-4][k-4])
  if i<4:return -D[i][k-4]/2,F(0)
  return -D[k][i-4]/2,F(0)
 H=[[add(sub(sub(top(i,k),top(i,7)),top(7,k)),top(7,7)) for k in range(7)]for i in range(7)]
 for k in range(7):
  pivot=H[k][k];assert pivot[0]>0 and pivot[1]==0;N+=1
  for i in range(k+1,7):
   for j2 in range(k+1,7):H[i][j2]=sub(H[i][j2],div(mul(H[i][k],H[k][j2]),pivot))
 N+=8+12+2
print('PASS exact independent rational-parameter algebra and LDL checks:',N)

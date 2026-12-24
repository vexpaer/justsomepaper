import sympy as s
from itertools import combinations
from math import comb
def charge_counts(m):
 ev=[(i,j) for i in range(m) for j in range(i+2,m)]
 c1=[0]*m;c2=[0]*m
 def rule(a,b,x,y):
  if b==y:return abs(a-x),b-max(a,x)
  if b<y:return b-a,y-max(b,x)
  return y-x,b-max(y,a)
 for (a,b),(x,y) in combinations(ev,2):
  p=list(range(m))
  def find(i):
   while p[i]!=i:i=p[i]
   return i
  p[find(a)]=find(b);p[find(x)]=find(y)
  if any(find(i)==find(i+1) for i in range(m-1)):continue
  z=max((rule(a,b,x,y),rule(m-1-b,m-1-a,m-1-y,m-1-x)),key=lambda q:(q[1]>=2,q[0]))
  (c2 if z[1]>=2 else c1)[z[0]]+=1
 return c1,c2
print(charge_counts(8))
t=s.symbols('t');x=s.symbols('x')
def bern(poly,lo,hi,depth=0):
 p=s.Poly(s.expand(poly.subs(x,lo+(hi-lo)*t)),t);deg=p.degree()
 if p.is_zero:return 1
 coeff=[p.nth(i) for i in range(deg+1)]
 B=[sum(coeff[j]*s.Rational(comb(i,j),comb(deg,j)) for j in range(i+1)) for i in range(deg+1)]
 if min(B)>=0:return 1
 if depth==12:return 0
 if s.Poly(p,t).eval(s.Rational(1,2))<0:return 0
 mid=(lo+hi)/2
 l=bern(poly,lo,mid,depth+1)
 if not l:return 0
 r=bern(poly,mid,hi,depth+1)
 return l+r if r else 0
c1,c2=charge_counts(8)
for n in range(31,42):
 q=s.Rational(2,n-2);aa=(x-2)/(n-2);bb=((n-x)/2-2)/(n-2);q2=(n+x-4)/(n-2)**2
 assert all((8-l-q*c1[l]-q2*c2[l]).subs(x,n)>=0 for l in range(2,8))
 count=0
 for lo,hi,neg in [(s.Rational(n,3),s.Rational(n-4),False),(s.Rational(n-4),s.Rational(n),True)]:
  vals=[]
  for l in range(2,8):
   other=(-q)**l+(2*bb+q)**l if neg and l%2 else 2*bb**l
   vals.append((8-l-q*c1[l]-q2*c2[l])*(1+aa**l+(n-4)*(-q)**l+other)/n)
  ub=1-sum(vals);gap=s.Rational(s.prod(n-j for j in range(8)),n**8)-(s.Rational(n-2,n))**7*ub
  b=bern(s.expand(gap),lo,hi)
  if not b:count=0;break
  count+=b
 assert count==2;print(n,count,flush=True)
n=s.symbols('n');d=2;m=8;q=d/(n-d);a=(n-d*(d+1))/((d+1)*(n-d))
# Earlier no-reversal charging counts, independently enumerate with same rules.
ev=[(i,j) for i in range(m) for j in range(i+2,m)]
c=[0]*m
for (u,v),(x,y) in combinations(ev,2):
 p=list(range(m))
 def find(i):
  while p[i]!=i:i=p[i]
  return i
 p[find(u)]=find(v);p[find(x)]=find(y)
 if any(find(i)==find(i+1) for i in range(m-1)):continue
 l=abs(u-x) if v==y else (v-u if v<y else y-x);c[l]+=1
assert c==[0,0,75,52,32,16,5,0]
assert all((m-l)*(42-d)>=d*c[l] for l in range(2,m))
ub=1-sum(((m-l)-q*c[l])*(1+(d*d-1)*a**l+(n-d*d)*(-q)**l)/n for l in range(2,m))
gap=s.factor(s.prod(n-j for j in range(m))/n**m-(1-d/n)**(m-1)*ub)
num,den=s.fraction(gap)
assert all(v>=0 for v in s.Poly(s.expand(num.subs(n,t+42)),t).all_coeffs())
assert all(v>=0 for v in s.Poly(s.expand(den.subs(n,t+42)),t).all_coeffs())
print('Order eight tail n>=42 exact:',gap)

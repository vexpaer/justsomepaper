from fractions import Fraction as F
import math,ast,json,itertools
from pathlib import Path
import sympy as S
# Coordinate-free symbolic identity using trace -1, det1 matrix
a,b,c,x,y,z,w=S.symbols('a b c x y z w')
A=S.Matrix([[a,b],[c,-1-a]]);u=S.Matrix([x,y]);v=S.Matrix([z,w]);I=S.eye(2)
om=lambda u,v:u[1]*v[0]-u[0]*v[1]
Q=lambda u:om(u,A*u)/6
BQ=lambda u,v:S.expand(Q(u+v)-Q(u)-Q(v))
red=lambda expr:S.rem(S.expand(expr),a*a+a+b*c+1,a)
assert red(BQ((I+2*A)*u,v)-om(u,v)/2)==0
assert red(Q(-2*A*A*u)-4*Q(u))==0
print('symbolic general determinant-one trace-minus-one square completion PASS')
# Independent exact signed gauss sums via cyclotomic division
ncheck=0
for X in [5,7,11,13,17,19,25,35,49,55,65,77,85,121]:
 inv=pow(6,-1,X);hist=[0]*X
 for i in range(X):
  for j in range(X):hist[inv*(i*i+i*j+j*j)%X]+=1
 t=S.Symbol('t');cyclo=S.Poly(S.cyclotomic_poly(X,t),t)
 for k in range(1,33):
  h=[0]*X
  for i,n in enumerate(hist):h[(k*i)%X]+=n
  d=math.gcd(k,X);eta=1 if (X//d)%3==1 else -1
  h[0]-=X*d*eta
  assert S.Poly.from_list(h[::-1],gens=t).rem(cyclo).is_zero;ncheck+=1
print('exact cyclotomic sums',ncheck)
# separate exact census by trial division of m-1,m+1; all coprime prime-power assignments
def pp(n):
 out=[];p=2
 while p*p<=n:
  q=1
  while n%p==0:n//=p;q*=p
  if q>1:out.append(q)
  p+=1
 if n>1:out.append(n)
 return out
def eta(x):return 1 if x%3==1 else -1
old=[(100000,[61987,-17956,50845,5345,1550,-2552,-287,1266,502,-561,-475,176,341,2,-191,-44,81])]
for n in [24,32,48,64]:
 L,b,c=ast.literal_eval(Path(f'old_coeff{n}.txt').read_text());old.append((L,c))
orig=(100000,[59874,-49804,60285,-1016,24302,-2150,8861,1668,-1695,-1158,468,773,-59,-517,-110,338,192,-184,-205,61,162,4,-110,-23,82,36,-61,-54,27,52,6,-26,-15])
opt=[(r['L'],r['coef']) for r in json.load(open('opt.json'))]
coefs=old+[orig]+opt
def clears(m,X,c):
 L,cs=c;return L*m*(X-eta(X))>cs[0]*X*X+sum(a*X*math.gcd(k,X)*eta(X//math.gcd(k,X)) for k,a in enumerate(cs[1:],1))-sum(cs)
count=elig=all53=0;oldcnt=origcnt=union=0;rem=[];individual=[0]*len(coefs);finite=0
for m in range(4,20001,2):
 vs=pp(m-1)+pp(m+1);d=m*m-1
 for mask in range(1,1<<len(vs)):
  X=math.prod(v for i,v in enumerate(vs) if mask>>i&1)
  if not m+3<=X<3*(m-1):continue
  Y=d//X
  if any( (((X+s)//2)+((X+s)//2)%2)*(X+Y)>=2*m*m for s in [-1,1]):continue
  count+=1
  if X%3==0 or (m*m+X+Y-1)//(X+Y)>(X+2)//3:continue
  elig+=1
  q=[clears(m,X,r) for r in coefs]
  for j,z in enumerate(q):individual[j]+=z
  oldcnt+=any(q[:len(old)]);origcnt+=q[len(old)];union+=any(q)
  if 3*X<=5*m:assert q[len(old)];all53+=1
  if not any(q):rem.append((m,X,Y))
print('qual',count,'eligible',elig,'old',oldcnt,'original',origcnt,'union',union,'covered',count-elig+union,'remaining',len(rem),'all53',all53,'individual',individual)
print('min remaining',rem[:10])
assert (count,elig,oldcnt,origcnt,all53)==(4819,1644,708,1488,1142)
print('thresholds/cutoffs')
for L,c in [orig]+opt:
 a=F(L,c[0]);# asymptotic threshold; all x/m<=5/3 cutoff
 lead=3*L-5*c[0];tail=5*sum(k*abs(z) for k,z in enumerate(c) if k)+3*L
 print(len(c)-1,float(a),tail//lead+1)
Path('residual.json').write_text(json.dumps(rem))

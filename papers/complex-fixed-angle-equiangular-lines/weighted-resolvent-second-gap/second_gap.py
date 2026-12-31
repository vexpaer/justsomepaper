from fractions import Fraction as F
from itertools import combinations,product,permutations
import sympy as s
# two reversal transfer formula identities using symbolic algebra
t,x,y,u,v=s.symbols('t x y u v')
a,b,c=s.symbols('a b c');A=1+t;cc=(1-t)/(1+t)
sol=s.solve([(1+t)*a-1+2*t*b,(1+t)*b-x*(1-2*t*a)-2*t*a+2*t*c,(1+t)*c-y*(x*(1-2*t*a)-2*t*b)-2*t*b],[a,b,c])
r=s.factor((y*(x*(1-2*t*a)-2*t*b)-2*t*c).subs(sol))
N=9*t**3*x*y-4*t**3*x-4*t**3*y+8*t**3-11*t**2*x*y+4*t**2*x+4*t**2*y+3*t*x*y-x*y
D=8*t**3*x*y-4*t**3*x-4*t**3*y+9*t**3-4*t**2*x-4*t**2*y+11*t**2+3*t+1
assert s.cancel(r+N/D)==0
expr=(x*y*(1-3*t)*D+(1+3*t)*N).subs({x:1-u,y:1-v})
expect=4*t**2*(2-u-v)*(u+v-u*v)+8*t**3*(2*u**2*(1-v)+2*v**2*(1-u)+u*v*(2-u-v+u*v))+12*t**4*(u+v-u*v)*(2*u*v-u-v+2)
assert s.expand(expr-expect)==0
# one reversed edge
B=(x*(1-t)+2*t)/((1+t)**2+4*t*t*(1-x));Aa=(1-2*t*B)/(1+t)
r1=s.cancel(x*(1-2*t*Aa)-2*t*B)
r1e=((5*t*t-2*t+1)*x-4*t*t)/(5*t*t+2*t+1-4*t*t*x)
assert s.cancel(r1-r1e)==0
assert s.cancel(r1.subs(x,cc)-(1-3*t)/(1+3*t))==0
deriv=4*t*t*(1+t)**2*(t*t*(5*x*x-8*x+5)+2*t*(1-x*x)+x*x+1)/(x*x*(1-t)**2*(5*t*t+2*t+1-4*t*t*x)**2)
assert s.cancel(s.diff(r1/(cc**2*x),x)-deriv)==0
# five-block exact rational resolvent
T5=s.Matrix([[0,-1,1,1,-1],[1,0,1,1,-1],[-1,-1,0,1,1],[-1,-1,-1,0,1],[1,1,-1,-1,0]])
assert T5*s.Matrix([-1,1,-1,1,-1])==s.zeros(5,1)
Q5=s.cancel((s.ones(1,5)*(s.eye(5)-t*T5).inv()*s.ones(5,1))[0])
assert s.cancel(Q5-(5+42*t*t+t**4)/(1+10*t*t+5*t**4))==0
# exact series via symbolic independent expansions
assert s.series(s.atanh(t*Q5)-5*s.atanh(t),t,0,7).removeO()==32*t**3+480*t**5
print('PASS 8 symbolic identities')
# explicit cross Ferrers three-row residual at arbitrary r
checks=0
def ck(v):
 global checks
 assert v;checks+=1
def cyc(T):
 return sum(T[i][j]==T[j][k]==T[k][i] for i,j,k in combinations(range(len(T)),3))
def trans(n):return [[int(i<j)-int(i>j) for j in range(n)]for i in range(n)]
for r in range(3,30):
 for p in range(r-2):
  U=trans(r);U[p][p+2]=-1;U[p+2][p]=1
  V=trans(r)
  for row in range(p,p+3):
   W=[[int(i<j) for j in range(r)] for i in range(r)]
   for i in range(p,p+3):W[i][p+1]=int(i==row);W[i][p+2]=int(i!=row)
   ck([sum(w) for w in W]==[(sum(u)+r-1)//2 for u in U]);ck([sum(W[i][j] for i in range(r)) for j in range(r)]==list(range(r)))
   T=[[0 for _ in range(2*r)] for _ in range(2*r)]
   for i,j in product(range(r),repeat=2):
    T[2*i+1][2*j+1]=U[i][j];T[2*i][2*j]=V[i][j]
    T[2*i+1][2*j]=2*W[i][j]-1;T[2*j][2*i+1]=-T[2*i+1][2*j]
   d=[(-1)**(i+1) for i in range(2*r)]
   ck(all(sum(T[i][j]*d[j] for j in range(2*r))==1 for i in range(2*r)))
   ck(cyc(T)==4)
   # all altered entries live in block starting at plus position 2p+1 through +4
   I=list(range(2*p+1,2*p+6))
   ck(all(T[i][j]==(int(i<j)-int(i>j)) for i,j in product(range(2*r),repeat=2) if not(i in I and j in I)))
   B=[[T[i][j] for j in I]for i in I]
   target=T5.tolist()
   ck(any(all(B[i][j]==sgn*target[q[i]][q[j]] for i,j in product(range(5),repeat=2)) for q in permutations(range(5)) for sgn in [-1,1]))
print('PASS',checks,'exact construction/classification checks')

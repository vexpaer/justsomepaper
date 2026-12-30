"""Second exact interval cover using unexpanded scalar expressions and rational scalar checks."""
from fractions import Fraction as F
from math import isqrt,comb
import json
b=F(9,8); c=F(87,20);p=1+b
K=4*c*p/(p+c); U=37-3*b-K
assert U==F(57839,2072)
assert c>=p and 1<=b<=c
assert -8*p+4*(b*b-1)<0 and -8*p+2*K+8*(b*b-1)<0
assert 16*p-4*(p+c)>0 and 36-4*b-c<U
n=1+3*b-c;d1=n+4*(c-b)-2*b;d4=2*n+4*(c-b)
assert n>=0 and 2*c/3*max(3/d1,2/d1+2/d4)<1
k=(c*c-p*p)/(2*c);L=F(3,5)
assert p+c-2*k*L>0 and 3+3*b-c-2*k*L>0
assert 36-4*b-c+max(0,(8*c-32-4*k)*L+8*L**2)<U
assert 2+F(72,25)+16*F(141422,100000)<U and F(141422,100000)**2>2
assert 26+2*F(4,5)**2<U and 36-9*b<U and F(279,10)<U
assert max(16*b-16,4*b+4*c-12)<32*b
assert 32-c<U and b*(4*c-28)-12<0
# independent weights and endpoint
lo=F(7476743906,10**10);hi=F(7476743907,10**10)
assert lo**4<F(5,16)<hi**4
ell=F(1612,10**6);eta=F(819,10**6)
w=[1+ell*(v-U/80)+eta*(F(i==0)-F(5,16)) for i,v in enumerate((0,1,0,-b,-c))]
assert min(w)>0
D=[F(16,5)-1/w[0]]+[-1/q for q in w[1:]]
assert all(D[i]>D[i+1] for i in range(4))
def H(x):return sum(D[i]*comb(4,i)*x**(4-i)*(1-x)**i for i in range(5))
for eps,lim in [(F(0),F(572,10**6)),(F(1,10**7),F(264,10**6)),(F(15,10**8),F(110,10**6)),(F(18,10**8),F(18,10**6))]:
 z=min(w)*H(lo-eps)/(ell*(1+c)/5)
 print('sigma',float(eps),float(z));assert z>lim
# integer unexpanded outward bound, scale^2 units; 40 times witness
S=1<<17;SS=S*S;target=5582*SS
def sqdist(lo,hi):return 0 if lo<=0<=hi else min(lo*lo,hi*hi)
def cover():
 st=[(0,S,0,S,0,S,0,S)];counts=[0]*4;nodes=0;minmargin=10**40
 while st:
  nodes+=1;assert nodes<=8_000_000
  xl,xh,yl,yh,ul,uh,vl,vh=st.pop()
  if ul>xh or vl>yh:counts[3]+=1;continue
  xl=max(xl,ul);yl=max(yl,vl);uh=min(uh,xh);vh=min(vh,yh)
  box=(xl,xh,yl,yh,ul,uh,vl,vh)
  z=(5*S-2*xl-2*yl)**2
  a=sqdist(S-2*xh+2*yl,S-2*xl+2*yh)
  r=5*SS-2*(xh*xh+yh*yh)
  rq=5*SS-2*(uh*uh+vh*vh)
  v=2*(max(0,ul*(2*S-ul)-xh*xh)+max(0,vl*(2*S-vl)-yh*yh))
  C=(S-uh)*(S-vh)
  t1=(S-vl)*(xh-ul);t2=S*(yh-vl);q=isqrt(t1*t2);q+=q*q<t1*t2
  d=C-2*(t1+t2+2*q)
  D=1515*SS+80*z-174*a-160*r-160*rq-200*v
  B=1515*SS+40*z-174*a-160*rq-360*v-320*C
  H=1515*SS+85*z-174*a-180*r-160*rq-180*v-320*C-360*d
  for i,bb in enumerate((D,B,H)):
   if 5*bb<=target:counts[i]+=1;minmargin=min(minmargin,target-5*bb);break
  else:
   widths=[box[i+1]-box[i] for i in range(0,8,2)];assert max(widths)>1,(box,D,B,H)
   i=2*widths.index(max(widths));m=(box[i]+box[i+1])//2
   st.extend((box[:i]+(m,)+box[i+1:],box[:i+1]+(m,)+box[i+2:]))
 assert nodes+1==2*sum(counts)
 print(json.dumps(dict(status='PASS',nodes=nodes,leaf_types=counts,minimum_margin=minmargin,scale=S)))
cover()

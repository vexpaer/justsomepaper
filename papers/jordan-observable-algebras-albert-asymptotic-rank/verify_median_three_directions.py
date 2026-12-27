"""Numerical cross-check of the large-perimeter angular argument.

Enumerate constrained planar minimizers via triangle equilibrium or a
boundary edge, and independently maximize cosine-weighted support on
a circle using its analytic breakpoints. This is not a proof.
"""
import cmath,itertools,math,random
P=math.pi
EPS=2e-10
def circle_force(a,b,c,w):
 L=a+b+c
 xs=[0,a,a+b]
 boundaries=sorted({0,L,*((x+p)%L for x in xs for p in [P,-P])})
 def sample(x):return sum(v*math.cos(min(abs(x-y),L-abs(x-y),P)) for y,v in zip(xs,w))
 out=max(map(sample,boundaries))
 for s,t in zip(boundaries,boundaries[1:]):
  m=(s+t)/2
  coeff=sum(v*cmath.exp(1j*(y+j*L)) for y,v in zip(xs,w) for j in [-1,0,1] if abs(m-y-j*L)<P)
  x=cmath.phase(coeff)
  for phase in [x-2*P,x,x+2*P,x+4*P]:
   if s<=phase<=t:out=max(out,sample(phase))
 return max(out,0)
def planar(a,b,c,w):
 lo=math.inf
 for A,B,C,u,v,z in [(a,b,c,*w),(b,c,a,w[1],w[2],w[0]),(c,a,b,w[2],w[0],w[1])]:
  V=u+v*cmath.exp(1j*A);lo3=2*P-C;hi3=A+B
  if lo3>hi3+EPS:continue
  out=[lo3,hi3]
  phi=cmath.phase(V)+P
  if lo3<=phi<=hi3:out.append(phi)
  lo=min(lo,*(abs(V+z*cmath.exp(1j*t)) for t in out))
 if all(w[i]<=sum(w)-w[i] for i in range(3)):
  a0,b0,c0=[math.acos(max(-1,min(1,(w[k]**2-w[i]**2-w[j]**2)/(2*w[i]*w[j])))) for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]]
  if a0<=a+EPS and b0<=b+EPS and c0<=c+EPS:lo=0
 return lo
rng=random.Random(619)
count=0; maxgap=0
for hs in itertools.product(range(1,13),repeat=3):
 if sum(hs)<=24:continue
 a,b,c=[P*x/12 for x in hs]
 for w in list(itertools.product([1,2,4,7],repeat=3))+[tuple(math.exp(rng.uniform(-4,4)) for i in range(3))]:
  x,y=planar(a,b,c,w),circle_force(a,b,c,w)
  assert x<=y+2e-8,(hs,w,x,y)
  maxgap=max(maxgap,y-x);count+=1
print(count,maxgap)

from affine17 import *
from random import Random
r=Random(17917);cnt=0
for it in range(5000):
 x=F(r.randrange(-1000,1001),100);y=F(r.randrange(-1000,1001),100)
 a,b,c,d=[F(r.randrange(-1000,1001),1000)for _ in range(4)]
 e,f,g,h=[F(r.randrange(-1000,1001),1000)for _ in range(4)]
 d=abs(d);h=abs(h)
 s=A(x,a,b,d);t=A(y,e,f,h)
 X,Y,u,v=[F(r.randrange(-100,101),100) for _ in range(4)]
 ss=x+a*X+b*Y+d*u;tt=y+e*X+f*Y+h*v
 def chk(z,z0):
  global cnt
  assert abs(z0-z.a-z.b*X-z.c*Y)<=z.d,(z0,z.a,z.b,z.c,z.d)
  cnt+=1
 chk(s,ss);chk(t,tt);chk(s+t,ss+tt);chk(s-t,ss-tt);chk(s*t,ss*tt)
 for n in (2,3,4,5,8):chk(s**n,ss**n)
 if t.lower>0:chk(s/t,ss/tt)
 chk(amax(s,t),max(ss,tt));chk(amin(s,t),min(ss,tt))
 if s.lower>0:
  z=asqrt(s);l=z.a+z.b*X+z.c*Y-z.d;h=z.a+z.b*X+z.c*Y+z.d
  assert h>=0 and h*h>=ss and (l<=0 or l*l<=ss);cnt+=1
print('exact affine arithmetic audit',cnt)

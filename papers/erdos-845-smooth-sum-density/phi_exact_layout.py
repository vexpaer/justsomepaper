from fractions import Fraction as F
from sys import argv
C=(F(1),F(1)); xr=(F(-1,2),F(1,2))
xl=(F(1,2),F(0))
def sc(x,t):return(x[0]*t,x[1]*t)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sign(a,b):
 if not a:return (b>0)-(b<0)
 if not b or (a>0)==(b>0):return (a>0)-(a<0)
 s=(a*a>5*b*b)-(a*a<5*b*b)
 return s if a>0 else -s
def le(x,y):return sign(y[0]-x[0],y[1]-x[1])>=0
def layouts(xs,H):
 es=[0]*len(xs);P=1;rows=[]
 for j in range(1,H+1):
  P*=3;out=[]
  for i,x in enumerate(xs):
   e=es[i]
   while le(x,(P*F(2)**(e-1),F(0))):e-=1
   y=P*F(2)**e;Q=4 if le((2*y,F(0)),mul(C,x)) else 2
   out.append((e,1<<(es[i]-e),Q))
   es[i]=e
  rows.append(out)
 return rows
if __name__=='__main__':
 H=int(argv[1]);m=int(argv[2]) if len(argv)>2 else 3
 xs=[xr,xr,xl]+[add(sc(xl,F(m+1-k,m+1)),sc(xr,F(k,m+1))) for k in range(1,m+1)]
 print(H,len(xs));last=0
 for row in layouts(xs,H):
  ref=min(x[0] for x in row)
  print(1<<(last-ref),*[j for e,r,q in row for j in (1<<(e-ref),r,q)])
  last=ref

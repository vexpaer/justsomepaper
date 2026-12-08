from fractions import Fraction as F
from sys import argv
from phi_exact_layout import layouts,sc,add,C,xr,xl,le

if __name__=='__main__':
 H,T,cap=map(int,argv[1:]); Q0=1<<40; Ncap=200
 xs=[xr,xr,xl]+[add(sc(xl,F(4-k,4)),sc(xr,F(k,4))) for k in range(1,4)]
 row=layouts(xs,T)
 # Any run of 24 rotations hits the positive-drift arc at least twice.
 x=F(1);a=[]
 for j in range(24):
   x*=3
   while x>=2:x/=2
   a.append(x)
 a.sort(); aa=a+[2*y for y in a]
 gap=max(aa[j+2]/aa[j] for j in range(24))
 assert gap==F(2187,2048) and le((gap,F(0)),sc(C,F(1,3)))
 def tail(n):
   return Q0>>max(0,(3*n-6)//20)
 # Future death probability upper bounds; one-sided rounding every step.
 B={}; d=[[tail(n) for n in range(Ncap+1)] for _ in xs]
 for j in range(T,0,-1):
  if j<=H:B[j]=d
  e=[]
  for i,(_,r,q) in enumerate(row[j-1]):
   old=d[i];v=[Q0]+[0]*(Ncap-1)+[tail(Ncap)]
   for n in range(1,Ncap):
    z,b=divmod(r*(n-1)+q,3)
    c0=old[z] if z<Ncap else tail(Ncap)
    c1=old[z+1] if z+1<Ncap else tail(Ncap)
    v[n]=((3-b)*c0+b*c1+2)//3
   e.append(v)
  d=e
 # right survival upper from exact finite marginal count; low bound on left survival
 # 1-B[0][L][1], both conditioned on the given r2 first row.
 v=[0,1];P=1; h=min(220,T)
 for j in range(h):
  _,r,q=row[j][0];u=[0]*(4*len(v)+8)
  for n in range(1,len(v)):
   if v[n]:
    z,b=divmod(r*(n-1)+q,3)
    u[z]+=(3-b)*v[n];u[z+1]+=b*v[n]
  while not u[-1]:u.pop()
  u[0]=0;v=u;P*=3
 delta=(Q0-d[2][1])-(Q0*sum(v)+P-1)//P
 print(H,len(xs),cap,Ncap,Q0,delta)
 last=0
 for j,rr in enumerate(row[:H],1):
   ref=min(x[0] for x in rr)
   print(1<<(last-ref),*[j for e,r,q in rr for j in (1<<(e-ref),r,q)])
   for v in B[j]:print(*v)
   last=ref


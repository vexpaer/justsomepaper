"""Exact interval cover of parametrized three-site witnesses, b=9/8,c=87/20.
Derived from Ma 300f33e65b08db7c2a0280395b64869b9f3a7073 (three.md);
new coefficients, endpoint bounds, and independent scalar checks.
"""
from math import isqrt
import json
S=1<<18; SS=S*S
# compare 40*Psi <= 40*(11149/400), equivalently 400*poly<=445960
BOUND=445960*SS
CAP=16_000_000
def upper_sqrt(n):
 t=isqrt(n);return t+int(t*t<n)
def cover():
 stack=[(0,S,0,S,0,S,0,S)]; count=[0,0,0,0]; total=0; margin=10**40; depth=0
 while stack:
  total+=1;depth=max(depth,len(stack));assert total<CAP
  x,X,y,Y,u,U,v,V=stack.pop()
  if u>X or v>Y: count[3]+=1;continue
  x,y,U,V=max(x,u),max(y,v),min(U,X),min(V,Y)
  box=(x,X,y,Y,u,U,v,V)
  g=max(0,u*(2*S-u)-X*X)+max(0,v*(2*S-v)-Y*Y)
  j=U*U+V*V;k=(U+V)*S-U*V
  m=max(-904*a*S-2296*b*S+2032*a*b for a in (x,X) for b in (y,Y))
  D=1741*SS+m-56*(x*x+y*y)+320*j-400*g
  B=1221*SS-104*x*S-1496*y*S-536*(x*x+y*y)+1712*X*Y+320*(j+k)-720*g
  a1=(S-v)*(X-u);a2=S*(Y-v)
  H=1086*SS-1004*x*S-2396*y*S+4*(X*X+Y*Y)+2072*X*Y+320*j+680*k-360*g+720*(a1+a2+2*upper_sqrt(a1*a2))
  for i,val in enumerate((D,B,H)):
   if 400*val<=BOUND:
    count[i]+=1;margin=min(margin,BOUND-400*val);break
  else:
   widths=[X-x,Y-y,U-u,V-v];assert max(widths)>1,(box,D,B,H)
   idx=2*widths.index(max(widths));mid=(box[idx]+box[idx+1])//2
   stack.append(box[:idx]+(mid,)+box[idx+1:])
   stack.append(box[:idx+1]+(mid,)+box[idx+2:])
 assert total+1==2*sum(count) and margin>=0
 return dict(status='PASS',scale=S,threshold='27.8725',nodes=total,leaf_types=count,minimum_margin=margin,max_stack=depth)
if __name__=='__main__':print(json.dumps(cover()))

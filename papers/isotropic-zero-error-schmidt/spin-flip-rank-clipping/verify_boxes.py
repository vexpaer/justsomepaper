from fractions import Fraction as F
from collections import Counter
from time import perf_counter
beta=(1/F('2.183')-1/F('2.398'))/(1/F('2.021')-1/F('2.183'))
N,M=beta.numerator,beta.denominator
L=16384;L2=L*L
target=F(3308,100)
gamma=(1/F('2.183')-1/F(4))/(1/F('2.021')-1/F('2.183'))
GN,GM=gamma.numerator,gamma.denominator
# m sorted all >=0
Z=[(1,)+tuple((-1)**((x>>j)&1) for j in range(3)) for x in range(8)]
def certify(target):
 T=target.numerator;U=target.denominator
 stack=[((0,)*4,(5*L,)*4)];cnt=Counter();max_depth=0;worst=None
 while stack:
  lo,hi=stack.pop();cnt['nodes']+=1
  a=list(lo);b=list(hi)
  # sorted intervals
  for i in range(2,-1,-1):a[i]=max(a[i],a[i+1])
  for i in range(1,4):b[i]=min(b[i],b[i-1])
  for j,cap in enumerate([5,8,9,12]):
   total=sum(a[:j+1])
   if total>cap*L:break
   for i in range(j+1):b[i]=min(b[i],cap*L-total+a[i])
  else:
   if any(x>y for x,y in zip(a,b)):cnt['empty']+=1;continue
   low=sum(x*x for x in a);high=min(36*L2,sum(x*x for x in b))
   if low>high:cnt['empty']+=1;continue
   # x=sqrt(A4) lower from 856/25 + (32/25)x + (18/25)x²
   l=0;r=2*L
   while l<r:
    mid=(l+r+1)//2
    if 856*L2+32*L*mid+18*mid*mid<=25*low:l=mid
    else:r=mid-1
   l=max(l,sum(a)-9*L,0); A4=l*l
   # Exact tangent certificates: theta=p/q, J<= (1-theta)b + theta a + theta² b0²/(4(gamma-theta c)).
   # Try pre-sampled theta incl 1, chosen by lower x (tangent is valid for ANY theta).
   bounds=[(GM*high-GN*A4,GM)]
   q=256
   p0=(2*GN*l*q*25)//(GM*(32*L+36*l))
   for p in (q,p0,p0+2):
    den=25*q*GN-18*p*GM
    if p<0 or den<=0:continue
    bnd=high if p<=q else low
    # theta²(32/25)²/(4(gamma-theta*18/25)) = p²*256*GM/(25*q*den)
    numerator=(((q-p)*bnd*25+856*p*L2)*den+256*p*p*GM*L2)
    denominator=25*q*den
    bounds.append((numerator,denominator))
   nJ,dJ=min(bounds,key=lambda x:F(x[0],x[1]))
   if U*nJ<=T*dJ*L2:cnt['A1']+=1;continue
   # odd diagonal A1-A3<=34
   if U*(GM*(N*34*L2-(N-M)*low)-M*GN*A4)<=T*M*GM*L2:cnt['odd']+=1;continue
   abslo=[]
   for z in Z:
    mi=sum((a[i] if z[i]>0 else -b[i]) for i in range(4))
    ma=sum((b[i] if z[i]>0 else -a[i]) for i in range(4))
    abslo.append(max(0,mi,-ma))
   abslo.sort()
   G=sum(x*x for x in abslo[:3])+sum(max(0,x-8*L)**2 for x in abslo[3:])
   if U*(8*M*nJ-dJ*N*G)<=T*8*M*dJ*L2:cnt['spectral']+=1;continue
   widths=[b[i]-a[i] for i in range(4)];i=max(range(4),key=lambda i:widths[i])
   if widths[i]==0:
    print('UNRESOLVED',a,high/L2,G/(8*L2),cnt,flush=True);return False,cnt
   mid=(a[i]+b[i])//2
   # continuous boxes closed intervals: use overlap at split, if width==1 need higher precision
   if mid==a[i]:
    print('UNRESOLVED small',a,b,high/L2,G/(8*L2),cnt,flush=True);return False,cnt
   left=b.copy();left[i]=mid;right=a.copy();right[i]=mid
   stack.append((tuple(right),tuple(b)));stack.append((tuple(a),tuple(left)));continue
  cnt['empty']+=1
 return True,cnt
if __name__=='__main__':
 t=perf_counter();ok,counts=certify(target); assert ok; assert counts=={'nodes':606601,'spectral':302292,'A1':786,'odd':223}; assert counts['nodes']==2*(counts['spectral']+counts['A1']+counts['odd'])-1; print(beta,(ok,counts),perf_counter()-t,flush=True)

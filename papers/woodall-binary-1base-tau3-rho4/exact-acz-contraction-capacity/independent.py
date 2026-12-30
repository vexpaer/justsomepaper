from itertools import combinations,product
from functools import lru_cache
P=list(combinations(range(4),2))
op=[tuple(i for i in range(4) if i not in p) for p in P]
def parts(n, lo=0, count=4):
 if count==0:
  yield ();return
 for a in range(lo,n//count+1):
  for tail in parts(n-a,a,count-1):yield (a,)+tail
def lb(t,y):return max(0,(4-y)*t,4*t-5*y)
def check(m,q):
 N=4*m-6; C=m-4; R=3*(m-1)
 total=passed=states=0; survivors=[]
 for z in ([0] if not q else [1]+list(range(4,N+1))):
  for cq in range(0,min(C,1+z//4)+1 if z>=4 else 1):
   for a in parts(N-z):
    if any(0 < z+x < 4 and z+x !=1 for x in a) or (not z and min(a)==0):continue
    if z==1 and max(a)==0:continue
    if not z and max(a)==1:continue
    if sum(a)+z-cq-C>R:continue
    if z and sum(a)+z+cq+5>5*m:continue
    if not z and sum(a)+8>5*m:continue
    for c in product(*(range(0,min(x,1+(x+z)//4-cq,C)+1) if x+z>=4 else (0,) for x in a)):
     if sum(c)+cq>C or sum(a)+z-sum(c)-cq>R:continue
     tw=[x+cx-(0 if z else 1) for x,cx in zip(a,c)]
     tq=z+cq-1 if z else 0
     if min(tw)<0:continue
     sizes=(*a,z);masks=[mask for mask in range(0,32) if all(sizes[i]>0 for i in range(5) if mask>>i&1)]
     cap=[]
     for mask in masks:
      rem=5*sum(x for i,x in enumerate(sizes) if mask>>i&1)
      if z:rem-=lb(tq,0 if mask&16 else z)
      for i,t in enumerate(tw):
       y=(0 if mask>>i&1 else a[i])+(0 if mask&16 else z)
       req=lb(t,y)
       # For Q selected alone, W_i private sinks outside T(Q) and a_i>0,
       # scarcity g(W_i\Q)<=-1 implies at least one Q arc.
       if z and mask&16 and not (mask>>i&1) and a[i]>0:req=max(req,1)
       rem-=req
      cap.append(rem)
     if min(cap)<0:continue
     avail=N-z-sum(a);rc=C-cq-sum(c)
     choices=[]
     for i,j in op:
      low=max(0,3-a[i]-a[j]-z)
      aa=[]
      # NO cap or relaxed contraction: all pair sizes and exact c2 distribution
      for e in range(low,avail+1):
       for ce in range(min(rc,e)+1):
        t=e+ce+(1 if z else 2)
        dem=[]
        for mask in masks:
         y=1+e+(0 if mask>>i&1 else a[i])+(0 if mask>>j&1 else a[j])+(0 if mask&16 else z)
         full=(mask>>i&1 or not a[i]) and (mask>>j&1 or not a[j]) and (mask&16 or not z)
         base=int(bool(full))*(1 if z else 2)
         req0=max(lb(t,y),base)
         req1=max(lb(t,y-e),base)-5*e
         dem.append(max(req0,req1))
        if all(x<=y for x,y in zip(dem,cap)):aa.append((e,ce,tuple(dem)))
      if not aa:break
      choices.append(aa)
     if len(choices)!=6:continue
     total+=1;choices.sort(key=len)
     @lru_cache(None)
     def go(i,remain,cc,capac):
      nonlocal states
      states+=1
      if i==6:
       # unassigned vertices have mask size <=1; all their outgoing arcs
       # go to sinks outside the disjoint private+core lists.
       if cc>remain:return False
       used=avail-remain;pc=rc-cc
       tleft=5*m-(sum(tw)+tq+used+pc+6*(1 if z else 2))
       return tleft>=0 and (remain==0 or (tleft>=5 and 5*remain<=4*tleft))
      for e,ce,dem in choices[i]:
       if e<=remain and ce<=cc and all(x<=y for x,y in zip(dem,capac)):
        if go(i+1,remain-e,cc-ce,tuple(y-x for x,y in zip(dem,capac))):return True
      return False
     if go(0,avail,rc,tuple(cap)):
      passed+=1;survivors.append((z,cq,a,c))
 print('M',m,'Q',q,'total',total,'passed',passed,'states',states,flush=True)
 print(survivors[:10],flush=True)
 return survivors
if __name__=='__main__':
 for m in (5,6):
  for q in (False,True):check(m,q)

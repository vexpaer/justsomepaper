from itertools import combinations,product
P=list(combinations(range(4),2))
op=[tuple(i for i in range(4) if i not in p) for p in P]
def parts(n, lo=0, count=4):
    if count==0:
        yield ()
        return
    for a in range(lo,n//count+1):
        for tail in parts(n-a,a,count-1):
            yield (a,)+tail
def lb(t,y): return max(0,(4-y)*t,4*t-5*y)
# independent relaxation: private pair contractions c2 dropped (weaker demands);
# retain triple and common-core contractions explicitly.
def check(m,q):
    N=4*m-6; C=m-4; R=3*(m-1)
    total=passed=0; survivors=[]
    for z in ([0] if not q else [1]+list(range(4,N+1))):
      for cq in range(0,min(C,1+z//4)+1 if z>=4 else 1):
       for a in parts(N-z):
        # parts enumerates sum <= N-z, no requirement equality
        if any(0 < z+x < 4 and z+x !=1 for x in a) or (not z and min(a)==0): continue
        if z==1 and max(a)==0: continue # R17Qempty if all triple sinks empty
        if not z and max(a)==1: continue # Type S
        if sum(a)+z-cq-C>R: continue
        if z and sum(a)+z+cq+5>5*m: continue
        if not z and sum(a)+8>5*m: continue
        for c in product(*(range(0,min(x,1+(x+z)//4-cq,C)+1) if x+z>=4 else (0,) for x in a)):
          if sum(c)+cq>C or sum(a)+z-sum(c)-cq>R: continue
          # actual triple sink count exclusive of common core
          tw=[x+cx-(0 if z else 1) for x,cx in zip(a,c)]
          tq=z+cq-1 if z else 0
          if min(tw)<0: continue
          # For each mask, count lower bounds into Q and triple-private sinks, from selected W classes.
          sizes=(*a,z); masks=[mask for mask in range(1,32) if all(sizes[i]>0 for i in range(5) if mask>>i&1)]
          caps=[]
          for mask in masks:
            cap=5*sum(x for i,x in enumerate(sizes) if mask>>i&1)
            cap-=lb(tq,0 if mask&16 else z) if z else 0
            for i,t in enumerate(tw):
                y=(0 if mask>>i&1 else a[i])+(0 if mask&16 else z)
                cap-=lb(t,y)
            caps.append(cap)
          if min(caps)<0: continue
          avail=N-z-sum(a)
          choices=[]
          for i,j in op:
            low=max(0,3-a[i]-a[j]-z)
            aa=[]
            for e in range(low,min(3,avail)+1):
                t=e+(1 if z else 2)
                demand=[]
                for mask in masks:
                    y=1+e+(0 if mask>>i&1 else a[i])+(0 if mask>>j&1 else a[j])+(0 if mask&16 else z)
                    full=(mask>>i&1 or not a[i]) and (mask>>j&1 or not a[j]) and (mask&16 or not z)
                    demand.append(max(lb(t,y),int(bool(full))*(1 if z else 2)))
                if all(x<=y for x,y in zip(demand,caps)): aa.append((e,demand))
            if not aa: break
            choices.append(aa)
          if len(choices)!=6: continue
          total+=1
          choices.sort(key=len)
          def recur(i,rem,cap):
            if i==6:return True
            return any(e<=rem and all(x<=y for x,y in zip(d,cap)) and recur(i+1,rem-e,[y-x for x,y in zip(d,cap)]) for e,d in choices[i])
          if recur(0,avail,caps):
            passed+=1;survivors.append((z,cq,a,c,avail))
    print(m,q,total,passed,flush=True)
    print(survivors[:10],flush=True)
    return survivors
if __name__=="__main__":
    assert not check(5,False)
    assert not check(5,True)
    assert len(check(6,False))==5
    assert len(check(6,True))==338
    print("All independent ACZ residual-cap checks passed.")

from verify import *
C=ideals((2,2,2))
def core_options(caps,r):
    best=0
    for a in it.product(*(range(x+1) for x in caps)):
        for c in C:
            cost=satrank(c,(2,2,2),a)
            if cost<=r: best=max(best,sat(c,(2,2,2),a)-cost)
    return best
def formula_table(caps):
    N=prod(x+2 for x in caps)
    f=[0]*(N+1)
    for x,y,z in it.product(*(range(x+1) for x in caps)):
        s=x+y+z
        if z==0: f[4+2*s]=max(f[4+2*s],x*y)
        if y==0: f[4+2*s]=max(f[4+2*s],x*z)
        if x==0: f[4+2*s]=max(f[4+2*s],y*z)
        f[6+2*s]=max(f[6+2*s],x*(1+y+z),y*(1+x+z),z*(1+x+y))
        f[7+2*s]=max(f[7+2*s],s+x*y+x*z+y*z)
        f[8+2*s]=max(f[8+2*s],2*s+2*(x*y+x*z+y*z)+x*y*z)
    for i in range(1,len(f)):f[i]=max(f[i],f[i-1])
    return f
def table_core(caps):
    f=[0]*(prod(x+2 for x in caps)+1)
    for a in it.product(*(range(x+1) for x in caps)):
        for c in C:
            r=satrank(c,(2,2,2),a)
            q=sat(c,(2,2,2),a)-r
            f[r]=max(f[r],q)
    for r in range(1,len(f)):f[r]=max(f[r],f[r-1])
    return f
checks=0
for caps in it.product(range(6),repeat=3):
    a=table_core(caps);b=formula_table(caps)
    assert a==b,(caps,a,b)
    checks+=len(a)
print("PASS",checks,"rank-two budget formula equalities")
for caps in [(1,1,1),(0,1,2),(2,2,2)]:
 f=formula_table(caps);n=len(f)-1
 print("dimensions",tuple(a+2 for a in caps),"maximum q by r",[(i,min(q,n-i)) for i,q in enumerate(f) if min(q,n-i)>0])

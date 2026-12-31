from verify import *
from collections import Counter
def profiles(I,k,d):
    C=frozenset(x for x in I if all(v<b for v,b in zip(x,k)))
    B=[{a:frozenset(x[:i]+x[i+1:] for x in I if x[i]==a
          and all(x[j]<k[j] for j in range(len(k)) if j!=i))
          for a in range(k[i],d[i])} for i in range(len(k))]
    return C,B
def maximal(C,B,k,d):
    out=set()
    for x in grid(d):
        J=[i for i in range(len(k)) if x[i]>=k[i]]
        if not J:
            if x in C:out.add(x)
            continue
        y=tuple(min(v,b-1) for v,b in zip(x,k))
        if all(y[:i]+y[i+1:] in B[i][x[i]] for i in J):out.add(x)
    return frozenset(out)
def count_by_types(C,B,k):
    groups=[Counter(b.values()) for b in B]
    # Each axis can be one of its fixed core indices or an entire profile type.
    axes=[[(i,None,1) for i in range(k[j])]+[(k[j]-1,p,s) for p,s in g.items()]
          for j,g in enumerate(groups)]
    total=0
    for x in it.product(*axes):
        v=tuple(a[0] for a in x)
        js=[j for j,a in enumerate(x) if a[1] is not None]
        if not js:
            if v in C: total+=1
        elif all(v[:j]+v[j+1:] in x[j][1] for j in js):
            total+=prod(a[2] for a in x)
    return total
checks=0;ranks=0
for d,k in [((3,2,5),(2,2,4)),((3,3,4),(2,2,3)),((2,3,3,3),(2,1,2,3)),((3,3,3),(2,2,2))]:
    D,J=jac(d,k);loc={x:i for i,x in enumerate(D)}
    for I in ideals(d):
        r,_,_=calc(I,k);C,B=profiles(I,k,d);M=maximal(C,B,k,d)
        assert I<=M
        assert profiles(M,k,d)==(C,B)
        assert calc(M,k)[0]==r
        assert count_by_types(C,B,k)==len(M)
        checks+=4
        if rng.integers(5)==0:
            rows=[loc[x] for x in I];a=rank(J[rows,:])
            for retry in range(4):
                if a==r:break
                _,J2=jac(d,k);a=max(a,rank(J2[rows,:]))
            assert a==r,(d,k,I,r,a)
            ranks+=1
    print(d,k,"checks",checks,"ranks",ranks,flush=True)
print("PASS",checks,"general profile identities;",ranks,"additional modular Jacobian ranks")

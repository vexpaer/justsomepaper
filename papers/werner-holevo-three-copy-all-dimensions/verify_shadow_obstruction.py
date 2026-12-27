from math import comb
from fractions import Fraction as Q

def cert(n,d):
    assert n%2==0 and n>=2
    f=Q((d-1)**(n-1),(d-1)**(n-1)+(d+1)**(n-1))
    A=[comb(n,j)*((1-f)*(d-1)**j+f*(-d-1)**j) for j in range(n+1)]
    assert all(a>=0 for a in A) and A[0]==1 and sum(A)==d**n
    kraw=[];G=[]
    for j in range(n+1):
        kval=sum(a*sum((-1)**k*comb(l,k)*comb(n-l,j-k)*(d*d-1)**(j-k)
            for k in range(max(0,j-(n-l)),min(j,l)+1)) for l,a in enumerate(A))
        shadow=sum(a*sum((-1)**k*comb(l,k)*comb(n-l,j-k)*(d+1)**(n-l-j+k)*(d-1)**(j-k)
            for k in range(max(0,j-(n-l)),min(j,l)+1)) for l,a in enumerate(A))
        kraw.append(kval/d**n);G.append(shadow/(2*d)**n)
    assert kraw==A
    assert G==[1-f]+[0]*(n-1)+[f]
    for k in range(n+1):
        P=sum(Q(comb(k,j),comb(n,j))*A[j] for j in range(k+1))/d**k
        assert P==1-f+f*(-1)**k
    if d>=n-1:
        v=Q(d+1,d-1)
        C=[n*(d-1)**(n-1)*v**k*(1-Q(k,n)*(1+1/v)) for k in range(0,n+1,2)]
        E=[(n-k)*(d-1)**max(0,n-k-1)*(d+1)**k - k*(d-1)**(n-k)*(d+1)**max(0,k-1) for k in range(0,n+1,2)]
        assert C==E and max(C)==C[0] and C[-1]<0 and C[0]/(C[0]-C[-1])==f
    if n==4 and d>=4:
        a,b=A[1:3]
        assert A[3]==0 and G[2]==0
        z=Q(d-1,2*d)
        assert f==Q((d-1)**3,2*d*(d*d+3)) and f-z*z==Q((d-3)*(d-1)**2*(d+1),4*d*d*(d*d+3))>0
    return f

if __name__=='__main__':
    cases=0
    for d in [2,3,4,5,6,7,8,11,17,25,50,100,1000,10000]:
        for n in list(range(2,28,2))+[36,48]:
            cert(n,d);cases+=1
    print(cases,'exact weight/shadow checks')

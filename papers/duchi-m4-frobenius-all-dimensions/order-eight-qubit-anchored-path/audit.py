from fractions import Fraction as F
from math import lcm,prod
from verify import caps,group_bound,fall

def frame(n,k):
    a=n//2;b=n-a
    dirs=[(F(1),F(0)),(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(8,17),F(15,17))]
    poles=lambda sign,num:[(F(sign),F(0),F(0))]*num
    def group(sign,num,z,shift):
        out=poles(sign,num%2)
        for j in range(num//2):
            x,y=dirs[(j+shift)%len(dirs)] if k else dirs[0]
            out.extend([(sign*z,x,y),(sign*z,-x,-y)])
        return out
    if n==13:
        z=F(5,6);A=poles(1,a);B=group(-1,b,z,k)
    elif n==15:
        z=F(7,8);A=poles(1,a);B=group(-1,b,z,k)
    else:
        z=(F(11,12) if n==14 else F(15,16)) if k==0 else (F(19,20) if k==1 else F(24,25))
        A=group(1,a,z,k);B=group(-1,b,z,k+1)
    V=A+B
    assert len(V)==n and sum(v[0] for v in V)==0
    for coordinate in (1,2):
        assert sum(v[coordinate] for v in V)==0
        assert sum(v[0]*v[coordinate] for v in V)==0
    # Actual Bloch vectors are (sqrt(1-z²)*x,sqrt(1-z²)*y,v[0]).
    # All non-poles have equal abs projection; each transverse vector is unit.
    h=sum(v[0]**2 for v in V)
    assert h>F(n,2)
    C=[]
    for i,(zi,x,y) in enumerate(V):
        row=[]
        for j,(zj,X,Y) in enumerate(V):
            row.append(F(0) if i==j else (1+zi*zj+(1-z*z)*(x*X+y*Y))/2)
        C.append(row)
    return C,a,h

def direct(C):
    n=len(C);den=lcm(*(x.denominator for row in C for x in row))
    M=[[int(x*den) for x in row] for row in C]
    dp={(1<<i,i):1 for i in range(n)};trans=0
    for _ in range(7):
        nxt={}
        for (mask,j),w in dp.items():
            remain=((1<<n)-1)^mask
            while remain:
                bit=remain&-remain;remain-=bit;k=bit.bit_length()-1
                if not M[j][k]:continue
                key=(mask|bit,k)
                nxt[key]=nxt.get(key,0)+w*M[j][k]
                trans+=1
        dp=nxt
    return F(sum(dp.values()),den**7),trans

if __name__=='__main__':
    tests=0;trans=0
    for n,Z in [(13,F(5682,1000)),(14,F(6165,1000)),(15,F(6600,1000)),(16,F(7094,1000))]:
        J=Z.numerator//Z.denominator;h0=2*J+2*(Z-J)**2
        frames=[]
        for k in range(3):
            C,a,h=frame(n,k);frames.append(C)
            assert h>=h0
        # A non-frame control: convex row-preserving combination of two
        # admissible matrices. The path proof needs only row/block constraints.
        frames.append([[(x+y)/2 for x,y in zip(r,s)] for r,s in zip(frames[1],frames[2])])
        d=F(n,2)-1;b=n-a
        W,CA,CB,DA,DB=caps(n,a,Z)
        bound=group_bound(n,a,Z)[0]
        for C in frames:
            assert all(sum(row)==d and row[i]==0 and all(0<=x<=1 for x in row) for i,row in enumerate(C))
            assert all(C[i][j]==C[j][i] for i in range(n) for j in range(n))
            assert sum(C[i][j] for i in range(a) for j in range(a,n))<=W
            assert all(sum(C[i][a:])<=CA and sum(C[i][:a])<=DA for i in range(a))
            assert all(sum(C[i][:a])<=CB and sum(C[i][a:])<=DB for i in range(a,n))
            actual,t=direct(C)
            assert actual<=bound and actual<F(fall(n,8),128)
            trans+=t;tests+=1
        print(n,'4 independent path DPs pass',flush=True)
    print('PASS:',tests,'matrices,',trans,'exact integer weighted transitions')

"""Replay exact primals and duals. No basis search or external optimizer."""
from fractions import Fraction as F
from itertools import product

def verify(a,b,m):
    D=a*b
    g=(a-1)*(b-1)
    Q=(1+F(2,a))*(1+F(2,b))
    signs=list(product((-1,1),repeat=2))
    N=[[1]*4,[1+a*s for s,t in signs],[1+b*t for s,t in signs],
       [(1+a*s)*(1+b*t) for s,t in signs]]
    M=[[c*n for n in row]+row for c in (m+1,1-m) for row in N]
    W=[(a+s)*(b+t) for s,t in signs]*2
    q=[F(1)]+[F(0)]*7
    z=[F(0)]*8
    A=F(a,b)
    if m>=D or (m>a and (a-2)*(b-2)>=4):
        typ='upper'
        q[5]=F(m-a,a);q[6]=F(m-b,b)
        q[7]=F(D*m+D-a*m-b*m,D)
        z[1]=F(b+1,a);z[2]=F(a+1,b)
        z[4]=F((a+1)*(b+1)*(D-a-b),D)
        if m>=D:
            # Use the cheaper saturated dual even on the three exceptions.
            z[7]=F(1,D)
            z[4]=F((a*a-1)*(b*b-1),D)
            z[1]=F(b*b-1,D)
            z[2]=F(a*a-1,D)
            # Row T for both sites is the even branch.
            q[4]=F(m,D)-1
            q[5]=F(m*(b-1),D)
            q[6]=F(m*(a-1),D)
            q[7]=F(m*(a-1)*(b-1),D)
            den=m*Q*g
            typ='saturated'
        else:
            den=m*Q*g+4*(1-F(m,D))
    elif m<=A:
        typ='low'
        for j,x in zip((2,3,6,7),(a-b*m,a*(b-1),a*(m*m-1),a*(b-1)*(m*m-1))):
            q[j]=F(x,b*m*(a+1))
        for j,x in zip((1,2,4,7),(b*b-1,a+1,(a+1)*(b*b-1),1)):
            z[j]=F(x,2*b)
        den=(b-1)*(a-2+F(a*(b+2)*m,b))
    elif (a-2)*(b-2)>=4:
        typ='mid'
        q[3]=F(a-m,m*(a+1))
        q[6]=F((a-b)*(m+1),b*(a+1))
        q[7]=F((m+1)*(m*(a*(b-1)+b)-D),b*m*(a+1))
        z[1]=F((b-2)*(b+1),2*b)
        z[2]=F(a+1,b)
        z[4]=F((a+1)*(b+1),2)
        den=m*(2+F(a*(b-1)*(b+2),b))+F(a*(b-2)*(b+1),b)-2*(b-1)
    else:
        typ='exception'
        q[3]=F(D-m,m*(a+1)*(b+1))
        q[5]=F(b*m-a,a*(b+1))
        q[6]=F(a*m-b,b*(a+1))
        q[7]=F(D*D*m*m-D*D-a*a*m*m+2*D*m-b*b*m*m,D*m*(a+1)*(b+1))
        z[1]=F((b+1)*(D-2*a+2*b),4*D)
        z[2]=F((a+1)*(D+2*a-2*b),4*D)
        z[4]=F((a+1)*(b+1)*(3*D-2*a-2*b),4*D)
        z[7]=F(-D+2*a+2*b,4*D)
        den=m*Q*g+(a-2)*(b-2)*(1-F(m,D))
    p=[sum(x*y for x,y in zip(row,q)) for row in M]
    s=[w-sum(x*y for x,y in zip(z,col)) for w,col in zip(W,zip(*M))]
    assert all(x>=0 for x in q+z+p+s),(a,b,m,typ,q,z,p,s)
    assert s[0]==den and sum(x*y for x,y in zip(W,q))==den
    assert all(x*y==0 for x,y in zip(z,p)) and all(x*y==0 for x,y in zip(q[1:],s[1:]))
    if m==1: assert q[4]==0
    return F(g,den),typ

if __name__=='__main__':
    counts={}
    for a in range(3,19):
        for b in range(3,a+1):
            for m in range(1,a*b+2):
                h,ch=verify(a,b,m)
                counts[ch]=counts.get(ch,0)+1
    for a,b in [(3,3),(4,3),(5,3),(6,3),(4,4),(121,11),(10**8+7,10**5+3)]:
        D=a*b
        for m in {1,2,a//b,a//b+1,a,a+1,D-1,D,D+1}:
            verify(a,b,m)
    for m in range(2,130):
        h=verify(3,3,m)[0]
        assert 3*m*h==(F(12*m,11*m+1) if m<=9 else F(27,25))
    print('All primal/dual rational replays passed:',counts)

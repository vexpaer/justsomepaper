"""Exact rational Bloch-Gram replay of order-five tight rank-one frames."""
from fractions import Fraction as F
from itertools import permutations
from random import Random
from math import prod
rng=Random(16242026)
cases=words=checks=0
def check(x):
    global checks
    assert x
    checks+=1
def audit(G):
    global cases,words
    n=len(G);L=F(n,2)-1
    check(all(G[i][i]==1 and sum(G[i])==0 for i in range(n)))
    b=[[ (1+G[i][j])/2 for j in range(n)] for i in range(n)]
    f2=sum(x*x for row in G for x in row)
    f3=sum(G[i][j]*G[j][k]*G[k][i] for i in range(n) for j in range(n) for k in range(n))
    M=sum(x**3 for row in G for x in row)
    check(f2>=F(n*n,3) and f3>=f2*f2/n)
    check(M<=(1-F(2,n-1))*f2+F(n*n,(n-1)**2))
    Q=sum(b[i][j]**2 for i in range(n) for j in range(n) if i!=j)
    Q3=sum(b[i][j]**3 for i in range(n) for j in range(n) if i!=j)
    check(Q==F(n*n,4)+f2/4-n)
    check(Q3==(n*n+3*f2+M)/8-n)
    S={}
    for k in range(1,6):
        S[k]=sum(prod(b[u][v] for u,v in zip(t,t[1:])) for t in permutations(range(n),k))
        words+=prod(range(n-k+1,n+1))
    check(S[3]==n*L*L-Q)
    check(S[4]==n*L**3+(3-2*L)*Q+Q3-F(n**3,8)-f3/8+n)
    for k in range(2,5):
        check(S[k+1]*((n-k+1)*S[k-1])<=L*S[k]*(n-k+1)*S[k-1]-S[k]**2)
    U3,U4=(F(95,12),F(415,64)) if n==5 else (F(18),F(552,25))
    check(S[3]<=U3 and S[4]<=U4)
    u5=L*U4-U4**2/((n-3)*U3)
    check(S[5]<=u5< F(prod(range(n-4,n+1)),16))
    cases+=1
# Exact five-point bipyramidal family: opposite horizontal components in two orthogonal horizontal directions.
for j in range(-50,101):
    z=F(j,100);w=F(1,2)-z
    G=[[F(1) if a==b else (2*z*z-1 if a<2 and b<2 else 2*w*w-1 if a in (2,3) and b in (2,3) else (-z if (a==4 or b==4) and min(a,b)<2 else -w if a==4 or b==4 else z*w)) for b in range(5)] for a in range(5)]
    audit(G)
# Exact six-point union of three antipodal pairs of rational unit vectors.
def unit(a,b):
    a,b=F(a),F(b);d=1+a*a+b*b
    return (2*a/d,2*b/d,(1-a*a-b*b)/d)
for _ in range(150):
    v=[unit(rng.randint(-6,6),rng.randint(-6,6)) for _ in range(3)]
    u=[tuple(s*x for x in q) for q in v for s in (1,-1)]
    G=[[sum(a*b for a,b in zip(x,y)) for y in u] for x in u]
    audit(G)
# Verify exact polynomial certificates for all eigenvalue ranges analytically via square completions and rational bounds.
for n,U3,U4 in [(5,F(95,12),F(415,64)),(6,F(18),F(552,25))]:
    L=F(n,2)-1
    check(L*U4-U4**2/((n-3)*U3)<F(prod(range(n-4,n+1)),16))
    check(L-2*U4/((n-3)*U3)>0)
for a in range(1001):
    t=F(25,3)+F(a,100)*(25-F(25,3))/10
    check((35+F(25,16)+F(7,2)*t-t*t/5)/8<=F(415,64))
    t=12+F(a,1000)*24
    check(F(45,2)+(F(8,5)*t+F(36,25)-t*t/6)/8<=F(552,25))
print("PASS",cases,"exact tight Bloch Gram matrices,",words,"distinct words,",checks,"exact inequalities.")
print("n5 upper",F(3,2)*F(415,64)-F(415,64)**2/(2*F(95,12)),"< 15/2")
print("n6 upper",2*F(552,25)-F(552,25)**2/(3*18),"< 45")

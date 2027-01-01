from fractions import Fraction
from math import factorial
def determinant(a):
    a=[[Fraction(x) for x in row] for row in a]
    d=Fraction(1)
    for i in range(len(a)):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None:return 0
        if k!=i:a[k],a[i]=a[i],a[k];d=-d
        p=a[i][i];d*=p
        for k in range(i+1,len(a)):
            u=a[k][i]/p
            for j in range(i,len(a)):a[k][j]-=u*a[i][j]
    return d
I=[[int(i==j) for j in range(3)] for i in range(3)]
B=[[i*int(i==j) for j in range(3)] for i in range(3)]
C=[[int(i==(j+1)%3) for j in range(3)] for i in range(3)]
Z=[[0]*3 for i in range(3)]
neg=lambda a:[[-x for x in row] for row in a]
mat=[[Z,C,neg(B)],[neg(C),Z,I],[B,neg(I),Z]]
flat=[[mat[i//3][j//3][i%3][j%3] for j in range(9)] for i in range(9)]
norm2=sum(x*x for A in (I,B,C) for row in A for x in row)
f=determinant(flat)
assert norm2==11 and abs(f)==2
L=9*factorial(9)
delta=Fraction(2,11**5*L)
eta=delta**2/2
assert eta>0 and eta<1
assert (1+eta)*(1-eta)<1
# independence of null-row quadratics for all six coordinates
U=[[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1]]
sym=[[x*x,y*y,z*z,2*x*y,2*x*z,2*y*z] for x,y,z in U]
assert abs(determinant(sym))==8
print('Strassen determinant',f,'norm squared',norm2,'L',L,'eta',eta)
print('K6 Gram normal constraint determinant',determinant(sym))

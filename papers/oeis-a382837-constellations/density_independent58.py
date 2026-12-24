"""Independent gcd-class replay of the B=58 bound with the same modulus as 53."""
from math import lcm, prod
from fractions import Fraction
B=58
L=lcm(*range(1,B+1))
assert L == lcm(*range(1,54)) == 164249358725037825439200
D=lcm(*range(1,B+2))
primes=[]
tmp=L
for p in range(2,B+1):
    if tmp%p==0:
        e=0
        while tmp%p==0: tmp//=p;e+=1
        primes.append((p,e))
assert tmp==1
gcds=[1]
for p,e in primes:gcds=[g*p**v for g in gcds for v in range(e+1)]
def phi(n):
    ps=[p for p,_ in primes if n%p==0]
    return n*prod(p-1 for p in ps)//prod(ps)
certified=0;total=0;count=0
for g in gcds:
    w=phi(L//g);total+=w
    ds=[d for d in range(2,B+1) if g%d==0]
    if len(ds)%2: ds.append(B+1)
    a=sum(D//x-D//y for x,y in zip(ds[::2],ds[1::2]))
    if a*g>D*phi(g):
        certified+=w;count+=1
assert total==L and len(gcds)==884736 and count==686741
assert certified==10097863566220317942768
assert Fraction(certified,L)==Fraction(30053165375655708163,488837377157850670950)
assert 1000*certified>61*L
print('PASS B58 independent gcd weights and >6.1%')

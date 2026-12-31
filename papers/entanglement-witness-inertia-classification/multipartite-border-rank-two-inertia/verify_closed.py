from verify import budgets
from math import comb

def qubits(t,r):
    v=min(t,r//2)
    a=(v-2)**2//4 if v>=2 else 0
    v=min(t,(r-1)//2)
    b=comb(v,2)-v if v>=3 else 0
    v=min(t,(r-2)//2)
    c=2**v-2*v-2 if v>=3 else 0
    return min(2**t-r,max(a,b,c,0))
count=0
for t in range(2,10):
    f=budgets((2,)*t)
    for r,q in enumerate(f):
        assert q==qubits(t,r),(t,r,q,qubits(t,r))
        count+=1
print("PASS",count,"qubit closed-form comparisons")
for r in range(1,501):
    b=(r//2-2)**2//4 if r>=4 else 0
    v=(r-1)//2;p=max(0,v*(v-1)//2-v)
    w=(r-2)//2;f=(2**w-2*w-2 if w>=3 else 0)
    expected=0 if r<8 else 1 if r==8 else 2 if r==9 else f
    assert max(b,p,f)==expected,(r,b,p,f,expected)
print("PASS 500 dimension-free comparisons")

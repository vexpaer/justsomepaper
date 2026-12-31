import round403_original_verify as v
import ast,math
from pathlib import Path
C=[(100000,-1,[61987,-17956,50845,5345,1550,-2552,-287,1266,502,-561,-475,176,341,2,-191,-44,81])]+[ast.literal_eval(Path(f'coeff{n}.txt').read_text()) for n in [24,32,48,64]]
spf=v.build_spf(20005)
killed=[0]*len(C); union=0; eligible=0;qual=0;remain=[]
for m in range(4,20001,2):
    pp=[p**e for p,e in sorted({**v.factorize(m-1,spf),**v.factorize(m+1,spf)}.items())]
    d=m*m-1
    for mask in range(1,1<<len(pp)):
        X=math.prod(p for j,p in enumerate(pp) if mask>>j&1)
        if not m+3<=X<3*(m-1):continue
        Y=d//X
        if any((((X+s)//2)+((X+s)//2)%2)*(X+Y)>=2*m*m for s in [-1,1]):continue
        qual+=1
        if X%3==0 or (m*m+X+Y-1)//(X+Y)>(X+2)//3:continue
        eligible+=1;eta=v.jacobi_m3(X)
        ok=False
        for j,(L,b,c) in enumerate(C):
            rhs=c[0]*X*X+sum(a*X*math.gcd(i,X)*v.jacobi_m3(X//math.gcd(i,X)) for i,a in enumerate(c[1:],1))-L
            if L*m*(X-eta)>rhs:killed[j]+=1;ok=True
        union+=ok
        if not ok:remain.append((X/m,m,X,Y))
print(qual,eligible,killed,union,eligible-union,'covered',qual-eligible+union)
print('min residual',min(remain))

"""Second exact replay: explicit DPP via independent two-label column choices."""
from fractions import Fraction as F
from itertools import product,combinations
import random
N=16
rng=random.Random(3913399)
def coeff(I,k):
    return sum(sum((-1)**((s&x).bit_count()%2) for x in I)**2 for s in range(N) if s.bit_count()==k)
count=0
for case in range(384):
    labels=list(range(N));rng.shuffle(labels)
    pairs=[labels[2*j:2*j+2] for j in range(5)]
    ps=[rng.choice(list(map(F,['0','1','1/2','1/5','3/7','7/11','16/25']))) for _ in pairs]
    mu=[F(0)]*N; E=[F(0)]*5; ptotal=F(0); mean=[F(0)]*5
    for (a,b),p in zip(pairs,ps):
        mu[a]=p;mu[b]=1-p;E[(a^b).bit_count()]+=p*(1-p)
    for word in product((0,1),repeat=5):
        I=[pairs[j][bit] for j,bit in enumerate(word)]
        prob=F(1)
        for j,bit in enumerate(word):prob*=ps[j] if not bit else 1-ps[j]
        ptotal+=prob
        for k in (1,3,4):mean[k]+=prob*coeff(I,k)
        count+=1
    assert ptotal==1
    for k in (1,3,4):
        diag=sum(sum(mu[x]*(-1)**((s&x).bit_count()%2) for x in range(N))**2 for s in range(N) if s.bit_count()==k)
        V=F(0)
        for (a,b),p in zip(pairs,ps):
            for s in range(N):
                if s.bit_count()==k:V+=p*(1-p)*((-1)**((s&a).bit_count()%2)-(-1)**((s&b).bit_count()%2))**2
        assert mean[k]==diag+V
        count+=1
    assert mean[1]-mean[3]-10*mean[4]<=22
    count+=1
print('384 independently enumerated DPP examples; exact outcomes and moments:',count)

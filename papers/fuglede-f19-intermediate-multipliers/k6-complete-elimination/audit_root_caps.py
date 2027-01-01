from fractions import Fraction
from verify_k6_complete_elimination_end_to_end import exact_z_deg_cap
def exact(cap,j=9,k=6,p=19):
    best=-1
    for n19 in range(k if cap==p else 1):
        for n0 in range(j-n19+1):
            slots=p-n0-n19; mass=p*k-p*n19
            dp={(0,0):0}
            for v in range(1,min(cap,p-1)+1):
                out={}
                for (a,b),z in dp.items():
                    for c in range(j+1):
                        aa,bb=a+c,b+c*v
                        if aa>slots or bb>mass:break
                        out[aa,bb]=max(out.get((aa,bb),-1),z+c*v*v)
                dp=out
            if (slots,mass) in dp:best=max(best,dp[slots,mass]+p*p*n19)
    return Fraction(best-p*k*k,2*p)
for cap in (12,13,14,18,19):
    a=exact(cap);b=exact_z_deg_cap(cap,9)
    assert a==b
    print(cap,a,'PASS')

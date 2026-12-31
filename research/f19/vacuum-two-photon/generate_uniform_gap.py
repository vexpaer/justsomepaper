"""Generate a stronger F19 certificate; floating point is used only for candidate search."""
import json
from fractions import Fraction
from generate_n2_certificate_v2 import wigner_neg_upper_float, husimi_lower_float

def search(l,u,depth=0):
    for M,nt,nw in ((8,500,500),(12,800,800),(16,1200,1200),(16,2000,2000),(16,3000,3000),(16,4000,4000)):
        a,b=float(l),float(u)
        n=wigner_neg_upper_float(a,b,20,nt)
        h=husimi_lower_float(b,M,30,nw)
        d=max(0,h-b)
        if d*(2*a+d)-1-n>0.205:
            return [dict(l=str(l),u=str(u),M=M,R_wigner=20,nt=nt,W_husimi=30,nw=nw)]
    if depth>=16: raise RuntimeError((l,u))
    m=(l+u)/2
    return search(l,m,depth+1)+search(m,u,depth+1)
if __name__=="__main__":
    boxes=search(Fraction(0),Fraction(12))
    with open("uniform_gap_certificate.json","w") as f:
        json.dump({"family":"vacuum-two-photon","regime":"[0,12]","boxes":boxes},f,indent=2)
    print("Generated",len(boxes),"boxes")

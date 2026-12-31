"""Exact fixed-point certificate of H_2(s)^2-A_2(s)>1/5 for 0<=s<=12.

The original v3 verifier is untouched; reuse only its audited arithmetic and
angular bounds. All box parameters are exact. The input search and any float
hints carry no evidentiary weight. With s>=12, Lemma 2.2 of v3.1 gives 607/2809.
"""
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from verify_n2_certificate_v3 import (
    SCALE, SQRT2_LO, SQRT2_HI, frac_to_lo, frac_to_hi, mul_lo, mul_hi,
    div_lo, K_upper, F_trunc_lower, min_8t2_minus_8t, exp_neg_bounds
)
expb=lru_cache(maxsize=None)(exp_neg_bounds)
THRESH=F(1,5)

def check_box(box):
    l,u=F(box["l"]),F(box["u"])
    if not 0<=l<u<=12: raise ValueError(("range",l,u))
    M,nt,nw=(box[k] for k in ("M","nt","nw"))
    if any(type(v) is not int for v in (M,nt,nw)) or M<0 or min(nt,nw)<=0:
        raise ValueError("invalid grid")
    R,W=F(box["R_wigner"]),F(box["W_husimi"])
    if min(R,W)<=0: raise ValueError("invalid cutoffs")
    N=0
    for i in range(nt):
        p,q=R*i/nt,R*(i+1)/nt
        a=frac_to_lo(l*l+1+min_8t2_minus_8t(p,q))
        b=mul_hi(4*SQRT2_HI,frac_to_hi(u*q))
        w=max(0,expb(2*p)[1]-expb(2*q)[0])
        N+=2*mul_hi(w,K_upper(a,b))
    N+=mul_hi(frac_to_hi(16*R+8),expb(2*R)[1])
    H=0
    ulo,uhi=frac_to_lo(u),frac_to_hi(u)
    for i in range(nw):
        p,q=W*i/nw,W*(i+1)/nw
        xlo=mul_lo(SQRT2_LO,frac_to_lo(p))
        xhi=mul_hi(SQRT2_HI,frac_to_hi(q))
        if xhi<=ulo:
            v=mul_lo(ulo,F_trunc_lower(div_lo(xlo,uhi),M))
        elif xlo>=uhi:
            v=mul_lo(xlo,F_trunc_lower(div_lo(ulo,xhi),M))
        else:
            v=ulo
        w=max(0,expb(p)[0]-expb(q)[1])
        H+=mul_lo(w,v)
    d=max(F(0),F(H,SCALE)-u)
    gap=d*(2*l+d)-1-F(N,SCALE)
    if gap<=THRESH: raise ValueError(("gap",l,u,gap))
    return gap,nt+nw

def main(path):
    boxes=json.load(open(path))["boxes"]
    last=F(0); best=None; total=0
    for idx,box in enumerate(boxes,1):
        if F(box["l"])!=last: raise ValueError(("noncontiguous",idx,last))
        gap,num=check_box(box); total+=num
        if best is None or gap<best[0]:best=(gap,idx,box["l"],box["u"])
        last=F(box["u"])
    if last!=12 or best is None: raise ValueError("incomplete coverage")
    # Exact analytic tail: e>27/10, v>=12/sqrt(2)>8.
    if not (F(27,10)**4>53 and F(607,2809)>THRESH):
        raise ValueError("tail rational certificate")
    print("Python",sys.version.split()[0])
    print(f"Verified {len(boxes)} contiguous boxes on [0,12], {total} radial cells.")
    print("Minimum exact gap =",best[0],"at box",best[1],f"[{best[2]}, {best[3]}]")
    print("Global strict unnormalized gap > 1/5 (including analytical tail s>=12).")
if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else "uniform_gap_certificate.json")

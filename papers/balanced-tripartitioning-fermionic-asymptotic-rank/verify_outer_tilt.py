#!/usr/bin/env python3
"""Exact outer type certificate; entropy calculations use directed dyadics."""
from math import comb,prod
from verify_shape_conditioned import SCALE,add,sub,ratio,log2,averaged,ceildiv,fmt,above,shapes
from verify_nonproduct_policy import val

K=16
FACTORS=(1000000000,498874156,423121302,392905935,387670951,
        396030051,410054863,422469912,425727494,412207997,
        375472622,313406323,231253512,143136521,68740025,
        22837999,2950459)
COUNTS=(10,633,11889,106921,556743,1864634,4271892,6937495,8137637,
        14716,178676,1151778,4601765,12372200,23440138,32072109,
        1577369,7914559,25693792,57607927,92408765,107980226,
        32246739,87285601,165758218,227099105,200131327,
        324631062,380636405,450677101)

def cert():
    occ=list(shapes(K))
    assert len(occ)==len(COUNTS) and len(FACTORS)==K+1
    assert min(COUNTS)>0 and min(FACTORS)>0
    mp=[0]*(K+1)
    mQ=[0]*(K+1)
    rows=[]
    for x,q in zip(occ,COUNTS):
        a,b,c=x
        mult=1 if a==c else 3 if a==b or b==c else 6
        p=comb(K,a)*comb(K-a,b)
        r=p*prod(FACTORS[i] for i in x)
        rows.append((mult,q,p,r,val(x)))
        for i in x:
            mp[i]+=mult*p
            mQ[i]+=mult*q
    P=3**K
    Q=sum(g*q for g,q,_,_,_ in rows)
    R=sum(g*r for g,_,_,r,_ in rows)
    assert sum(g*p for g,_,p,_,_ in rows)==P
    assert mp==[3*comb(K,i)*2**(K-i) for i in range(K+1)]
    assert sum(mQ)==3*Q and sum(i*w for i,w in enumerate(mQ))==K*Q
    reward=averaged([(g*q,v) for g,q,_,_,v in rows],Q)
    marg=averaged([(w,log2(w*P,mp[i]*Q)) for i,w in enumerate(mQ)],3*Q)
    compat=averaged([(g*q,log2(q*R,r*Q)) for g,q,_,r,_ in rows],Q)
    bonus=averaged([(1,sub(sub(reward,marg),compat))],K)
    h=add(log2(3),(-ceildiv(2*SCALE,3),-(2*SCALE//3)))
    coeff=add(h,bonus)
    exp=add((SCALE,SCALE),ratio(bonus,h))
    above(coeff,9609840295136,10**13)
    above(exp,104648632159,10**11)
    print('16-position tilted outer coefficient',fmt(coeff))
    print('16-position tilted outer dimension exponent',fmt(exp))
    print('marginal entropy charge',fmt(marg),'certified compatibility charge',fmt(compat))

if __name__=='__main__':cert()

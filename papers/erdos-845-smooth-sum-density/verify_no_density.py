"""Exact bracket and modular certificate for the last possible resonance."""
from fractions import Fraction as F
from verify_jump_intervals import layout, population, valuations

LO = F(39315098, 10**7)
HI = F(39315099, 10**7)
H = 438
R = int(
    "46061792562166486218703686491910293026646305672224530911817"
    "95194612612482112393962634362306316849692351509296421026095"
    "92224259694318111627035144391862473048789256335506662543936"
    "03489519350555580068129745748613"
)
WIN_POP = 121

def main():
    # C dagger is the unique C>2 with C(C-2)=243/32.
    assert LO*(LO-2) < F(243,32) < HI*(HI-2)
    w = F(2)
    x = w / LO
    n,_ = population(LO,x,H,R,valuations(H,x,w))
    assert n == WIN_POP and n > 0
    l,u = w/(HI*(HI-2)),w/HI
    rows, phases = layout(HI,l,u,H)
    phases=[x for x in phases if x!=u]
    bad=[population(HI,x,H,R,rows) for x in phases]
    assert phases and all(n==0 for n,_ in bad)
    print('exact root bracket', LO, HI)
    print('last resonance finite height',H,'competitor phases',len(phases),
          'latest death',max(j for _,j in bad),'winner population',n)

if __name__=='__main__':
    main()

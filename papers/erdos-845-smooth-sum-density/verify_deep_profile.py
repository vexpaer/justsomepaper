from fractions import Fraction as F
from itertools import pairwise
from verify_atoms import locked
def floorlog(n,d):
 a=n.bit_length()-d.bit_length()
 return a if (n>=d<<a if a>=0 else n<<(-a)>=d) else a-1
def make(P,L,U,C):
 e=floorlog(L.numerator,L.denominator*P)-1
 while True:
  w=F(2)**e*P
  if w>C*U:break
  if w>=L:yield w
  e+=1
def audit(C,h,R,L,U,closed=True):
 assert L<U and 0<=R<3**h
 H=2*h+60;D=1<<H
 powers=[3**j for j in range(h)]
 rows=[tuple(make(P,L,U,C)) for P in powers]
 nco=sum(map(len,rows))
 walls=sorted({L,U}|{v for row in rows for w in row for v in (w,w/C) if L<v<U})
 xs=walls+[(x+y)/2 for x,y in pairwise(walls)]
 K=R*D;maxdepth=0;present=[]
 for x in xs:
  lo=hi=0;full={0};right=C*x;prev=None
  xd=x.numerator*D
  rn=right.numerator*D
  for j,P in enumerate(powers):
   B={0}
   for w in rows[j]:
    assert (w*D).denominator==1
    wd=int(w*D)
    if wd*x.denominator>=xd and (wd*right.denominator<rn or closed and wd*right.denominator==rn):
     B |= {b+wd for b in B}
   e=floorlog(x.numerator,x.denominator*P)
   if x!=F(2)**e*P:e+=1
   s=1<<(H+e)
   step=s*P
   assert B=={i*step for i in range(len(B))}
   assert (K-lo)%P==0 and (prev is None or prev%s==0 and len(B)>=prev//s)
   hi+=(len(B)-1)*step; lo+=((K-lo)//P*pow(s,-1,3))%3*step
   hi-=((hi-lo)//step)%3*step
   full={t+b for t in full for b in B if (t+b-K)%(3*P)==0}
   assert full==set(range(lo,hi+1,3*step))
   prev=s
   if not full:
    maxdepth=max(maxdepth,j+1)
    break
  else:
   present.append(x)
 return nco,len(xs),maxdepth,sorted(present)

R5 = int(
    "124117620368554376111317876470820130219364376254742906713463966"
    "828560568364338282742367057765352965581273430841784322301207817"
    "458153066882314528652"
)
R6 = int(
    "877838848211956079262036649302351670664330810266133911047525258"
    "204759616877651209428865206059230402800645014862047421871847457"
    "527555635697400737414270070458543221995582513547784142234042860"
    "344019524622430604770622"
)

def check(C,h,R,a,b,inner_a,inner_b,x,lock_h,lock_r,expected):
    assert a<inner_a<inner_b<b and x<inner_a<inner_b<(C-2)*x
    assert (inner_b-inner_a)/(2*inner_b)>F(1,600)
    assert R%3**lock_h==lock_r
    assert locked(C,x,lock_h,lock_r)==4
    assert audit(C,h,R,a/(C-2),b,closed=False)==(*expected,[])
    print(f"Atom C={C}; {expected[0]} weights, {expected[1]} phase tests, death at most row {expected[2]}; lock {lock_h}.")

def main():
    check(F(3)**29/2**44,308,R5,F(".529"),F(".531"),F(".5291"),F(".5309"),
          F(3)**36/2**58,81,321390173818988259353655010963292065576,(892,631,308))
    check(F(2**21,3**12),447,R6,F(".549"),F(".551"),F(".54905"),F(".55095"),
          F(3**14,2**24),28,2558567588242,(1318,891,447))
    wide_a,wide_b=F(".5481"),F(".5547")
    assert (wide_b-wide_a)/wide_a>F(1,84)
    check(F(2**21,3**12),447,R6,F(".548"),F(".556"),wide_a,wide_b,
          F(3**14,2**24),28,2558567588242,(1323,901,447))
    C=F(1973,500);a,b=F(".549"),F(".551")
    assert audit(C,447,R6,a/(C-2),b)==(1318,1735,447,[])
    print(f"Closed obstruction C={C}; 1318 weights, 1735 phase tests, death at most row 447.")

if __name__=="__main__":
    main()

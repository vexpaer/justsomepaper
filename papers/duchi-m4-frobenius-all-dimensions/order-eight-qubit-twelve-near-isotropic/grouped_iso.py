from sharper2 import ordinary,contribution,A
from fractions import Fraction as F
from collections import Counter
def bound(delta):
 h=delta/4;r=3+h;D2=F(3,2)*delta**2;Fc=48+D2
 T=120+F(3,4)*D2+F(1,8)*delta*D2
 ordinary_part=ordinary(delta)
 # All single E1 terms are collected by shape, then combined BEFORE bounding.
 other=F(0);groups=Counter()
 for k,w in A.items():
  n,E=k;es=[e for e in E if e[2]]
  if len(es)==1 and es[0][2]==1:groups[(n,es[0][0]==es[0][1])]+=1;continue
  if es:other+=contribution(k,w,delta)
 assert groups=={(1,True):1,(2,True):3,(2,False):4,(3,True):8,(3,False):7}
 assert delta<=6
 one=165*D2/4
 # Pair off-diagonal: polynomial -943 z²-191 z³+220 z⁴-76 z⁵.
 # In t=2z-1 coefficients [-993/4,-500,-1989/8,59/8,15/8,-19/8].
 # Constant trace vanishes, l=1 plus diagonal term <=0.
 pair=F(1041,16)*delta*Fc
 # Pair loop: f(z)/z²=-72z+310z²-72z³ in [-6,166].
 loop=80*r*D2/4+86*r*12*delta/4
 # Three vertices, single E loop: 16 X²Y² Z + (32X-33)XY Z²
 # +13 XY Z³ + (8X-22+4Z)X Z³ -4 Z³. Last term <=0 after summing loop.
 loop3=delta/4*(16*12*r*r+31*12*5*r+13*T)
 # Single nonloop E: X Y² Z(-176+72X+48Y+52Z) + 24 X²Y³
 # +Y²Z²(24Y-44), after symmetry of the two E endpoints.
 pair3=delta/4*(128*T+68*12*r*r)
 return ordinary_part,other+one+pair+loop+loop3+pair3,ordinary_part+other+one+pair+loop+loop3+pair3
if __name__=='__main__':
 for d in [F(1),F(3,2),F(2),F(5,2),F(3)]:
  print(d,*[round(float(v),3)for v in bound(d)])

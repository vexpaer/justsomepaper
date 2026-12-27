from fractions import Fraction as F
def bound(f):
 x=F(12,5);x2=F(367,45)+F(14,165)*(f-F(121,3))
 r=F(56,880)*(77+f)
 t=F(336,990)*(F(9,2)**3-7+(f*f/11-6*f+108)/8)
 ee=(7*(f-11)+22)/165
 return 283+10*x+F(13,2)*x2-20*r-2*t+2*(72+3*x+ee)
f=F(121,3)
assert bound(f)==F(84659,270)<315
der=F(13,2)*F(14,165)-20*F(56,880)-F(2*336,990*8)*(2*f/11-6)+F(14,165)
assert der==-F(371,495)<0
x=F(49,9)
assert -F(55,3)-3*x+F(97,80)*x*x==F(8257,6480)>0
assert 2*F(97,80)*x-3>0
print('Exact global bound',bound(f),'strict slack',315-bound(f),'derivative upper',der,'PASS')
def bound12(f):
 x=F(32,11);x2=F(384,55)+F(56,495)*f
 r=F(7,132)*(96+f)
 t=F(336,1320)*(125-8+(f*f/12-6*f+120)/8)
 ee=(7*f-48)/165
 return 283+10*x+F(13,2)*x2-20*r-2*t+2*(72+3*x+ee)
for f in [F(0),F(1),F(2),F(48),F(95)]:assert bound12(f)==F(19213,55)+F(14,99)*f-F(7,1320)*f*f
assert bound12(F(95))==F(1247011,3960)<315
assert F(14,99)-2*F(7,1320)*48==-F(182,495)<0
print('Twelve-vector high covariance threshold',bound12(F(95)),'PASS')

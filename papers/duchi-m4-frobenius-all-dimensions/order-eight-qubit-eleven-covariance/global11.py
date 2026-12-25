from fractions import Fraction as F
def bound(f):
 x4=F(367,45)+F(14,165)*(f-F(121,3))
 j=472+20*F(12,5)+F(107,20)*x4
 r=F(56,880)*(77+f)
 t=F(336,990)*(F(9,2)**3-7+(f*f/11-6*f+108)/8)
 return j-24*r-2*t
f0=F(2461,50);assert bound(f0)==F(714651413,2268750)<315
# derivative at min F, second derivative is negative.
first=F(107,20)*F(14,165)-24*F(56,880)-F(2*336,990*8)*(2*F(121,3)/11-6)
assert first<0
assert F(137,2)>f0
print('Strict covariance-threshold bound',bound(f0),'derivative upper',first,'PASS')

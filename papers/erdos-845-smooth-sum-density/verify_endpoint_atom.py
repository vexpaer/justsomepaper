"""Replay the wider strict exclusion and exact closed witness."""
from fractions import Fraction as F
from verify_deep_profile import R6, audit
from verify_atoms import locked

D=F(2**21,3**12)
a,b=F('.54736'),F('.55608')
aa,bb=F('.547361'),F('.556079')
x=F(3**26,2**43)
assert a<aa<bb<b and x<aa<bb<(D-2)*x and (bb-aa)/aa>F(1,63)
assert locked(D,x,35,R6%3**35)==4
assert audit(D,447,R6,a/(D-2),b,closed=False)==(1324,903,447,[])
print("Wider band: 1324 weights, 903 phases, strict death by 447, closed lock 35.")

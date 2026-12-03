#!/usr/bin/env python3
"""Generate the C1 leaf data; the Lean kernel independently checks every leaf.

Run from the paper directory: python generate_c1_cover.py . lean
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys
import types

# Pass the paper directory and the Lean project directory.
src, dst = Path(sys.argv[1]), Path(sys.argv[2])
sys.path.insert(0, str(src))
import c1_normal_form as c

@dataclass(frozen=True)
class Sec:
    value: c.Interval
    slope: c.Interval

    def __add__(self, other):
        o = lift(other)
        return Sec(self.value + o.value, self.slope + o.slope)
    __radd__ = __add__

    def __neg__(self): return Sec(-self.value, -self.slope)
    def __sub__(self, o): return self + -lift(o)
    def __rsub__(self, o): return lift(o) + -self

    def __mul__(self, o):
        o = lift(o)
        return Sec(self.value * o.value, self.slope * o.value + self.value * o.slope)
    __rmul__ = __mul__

    def inv(self):
        b = 1 / self.value
        return Sec(b, -self.slope * (b * b))

    def __truediv__(self, o): return self * lift(o).inv()
    def __rtruediv__(self, o): return lift(o) * self.inv()

    def __pow__(self, n):
        z = lift(1)
        for _ in range(n): z = z * self
        return z

def lift(v):
    return v if isinstance(v, Sec) else Sec(c.interval(v), c.interval(0))

scope = c.linearization.__globals__.copy()
scope['interval'] = lift
linearization = types.FunctionType(c.linearization.__code__, scope)

def checks(K, L):
    one, zero = c.interval(1), c.interval(0)
    a = c.kite_curve(Sec(K,one), Sec(L,zero)).slope
    b = c.kite_curve(Sec(K,zero), Sec(L,one)).slope
    k, l = Sec(K,-b/a), Sec(L,one)
    A = linearization(k,l)
    a,b,c_,d = [sum(A[i][j]*A[j][h] for j in (2,3))
        for i,h in ((0,0),(0,1),(1,0),(1,1))]
    T, D, delta = -a-d, a*d-b*c_, (a-d)**2+4*b*c_
    m = c.circulation(k,l)
    return (T.value.lo>0 and D.value.lo>0 and (25*D.value-4*T.value**2).lo>0
            and delta.slope.hi<0 and m.slope.hi<0)

def bracket(lo,hi):
    raw = c.enclose_k(lo,hi)
    n = 10**19
    scale = c.SCALE // n
    return Q(raw.lo // scale - 1,n), Q(raw.hi // scale + 1,n)

def leaves(lo,hi):
    a,b = bracket(lo,hi)
    try:
        ok = checks(c.Interval.bounds(a,b),c.Interval.bounds(lo,hi))
    except ArithmeticError:
        ok = False
    if ok:
        assert c.kite_curve(c.interval(a),c.interval(lo)).lo > 0
        assert c.kite_curve(c.interval(b),c.interval(hi)).hi < 0
        return [(lo,hi,a,b)]
    assert hi-lo>Q(1,10**10)
    mid=(lo+hi)/2
    return leaves(lo,mid)+leaves(mid,hi)

def r(x):
    return f"({x.numerator}/{x.denominator})"

def join(certs):
    """Each item is (str term, lo, hi). On ties split at a midpoint."""
    if len(certs)==1: return certs[0][0]
    p=len(certs)//2
    la,mi,rb=certs[0][1],certs[p][1],certs[-1][2]
    assert certs[p-1][2]==mi
    return (f"(C1Cover.join (a := {r(la)}) (b := {r(mi)}) (c := {r(rb)})"
            f" (by norm_num) (by norm_num) {join(certs[:p])} {join(certs[p:])})")

data=leaves(c.L_MIN,c.L_MAX)
projects=dst/'C1CoveredParts'
projects.mkdir(exist_ok=True)
parts=[]
for j in range(0,len(data),12):
    group=data[j:j+12]
    k=j//12
    lines=["module", "", "public import C1GlobalCore", "", "@[expose] public section", "",
           "namespace KiteDynamics", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 5000000", ""]
    names=[]
    for i,(lo,hi,a,b) in enumerate(group):
        name=f"c1Leaf{j+i:03}"
        lines += [f"private theorem {name} : C1Cover {r(lo)} {r(hi)} :=",
                  f"  C1Cover.leaf ⟨{r(a)},{r(b)}⟩ (by decide +kernel)", ""]
        names.append((name,lo,hi))
    part=f"c1CoveredPart{k:02}"
    lines += [f"theorem {part} : C1Cover {r(group[0][0])} {r(group[-1][1])} :=",
              "  "+join(names),"","end KiteDynamics",""]
    (projects/f'Part{k:02}.lean').write_text('\n'.join(lines))
    parts.append((part,group[0][0], group[-1][1]))
root=["module",""]+[f"public import C1CoveredParts.Part{i:02}" for i in range(len(parts))]
root+=["","@[expose] public section","","namespace KiteDynamics","",
       "/-- Exact rational cover of the entire closed C1 spectral window. -/",
       f"theorem c1WholeCover : C1Cover {r(data[0][0])} {r(data[-1][1])} :=",
       "  "+join(parts),"","end KiteDynamics",""]
(dst/'C1CoveredParts.lean').write_text('\n'.join(root))
print(f"{len(data)} exact candidate boxes in {len(parts)} Lean modules.", flush=True)

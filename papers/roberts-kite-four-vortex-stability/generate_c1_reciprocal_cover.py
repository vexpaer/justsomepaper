#!/usr/bin/env python3
"""Propose exact rational boxes for the compact C1 reciprocal spectrum.

Run from the project directory. The emitted Lean terms, not this generator,
check the branch bracket, coverage, and spectral signs.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from c1_normal_form import Interval, SCALE, interval, reciprocal_circulation, reciprocal_l


def regular(t,l):
    t2=t*t
    m=reciprocal_circulation(t,l)
    D=(1+t2)*(1+2*l*t-t2)
    Q=(1+l*t)*(1-3*t2)
    H=((5*l**3+l)+(3*l**4-3*l*l-2)*t)/(l+l*l*t)
    M=(4*(l+t*(3-t2)+5*l*t2)+Q*t*H)/(2*D)
    w0=(l+t*(5-3*t2)+9*l*t2)/(2*D)
    w=t*w0
    r0=(t2-1)/(1+t2)**2
    u0=-1/(1+l*t)**2
    r=t2*r0;u=t2*u0;s=2*t**3/(1+t2)**2
    R=(1-l*l)/(1+l*l)**2
    S=2*l/(1+l*l)**2
    f1=(M+m*l)/(2*(m+3))
    F2=(-m-3*m*l*t)/(2*(m+3))
    h=Fraction(1,2)+r+m*R+w
    a=h*f1-s+t*((m*S-3*s)*f1-m*u-3*r+w)
    b=h*F2+t*m*S+t*(m*S-3*s)*F2+t2*(-m*R+m*u)
    c=-l*(h*f1-s)+((t*M)*S-s)*f1-r+u
    d=-l*(h*F2+t*m*S)+((t*M)*S-s)*F2+t*(-(t*M)*R-u+w)
    e=-m*t*u0-3*t*r0-w0
    f=-m*R+m*u
    g=-r0+u0
    j=-M*R-t*u0-w0
    B00=a*e+b*g; B01=a*f+b*j; B10=c*e+d*g; B11=c*f+d*j
    return -B00-B11,(B00-B11)**2+4*B01*B10

reciprocal_l = lru_cache(None)(reciprocal_l)
leaves = []


def cover(a, b):
    t = Interval.bounds(a, b)
    l = Interval(reciprocal_l(interval(b)).lo, reciprocal_l(interval(a)).hi)
    try:
        T, delta = regular(t, l)
        if T.hi < 0 or delta.hi < 0:
            leaves.append((str(a), str(b), l.lo, l.hi, 'trace' if T.hi < 0 else 'delta'))
            return len(leaves) - 1
    except ArithmeticError:
        pass
    if b-a <= Fraction(1, 10**9):
        raise ArithmeticError(f"cover stalled at [{a}, {b}]")
    m = (a+b)/2
    return (str(m), cover(a, m), cover(m, b))


d = {'tree': cover(Fraction(0), Fraction('0.527'))}
scale=10**10
def rat(x):
    q=Fraction(x)
    if q.denominator==1: return str(q.numerator)
    return f'{q.numerator}/{q.denominator}'
def ts(n):
    a,b,lo,hi,_=leaves[n]
    lo=lo*scale//SCALE-1
    hi=-((-hi*scale)//SCALE)+1
    return a,b,rat(Fraction(lo,scale)),rat(Fraction(hi,scale))
def nt(q):
    return f'({rat(q)})'
def box(n):
    a,b,lo,hi=ts(n)
    return f'⟨{a},{b}⟩ ⟨{lo},{hi}⟩'
def num(t):
    return 1 if isinstance(t,int) else num(t[1])+num(t[2])
def ext(t,left):
    return t if isinstance(t,int) else ext(t[1] if left else t[2],left)
def typ(t):
    return f'Cover {nt(leaves[ext(t,True)][0])} {nt(leaves[ext(t,False)][1])}'
def proof(t,hooks=None):
    if hooks is not None and id(t) in hooks: return hooks[id(t)]
    if isinstance(t,int):
        return f'(Cover.leaf ⟨{ts(t)[2]},{ts(t)[3]}⟩ (by decide +kernel))'
    return f'(Cover.join (b := {nt(t[0])}) (by norm_num) (by norm_num)\n    {proof(t[1],hooks)}\n    {proof(t[2],hooks)})'
def split(t,lim):
    if num(t)<=lim:
        yield t
    else:
        yield from split(t[1],lim)
        yield from split(t[2],lim)
header='module\n\npublic import C1ReciprocalSigns\n\n@[expose] public section\n\nnamespace KiteDynamics.C1ReciprocalCert\n\n'
limits='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n'
base=Path(__file__).resolve().parent/'lean'
ps=base/'C1ReciprocalParts'
ps.mkdir(exist_ok=True)
hooks={}
imports=[]
for i,t in enumerate(split(d['tree'],32)):
    n=f'reciprocalPart{i:02d}'
    hooks[id(t)]=n
    name=f'Part{i:02d}'
    imports.append(f'public import C1ReciprocalParts.{name}')
    lines=[]
    sh={}
    for j,node in enumerate(split(t,4)):
        nm=f'{n}Chunk{j:02d}'
        sh[id(node)]=nm
        lines.append(f'{limits}private theorem {nm} : {typ(node)} :=\n  {proof(node)}\n')
    lines.append(f'{limits}theorem {n} : {typ(t)} :=\n  {proof(t,sh)}\n')
    (ps/(name+'.lean')).write_text(header+'\n'.join(lines)+'\nend KiteDynamics.C1ReciprocalCert\n')
(base/'C1ReciprocalParts.lean').write_text('module\n\n'+'\n'.join(imports)+'\n\n@[expose] public section\n\nnamespace KiteDynamics.C1ReciprocalCert\n\n'+limits+
f'theorem fullCover : {typ(d["tree"])} :=\n  {proof(d["tree"],hooks)}\n\nend KiteDynamics.C1ReciprocalCert\n')
print(len(leaves), 'leaves in', len(hooks), 'Lean parts:', dict(Counter(x[-1] for x in leaves)))

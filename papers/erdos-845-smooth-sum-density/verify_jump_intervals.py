"""Replay oriented endpoint jumps and the effective finite candidate reduction."""
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
from verify_deep_profile import R6

HERE = Path(__file__).resolve().parent
ATOM = F(2**21, 3**12)
BETA_LIMIT = 3660

def valuations(h, left, upper):
    """All dyadic weights per ternary row in the given fixed annulus."""
    out = []
    for j in range(h):
        P = 3**j
        num, den = left.numerator, left.denominator * P
        e = num.bit_length() - den.bit_length()
        w = P * F(2)**e
        while w < left:
            w *= 2
        while w / 2 >= left:
            w /= 2
        row = []
        while w <= upper:
            row.append(w)
            w *= 2
        out.append(row)
    return out

def layout(C, left, right, h):
    rows = valuations(h, left, C * right)
    walls = sorted({left, right} | {b for rr in rows for w in rr
                                    for b in (w, w/C) if left < b < right})
    phases = walls + [(a+b)/2 for a,b in pairwise(walls)]
    return rows, phases

def population(C, x, h, residue, rows, strict=False):
    """Exact subset propagation, independent of the joint search."""
    D = 1 << (2*h + 60)
    R = residue * D
    curr = {0}
    for j, rr in enumerate(rows):
        B = {0}
        for w in rr:
            if x <= w and (w < C*x if strict else w <= C*x):
                v = w * D
                assert v.denominator == 1
                B |= {b + v.numerator for b in B}
        m = 3 ** (j+1)
        curr = {a + b for a in curr for b in B if (a+b-R) % m == 0}
        if not curr:
            return 0, j+1
    return len(curr), h

def check_band(lo, hi, sign, h, R, expected_n, mode):
    assert 3 < lo < hi < 4 and R % 3 == 2 and R < 3**h
    if sign == '+':
        winner = 2/lo
        left, right = 2/(hi*(hi-2)), F(1,2)
    else:
        assert sign == '-'
        winner = F(1,2)
        left, right = 2/hi, (hi-2)/2
    assert left < right
    assert mode in ('closed','strict-upper')
    if mode == 'strict-upper':
        assert hi == F(3**29, 2**44)
    strict = mode == 'strict-upper'
    rows, phases = layout(hi, left, right, h)
    assert all(population(hi,x,h,R,rows,strict)[0] == 0 for x in phases)
    N, _ = population(lo,winner,h,R,valuations(h,winner,lo*winner))
    assert N == expected_n and N > 0
    return len(phases)

def candidate_pairs(lo, hi, B):
    """Enumerate only the ternary exponent; normalise the dyadic factor exactly."""
    lo, hi = lo*(lo-2), hi*(hi-2)
    assert 4 <= lo < hi < 8
    n = 1
    out = []
    for b in range(1,B):
        n *= 3
        # Positive b: n is not a power of two, nor is its reciprocal.
        k = n.bit_length()
        for a,t,p,q in ((3-k,b,n,1),(k+2,-b,1,n)):
            x,y = (p<<a,q) if a>=0 else (p,q<<(-a))
            assert 4*y < x < 8*y
            if lo.numerator*y < x*lo.denominator and x*hi.denominator < hi.numerator*y:
                out.append((a,t))
    return sorted(out,key=lambda u:u[1])

def candidate_text(pairs):
    return '# a b in C(C-2) = 2^a 3^b; candidates only, not actual exceptions\n' + ''.join(
           f'{a}\t{b}\n' for a,b in pairs)

def rotation_bounds(n,C):
 a=[];x=F(1)
 for _ in range(n):
  a.append(x);x*=3
  while x>=2:x/=2
 E={F(1),F(2)}
 for u in a:
  for v in (F(3,2), C/2, F(2), F(3), C):
   if 1<v/u<2:E.add(v/u)
 E=sorted(E)
 def obj(t):
  z=[v*t if v*t<2 else v*t/2 for v in a]
  return sum(2*y for y in z if F(3,2)<=y<=C/2),9*sum(y*y for y in z)
 lower=None;upper=None
 for x in E:
  d,q=obj(x);lower=d if lower is None else min(lower,d);upper=q if upper is None else max(upper,q)
 for x,y in zip(E,E[1:]):
  mid=(x+y)/2;d,q=obj(mid)
  lower=min(lower,d*x/mid)
  upper=max(upper,q*(y/mid)**2)
 return lower,upper

def main():
    ends = []
    for sign in '+-':
        end = F(323,100)
        for line in (HERE/'jump-intervals.tsv').read_text().splitlines():
            if line.startswith('#') or not line.strip():
                continue
            direction,lo,hi,h,R,N,mode = line.split()
            if direction != sign:
                continue
            lo,hi,h,R,N = F(lo),F(hi),int(h),int(R),int(N)
            assert lo <= end < hi
            cells=check_band(lo,hi,sign,h,R,N,mode)
            print(sign, lo, hi, h, cells, N, mode)
            end=hi
        ends.append(end)
    Cmin=min(ends)
    assert Cmin >= F(39,10)
    # Uniform over starting phase: use exact endpoints and one-sided values.
    dl, vu = rotation_bounds(41,F(39,10))
    assert dl > 41*F(31,25) and vu < 41*F(2003,100)
    # An additional certificate excludes the negative-valuation resonance b=-7.
    lc,hc = F(391401,100000),F(97851,25000)
    R = int("935403504675017077314103823747817850081084904778273482676983168595710030544858562637244922417855935602582107462867873109923583824228830869138557007134165520647390182318864872569768158400289")
    n=check_band(lc,hc,'-',397,R,114,'closed')
    a0,b0=14,-7
    k=F(2)**a0 * F(3)**b0
    assert lc*(lc-2)<k<hc*(hc-2)
    print('isolated excluded resonance',a0,b0,'phase tests',n)
    h=447; x=F(15,16); C=F(161,50)
    rows=valuations(h,x,C*x)
    n,_ = population(C,x,h,R6,rows)
    assert rows[-1][0]==3**446*F(2)**(-706)
    assert n==38 and n*3*rows[-1][0]/x>200
    pairs=candidate_pairs(Cmin,ATOM,BETA_LIMIT)
    pairs.remove((a0,b0))
    assert (HERE/'remaining-resonances.tsv').read_text() == candidate_text(pairs)
    print('paired endpoint coverage through',Cmin,
          'remaining arithmetic candidates',len(pairs))
if __name__=='__main__':
    main()

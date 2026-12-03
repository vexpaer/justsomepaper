#!/usr/bin/env python3
"""Outward-rounded certificates for the C1 reduced vortex Hamiltonian."""

from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt


SCALE = 10**42


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @classmethod
    def point(cls, value):
        scaled = Fraction(value) * SCALE
        return cls(scaled.numerator // scaled.denominator,
                   -((-scaled.numerator) // scaled.denominator))

    @classmethod
    def bounds(cls, lo, hi):
        return cls(cls.point(lo).lo, cls.point(hi).hi)

    def __add__(self, other):
        if isinstance(other, (Differential, Split)):
            return NotImplemented
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        if isinstance(other, (Differential, Split)):
            return NotImplemented
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, (Differential, Split)):
            return NotImplemented
        other = interval(other)
        corners = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(corners) // SCALE, -((-max(corners)) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, (Differential, Split)):
            return NotImplemented
        other = interval(other)
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("denominator interval contains zero")
        reciprocal = Interval(SCALE**2 // other.hi, -((-SCALE**2) // other.lo))
        return self * reciprocal

    def __rtruediv__(self, other):
        return interval(other) / self

    def __pow__(self, exponent):
        value = interval(1)
        for _ in range(exponent):
            value *= self
        return value

    def sqrt(self):
        if self.lo < 0:
            raise ArithmeticError("negative square-root interval")
        low = isqrt(self.lo * SCALE)
        high = isqrt(self.hi * SCALE)
        return Interval(low, high + (high**2 < self.hi * SCALE))

    def within(self, lo, hi):
        return interval(lo).hi < self.lo and self.hi < interval(hi).lo

    def __str__(self):
        return f"[{self.lo / SCALE:.12g}, {self.hi / SCALE:.12g}]"


@dataclass(frozen=True)
class Differential:
    value: Interval
    slope: Interval

    def __add__(self, other):
        other = differential(other)
        return Differential(self.value + other.value, self.slope + other.slope)

    __radd__ = __add__

    def __neg__(self):
        return Differential(-self.value, -self.slope)

    def __sub__(self, other):
        return self + (-differential(other))

    def __rsub__(self, other):
        return differential(other) + (-self)

    def __mul__(self, other):
        other = differential(other)
        return Differential(self.value*other.value, self.slope*other.value + self.value*other.slope)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = differential(other)
        quotient = self.value / other.value
        return Differential(quotient, (self.slope - quotient*other.slope)/other.value)

    def __rtruediv__(self, other):
        return differential(other) / self

    def __pow__(self, exponent):
        return Differential(self.value**exponent, exponent*self.value**(exponent-1)*self.slope)


@dataclass(frozen=True)
class Split:
    """Exact representation a + m*b, with regular coefficients near m=0."""
    base: Interval
    factor: Interval
    m: Interval

    def lift(self, value):
        return value if isinstance(value, Split) else Split(interval(value), interval(0), self.m)

    def evaluate(self):
        return self.base + self.m*self.factor

    def __add__(self, other):
        other = self.lift(other)
        return Split(self.base + other.base, self.factor + other.factor, self.m)

    __radd__ = __add__

    def __neg__(self):
        return Split(-self.base, -self.factor, self.m)

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return self.lift(other) + (-self)

    def __mul__(self, other):
        other = self.lift(other)
        return Split(self.base*other.base,
                     self.base*other.factor + self.factor*other.evaluate(), self.m)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.lift(other)
        value = self.base/other.base
        return Split(value, (self.factor - value*other.factor)/other.evaluate(), self.m)

    def __rtruediv__(self, other):
        return self.lift(other) / self


def differential(value):
    return value if isinstance(value, Differential) else Differential(interval(value), interval(0))


def interval(value):
    return value if isinstance(value, Interval) else Interval.point(value)


ZERO = (0, 0, 0, 0)
UNIT = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
MONOMIALS = {
    degree: tuple(e for e in product(range(degree + 1), repeat=4) if sum(e) == degree)
    for degree in range(5)
}


def add(*polys):
    result = {}
    for poly in polys:
        for exponent, value in poly.items():
            result[exponent] = result.get(exponent, 0) + value
    return result


def scale(poly, scalar):
    return {exponent: value * scalar for exponent, value in poly.items()}


def mul(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            exponent = tuple(i + j for i, j in zip(a, b))
            if sum(exponent) <= 4:
                result[exponent] = result.get(exponent, 0) + x * y
    return result


def series(poly, coefficients):
    power, result = {ZERO: interval(1)}, {}
    for coefficient in coefficients:
        power = mul(power, poly)
        result = add(result, scale(power, coefficient))
    return result


def derivative(poly, i):
    return {tuple(a - b for a, b in zip(e, UNIT[i])): e[i] * val
            for e, val in poly.items() if e[i]}


def homogeneous(poly, degree):
    return {e: val for e, val in poly.items() if sum(e) == degree}


def kite_curve(k, l):
    return ((l**2 - 3) * (k**3 * l + k**2 * l**2)
            + (5 * l**3 + l) * k + 3 * l**4 - 3 * l**2 - 2)


def circulation(k, l):
    return -k * (k + l) * (k**2 - 3) * (l**2 + 1) / (2 * (k**2 + 1) * (k**2 + 2*k*l - 1))


def kite_k(l, tolerance=Fraction(1, 10**35)):
    """Enclose the larger positive zero using endpoint signs."""
    lo, hi = Fraction(3, 2), Fraction(2)
    assert kite_curve(interval(lo), l).lo > 0
    assert kite_curve(interval(hi), l).hi < 0
    while hi - lo > tolerance:
        mid = (lo + hi) / 2
        value = kite_curve(interval(mid), l)
        if value.lo > 0:
            lo = mid
        elif value.hi < 0:
            hi = mid
        else:
            raise ArithmeticError("inconclusive bisection sign")
    return Interval.bounds(lo, hi)


def matrix_product(left, right):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*right)] for row in left]


def matrix_vector(matrix, vector):
    return [sum(a*b for a, b in zip(row, vector)) for row in matrix]


def solve(matrix, rhs):
    """Enclose the solution by interval elimination with nonzero pivots."""
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for i in range(len(rhs)):
        pivot = max(range(i, len(rhs)), key=lambda j: abs(interval(rows[j][i]).lo + interval(rows[j][i]).hi))
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for j in range(i+1, len(rhs)):
            ratio = interval(rows[j][i]) / rows[i][i]
            for column in range(i+1, len(rhs)+1):
                rows[j][column] -= ratio * rows[i][column]
    answer = [interval(0)] * len(rhs)
    for i in reversed(range(len(rhs))):
        answer[i] = (rows[i][-1] - sum(rows[i][j] * answer[j] for j in range(i+1, len(rhs)))) / rows[i][i]
    return answer


def hamiltonian_jet(k, l, m):
    """Hamiltonian jet in (Re p, Re r, Im p+k, Im r-l) on fixed impulse."""
    total = 3 + m
    g11, g12, g22 = Fraction(2,3) + m/(3*total), -m/total, 3*m/total
    u, v, dy, dz = ({e: interval(1)} for e in UNIT)
    impulse = add(scale(add(mul(u, u), mul(dy, dy), scale(dy, -2*k)), g11),
                  scale(add(mul(u, v), mul(dy, dz), scale(dy, l), scale(dz, -k)), 2*g12),
                  scale(add(mul(v, v), mul(dz, dz), scale(dz, 2*l)), g22))
    q = add({ZERO: interval(1)},
            series(impulse, [Fraction(-1, 4), Fraction(-1, 32),
                             Fraction(-1, 128), Fraction(-5, 2048)]))
    y, z = add({ZERO: -k}, dy), add({ZERO: l}, dz)
    jet = {}
    for x, ycoord, x0, y0, strength in [
        (scale(q, 2), {}, interval(2), interval(0), interval(1)),
        *[(add(u, scale(q, sign)), y, interval(sign), -k, interval(1))
          for sign in (-1, 1)],
        *[(add(v, scale(q, sign)), z, interval(sign), l, m)
          for sign in (-1, 1)],
        (add(u, scale(v, -1)), add(y, scale(z, -1)), interval(0), -k-l, m),
    ]:
        nonconstant = add(mul(x, x), mul(ycoord, ycoord))
        nonconstant.pop(ZERO, None)
        normalized = scale(nonconstant, 1/(x0*x0+y0*y0))
        jet = add(jet, scale(series(normalized, [Fraction(1), Fraction(-1, 2),
                                                Fraction(1, 3), Fraction(-1, 4)]), -strength/2))
    return jet


def hessian_of(jet):
    return [[derivative(derivative(jet, i), j).get(ZERO, interval(0))
             for j in range(4)] for i in range(4)]


def reduced_jet(k, l):
    m = circulation(k, l)
    total = 3 + m
    g11, g12, g22 = (m+2)/total, -m/total, 3*m/total
    geom = [[g11, g12], [g12, g22]]
    inverse = [[interval(Fraction(3,2)), interval(Fraction(1,2))],
               [interval(Fraction(1,2)), 1/m + Fraction(1,2)]]
    omega = [[0, 0, *geom[0]], [0, 0, *geom[1]],
             *[[-a, -b, 0, 0] for a, b in geom]]
    poisson = [[0, 0, *inverse[0]], [0, 0, *inverse[1]],
               *[[-a, -b, 0, 0] for a, b in inverse]]
    jet = hamiltonian_jet(k, l, m)
    return m, omega, poisson, matrix_product(poisson, hessian_of(jet)), jet


def spectral(matrix):
    squared = matrix_product(matrix, matrix)
    fourth = matrix_product(squared, squared)
    trace = sum(squared[i][i] for i in range(4))
    T = -trace/2
    D = trace**2/8 - sum(fourth[i][i] for i in range(4))/4
    return T, D, T*T - 4*D


def remove_cubics(matrix, poisson, jet):
    cubic = homogeneous(jet, 3)
    even = [e for e in MONOMIALS[3] if (e[0]+e[1]) % 2 == 0]
    odd = [e for e in MONOMIALS[3] if (e[0]+e[1]) % 2 == 1]
    vector_field = [dict(zip(UNIT, row)) for row in matrix]
    columns = [
        add(*(mul(derivative({e: interval(1)}, i), vector_field[i]) for i in range(4)))
        for e in odd
    ]
    coefficients = solve([[column.get(e, 0) for column in columns] for e in even],
                         [cubic.get(e, interval(0)) for e in even])
    chi = dict(zip(odd, coefficients))
    correction = add(*(scale(mul(derivative(cubic, i), derivative(chi, j)),
                               poisson[i][j] / 2 if isinstance(poisson[i][j], Interval) else 0)
                       for i in range(4) for j in range(4) if poisson[i][j] != 0))
    return add(homogeneous(jet, 4), correction)


def average_quartic(quartic, vectors, moments):
    variables = [{e: vector[i] for e, vector in zip(UNIT, vectors)} for i in range(4)]
    expansion = {}
    for exponent, value in quartic.items():
        poly = {ZERO: value}
        for coordinate, power in zip(variables, exponent):
            for _ in range(power):
                poly = mul(poly, coordinate)
        expansion = add(expansion, poly)
    return sum(expansion.get(e, 0)*value for e, value in moments.items())


def hopf_coefficient(k, l):
    m, omega, poisson, A, jet = reduced_jet(k, l)
    T, _, _ = spectral(A)
    s = T/2
    squared = matrix_product(A, A)
    R = [[squared[i][j] + (s if i == j else 0) for j in range(4)] for i in range(4)]
    AR = matrix_product(A, R)
    # On the double-imaginary locus N=-A(A²+sI)/(2s) is the nilpotent part.
    u = [1, 0, 0, 0]
    v = [-row[0]/(2*s) for row in AR]
    w = matrix_vector(A, v)
    nilpotent_sign = sum(x*y for x, y in zip(v, matrix_vector(omega, u)))
    quartic = remove_cubics(A, poisson, jet)
    moment = {(4,0,0,0): Fraction(3,8), (2,2,0,0): 1/(8*s), (0,4,0,0): 3/(8*s*s)}
    average = average_quartic(quartic, [v, w], moment)
    return m, s, nilpotent_sign, average


def isoenergetic_coefficient(k, l):
    m, omega, poisson, _, jet = reduced_jet(k, l)
    A = linearization(k, l)
    T, _, delta = shape_spectrum(k, l)
    delta = Interval(max(0, delta.lo), max(0, delta.hi))
    root = delta.sqrt()
    small = (T - root) / 2
    big = (T + root) / 2
    two_modes = [small, big]
    A2 = matrix_product(A, A)
    vectors = [[row[0] + (s if i == 0 else 0) for i, row in enumerate(A2)]
               for s in reversed(two_modes)]
    velocities = [matrix_vector(A, v) for v in vectors]
    # Both g values have the same strictly negative sign at the collision.
    # The omitted common factor sqrt(delta) cancels from the zero-energy ray.
    g = [sum(w[i]*omega[i][0] for i in range(4)) / 2 for w in velocities]
    weights = [-g[1], -g[0]]
    quartic = remove_cubics(A, poisson, jet)
    value = mixed_mode_average(quartic, vectors, velocities, two_modes, weights)
    return m, small, big, g, value


def mixed_mode_average(quartic, vectors, velocities, frequencies_squared, weights):
    covariances = [
        [[weight * (v[i]*v[j] + w[i]*w[j]/s) for j in range(4)] for i in range(4)]
        for v, w, s, weight in zip(vectors, velocities, frequencies_squared, weights)
    ]
    first, second = covariances
    total = interval(0)
    for exponent, coefficient in quartic.items():
        i, j, k, l = [i for i, power in enumerate(exponent) for _ in range(power)]
        moment = interval(0)
        for a, b, c, d in [(i,j,k,l), (i,k,j,l), (i,l,j,k)]:
            moment += (first[a][b]*first[c][d]+second[a][b]*second[c][d])/8
            moment += (first[a][b]*second[c][d]+second[a][b]*first[c][d])/4
        total += coefficient*moment
    return total


def linearization(k, l):
    """Differentiate the rotating-gauge velocity, including at m=0."""
    m = circulation(k, l)
    g11, g12, g22 = (m+2)/(m+3), -m/(m+3), 3*m/(m+3)
    omega = interval(Fraction(1, 2)) + 1/(1+k*k) + m/(1+l*l)
    positions = [(-1, 0), (1, 0), (0, -k), (0, l)]
    circulations = [1, 1, 1, m]
    cols = []
    for x, X, y, Y in UNIT:
        q = ((g11*k-g12*l)*y + (g12*k-g22*l)*Y)/2
        displacements = [(-q, 0), (q, 0), (x, y), (X, Y)]
        values = []
        for i, ((a, b), (u, v)) in enumerate(zip(positions, displacements)):
            dx, dy = interval(0), interval(0)
            for j, ((c, d), (s, t)) in enumerate(zip(positions, displacements)):
                if i != j:
                    aij, bij = a-c+interval(0), b-d+interval(0)
                    denominator = (aij*aij + bij*bij)**2
                    real = circulations[j]*(aij*aij - bij*bij)/denominator
                    imag = circulations[j]*2*aij*bij/denominator
                    dx += imag*(u-s) - real*(v-t)
                    dy -= real*(u-s) + imag*(v-t)
            values.append((dx, dy))
        angular = (values[1][1]-values[0][1])/2 - omega*q
        xmean, ymean = [(a+b)/2 for a, b in zip(values[0], values[1])]
        cols.append([values[2][0]-xmean+omega*y-k*angular,
                     values[3][0]-xmean+omega*Y+l*angular,
                     values[2][1]-ymean-omega*x,
                     values[3][1]-ymean-omega*X])
    return [list(row) for row in zip(*cols)]


def curve_partials(k, l):
    fk = (l*l-3)*(3*k*k*l+2*k*l*l)+5*l**3+l
    fl = 2*l*(k**3*l+k*k*l*l)+(l*l-3)*(k**3+2*k*k*l)+(15*l*l+1)*k+12*l**3-6*l
    return fk, fl


def shape_spectrum(k, l):
    """T, D, discriminant from the square on the real-coordinate plane."""
    A = linearization(k, l)
    entries = [[sum(A[i][j]*A[j][t] for j in (2, 3)) for t in (0, 1)]
               for i in (0, 1)]
    (a, b), (c, d) = entries
    return -a-d, a*d-b*c, (a-d)**2+4*b*c


L_MIN = Fraction("1.19175")
L_MAX = Fraction("1.234")
HOPF_LOW = Fraction("1.233772654307")
HOPF_HIGH = Fraction("1.233772654309")


def enclose_k(lo, hi, tolerance=Fraction(1, 10**25)):
    # The proof in check_c1_spectrum gives k'(l)>0 on this whole domain.
    return Interval(kite_k(interval(lo), tolerance).lo, kite_k(interval(hi), tolerance).hi)


def check_c1_spectrum():
    k_domain = Interval.bounds("1.5", "2")
    l_domain = Interval.bounds(L_MIN, L_MAX)
    fk, fl = curve_partials(k_domain, l_domain)
    assert fk.hi < 0 < fl.lo
    assert kite_curve(interval("1.5"), l_domain).lo > 0
    assert kite_curve(interval(2), l_domain).hi < 0
    k_min, k_max = kite_k(interval(L_MIN)), kite_k(interval(L_MAX))
    assert (k_min*k_min-3).hi < 0 < (k_max*k_max-3).lo

    # Each successful interval proves strict monotonicity and the ratio bound
    # for the entire interval, including the m=0 endpoint of the continuation.
    boxes = [(L_MIN, L_MAX)]
    count = 0
    while boxes:
        lo, hi = boxes.pop()
        l = Interval.bounds(lo, hi)
        k = enclose_k(lo, hi)
        fk, fl = curve_partials(k, l)
        K, L = Differential(k, -fl/fk), Differential(l, interval(1))
        T, D, discriminant = shape_spectrum(K, L)
        m = circulation(K, L)
        assert hi-lo > Fraction(1, 10**10), "spectral sign subdivision stalled"
        if (T.value.lo > 0 and D.value.lo > 0
                and (25*D.value-4*T.value**2).lo > 0
                and discriminant.slope.hi < 0 and m.slope.hi < 0):
            count += 1
        else:
            mid = (lo + hi)/2
            boxes.extend(((lo, mid), (mid, hi)))
    for endpoint, sign in [(HOPF_LOW, 1), (HOPF_HIGH, -1)]:
        l = interval(endpoint)
        assert (sign*shape_spectrum(kite_k(l), l)[2]).lo > 0
    print(f"C1 spectrum: {count} interval boxes, unique local collision, no 1:2 or 1:3 resonance.")


def reciprocal_curve(t, l):
    return (l*l-3)*(l+l*l*t) + (5*l**3+l)*t*t + (3*l**4-3*l*l-2)*t**3


def reciprocal_circulation(t, l):
    return -(1+l*t)*(1-3*t*t)*(1+l*l)/(2*(1+t*t)*(1+2*l*t-t*t))


def reciprocal_l(t):
    lo, hi = Fraction("1.23"), Fraction("1.733")
    assert reciprocal_curve(t, interval(lo)).hi < 0 < reciprocal_curve(t, interval(hi)).lo
    while hi-lo > Fraction(1, 10**23):
        mid = (lo+hi)/2
        value = reciprocal_curve(t, interval(mid))
        if value.hi < 0:
            lo = mid
        elif value.lo > 0:
            hi = mid
        else:
            raise ArithmeticError("inconclusive reciprocal bisection")
    return Interval.bounds(lo, hi)


def full_trace_near_infinity(t, l, m):
    """Reduced T from the trace of the full rotating derivative."""
    zero = interval(0)
    strength = (1,1,1,m)
    x, y = (-1,1,0,0), (zero,zero,zero,l)
    real = [[zero]*4 for _ in range(4)]
    imag = [[zero]*4 for _ in range(4)]
    for i in range(4):
        for j in range(i+1,4):
            dx, dy = x[i]-x[j], y[i]-y[j]
            if i == 2 or j == 2:
                dx, dy = t*dx, t*dy + (1 if j == 2 else -1)
                weight = t*t
            else:
                dx, weight = interval(dx), interval(1)
            denominator = (dx*dx+dy*dy)**2
            r = weight*(dx*dx-dy*dy)/denominator
            v = weight*2*dx*dy/denominator
            for p, q in [(i,j),(j,i)]:
                real[p][q], imag[p][q] = -strength[q]*r, -strength[q]*v
                real[p][p] += strength[q]*r
                imag[p][p] += strength[q]*v
    omega = Fraction(1,2)+t*t/(1+t*t)+m/(1+l*l)
    trace = sum(real[i][j]*real[j][i]+imag[i][j]*imag[j][i] for i in range(4) for j in range(4))
    return 3*omega*omega-trace


def check_unstable_band():
    split = Fraction("0.265")
    end = Fraction("0.527")
    assert reciprocal_l(interval(end)).hi < interval(L_MAX).lo
    boxes = [(Fraction(0), split), (split, end)]
    count = 0
    while boxes:
        lo, hi = boxes.pop()
        t, l = Interval.bounds(lo, hi), Interval(reciprocal_l(interval(hi)).lo,
                                                  reciprocal_l(interval(lo)).hi)
        try:
            m = reciprocal_circulation(t, l)
            if lo >= split:
                T, _, delta = shape_spectrum(1/t, l)
                unstable = T.hi < 0 or delta.hi < 0
            else:
                unstable = full_trace_near_infinity(t, l, m).hi < 0
            t_deriv = l*l*(l*l-3)+2*(5*l**3+l)*t+3*(3*l**4-3*l*l-2)*t*t
            l_deriv = 3*l*l-3+(4*l**3-6*l)*t+(15*l*l+1)*t*t+(12*l**3-6*l)*t**3
            m_deriv = reciprocal_circulation(Differential(t,interval(1)), Differential(l,-t_deriv/l_deriv))
            certified = unstable and m_deriv.slope.lo > 0
        except ArithmeticError:
            certified = False
        if certified:
            count += 1
        else:
            assert hi-lo > Fraction(1, 10**10), "unstable branch subdivision stalled"
            mid = (lo+hi)/2
            boxes.extend(((lo,mid),(mid,hi)))
    print(f"C1 far branch: {count} interval boxes, each with T<0 or discriminant<0.")


def check_hopf():
    l = Interval.bounds(HOPF_LOW, HOPF_HIGH)
    m, s, sign, average = hopf_coefficient(enclose_k(HOPF_LOW, HOPF_HIGH), l)
    assert m.within("-0.133786199", "-0.133786197")
    assert s.within("0.41362", "0.41363")
    assert sign.within("0.01062", "0.01064")
    assert average.within("0.00000001399", "0.00000001401")
    print(f"Hopf normal form: m={m}, s={s}, nilpotent sign={sign}, averaged quartic={average}.")


def divided_by_m(value):
    assert isinstance(value, Split) and value.base.lo == value.base.hi == 0
    return value.factor


def factored_poisson(gradient, m):
    """Apply the exact Poisson matrix after removing its apparent 1/m pole."""
    result = []
    for sign, first, tracer in [(1, 2, 3), (-1, 0, 1)]:
        g, h = gradient[first], gradient[tracer]
        h_div = divided_by_m(h)
        result.extend((sign*(Fraction(3,2)*g+h/2), sign*(g/2+h/2+h_div)))
    return result


def factored_quartic(m, A, jet):
    cubic = homogeneous(jet, 3)
    even = [e for e in MONOMIALS[3] if (e[0]+e[1]) % 2 == 0]
    odd = [e for e in MONOMIALS[3] if (e[0]+e[1]) % 2 == 1]

    def involves_tracer(exponent):
        return bool(exponent[1] or exponent[3])

    def coeff(e, col):
        value = col.get(e, m.lift(0))
        return divided_by_m(value) if involves_tracer(e) else value.evaluate()

    vector_field = [dict(zip(UNIT, row)) for row in A]
    cols = []
    for e in odd:
        monomial = {e: m if involves_tracer(e) else m.lift(1)}
        cols.append(add(*(mul(derivative(monomial, i), vector_field[i]) for i in range(4))))
    values = solve([[coeff(e, col) for col in cols] for e in even],
                   [coeff(e, cubic) for e in even])
    chi = {e: (m if involves_tracer(e) else m.lift(1))*v for e, v in zip(odd, values)}

    # Apply the Poisson matrix coefficientwise to the quadratic gradient.
    grad = [derivative(chi, i) for i in range(4)]
    flow = [{} for _ in range(4)]
    for e in MONOMIALS[2]:
        vals = factored_poisson([p.get(e, m.lift(0)) for p in grad], m)
        for i, val in enumerate(vals):
            flow[i][e] = val
    correction = add(*(scale(mul(derivative(cubic, i), flow[i]), Fraction(1,2))
                       for i in range(4)))
    return add(homogeneous(jet, 4), correction)


def endpoint_twist(k, l):
    m_value = circulation(k, l)
    m = Split(interval(0), interval(1), m_value)
    jet = hamiltonian_jet(k, l, m)
    A = [list(row) for row in zip(*(factored_poisson([m.lift(v) for v in col], m)
                                    for col in zip(*hessian_of(jet))))]
    A2 = matrix_product(A, A)
    a, b = A2[0][:2]
    c, d = A2[1][:2]
    T = -(a+d).evaluate()
    root = ((a-d)*(a-d) + 4*b*c).evaluate().sqrt()
    small, big = (T-root)/2, (T+root)/2
    # det(A²+s_big I)=0 implies a+s_big = -b*c/(-s_big-d).
    first = [-b*c/(-big-d.evaluate()), c, m.lift(0), m.lift(0)]
    second = [a+small, c, m.lift(0), m.lift(0)]
    velocities = [matrix_vector(A, v) for v in (first, second)]
    # omega(v,e_1) = -G_11*v_3 - G_12*v_4, in one-based indices.
    g11 = Fraction(2,3)+m/(3*(3+m))
    g12 = -m/(3+m)
    g, G = [-(g11*w[2] + g12*w[3])/2 for w in velocities]
    quartic = factored_quartic(m, A, jet)
    average = mixed_mode_average(quartic, [first, second], velocities, [small, big], [-G,-g])
    return small, big, divided_by_m(g), G.evaluate(), divided_by_m(average)


ELLIPTIC_SPLIT = Fraction("1.192")


def check_elliptic_boxes(box, endpoint=False):
    pending = [box]
    count = 0
    while pending:
        lo, hi = pending.pop()
        assert hi-lo > Fraction(1, 10**11), "quartic subdivision stalled"
        l, k = Interval.bounds(lo, hi), enclose_k(lo, hi)
        try:
            if endpoint:
                s, t, g_over_m, G, value_over_m = endpoint_twist(k, l)
                verified = min(s.lo, t.lo, g_over_m.lo) > 0 > max(G.hi, value_over_m.hi)
            else:
                m, s, t, g, value = isoenergetic_coefficient(k, l)
                verified = max(m.hi, *(x.hi for x in g)) < 0 < min(s.lo, t.lo, value.lo)
        except ArithmeticError:
            verified = False
        if verified:
            count += 1
        else:
            mid = (lo+hi)/2
            pending.extend(((lo, mid), (mid, hi)))
    return count


def check_elliptic_band(jobs):
    endpoint_count = check_elliptic_boxes((L_MIN, ELLIPTIC_SPLIT), endpoint=True)
    steps = 32
    nodes = [ELLIPTIC_SPLIT + (HOPF_HIGH-ELLIPTIC_SPLIT)*i/steps for i in range(steps+1)]
    boxes = list(zip(nodes, nodes[1:]))
    if jobs > 1:
        with ProcessPoolExecutor(jobs) as pool:
            band_count = sum(pool.map(check_elliptic_boxes, boxes))
    else:
        band_count = sum(map(check_elliptic_boxes, boxes))
    print(f"C1 isoenergetic coefficient: {endpoint_count} endpoint boxes and {band_count} interior boxes.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="number of parallel interval workers")
    args = parser.parse_args()
    check_c1_spectrum()
    check_hopf()
    check_unstable_band()
    check_elliptic_band(args.jobs)

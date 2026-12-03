#!/usr/bin/env python3
"""Quartic and sextic resonant coefficients for the centered equilateral kite."""

from fractions import Fraction

from c1_normal_form import Interval, interval


def add(*polys):
    result = {}
    for poly in polys:
        for exponent, value in poly.items():
            result[exponent] = result.get(exponent, 0) + value
    return result


def scale(poly, scalar):
    return {exponent: value*scalar for exponent, value in poly.items()}


def multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            exponent = tuple(i+j for i,j in zip(a,b))
            result[exponent] = result.get(exponent, 0) + x*y
    return result


def power(poly, exponent):
    result = {(0,0,0,0): interval(1)}
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


def conjugate(poly):
    return {(a[2],a[3],a[0],a[1]): x for a,x in poly.items()}


def real_part(poly):
    return scale(add(poly,conjugate(poly)), Fraction(1,2))


def grad(poly, i):
    return {tuple(v-(j==i) for j,v in enumerate(e)): e[i]*x for e,x in poly.items() if e[i]}


def weight(exponent):
    return exponent[0]-exponent[1]-exponent[2]+exponent[3]


def resonant(poly):
    return {e:x for e,x in poly.items() if weight(e)==0}


def generator(poly, nu):
    # Coefficient convention: stored generator coefficients are multiplied by i.
    return {e:x/(nu*weight(e)) for e,x in poly.items() if weight(e)}


def lie(poly, chi, n):
    # dH X_chi with chi coefficients stored after dividing by i.
    return add(*(scale(add(multiply(grad(poly,j),grad(chi,j+2)),
                           scale(multiply(grad(poly,j+2),grad(chi,j)),-1)),2/n[j])
                 for j in range(2)))


def reduced_terms(u):
    nu = u.sqrt()
    m = 1-u
    beta = m/(m+3)
    n = (6*nu*(nu+1)/(2-nu), 6*nu*(nu-1)/(nu+2))
    b = {(1,0,0,0):-(nu+1),(0,1,0,0):-(nu-1)}
    c = {(0,0,1,0):nu+2,(0,0,0,1):nu-2}
    Q = add(multiply(b,conjugate(b)),scale(multiply(c,conjugate(c)),beta))
    bc = multiply(b,c)
    d = add(power(b,3),power(c,3))
    H3 = real_part(add(scale(power(b,3),1-m),scale(power(c,3),-m)))
    H4 = add(scale(power(Q,2),3*(1+m)/4),
             scale(multiply(Q,real_part(bc)),3*m),
             scale(real_part(power(bc,2)),9*m/2))
    H5 = real_part(add(scale(multiply(Q,power(b,3)),Fraction(3,2)),
                       scale(multiply(Q,d),-3*m/2),
                       scale(multiply(bc,d),-3*m)))
    H6 = add(scale(power(Q,3),(1+m)/2),
             real_part(add(scale(power(b,6),Fraction(1,2)),
                           scale(multiply(bc,power(Q,2)),3*m),
                           scale(multiply(power(bc,2),Q),9*m),
                           scale(power(d,2),m/2),
                           scale(power(bc,3),9*m))))
    chi3 = generator(H3,nu)

    def D3(poly):
        return lie(poly,chi3,n)

    K4 = add(H4,scale(D3(H3),Fraction(1,2)))
    K6 = add(H6,D3(H5),scale(D3(D3(H4)),Fraction(1,2)),
             scale(D3(D3(D3(H3))),Fraction(1,8)))
    chi4 = generator(K4,nu)
    nonresonant_K4 = {e:x for e,x in K4.items() if weight(e)}
    Z6 = resonant(add(K6,scale(lie(nonresonant_K4,chi4,n),Fraction(1,2))))

    quartic = sum(resonant(K4).get((r,2-r,r,2-r),0)/(n[0]**r*n[1]**(2-r)) for r in range(3))
    constant = sum(Z6.get((r,3-r,r,3-r),0)/(n[0]**r*n[1]**(3-r)) for r in range(4))
    norm_product = n[0]*n[1]
    cosine = 2*Z6[(3,3,0,0)]/(norm_product*norm_product.sqrt())
    return quartic, constant, cosine


def numerator(u):
    return (((223*u-2097)*u+6652)*u-8416)*u+3584


def check_equilateral():
    boxes = [("0.91","0.93"), ("1.552852825316","1.552852825318"),
             ("2.605324886149","2.605324886151"), ("4.32","4.34")]
    for lo,hi in boxes:
        assert numerator(Fraction(lo))*numerator(Fraction(hi)) < 0
    for i,(lo,hi) in enumerate(boxes[1:3]):
        u = Interval.bounds(lo,hi)
        fourth, constant, cosine = reduced_terms(u)
        assert fourth.lo < 0 < fourth.hi
        cosine_bound = max(abs(cosine.lo), abs(cosine.hi))
        assert constant.hi + cosine_bound < 0 if i == 0 else constant.lo - cosine_bound > 0
        print(f"Centered resonance u={u}: quartic={fourth}, sextic mean={constant}, cosine={cosine}.")


if __name__ == "__main__":
    check_equilateral()

"""Exact word replay for the ordered nonnegative Clifford profile theorem."""
from itertools import product
from math import prod

D = 400  # All dot products have this common denominator.

def evaluate(word, a, b, h, auxiliary):
    scalar, vec = 1, []
    for pos, i in enumerate(word):
        alpha = a[i]**2 + b[i]**2
        beta = 2*a[i]*b[i]
        delta = a[i]**2 - b[i]**2
        eta = 2*b[i]**2
        dot = sum(coeff * (D if not auxiliary and i == j else
                  sum(x*y for x, y in zip(h[i], h[j])))
                  for j, coeff in zip(word[:pos], vec))
        vec = [D*delta*v for v in vec] + [D*beta*scalar + eta*dot]
        scalar = D*alpha*scalar + beta*dot
    return scalar  # Frobenius scalar numerator over D**len(word).

def run():
    words = cases = 0
    for k in range(18):
        n = 3 + k % 4
        h = [(i+1+k%3, 2*i+1+k%4) for i in range(n)]
        a = [(i+1)*(2+k%3)+3 for i in range(n)]
        b = [i+1+k%2 for i in range(n)]
        assert all(x*x+y*y < D for x, y in h)
        assert all(a[i]**2-b[i]**2 <= a[i+1]**2-b[i+1]**2 for i in range(n-1))
        for m in range(2, min(5,n)+1):
            dist = aux = total = 0
            for w in product(range(n), repeat=m):
                s0 = evaluate(w, a, b, h, True)
                s1 = evaluate(w, a, b, h, False)
                assert s0 <= s1
                if len(set(w)) == m:
                    assert s0 == s1
                    dist += s1
                aux += s0
                total += s1
                words += 1
            assert dist*n**m <= aux*prod(range(n-m+1,n+1))
            assert aux < total
            cases += 1
    assert (cases, words) == (57, 54756)
    print(f"{cases} exact nonconstant-profile cases / {words} words verified")

if __name__ == "__main__":
    run()

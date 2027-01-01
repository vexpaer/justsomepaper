# No monic divisor of degree <= 4 => irreducible degree-eight field polynomial.
p=0x11b
for degree in range(1,5):
    for q in range(1<<degree,1<<(degree+1)):
        r=p
        while r.bit_length()>=q.bit_length():
            r^=q<<(r.bit_length()-q.bit_length())
        assert r
print("GF(256) polynomial irreducible")

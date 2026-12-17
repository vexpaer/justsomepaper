"""Exact finite check for Section 4 of manuscript.tex."""
from fractions import Fraction
from itertools import product


DILATIONS = (
    Fraction(2), Fraction(8), Fraction(32),
    Fraction(64, 3), Fraction(128, 3),
    Fraction(64, 15), Fraction(128, 15),
    Fraction(256, 15), Fraction(512, 15),
)


def verify_dilation_obstruction():
    """Every choice of q or 2q, together with 1, contains a Schur triple."""
    for q in DILATIONS:
        reciprocal = 1 / q
        assert 0 < reciprocal <= Fraction(1, 2)
        denominator = reciprocal.denominator
        assert denominator & (denominator - 1) == 0
    tested = 0
    for multipliers in product((1, 2), repeat=len(DILATIONS)):
        selected = {Fraction(1), *(q * m for q, m in zip(DILATIONS, multipliers))}
        assert any(a + b in selected for a in selected for b in selected), selected
        tested += 1
    return tested


if __name__ == "__main__":
    count = verify_dilation_obstruction()
    assert count == 512
    print(f"PASS: {count} exact rational membership patterns; dyadic reciprocals verified.")

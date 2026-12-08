"""Exact global residual boxes for Erdős #845."""
from fractions import Fraction as F
from pathlib import Path
from verify_jump_intervals import R6, ATOM, layout, valuations, population, candidate_pairs

A = F(3**29, 2**44)
B = ATOM
H = 447

def replay(sign, w, expected_cells, expected_pop):
    if sign == '+':
        win = w / A
        lower, upper = w/(B*(B-2)), w/B
        omit = upper
    else:
        assert sign == '-'
        win = w
        lower, upper = w, (B-2)*w
        omit = lower
    rows, cells = layout(B, lower, upper, H)
    assert len(cells) == expected_cells and omit in cells
    samples = [x for x in cells if x != omit]
    assert all(population(B, x, H, R6, rows, True)[0] == 0 for x in samples)
    n,_ = population(A,win,H,R6,valuations(H,win,A*win))
    assert n == expected_pop
    print(sign, 'weight', w, 'strict competitor phase tests', len(samples),
          'winner population', n)

def main():
    replay('+', F(3**31,2**48), 881, 76)
    replay('-', F(9,32), 883, 134)
    possible = [(a,b) for a,b in candidate_pairs(A,B,32) if -2 <= b <= 31]
    assert possible == [(-5,5)]
    print('only remaining candidate (a,b)', possible[0])

if __name__=='__main__':
    main()

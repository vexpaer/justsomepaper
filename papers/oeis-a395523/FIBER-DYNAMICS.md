# Exact transient and image distributions for the Fibonacci iteration

Ximing Wang — supplementary consequence of the existing A395523 proof.

This note concerns the finite endomorphism f_e of Z/(24·5^e)Z induced
by n ↦ F_n, for e≥0. It also computes the output distribution of
F^(t) modulo d·5^e for every d dividing 24. It is not a solution of
A395523 Conjecture 1, not a new claim to priority for Conjecture 2,
and has not been separately formalized in Lean.

## Fiber covering lemma

Write M_e=24·5^e and f_0(r)=F_r mod 24. For each r modulo 24, the
restriction of f_e to the fiber r mod 24 is a bijection onto the
fiber f_0(r) mod 24.

Proof. Put Q=((1,1),(1,0)); Q^n(1,0)^T=(F_(n+1),F_n)^T.
Direct calculation gives Q^24=I mod 24 and Q^120=I+5A mod 25,
where A=((4,3),(3,1)). Raising to the fifth power and using the
binomial theorem inductively gives Q^(M_e)=I+5^e A mod 5^(e+1)
for e≥1. Thus the map is well-defined at every level. This matrix
lifting is the same as the original paper's affine-fiber proposition.

At e=1, the five values F_(r+24j) mod 5 for j=0,...,4 are a
permutation of the residue classes: Q^20=I mod 5, and the four
possible cases r mod 4 follow by inspecting F_0,...,F_19 mod 5.
For the induction from e to e+1,
F_(x+jM_e) = F_x + j·5^e (3F_(x+1)+F_x) mod 5^(e+1).
The multiplier has residues 3,4,2,1 respectively for x≡0,1,2,3
mod 4, hence is never zero. Each lift of an input mod M_e maps to
a different lift of its output, which proves the bijection at e+1.
The e=0 assertion is automatic. Since Q is invertible over the
integers, periodicity and the argument also apply to bilateral inputs.

## Consequences

Every base path has one lift ending at each specified vertex in the
terminal fiber. In particular, if N_t(r) is the number of preimages
of r under f_0^t, the number of preimages of x under f_e^t is
N_t(x mod 24), for every t≥0. This follows by composing the bijections
along the path from each base preimage. The image of f_e^t is the full
inverse image of the image S_t of f_0^t.

A base vertex is periodic precisely when every vertex over it is
periodic: one traversal of a base cycle permutes its finite fiber.
A nonperiodic base vertex cannot have a periodic lift, by projection.
Consequently the distance to a cycle of every lifted vertex equals
that of its base vertex. Each attached rooted in-tree is isomorphic
to the corresponding base tree, since every path from a noncycle
predecessor has a unique lift ending at the chosen cycle vertex.
A lifted cycle of length L over a base cycle of length l has component
size (L/l) times the size of that base component. These statements
do not prescribe how the cyclic permutations split into cycles.

For the base map, the list of outputs in residue order 0,...,23 is

    0 1 1 2 3 5 8 13 21 10 7 17 0 17 17 10 3 13 16 5 21 2 23 1

The cycles are (0), (1), (5), (13,17); the exact depth counts for
depths 0,1,2,3,4 are (5,7,4,6,2). At level e these counts are
multiplied by 5^e. Thus a uniform starting residue has depth
distribution (5,7,4,6,2)/24, independently of e, and mean depth
41/24. The image cardinalities for t=0,1,2,3,4 are
(24,13,9,6,5)·5^e and remain constant thereafter.

For projection to n=d·5^e, d|24, Chinese remaindering identifies
the image with all pairs (r mod d,u mod 5^e) for r∈S_t
and u arbitrary. Its cardinality is 5^e times the corresponding
entry of the following table; row 4 persists at every later t.

| t | d=1 | 2 | 3 | 4 | 6 | 8 | 12 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 3 | 4 | 6 | 8 | 12 | 24 |
| 1 | 1 | 2 | 3 | 4 | 6 | 6 | 11 | 13 |
| 2 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 |
| 3 | 1 | 2 | 3 | 3 | 4 | 4 | 4 | 6 |
| ≥4 | 1 | 2 | 3 | 2 | 3 | 3 | 3 | 5 |

More exactly, the number of input residues mod M_e with F^(t)(x)
congruent to y mod n is the sum of N_t(r) over r modulo 24 satisfying
r≡y mod d. For each candidate r there is exactly one residue
x' modulo M_e satisfying x'≡r mod 24 and x'≡y mod 5^e,
and its preimage count is N_t(r). This counts input residues modulo
M_e, not modulo n; F need not define a self-map modulo n.

## Verification and attribution

The accompanying exact Python audit checks 468,744 states (e=0,...,6):
fiber permutations, individual depths, preimage multiplicities
and projected image sizes for all eight divisors and seven time
indices. The independent fast-doubling calculation checks Fibonacci
values; modular matrix powers verify the lifting congruence through
e=80. Run `python VERIFY-FIBER-DYNAMICS.py`.

The general equidistribution of Fibonacci residues modulo powers of 5
is classical; see H. Niederreiter, *Distribution of Fibonacci numbers
mod 5^k*, Fibonacci Quarterly 10 (1972), 373–374,
https://www.fq.math.ca/Scanned/10-4/niederreiter.pdf .
The present note explicitly derives the transient/image consequences
from the original A395523 manuscript's matrix lifting rather than
claiming the underlying residue property as new. The existing
formalization and proposed OEIS proof link are unchanged.

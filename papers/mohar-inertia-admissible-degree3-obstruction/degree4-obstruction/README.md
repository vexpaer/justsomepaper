# An exact obstruction for admissible Boolean polynomials with negative degree four

Ximing Wang (South China University of Technology).

**Proved:** An admissible Boolean polynomial whose negative coefficients occur only in degrees at most four has at most sixteen variables. This extends the separate degree-three bound in the parent project. The argument uses an exact five-node interpolation budget, the full-support term in a Boolean identity and a finite integer layer contradiction; no MILP or symmetry-restricted infeasibility is used.

Run `python3 verify_degree4.py` using Python's standard library. It reproduces two complementary support-degree pairs, twelve high-degree integer profiles, 29,592 layer vectors and zero survivors.

The statement does not settle existence at sixteen variables or q=8,9 for degree three, nor prove a general graph-inertia bound. No Lean formalization is asserted. Gemini2's Round 2 exploration contributed the negative-degree-four direction; the actual exact obstruction is independently derived. The exploratory floating-point MILP claims are not part of the proof.

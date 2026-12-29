# Cluster geometry at complex fixed-angle transitions

Ximing Wang, South China University of Technology. AI-assisted research. v1.11.0.

[PDF](paper.pdf) · [TeX](paper.tex) · [audit](AUDIT.md) · [exact replay](verify.py)

- Complete labeled admissible three-point residual-Gram classification for t in [1,2) or (2,4]. The isosceles type occurs only for 2<t≤2√2 and merges with the equilateral type at t=5/2.
- For every fixed cluster size k≥3 near t=2(k−1), the entire admissible labeled Gram space is analytically diffeomorphic to a sphere of normalized skew circulations, with a uniform second-order phase-energy expansion.
- At odd k the exact maximum imaginary Gram energy is 2kε−kε²/(k−1), attained precisely by regular tournaments. At even k an explicit strict second-order parity gap occurs. The single-triangle construction gives exact nonregular admissible clusters.
- These are local limit geometry results, not an exact unrestricted finite-r cardinality, a claim of global realization of every cluster type, or a resolution of the one-line gap at t=2. No new Lean.

Run `python3 verify.py` (standard library; 64,060 exact assertions). Optional `python3 numerical.py` uses NumPy for 360 floating-point reconstructions; not proof.

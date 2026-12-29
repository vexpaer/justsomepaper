# Centroid rigidity near the complex angle one-third bound

Ximing Wang · South China University of Technology · 2026-12-29 · v1.10.0.

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Proof audit](AUDIT.md)

For families at Hermitian cosine 1/3 within any bounded additive loss K of 4(r−1), all but O_K(1) vectors admit pairs whose midpoint residuals concentrate, in total squared error o(1), on a sphere of radius 1/√(r−1) in a real subspace of dimension at most floor(K/2). The imaginary squared difference Gram converges in Frobenius norm to the displayed spherical kernel. At putative size 4r−6 all vectors are paired, with two asymptotically balanced centroid clusters, and the squared imaginary difference overlaps are close to the bipartite pattern. This is a necessary structural result for arbitrary near-extremal configurations, not an assumption of exact stars.

Separately: any family containing a full (r−1)-pair unit-centre star has at most 4r−8 vectors for r−1≥12, and this conditioned bound is attained when a Hadamard matrix of order r−3 exists. This is distinct from v1.9's (r−2)-pair partial second-star extension theorem. The unrestricted 4r−7 versus 4r−6 gap remains open.

Run `python3 verify.py`; 758,194 exact rational/integer supporting checks. The asymptotic proof is analytic, not Lean. Same provisional O/90 project, no new O count.

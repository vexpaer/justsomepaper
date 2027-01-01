# Complete unrestricted border-rank-ten through twelve inertia envelopes

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](AUDIT.md) · [Priority](PRIORITY.md)

For every k=10,11,12, the unrestricted negative inertia maximum is zero below r=8k, and otherwise

Q_k(r)=2^d−k(d+1),  r=k(d+1)+s, d≥7, 0≤s<k.

All intermediate counts occur; with ≥d nontrivial physical factors the ambient-truncated bound is sharp. Attainment of the full unrestricted maximum requires ≥d nontrivial factors, and explicit quantitative losses hold with fewer. The first rows at k=10,…,15 are exact in every finite format: with r=8k and ambient dimension ≥r, q_max=0, max(0,96−8k), or 128−8k according as the number of nontrivial factors is ≤5, 6, or ≥7. Exact minima R_k=8k+1 for k=10,…,15; 130≤R_16≤145.

The new proof combines discrete incidence and entropy induction, first-vertex tangent specialization, exact finite link ranks, and a tangent-relation perturbation closing the twenty level-twelve residual tuples. Reproduce using Python 3 and C++20 g++: `python3 verify.py`. No Lean or independent external peer review.

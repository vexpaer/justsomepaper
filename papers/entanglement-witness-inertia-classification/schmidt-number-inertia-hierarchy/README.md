# Complete inertia laws for the Schmidt-number hierarchy

Ximing Wang — South China University of Technology, January 1, 2027. [PDF](paper.pdf) · [source](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md).

For every k-block-positive Hermitian operator on m×n, the possible non-PSD inertia (q,z,r) is exactly characterized by q+z+r=mn and the existence of a,b with k+1≤a≤m, k+1≤b≤n such that

    r ≥ k(a+b−k),    q ≤ (a−k)(b−k).

Equivalently, dimension-free r≥k(k+ceil(2√q)), sharp. Every allowable signature is rationally realizable by a witness detecting Schmidt rank exactly k+1. The minimum non-PSD rank is (k+1)^2 when both dimensions permit it. At integral saturation we classify actual local support. A closed formula also counts all non-PSD inertia triples.

The general new projection theorem reduces minimization of the image dimension of any irreducible locally invariant tensor cone, at fixed projection rank, to coordinate order ideals by Borel fixed points. It provides an exact finite Jacobian-rank criterion for the entire multipartite border-rank hierarchy, and a closed law for border rank b in 2×b×n (n≥b). It is not a claim to classify arbitrary numerical spectra or higher-k decomposability.

Replay: python3 verify.py (NumPy, exact modular elimination and integer arithmetic). 1,087,449 exact supporting assertions. The general proof is analytic; no Lean or external peer review. Same parent project, revised provisional O/92, not a new separate O project.

# Arithmetic Gram-rank obstructions for exact homocyclic Smith profiles

**Ximing Wang (South China University of Technology)** · December 26, 2026 · mathematical research with AI assistance.

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [Verification log](verify.log) · [Scope and priority](PRIORITY.md).

For an integral matrix A with p-primary valuations (0^h,a^r), put b=vₚ(c) for a nonzero integer c. If AAᵀ=cT+R with T p-adically unimodular, then rank R is at least the maximum difference between cumulative valuation counts of (0^h,a^r) and ((b−a)^r,b^h). The resulting full table and modular-error thresholds are proved. At limiting rank ρ>1/2 and scale λ>1/2, any c bounded by n^{1+o(1)} requires Gram correction rank at least (2ρ−1+o(1))n. This does not assume a unimodular corner or well-conditioned residual, unlike the previous spectral obstruction. If b<a the stronger bound r holds.

For general primary laws, low-rank Gram correction forces asymptotic symmetry under reflection about half the scalar valuation, including a truncated modular version. The exact projective augmentation Gram error formula has rank at most two, whose tensor-product rank fraction is bounded by the sum of the individual rank fractions. This explains the restriction on a familiar design architecture without claiming a new projective Smith identity.

Verification: 19,683 exhaustive signed 3×3 matrices; 23,616 independent Smith checks; 4,848 primary homocyclic cases; 29,088 exact Gram comparisons, with 7,728 equality cases; 2,198 noisy and 2,197 exact rational local perturbations; 4,743 noisy thresholds; 800 exact and 3,200 modular unimodular-metric checks; 6 projective designs and 3,697 Gram entries. All pass with Python standard library (python3 verify.py).

The problem of exact intermediate high-rank, high-scale signed presentations remains open. No Lean or numerical Schanuel claim. No new release or external submission.

# Exact real-cross Gram completion with one multimode block
[Manuscript (PDF)](paper.pdf) · [TeX](paper.tex) · [exact verification](verify.py) · [audit](AUDIT.md).

A sharp rank test for one arbitrary multimode prescribed Hermitian PSD diagonal block, any number of single-mode blocks, and arbitrary real radical sizes. The candidate rank is feasible iff a finite polynomial-size linear system in modified local symplectic spectra is feasible; in the absence of radicals the auxiliary variables are eliminated explicitly by scalar prefix inequalities. Exact rank-limited covariance downdate interlacing extends the spare-axis construction. For distinguished spectrum (3,4) and two pure singleton modes with two radicals per singleton, the ranks 6,7,8 correspond to 0,1,2 radicals in the distinguished block.

1,163 exact assertions, including independent subset LP, exact rational primal/Farkas certificates, symplectic characteristic polynomials and exact Gram factors. The mixed Gaussian marginal and pure bipartite normal form theorems are prior inputs. No full fixed-angle realization, Lean or release.

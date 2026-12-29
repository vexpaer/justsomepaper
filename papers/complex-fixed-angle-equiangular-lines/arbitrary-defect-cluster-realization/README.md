# Arbitrary fixed-defect realization (v1.16.0)

Every fixed simple defect graph (including nonregular graphs, stars, paths, disconnected defects and isolated labels) can be deleted from a sufficiently large complete graph, along a specified infinite sequence of clique sizes, to obtain a globally realizable real limiting cluster at its own fixed complex equiangular angle. The kernel-weighted degeneracy is exact via a Schur complement, not an approximation.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

Run `python verify.py` (NumPy for the Walsh selector) and optionally `OPENBLAS_NUM_THREADS=1 python numerical.py`. 42,760 exact assertions including 39 uniform finite order certificates for every defect graph of each order 2–40; 1,498 rational surrogate graph cases; 16 numerical reconstructions (6 strict successes, failures retained). The theorem is analytic and does not assert the threshold is minimal. Same parent provisional O/90, not a separate O result. No Lean or external review.

# Strict sparse Hermitian orthogonality signings (q=3,5,7)

The original R23 exact q=3 certificate independently replayed successfully. This supplement strengthens that bound and adds finite sparse q=5 and q=7 certificates: squared signed norms strictly below 17,73,162 versus squared Ramanujan limits 20,76,164. Graph spectra independently verified by exact polynomial identity. Run `python verify.py` (NumPy/SciPy) in this directory. Floating point only proposes a congruence witness; all acceptance is exact signed integer arithmetic with overflow guards. Pinned edge-sign lists accompany the paper. No general BL result, no infinite sparse Hermitian family, and no priority claim for classical spectrum or dense complement projective weighing matrices. Targeted prior-art search found no identical sparse signings, which is not a priority guarantee.

Primary references:
- Piterman & Welker, arXiv:2208.12626, Theorem 1.3.
- Cohomology-developed matrices: constructing families of weighing matrices and automorphism actions, DOI 10.1007/s10801-024-01346-7.

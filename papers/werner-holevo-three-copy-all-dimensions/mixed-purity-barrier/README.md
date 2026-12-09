# An exact exponential barrier for the two-copy PPT purity relaxation

[Manuscript](werner-ppt-barrier.pdf) · [TeX](werner-ppt-barrier.tex) · [Priority and scope](PRIORITY.md)

Ximing Wang, with AI assistance. The full Christandl–Schuch–Winter
two-copy PPT relaxation has exact dimension-uniform exponential
purity base 3/4. A positive primal family establishes the lower
rate while retaining both all finite-dimensional PPT rows and
swap parity. The barrier is specific to that relaxation; it
does not give lower witnesses for the physical purity problem.

The supplement also extends the sharp 27/25 PPT/SEP floor to an
arbitrary number of factors with at most fourteen nonqubit sites,
total length at least six and excluding all-qubit profiles.
Equality is still precisely two qutrits with singlet padding.

Run `sha256sum -c SHA256SUMS`, `python3 verify_barrier.py`, and
`python3 verify_gap.py`. No new Lean verification.

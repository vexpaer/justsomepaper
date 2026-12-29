# Near-complete real clusters with fixed regular deletions

For every fixed nonempty regular graph on a labels, delete its edges from the complete graph on a+b vertices. For all sufficiently large b on an explicit power-of-four subsequence, the resulting residual Gram occurs globally in asymptotically optimal complex fixed-angle line families at its own fixed angle.

The proof combines the exactly degenerate high-and-quotient kernel-weighted modes, Hadamard column-sum fourth-moment selection, and zero-column mode swaps. This extends the preceding small nonuniform real cluster realizations to arbitrary fixed regular deletion graphs (including every fixed matching).

- [Paper](paper.pdf) / [source](paper.tex)
- [Internal audit](AUDIT.md) / [priority](PRIORITY.md)
- Run `python verify.py` and `python finite_bound.py` for 7,411 exact assertions, including explicit rational sufficient-order certificates for 780 (a,d) cases. `OPENBLAS_NUM_THREADS=1 python numeric.py` independently tests smaller finite matrix examples; some fail, as the theorem only promises sufficiently large b.

No claim of unrestricted integer cardinality or arbitrary nonuniform complex cluster realizability. Existing provisional O/90 retained, no Lean or peer review.

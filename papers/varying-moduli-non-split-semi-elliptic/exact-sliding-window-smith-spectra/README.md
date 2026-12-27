# Exact finite Smith spectra of sliding-window signed products

**Ximing Wang, South China University of Technology — December 26, 2026.**  
[PDF](paper.pdf) · [TeX](paper.tex) · [Exact replay](verify.py) · [Priority](PRIORITY.md).

The prior arbitrary-rank sliding-window theorem estimated the positive Smith factors asymptotically. The new exact integer equivalence is $K\sim\operatorname{diag}((-1)^r L X_i^r)$ for all window sizes, with commuting scalar-square axes having the same scalar $s=p^a$. The inverse-path width and parity argument shows the normalized inverse is lower unit triangular over the integers. The positive Smith-valuation polynomial for identical axis inputs with counting polynomial F and dimension D is $m z^{ra/2}F^m$ (even r), or $mD z^{(r+1)a/2}F^{m-1}$ (odd r); exactly r D^m units. This determines the entire finite list, not just the mean. For the projective input the maximum exponent is $a(m+\lfloor r/2\rfloor)$ with explicit multiplicity, and exact reflection symmetry holds about $(m+r)a/2$. The sliding-window family cannot be exactly homocyclic for m≥2; other architectures are not excluded. Concentration now follows whenever md→∞ for fixed primary prime, without the former m=o(√d) restriction.

Example: p=2,d=8,m=3,r=1 gives 524,386,048 residual slots, 131,096,512 units, 390,144 maximal 2^18 factors, and 78,443,328 central 2^12 factors. No giant matrix was constructed; the exact convolution determines its spectrum.

Verification: `python3 verify.py` (SymPy, NumPy; SciPy installed). 17,053 inverse paths, 910 block-row comparisons, 508 independent small-block Smith reductions / 18,588 local pivots, 15 full closed-spectrum checks, 7 ordinary integer Smith forms, 22,480 inverse entries, 376 actual incidence entries. Prior exact grid replay is unchanged. Scoped P/62 (15/16/8/14/4/5); earlier A/74 construction and parent Pending retained. No Lean, numerical Schanuel, or global-priority claim.

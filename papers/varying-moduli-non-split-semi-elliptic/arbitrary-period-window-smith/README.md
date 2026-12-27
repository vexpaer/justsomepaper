# Arbitrary-period sliding-window Smith forms

**Ximing Wang**, South China University of Technology — December 28, 2026.

[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Exact verification](verify.py) · [Test log](verify.log) · [Priority](PRIORITY.md) · [Scoped rating](RATING.md).

The two-axis orbit calculation now handles every period, including incomplete revolutions, arbitrary rational signed relative weights and unequal endpoint valuations. A cyclic-gauged column has at most two jumps; successive selected-row differences give bordered two-sparse cross minors with forced entries and exact alternating-cycle binomials. Each selected minor takes quadratic arithmetic time; the all-subsets determinantal minimum is exact but not claimed polynomial in the orbit length. The earlier cubic-time full-period algorithm remains useful.

For integral relative monomial cycles the geometric sum has closed Smith factors (1^{L-d},g_{k/d}(c),(c^{k/d}-1)^{d-1}), (d=gcd(k,L)), including singular cases. Uniform local endpoint and coupling valuations give explicit two-by-two local factors.

Exact tests: 3,024 geometric integer Smith forms; 90 signed rational cases, 22,896 cross minors (9,364 zero), 270 prime spectra; 200 uniform local block spectra; 22 distinct actual partial-period windows, 93,178 entries, 44 independent modular prime spectra and four ordinary full Smith checks. An additional ordinary 66-row width-nine counterexample disproves diagonal equivalence. All pass.

This is a scoped finite algebraic result, not a repair of the original general numerical field inequality or a Lean formalization.

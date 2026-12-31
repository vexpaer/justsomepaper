# Local skew landscape and exact unequal-skew rank cost

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

For each 4<t<t₀≈4.489308251, a nondegenerate strict local maximum of normalized skew² at the triangle–apex Gram gives smooth regular level circles, with generically fully asymmetric shapes and regular three-dimensional equal-skew pair locus at coefficient 8/3. For strictly unequal normalized skews the minimum real common-channel block rank is four (not three): a full open four-parameter family of independently chosen nearby shapes is jointly realized at coefficient 2 in this construction, with four certified finite examples. No unrestricted mixed-type or integer extremal claim.

Run `python verify_hessian.py` (SymPy), `python verify_rank.py`, `python verify_finite.py` (includes `verify_unequal.py`). Fixed rational interval data; no optimizer required. Author Ximing Wang, SCUT. Parent O/91 retained; no Lean or release.

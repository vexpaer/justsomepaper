# MO 448993 — Symplectic Modules and Trace-Valued Form Rings

**Answer: NO.** This project resolves [MathOverflow 448993](https://mathoverflow.net/questions/448993/are-the-following-two-characterisations-of-symplectic-modules-using-the-language-of-form-rings-the-same), asked 2023-06-16.

## Main result

For every right $M_2(R)$-module $M$, the matrix-unit/Peirce decomposition gives
$$M\cong N\oplus N,\qquad N=Me_{11},$$
as an $R$-module. Thus, over any integral domain, the rank-one symplectic module $(R,0,0)$ cannot be obtained by restricting a quadratic module over $(M_2(R),\Lambda')$. This is a negative answer to the universal realization question.

The paper also proves a nonsingular characteristic-2 obstruction: on the standard row module $\mathbb F_2^2$, every admissible matrix-valued form $h'$ vanishes, so the hyperbolic plane cannot arise under any projection $\pi$ with $\pi(0)=0$. Conversely, when $2$ is invertible, an explicit quadratic module on $R^2$ lifts the hyperbolic symplectic plane through $\operatorname{tr}\circ h'$.

A supplementary characteristic-zero example uses the algebraic tangent module of $S^2$. Its proof was corrected during this audit: Swan's Theorem 5(2) says the real affine sphere coordinate ring is a UFD, hence every rank-one projective module is free. The Morita decomposition would therefore trivialize $TS^2$, contradicting the Hairy Ball Theorem. This replaces the original Chern-class step, which mixed real and complex bundle characteristic classes.

## Separate priority assessments

- **Mathematics — 🟡 provisional first.** The checked MathOverflow page has no public answer, and targeted searches of mathematical literature, ProofXiv/arXiv queries, and public code did not locate an equivalent resolution. The Morita decomposition, UFD result, and Hairy Ball Theorem are classical; the priority claim concerns their application to this form-ring question and the accompanying characteristic-2 obstruction/positive construction. This is provisional, not a claim of worldwide priority.
- **Lean — 🟡 provisional first scoped formalization.** The supplied Lean 4.36.0 package has 7 Lean files, 1,366 lines, 98 declarations, zero Mathlib dependencies, zero `sorry`, and only the reported core axioms `[propext, Classical.choice, Quot.sound]`. Gemini reported `lake clean && lake build` passing 16/16; this is accepted under the supplied verification criterion. The formalized scope is the form-ring/trace setup, Morita decomposition, integral-domain no-go theorem, characteristic-2 obstruction, and explicit hyperbolic lift for 2 invertible. The supplementary $TS^2$ argument and arbitrary-even-dimensional direct-sum extension are not in the Lean sources.
- **Python — 5/5 sanity checks.** These include finite-field exhaustive checks and sampled rational points. They are computational cross-checks, not proofs of the general algebraic or topological statements.

## Build

The source archive is `MO_448993_Lean_Source.zip`:

~~~bash
unzip MO_448993_Lean_Source.zip -d lean
cd lean
lake clean
lake build
~~~

Run the supplementary computational checks with `python3 verify_mo448993.py`.

The GitHub Actions workflow replays the Lean build, checks the axiom report, and runs the Python sanity script. It publishes v1.0.1 when the repository secret `GH_PAT` has contents:write permission. The existing published release is v1.0.0; the corrected source snapshot is commit `969de027322502d4100d6e1510b0ae3a16bca458`; v1.0.1 remains pending because the current Actions integration token receives HTTP 403 on release creation.

## Files

- [Corrected manuscript PDF](manuscript.pdf)
- Corrected LaTeX source: `manuscript.tex`
- Lean 4.36.0 source bundle: `MO_448993_Lean_Source.zip`
- Python sanity script: `verify_mo448993.py`
- [Original Drive folder (preserved and archived)](https://drive.google.com/drive/folders/10ugHez4afsQU6vjCUNvL9DN5u_U-KLq2)

## References

- A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Springer, 1989, p. 205.
- R. G. Swan, “Vector bundles and projective modules,” *Transactions of the American Mathematical Society* 105 (1962), 264–277. [DOI](https://doi.org/10.1090/S0002-9947-1962-0143225-6).
- [MathOverflow 448993](https://mathoverflow.net/questions/448993/are-the-following-two-characterisations-of-symplectic-modules-using-the-language-of-form-rings-the-same).

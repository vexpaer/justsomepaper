# Round 58 — D2Q9 P-TRT linear stability

**Status:** 🟡 provisional first-publication claim  
**Proof priority:** 🟡 No equivalent earlier counterexample found in targeted public literature and GitHub searches as of 2026-12-11.  
**Lean priority:** 🟡 First public implementation found, but certificate-level/partial rather than end-to-end.  
**Release:** ptrt-d2q9-linear-stability-v1.0.0 (created by CI after verification).

## Main result

Yu et al., [arXiv:2602.06686v1](https://arxiv.org/abs/2602.06686), §2.7.4, Remark 2.7 Eq. (61), state a universal spectral-dominance inequality
\[
\rho(L_{\mathrm{P-TRT}}(k))\leq \rho(L_{\mathrm{TRT}}(k)).
\]
The argument uses an approximate ghost-mode value as if it were an exact eigenvalue of the full TRT operator. The full operator retains hydrodynamic--ghost couplings, so the asserted blockwise spectral-radius formula does not follow.

At
\[
(k_x,k_y)=(\pi/2,\pi/2),\quad u=(0,0),\quad
(\omega_1,\omega_2)=(3/2,19/10),
\]
the exact rational Stein certificates give
\[
\rho(L_{\mathrm{TRT}})<0.84<0.85\leq
\rho(L_{\mathrm{P-TRT}}),
\]
with numerical values \(0.837293\) and \(0.852802\). This is a concrete counterexample to the universal inequality.

Additional results:
- Exact D2Q9 weighted moment orthogonality and ghost coupling
  \[
  \widetilde A_{GG}(k)=\tfrac19(2\cos k_x+1)(2\cos k_y+1)\in[-1/3,1].
  \]
- An exact odd shear-block characteristic polynomial and Schur--Cohn matrix at \(k_x=2\pi/3\), yielding an instability obstruction for every \(u_x\ne0\) and \(\omega_2\in(0,2)\) when \(\omega_1=2\).
- Exact rational Stein instability certificates for a \(3\times3\) odd block and a \(5\times5\) even acoustic block.
- A sampled two-sided stable band \([1.100,1.940]\) appears in a \(33\times33\) wavenumber grid and 90-point \(\omega_2\) sweep at \(u_x=0.2,\omega_1=1.9\). This is numerical evidence, not a proof of stability for all wavenumbers.

## Mathematical corrections and scope

1. The D2Q9 moment norm matrix is
   \[
   D=\operatorname{diag}(1,1/3,1/3,2/9,2/9,1/9,2/27,2/27,4/81).
   \]
   The preliminary Drive TeX draft used \(4/9\) for the two second-order diagonal entries; the repository manuscript corrects them to \(2/9\).
2. The third leading Schur--Cohn principal minor is
   \[
   \Delta_3=-3u_x^2\omega_2^3(2-\omega_2)^3.
   \]
   The supplied Lean scalar sign lemma proves the equivalent negative scaled expression \(\Delta_1\Delta_3=-3u_x^2\omega_2^4(2-\omega_2)^4\).
3. The acoustic certificate proves instability at the stated parameter point. The reported stable band is a finite-grid sweep; exact continuous endpoints remain open.

## Lean verification scope

The source contains 10 Lean files, targets Lean 4.36.0, and uses only core Init. The supplied project report states lake build 22/22, zero sorry, zero admit, and no custom axioms. The repository CI replays the build and the Python checks.

The Lean coverage is partial relative to the mathematical statements:
- exact rational/complex arithmetic, weighted identities at specified exact phase points, and Stein inequalities for explicit witness matrices are formalized;
- L_ptrt_8_q is defined, but the odd/even witness matrices are not proved equal to its corresponding submatrices;
- the Schur--Cohn lemma proves scalar sign expressions, not the construction of the characteristic polynomial and Schur--Cohn matrix;
- the conversion from matrix-power norm growth to spectral-radius bounds (the finite-dimensional Gelfand argument) is not formalized.

See [lean/README.md](lean/README.md) for the theorem-by-theorem audit. Do not cite this package as a complete end-to-end Lean proof of all four results.

## Reproduction

~~~bash
cd lean
lake build
cd ..
python -m pip install -r requirements.txt
python verify_ptrt_stability.py
python verify_schur_cohn_symbolic.py
~~~

The original Python verifier passes four checks. A separate symbolic verifier checks the odd-block characteristic polynomial and Schur--Cohn principal minors exactly. CI compiles paper.tex and attaches the PDF and source ZIP to the release.

## Files

- paper.tex — corrected manuscript.
- verify_ptrt_stability.py — rational and numerical certificate verification.
- verify_schur_cohn_symbolic.py — exact symbolic odd-block derivation.
- lean/ — supplied Lean 4.36.0 source project.
- CITATION.cff, .zenodo.json, LICENSE — citation and metadata.

## Reference

Y. Yu, Y. Yu, Y. Zhou, S. Chen, H. Yuan, and S. Shu, “Purified Two-Relaxation-Time Lattice Boltzmann Method: Removing Ghost Modes from TRT for Enhanced Stability,” [arXiv:2602.06686v1](https://arxiv.org/abs/2602.06686) (February 2026), §2.7.4, Remarks 2.7–2.8.

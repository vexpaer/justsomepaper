# Exponential Lower Bounds on Exact Stabilizer Rank in Composite-Dimension Qudits via Euclidean Tensor Geometry and Pauli-Coset Lifting

**Status:** Provisional original research manuscript (verified first as of 2026-12-13 across arXiv, Hexagon, Zenodo, and GitHub; **Lean 4: 未形式化 / not formalized; no CI badge**).

## Main Results

1. **All composite and prime dimensions $d \ge 2$ (Theorem 1):** Combining Looi–Griffiths (PRA 2011, Thm. 4) and Wong–Jiang (`arXiv:2507.09416`, 2025, Cor. 1) with OpenAI's planar Euclidean spectral points (`openai/math` 379, Nov 24, 2026), every tripartite pure $d$-dit stabilizer state on $a+b+c$ qudits obeys $\phi(|s\rangle_{ABC}) \le d^{(a+b+c)/3}$ for $t_A, t_B, t_C \le 2/3$. Using a symmetric $d$-block controlled-SWAP witness $|\Psi_k^{(d)}\rangle$ on $4dk+1$ qudits and the 5-point reflected equilateral configuration $J = \{A,B,A',B',C\}$ ($W = 1+\sqrt{3}$), we prove for every $d \ge 2$ and $k \ge 8$:
   - $\chi_d(|\Psi_k^{(d)}\rangle^{\otimes n}) \ge d^{\Delta(d,k) n}$ with $\Delta(d,8) \ge 0.14014$ (approaching $1/3$ as $d \to \infty$), and
   - $\chi_d(|\Phi_{U_0^{(d)}}\rangle^{\otimes n}) \ge d^{\frac{\Delta(d,8)}{8d} n}$ for the 6-qudit Choi magic state of the $d$-dit zero-controlled SWAP gate.
2. **Clifford-transitivity-free Pauli-coset lifting (Theorem 2):** For every $d \ge 2$ (including non-squarefree composite $d$ where Clifford transitivity fails), $\phi(\mathcal{L}_n^{\mathcal{M}}(|s\rangle)) \le d^{n(1-t_A)} M^{n t_A}$ for every $n$-qudit stabilizer state $|s\rangle$, together with a subgroup-stabilizer reduction $d \to d/k$ and an exact $(d+1)$-circuit lower bound $\chi_d(\bigotimes_{j=1}^n |\varphi_j\rangle) \ge d^{\alpha_d n}$ for $2 \le d \le 11$ (sharp threshold $a_{11} > 1/4 > a_{12}$).
3. **Unconditional arbitrary-product exponential bounds for $d = 3, 4, 6$ (Theorem 3):** Under Li's semidirect-sum inequality (`arXiv:2611.04175`, Thm. 2.8) and Vassilevska Williams' rectangular matrix multiplication exponent $\omega_{\mathbb{C}}(1,t,1) = 1 + t + \frac{1}{4t}$:
   - **Qutrits ($d=3$):** $\chi_3(\bigotimes_{j=1}^n |\varphi_j\rangle) \ge 3^{0.038414 n} > 2^{0.06088 n}$ via a 4-line projective-geometry $4$-circuit lemma (removing both the orbit restriction and Zariski-density hypothesis of prior qutrit work).
   - **Ququarts ($d=4$):** $\chi_4(\bigotimes_{j=1}^n |\varphi_j\rangle) \ge 2^{0.065626 n} = 4^{0.032813 n}$ via an exact order-2 Pauli eigenspace $e^{i\pi/4}$-twist reduction $d = 4 \to 2$.
   - **$6$-dits ($d=6$):** $\chi_6(\bigotimes_{j=1}^n |\varphi_j\rangle) \ge 3^{0.038414 n} = 6^{0.023553 n}$ via an exact CRT projection reduction $d = 6 \to \{2,3\}$ evaluated at a single unified spectral point.

## Files & Reproduction

- `paper.tex` — Complete 11-page LaTeX manuscript (`pdflatex` 0 errors).
- `verify_composite_qudit_stabrank.py` — Independent 50-digit `mpmath` + exact statevector + algebraic verification script (4/4 test suites PASS).
- `CITATION.cff` — Citation metadata.

```bash
python3 verify_composite_qudit_stabrank.py
pdflatex paper.tex && pdflatex paper.tex
```

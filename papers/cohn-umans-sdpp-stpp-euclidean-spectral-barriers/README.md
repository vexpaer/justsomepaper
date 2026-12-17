# Euclidean-Spectral Bounds for the Cohn–Umans Framework

**Status**: Provisional original research note · **Lean formalization**: 未形式化 (Unformalized; no Lean 4 proof or CI badge is claimed) · **O.W.L. Rating**: 🥚 Pending (awaiting independent O-gate proof, scope, and priority audit under `RATING_POLICY.md` v1.3).

## Main Results

Building on the Euclidean geometry of Strassen's asymptotic spectrum of tensors ($\omega_{\mathbb{F}} = 9/4$ and the exact third-order spectrahedral edge-weight region $\mathcal{P}_{3,\mathbb{F}}$, OpenAI Preprint 379, Nov. 24, 2026; Zhou `arXiv:2611.38525v3`, Dec. 7, 2026), we obtain quantitative bounds across the Cohn–Umans (FOCS 2003) and Cohn–Kleinberg–Szegedy–Umans (CKSU, FOCS 2005) group-theoretic framework with **no bounded-exponent or bounded-rank restriction**:

1. **Exact Single-Copy Spectrahedral STPP & Non-Abelian QFT SLOCC Barrier (Theorem 3.1)**: For every finite group $G$ and every field $\mathbb{F}$ with $\operatorname{char}(\mathbb{F}) \nmid |G|$ over which $\mathbb{F}[G]$ splits, any STPP realization of $\langle a_1,b_1,c_1\rangle, \dots, \langle a_n,b_n,c_n\rangle$ in $G$ satisfies
   $$\sum_{i=1}^n a_i^{\theta_1} b_i^{\theta_2} c_i^{\theta_3} \le \sum_{\rho \in \widehat{G}} d_\rho^{\theta_1 + \theta_2 + \theta_3} \qquad \forall (\theta_1,\theta_2,\theta_3) \in \mathcal{P}_{3,\mathbb{F}}.$$
   For any finite abelian group $H$ (including cyclic groups $\mathbb{Z}_N$), the right-hand side is identically $|H|$, giving $n \cdot 2^{\Psi(\log_2 a,\log_2 b,\log_2 c)} \le |H|$ for uniform STPP constructions.
2. **Quantitative Consequences for CKSU (FOCS 2005) Conjecture 4.7 (Theorem 4.1)**: Every finite group $H$ and $n$ SDPP pairs $(A_i,B_i)_{i=1}^n$ satisfy $\sum_{i=1}^n (|A_i||B_i|)^{9/8} \le (\sum_{\rho\in\widehat{H}} d_\rho^{9/4})^{3/2}$. For arbitrary finite abelian groups $H$, this forces the exact linear facet $9\alpha \le 12\beta - 8$, truncating the CKSU Proposition 4.6 polytope across $\beta \in (5/3, 8/3)$ and forcing $\alpha \le 16/9 < 2$ at $\beta = 2$ (a $2/9$ exponent gap), as a quantitative consequence of CKSU's Theorem 4.4 and the cited matrix exponent result, not a separate first refutation.
3. **Composition-Dependent Strong USP & $H$-Chart Bounds Beating Cap-Set Barriers (Theorem 5.1)**: For local strong USPs of symbol composition $(p_1,p_2,p_3)$ ($p_1 \ge p_2 \ge p_3 > 0$), $C_{\mathrm{sUSP}}(p) \le \min_{m \ge 3} m/(m-1)^{\Psi(p_1,p_2,p_3)}$. On the symmetric-tail line $(p_1, \frac{1-p_1}{2}, \frac{1-p_1}{2})$, this strictly dominates the Blasiak et al. (2017) tricolored cap-set/slice-rank bound for all $p_1 > p_1^* \approx 0.348577$. The same mechanism bounds arbitrary $H$-charts (CKSU Definition 6.5).
4. **Non-Abelian TPP Capacity Phase Diagram (Theorem 6.1)**: Every finite group $G$ satisfies $\beta(G) \le (\sum_\rho d_\rho^{9/4})^{4/3} \le D(G)^{1/3}|G|^{4/3}$, strictly beating Neumann's (2011) refined bound $2^{-3/2}|G|^{3/2}$ whenever $D(G) < 2^{-9/2}|G|^{1/2}$, and beating Neumann's general, coset, and Sawin's (2022) quasirandom bounds simultaneously on all extraspecial $p$-groups $p^{1+2k}$ (including $H_3(\mathbb{F}_p)$) for every prime $p \ge 509$ and $k \ge 1$.

The [spectral audit](SPECTRAL-AUDIT.md) gives the exact block weights in the unitary Fourier transform, the nonuniform entropy form of the STPP inequality, and exact certificates for the USP crossover and the threshold prime 509.

## Files and Verification

- `paper.tex`: LaTeX source; this revision has not been rebuilt here.
- `verify_round13.py`: Independent SymPy + 55-digit `mpmath` verification script (5/5 test suites PASS).
- `CITATION.cff`: Citation metadata.

## Dependencies

All results depend explicitly on the November–December 2026 Euclidean asymptotic-spectrum theorems ($\omega_{\mathbb{F}} = 9/4$ and $\mathcal{P}_{3,\mathbb{F}}$) of OpenAI Preprint 379 and Zhou (`arXiv:2611.38525v3`).

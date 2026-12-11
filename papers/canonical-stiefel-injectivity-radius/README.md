# Exact Injectivity Radius and Conjugate-Point Rigidity of the Canonical Stiefel Manifold

**Status:** 🟡 Provisional first proof · **O.W.L. Rating:** 🐦‍🔥 **O** (92, v1.3) · **Lean 4:** 未形式化 (Not Lean-formalized; no CI badge)

## Summary

This paper resolves the conjecture of Absil and Mataigne (*SIAM J. Matrix Anal. Appl.* 46(2), 2025, Conjecture 8.4 at $\beta = 1/2$; [AIM Open Problem #666](https://github.com/MColbrook/AIM/blob/main/problems/666-canonical-stiefel-manifold-injectivity-radius.md)) determining the exact global injectivity radius of the compact real Stiefel manifold $\operatorname{St}(n,p) = \{U \in \mathbb{R}^{n\times p} : U^\top U = I_p\}$ equipped with its canonical Riemannian metric $g_U^{\mathrm{can}}(\xi,\zeta) = \operatorname{tr}(\xi^\top(I_n - \tfrac{1}{2}UU^\top)\zeta)$.

### Main Theorems

1. **Theorem 1.1 (Exact injectivity radius & conjugate-point rigidity of real $\operatorname{St}(n,p)$):** For every $n \ge 4$ and $2 \le p \le n-2$,
   $$\operatorname{conj}(\operatorname{St}(n,p), g^{\mathrm{can}}) = \operatorname{inj}(\operatorname{St}(n,p), g^{\mathrm{can}}) = \sqrt{2}\,\tau \approx 0.913261891591\,\pi,$$
   where $\tau \in (\pi/2, \pi)$ is the smallest positive root of $\frac{\sin t}{t} + \cos t = 0$ ($\tau \approx 2.028757838110434$). A unit tangent vector $\Delta = \binom{A}{B} \in T_{I_{n\times p}}\operatorname{St}(n,p)$ attains a conjugate point at distance $\sqrt{2}\,\tau$ if and only if $A = 0$ and $\sigma(B) = (1/\sqrt{2}, 1/\sqrt{2}, 0, \dots, 0)$, in which case the conjugate multiplicity is exactly $1$.
2. **Theorem 1.2 (Universal conjugate-radius bound for compact normal homogeneous spaces):** For any compact normal homogeneous space $G/H$ with $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$, $\Omega_{\max} = \sup_{\|X\|=1}\|\operatorname{ad}_X\|_{\mathrm{op}}$, $\Lambda_{\max} = \sup_{\|X\|=\|Z\|=1}\|[X,Z]\|^2$, and $\rho = \Lambda_{\max}/\Omega_{\max}^2 \in (0,1]$,
   $$\operatorname{conj}(G/H, g) \ge \frac{2}{\Omega_{\max}}\,\tau(\rho),$$
   where $\tau(\rho) \in [\pi/2, \pi)$ solves $(1-\rho) + \rho\,u\cot u = 0$, together with a sharp spectral-measure rigidity characterization.
3. **Theorem 1.3 (Exact conjugate radius of complex $\operatorname{St}_{\mathbb{C}}(n,p)$):** For every $n \ge 2$ and $1 \le p \le n-1$, $\operatorname{conj}(\operatorname{St}_{\mathbb{C}}(n,p), g^{\mathrm{can}}) = \tau$ with multiplicity-$1$ rigidity ($A = 0$, $\operatorname{rank}(B) = 1$, $\|B\|_F = 1$).

### Proof Mechanism

Using the normal homogeneous submersion $\operatorname{St}(n,p) = O(n)/O(n-p)$, block inversion (Schur-complement duality) transforms the non-symmetric Duhamel differential $F_t(X) = P_{\mathfrak{m}} L_t|_{\mathfrak{m}}$ into the purely real-symmetric operator $P_{\mathfrak{h}} \frac{H}{2}\cot(\frac{tH}{2}) P_{\mathfrak{h}}$ on the isotropy subalgebra $\mathfrak{h} = \mathfrak{so}(n-p)$ (since $[\mathfrak{h},\mathfrak{h}] \subseteq \mathfrak{h} \perp \mathfrak{m}$ kills the skew-symmetric term $P_{\mathfrak{h}}\operatorname{ad}_X P_{\mathfrak{h}} \equiv 0$). Strict concavity of $g(s) = \sqrt{s}\cot\sqrt{s}$ on $[0, \pi^2)$ reduces the entire lower bound and rigidity to two elementary Lie-algebraic constants ($\Omega_{\max} = \sqrt{2}$, $\Lambda_{\max} = 1$). Combining with the shortest geodesic loop theorem $\ell_{\min} = 2\pi$ of Stoye–Mataigne–Absil–Zimmermann (*BIT Numerical Mathematics*, June 2026, Theorem 3.4) and Klingenberg's theorem completes the proof.

## Files

- `paper.tex` — Complete 8-page LaTeX manuscript (compiles cleanly with `pdflatex`, zero errors).
- `verify_stiefel_injectivity.py` — Independent 5-suite Python/NumPy/SciPy verification script confirming the exact symmetrization identity, spectral/bracket bounds, strict positivity for $t < \sqrt{2}\tau$, multiplicity-$1$ sharpness across $\operatorname{St}(4,2)$–$\operatorname{St}(6,4)$, boundary cases $\operatorname{St}(4,1)$ and $\operatorname{St}(4,3)$, and complex $\operatorname{St}_{\mathbb{C}}(2,1)$–$\operatorname{St}_{\mathbb{C}}(4,2)$ to machine precision ($\sim 10^{-16}$).
- `PRIORITY.md` — Multi-channel novelty and prior-work audit.
- `RATING.md` — Provisional O.W.L. v1.3 self-assessment.
- `CITATION.cff` — Citation metadata.

## Verification & Replay

```bash
python3 verify_stiefel_injectivity.py
pdflatex paper.tex && pdflatex paper.tex
```

**Formalization status:** 未形式化 (Not Lean-formalized; all proofs are complete, self-contained analytic arguments in `paper.tex`, independently checked numerically in `verify_stiefel_injectivity.py`).

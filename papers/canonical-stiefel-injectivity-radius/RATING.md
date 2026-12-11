# O.W.L. Research Rating Assessment (v1.3)

**Project:** `papers/canonical-stiefel-injectivity-radius`  
**Provisional Grade:** 🐦‍🔥 **O** (Outstanding)  
**Provisional Total:** **92**  
**Assessment Date:** 2026-12-11  

## Six-Dimension Rubric Breakdown

| Dimension | Legacy Ref | Score | Justification |
| --- | ---: | ---: | --- |
| Mathematical difficulty | 25 | **22** | Resolves a sharp global Riemannian conjugate-radius problem on a non-symmetric compact homogeneous space where sectional curvature bounds ($K_{\max} = 5/4 \Rightarrow \sqrt{4/5}\pi$) strictly fail to reach the true injectivity radius ($\sqrt{2}\tau \approx 0.91326\pi$). |
| Originality | 25 | **25** | First complete proof of Absil–Mataigne Conjecture 8.4 at $\beta = 1/2$ (AIM Open Problem #666), complete multiplicity-$1$ rigidity classification, universal normal-homogeneous conjugate-radius theorem, and exact complex Stiefel conjugate radius. |
| Importance | 20 | **18** | Settles the fundamental injectivity radius of the canonical Stiefel manifold—a core object in differential geometry, numerical linear algebra, and Riemannian optimization (Edelman–Arias–Smith 1998)—closing the central unresolved case of the $\beta$-family. |
| Reach / generality | 15 | **14** | Applies uniformly to all $n \ge 4, 2 \le p \le n-2$ (and recovers boundary cases $p \in \{1, n-1, n\}$), generalizes directly to every compact normal homogeneous space $G/H$, and immediately determines $\operatorname{conj}(\operatorname{St}_{\mathbb{C}}(n,p), g^{\mathrm{can}}) = \tau$. |
| History & attention | 10 | **8** | Canonical Stiefel geometry dates to Edelman–Arias–Smith (1998) and Rentmeesters (2013); active multi-group line of research across *SIAM J. Matrix Anal. Appl.* (2025) and *BIT Numerical Mathematics* (2026), and featured as AIM Open Problem #666. |
| Method innovation | 5 | **5** | Discovers an elementary five-line Schur-complement isotropy reduction transforming the non-symmetric Duhamel operator into the purely self-adjoint operator $P_{\mathfrak{h}} \frac{H}{2}\cot(\frac{tH}{2}) P_{\mathfrak{h}}$ (exploiting $P_{\mathfrak{h}}\operatorname{ad}_X P_{\mathfrak{h}} \equiv 0$) combined with Mittag-Leffler strict concavity of $\sqrt{s}\cot\sqrt{s}$. |
| **Total** | **100** | **92** | **Passes O-gate** (resolves an internationally recognized open problem in Riemannian geometry / matrix manifolds with a general structural method). |

## Gate Checks

- **E-gate:** `true` (sharp exact theorem + complete rigidity classification + universal normal-homogeneous theorem).
- **O-gate:** `true` (resolves AIM Open Problem #666 / Absil–Mataigne *SIMAX* 2025 Conjecture 8.4 at the canonical metric $\beta = 1/2$ with a generalizable Lie-algebraic mechanism).
- **Lean formalization:** Not formalized (`未形式化`); independently verified by 5-suite Python/NumPy/SciPy numerical verification (`verify_stiefel_injectivity.py`) to machine precision ($\sim 10^{-16}$).

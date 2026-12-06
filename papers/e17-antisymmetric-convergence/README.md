# E17 — Asymptotic convergence of antisymmetric-state distillable entanglement

**Author:** Ximing Wang.

**Status:** provisional original research on the convergence subproblem; **Improved only**, not a complete solution of E17.

## Result
For the normalized antisymmetric state, put (G(d)=d(d-1)E_D(\rho_{\rm as}^{(d)})), with (G(1)=0). Local block projection and operational flag processing give (G(a+b)\ge G(a)+G(b)). The known logarithmic-negativity upper bound and Fekete's lemma imply
[
\lim_{d\to\infty}d E_D(\rho_{\rm as}^{(d)})=\sup_{d\ge2}(d-1)E_D(\rho_{\rm as}^{(d)})\in[1,2/\ln 2].
]
The exact value of the limit and the exact LOCC rate in dimension three and above remain open.

## Scope and corrections
The archived manuscript is a text reconstruction from Google Docs; its claim of “strictly superadditive” should read “superadditive” (the displayed inequality is non-strict). Its epsilon proof may assume (0<\varepsilon<1) without loss of generality, so the lower-bound multiplication is justified. Zero-probability outcomes are omitted and only positive-probability sectors are used in the operational law-of-large-numbers argument. The LOCC result is the reviewed principal theorem; extensions to other operation classes require checking their flagged parallel-protocol closure and are not certified here. The squashed-entanglement upper bound in the original background is imprecisely attributed; the relevant established (O(1/d)) bound and PPT/log-negativity bound suffice.

## Lean scope
Gemini reports zero sorry and zero custom axioms. The archived code proves entrywise projection identities, a Fekete-style lemma and a conditional convergence theorem `e17_antisymmetric_d_ED_converges` for an abstract rate satisfying `hlocc`, `hub`, `hsup`. It does not define operational LOCC distillation, prove that those hypotheses hold for the actual quantum rate, or evaluate the limit. This is not an end-to-end Lean verification of E17. The original toolchain was not supplied; CI pins Lean 4.33.1 (an existing repository version) for replay. CI publication is conditional on successful verification.

## Priority
- [Official E17](https://openquantumproblems.com/p/E17): the catalogue explicitly identifies convergence as a separate unresolved target; full E17 additionally requires finite-dimensional values and the limit value.
- [Christandl, Schuch & Winter (2012)](https://arxiv.org/abs/0910.4151): known (O(1/d)) distillable-key/entanglement bounds.
- [Rains (2001)](https://arxiv.org/abs/quant-ph/0008047) and [Vidal & Werner (2002)](https://arxiv.org/abs/quant-ph/0102117): prior PPT and logarithmic-negativity bounds.
- [Lami & Regula (2024)](https://arxiv.org/abs/2307.11008): DNE results and bounds.
- [Kondra et al. (2026)](https://arxiv.org/abs/2607.27195): PPT strong-converse irreversibility, not the LOCC convergence theorem.
- [Squashed entanglement, PPT distillation, and the antisymmetric state (2026-12-01)](https://hexagonmath.org/2612.00097v1): squashed entanglement and PPT rates, not a determination of the LOCC limit.
- [mathlib Fekete lemma](https://github.com/leanprover-community/mathlib4/blob/90d586a3d82a9821cf9b5c784a2743cbe1f65b0f/Mathlib/Analysis/Subadditive.lean): Fekete itself is prior formalization. GitHub search for `e17_antisymmetric_d_ED_converges` and related keywords found no equivalent E17-specific formalization. Both specific priority claims remain provisional.

Source files are retained with their original content as exported/reconstructed from Drive. No claim of worldwide priority or full E17 solution is made.

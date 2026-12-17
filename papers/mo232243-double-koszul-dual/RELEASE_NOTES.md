# MO 232243 — v1.0.0

Provisional first explicit answer to [MathOverflow 232243](https://mathoverflow.net/questions/232243/associated-graded-of-double-koszul-dual).

- Identifies the outer double-cobar filtration on \(H^0(\Omega^*\Omega^*A)\cong A\) with the augmentation-ideal powers: \(F^pA=\mathfrak m^p\).
- Identifies the limiting graded algebra with \(\operatorname{gr}_{\mathfrak m}(A)\).
- Gives the weightwise convergent spectral sequence \(E_2\cong\operatorname{Ext}_E(k,k)\Rightarrow A\).
- Includes the submitted Lean 4.36.0 core algebraic formalization and the exact-rational Python verifier.

Prior double-Koszul-dual reconstruction is credited to Lu–Palmieri–Wu–Zhang (2008). The Lean archive formalizes the \(H^0\) quotient model and filtration equality, not the spectral-sequence convergence or degree-1-generation corollary; see SCOPE_AUDIT.md. The supplied Lean build report is accepted; CI replays the build, the Python checks, and manuscript compilation.

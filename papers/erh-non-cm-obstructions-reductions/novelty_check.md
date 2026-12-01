# Novelty and Prior-Art Check

**Paper:** *Linear-Algebraic Obstructions, Hadamard–Inertia Defects, and Two-Cutoff Analytic Reductions for the Extended Riemann Hypothesis over Non-CM Number Fields*  
**Author:** Ximing Wang  
**Date of audit:** December 1, 2026  
**Overall priority assessment:** **Provisional novelty** — no prior proof of our main results (Theorems 1.1, 1.2(1)–(3), 1.3(1)–(3), 1.4(1)–(3), and the standalone non-CM packaging and mixed-signature specializations of Theorem 1.5) was found in the literature searches documented below. As standard in this repository, provisional novelty records the outcome of available searches and is not a certification of global priority.

---

## 1. Primary Literature Inspected and Credited

### Late-November 2026 ERH Frontier
1. **Levent Alpöge and Claude** (Nov 20, 2026), *The Riemann Hypothesis and the Generalized Riemann Hypothesis for Dirichlet $L$-functions*, `https://alpo.ge/remark.pdf`, `https://github.com/leanprover-community/riemann-hypothesis`.
   - **Credited baseline:** Unconditional RH and Dirichlet GRH via elliptic theta lifts, arithmetic determinants, covolume comparison, and local divisibility.
2. **Axiom Math** (Nov 29, 2026), *The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields*, Hexagon `2611.01389v1`, `https://hexagonmath.org/2611.01389v1`.
   - **Credited baseline & direct comparison with §6.4 ("Where the method stops", pp. 68–69):**
     - Axiom Math §6.4 qualitatively notes three issues for non-CM fields: (i) field-compatible quadratic forms $x \mapsto \sum c_j \tau_j(x)^2$ have at least $r_2(K)$ negative directions; (ii) non-orthogonal positive-definite forms incur an uncomputed determinant defect $A(y)$ and fail at primes whose Frobenius acts as complex conjugation; (iii) Weil's 1956 theorem restricts algebraic Hecke characters to $K^{\mathrm{CM}}$.
     - **How our paper goes strictly beyond Axiom Math §6.4 (no prior proof found):**
       - **Theorem 1.1** drops field-multiplication compatibility entirely and proves that *any* $k_0$-linear representation $P : H \to \mathrm{GL}_r(k_0)$ (not assumed unitary or permutation) or non-unitary $M$-valued monomial $1$-cocycle preserving a positive-definite $k_0$-Hermitian (resp. rational diagonal) Gram matrix must still factor through $\operatorname{Gal}(M^{\mathrm{CM}}/k_0)$.
       - **Theorem 1.2** extends the signature count to *all* involution-compatible trace forms $q_{\sigma,\beta}$ ($\sigma^2 = \mathrm{id}$, $\beta \in K_+^\times$), proves the exact lower bound $n_- \ge \frac{1}{2}r_1(K) + 2r_2(K_+)$ for $\sigma \neq \mathrm{id}$, derives the Sylvester inertia obstruction to Baiying Liu's trace-resolution identity, and proves the **Three-Way Complexification Trap** closing the $i = \sqrt{-1}$ loophole across all three placements of $i$.
       - **Theorem 1.3** replaces Axiom Math's qualitative remark on the determinant defect with an **exact sharp universal constant** ($\frac{1}{2}\log 2$ per complex place, sharp over $K$ via stereographic approximation on $S^n$), AND uncovers the surprising contrast (Theorem 1.3(3)) that rational complexified trace-orthogonal frames actually have $\det(G_{\mathrm{arch}}) = 1$ and $\inf \mathcal{D}_{\mathrm{Had}}(U) = 0$ (so their obstruction is purely finite-place, not archimedean!).
       - **Theorem 1.4** gives the Schur–Deligne criticality characterization for Artin factors, shows rigorously that second-order constants in $\gamma_K$ are *not* the obstruction, and executes an exact algebraic Ramanujan–Lucas Maass–Shimura valuation audit of $f_{23}$ at $\tau_0 = (-19+\sqrt{-7})/46$.
3. **Baiying Liu** (Nov 30, 2026), *On the Generalized Riemann Hypothesis for Totally Real and CM Fields*, Hexagon `2611.01371v3`.
   - **Credited prior work:** Proposition 6.1 (Frobenius-representative independence for CM/totally real extensions), integral trace decomposition (§3.2), admissible quadratic primes (Lemma 5.1 / Proposition 7.1), two-cutoff subtraction of $R_K^\chi(x) - R_K^\chi(x_1)$, and Landau's one-sided Mellin criterion (Lemma 23.1).
   - **Exact distinction for Theorem 1.5:** Baiying Liu's paper works throughout under the standing hypothesis that $K$ is totally real or CM. Our Theorem 1.5 gives a self-contained, elementary, completely unconditional proof of the quadratic-prime selection, Siegel-zero exclusion, combined Heath-Brown + multiplicative large-sieve cancellation, $\gamma_K$-free two-cutoff reduction, and Landau Mellin criterion (including explicit real-zero residue exclusion) valid for **every arbitrary (non-CM) number field $K$**, with sharper cutoff $Y(x) = \exp((\log x)^3)$ and explicit specializations isolating mixed-signature $S_3$-cubic and $D_4$-quartic non-CM factors via the November 2026 CM/totally real ERH.
4. **Dean Cureton and Jesse Thorner** (`2610.00200v2`), **Boyang Hu** (`2610.00216v2`), **Baiying Liu** (`2611.00421v2`, `2611.00741v1`), **Manvir Jaswal** (`2611.01307v1`).
   - **Checked scope:** Quasi-RH zero-free regions for general Dedekind zeta functions and a totally real cubic case; no overlap with our obstruction, defect, Maass–Shimura, or reduction theorems.
5. **Ximing Wang** (Nov 30, 2026), *Off-Line Artin Holomorphy, CM-Core Meromorphic Rigidity, and a Characteristic Trichotomy for Dedekind Zero Multiplicities in $\mathrm{PSL}_2(\mathbb{F}_q)$* (companion Paper 1 in this repository).
   - **Relationship:** Paper 1 closed character-theoretic and meromorphic-factorization transfers from CM to non-CM fields; the present Paper 2 investigates the internal linear-algebraic, quadratic-form, archimedean-defect, modular-derivative, and analytic-reduction machinery directly over non-CM fields.

### Classical Foundations Credited
6. **André Weil** (1956), *On a certain type of characters of the idèle-class group of an algebraic number-field* — credited as the classical analogue of Theorem 1.1 for algebraic Hecke characters.
7. **Ernst Fischer** (1908), *Über den Hadamardschen Determinantensatz* (and **Horn–Johnson**, *Matrix Analysis*, Thm. 7.8.5) — credited for Fischer's determinantal inequality used in Theorem 1.3(2).
8. **Pierre Deligne** (1979), *Valeurs de fonctions $L$ et périodes d'intégrales* — credited for the definition of critical integer values used in Theorem 1.4(1).
9. **Goro Shimura** (1975), **Nicholas M. Katz** (1976), **Don Zagier** (2008) — credited for Maass–Shimura operators, $p$-adic modular forms, and Ramanujan's differential identities used in Theorem 1.4(3).
10. **Edmund Landau** (1905), **Harold M. Stark** (1974), **Jeffrey C. Lagarias and Andrew M. Odlyzko** (1977), **D. R. Heath-Brown** (1995), **Iwaniec–Kowalski** (2004), **Montgomery–Vaughan** (2007) — credited as the classical analytic number theory inputs combined in Theorem 1.5.

---

## 2. Result-by-Result Priority Summary

| Result | Status | Attribution / Distinction |
| --- | --- | --- |
| Theorem 1.1 — Unitary-frame linear rigidity & $M$-valued monomial $1$-cocycle rigidity | **Provisional novelty** (no prior proof found) | Analogy with Weil (1956) and impact on Baiying Liu (`2611.01371v3`, Prop. 6.1) explicitly credited |
| Theorem 1.2(1)–(2) — Exact signature classification of all involution-compatible trace forms $q_{\sigma,\beta}$ & Sylvester inertia obstruction | **Provisional novelty** for the full involution classification & trace-resolution obstruction | Qualitative $\sigma=\mathrm{id}$ remark in Axiom Math §6.4 and trace-resolution context in Baiying Liu §3.2 explicitly credited |
| Theorem 1.2(3) — Three-Way Complexification Trap | **Provisional novelty** (no prior proof found) | Exhaustive finite-place proof across all three placements of $i = \sqrt{-1}$ |
| Theorem 1.3(1)–(3) — Sharp $\frac{1}{2}\log 2$ Fischer–Hadamard trade-off, $K$-rational stereographic sharpness, and zero-defect contrast for rational complexified frames | **Provisional novelty** (no prior proof found) | Fischer (1908) and qualitative determinant-defect discussion in Axiom Math §6.4 explicitly credited |
| Theorem 1.4(1)–(2) — Schur–Deligne criticality dichotomy for Artin factors & two-cutoff bypass of second-order constants in $\gamma_K$ | **Provisional novelty** for the explicit Artin-factor dichotomy & bypass clarity | Deligne (1979) explicitly credited |
| Theorem 1.4(3) — Self-contained $\Gamma_0(2)$ proof of $(3,105,1323)$, exact Ramanujan–Lucas recurrence for $Q_m(f_{23},\tau_0) \in \mathbb{Q}$, and supersingular $2/(p^2-1)$ summability audit | **Provisional novelty** (no prior proof found) | Classical Ramanujan identities, Shimura (1975), Katz (1976), and Zagier (2008) credited |
| Theorem 1.5(1)–(3) — Self-contained unconditional $\gamma_K$-free two-cutoff reduction for arbitrary non-CM number fields & $S_3$/$D_4$ specializations | **Provisional novelty** for the standalone non-CM packaging, $\exp((\log x)^3)$ cutoff, and $S_3$/$D_4$ specializations | Stark (1974), Lagarias–Odlyzko (1977), Heath-Brown (1995), Landau (1905), and the CM/totally real two-cutoff framework of Baiying Liu (`2611.01371v3`) and Axiom Math (`2611.01389v1`) explicitly credited |

---

## 3. Disclosure of AI Assistance

Literature search, theorem discovery, counterexample testing (including falsifying intermediate non-CM ERH attempts), proof development, exact pure-Python verification (`verification.py`), PARI/GP cross-checks, adversarial auditing (`proof_audit.md`), and LaTeX manuscript preparation were performed in an AI-assisted mathematical research loop. All external references and theorem statements were cross-checked directly against the primary source files.

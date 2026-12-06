# Strengthened Congruences for Generalized Factorial Functions

**Author:** Ximing Wang.

**Date:** 2026-12-05 · **Mathematical priority:** 🟡 provisional first proof of the conjectured congruences (10b)–(10c) · **Lean priority:** 🟡 provisional first formalization.

## Source problem

Maxie D. Schmidt, “New Congruences and Finite Difference Equations for Generalized Factorial Functions,” *INTEGERS* **18** (2018), #A78, [journal PDF](https://math.colgate.edu/~integers/s78/s78.pdf), [arXiv:1701.04741](https://arxiv.org/abs/1701.04741).

Section 2.3, pp. 5–6, states Conjecture 1 (allow arbitrary integer \(\alpha\)) and the stronger Remark 1 conjecture (allow arbitrary integer moduli \(h\geq2\)). Section 3.1, p. 10, uses a binomial-divisibility assertion that fails for odd composite moduli; \(\binom{9}{3}=84\) is a counterexample.

## Prior work and novelty boundary

Schmidt's earlier paper, “Jacobi-Type Continued Fractions for the Ordinary Generating Functions of Generalized Factorial Functions,” *Journal of Integer Sequences* 20 (2017), Article 17.3.4 ([arXiv:1610.09691](https://arxiv.org/abs/1610.09691)), already gives general congruence representations for \(p_n(\alpha,R)\) using rational convergent/partial-fraction expansions; see its equations (18)–(19). The 2018 paper itself explicitly distinguishes that prior route from the finite-difference formulas introduced in §2.3. This project therefore does **not** claim the first general congruence property for generalized factorial products. Its provisional firstness is limited to a proof of the specific finite-sum congruence assertions (10b)–(10c) left conjectural in the 2018 paper, together with their all-\(h\), arbitrary-parameter strengthening.

## Main results

Write
\[
p_n(\alpha,R)=\prod_{j=0}^{n-1}(R+j\alpha),\qquad p_0(\alpha,R)=1.
\]

The core arithmetic lemma proves, for every \(k\geq1\) and \(\alpha,a\in\mathbb Z\),
\[
k\mid \alpha^{k-1}p_k(-\alpha,a).
\]
Its proof uses Bézout's identity, a coprime arithmetic-progression factor, prime-power peeling, and the coprime product rule.

Consequently, for every \(h\geq1\), \(n,t\geq0\), and \(\alpha,R\in\mathbb Z\), each nonzero-index summand in Schmidt's integer-cleared (10c) is divisible by
\[
h\alpha^{t+1}.
\]
Thus
\[
S_{10c}(n,h,t;\alpha,R)\equiv p_n(\alpha,R)\pmod{h\alpha^{t+1}},
\]
and
\[
S_{10b}(n,h;\alpha,R)\equiv p_n(\alpha,R)\pmod{h\alpha}.
\]
These imply the original moduli \(h\alpha^t\) and \(h\), respectively. The result removes the restrictions on parity/primality of \(h\), the special values of \(\alpha\), the affine form \(R=\beta n+\gamma\), and the bound \(t\leq h\).

The extra factor of \(\alpha\) is sharp: at \((n,h,t,\alpha,R)=(1,2,0,3,1)\), the difference is \(-24\), divisible by \(6\) but not by \(18\).

The Lean development also proves the integer Chu–Vandermonde identity and the \(r=0\) specialization of (10a).

## Scope and attribution

- Schmidt's Proposition 1 also displays a general-\(r\) coefficient form of (10a). That form is the numerator-coefficient identity already given by Schmidt's equation (7b); this project does not claim a new proof or a separate Lean formalization of the general-\(r\) form. The Lean theorem `exact_expansion_10a` covers the \(r=0\) specialization.
- The Lean gap witness formalizes the specific counterexample \(h=9,k=3\). It does not formalize the stronger universal statement that every odd composite \(h\) has some failing binomial coefficient.
- At \(\alpha=0\), (10c) is interpreted through its integer-cleared polynomial sum; the original rational Pochhammer expression containing \(R/\alpha\) is only defined for \(\alpha\ne0\).

## Verification

- **Lean:** pure Lean 4.36.0, zero Mathlib, five source modules, 957 lines, 43 theorems/lemmas, and nine definitions. The supplied report records `lake clean && lake build` with 12/12 jobs passing and no `sorry`, `admit`, `unsafe`, or `native_decide`. Repository CI independently rebuilds the archive and audits headline theorem axioms.
- **Python:** the independent zero-dependency verifier passed 1,331 exact-expansion cases, 7,168 Pochhammer-equivalence cases, 7,650 core-divisibility cases, 23,958 strengthened (10b) cases, and 108,900 strengthened (10c) cases, plus the sharpness and binomial-gap witnesses.
- **Priority:** both mathematical and Lean priority are provisional; targeted searches found no later proof or equivalent Lean source.

## Source artifacts

- [Manuscript PDF](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)
- [Lean 4 source archive](lean/schmidt_generalized_factorial_lean4.zip) · [Python verifier](code/verify.py)
- [Original Drive folder](https://drive.google.com/drive/folders/1ltKXI-GS7Q-e0s_swBOqYT1GIxabetRt)
- [Original README document](https://docs.google.com/document/d/1ZjpNN4Zuv4G2J20pzvMXOgUAiY4H4xa1mAnetc5Vw9I/edit)

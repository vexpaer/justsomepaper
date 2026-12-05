# Priority and prior work

**Assessment date:** 2026-12-06  
**Mathematical priority:** 🟡 provisional first resolution of Fallon et al. (2023), Conjecture 2.  
**Lean priority:** 🟡 provisional first formalization of this resolution, with the scope limits below.

## Mathematical result

Fallon, Manhart, Miller, Rehm, Warnberg, and Zinnel state Conjecture 2 on p. 29 of [INTEGERS 23 (2023), #A47](https://math.colgate.edu/~integers/x47/x47.pdf) / [arXiv:2301.10349](https://arxiv.org/abs/2301.10349). The manuscript proves the exact fixed-difference formula

rb([m] × [n], δ, 3) = 1 + Σᵢ (⌊|Dᵢ|/2⌋ + 1),

and shows the conjectured all-step expression is equal exactly when every δ-diagonal has length at most 5. It is strictly false once a diagonal has length at least 6. The original paper's Section 6 labels this as Future Work.

Targeted searches of the original article, later literature indexed by web search, and public GitHub code for the paper title, conjecture wording, and equivalent theorem identifiers found no earlier proof of this exact fixed-difference resolution. This is a **provisional** priority assessment, not certification of worldwide priority.

## Credited prior results

- Berikkyzy, Schulte, and Young determined aw([n],3) exactly in [EJC 24 (2017), P2.39](https://arxiv.org/abs/1604.08819). Butler et al. (2016) supplied earlier bounds and related results. The present work uses these one-dimensional results and does not claim them as new.
- The original Fallon et al. paper proves the grid Schur-equation result rb([m]×[n], x₁+x₂=x₃)=m+n+1; that theorem is different from the fixed-difference arithmetic-progression Conjecture 2.
- The generic disjoint-union additivity argument is elementary and is included as a reusable proof tool; priority is claimed for its application to the exact fixed-difference formula and the resulting sharp disproof, not for the general idea of componentwise additivity in isolation.

## Lean priority

Google DeepMind's [formal-papers-2023 project for arXiv:2301.10349](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2301.10349) is prior. Its project README explicitly scopes the formalization to Sections 2–5 and the Schur-equation main theorem; the source paper's Section 6 / Conjecture 2 is outside that scope. A targeted public-code search for the new fixed-difference theorem identifiers and the exact conjecture resolution found no equivalent Lean implementation. Lean priority is therefore **provisional first for this resolution**, not first for the source article or its background definitions.

The supplied Lean source reports a clean Lean 4.36.0 build, zero sorry, and standard core axioms. Its formalized fixed-difference theorem covers nonnegative natural-coordinate directions; the signed-direction reflection reduction is not formalized. The parallel theorem and dichotomy are conditional on an input function awVal satisfying the exact anti-van der Waerden-number property for each interval length. See [SCOPE_AUDIT.md](SCOPE_AUDIT.md). These scope limits do not change the mathematical proof's priority assessment.

## Classification

- **Proof first:** 🟡 provisional — include in papers/.
- **Lean first:** 🟡 provisional — the new resolution is not covered by the prior DeepMind formalization; record the exact scope limitation.
- **Repository destination:** papers/fallon-warnberg-rainbow-grid-conjecture-2/. Do not duplicate it under formalizations/, because the mathematical proof is also first.

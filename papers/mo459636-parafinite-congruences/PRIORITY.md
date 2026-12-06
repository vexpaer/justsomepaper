# Priority and prior-work assessment — MO 459636

**Checked:** 2026-12-07 (Asia/Shanghai)

## Verdict

- **Mathematical priority:** 🟡 Provisional first complete public resolution of both questions in Noah Schweber's MathOverflow 459636.
- **Lean priority:** 🟡 Provisional first completed Lean proof formalization of the original finite-language problem. This is not a claim to be the first Lean statement of the problem.
- **Scope:** the result answers the original two questions. It does not claim peer review, external acceptance, or certified worldwide priority.

## Public status

1. [MathOverflow 459636](https://mathoverflow.net/questions/459636) was still listed in the unanswered model-theory question index in the checked snapshot. No public answer containing a solution to either question was found.
2. [Left to Solve](https://lefttosolve.com/p/mo-459636) continues to display an Open status, but the site has stale/inconsistent status data.
3. The corresponding [Open Math Agents Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-459636.lean) exists. Its main theorem is still “by sorry”. It is a formal statement skeleton for a non-Fσ witness and is not a completed Lean proof. It does not establish the universal Σ⁰₃ upper bound.

## Prior art

- The largest congruence contained in an equivalence relation is the classical **syntactic congruence**, denoted syn(θ). Davey, Jackson, Maróti, and McKenzie explicitly use this definition in *Principal and syntactic congruences in congruence-distributive and congruence-permutable varieties*, J. Austral. Math. Soc. 85 (2008), 59–74, [DOI](https://doi.org/10.1017/S144678870800061X), §2. The paper does not give the descriptive-set-theoretic classification proved here.
- The related **Leibniz congruence** is a standard notion in abstract algebraic logic; see Josep M. Font, *On the Leibniz congruences*, Banach Center Publications 28 (1993), 17–36, [publication record](https://impan.pl/en/publishing-house/banach-center-publications/all/28/0/107888/on-the-leibniz-congruences).
- The Π⁰₂-complete benchmark Inf = {x ∈ 2^ℕ : x(n)=1 infinitely often} and the Baire-category obstruction to Fσ are standard descriptive set theory; see Kechris, *Classical Descriptive Set Theory* (1995).
- Targeted exact-phrase and related-term searches (parafinite congruences, syntactic congruence plus Borel complexity, and Leibniz congruence plus descriptive set theory) found the classical terminology and surrounding universal-algebra literature, but no earlier proof of the Σ⁰₃ upper bound or the explicit Π⁰₂-hard witness.

## Lean priority boundary

The OMA file is prior as a **statement**. It does not count as a prior completed formal proof because its main theorem contains sorry. The present archive proves the two original MathOverflow questions in pure Lean 4.36.0. Its witness algebra has one unary and one binary operation. No claim is made that this formalization proves a separate one-binary-operation encoding unless that encoding is independently supplied.

## Verification evidence

- Lean source archive: 2,408 lines and 68 theorem declarations; no sorry, admit, or custom axioms were found by source inspection.
- Gemini reports lake build 18/18; accepted under the supplied-build rule, without a local Lean rebuild.
- Python verifier: 5/5 suites passed when executed in this environment.
- The repository CI workflow independently replays the Lean build and axiom audit before publishing the release.
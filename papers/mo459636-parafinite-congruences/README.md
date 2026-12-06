# Descriptive set-theoretic complexity of parafinite congruences (MO 459636)

**Status:** 🟡 Provisional first mathematical resolution of both original questions; 🟡 provisional first completed Lean proof formalization of the original finite-language problem. Priority is a search-based assessment, not global certification.

Original question: [Noah Schweber, MathOverflow 459636](https://mathoverflow.net/questions/459636), December 2, 2023.

## Results

1. **Question 1 — negative:** for every algebra on ℕ in a finite finitary language, its set P_A of parafinite congruences is Σ⁰₃ in the full product space 2^(ℕ×ℕ), hence Borel.
2. **Question 2 — affirmative:** an explicit algebra A* = (ℕ, P, ⋆), with one unary and one binary operation, has P_A* continuously receiving the standard Π⁰₂-complete set Inf. Thus P_A* is Π⁰₂-hard and not Σ⁰₂.

The underlying operation E ↦ ~_E is the classical **syntactic congruence** (the largest congruence contained in an equivalence relation); this concept is prior work, including Davey–Jackson–Maróti–McKenzie (2008, §2). The contribution claimed here is the descriptive-set-theoretic classification and the explicit witness algebra, not the definition of syntactic congruence.

## Independent status and priority check

- The original MathOverflow question remains listed in the site's unanswered model-theory questions in the checked snapshot; no public answer resolving either question was found.
- [Left to Solve](https://lefttosolve.com/p/mo-459636) still labels the problem open, but its displayed status is inconsistent with its source repository.
- The [Open Math Agents statement file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-459636.lean) is an existing formal statement skeleton. Its main theorem still ends in “by sorry”; it is not a completed proof. It states the non-Fσ existence target and does not prove the universal Σ⁰₃ upper bound.
- Targeted literature and GitHub searches found the established syntactic-congruence/Leibniz-congruence background, but no earlier proof of these descriptive-complexity results. Both priority assessments therefore remain provisional.

## Lean and independent checks

- Lean 4.36.0, pure Lean (zero Mathlib dependencies), 2,408 lines, 68 theorem declarations.
- The source contains no sorry, admit, or custom axiom declarations. Main.lean audits the six main results with #print axioms; the reported core axioms are propext, Classical.choice, and Quot.sound.
- Gemini reported lake build 18/18; this report is accepted under the repository's supplied-build policy. No independent local Lean rebuild is claimed.
- verify_mo459636.py was run independently in this environment: all 5/5 test suites passed. These are executable regression checks, not a replacement for the Lean proof.
- The paper's countable-signature extension is explicitly identified as a paper proof observation; the supplied Lean development formalizes the finite-language statement.

## Files

- [Paper PDF (CI-built release asset)](https://github.com/vexpaer/justsomepaper/releases/download/mo459636-parafinite-congruences-v1.0.0/MO459636_Parafinite_Congruences.pdf)
- [TeX source](MO459636_Parafinite_Congruences.tex)
- [Lean 4 source archive](MO459636_Lean_Source.zip)
- [Python verification](verify_mo459636.py)
- [Priority assessment](PRIORITY.md)
- [Lean CI and release workflow](../../.github/workflows/mo459636-parafinite-congruences-lean.yml)

CI replays lake build, audits the main theorem axioms, runs the Python checks, builds the PDF, and publishes release mo459636-parafinite-congruences-v1.0.0 only after verification succeeds.
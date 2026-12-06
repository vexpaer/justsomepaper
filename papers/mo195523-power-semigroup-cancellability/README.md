# Cancellable elements in power semigroups of cancellative semigroups (MO 195523)

**Status:** 🟡 Provisional first mathematical resolution of Question 1 and the scoped structural results for Question 2; 🟡 provisional first Lean formalization of the new core theorems. This is a search-based priority assessment, not a certification of worldwide priority.

Original question: [Michał Masny, MathOverflow 195523](https://mathoverflow.net/questions/195523/certain-conditions-on-cancellative-semigroups), February 2, 2015. The checked public page had no answers as of December 7, 2026.

## Results

For a semigroup \(S\), let \(P(S)\) be the semigroup of all nonempty subsets under setwise multiplication. The conditions are:

- **(P1):** every left-cancellable element of \(P(S)\) is a singleton.
- **(P2):** every two-sided cancellable element of \(P(S)\) is a singleton.

1. **(P1) and (P2) are not equivalent, even for cancellative monoids.** For an injective, non-surjective group endomorphism \(\theta:G\to G\), the semidirect product \(G\rtimes_\theta\mathbb N\) satisfies (P2) and fails (P1). The concrete witness is \(\mathbb Z\rtimes_2\mathbb N\). Its opposite is a noncommutative, nongroup cancellative monoid satisfying (P1).
2. **Exact finite-subset characterization.** For every cancellative semigroup \(S\), every finite left-cancellable element of \(P(S)\) is a singleton if and only if \(S\) satisfies the Right Ore condition:
   \[
   (P1)_{\mathrm{fin}}\iff \forall a,b\in S,\ aS\cap bS\ne\varnothing.
   \]
3. **Right Ore does not imply unrestricted (P1).** In the positive Baumslag–Solitar monoid \(BS^+(1,2)\), the infinite set
   \[
   A_{\mathrm{both}}=\{(1,2)\}\cup\{(i^2+1,1):i\ge1\}
   \]
   is both left- and right-cancellable in its power semigroup. Thus \(BS^+(1,2)\) fails both (P1) and (P2), while its opposite is Right Ore and fails (P1).
4. Groups and commutative cancellative semigroups satisfy (P1); these classical cases are included for completeness and are credited as prior work.

**Scope:** Question 1 is answered completely. For Question 2, this note proves the finite-subset characterization and gives strict-separation examples; it does not claim a full classification of all cancellative semigroups satisfying unrestricted (P1) or (P2).

## Prior art and novelty boundary

- [MathOverflow 192157 — Cancellable elements of a power semigroup](https://mathoverflow.net/questions/192157/cancellable-elements-of-a-power-semigroup) gives the general criterion that \(A\) is not left-cancellable exactly when \(A(S\setminus\{c\})=AS\) for some \(c\in S\), and records that (P1) for a left-cancellative semigroup implies Right Ore. Its examples include non-singleton cancellable subsets in free semigroups. These facts are prior.
- [MathOverflow 195523](https://mathoverflow.net/questions/195523/certain-conditions-on-cancellative-semigroups) is the original unanswered question.
- [Tringali, *On the isomorphism problem for power semigroups*, arXiv:2402.11475](https://arxiv.org/abs/2402.11475), and its [DeepMind Lean formalization](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2402.11475), already cover general power-semigroup machinery, cancellability of power-semigroup elements, the commutative case, and free-semigroup examples. The commutative (P1) result and basic infrastructure here are not claimed as first formalizations.
- [Li–Tringali–Wang, *On cancellativity and power semigroups*, arXiv:2611.40845](https://arxiv.org/abs/2611.40845) is recent adjacent work on singleton preservation under power-semigroup isomorphisms; its stated main results are different from the (P1)/(P2) and Ore results here.

Targeted literature and GitHub searches found no earlier equivalent proof or Lean code for the finite characterization \((P1)_{\mathrm{fin}}\iff\mathrm{RightOre}\), the injective-endomorphism semidirect-product separation, or the explicit \(BS^+(1,2)\) infinite two-sided cancellable witness. The mathematical and Lean priority claims therefore remain provisional.

## Lean and independent checks

- Lean 4.36.0; zero Mathlib dependencies.
- 898 lines across five Lean files; 40 theorem declarations.
- Source audit: no actual `sorry`, `admit`, or custom `axiom` declarations. The `#print axioms` harness checks the eight main theorems against Lean's core axioms.
- Gemini's successful Lean build report is accepted under the supplied-build policy; no separate local Lean compilation is claimed here. The repository CI replays the build and axiom audit.
- `verify_mo195523.py` was run independently: all 5/5 test suites passed. These are regression checks, not a replacement for the Lean proof.

## Files and reproduction

- [Paper PDF](MO195523_Power_Semigroup_Cancellability.pdf)
- [TeX source](MO195523_Power_Semigroup_Cancellability.tex)
- [Lean 4 source archive](MO195523_Lean_Source.zip)
- [Independent Python verification](verify_mo195523.py)
- [Priority assessment](PRIORITY.md)
- [Lean CI and release workflow](../../.github/workflows/mo195523-power-semigroup-cancellability-lean.yml)

The Lean archive contains a standalone Lake project. To replay it:

```bash
unzip MO195523_Lean_Source.zip
cd mo195523
lake build
lake env lean Main.lean
python3 verify_mo195523.py
```

CI publishes `mo195523-power-semigroup-cancellability-v1.0.0` only after the Lean build, axiom audit, and Python suites pass.

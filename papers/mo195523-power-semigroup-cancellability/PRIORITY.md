# Priority and prior work

**Assessment date:** 2026-12-07.

- **Mathematics:** 🟡 Provisional first public resolution of MathOverflow 195523 Question 1 for cancellative semigroups, plus the exact finite-subset Right Ore characterization and the stated counterexamples. No full classification of unrestricted (P1)/(P2) is claimed.
- **Lean:** 🟡 Provisional first formalization of the new finite Ore characterization, the injective-endomorphism semidirect-product separation, and the explicit Baumslag–Solitar infinite witness. Generic power-semigroup infrastructure and the commutative case have prior formalizations.

## Evidence and prior work

1. [MathOverflow 195523](https://mathoverflow.net/questions/195523/certain-conditions-on-cancellative-semigroups) is the original problem, asked February 2, 2015. The checked public page has no answers.
2. [MathOverflow 192157](https://mathoverflow.net/questions/192157/cancellable-elements-of-a-power-semigroup) predates it and gives the criterion
   \[
   A\text{ is not left-cancellable}\iff\exists c\in S:\ A(S\setminus\{c\})=AS.
   \]
   It also records the necessary implication from (P1) to Right Ore for left-cancellative semigroups. Its free-semigroup examples show that non-singleton two-sided cancellable subsets in power semigroups are not new in general.
3. [Tringali, arXiv:2402.11475](https://arxiv.org/abs/2402.11475), together with the [DeepMind Lean source](https://github.com/google-deepmind/formal-papers-2024/blob/main/arxiv/2402.11475/Papers/arxiv_2402_11475/CancellativeElements.lean), formalizes power-semigroup cancellability, singleton regularity, the commutative case, and free-semigroup examples. These are explicitly credited.
4. [Li, Tringali, and Wang, arXiv:2611.40845](https://arxiv.org/abs/2611.40845) studies singleton preservation for isomorphisms of power semigroups of cancellative semigroups. It is adjacent literature, but its stated results do not establish the (P1)/(P2) separation or the finite Ore characterization.

## New results assessed

- For cancellative semigroups, (P1) and (P2) are not equivalent: \(\mathbb Z\rtimes_2\mathbb N\) satisfies (P2) but fails (P1).
- For every cancellative semigroup, \((P1)_{\mathrm{fin}}\iff\mathrm{RightOre}\).
- \(BS^+(1,2)\) has an explicit infinite subset that is left- and right-cancellable in its power semigroup; its opposite is Right Ore but fails (P1).
- The exact new theorem names searched in public GitHub code included `cancellative_P1_fin_iff_rightOre`, `semiDirect_op_satisfies_P1`, `A_both_rightCancellable`, and `rightOre_strictly_weaker_than_P1`; no matching prior code was found in the checked search snapshot.

Both priority assessments remain provisional because literature and code searches cannot certify global precedence.

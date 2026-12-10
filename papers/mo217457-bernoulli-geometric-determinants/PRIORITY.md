# Priority audit — MathOverflow 217457

Assessment date: 2026-12-10. Proof priority and Lean priority are evaluated separately.

## Mathematical proof priority

| Claim | Status | Evidence and scope |
| --- | --- | --- |
| Refutation of the unrestricted strict-increase assertion for D_n | ❌ Not first | Left to Solve [PR #28432](https://github.com/lefttosolve2/open-math-agents/pull/28432), 2026-11-28, already gives an independent degenerate counterexample. |
| General D_n>0 and D_n<=D_(n+1) for independent claims | ❌ Not first | Also proved in the PR #28432 proof file. The current low-order inequalities are weaker consequences. |
| The first independent degenerate equality example D_0=D_1=1 | ❌ Not first | Same obstruction as the prior PR; reproduced with attribution. |
| Dependent fair-coin period-three example | 🟡 Provisional | The exact coupling X_1=X_2=X_3 and the sequence D_1,D_2,D_3=4,4,1 were not found in the targeted prior-work search. It is an additional witness, not the first refutation. |
| Independent generating-function identities | 🟡 Provisional | Derived directly from the three-seasonal recurrences. No exact matching statement was located in the cited 2015 source or targeted search; global priority is not certified. |
| Exact low-order identities, especially the companion-sequence difference | 🟡 Provisional | General weak monotonicity of D_n is prior; the explicit formulas and companion-sequence identity are supplementary claims. |
| Exact geometric law for independent Bernoulli variables in the three-seasonal recurrence | 🟡 Provisional first | No exact equivalent was located in the three-seasonal source or targeted search. The 2022 homogeneous income-rate-2 Bernoulli determinant paper is related prior work but has a different recurrence and determinant construction. |
| Strict all-index monotonicity of the companion D-tilde_n in this Bernoulli model | 🟡 Provisional first | The prior PR establishes the general negative answer and independent weak monotonicity of D_n, not this Bernoulli companion-sequence theorem. |

The original MathOverflow post asks only whether D_(n+1)>D_n>0. It does not assume independence. The D-tilde inequality is a separate numerical conjecture mentioned by the original poster.

## Lean priority

| Formalization | Status | Scope |
| --- | --- | --- |
| General counterexample to strict increase and independent weak monotonicity of D_n | ❌ Not first | Already Lean-checked in Left to Solve PR #28432. |
| Exact three-seasonal Bernoulli geometric law and strict monotonicity of both determinant sequences | 🟡 Provisional first formalization | The current BernoulliTheorem.lean formalizes the all-index formulas and monotonicity theorem. No earlier formalization of this exact theorem was located. |
| Dependent period-three witness and second independent equality example | 🟡 Provisional | Formalized in Counterexamples.lean; no identical prior Lean encoding located. |
| Generating functions and the two low-order difference identities | ❌ Not formalized | No Lean-priority claim is made for these statements. |
| Remaining low-order theorem | ❌ Partial formalization only | LowOrderBounds.lean proves D_0, D_1, and D-tilde_0, not D_2-D_1 or D-tilde_0-D-tilde_1. |

## Verification record

- Lean toolchain: leanprover/lean4:v4.36.0; Init-only; no Mathlib.
- Supplied build report: 14/14 jobs, 0 sorry, 0 warnings, 0 native_decide.
- Root audit: eight named theorem declarations; allowed standard axioms are propext, Classical.choice, and Quot.sound.
- Python: five exact-rational test suites pass. The script is an independent computational check, not a substitute for a proof.
- Repository CI replays the Lean build, theorem-axiom audit, Python tests, and PDF build.

## Prior references

1. [MathOverflow 217457](https://mathoverflow.net/questions/217457/is-this-2x2-determinant-sequence-positive-and-increasing).
2. [Left to Solve PR #28432](https://github.com/lefttosolve2/open-math-agents/pull/28432), 2026-11-28.
3. Grigutis–Korvel–Šiaulys, [Ruin probability in the three-seasonal discrete-time risk model](https://arxiv.org/abs/1601.01153), 2015.
4. Grigutis–Jankauskas, [On 2x2 determinants originating from survival probabilities in homogeneous discrete time risk model](https://arxiv.org/abs/2102.06987), 2022.

**Overall disposition:** add under papers/ because the exact three-seasonal Bernoulli theorem has provisional mathematical priority and its Lean formalization is also provisionally first. Do not describe the original MathOverflow refutation as new.

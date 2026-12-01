# A Pure Lean 4 Formalization of Rivera's Conjecture on the Parity of $k$th Roots of Permutations

**Author:** Ximing Wang (`vexpaer@gmail.com`)

A complete, `sorry`-free, Mathlib-free Lean 4 formalization of Luis Manuel Rivera's Conjecture 1.4 on the parity of $k$th roots of permutations, together with a stronger $p$-adic valuation and congruence theorem, an end-to-end link from the symmetric-group definition of $T_k(c)$ to the recurrence, and an independent Python verification suite.

This directory is a **formalization**. The underlying mathematical result is **not first**.

## Credit for the prior mathematics

The core $p$-adic valuation lower bound and the normalized congruence recursion used to prove the conjecture are already contained in a 2015 theorem, eleven years before Rivera stated Conjecture 1.4:

- Christian Krattenthaler and Thomas W. Müller, *Truncated versions of Dwork's lemma for exponentials of power series and $p$-divisibility of arithmetic functions*, [Advances in Mathematics 283 (2015)](https://www.sciencedirect.com/science/article/pii/S0001870815002534). Preprint: [arXiv:1412.7014](https://arxiv.org/abs/1412.7014) (2014). The key statement is Corollary 4; the normalized congruence recursion is formula (2.13).

With $s_d = (-1)^{d-1}$ if $d\mid k$ and $0$ otherwise, the exponential generating function of $T_k(c)$ satisfies the truncated Dwork hypotheses of Corollary 4 at $\ell = v_p(k)+1$. The resulting valuation bound equals $v_p(c!)-\ell m-v_p(m!)$, which matches the main theorem formalized here. Combined with $T_k(0)=T_k(1)=1$, the recursion yields $c\equiv 0,1\pmod{p^{v_p(k)+1}}\implies T_k(c)\ne 0$, and hence Rivera's conjecture after running over all primes.

The contribution here is the Lean 4 formalization, the accompanying manuscript, and an explicit specialization of the 2015 theorem to Rivera's 2026 conjecture, not a first mathematical proof of the core $p$-adic theorem.

## Lean formalization priority

A first-publication review on 1 December 2026 (Asia/Shanghai) did not find an earlier complete Lean formalization of Rivera Conjecture 1.4. This Lean-first assessment is **provisional**.

## Source of the conjecture

Luis Manuel Rivera, *On the parity of $k$th roots of permutations*, [arXiv:2611.38356v1](https://arxiv.org/abs/2611.38356), submitted 27 November 2026, Conjecture 1.4. The author proved the $c\le 40$ case and left the general statement as a conjecture.

Define
\[
T_k(c)=\sum_{\substack{\pi\in S_c\\ \pi^k=\mathrm{id}}}\operatorname{sgn}(\pi),
\]
with $T_k(0)=1$. The conjecture asserts that for every even integer $k\ge 2$ and every integer $c\ge 2$,
\[
T_k(c)=0\implies c(c-1)\mid k.
\]

Related earlier work on even/odd $k$th-root generating functions includes Glebsky–Licón–Rivera, *On the number of even roots of permutations*, [arXiv:1907.00548](https://arxiv.org/abs/1907.00548) (2019). A related valuation framework appears in *A p-adic Valuation Calculus for Permutations with Restricted Cycle Lengths*, [arXiv:2610.40342](https://arxiv.org/abs/2610.40342) (2026-10-29); it was not found to give the general Rivera 1.4 proof in the review materials.

## Formalized theorems

| Lean theorem | Statement |
| --- | --- |
| `RiveraConjecture.master_padic_theorem` | Master $p$-adic valuation and congruence theorem for $T_k(c)$. |
| `RiveraConjecture.rivera_conjecture_1_4_rec` | Rivera's Conjecture 1.4 for the recurrence form of $T_k(c)$. |
| `RiveraConjecture.T_perm_eq_T_rec` | The signed permutation-count definition equals the recurrence. |
| `RiveraConjecture.rivera_conjecture_1_4` | Rivera's Conjecture 1.4 for the symmetric-group definition of $T_k(c)$. |

## Verification

- Toolchain: `leanprover/lean4:v4.36.0` (no Mathlib dependency).
- Independently checked on 2026-12-01 (Asia/Shanghai): `lake build` exit 0 (14 jobs), zero `sorry`/`admit`, no custom `axiom`/`opaque`.
- Independent Python suite `verify_rivera_conjecture_1_4.py` also exited 0 on the same day (exact permutation-sum checks, Artin–Hasse factorizations, $p$-adic integrality and congruences, and a finite range of Conjecture 1.4 including Rivera's Table 1).
- Axiom audit of the four main theorems: `[propext, Classical.choice, Quot.sound]`.

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/rivera-kth-roots-parity-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/rivera-kth-roots-parity-lean.yml)

```bash
git clone https://github.com/vexpaer/justsomepaper
cd justsomepaper/formalizations/rivera-kth-roots-parity
lake build
lake env lean Audit.lean
python3 verify_rivera_conjecture_1_4.py
```

## Manuscript

The original English LaTeX manuscript is preserved in [`paper/paper.tex`](paper/paper.tex). The historical package README is preserved in [`paper/README.package.md`](paper/README.package.md). Historical manuscript wording may still describe the work as a first proof of the conjecture or of a new master $p$-adic theorem; the priority assessment above supersedes that framing. The 2015 Krattenthaler–Müller reference should be cited, and the result should be described as a specialization of Corollary 4 to Rivera's conjecture.

Generative AI was used substantially in the proof development and formalization.

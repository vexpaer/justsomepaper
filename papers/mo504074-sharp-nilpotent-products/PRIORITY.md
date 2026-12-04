# Priority review — MathOverflow 504074

**Review date:** 2026-12-04  
**Mathematical priority:** 🟡 provisional first proof.  
**Lean priority:** 🟡 provisional first formalization of the constructive lower bound and affirmative Q2; not a complete formalization of the exact Q1 maximum.

## Original problem and status

[MathOverflow 504074](https://mathoverflow.net/questions/504074) was asked on 2025-11-19 and last edited on 2025-11-27 in the checked snapshot. The page had no answers. It asks for the maximal size of a finite set of degree-\(d\) nilpotents with nonzero product in quotients of \((\mathbb Z/n\mathbb Z)[x_1,\ldots,x_k]\).

The [Left to Solve entry](https://lefttosolve.com/p/mo-504074) still described the problem as open and not formalized, with no Lean statement. This is strong evidence against an earlier registered formalization, but the registry may lag behind unsubmitted or unpublished work.

## Searches performed

- Exact MathOverflow identifier 504074, exact title, and the principal expression \(d(k+1)-1\).
- Public web searches for the exact title, theorem formula, nilpotent-product phrasing, arXiv, and GitHub.
- GitHub code searches for MO504074, mo504074_sharp_lower_bound, and the manuscript title.
- The current vexpaer/justsomepaper tree was checked; no matching project or theorem entry existed before this import.
- Nearby [MathOverflow 332876](https://mathoverflow.net/questions/332876) is related in theme but concerns finite-dimensional commutative algebras over fields and does not give the present quotient-ring bound.

No equivalent prior exact maximum theorem or equivalent public Lean project was located. The search supports a provisional priority claim, not a certified worldwide first.

## Attribution and mathematical scope

The upper bound uses the established regular-ring Briançon–Skoda theorem. Lipman–Sathaye (1981) is prior work and is credited; it is not an earlier solution of MO 504074. The lower-bound cascade, exact value \(d(k+1)-1\), nonvanishing certificate, and squarefree refinement are the claimed new contribution.

The manuscript's direct citation locator should be read carefully: the regular-ring inclusion is given in Lipman–Sathaye's Theorem 1'' reformulation; their Theorem 2 is the Jacobian/conductor statement used in the proof. The original manuscript is preserved unchanged.

## Lean priority and coverage

No equivalent public Lean formalization was found; the Left to Solve page still had no Lean statement. The supplied Lean project has no sorry, admit, or custom axiom declarations and reports a successful Lean 4.36.0 build.

The actual exported declarations establish:
- mo504074_sharp_lower_bound: a construction of \(d(k+1)-1\) distinct degree-\(d\) nilpotents with nonzero product for every \(k\geq1,d\geq2\);
- mo504074_q2_affirmative: a strict improvement over the trivial bound for every \(k,d\);
- mo504074_concrete_k1_d2: the explicit modulus-729 example;
- elementary \(k=0\) and monomial barriers.

The declaration mo504074_briancon_skoda_upper is conditional on HasBrianconSkoda. The Lean project does not prove that property for \(\mathbb Z[x_1,\ldots,x_k]\), nor does it instantiate the conditional theorem for that ring. Therefore this is a first formalization candidate for the constructive lower bound and Q2, but not a complete Lean proof of the exact Q1 upper bound. The Lean-priority label remains 🟡.

## Decision

Admit the manuscript and accompanying formalization archive to papers/, because the mathematical proof appears complete and no equivalent prior proof was located. Keep both priority labels provisional and describe the Lean coverage boundary explicitly. Do not list this as a complete formalization of the exact maximum.

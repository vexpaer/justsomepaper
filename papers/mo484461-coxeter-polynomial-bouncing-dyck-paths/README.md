# MathOverflow 484461 — Coxeter polynomial of bouncing Dyck paths

**Author:** Ximing Wang.

[MathOverflow question 484461](https://mathoverflow.net/questions/484461) · [Earlier MathOverflow theorem and answer 303487](https://mathoverflow.net/a/311511) · [Left to Solve record](https://lefttosolve.com/p/mo-484461) · [Original Drive archive](https://drive.google.com/drive/folders/1WoRBxP58jE_WiO-xatjeKCPU2Rr8d08k)

## Scope and priority

For every bouncing Dyck path D = [c₁,…,cₙ], the Coxeter polynomial is
\[
\det(xI_n-\phi_D)=1+x+\cdots+x^n,
\qquad \phi_D=-C_D^{-1}C_D^{\mathsf T}.
\]
This polynomial characterization is already stated in Gjergji Zaimi's 2018 MathOverflow answer to [MO 303487](https://mathoverflow.net/a/311511); it is not claimed as a new mathematical result here. That answer also states the one-term recurrence and uses the entrywise formula φ_D = A_n + Y_D − X_Dᵀ, which fails even for the bouncing path [2,2,2,1]. The 2024 [MO 484461 question](https://mathoverflow.net/questions/484461) asks for a valid derivation of the recurrence and exact cofactor identity; the question had no posted answers in the checked 2026-12-04 snapshot.

**Mathematical priority: 🟡 provisional.** The contribution is a new elementary determinant proof of the recurrence and cofactor identity, based on the Cartan polynomial matrix M_D(x) = xC_D + C_Dᵀ. It does not claim first discovery of the polynomial characterization or first statement of the recurrence.

**Lean priority: 🟡 provisional.** An earlier [by14 submission, PR #166017](https://github.com/lefttosolve2/open-math-agents/pull/166017), dated 2026-12-01, is a statement-only contribution for human translation review; its description explicitly says that no local Lean check was run. It is not a completed formal proof. No earlier completed Lean proof was found in the checked public searches, but the earlier statement submission prevents a certified global-first claim.

## Main results

1. **Cartan polynomial reduction.** For every Dyck path,
   \[
   \det(xI_n-\phi_D)=\det(xC_D+C_D^{\mathsf T}).
   \]
2. **Uniform two-term recurrence.** For a bouncing path of length at least three, with tails D′ and D″,
   \[
   \det M_D(x)=(x+1)\det M_{D'}(x)-x\det M_{D''}(x).
   \]
   If c₁ = 2, this follows from a bordered determinant expansion. If c₁ ≥ 3, one row subtraction and one column subtraction reduce the first row and column to the required border form.
3. **Closed form and MO recurrence.**
   \[
   \det(xI_n-\phi_D)=\sum_{k=0}^n x^k
   =1+x\det(xI_{n-1}-\phi_{D'}).
   \]
4. **Principal block and cofactor.** The trailing (n−1)×(n−1) principal block of φ_D is φ_D′ for every Dyck path. For bouncing paths, the first column is −e_{c₁}, giving
   \[
   (-1)^{c_1+1}\det\bigl((xI_n-\phi_D)_{c_1,1}\bigr)=1.
   \]
5. **Periodicity.** φ_D^(n+1) = I_n, proved through a self-contained Cayley–Hamilton development.
6. **Counterexample to Zaimi's matrix formula.** The smallest bouncing counterexample is D = [2,2,2,1].
7. **Enumeration.** An explicit bijection identifies bouncing paths of length n ≥ 2 with bit strings in {0,1}^(n−2).

## Lean formalization

The standalone Lean 4.36.0 project contains **3,015 lines and 149 theorem declarations**, uses **zero Mathlib dependencies**, and contains no sorry, admit, or custom axiom declarations. The source package reports a successful Lean build; the repository CI independently replays lake build and audits the master theorem and key corollaries with #print axioms. The expected dependencies are Lean's core axioms only (propext, Classical.choice, Quot.sound).

The formalization includes the Cartan polynomial reduction, determinant recurrences, closed form, universal principal-minor identity, first-column/cofactor identity, Cayley–Hamilton periodicity, the explicit Zaimi-formula counterexample, and the bit-string bijection.

## Independent Python verification

verify_mo484461.py uses only the Python standard library and exact integer/rational arithmetic. It passed on 2026-12-04, checking:

- all **512** bouncing Dyck paths for lengths 1 ≤ n ≤ 10;
- all **196** Dyck paths for lengths 2 ≤ n ≤ 7 for the universal principal-minor identity;
- the characteristic polynomial, recurrence, cofactor identity, periodicity, and counterexample to the older matrix formula.

## Files

- MO484461_Coxeter_Polynomial_Bouncing_Dyck_Paths.pdf — English manuscript.
- MO484461_Coxeter_Polynomial_Bouncing_Dyck_Paths.tex — reproducible LuaLaTeX source.
- MO484461_Lean_Source.zip — complete standalone Lean project.
- verify_mo484461.py — independent exact-arithmetic verifier.

## Reproduce

~~~bash
python3 verify_mo484461.py

unzip MO484461_Lean_Source.zip
cd MO484461_Lean
lake build
~~~

The CI workflow also rebuilds the manuscript PDF and publishes a release after successful verification on main.

## Attribution

The problem statement originates in MathOverflow 484461; the earlier polynomial characterization and claimed recurrence are credited to Gjergji Zaimi's answer in MathOverflow 303487. The new proof and Lean development are archived here with the prior-work boundary stated above.

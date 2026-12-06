# Lamont–Smith Conjectures 7 & 8 — Absolute Bijective Multiplicative Persistence

**Author:** Ximing Wang.

**Priority status (2026-12-06):** proof firstness 🟡 provisional; Lean firstness 🟡 provisional. The six-dimension O.W.L. score remains Pending.

**Release:** [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/lamont-smith-bijective-persistence-conjectures-7-8-v1.0.0) · [Lean CI passed](https://github.com/vexpaer/justsomepaper/actions/runs/47596328053)

## Original problem

T. Lamont-Smith, “Multiplicative Persistence and Absolute Multiplicative Persistence,” *Journal of Integer Sequences* 24 (2021), Article 21.6.7, §7, p. 22, states Conjectures 7 and 8 for bijective representations.

In bijective base (b\geq1), the digits are (1,2,\ldots,b). Let (P_b(n)) be the number of digit-product iterations needed to reach a single digit, and let
\[
A(n)=\max_{1\leq b\leq n}P_b(n).
\]

## Results

**Conjecture 7 — exact least integer at each level.** For every integer (a\geq1),
\[
A(n)\geq a\implies n\geq a(a+1),
\qquad A(a(a+1))=a.
\]
Consequently, the least positive integer with absolute bijective persistence exactly (a) is (a(a+1)), attained in bijective base (b=a).

**Conjecture 8 — finite upper endpoint.** For every (a\geq1),
\[
A(n)=a\implies n\leq (a+2)^2(a+2)!.
\]
Thus every fixed absolute-persistence level is bounded both below and above, with an explicit factorial upper bound.

## Source-table consistency note

The original paper's Table 39 lists 1471 for level (a=10), although Conjecture 7 states the formula (a(a+1)). The theorem here gives 110. In bijective base 10, 110 is ([JJ]_{10}) (with (J=10)) and has persistence 10. The Table 39 entry therefore appears inconsistent with the conjecture statement and likely carries over the conventional-base value from Table 2.

## Proof architecture

- Establish digit-product descent inequalities for every bijective base.
- Prove the sharp lower bound by induction on the target persistence level, separating the small bases and the critical base (b=a).
- Prove an orbit lemma: if (k+1\leq b) and (r k!<b), then the number ((k+1)b-r) has persistence at least (k) in base (b).
- For Conjecture 8, choose (b=\lceil n/(a+2)\rceil) and apply the orbit lemma with (k=a+1).

## Lean formalization

- Lean **4.36.0**, zero Mathlib dependencies.
- `source-package.tar.xz` contains the three proof modules, package configuration, and named-theorem axiom audit. The manuscript TeX and Python verifier are committed alongside it.
- The supplied report states `lake clean && lake build` passed 10/10 jobs with zero `sorry`. Repository CI independently repeats the clean build, checks for `sorry`/`admit`/custom axiom declarations, prints the axioms of both main theorems, and runs `verify.py`.

Reproduce:

```bash
tar -xJf source-package.tar.xz
lake clean
lake build
lake env lean AxiomAudit.lean
python3 verify.py
```

## Priority audit

The 2021 JIS article explicitly labels both statements as Conjectures 7 and 8 on p. 22. A targeted search of the mathematical literature, OEIS references, and public GitHub/Lean code search found no earlier proof or matching formalization. This is recorded as **provisional firstness**, dated 2026-12-06; it is a search-based priority assessment, not an exhaustive certification.

- [Official JIS article page](https://cs.uwaterloo.ca/journals/JIS/VOL24/Lamont/lamont5.html)
- [Original article PDF, p. 22](https://cs.uwaterloo.ca/journals/JIS/VOL24/Lamont/lamont5.pdf#page=22)
- [GitHub code search: absolute bijective persistence](https://github.com/search?q=%22absolute+bijective+persistence%22&type=code)

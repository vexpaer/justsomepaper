# Priority review — Aliabadi Problems 5.5 and 5.6

**Review date:** 2026-12-06  
**Mathematical priority:** 🟡 provisional first proof of Problem 5.5; 🟡 provisional first exact class-2 classification for Problem 5.6.  
**Lean priority:** 🟡 provisional first formalization of these results.

## Exact result under review

1. **Problem 5.5:** an affirmative theorem for every finite nonabelian group, with a product-one-orderable, non-quotient-realizable witness of support at most three. The bound is sharp.
2. **Problem 5.6:** a necessary-and-sufficient criterion for finite groups of nilpotency class at most two:
   \[
   \exists g,u,\quad \langle u\rangle\cap\langle[g,u]\rangle\ne\{1\}.
   \]
   The full classification of Problem 5.6 over arbitrary finite nonabelian groups is not claimed.
3. **Sharp examples:** no two-valued witness in \(\mathrm{Heis}_p\) for odd primes; a two-valued witness in \(M_{27}=C_9\rtimes C_3\).

## Prior work credited

1. **Aliabadi (2026), “Quotient-realizable multisets in finite groups: Enumeration and product-one obstructions,” Utilitas Mathematica 129, 105–125, DOI 10.61091/um129-06.** Published online 2026-12-04. The source poses Problems 5.5 and 5.6 on p. 123. Its earlier abelianization-only result does not guarantee product-one orderability; the strengthened Problem 5.5 is explicitly left open. The source's dihedral and dicyclic two-valued constructions are prior.
2. **Aliabadi (2026), “A Nonabelian Twist on Differences of Bijections,” arXiv:2605.16478.** Its Problem 7.6 and corresponding abelianization obstruction are weaker than Problem 5.5 because they do not require a product-one ordering. No priority claim is made for that weaker result.
3. **Existing repository work:** papers/aliabadi-vertical-cancellations/ concerns decimal vertical-cancellation conjectures in a different paper; it is not prior work on quotient-realizable multisets.

## Priority searches

- The publisher's current article and PDF were checked, including the open-problem statements on p. 123.
- Public web searches covered the exact problem numbers, quotient-realizable terminology, the class-2 criterion, and the Heisenberg/M27 examples.
- Global GitHub searches for exists_abelian_noncentral_conjugate, problem_5_6_class2_iff, and the exact quotient-realizable problem phrasing returned no equivalent public implementation.
- The target repository contained the separate vertical-cancellations project but no quotient-multisets package before this addition.

These searches support a **provisional** first-publication assessment; absence from search results is not a proof of worldwide priority. Mathematical priority and Lean priority are assessed separately.

## Lean and verification audit

- Lean 4.36.0, zero Mathlib dependencies; seven original modules, 3,449 lines, 102 theorem/lemma declarations.
- Source inspection found no sorry, admit, axiom, native_decide, or unsafe declarations.
- The supplied Gemini build report states lake clean/build passed 16/16 jobs. Per the intake rule, this report is accepted without a second local Lean compilation.
- The supplied axiom audit reports only [propext, Classical.choice, Quot.sound] for the four exported master theorems. AxiomAudit.lean is included for replay.
- The supplied Python verifier was run during intake; all assertions passed.

## Source-document discrepancy

The supplied Google Doc proof draft mixes a fixed-\(m\) statement with an existential class-2 criterion. The fixed-\(m\) interpretation is false; the corrected existential statement in manuscript.tex and main_problem_5_6_class2_dichotomy is the canonical scope. See ERRATA.md.

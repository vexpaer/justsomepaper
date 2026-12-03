# Priority review — 2026-12-04 (UTC+8)

Mathematical priority: provisional first complete disproof. Lean priority: provisional first formalization. Neither is an unconditional claim of world priority.

Original: Ezerman, Meyer and Solé, On Polynomial Pairs of Integers, JIS 18 (2015), Article 15.3.5, Conjecture 4, p. 5: https://cs.uwaterloo.ca/journals/JIS/VOL18/Ezerman/eze3.pdf ; https://arxiv.org/abs/1210.7593 . Table 1 already contains the seed pairs (7,88), (7,858), (77,88), (77,858), (77,80088), not the submitted nonpalindromic-factor counterexample.

Searches of indexed literature, arXiv, MathOverflow, OEIS, and GitHub for the title, author names, palindromic/polynomial pairs, exact counterexample, PalindromicPairs and conjecture4_disproved located no earlier equivalent disproof or Lean formalization. https://github.com/search?q=conjecture4_disproved&type=code

The submitted counterexample is 700077 × 88000000858 = 61606776600666066; reversed factors multiply to 66066600667760616. The units carry is 56. Minimality applies only within the displayed two-block family. The arbitrary-base lifting requires admissible seed pairs with a units carry and the specified palindrome conditions.

Gemini reports Lean 4.36.0 clean build 14/14, no sorry/admit/native_decide/custom axioms. Source archive includes the main theorem and arbitrary-large-counterexamples theorem, plus an axiom audit. Independent CI is configured; no local Lean build was performed for intake.

# Quotient packing in two-block voltage lifts and strengthened ACZ overlap filters

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Priority](PRIORITY.md) · [Audit](AUDIT.md)

Ximing Wang, South China University of Technology, 2026-12-30. Gemini2 G2-01/G2-03/G2-05 collaborative rounds R16/R16/R459; independently corrected and extended by Dot.

For the two-block finite-group voltage family, contracting the internal coset components gives exact packing and cut identities. Woodall equality follows for trivial subgroup, nontrivial gcd of subgroup orders, or both subgroups normal (all abelian groups), including coprime nontrivial orders in the normal case. Nonnormal coprime cases and general Woodall remain open. In the ACZ empty-triple subclass, the strengthened necessary incidence filters eliminate all templates at m=5,6 and reduce survivors to 19 and 266 at m=7,8. Survivors do not imply realizability.

Independent replay: `python -B verify.py` (imports strong.py, strongest.py), all 2,635 explicit assertions, plus complete finite template censuses. All three original verification scripts also pass. No Lean verification or external peer review; parent E/89 unchanged.

**Follow-up:** [Label-balanced quotient packing](../label-balanced-quotient-packing/) closes the remaining nonnormal coprime two-block cases and extends to multi-block systems; new ACZ singleton pinning and conditional census supersede the earlier 19/266 bounds.

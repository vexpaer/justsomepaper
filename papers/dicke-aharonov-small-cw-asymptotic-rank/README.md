# Small CW, Dicke, and Aharonov tensors

**Ximing Wang** · [Provisional A / 73](RATING.md) · No Lean formalization.

- **All-q lower bound.** The optimized asymmetric laser lower bound exceeds the local dimension for all q ≥ 2 in the family obtained by gluing three invertible q-by-q pairings on W support. The proof now explicitly lifts a tight scalar word-type restriction. The optimizer's real transition is rigorously bracketed between 7.23 and 7.24. It is a transition of the bound, not a determination of exact rank.
- **Exact asymptotic subrank.** All invertible gluings, including the non-tight ones, have subrank 3(q/2)^(2/3) over every field. Over the complex numbers their GHZ round-trip rate tends to 3/2 as q grows. After normalizing two pairings to identity, the cosquare of the third decides tightness over algebraically closed fields of characteristic other than 2.
- **Dicke and determinant consequences.** The balanced small-CW/Dicke bound is prior (Tomar v4, Remark 7.2). The paper distinguishes the field-independent rank and subrank inequalities from the complex quantum-functional statements and explains exactly what passing to Kronecker squares proves for the determinant and permanent.

[Manuscript](paper.tex) · [Priority and analytic audit](LASER-AUDIT.md) · [Exact verification script](verify_strengthened.py). The existing symbolic and numerical verifier also passes.

# MO 499500 — No Best One-Variable Approximation to Commutativity

**Priority:** Provisional first complete proof and provisional first Lean formalization (2026-12-09). Both questions are answered in the negative. The original question is [MathOverflow 499500](https://mathoverflow.net/questions/499500), posted 2025-08-23 by Noah Schweber; no answer was visible in the checked public snapshot. Earlier [MO 498802](https://mathoverflow.net/questions/498802) supplied examples of co-Jacobson sentences using coprime multiplicative orders, but not the no-least-element theorem. Jacobson's theorem is prior work; see [Equational proofs of Jacobson's Theorem](https://arxiv.org/abs/2310.05301). Searches for the exact problem and theorem identifier found no earlier complete proof or Lean implementation; this is a provisional priority finding, not a claim of exhaustive priority.

## Results

- A, the one-variable sentences implying commutativity, has no greatest element: characteristic-p Jacobson sentences, a characteristic-zero ultraproduct, and free-algebra transfer.
- B, the one-variable consequences of commutativity, has no least element: Boolean-existential normalization, bounded-degree matrix transfer via commuting tensor witnesses and tiled companion matrices, and a cyclotomic order obstruction.

## Artifacts

- [Manuscript PDF](MO_499500_Approximating_Commutativity.pdf) and [TeX](MO_499500_Approximating_Commutativity.tex)
- [Complete original Lean source ZIP](MO_499500_Lean_Source.zip)
- [Python checks](verify_mo499500.py)

Gemini reports Lean 4.36.0, eight modules, 16,858 lines, 870 declarations, full lake build, no sorry or warnings, and only propext, Classical.choice, Quot.sound for MO499500.mo_499500_main. Source archive inspected: endpoint and A/B definitions match the stated problem. Independent compilation is delegated to [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mo499500-one-variable-commutativity-lean.yml). The fixed Type universe in RingStruct suffices for the constructed countermodels and the all-rings statements via restriction; the source is preserved as delivered.

```sh
unzip -q MO_499500_Lean_Source.zip -d lean
cd lean
lake build
lake env lean MO499500/Main.lean
cd ..
python3 verify_mo499500.py
```

Release mo499500-one-variable-commutativity-v1.0.0 is CI-gated. Research repository maintained by Ximing Wang with AI assistance.

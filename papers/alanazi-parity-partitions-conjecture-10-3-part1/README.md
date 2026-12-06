# Alanazi–Kalita–Mahanta–Saikia: Conjecture 10.3 (Part 1) and Remark 10.4

**Author:** Ximing Wang.

AI-assisted research (Gemini), December 1, 2026. **Priority: provisional first proof and provisional first complete Lean formalization**, based on the literature and code search on December 2, 2026.

Under Convention (A), the paper proves for every natural number m ≥ 1 that 4 q_od^eu(2m) < p(m), hence 5 q_od^eu(2m) < q_eu^od(2m). The original [Conjecture 10.3 and Remark 10.4](https://arxiv.org/html/2611.38934v1#S10) include a transfer inequality, finite computations and an asymptotic result but not a proof for the full even range. The previously collected [Part 2](../alanazi-parity-partitions-conjecture-10-3-part2/) concerns a separate Convention (BW) inequality, not simply odd n.

## Artifacts

- [PDF](paper.pdf) and [TeX](paper.tex), original bytes.
- [Original Lean archive](AlanaziPart1_Lean4.zip) (includes source README and paper).
- [Lean project](lean/) and [Python verifier](verify_conjecture_10_3_part1.py).

Gemini reports Lean 4.36.0, zero Mathlib dependencies, zero sorry/admit/native_decide, successful lake build and standard axioms only. The independent Python script was rerun successfully during the review. CI replays the build and axiom audit; release is published after verification.

```sh
cd lean
lake build
printf 'import AlanaziPart1\n#print axioms AlanaziPart1.remark_10_4_stronger\n#print axioms AlanaziPart1.conjecture_10_3_part1\n#print axioms AlanaziPart1.conjecture_10_3_part1_even\n' | lake env lean --stdin
cd ..
python3 verify_conjecture_10_3_part1.py
```

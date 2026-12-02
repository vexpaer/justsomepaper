/-
  CirculantECD.lean


  Root library module for the pure Lean 4 (v4.36.0, zero Mathlib) formalization of:
    - Main Theorem 1 (`CirculantECD.circulant4_ecd_index_eq_3`):
      Complete resolution of the r = 1 (4-regular) case of Conjecture 5 of
      Alex Diko & Ján Mazák, "Even cycle decompositions of small regular graphs",
      arXiv:2611.41240v1 (30 Nov 2026).
    - Main Theorem 2 (`CirculantECD.circulant4r_corollary24_strengthened`):
      Unconditional strengthening of Corollary 24 for 4r-regular circulants of
      odd order n > 64(r - 1) via Lemma 21 (merging by rotation).
-/
import CirculantECD.Basic
import CirculantECD.CoprimeStrip
import CirculantECD.TwoFourCycles
import CirculantECD.NonCoprime
import CirculantECD.Main

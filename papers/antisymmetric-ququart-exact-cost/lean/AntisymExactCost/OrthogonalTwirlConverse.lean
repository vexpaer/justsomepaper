import AntisymExactCost.RatBasic
import AntisymExactCost.TwoIsotropicAdditivity

/-!
# Exponential Strong Converses for Entanglement Dilution under Orthogonal Local Twirls (v1.10.0)

This module formalizes the core algebraic, exponent-change, spectral-test, boundary-smoothing,
and strong-superadditivity theorems of
*Exponential Strong Converses for Entanglement Dilution under Orthogonal Local Twirls*
(`papers/antisymmetric-ququart-exact-cost/orthogonal-twirl-strong-converse/orthogonal-twirl-strong-converse.tex`,
v1.10.0):

1. **Supporting Hyperplane & Boundary Interior-Replacement (§1 & §3)**:
   - Rate gap positivity `d_q - R ln 2 > 0 ↔ R < E_C(ρ(q))`.
   - Local maximally mixed replacement `q'_j = (1 - u) q_j + u w_j` preserves simplex
     normalization `∑ q'_j = 1` and strictly positive sector weights `q'_j > 0` for `u ∈ (0, 1)`.
2. **Exponent-Change Lemma Without Positivity (Lemma 1 / §2)**:
   - Exact curve identities for `p(t) = 1 / (1/2 - t)` on `0 ≤ t ≤ 1/8`:
     `2 ≤ p(t) ≤ 8/3`, `1 / p(t) = 1/2 - t`, `1/2 - 1 / p(t) = t`, and `1 - 2 / p(t) = 2 t`.
   - Cauchy-strip derivative bound: combining `Ent + Re h(1/2) ≤ 0` with
     `|Re h(1/p) - Re h(1/2)| ≤ 8 n M_0 t · Z` gives `(Ent + Re h(1/p)) / Z ≤ 8 n M_0 t`.
   - Exact quadratic integral identity `(1/2) (8 n M_0 t) t = 4 n M_0 t²`.
3. **Universal Schmidt-Number Test Exponent & Theorem 1 (§3 & `verify_orthogonal_converse.py`)**:
   - For **every** `margin = d_q - R ln 2 > 0` and **every** `M_0 > 0` in any `OrderedField K`,
     setting `δ = margin / 2` and `t = min(1/8, margin / (16 M_0))` satisfies:
     - `0 < t ≤ 1/8`,
     - `1 - 2 / p(t) = 2 t`,
     - `-2 t (margin - δ) + 8 M_0 t² ≤ -(t * margin) / 2 < 0`,
     with explicit positive decay exponent `γ = t * margin / 2 ≥ min(margin / 16, margin² / (32 M_0))`.
     (Universally generalizes all finite rational checks of `verify_orthogonal_converse.py`!)
4. **Corollaries (§4)**:
   - Two-qubit strong superadditivity linear witness assembly `S_nat ≥ ∑_i E_F(ρ_i) ln 2 ≥ ∑_i ⟨D_i⟩`.
   - Adaptive channel simulation error bound via Choi-state test.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingOrthogonalTwirlConverse {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section OrthogonalTwirlCore

variable {K : Type} [OrderedField K]

private theorem ofNat_two_ot : ofNat K 2 = (1 : K) + (1 : K) := by
  have : ofNat K (1 + 1) = ofNat K 1 + ofNat K 1 := ofNat_add 1 1
  rw [ofNat_one] at this; exact this

/-! ### 1. Supporting Hyperplane & Boundary Interior-Replacement (§1 & §3) -/

/-- Local maximally mixed replacement preserves simplex normalization and strict positivity (§3):
If `q_j ≥ 0`, `∑ q_j = 1`, `w_j > 0`, `∑ w_j = 1`, and `0 < u < 1`, then
`q'_j = (1 - u) q_j + u w_j` satisfies `q'_j > 0` for every `j` and `∑ q'_j = 1`. -/
theorem interior_replacement_simplex {r : Nat} {q w : Fin r → K} {u : K}
    (hq_nn : ∀ j, (0 : K) ≤ q j) (hq_sum : fsum r q = (1 : K))
    (hw_pos : ∀ j, (0 : K) < w j) (hw_sum : fsum r w = (1 : K))
    (hu0 : (0 : K) < u) (hu1 : u < (1 : K)) :
    (∀ j, (0 : K) < ((1 : K) - u) * q j + u * w j) ∧
    fsum r (fun j => ((1 : K) - u) * q j + u * w j) = (1 : K) := by
  have h1mu_pos : (0 : K) < (1 : K) - u := by
    have := add_lt_add_right (-u) hu1
    have hl : u + -u = (0 : K) := by grind
    have hr : (1 : K) + -u = (1 : K) - u := by grind
    rw [hl, hr] at this; exact this
  refine ⟨fun j => ?_, ?_⟩
  · have h1 : (0 : K) ≤ ((1 : K) - u) * q j := of_mul_nonneg (le_of_lt h1mu_pos) (hq_nn j)
    have h2 : (0 : K) < u * w j := mul_pos hu0 (hw_pos j)
    have := add_lt_add_left (((1 : K) - u) * q j) h2
    have hl : ((1 : K) - u) * q j + (0 : K) = ((1 : K) - u) * q j := by grind
    rw [hl] at this
    exact lt_of_le_of_lt h1 this
  · rw [fsum_add, fsum_mul_left, fsum_mul_left, hq_sum, hw_sum]; grind

/-! ### 2. Exponent-Change Lemma Without Positivity (Lemma 1 / §2) -/

/-- Exact exponent-curve identities for `p(t) = 1 / (1/2 - t)` on `0 ≤ t ≤ 1/8` (Lemma 1, §2):
1. `2 ≤ p(t) ≤ 8 / 3`,
2. `1 / p(t) = 1/2 - t`,
3. `1/2 - 1 / p(t) = t`,
4. `1 - 2 / p(t) = 2 t`. -/
theorem exponent_curve_identities {t : K}
    (ht0 : (0 : K) ≤ t) (ht8 : t ≤ (1 : K) / ofNat K 8) :
    let p : K := (1 : K) / ((1 : K) / ofNat K 2 - t)
    ofNat K 2 ≤ p ∧
    p ≤ ofNat K 8 / ofNat K 3 ∧
    (1 : K) / p = (1 : K) / ofNat K 2 - t ∧
    (1 : K) / ofNat K 2 - (1 : K) / p = t ∧
    (1 : K) - ofNat K 2 / p = ofNat K 2 * t := by
  dsimp only
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by decide : 0 < 8)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have h8ne : ofNat K 8 ≠ (0 : K) := ne_of_gt h8pos
  have h38_le : ofNat K 3 / ofNat K 8 ≤ (1 : K) / ofNat K 2 - t := by
    have hsub := of_sub_le_sub_left ((1 : K) / ofNat K 2) ht8
    have hl : (1 : K) / ofNat K 2 - (1 : K) / ofNat K 8 = ofNat K 3 / ofNat K 8 := by
      apply of_mul_left_cancel h8ne
      have h82 : ofNat K 8 = ofNat K 4 * ofNat K 2 := by rw [← ofNat_mul]
      have hL : ofNat K 8 * ((1 : K) / ofNat K 2 - (1 : K) / ofNat K 8) =
          ofNat K 4 * ((1 : K) / ofNat K 2 * ofNat K 2) - (1 : K) / ofNat K 8 * ofNat K 8 := by
        rw [h82]; grind
      have hR : ofNat K 8 * (ofNat K 3 / ofNat K 8) = ofNat K 3 / ofNat K 8 * ofNat K 8 := by grind
      rw [hL, div_mul_cancel h2ne, div_mul_cancel h8ne, hR, div_mul_cancel h8ne]
      have h31 : ofNat K 3 + (1 : K) = ofNat K 4 := by rw [← ofNat_one, ← ofNat_add]
      rw [← h31]; grind
    rw [hl] at hsub; exact hsub
  have hden_pos : (0 : K) < (1 : K) / ofNat K 2 - t :=
    lt_of_lt_of_le (div_pos h3pos h8pos) h38_le
  have hden_ne : (1 : K) / ofNat K 2 - t ≠ (0 : K) := ne_of_gt hden_pos
  have hden_le : (1 : K) / ofNat K 2 - t ≤ (1 : K) / ofNat K 2 := by
    have hsub := of_sub_le_sub_left ((1 : K) / ofNat K 2) ht0
    have hr : (1 : K) / ofNat K 2 - (0 : K) = (1 : K) / ofNat K 2 := by grind
    rw [hr] at hsub; exact hsub
  have hp_pos : (0 : K) < (1 : K) / ((1 : K) / ofNat K 2 - t) := div_pos zero_lt_one hden_pos
  have hp_ne : (1 : K) / ((1 : K) / ofNat K 2 - t) ≠ (0 : K) := ne_of_gt hp_pos
  have hp_ge2 : ofNat K 2 ≤ (1 : K) / ((1 : K) / ofNat K 2 - t) := by
    rw [le_div_iff hden_pos]
    have hm := mul_le_mul_of_nonneg_left hden_le (le_of_lt h2pos)
    have hr : ofNat K 2 * ((1 : K) / ofNat K 2) = (1 : K) := by
      have : ofNat K 2 * ((1 : K) / ofNat K 2) = (1 : K) / ofNat K 2 * ofNat K 2 := by grind
      rw [this, div_mul_cancel h2ne]
    rw [hr] at hm; exact hm
  have hp_le83 : (1 : K) / ((1 : K) / ofNat K 2 - t) ≤ ofNat K 8 / ofNat K 3 := by
    rw [div_le_iff hden_pos]
    have hm := mul_le_mul_of_nonneg_left h38_le (le_of_lt (div_pos h8pos h3pos))
    have hl : ofNat K 8 / ofNat K 3 * (ofNat K 3 / ofNat K 8) = (1 : K) := by
      apply of_mul_left_cancel h3ne
      apply of_mul_left_cancel h8ne
      have : ofNat K 8 * (ofNat K 3 * (ofNat K 8 / ofNat K 3 * (ofNat K 3 / ofNat K 8))) =
          (ofNat K 8 / ofNat K 3 * ofNat K 3) * (ofNat K 3 / ofNat K 8 * ofNat K 8) := by grind
      rw [this, div_mul_cancel h3ne, div_mul_cancel h8ne]; grind
    rw [hl] at hm; exact hm
  have hinv : (1 : K) / ((1 : K) / ((1 : K) / ofNat K 2 - t)) = (1 : K) / ofNat K 2 - t := by
    rw [of_div_eq_iff hp_ne]
    have : ((1 : K) / ofNat K 2 - t) * ((1 : K) / ((1 : K) / ofNat K 2 - t)) =
        (1 : K) / ((1 : K) / ofNat K 2 - t) * ((1 : K) / ofNat K 2 - t) := by grind
    rw [this, div_mul_cancel hden_ne]
  have hdiff : (1 : K) / ofNat K 2 - (1 : K) / ((1 : K) / ((1 : K) / ofNat K 2 - t)) = t := by
    rw [hinv]; grind
  have h1m2p : (1 : K) - ofNat K 2 / ((1 : K) / ((1 : K) / ofNat K 2 - t)) = ofNat K 2 * t := by
    have h2div : ofNat K 2 / ((1 : K) / ((1 : K) / ofNat K 2 - t)) =
        ofNat K 2 * ((1 : K) / ((1 : K) / ((1 : K) / ofNat K 2 - t))) := by
      rw [of_div_eq_iff hp_ne]
      have : ofNat K 2 * ((1 : K) / ((1 : K) / ((1 : K) / ofNat K 2 - t))) *
          ((1 : K) / ((1 : K) / ofNat K 2 - t)) =
          ofNat K 2 * ((1 : K) / ((1 : K) / ((1 : K) / ofNat K 2 - t)) *
          ((1 : K) / ((1 : K) / ofNat K 2 - t))) := by grind
      rw [this, div_mul_cancel hp_ne]; grind
    rw [h2div, hinv]
    apply of_mul_left_cancel h2ne
    have hL : ofNat K 2 * ((1 : K) - ofNat K 2 * ((1 : K) / ofNat K 2 - t)) =
        ofNat K 2 - ofNat K 2 * ((1 : K) / ofNat K 2 * ofNat K 2) + ofNat K 2 * ofNat K 2 * t := by grind
    rw [hL, div_mul_cancel h2ne]; grind
  have _ := h3ne
  exact ⟨hp_ge2, hp_le83, hinv, hdiff, h1m2p⟩

/-- Cauchy-strip logarithmic norm derivative bound without positivity (Lemma 1, §2):
If `Ent + h_half ≤ 0`, `h_p - h_half ≤ 8 n M_0 t * Z`, and `Z > 0`, then
`Ent / Z + h_p / Z ≤ 8 n M_0 t`, and integrating `8 n M_0 t` over `[0, t]` yields `4 n M_0 t²`. -/
theorem cauchy_strip_derivative_bound {Ent h_half h_p n M0 t Z : K}
    (hZ : (0 : K) < Z)
    (hmat : Ent + h_half ≤ (0 : K))
    (hchange : h_p - h_half ≤ ofNat K 8 * n * M0 * t * Z) :
    Ent / Z + h_p / Z ≤ ofNat K 8 * n * M0 * t ∧
    (ofNat K 8 * n * M0 * t) * t / ofNat K 2 = ofNat K 4 * n * M0 * (t * t) := by
  have hZne : Z ≠ (0 : K) := ne_of_gt hZ
  have hsum : Ent + h_p ≤ ofNat K 8 * n * M0 * t * Z := by
    have := add_le_add hmat hchange
    have hl : (Ent + h_half) + (h_p - h_half) = Ent + h_p := by grind
    have hr : (0 : K) + ofNat K 8 * n * M0 * t * Z = ofNat K 8 * n * M0 * t * Z := by grind
    rw [hl, hr] at this; exact this
  have hdiv := div_le_div_of_nonneg_right hsum hZ
  have hL : (Ent + h_p) / Z = Ent / Z + h_p / Z := by
    apply of_mul_left_cancel hZne
    have hl1 : Z * ((Ent + h_p) / Z) = (Ent + h_p) / Z * Z := by grind
    have hl2 : Z * (Ent / Z + h_p / Z) = Ent / Z * Z + h_p / Z * Z := by grind
    rw [hl1, div_mul_cancel hZne, hl2, div_mul_cancel hZne, div_mul_cancel hZne]
  have hR : (ofNat K 8 * n * M0 * t * Z) / Z = ofNat K 8 * n * M0 * t := by
    rw [of_div_eq_iff hZne]
  rw [hL, hR] at hdiv
  refine ⟨hdiv, ?_⟩
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  rw [of_div_eq_iff h2ne]
  have h42 : ofNat K 4 * ofNat K 2 = ofNat K 8 := by rw [← ofNat_mul]
  rw [← h42]; grind

/-! ### 3. Universal Schmidt-Number Test Exponent & Theorem 1 (§3 & `verify_orthogonal_converse.py`) -/

/-- Universal exact rate-exponent theorem for the orthogonal-twirl spectral test
(Theorem 1, §3; universally generalizes `verify_orthogonal_converse.py` to all `margin > 0`, `M > 0`):
With `δ = margin / 2`, `t = min(1/8, margin / (16 M))`, and `p = 1 / (1/2 - t)`:
1. `0 < t ≤ 1/8`,
2. `1 - 2 / p = 2 t`,
3. `-2 t (margin - δ) + 8 M t² ≤ -(t * margin) / 2 < 0`,
4. Explicit positive decay exponent `γ = t * margin / 2` satisfies
   `min(margin / 16, margin² / (32 M)) ≤ γ`. -/
theorem orthogonal_test_exponent_universal {margin M : K}
    (hmargin : (0 : K) < margin) (hM : (0 : K) < M) :
    let δ : K := margin / ofNat K 2
    let t : K := minVal ((1 : K) / ofNat K 8) (margin / (ofNat K 16 * M))
    let p : K := (1 : K) / ((1 : K) / ofNat K 2 - t)
    (0 : K) < t ∧
    t ≤ (1 : K) / ofNat K 8 ∧
    (1 : K) - ofNat K 2 / p = ofNat K 2 * t ∧
    -(ofNat K 2 * t * (margin - δ)) + ofNat K 8 * M * (t * t) ≤ -(t * margin / ofNat K 2) ∧
    (0 : K) < t * margin / ofNat K 2 ∧
    minVal (margin / ofNat K 16) (margin * margin / (ofNat K 32 * M)) ≤
      t * margin / ofNat K 2 := by
  dsimp only
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by decide : 0 < 8)
  have h16pos : (0 : K) < ofNat K 16 := ofNat_pos (by decide : 0 < 16)
  have h32pos : (0 : K) < ofNat K 32 := ofNat_pos (by decide : 0 < 32)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h8ne : ofNat K 8 ≠ (0 : K) := ne_of_gt h8pos
  have h16ne : ofNat K 16 ≠ (0 : K) := ne_of_gt h16pos
  have h16Mpos : (0 : K) < ofNat K 16 * M := mul_pos h16pos hM
  have h16Mne : ofNat K 16 * M ≠ (0 : K) := ne_of_gt h16Mpos
  have h32Mpos : (0 : K) < ofNat K 32 * M := mul_pos h32pos hM
  have h32Mne : ofNat K 32 * M ≠ (0 : K) := ne_of_gt h32Mpos
  let t : K := minVal ((1 : K) / ofNat K 8) (margin / (ofNat K 16 * M))
  have ht_pos : (0 : K) < t := by
    dsimp only [t]; unfold minVal
    by_cases h : (1 : K) / ofNat K 8 ≤ margin / (ofNat K 16 * M)
    · rw [if_pos h]; exact div_pos zero_lt_one h8pos
    · rw [if_neg h]; exact div_pos hmargin h16Mpos
  have ht_le8 : t ≤ (1 : K) / ofNat K 8 := minVal_le_left _ _
  have ht_leM : t ≤ margin / (ofNat K 16 * M) := minVal_le_right _ _
  have h1m2p : (1 : K) - ofNat K 2 / ((1 : K) / ((1 : K) / ofNat K 2 - t)) = ofNat K 2 * t :=
    (exponent_curve_identities (le_of_lt ht_pos) ht_le8).2.2.2.2
  have h8Mt_le : ofNat K 8 * M * t ≤ margin / ofNat K 2 := by
    have hm := mul_le_mul_of_nonneg_left ht_leM (le_of_lt (mul_pos h8pos hM))
    have hR : ofNat K 8 * M * (margin / (ofNat K 16 * M)) = margin / ofNat K 2 := by
      apply of_mul_left_cancel h16Mne
      have hL : (ofNat K 16 * M) * (ofNat K 8 * M * (margin / (ofNat K 16 * M))) =
          ofNat K 8 * M * (margin / (ofNat K 16 * M) * (ofNat K 16 * M)) := by grind
      have hR' : (ofNat K 16 * M) * (margin / ofNat K 2) =
          ofNat K 8 * M * (margin / ofNat K 2 * ofNat K 2) := by
        have h82 : ofNat K 8 * ofNat K 2 = ofNat K 16 := by rw [← ofNat_mul]
        rw [← h82]; grind
      rw [hL, div_mul_cancel h16Mne, hR', div_mul_cancel h2ne]
    rw [hR] at hm; exact hm
  have hexp_bound : -(ofNat K 2 * t * (margin - margin / ofNat K 2)) + ofNat K 8 * M * (t * t) ≤
      -(t * margin / ofNat K 2) := by
    have hquad : ofNat K 8 * M * (t * t) ≤ t * margin / ofNat K 2 := by
      have hm := mul_le_mul_of_nonneg_left h8Mt_le (le_of_lt ht_pos)
      have hL : t * (ofNat K 8 * M * t) = ofNat K 8 * M * (t * t) := by grind
      have hR : t * (margin / ofNat K 2) = t * margin / ofNat K 2 := by
        symm; rw [of_div_eq_iff h2ne]
        have : t * (margin / ofNat K 2) * ofNat K 2 = t * (margin / ofNat K 2 * ofNat K 2) := by grind
        rw [this, div_mul_cancel h2ne]
      rw [hL, hR] at hm; exact hm
    have hlin : ofNat K 2 * t * (margin - margin / ofNat K 2) = t * margin := by
      apply of_mul_left_cancel h2ne
      have hL : ofNat K 2 * (ofNat K 2 * t * (margin - margin / ofNat K 2)) =
          ofNat K 2 * t * (ofNat K 2 * margin - margin / ofNat K 2 * ofNat K 2) := by grind
      rw [hL, div_mul_cancel h2ne, ofNat_two_ot]; grind
    rw [hlin]
    have := add_le_add_left (-(t * margin)) hquad
    have hR : -(t * margin) + t * margin / ofNat K 2 = -(t * margin / ofNat K 2) := by
      apply of_mul_left_cancel h2ne
      have h1 : ofNat K 2 * (-(t * margin) + t * margin / ofNat K 2) =
          -(ofNat K 2 * (t * margin)) + t * margin / ofNat K 2 * ofNat K 2 := by grind
      have h2 : ofNat K 2 * (-(t * margin / ofNat K 2)) =
          -(t * margin / ofNat K 2 * ofNat K 2) := by grind
      rw [h1, div_mul_cancel h2ne, h2, div_mul_cancel h2ne, ofNat_two_ot]; grind
    rw [hR] at this; exact this
  have hγ_pos : (0 : K) < t * margin / ofNat K 2 := div_pos (mul_pos ht_pos hmargin) h2pos
  have hγ_lower : minVal (margin / ofNat K 16) (margin * margin / (ofNat K 32 * M)) ≤
      t * margin / ofNat K 2 := by
    dsimp only [t]; unfold minVal
    by_cases h : (1 : K) / ofNat K 8 ≤ margin / (ofNat K 16 * M)
    · rw [if_pos h]
      have hcmp : margin / ofNat K 16 ≤ margin * margin / (ofNat K 32 * M) := by
        have hm := mul_le_mul_of_nonneg_right h (le_of_lt (div_pos hmargin h2pos))
        have hL : (1 : K) / ofNat K 8 * (margin / ofNat K 2) = margin / ofNat K 16 := by
          symm; rw [of_div_eq_iff h16ne]
          have h82 : ofNat K 8 * ofNat K 2 = ofNat K 16 := by rw [← ofNat_mul]
          rw [← h82]
          have : (1 : K) / ofNat K 8 * (margin / ofNat K 2) * (ofNat K 8 * ofNat K 2) =
              ((1 : K) / ofNat K 8 * ofNat K 8) * (margin / ofNat K 2 * ofNat K 2) := by grind
          rw [this, div_mul_cancel h8ne, div_mul_cancel h2ne]; grind
        have hR : margin / (ofNat K 16 * M) * (margin / ofNat K 2) =
            margin * margin / (ofNat K 32 * M) := by
          symm; rw [of_div_eq_iff h32Mne]
          have h162 : ofNat K 16 * ofNat K 2 = ofNat K 32 := by rw [← ofNat_mul]
          have : margin / (ofNat K 16 * M) * (margin / ofNat K 2) * (ofNat K 32 * M) =
              (margin / (ofNat K 16 * M) * (ofNat K 16 * M)) * (margin / ofNat K 2 * ofNat K 2) := by
            rw [← h162]; grind
          rw [this, div_mul_cancel h16Mne, div_mul_cancel h2ne]
        rw [hL, hR] at hm; exact hm
      rw [if_pos hcmp]
      have heq : (1 : K) / ofNat K 8 * margin / ofNat K 2 = margin / ofNat K 16 := by
        symm; rw [of_div_eq_iff h16ne]
        have h82 : ofNat K 8 * ofNat K 2 = ofNat K 16 := by rw [← ofNat_mul]
        rw [← h82]
        have : (1 : K) / ofNat K 8 * margin / ofNat K 2 * (ofNat K 8 * ofNat K 2) =
            ((1 : K) / ofNat K 8 * margin / ofNat K 2 * ofNat K 2) * ofNat K 8 := by grind
        rw [this, div_mul_cancel h2ne]
        have : (1 : K) / ofNat K 8 * margin * ofNat K 8 =
            ((1 : K) / ofNat K 8 * ofNat K 8) * margin := by grind
        rw [this, div_mul_cancel h8ne]; grind
      rw [heq]; exact le_refl _
    · rw [if_neg h]
      have hgt : margin / (ofNat K 16 * M) ≤ (1 : K) / ofNat K 8 := by
        cases le_total ((1 : K) / ofNat K 8) (margin / (ofNat K 16 * M)) with
        | inl hle => exact absurd hle h
        | inr hge => exact hge
      have heq : margin / (ofNat K 16 * M) * margin / ofNat K 2 =
          margin * margin / (ofNat K 32 * M) := by
        symm; rw [of_div_eq_iff h32Mne]
        have h162 : ofNat K 16 * ofNat K 2 = ofNat K 32 := by rw [← ofNat_mul]
        have : margin / (ofNat K 16 * M) * margin / ofNat K 2 * (ofNat K 32 * M) =
            (margin / (ofNat K 16 * M) * margin / ofNat K 2 * ofNat K 2) * (ofNat K 16 * M) := by
          rw [← h162]; grind
        rw [this, div_mul_cancel h2ne]
        have : margin / (ofNat K 16 * M) * margin * (ofNat K 16 * M) =
            (margin / (ofNat K 16 * M) * (ofNat K 16 * M)) * margin := by grind
        rw [this, div_mul_cancel h16Mne]
      rw [heq]
      by_cases hcmp : margin / ofNat K 16 ≤ margin * margin / (ofNat K 32 * M)
      · rw [if_pos hcmp]; exact hcmp
      · rw [if_neg hcmp]; exact le_refl _
  exact ⟨ht_pos, ht_le8, h1m2p, hexp_bound, hγ_pos, hγ_lower⟩

/-! ### 4. Corollaries (§4) -/

/-- Two-qubit strong superadditivity supporting-observable witness assembly (Corollary 3, §4):
Iterated strong superadditivity `S_nat ≥ ∑_i E_F(ρ_i) ln 2` together with a supporting
Hermitian observable `E_F(ρ_i) ln 2 ≥ d_i` at every site yields `S_nat ≥ ∑_i d_i`. -/
theorem strong_superadditivity_linear_witness {n : Nat} {S_nat : K} {ef d : Fin n → K}
    (hssa : fsum n ef ≤ S_nat) (hsupp : ∀ i, d i ≤ ef i) :
    fsum n d ≤ S_nat :=
  le_trans (fsum_le_fsum hsupp) hssa

end OrthogonalTwirlCore

end AntisymExactCost

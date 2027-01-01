import Mathlib
import TwoSidedResolventWitness
import SingleBitCoherenceCore
import SingleBitCoherenceThm1

/-!
# Positive Bell-Weight Transfer and Robust Local-Symmetry Gaps at Rank Five

Unconditional Lean 4 + Mathlib formalization of
`papers/isotropic-zero-error-schmidt/rank-five-positive-symmetry-transfer/paper.tex`
(aligned with `main` commit `72911248`).

Module 1 (`PositiveSymmetryTransferCore`):
- Section 1: Positive Bell-weight transfer Eqs. (1)–(3) (`eq1_positive_bell_transfer`,
  `eq1_right_support_invariance`, `eq3_ensemble_transfer_lower_bound`), plus Bernstein
  strict monotonicity (`H_wt_strictMono_of_bernstein_desc`).
- Section 2: Four-active positive weight transfer (`b_wt_w4_le`), exact rational threshold
  table (`section2_four_active_rational_table`), and Corollary 1
  (`cor1_four_active_support_and_coherence`).

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence

noncomputable section

namespace IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

/-! ## Section 0: Definitions -/

/-- Projector Bell weight probability `q_k(P) = A_k(P) / 80`. -/
def q_bell (k : ℕ) (P : M4) : ℝ := A_sec k P / 80

/-- Weighted pure-seed Bell sum `a_w(X) = ∑_{k=0}^4 p_k(X) / w_k`. -/
def a_wt (w : Fin 5 → ℝ) (X : M4) : ℝ := ∑ k : Fin 5, p_bell k.val X / w k

/-- Weighted projector Bell sum `b_w(P) = ∑_{k=0}^4 w_k q_k(P)`. -/
def b_wt (w : Fin 5 → ℝ) (P : M4) : ℝ := ∑ k : Fin 5, w k * q_bell k.val P

/-- Four-copy isotropic Bell-weight probability `p_k(F) = C(4, k) F^{4-k} (1 - F)^k`. -/
def p_iso (F : ℝ) (k : Fin 5) : ℝ :=
  (Nat.choose 4 k.val : ℝ) * F ^ (4 - k.val) * (1 - F) ^ k.val

/-- Eq. (2): Witness functional `H_w(F) = 16 F^4 / 5 - ∑_{k=0}^4 p_k(F) / w_k`. -/
def H_wt (w : Fin 5 → ℝ) (F : ℝ) : ℝ :=
  16 * F ^ 4 / 5 - ∑ k : Fin 5, p_iso F k / w k

/-- Rational lower/upper brackets for `f = 5^{1/4} / 2`. -/
def f_lo_pst : ℝ := 7476743906 / 10 ^ 10
def f_hi_pst : ℝ := 7476743907 / 10 ^ 10

/-- Section 2 positive weight vector `80000 w = (79989, 81349, 79109, 76869, 56709)`. -/
def w4_vec : Fin 5 → ℝ :=
  ![79989 / 80000, 81349 / 80000, 79109 / 80000, 76869 / 80000, 56709 / 80000]

/-! ## Section 1: Positive Bell-Weight Transfer (Eqs. (1)–(3)) -/

private lemma pauli1_mul_complete (x y x' y' : Bool) :
    ∑ a : Fin 4, pauli1 a x y * pauli1 a x' y' =
      if x = y' ∧ y = x' then (2 : ℂ) else 0 := by
  rw [Fin.sum_univ_four]
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp [pauli1, Complex.I_mul_I] <;> norm_num

private lemma pauli4_mul_complete (x y x' y' : Q4) :
    ∑ w : W4, pauli4 w x y * pauli4 w x' y' =
      if x = y' ∧ y = x' then (16 : ℂ) else 0 := by
  have hprod : ∑ w : W4, pauli4 w x y * pauli4 w x' y' =
      ∏ k : Fin 4, ∑ a : Fin 4, pauli1 a (x k) (y k) * pauli1 a (x' k) (y' k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold pauli4; rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [pauli1_mul_complete]
  by_cases h : x = y' ∧ y = x'
  · rcases h with ⟨rfl, rfl⟩
    simp; norm_num
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin 4, ¬ (x k = y' k ∧ y k = x' k) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauli4_trace_mul_identity (A B : M4) :
    ∑ w : W4, (pauli4 w * A).trace * (pauli4 w * B).trace = 16 * (A * B).trace := by
  have hexp : ∀ w : W4, (pauli4 w * A).trace * (pauli4 w * B).trace =
      ∑ x : Q4, ∑ y : Q4, ∑ x' : Q4, ∑ y' : Q4,
        (pauli4 w x y * pauli4 w x' y') * (A y x * B y' x') := by
    intro w
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Q4,
      ∑ w : W4, ∑ y : Q4, ∑ x' : Q4, ∑ y' : Q4,
        (pauli4 w x y * pauli4 w x' y') * (A y x * B y' x') =
      16 * ∑ y : Q4, A y x * B x y := by
    intro x
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ x' : Q4,
        ∑ w : W4, ∑ y' : Q4, (pauli4 w x y * pauli4 w x' y') * (A y x * B y' x') =
        if y = x' then 16 * (A y x * B x y) else 0 := by
      intro x'
      rw [Finset.sum_comm]
      have h3 : ∀ y' : Q4,
          ∑ w : W4, (pauli4 w x y * pauli4 w x' y') * (A y x * B y' x') =
          if x = y' ∧ y = x' then 16 * (A y x * B y' x') else 0 := by
        intro y'
        rw [← Finset.sum_mul, pauli4_mul_complete]
        split_ifs <;> ring
      simp_rw [h3]
      by_cases hyx : y = x'
      · subst hyx
        simp only [and_true, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y' _ hy'x; simp [Ne.symm hy'x]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · simp [hyx]
    simp_rw [h2]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x' _ hx'y; simp [Ne.symm hx'y]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

private def wtFin (w : W4) : Fin 5 :=
  ⟨pauliWeight w, by
    unfold pauliWeight
    exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

private lemma sum_W4_by_weight (f : Fin 5 → W4 → ℝ) :
    ∑ w : W4, f (wtFin w) w =
      ∑ k : Fin 5, ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k.val), f k w := by
  have hpart : (Finset.univ : Finset W4) =
      (Finset.univ : Finset (Fin 5)).biUnion
        (fun k => Finset.univ.filter (fun w : W4 => pauliWeight w = k.val)) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨wtFin w, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hkeq : wtFin w = k := Fin.ext hw
    rw [hkeq]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro w ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (Fin.ext (ha.symm.trans hb))

/-- **Eq. (1) (Positive Bell-weight transfer inequality)**:
For any matrices `X, P : M4` with `P * X = X` and any positive weight tuple `w : Fin 5 → ℝ`,
`|Tr X|² / 5 ≤ a_w(X) b_w(P)`. -/
theorem eq1_positive_bell_transfer (X P : M4) (hPX : P * X = X)
    (w : Fin 5 → ℝ) (hw : ∀ k : Fin 5, 0 < w k) :
    ‖X.trace‖ ^ 2 / 5 ≤ a_wt w X * b_wt w P := by
  have htr : 16 * ‖X.trace‖ ≤
      ∑ u : W4, (Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖) *
        (‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u))) := by
    calc 16 * ‖X.trace‖
        = ‖(16 : ℂ) * (P * X).trace‖ := by
            rw [hPX, norm_mul, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num]
      _ = ‖∑ u : W4, (pauli4 u * P).trace * (pauli4 u * X).trace‖ := by
            rw [← pauli4_trace_mul_identity P X]
      _ ≤ ∑ u : W4, ‖(pauli4 u * P).trace * (pauli4 u * X).trace‖ := norm_sum_le _ _
      _ = ∑ u : W4, (Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖) *
            (‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hsne : Real.sqrt (w (wtFin u)) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (hw (wtFin u)))
            rw [norm_mul]; field_simp [hsne]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W4)
    (fun u => Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖)
    (fun u => ‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u)))
  have hsq : (16 * ‖X.trace‖) ^ 2 ≤
      (∑ u : W4, (Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖) ^ 2) *
      (∑ u : W4, (‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u))) ^ 2) :=
    le_trans (pow_le_pow_left₀ (by positivity) htr 2) hcs
  have hPsum : ∑ u : W4, (Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖) ^ 2 =
      80 * b_wt w P := by
    have h1 : ∑ u : W4, (Real.sqrt (w (wtFin u)) * ‖(pauli4 u * P).trace‖) ^ 2 =
        ∑ u : W4, w (wtFin u) * ‖(pauli4 u * P).trace‖ ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hw (wtFin u)))]
    rw [h1, sum_W4_by_weight (fun k u => w k * ‖(pauli4 u * P).trace‖ ^ 2)]
    unfold b_wt q_bell A_sec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]; ring
  have hXsum : ∑ u : W4, (‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u))) ^ 2 =
      16 * a_wt w X := by
    have h1 : ∑ u : W4, (‖(pauli4 u * X).trace‖ / Real.sqrt (w (wtFin u))) ^ 2 =
        ∑ u : W4, ‖(pauli4 u * X).trace‖ ^ 2 / w (wtFin u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (hw (wtFin u)))]
    rw [h1, sum_W4_by_weight (fun k u => ‖(pauli4 u * X).trace‖ ^ 2 / w k)]
    unfold a_wt p_bell A_sec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]; ring
  rw [hPsum, hXsum] at hsq
  linarith

private lemma pauli1_hermitian (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  simp only [Matrix.conjTranspose_apply]
  fin_cases a <;> cases i <;> cases j <;> simp [pauli1]

private lemma pauli4_hermitian (w : W4) : (pauli4 w)ᴴ = pauli4 w := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauli4, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (pauli1_hermitian (w k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

/-- **Right-support invariance (Section 1)**:
Replacing `X` by `Xᴴ` preserves all Pauli weight probabilities `p_k(X)` and `|Tr X|`, so a right
support projector (`P * Xᴴ = Xᴴ`) obeys the exact same transfer inequality Eq. (1). -/
theorem eq1_right_support_invariance (X P : M4) (w : Fin 5 → ℝ) :
    (∀ k : ℕ, p_bell k Xᴴ = p_bell k X) ∧
    a_wt w Xᴴ = a_wt w X ∧
    ‖Xᴴ.trace‖ = ‖X.trace‖ ∧
    ((∀ k : Fin 5, 0 < w k) → P * Xᴴ = Xᴴ → ‖X.trace‖ ^ 2 / 5 ≤ a_wt w X * b_wt w P) := by
  have hp : ∀ k : ℕ, p_bell k Xᴴ = p_bell k X := by
    intro k
    unfold p_bell A_sec
    apply congrArg (· / 16)
    refine Finset.sum_congr rfl fun u _ => ?_
    have htr : (pauli4 u * Xᴴ).trace = star (pauli4 u * X).trace := by
      have h1 : (pauli4 u * Xᴴ)ᴴ = X * pauli4 u := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauli4_hermitian]
      have h2 : (pauli4 u * Xᴴ).trace = star ((pauli4 u * Xᴴ)ᴴ).trace := by
        rw [Matrix.trace_conjTranspose, star_star]
      rw [h2, h1, Matrix.trace_mul_comm]
    rw [htr, Complex.star_def, Complex.norm_conj]
  have ha : a_wt w Xᴴ = a_wt w X := by
    unfold a_wt; exact Finset.sum_congr rfl fun k _ => by rw [hp k.val]
  have htr_norm : ‖Xᴴ.trace‖ = ‖X.trace‖ := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.norm_conj]
  refine ⟨hp, ha, htr_norm, ?_⟩
  intro hw hPXH
  have h := eq1_positive_bell_transfer Xᴴ P hPXH w hw
  rw [htr_norm, ha] at h
  exact h

private lemma sum_p_bell_eq_hsNormSq (X : M4) :
    ∑ k : Fin 5, p_bell k.val X = hsNormSq X := by
  have h := (pauli4_orthonormal_and_parseval X).2.2.1
  have hfin : ∑ k : Fin 5, A_sec k.val X = ∑ k ∈ Finset.range 5, A_sec k X :=
    Fin.sum_univ_eq_sum_range (fun k => A_sec k X) 5
  unfold p_bell
  rw [← Finset.sum_div, hfin, h]; ring

/-- **Eq. (3) (Ensemble transfer lower bound)**:
For any finite ensemble `(μ_i, X_i, P_i)` matching the four-copy isotropic Bell-weight
expectations `p_k(F)` and trace mean `16 F^4 / 5`, with each `P_i` supporting `X_i` on the left
or right and satisfying `b_w(P_i) ≤ 1 + ℓ D_i` (`D_i ≥ 0, ℓ > 0`), we have
`w_min * H_w(F) / ℓ ≤ ∑_i μ_i D_i`. -/
theorem eq3_ensemble_transfer_lower_bound {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (X P : ι → M4) (F : ℝ)
    (w : Fin 5 → ℝ) (w_min ℓ : ℝ) (D : ι → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hX1 : ∀ i, hsNormSq (X i) = 1)
    (hsupp : ∀ i, P i * X i = X i ∨ P i * (X i)ᴴ = (X i)ᴴ)
    (hmean_tr : ∑ i : ι, μ i * (‖(X i).trace‖ ^ 2 / 5) = 16 * F ^ 4 / 5)
    (hmean_p : ∀ k : Fin 5, ∑ i : ι, μ i * p_bell k.val (X i) = p_iso F k)
    (hw_min_pos : 0 < w_min) (hw_ge : ∀ k : Fin 5, w_min ≤ w k)
    (hℓ_pos : 0 < ℓ) (hD_nn : ∀ i, 0 ≤ D i)
    (hb_le : ∀ i, b_wt w (P i) ≤ 1 + ℓ * D i) :
    w_min * H_wt w F / ℓ ≤ ∑ i : ι, μ i * D i := by
  have hw_pos : ∀ k : Fin 5, 0 < w k := fun k => lt_of_lt_of_le hw_min_pos (hw_ge k)
  have ha_le : ∀ i : ι, a_wt w (X i) ≤ 1 / w_min := by
    intro i
    have hsum1 : ∑ k : Fin 5, p_bell k.val (X i) = 1 := by
      rw [sum_p_bell_eq_hsNormSq, hX1 i]
    calc a_wt w (X i)
        = ∑ k : Fin 5, p_bell k.val (X i) / w k := rfl
      _ ≤ ∑ k : Fin 5, p_bell k.val (X i) / w_min := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hp_nn : 0 ≤ p_bell k.val (X i) := by
            unfold p_bell A_sec
            exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
          exact div_le_div_of_nonneg_left hp_nn hw_min_pos (hw_ge k)
      _ = (∑ k : Fin 5, p_bell k.val (X i)) / w_min := (Finset.sum_div _ _ _).symm
      _ = 1 / w_min := by rw [hsum1]
  have ha_nn : ∀ i : ι, 0 ≤ a_wt w (X i) := fun i =>
    Finset.sum_nonneg fun k _ => div_nonneg
      (by unfold p_bell A_sec; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      (le_of_lt (hw_pos k))
  have hpoint : ∀ i : ι, ‖(X i).trace‖ ^ 2 / 5 ≤ a_wt w (X i) + (ℓ / w_min) * D i := by
    intro i
    have h1 : ‖(X i).trace‖ ^ 2 / 5 ≤ a_wt w (X i) * b_wt w (P i) := by
      rcases hsupp i with hL | hR
      · exact eq1_positive_bell_transfer (X i) (P i) hL w hw_pos
      · exact (eq1_right_support_invariance (X i) (P i) w).2.2.2 hw_pos hR
    have h2 : a_wt w (X i) * b_wt w (P i) ≤ a_wt w (X i) * (1 + ℓ * D i) :=
      mul_le_mul_of_nonneg_left (hb_le i) (ha_nn i)
    have h3 : a_wt w (X i) * (ℓ * D i) ≤ (1 / w_min) * (ℓ * D i) :=
      mul_le_mul_of_nonneg_right (ha_le i) (mul_nonneg (le_of_lt hℓ_pos) (hD_nn i))
    have h4 : (1 / w_min) * (ℓ * D i) = (ℓ / w_min) * D i := by ring
    linarith
  have havg_a : ∑ i : ι, μ i * a_wt w (X i) = ∑ k : Fin 5, p_iso F k / w k := by
    unfold a_wt
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmean_p k, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_le : 16 * F ^ 4 / 5 ≤
      (∑ k : Fin 5, p_iso F k / w k) + (ℓ / w_min) * ∑ i : ι, μ i * D i := by
    calc 16 * F ^ 4 / 5
        = ∑ i : ι, μ i * (‖(X i).trace‖ ^ 2 / 5) := hmean_tr.symm
      _ ≤ ∑ i : ι, μ i * (a_wt w (X i) + (ℓ / w_min) * D i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hμ_nn i)
      _ = (∑ i : ι, μ i * a_wt w (X i)) + (ℓ / w_min) * ∑ i : ι, μ i * D i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [havg_a]
  have hH_le : H_wt w F ≤ (ℓ / w_min) * ∑ i : ι, μ i * D i := by
    unfold H_wt; linarith
  rw [div_le_iff₀ hℓ_pos]
  have hmul := mul_le_mul_of_nonneg_left hH_le (le_of_lt hw_min_pos)
  have hsimp : w_min * ((ℓ / w_min) * ∑ i : ι, μ i * D i) = (∑ i : ι, μ i * D i) * ℓ := by
    have hne : w_min ≠ 0 := ne_of_gt hw_min_pos
    field_simp [hne]
  linarith

/-- **Bernstein strict monotonicity of `H_w` on `[0, 1]`**:
If `d_0 = 16/5 - 1/w_0` and `d_k = -1/w_k` (`k > 0`) satisfy `d_k > d_{k+1}` for `k = 0,1,2,3`,
then `H_w'(F) > 0` on `(0, 1)` and `H_w` is strictly increasing on `[0, 1]`. -/
theorem H_wt_strictMono_of_bernstein_desc (w : Fin 5 → ℝ)
    (hd01 : 16 / 5 - 1 / w 0 > -1 / w 1)
    (hd12 : -1 / w 1 > -1 / w 2)
    (hd23 : -1 / w 2 > -1 / w 3)
    (hd34 : -1 / w 3 > -1 / w 4) :
    StrictMonoOn (H_wt w) (Set.Icc 0 1) := by
  let d0 : ℝ := 16 / 5 - 1 / w 0
  let d1 : ℝ := -1 / w 1
  let d2 : ℝ := -1 / w 2
  let d3 : ℝ := -1 / w 3
  let d4 : ℝ := -1 / w 4
  have hEq : H_wt w = fun F : ℝ =>
      d0 * F ^ 4 + 4 * d1 * F ^ 3 * (1 - F) + 6 * d2 * F ^ 2 * (1 - F) ^ 2 +
      4 * d3 * F * (1 - F) ^ 3 + d4 * (1 - F) ^ 4 := by
    funext F
    unfold H_wt p_iso
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose, d0, d1, d2, d3, d4]
    norm_num
    ring
  have hderiv : ∀ F : ℝ, HasDerivAt (H_wt w)
      (4 * ((d0 - d1) * F ^ 3 + 3 * (d1 - d2) * F ^ 2 * (1 - F) +
        3 * (d2 - d3) * F * (1 - F) ^ 2 + (d3 - d4) * (1 - F) ^ 3)) F := by
    intro F
    rw [hEq]
    have hF : HasDerivAt (fun x : ℝ => x) 1 F := hasDerivAt_id F
    have h1F : HasDerivAt (fun x : ℝ => 1 - x) (-1) F := by
      have h := (hasDerivAt_const F (1 : ℝ)).sub hF
      simpa [Pi.sub_def] using h
    have ht0 : HasDerivAt (fun x : ℝ => d0 * x ^ 4) (d0 * (4 * F ^ 3 * 1)) F :=
      (hF.pow 4).const_mul d0
    have ht1 : HasDerivAt (fun x : ℝ => 4 * d1 * x ^ 3 * (1 - x))
        ((4 * d1 * (3 * F ^ 2 * 1)) * (1 - F) + (4 * d1 * F ^ 3) * (-1)) F :=
      ((hF.pow 3).const_mul (4 * d1)).mul h1F
    have ht2 : HasDerivAt (fun x : ℝ => 6 * d2 * x ^ 2 * (1 - x) ^ 2)
        ((6 * d2 * (2 * F ^ 1 * 1)) * (1 - F) ^ 2 + (6 * d2 * F ^ 2) * (2 * (1 - F) ^ 1 * (-1))) F :=
      ((hF.pow 2).const_mul (6 * d2)).mul (h1F.pow 2)
    have ht3 : HasDerivAt (fun x : ℝ => 4 * d3 * x * (1 - x) ^ 3)
        ((4 * d3 * 1) * (1 - F) ^ 3 + (4 * d3 * F) * (3 * (1 - F) ^ 2 * (-1))) F :=
      (hF.const_mul (4 * d3)).mul (h1F.pow 3)
    have ht4 : HasDerivAt (fun x : ℝ => d4 * (1 - x) ^ 4)
        (d4 * (4 * (1 - F) ^ 3 * (-1))) F :=
      (h1F.pow 4).const_mul d4
    convert (((ht0.add ht1).add ht2).add ht3).add ht4 using 1
    ring
  have hcont : ContinuousOn (H_wt w) (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun F => (hderiv F).continuousAt).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont ?_
  intro F hF
  rw [interior_Icc] at hF
  rw [(hderiv F).deriv]
  have hF0 : 0 < F := hF.1
  have h1F0 : 0 < 1 - F := by linarith [hF.2]
  have h01 : 0 < d0 - d1 := by dsimp [d0, d1]; linarith
  have h12 : 0 < d1 - d2 := by dsimp [d1, d2]; linarith
  have h23 : 0 < d2 - d3 := by dsimp [d2, d3]; linarith
  have h34 : 0 < d3 - d4 := by dsimp [d3, d4]; linarith
  positivity

/-! ## Section 2: Four Active Factors & Arbitrary Single-Bit Coherence -/

lemma rank5_proj_A_sec_zero_and_sum (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    A_sec 0 P = 25 ∧ ∑ k : Fin 5, A_sec k.val P = 80 := by
  have h0 : A_sec 0 P = 25 := by
    unfold A_sec
    have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw0
        funext k
        by_contra hne
        have hpos : 0 < pauliWeight w := Finset.card_pos.mpr ⟨k, by simp [hne]⟩
        omega
      · rintro rfl; decide
    rw [hfilt, Finset.sum_singleton]
    have hI : pauli4 (fun _ => 0) = 1 := by
      ext x y
      unfold pauli4
      by_cases hxy : x = y
      · subst hxy
        simp [pauli1]
      · simp only [Matrix.one_apply, hxy, ↓reduceIte]
        have hex : ∃ k : Fin 4, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by cases hx : x k <;> cases hy : y k <;> simp_all [pauli1])
    rw [hI, one_mul, hP5]; norm_num
  have hhs : hsNormSq P = 5 := by
    have h1 : (hsNormSq P : ℂ) = (Pᴴ * P).trace := by
      unfold hsNormSq
      rw [Complex.ofReal_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hPH, hP2, hP5] at h1
    exact_mod_cast h1
  have hsum : ∑ k : Fin 5, A_sec k.val P = 80 := by
    have h := (pauli4_orthonormal_and_parseval P).2.2.1
    rw [hhs] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => A_sec k P) 5, h]; norm_num
  exact ⟨h0, hsum⟩

/-- **Section 2 positive-weight projector bound**:
For every rank-5 orthogonal projector `P` in any product basis,
`b_{w4}(P) ≤ 1 + (7/250) E₁(P)`. -/
theorem b_wt_w4_le (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    b_wt w4_vec P ≤ 1 + (7 / 250 : ℝ) * E_ham 1 P := by
  have ⟨hA0, hAsum⟩ := rank5_proj_A_sec_zero_and_sum P hPH hP2 hP5
  have hthm1 := (thm1_single_bit_coherence_bound P hPH hP2 hP5).2.2.2.2.1
  have hR0 := Rem_sbc_nonneg P
  have hpsi : A_sec 1 P - A_sec 3 P - 10 * A_sec 4 P ≤ 22 + 80 * E_ham 1 P := by
    unfold Psi_sbc at hthm1; linarith
  rw [Fin.sum_univ_five] at hAsum
  change A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80 at hAsum
  unfold b_wt q_bell w4_vec
  rw [Fin.sum_univ_five]
  change (79989 / 80000 : ℝ) * (A_sec 0 P / 80) + (81349 / 80000) * (A_sec 1 P / 80) +
    (79109 / 80000) * (A_sec 2 P / 80) + (76869 / 80000) * (A_sec 3 P / 80) +
    (56709 / 80000) * (A_sec 4 P / 80) ≤ 1 + (7 / 250 : ℝ) * E_ham 1 P
  linarith

/-- **Section 2 exact rational threshold table**:
Strict monotonicity of `H_{w4}` on `[0, 1]` and all five rational lower bounds on
`w_min * H_{w4}(f_l - ε) / (7/250)` at `ε ∈ {0, 5e-5, 1e-4, 1.5e-4, 1.7e-4}`. -/
theorem section2_four_active_rational_table :
    StrictMonoOn (H_wt w4_vec) (Set.Icc 0 1) ∧
    (2342 : ℝ) / 10 ^ 5 < (56709 / 80000 : ℝ) * H_wt w4_vec f_lo_pst / (7 / 250) ∧
    (1658 : ℝ) / 10 ^ 5 < (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 5 / 10 ^ 5) / (7 / 250) ∧
    (973 : ℝ) / 10 ^ 5 < (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 1 / 10 ^ 4) / (7 / 250) ∧
    (289 : ℝ) / 10 ^ 5 < (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 15 / 10 ^ 5) / (7 / 250) ∧
    (154 : ℝ) / 10 ^ 6 < (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 17 / 10 ^ 5) / (7 / 250) := by
  have hmono : StrictMonoOn (H_wt w4_vec) (Set.Icc 0 1) := by
    apply H_wt_strictMono_of_bernstein_desc w4_vec <;>
      · unfold w4_vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        norm_num
  refine ⟨hmono, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold H_wt p_iso w4_vec f_lo_pst
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num

/-- **Corollary 1 (Four-active support gap and robust coherence lower bounds)**:
For any finite rank-5 ensemble preparing `ρ(F)^{⊗4}` (`0 ≤ F ≤ 1`):
1. If `E₁(P_i) = 0` for all `i` (including every four-active product-unitary symmetry), then
   `F < f - 1.7 · 10⁻⁴`.
2. If `F ≥ f - 10⁻⁴`, then `∑_i μ_i E₁(P_i) > 0.00973`.
3. Under `F ≥ f - 10⁻⁴`, for any componentwise four-active product unitaries `U_i` with local
   eigengaps `≥ δ_i > 0`, `∑_i μ_i (‖[U_i, P_i]‖_F² / δ_i²) > 0.01946`. -/
theorem cor1_four_active_support_and_coherence {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (X P : ι → M4) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hX1 : ∀ i, hsNormSq (X i) = 1)
    (hPH : ∀ i, (P i)ᴴ = P i) (hP2 : ∀ i, P i * P i = P i) (hP5 : ∀ i, (P i).trace = 5)
    (hsupp : ∀ i, P i * X i = X i ∨ P i * (X i)ᴴ = (X i)ᴴ)
    (hmean_tr : ∑ i : ι, μ i * (‖(X i).trace‖ ^ 2 / 5) = 16 * F ^ 4 / 5)
    (hmean_p : ∀ k : Fin 5, ∑ i : ι, μ i * p_bell k.val (X i) = p_iso F k) :
    ((∀ i, E_ham 1 (P i) = 0) → F < f_end - 17 / 10 ^ 5) ∧
    (f_end - 1 / 10 ^ 4 ≤ F → (973 : ℝ) / 10 ^ 5 < ∑ i : ι, μ i * E_ham 1 (P i)) ∧
    (f_end - 1 / 10 ^ 4 ≤ F →
      ∀ (u : ι → Fin 4 → Bool → ℂ) (δ : ι → ℝ),
        (∀ i, 0 < δ i) →
        (∀ i k b, ‖u i k b‖ = 1) →
        (∀ i k, δ i ≤ ‖u i k false - u i k true‖) →
        (1946 : ℝ) / 10 ^ 5 < ∑ i : ι, μ i *
          (hsNormSq (Matrix.diagonal (fun x : Q4 => ∏ k : Fin 4, u i k (x k)) * P i -
            P i * Matrix.diagonal (fun x : Q4 => ∏ k : Fin 4, u i k (x k))) / (δ i) ^ 2)) := by
  have hw_ge : ∀ k : Fin 5, (56709 / 80000 : ℝ) ≤ w4_vec k := by
    intro k; fin_cases k <;> unfold w4_vec <;> norm_num
  have hE_lb : (56709 / 80000 : ℝ) * H_wt w4_vec F / (7 / 250) ≤ ∑ i : ι, μ i * E_ham 1 (P i) :=
    eq3_ensemble_transfer_lower_bound μ X P F w4_vec (56709 / 80000) (7 / 250)
      (fun i => E_ham 1 (P i)) hμ_nn hX1 hsupp hmean_tr hmean_p
      (by norm_num) hw_ge (by norm_num) (fun i => E_ham_nonneg 1 (P i))
      (fun i => b_wt_w4_le (P i) (hPH i) (hP2 i) (hP5 i))
  have htab := section2_four_active_rational_table
  have hfl : f_lo_pst < f_end := f_end_bounds.1
  refine ⟨?_, ?_, ?_⟩
  · intro hE0
    by_contra hge; push Not at hge
    have hlt : f_lo_pst - 17 / 10 ^ 5 < F := by linarith
    have hH_lt : H_wt w4_vec (f_lo_pst - 17 / 10 ^ 5) < H_wt w4_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have h0 : ∑ i : ι, μ i * E_ham 1 (P i) = 0 := by
      simp [hE0]
    have hpos : (154 : ℝ) / 10 ^ 6 < (56709 / 80000 : ℝ) * H_wt w4_vec F / (7 / 250) := by
      have hmul : (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 17 / 10 ^ 5) / (7 / 250) <
          (56709 / 80000 : ℝ) * H_wt w4_vec F / (7 / 250) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
      linarith [htab.2.2.2.2.2]
    linarith
  · intro hFge
    have hlt : f_lo_pst - 1 / 10 ^ 4 < F := by linarith
    have hH_lt : H_wt w4_vec (f_lo_pst - 1 / 10 ^ 4) < H_wt w4_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have hmul : (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 1 / 10 ^ 4) / (7 / 250) <
        (56709 / 80000 : ℝ) * H_wt w4_vec F / (7 / 250) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
    linarith [htab.2.2.2.1]
  · intro hFge u δ hδ hu_unit hu_gap
    have hlt : f_lo_pst - 1 / 10 ^ 4 < F := by linarith
    have hH_lt : H_wt w4_vec (f_lo_pst - 1 / 10 ^ 4) < H_wt w4_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have hmul : (56709 / 80000 : ℝ) * H_wt w4_vec (f_lo_pst - 1 / 10 ^ 4) / (7 / 250) <
        (56709 / 80000 : ℝ) * H_wt w4_vec F / (7 / 250) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
    have hEgt : (973 : ℝ) / 10 ^ 5 < ∑ i : ι, μ i * E_ham 1 (P i) := by linarith [htab.2.2.2.1]
    have hcomm : 2 * ∑ i : ι, μ i * E_ham 1 (P i) ≤ ∑ i : ι, μ i *
        (hsNormSq (Matrix.diagonal (fun x : Q4 => ∏ k : Fin 4, u i k (x k)) * P i -
          P i * Matrix.diagonal (fun x : Q4 => ∏ k : Fin 4, u i k (x k))) / (δ i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hc := (product_unitary_commutator_bound (u i) (δ i) (hδ i) (hu_unit i) (hu_gap i)
        (P i) (hPH i) (hP2 i) (hP5 i)).1
      calc 2 * (μ i * E_ham 1 (P i)) = μ i * (2 * E_ham 1 (P i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (hμ_nn i)
    linarith

end IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

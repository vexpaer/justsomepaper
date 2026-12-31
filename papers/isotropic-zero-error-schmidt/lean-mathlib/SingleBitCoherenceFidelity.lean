import Mathlib
import SingleBitCoherenceCore
import SingleBitCoherenceThm1

/-!
Module 5 (`SingleBitCoherenceFidelity`): Section 3 finite-fidelity pure-state Bell-statistic
perturbation bound (`pure_state_bell_statistic_diff`), Lipschitz bound on `g_sbc`
(`g_sbc_lipschitz_3520`), exact finite-fidelity coherence thresholds at `ε = 10⁻⁶` and
`ε = 5 · 10⁻⁶`, and Corollary 2 (`finite_fidelity_coherence_thresholds_and_cor2`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleBitCoherence

private lemma sbc_hsInner_eq_trace (X Y : M4) : hsInner X Y = (Xᴴ * Y).trace := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma sbc_hsInner_self (X : M4) : hsInner X X = (hsNormSq X : ℂ) := by
  unfold hsInner hsNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma sbc_hsInner_cs (X Y : M4) : ‖hsInner X Y‖ ^ 2 ≤ hsNormSq X * hsNormSq Y := by
  have h1 : ‖hsInner X Y‖ ≤ ∑ p : Q4 × Q4, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    unfold hsInner
    rw [← Fintype.sum_prod_type']
    calc ‖∑ p : Q4 × Q4, star (X p.1 p.2) * Y p.1 p.2‖
        ≤ ∑ p : Q4 × Q4, ‖star (X p.1 p.2) * Y p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : Q4 × Q4, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.star_def, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Q4 × Q4))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
  have hX : ∑ p : Q4 × Q4, ‖X p.1 p.2‖ ^ 2 = hsNormSq X := Fintype.sum_prod_type _
  have hY : ∑ p : Q4 × Q4, ‖Y p.1 p.2‖ ^ 2 = hsNormSq Y := Fintype.sum_prod_type _
  rw [hX, hY] at h2
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

/-! ## Section 5: Finite Fidelity Gap, Threshold Table, and Corollary 2 -/

private lemma sbc_hsNormSq_smul (ζ : ℂ) (X : M4) (hζ : ‖ζ‖ = 1) :
    hsNormSq (ζ • X) = hsNormSq X := by
  unfold hsNormSq
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]

/-- **Pure-state Bell-statistic perturbation bound (Section 3)**:
For any unit-Frobenius matrix `X` (`hsNormSq X = 1`), any rank-5 orthogonal projector `P` with
`P * X = X`, and any real sector weights `c : Fin 5 → ℝ` with `m ≤ c k ≤ m + R` (`R ≥ 0`):
`|∑_{k=0}^4 c_k (p_k(P / √5) - p_k(X))| ≤ R √(1 - |Tr X|² / 5)`. -/
theorem pure_state_bell_statistic_diff (X P : M4) (hX1 : hsNormSq X = 1)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) (hPX : P * X = X)
    (c : Fin 5 → ℝ) (m R : ℝ) (hR : 0 ≤ R) (hc : ∀ k : Fin 5, m ≤ c k ∧ c k ≤ m + R) :
    |∑ k : Fin 5, c k * (p_bell k ((1 / Real.sqrt 5 : ℂ) • P) - p_bell k X)| ≤
      R * Real.sqrt (1 - ‖X.trace‖ ^ 2 / 5) := by
  let u : M4 := (1 / Real.sqrt 5 : ℂ) • P
  have hu_norm : hsNormSq u = 1 := by
    have hPnorm : hsNormSq P = 5 := by
      have h1 : (hsNormSq P : ℂ) = (Pᴴ * P).trace := by
        rw [← sbc_hsInner_eq_trace, sbc_hsInner_self]
      rw [hPH, hP2, hP5] at h1
      exact_mod_cast h1
    unfold hsNormSq u
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have : ∀ x : Q4, ∑ y : Q4, ‖(1 / (Real.sqrt 5 : ℂ))‖ ^ 2 * ‖P x y‖ ^ 2 =
        ‖(1 / (Real.sqrt 5 : ℂ))‖ ^ 2 * ∑ y : Q4, ‖P x y‖ ^ 2 := fun x => by rw [← Finset.mul_sum]
    simp_rw [this, ← Finset.mul_sum]
    have h15 : ‖(1 / (Real.sqrt 5 : ℂ))‖ ^ 2 = 1 / 5 := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5),
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h15]; unfold hsNormSq at hPnorm; linarith
  obtain ⟨ζ, hζ_norm, hζ_inner⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      hsInner u (ζ • X) = ((‖X.trace‖ / Real.sqrt 5 : ℝ) : ℂ) := by
    have hinner_uX : hsInner u X = X.trace / (Real.sqrt 5 : ℂ) := by
      have h1 : hsInner u X = (uᴴ * X).trace := by
        unfold hsInner; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      rw [h1]
      have huH : uᴴ = (1 / Real.sqrt 5 : ℂ) • P := by
        unfold u; rw [Matrix.conjTranspose_smul, hPH]; simp
      rw [huH, Matrix.smul_mul, hPX, Matrix.trace_smul, smul_eq_mul]; ring
    by_cases htr0 : X.trace = 0
    · refine ⟨1, by simp, ?_⟩
      simp [one_smul, hinner_uX, htr0]
    · refine ⟨star X.trace / (‖X.trace‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr htr0)]
      · have hsmul : hsInner u ((star X.trace / (‖X.trace‖ : ℂ)) • X) =
            (star X.trace / (‖X.trace‖ : ℂ)) * hsInner u X := by
          unfold hsInner; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hsmul, hinner_uX]
        have hnsq : star X.trace * X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hne : (‖X.trace‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr htr0)
        rw [Complex.ofReal_div]
        calc star X.trace / (‖X.trace‖ : ℂ) * (X.trace / (Real.sqrt 5 : ℂ))
            = (star X.trace * X.trace) / ((‖X.trace‖ : ℂ) * (Real.sqrt 5 : ℂ)) := by ring
          _ = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) / ((‖X.trace‖ : ℂ) * (Real.sqrt 5 : ℂ)) := by rw [hnsq]
          _ = (‖X.trace‖ : ℂ) / (Real.sqrt 5 : ℂ) := by
              rw [Complex.ofReal_pow]; field_simp [hne]
  let v : M4 := ζ • X
  have hv_norm : hsNormSq v = 1 :=
    (sbc_hsNormSq_smul ζ X hζ_norm).trans hX1
  have hp_v : ∀ k : ℕ, p_bell k v = p_bell k X := fun k => by
    unfold p_bell A_sec v
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, hζ_norm, one_mul]
  have hsum_p : ∀ L : M4, ∑ k : Fin 5, p_bell k L = hsNormSq L := by
    intro L
    unfold p_bell
    rw [← Finset.sum_div]
    have hparseval := (pauli4_orthonormal_and_parseval L).2.2
    have h5 : ∑ k : Fin 5, A_sec k L = ∑ w : W4, ‖(pauli4 w * L).trace‖ ^ 2 := by
      have : ∑ k : Fin 5, A_sec k L = ∑ k ∈ Finset.range 5, A_sec k L :=
        Fin.sum_univ_eq_sum_range (fun k => A_sec k L) 5
      rw [this]
      unfold A_sec
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨pauliWeight w, by
          unfold pauliWeight; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.symm.trans hb)
    rw [h5, hparseval]; ring
  let ctilde : Fin 5 → ℝ := fun k => c k - (m + R / 2)
  have hct_le : ∀ k : Fin 5, |ctilde k| ≤ R / 2 := fun k => by
    rw [abs_le]; have := hc k; dsimp only [ctilde]; constructor <;> linarith
  have hshift : ∑ k : Fin 5, c k * (p_bell k u - p_bell k X) =
      ∑ k : Fin 5, ctilde k * (p_bell k u - p_bell k v) := by
    have h0 : ∑ k : Fin 5, (p_bell k u - p_bell k v) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_p u, hsum_p v, hu_norm, hv_norm, sub_self]
    simp_rw [hp_v, ctilde, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  rw [hshift]
  let α : W4 → ℂ := fun w => (pauli4 w * u).trace / 4
  let β : W4 → ℂ := fun w => (pauli4 w * v).trace / 4
  have hdiff_w : ∀ w : W4, ‖α w‖ ^ 2 - ‖β w‖ ^ 2 = ((star (α w - β w)) * (α w + β w)).re := by
    intro w
    have h1 : star (α w - β w) * (α w + β w) =
        ((‖α w‖ ^ 2 - ‖β w‖ ^ 2 : ℝ) : ℂ) + (star (α w) * β w - star (β w) * α w) := by
      rw [star_sub]
      have ha : star (α w) * α w = ((‖α w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hb : star (β w) * β w = ((‖β w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Complex.ofReal_sub, ← ha, ← hb]; ring
    rw [h1, Complex.add_re, Complex.ofReal_re]
    have him : (star (α w) * β w - star (β w) * α w).re = 0 := by
      have : star (star (α w) * β w) = star (β w) * α w := by simp [mul_comm]
      rw [← this, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self]
    linarith
  have hpauli_sum : ∑ k : Fin 5, ctilde k * (p_bell k u - p_bell k v) =
      ∑ w : W4, ctilde ⟨pauliWeight w, by
        unfold pauliWeight; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩ *
        (‖α w‖ ^ 2 - ‖β w‖ ^ 2) := by
    have h1 : ∀ k : Fin 5, ctilde k * (p_bell k u - p_bell k v) =
        ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k.1),
          ctilde k * (‖α w‖ ^ 2 - ‖β w‖ ^ 2) := by
      intro k
      unfold p_bell A_sec
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [α, β]
      rw [norm_div, norm_div, div_pow, div_pow]
      norm_num; ring
    simp_rw [h1]
    have h2 : ∑ k : Fin 5, ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k.1),
        ctilde k * (‖α w‖ ^ 2 - ‖β w‖ ^ 2) =
        ∑ k : Fin 5, ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k.1),
          ctilde ⟨pauliWeight w, by
            unfold pauliWeight; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩ *
            (‖α w‖ ^ 2 - ‖β w‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      congr 2; exact Fin.ext hw.symm
    rw [h2, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨⟨pauliWeight w, by
        unfold pauliWeight; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩, rfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (Fin.ext (ha.symm.trans hb))
  rw [hpauli_sum]
  have hsum_abs : |∑ w : W4, ctilde ⟨pauliWeight w, _⟩ * (‖α w‖ ^ 2 - ‖β w‖ ^ 2)| ≤
      (R / 2) * ∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖ := by
    calc |∑ w : W4, ctilde ⟨pauliWeight w, _⟩ * (‖α w‖ ^ 2 - ‖β w‖ ^ 2)|
        ≤ ∑ w : W4, |ctilde ⟨pauliWeight w, _⟩ * (‖α w‖ ^ 2 - ‖β w‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : W4, (R / 2) * (‖α w - β w‖ * ‖α w + β w‖) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul, hdiff_w w]
            have hre_le : |(star (α w - β w) * (α w + β w)).re| ≤ ‖α w - β w‖ * ‖α w + β w‖ := by
              calc |(star (α w - β w) * (α w + β w)).re|
                  ≤ ‖star (α w - β w) * (α w + β w)‖ := Complex.abs_re_le_norm _
                _ = ‖α w - β w‖ * ‖α w + β w‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
            exact mul_le_mul (hct_le _) hre_le (abs_nonneg _) (by linarith)
      _ = (R / 2) * ∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖ := by rw [Finset.mul_sum]
  have hcs : (∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖) ^ 2 ≤
      (∑ w : W4, ‖α w - β w‖ ^ 2) * (∑ w : W4, ‖α w + β w‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnorm_sub : ∑ w : W4, ‖α w - β w‖ ^ 2 = hsNormSq (u - v) := by
    have h1 := (pauli4_orthonormal_and_parseval (u - v)).2.2
    have h2 : ∀ w : W4, ‖α w - β w‖ ^ 2 = ‖(pauli4 w * (u - v)).trace‖ ^ 2 / 16 := fun w => by
      dsimp only [α, β]
      rw [Matrix.mul_sub, Matrix.trace_sub, ← sub_div, norm_div, div_pow]; norm_num
    simp_rw [h2, ← Finset.sum_div, h1]; ring
  have hnorm_add : ∑ w : W4, ‖α w + β w‖ ^ 2 = hsNormSq (u + v) := by
    have h1 := (pauli4_orthonormal_and_parseval (u + v)).2.2
    have h2 : ∀ w : W4, ‖α w + β w‖ ^ 2 = ‖(pauli4 w * (u + v)).trace‖ ^ 2 / 16 := fun w => by
      dsimp only [α, β]
      rw [Matrix.mul_add, Matrix.trace_add, ← add_div, norm_div, div_pow]; norm_num
    simp_rw [h2, ← Finset.sum_div, h1]; ring
  have hsub_val : hsNormSq (u - v) = 2 - 2 * (‖X.trace‖ / Real.sqrt 5) := by
    have h1 : (hsNormSq (u - v) : ℂ) = hsInner (u - v) (u - v) := by
      unfold hsInner hsNormSq; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hexp : hsInner (u - v) (u - v) =
        hsInner u u + hsInner v v - hsInner u v - star (hsInner u v) := by
      unfold hsInner
      simp only [Matrix.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, star_sum, star_mul, star_star]
      ring
    rw [hexp, hζ_inner] at h1
    have hre := congrArg Complex.re h1
    have huu : (hsInner u u).re = 1 := by
      have : hsInner u u = (hsNormSq u : ℂ) := sbc_hsInner_self u
      rw [this, hu_norm]; simp
    have hvv : (hsInner v v).re = 1 := by
      have : hsInner v v = (hsNormSq v : ℂ) := sbc_hsInner_self v
      rw [this, hv_norm]; simp
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re,
      huu, hvv] at hre
    linarith
  have hadd_val : hsNormSq (u + v) = 2 + 2 * (‖X.trace‖ / Real.sqrt 5) := by
    have h1 : (hsNormSq (u + v) : ℂ) = hsInner (u + v) (u + v) := by
      unfold hsInner hsNormSq; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hexp : hsInner (u + v) (u + v) =
        hsInner u u + hsInner v v + hsInner u v + star (hsInner u v) := by
      unfold hsInner
      simp only [Matrix.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib,
        star_sum, star_mul, star_star]
      ring
    rw [hexp, hζ_inner] at h1
    have hre := congrArg Complex.re h1
    have huu : (hsInner u u).re = 1 := by
      have : hsInner u u = (hsNormSq u : ℂ) := sbc_hsInner_self u
      rw [this, hu_norm]; simp
    have hvv : (hsInner v v).re = 1 := by
      have : hsInner v v = (hsNormSq v : ℂ) := sbc_hsInner_self v
      rw [this, hv_norm]; simp
    simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re,
      huu, hvv] at hre
    linarith
  have hprod_val : hsNormSq (u - v) * hsNormSq (u + v) = 4 * (1 - ‖X.trace‖ ^ 2 / 5) := by
    rw [hsub_val, hadd_val]
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have : (‖X.trace‖ / Real.sqrt 5) ^ 2 = ‖X.trace‖ ^ 2 / 5 := by rw [div_pow, hsq5]
    linarith [show (2 - 2 * (‖X.trace‖ / Real.sqrt 5)) * (2 + 2 * (‖X.trace‖ / Real.sqrt 5)) =
      4 * (1 - (‖X.trace‖ / Real.sqrt 5) ^ 2) by ring]
  have hsum_le : ∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖ ≤ 2 * Real.sqrt (1 - ‖X.trace‖ ^ 2 / 5) := by
    rw [hnorm_sub, hnorm_add, hprod_val] at hcs
    have hnn : 0 ≤ 1 - ‖X.trace‖ ^ 2 / 5 := by
      have h1 : 0 ≤ hsNormSq (u - v) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ hsNormSq (u + v) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hsq : (∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖) ^ 2 ≤ (2 * Real.sqrt (1 - ‖X.trace‖ ^ 2 / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]; linarith
    nlinarith [Real.sqrt_nonneg (1 - ‖X.trace‖ ^ 2 / 5)]
  calc |∑ w : W4, ctilde ⟨pauliWeight w, _⟩ * (‖α w‖ ^ 2 - ‖β w‖ ^ 2)|
      ≤ (R / 2) * ∑ w : W4, ‖α w - β w‖ * ‖α w + β w‖ := hsum_abs
    _ ≤ (R / 2) * (2 * Real.sqrt (1 - ‖X.trace‖ ^ 2 / 5)) :=
        mul_le_mul_of_nonneg_left hsum_le (by linarith)
    _ = R * Real.sqrt (1 - ‖X.trace‖ ^ 2 / 5) := by ring

/-- **Lipschitz bound on `g_sbc(F)` (Section 3)**:
For `0 ≤ F ≤ f ≤ 1`, `g_sbc(f) - g_sbc(F) ≤ 3520 * (f - F)`. -/
theorem g_sbc_lipschitz_3520 (F f : ℝ) (hF0 : 0 ≤ F) (hFf : F ≤ f) (hf1 : f ≤ 1) :
    g_sbc f - g_sbc F ≤ 3520 * (f - F) := by
  unfold g_sbc
  set a := 1 - F
  set b := 1 - f
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hdiff : 80 * (4 * f ^ 3 * (1 - f) - 4 * f * (1 - f) ^ 3 - 10 * (1 - f) ^ 4) -
      80 * (4 * F ^ 3 * (1 - F) - 4 * F * (1 - F) ^ 3 - 10 * (1 - F) ^ 4) =
      (f - F) * (320 * ((f ^ 2 + f * F + F ^ 2) * (1 - f) - F ^ 3) +
        320 * (f * (a ^ 2 + a * b + b ^ 2) - a ^ 3) +
        800 * ((a + b) * (a ^ 2 + b ^ 2))) := by
    dsimp only [a, b]; ring
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hf0 : 0 ≤ f := by linarith
  have h1mf : 0 ≤ 1 - f := by linarith
  have h1 : (f ^ 2 + f * F + F ^ 2) * (1 - f) ≤ 3 := by
    have hf2 : f ^ 2 ≤ 1 := by nlinarith
    have hfF : f * F ≤ 1 := by nlinarith
    have hF2 : F ^ 2 ≤ 1 := by nlinarith
    calc (f ^ 2 + f * F + F ^ 2) * (1 - f)
        ≤ 3 * 1 := mul_le_mul (by linarith) (by linarith) h1mf (by norm_num)
      _ = 3 := mul_one 3
  have h2 : f * (a ^ 2 + a * b + b ^ 2) ≤ 3 := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have hab : a * b ≤ 1 := by nlinarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    calc f * (a ^ 2 + a * b + b ^ 2)
        ≤ 1 * 3 := mul_le_mul hf1 (by linarith) (by positivity) (by norm_num)
      _ = 3 := one_mul 3
  have h3 : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    calc (a + b) * (a ^ 2 + b ^ 2)
        ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = 4 := by norm_num
  have h4 : 0 ≤ F ^ 3 := by positivity
  have h5 : 0 ≤ a ^ 3 := by positivity
  linarith

/-- **Section 3 finite-fidelity coherence thresholds and Corollary 2 (Restricted finite separation)**:
For any finite ensemble `(wt, X, P)` with `hsNormSq (X i) = 1`, `P i` a rank-5 orthogonal
projector containing the column space of `X i` (`P i * X i = X i`), and fidelity `F ∈ [f - ε, f]`
matching the four-copy isotropic Bell-weight expectations:
1. `∑_i wt_i Ψ(P_i) > L_sbc - 3520 ε - 880 √(4 ε / f_end)`.
2. At `ε = 10⁻⁶`: `E[E₁] > 0.03263` (arbitrary bases), `E[E₁] > 0.05439` (marginal-aligned),
   and `E[r_U²] > 0.06527` (for any componentwise 4-nonscalar-factor product unitary).
3. At `ε = 5 · 10⁻⁶`: `E[Ψ(P)] > 22.06778`, `E[E₁] > 0.00084` (arbitrary bases), and
   `E[E₁] > 0.0014` (marginal-aligned).
4. **Corollary 2**: If every `P_i` satisfies `Ψ(P_i) ≤ 22` (in particular, if every component has
   a 4-nonscalar-factor product-unitary symmetry of its left or right support), then
   `F < f_end - 5 · 10⁻⁶`. -/
theorem finite_fidelity_coherence_thresholds_and_cor2 {ι : Type*} [Fintype ι]
    (wt : ι → ℝ) (X P : ι → M4) (F ε : ℝ)
    (hwt_nn : ∀ i, 0 ≤ wt i) (hwt_sum : ∑ i : ι, wt i = 1)
    (hX1 : ∀ i, hsNormSq (X i) = 1)
    (hPH : ∀ i, (P i)ᴴ = P i) (hP2 : ∀ i, P i * P i = P i) (hP5 : ∀ i, (P i).trace = 5)
    (hPX : ∀ i, P i * X i = X i)
    (hF0 : 0 ≤ F) (hF_le : F ≤ f_end) (hF_ge : f_end - ε ≤ F)
    (hF4_mean : ∑ i : ι, wt i * (‖(X i).trace‖ ^ 2 / 5) = (F / f_end) ^ 4)
    (hg_mean : ∑ i : ι, wt i *
      (80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i))) = g_sbc F) :
    L_sbc - 3520 * ε - 880 * Real.sqrt (4 * ε / f_end) < ∑ i : ι, wt i * Psi_sbc (P i) ∧
    (ε = 1 / 10 ^ 6 →
      (3263 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * E_ham 1 (P i) ∧
      ((∀ i, B_trans (P i) = 0) → (5439 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * E_ham 1 (P i)) ∧
      (6527 : ℝ) / 10 ^ 5 < 2 * ∑ i : ι, wt i * E_ham 1 (P i)) ∧
    (ε = 5 / 10 ^ 6 →
      (2206778 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * Psi_sbc (P i) ∧
      (84 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * E_ham 1 (P i) ∧
      ((∀ i, B_trans (P i) = 0) → (14 : ℝ) / 10 ^ 4 < ∑ i : ι, wt i * E_ham 1 (P i)) ∧
      ¬ (∀ i, Psi_sbc (P i) ≤ 22)) := by
  have hep := endpoint_psi_lower_bound
  have ⟨hfl, _⟩ := f_end_bounds
  have hfpos := f_end_pos
  have hf1 : f_end ≤ 1 := by linarith [f_end_bounds.2]
  let c : Fin 5 → ℝ := ![0, 80, 0, -80, -800]
  have hc : ∀ k : Fin 5, (-800 : ℝ) ≤ c k ∧ c k ≤ -800 + 880 := fun k => by
    fin_cases k <;> simp [c] <;> norm_num
  have hcomp_diff : ∀ i : ι,
      80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i)) - Psi_sbc (P i) ≤
        880 * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5) := by
    intro i
    have hdiff := pure_state_bell_statistic_diff (X i) (P i) (hX1 i) (hPH i) (hP2 i) (hP5 i) (hPX i)
      c (-800) 880 (by norm_num) hc
    have hpsi_eq : ∀ k : ℕ, 80 * p_bell k ((1 / Real.sqrt 5 : ℂ) • P i) = A_sec k (P i) := by
      intro k
      unfold p_bell A_sec
      have hterm : ∀ w : W4, ‖(pauli4 w * ((1 / Real.sqrt 5 : ℂ) • P i)).trace‖ ^ 2 =
          ‖(pauli4 w * P i).trace‖ ^ 2 / 5 := fun w => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow,
          norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5),
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
      simp_rw [hterm, ← Finset.sum_div]; ring
    have heq : ∑ k : Fin 5, c k * (p_bell k ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell k (X i)) =
        Psi_sbc (P i) - 80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i)) := by
      rw [Fin.sum_univ_five]
      change 0 * (p_bell 0 ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell 0 (X i)) +
          80 * (p_bell 1 ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell 1 (X i)) +
          0 * (p_bell 2 ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell 2 (X i)) +
          (-80) * (p_bell 3 ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell 3 (X i)) +
          (-800) * (p_bell 4 ((1 / Real.sqrt 5 : ℂ) • P i) - p_bell 4 (X i)) =
        Psi_sbc (P i) - 80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i))
      unfold Psi_sbc
      linarith [hpsi_eq 1, hpsi_eq 3, hpsi_eq 4]
    rw [heq] at hdiff
    linarith [(abs_le.mp hdiff).1]
  have havg_sqrt : ∑ i : ι, wt i * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5) ≤
      Real.sqrt (1 - (F / f_end) ^ 4) := by
    have hcs : (∑ i : ι, Real.sqrt (wt i) * (Real.sqrt (wt i) * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5))) ^ 2 ≤
        (∑ i : ι, Real.sqrt (wt i) ^ 2) *
        (∑ i : ι, (Real.sqrt (wt i) * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 : ∀ i : ι, Real.sqrt (wt i) * (Real.sqrt (wt i) * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) =
        wt i * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5) := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn i)]
    have h2 : ∑ i : ι, Real.sqrt (wt i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hwt_nn _)]; exact hwt_sum
    have h3 : ∑ i : ι, (Real.sqrt (wt i) * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) ^ 2 =
        1 - (F / f_end) ^ 4 := by
      have hle1 : ∀ i : ι, 0 ≤ 1 - ‖(X i).trace‖ ^ 2 / 5 := fun i => by
        have hcsP := sbc_hsInner_cs (P i) (X i)
        have hPnorm : hsNormSq (P i) = 5 := by
          have h' : (hsNormSq (P i) : ℂ) = ((P i)ᴴ * P i).trace := by
            rw [← sbc_hsInner_eq_trace, sbc_hsInner_self]
          rw [hPH i, hP2 i, hP5 i] at h'; exact_mod_cast h'
        have htr : hsInner (P i) (X i) = (X i).trace := by
          rw [sbc_hsInner_eq_trace, hPH i, hPX i]
        rw [htr, hPnorm, hX1 i, mul_one] at hcsP
        linarith
      have hterm : ∀ i : ι, (Real.sqrt (wt i) * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) ^ 2 =
          wt i - wt i * (‖(X i).trace‖ ^ 2 / 5) := fun i => by
        rw [mul_pow, Real.sq_sqrt (hwt_nn i), Real.sq_sqrt (hle1 i)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hwt_sum, hF4_mean]
    simp_rw [h1] at hcs
    rw [h2, h3, one_mul] at hcs
    have hnn : 0 ≤ 1 - (F / f_end) ^ 4 := by
      have : F / f_end ≤ 1 := (div_le_one hfpos).mpr hF_le
      have h0 : 0 ≤ F / f_end := div_nonneg hF0 (le_of_lt hfpos)
      nlinarith
    have hsq : (∑ i : ι, wt i * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) ^ 2 ≤
        (Real.sqrt (1 - (F / f_end) ^ 4)) ^ 2 := by
      rw [Real.sq_sqrt hnn]; exact hcs
    nlinarith [Real.sqrt_nonneg (1 - (F / f_end) ^ 4)]
  have h1mF4 : 1 - (F / f_end) ^ 4 ≤ 4 * ε / f_end := by
    have hq0 : 0 ≤ F / f_end := div_nonneg hF0 (le_of_lt hfpos)
    have hq1 : F / f_end ≤ 1 := (div_le_one hfpos).mpr hF_le
    have h1q : 1 - F / f_end ≤ ε / f_end := by
      rw [show (1 : ℝ) - F / f_end = (f_end - F) / f_end by field_simp [ne_of_gt hfpos]]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hfpos)
    have hfac : 1 - (F / f_end) ^ 4 = (1 - F / f_end) * (1 + F / f_end + (F / f_end) ^ 2 + (F / f_end) ^ 3) := by ring
    rw [hfac]
    have hsum4_nn : 0 ≤ 1 + F / f_end + (F / f_end) ^ 2 + (F / f_end) ^ 3 := by positivity
    have hsum4 : 1 + F / f_end + (F / f_end) ^ 2 + (F / f_end) ^ 3 ≤ 4 := by
      have hq2 : (F / f_end) ^ 2 ≤ 1 := by nlinarith
      have hq3 : (F / f_end) ^ 3 ≤ 1 := by nlinarith
      linarith
    calc (1 - F / f_end) * (1 + F / f_end + (F / f_end) ^ 2 + (F / f_end) ^ 3)
        ≤ (ε / f_end) * 4 := mul_le_mul h1q hsum4 hsum4_nn (by linarith)
      _ = 4 * ε / f_end := by ring
  have hsqrt_le : Real.sqrt (1 - (F / f_end) ^ 4) ≤ Real.sqrt (4 * ε / f_end) :=
    Real.sqrt_le_sqrt h1mF4
  have hlip := g_sbc_lipschitz_3520 F f_end hF0 hF_le hf1
  have hmain_psi : L_sbc - 3520 * ε - 880 * Real.sqrt (4 * ε / f_end) < ∑ i : ι, wt i * Psi_sbc (P i) := by
    have havg : g_sbc F - ∑ i : ι, wt i * Psi_sbc (P i) ≤ 880 * Real.sqrt (4 * ε / f_end) := by
      rw [← hg_mean, ← Finset.sum_sub_distrib]
      calc ∑ i : ι, (wt i * (80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i))) - wt i * Psi_sbc (P i))
          = ∑ i : ι, wt i * (80 * (p_bell 1 (X i) - p_bell 3 (X i) - 10 * p_bell 4 (X i)) - Psi_sbc (P i)) := by
              refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : ι, wt i * (880 * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcomp_diff i) (hwt_nn i)
        _ = 880 * ∑ i : ι, wt i * Real.sqrt (1 - ‖(X i).trace‖ ^ 2 / 5) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 880 * Real.sqrt (4 * ε / f_end) := by linarith
    linarith [hep.2.2.2.1]
  have h80_bound : ∑ i : ι, wt i * Psi_sbc (P i) ≤ 22 + 80 * ∑ i : ι, wt i * E_ham 1 (P i) := by
    calc ∑ i : ι, wt i * Psi_sbc (P i)
        ≤ ∑ i : ι, wt i * (22 + 80 * E_ham 1 (P i)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwt_nn i)
            have ht := thm1_single_bit_coherence_bound (P i) (hPH i) (hP2 i) (hP5 i)
            linarith [ht.2.2.1, ht.2.2.2.2.1]
      _ = 22 * (∑ i : ι, wt i) + 80 * ∑ i : ι, wt i * E_ham 1 (P i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = 22 + 80 * ∑ i : ι, wt i * E_ham 1 (P i) := by rw [hwt_sum, mul_one]
  have h48_bound : (∀ i, B_trans (P i) = 0) →
      ∑ i : ι, wt i * Psi_sbc (P i) ≤ 22 + 48 * ∑ i : ι, wt i * E_ham 1 (P i) := by
    intro hB0
    calc ∑ i : ι, wt i * Psi_sbc (P i)
        ≤ ∑ i : ι, wt i * (22 + 48 * E_ham 1 (P i)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwt_nn i)
            have ht := thm1_single_bit_coherence_bound (P i) (hPH i) (hP2 i) (hP5 i)
            linarith [ht.2.2.1, ht.2.2.2.2.2 (hB0 i)]
      _ = 22 * (∑ i : ι, wt i) + 48 * ∑ i : ι, wt i * E_ham 1 (P i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = 22 + 48 * ∑ i : ι, wt i * E_ham 1 (P i) := by rw [hwt_sum, mul_one]
  refine ⟨hmain_psi, ?_, ?_⟩
  · intro hε1
    have hsqrt1 : Real.sqrt (4 * ε / f_end) ≤ 2326 / 10 ^ 6 := by
      rw [hε1]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num, ?_⟩
      have hf74 : (74 : ℝ) / 100 < f_end := by linarith
      have : 4 * ((1 : ℝ) / 10 ^ 6) / f_end ≤ 4 * ((1 : ℝ) / 10 ^ 6) / (74 / 100) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hf74)
      linarith [show 4 * ((1 : ℝ) / 10 ^ 6) / (74 / 100) ≤ ((2326 : ℝ) / 10 ^ 6) ^ 2 by norm_num]
    have hLgt : (2666138 : ℝ) / 10 ^ 5 < L_sbc := hep.2.2.2.2.1
    rw [hε1] at hmain_psi hsqrt1
    have hpsi1 : (2461098 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * Psi_sbc (P i) := by linarith
    exact ⟨by linarith, fun hB0 => by linarith [h48_bound hB0], by linarith⟩
  · intro hε5
    have hsqrt5 : Real.sqrt (4 * ε / f_end) ≤ 52 / 10 ^ 4 := by
      rw [hε5]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num, ?_⟩
      have hf74 : (74 : ℝ) / 100 < f_end := by linarith
      have : 4 * ((5 : ℝ) / 10 ^ 6) / f_end ≤ 4 * ((5 : ℝ) / 10 ^ 6) / (74 / 100) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hf74)
      linarith [show 4 * ((5 : ℝ) / 10 ^ 6) / (74 / 100) ≤ ((52 : ℝ) / 10 ^ 4) ^ 2 by norm_num]
    have hLgt : (2666138 : ℝ) / 10 ^ 5 < L_sbc := hep.2.2.2.2.1
    rw [hε5] at hmain_psi hsqrt5
    have hpsi5 : (2206778 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * Psi_sbc (P i) := by linarith
    refine ⟨hpsi5, by linarith, fun hB0 => by linarith [h48_bound hB0], ?_⟩
    intro hall22
    have hle22 : ∑ i : ι, wt i * Psi_sbc (P i) ≤ 22 := by
      calc ∑ i : ι, wt i * Psi_sbc (P i)
          ≤ ∑ i : ι, wt i * 22 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall22 i) (hwt_nn i)
        _ = 22 := by rw [← Finset.sum_mul, hwt_sum, one_mul]
    linarith

end IsotropicZeroErrorSchmidt.SingleBitCoherence

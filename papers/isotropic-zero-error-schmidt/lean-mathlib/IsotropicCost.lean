import Mathlib

/-!
# Analytic & Matrix-Level Bridge for Isotropic Zero-Error Entanglement Cost

Lean 4.36.0 + Mathlib module complementing the pure Lean 4.33.1 algebraic backbone
in `../lean/`. Proves:
1. Concrete maximally entangled projector `bellProj d` and isotropic state `isoState d F`
   over `Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ`: Hermiticity, idempotence, trace 1,
   and exact singlet fidelity `Tr(bellProj d * isoState d F) = F`.
2. Exact bijection between isotropic fidelity `F` and coherence weight
   `r = (d * F - 1) / (d - 1)`, and exact equality of `Real.logb 2` cost formulas
   `log₂ max(1, d * F) = log₂ (1 + (d - 1) * r)` for `F ≥ 1 / d`.
3. Genuine `Filter.Tendsto` asymptotic limits for ceiling-rounded regularized costs:
   `lim_{n→∞} ⌈n * c⌉ / n = c` and `lim_{n→∞} ⌈log₂ (max 1 (d * F))^n⌉ / n = log₂ max(1, d * F)`.
4. Finite unequal-fidelity product cost additivity on `log₂`.
-/

namespace IsotropicZeroErrorSchmidt.Mathlib

open Matrix Filter Topology BigOperators

/-- Unnormalized maximally entangled vector `∑ i, |i,i⟩` on `Fin d × Fin d`. -/
def bellVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

/-- Maximally entangled projector `|Φ_d⟩⟨Φ_d| = (1/d) ∑_{i,j} |i,i⟩⟨j,j|`. -/
noncomputable def bellProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => ((1 / (d : ℝ) : ℝ) : ℂ) * bellVec d p * star (bellVec d q)

/-- Bipartite isotropic state `ρ_d(F) = F |Φ_d⟩⟨Φ_d| + ((1 - F)/(d² - 1)) (I - |Φ_d⟩⟨Φ_d|)`. -/
noncomputable def isoState (d : ℕ) (F : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (F : ℂ) • bellProj d +
    (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - bellProj d)

theorem bellProj_hermitian (d : ℕ) : (bellProj d).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, bellProj, star_mul, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

theorem bellProj_trace (d : ℕ) (hd : 0 < d) :
    Matrix.trace (bellProj d) = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [Matrix.trace, diag_apply, bellProj, bellVec, Fintype.sum_prod_type]
  have hsum :
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
          star (if i = j then (1 : ℂ) else 0) =
      ∑ _i : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hd_ne]

theorem bellProj_mul_self (d : ℕ) (hd : 0 < d) :
    bellProj d * bellProj d = bellProj d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext p q
  simp only [Matrix.mul_apply, bellProj, bellVec, Fintype.sum_prod_type]
  have hinner :
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / (d : ℝ) : ℝ) : ℂ) * (if p.1 = p.2 then 1 else 0) *
          star (if i = j then (1 : ℂ) else 0) *
        (((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) *
          star (if q.1 = q.2 then 1 else 0)) =
      ∑ _i : Fin d,
        (((1 / (d : ℝ) : ℝ) : ℂ) * (if p.1 = p.2 then 1 else 0)) *
        (((1 / (d : ℝ) : ℝ) : ℂ) * star (if q.1 = q.2 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hd_ne]

theorem isoState_hermitian (d : ℕ) (F : ℝ) : (isoState d F).IsHermitian := by
  show (isoState d F)ᴴ = isoState d F
  unfold isoState
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (bellProj_hermitian d).eq]
  simp [Complex.star_def]

theorem isoState_trace (d : ℕ) (hd : 2 ≤ d) (F : ℝ) :
    Matrix.trace (isoState d F) = 1 := by
  have hd_pos : 0 < d := by omega
  have hden : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hdenC : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hden
  unfold isoState
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
    bellProj_trace d hd_pos, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
  simp only [smul_eq_mul]
  push_cast
  field_simp [hdenC]
  ring

theorem bellProj_mul_isoState (d : ℕ) (hd : 0 < d) (F : ℝ) :
    bellProj d * isoState d F = (F : ℂ) • bellProj d := by
  unfold isoState
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_one, bellProj_mul_self d hd,
    sub_self, smul_zero, add_zero]

theorem isoState_fidelity (d : ℕ) (hd : 0 < d) (F : ℝ) :
    Matrix.trace (bellProj d * isoState d F) = (F : ℂ) := by
  rw [bellProj_mul_isoState d hd F, Matrix.trace_smul, bellProj_trace d hd, smul_eq_mul, mul_one]

/-- Exact regularized zero-error entanglement cost of an isotropic state. -/
noncomputable def exactIsoCost (d : ℕ) (F : ℝ) : ℝ :=
  Real.logb 2 (max 1 ((d : ℝ) * F))

/-- Exact regularized coherence cost of `(1 - r) I / d + r J / d`. -/
noncomputable def exactCoherenceCost (d : ℕ) (r : ℝ) : ℝ :=
  Real.logb 2 (1 + ((d : ℝ) - 1) * r)

/-- Coherence weight corresponding to isotropic fidelity `F`. -/
noncomputable def coherenceOfFidelity (d : ℕ) (F : ℝ) : ℝ :=
  ((d : ℝ) * F - 1) / ((d : ℝ) - 1)

theorem exactIsoCost_nonneg (d : ℕ) (F : ℝ) : 0 ≤ exactIsoCost d F := by
  unfold exactIsoCost
  exact Real.logb_nonneg (by norm_num) (le_max_left 1 ((d : ℝ) * F))

theorem exactIsoCost_eq_zero_of_sep (d : ℕ) (F : ℝ) (h : (d : ℝ) * F ≤ 1) :
    exactIsoCost d F = 0 := by
  unfold exactIsoCost
  rw [max_eq_left h, Real.logb_one]

theorem exactIsoCost_eq_coherenceCost (d : ℕ) (hd : 2 ≤ d) (F : ℝ)
    (hF : 1 ≤ (d : ℝ) * F) :
    exactIsoCost d F = exactCoherenceCost d (coherenceOfFidelity d F) := by
  have hd_sub : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold exactIsoCost exactCoherenceCost coherenceOfFidelity
  rw [max_eq_right hF]
  congr 1
  field_simp [hd_sub]
  ring

/-- Regularized ceiling rate: `lim_{n→∞} ⌈n * c⌉ / n = c` for every `c ≥ 0`. -/
theorem tendsto_ceil_mul_div (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ((Nat.ceil ((n : ℝ) * c) : ℝ) / (n : ℝ))) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa using (tendsto_const_nhds (x := c)).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) * c ≤ (Nat.ceil ((n : ℝ) * c) : ℝ) := Nat.le_ceil _
    exact (le_div_iff₀ hn_pos).2 (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (Nat.ceil ((n : ℝ) * c) : ℝ) < (n : ℝ) * c + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hc)
    rw [div_le_iff₀ hn_pos]
    have hmul : (c + (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) * c + 1 := by
      field_simp [hn_pos.ne']
    linarith

/-- Regularized exact zero-error Bell-pair cost converges to `log₂ max(1, d * F)`. -/
theorem tendsto_exactIsoCost_reg (d : ℕ) (F : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ((Nat.ceil (Real.logb 2 ((max 1 ((d : ℝ) * F)) ^ n)) : ℝ) / (n : ℝ)))
      atTop (𝓝 (exactIsoCost d F)) := by
  have hlog : ∀ n : ℕ,
      Real.logb 2 ((max 1 ((d : ℝ) * F)) ^ n) = (n : ℝ) * exactIsoCost d F := by
    intro n
    unfold exactIsoCost
    rw [Real.logb_pow]
  simpa only [hlog] using tendsto_ceil_mul_div (exactIsoCost d F) (exactIsoCost_nonneg d F)

/-- Multiplicativity of `max(1, d * F)` under `log₂` for finite unequal-fidelity products. -/
theorem logb_prod_max_eq_sum {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → ℝ) :
    Real.logb 2 (∏ i ∈ s, max 1 ((d i : ℝ) * F i)) =
      ∑ i ∈ s, exactIsoCost (d i) (F i) := by
  unfold exactIsoCost
  refine Real.logb_prod (fun i => max 1 ((d i : ℝ) * F i)) ?_
  intro i _
  have hpos : (0 : ℝ) < max 1 ((d i : ℝ) * F i) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact hpos.ne'

end IsotropicZeroErrorSchmidt.Mathlib

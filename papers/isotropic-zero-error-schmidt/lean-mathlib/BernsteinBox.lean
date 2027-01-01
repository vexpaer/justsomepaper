import Mathlib

/-!
# Univariate and tensor-product Bernstein positivity and heterogeneous Bell thresholds

Formal bridge for the continuous heterogeneous rank-five certificates in
`papers/isotropic-zero-error-schmidt/rank-five-continuous-heterogeneous` and
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:

1. Nonnegativity and partition of unity of the univariate Bernstein basis.
2. Positivity / nonnegativity transfer from Bernstein coefficients to `[0, 1]`
   and affine pullback to any closed interval `[a, b]`.
3. Tensor-product Bernstein basis nonnegativity, partition of unity, and
   box-wide nonnegativity / strict positivity on `[0, 1]^ι`.
4. Exact heterogeneous Bell-threshold product equivalence
   `F * ∏ q_i ≤ k / 2^(m+1) ↔ F ≤ k / (2^(m+1) * ∏ q_i)`.
-/

namespace IsotropicZeroErrorSchmidt.BernsteinBox

/-- Univariate Bernstein basis polynomial `B_{d,k}(u) = C(d,k) u^k (1-u)^(d-k)`. -/
def bernsteinBasis (d k : ℕ) (u : ℝ) : ℝ :=
  (Nat.choose d k : ℝ) * u ^ k * (1 - u) ^ (d - k)

theorem bernsteinBasis_nonneg (d k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBasis d k u := by
  have h1 : 0 ≤ u := hu.1
  have h2 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  unfold bernsteinBasis
  positivity

theorem bernsteinBasis_sum_eq_one (d : ℕ) (u : ℝ) :
    ∑ k ∈ Finset.range (d + 1), bernsteinBasis d k u = 1 := by
  have h := add_pow u (1 - u) d
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bernsteinBasis
  ring

theorem bernsteinPoly_nonneg_of_coeff_nonneg (d : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.range (d + 1), 0 ≤ c k) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ k ∈ Finset.range (d + 1), c k * bernsteinBasis d k u := by
  refine Finset.sum_nonneg fun k hk => ?_
  exact mul_nonneg (hc k hk) (bernsteinBasis_nonneg d k hu)

theorem bernsteinPoly_pos_of_coeff_pos (d : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.range (d + 1), 0 < c k) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ k ∈ Finset.range (d + 1), c k * bernsteinBasis d k u := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ k ∈ Finset.range (d + 1), bernsteinBasis d k u = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < bernsteinBasis d k u :=
      lt_of_le_of_ne (bernsteinBasis_nonneg d k hu) (Ne.symm hne)
    have hterm : 0 < c k * bernsteinBasis d k u := mul_pos (hc k hk) hpos
    have hle : c k * bernsteinBasis d k u ≤
        ∑ j ∈ Finset.range (d + 1), c j * bernsteinBasis d j u :=
      Finset.single_le_sum
        (fun j hj => mul_nonneg (le_of_lt (hc j hj)) (bernsteinBasis_nonneg d j hu)) hk
    linarith
  have hsum0 : ∑ k ∈ Finset.range (d + 1), bernsteinBasis d k u = 0 :=
    Finset.sum_eq_zero hzero
  rw [bernsteinBasis_sum_eq_one] at hsum0
  norm_num at hsum0

/-- Affine rescaling of `[a, b]` onto `[0, 1]`. -/
noncomputable def affineCoord (a b x : ℝ) : ℝ := (x - a) / (b - a)

theorem affineCoord_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    affineCoord a b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold affineCoord
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hba)
  · rw [div_le_one hba]
    linarith [hx.2]

theorem tensorBernstein_nonneg {ι : Type*} [Fintype ι]
    (deg : ι → ℕ) (k : ∀ i : ι, Fin (deg i + 1)) {u : ι → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) := by
  refine Finset.prod_nonneg fun i _ => ?_
  exact bernsteinBasis_nonneg (deg i) (k i) (hu i)

theorem tensorBernstein_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (u : ι → ℝ) :
    ∑ k : (∀ i : ι, Fin (deg i + 1)), ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) = 1 := by
  rw [← Fintype.prod_sum (fun i (j : Fin (deg i + 1)) => bernsteinBasis (deg i) j (u i))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => bernsteinBasis (deg i) j (u i)) (deg i + 1)]
  exact bernsteinBasis_sum_eq_one (deg i) (u i)

theorem tensorBernsteinPoly_nonneg_of_coeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (c : (∀ i : ι, Fin (deg i + 1)) → ℝ)
    (hc : ∀ k, 0 ≤ c k) {u : ι → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ k : (∀ i : ι, Fin (deg i + 1)),
      c k * ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) := by
  refine Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (hc k) (tensorBernstein_nonneg deg k hu)

theorem tensorBernsteinPoly_pos_of_coeff_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (c : (∀ i : ι, Fin (deg i + 1)) → ℝ)
    (hc : ∀ k, 0 < c k) {u : ι → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ k : (∀ i : ι, Fin (deg i + 1)),
      c k * ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ k : (∀ i : ι, Fin (deg i + 1)),
      ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) = 0 := by
    intro k
    by_contra hne
    have hpos : 0 < ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) :=
      lt_of_le_of_ne (tensorBernstein_nonneg deg k hu) (Ne.symm hne)
    have hterm : 0 < c k * ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) :=
      mul_pos (hc k) hpos
    have hle : c k * ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) ≤
        ∑ j : (∀ i : ι, Fin (deg i + 1)),
          c j * ∏ i : ι, bernsteinBasis (deg i) (j i) (u i) :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (le_of_lt (hc j)) (tensorBernstein_nonneg deg j hu))
        (Finset.mem_univ k)
    linarith
  have hsum0 : ∑ k : (∀ i : ι, Fin (deg i + 1)),
      ∏ i : ι, bernsteinBasis (deg i) (k i) (u i) = 0 :=
    Finset.sum_eq_zero fun k _ => hzero k
  rw [tensorBernstein_sum_eq_one] at hsum0
  norm_num at hsum0

/-- Exact heterogeneous rank-`k` Bell threshold equivalence for one distinguished
fidelity `F` and `m` independent positive nondistinguished fidelities `q i`. -/
theorem bell_threshold_equiv_prod {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) (F k : ℝ) :
    F * (∏ i, q i) ≤ k / (2 : ℝ) ^ (m + 1) ↔
      F ≤ k / ((2 : ℝ) ^ (m + 1) * ∏ i, q i) := by
  have hq_pos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => hq i
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hden_pos : 0 < (2 : ℝ) ^ (m + 1) * ∏ i, q i := mul_pos h2_pos hq_pos
  rw [le_div_iff₀ h2_pos, le_div_iff₀ hden_pos]
  have hEq : F * (∏ i, q i) * (2 : ℝ) ^ (m + 1) = F * ((2 : ℝ) ^ (m + 1) * ∏ i, q i) := by ring
  rw [hEq]

end IsotropicZeroErrorSchmidt.BernsteinBox

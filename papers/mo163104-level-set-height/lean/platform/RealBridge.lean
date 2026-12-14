import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MO163104Lean.MainTheorem

open scoped BigOperators Matrix ENNReal NNReal

noncomputable section

namespace MO163104
namespace RealBridge

local instance : ArchimedeanOrderedField ℝ where
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  div_eq_mul_inv := by intro a b; simp [div_eq_mul_inv]
  mul_inv_cancel := by intro a ha; simp [one_div, ha]
  zero_ne_one := zero_ne_one
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => lt_iff_le_not_ge
  add_le_add_left := fun _ _ c h => add_le_add_right h c
  mul_nonneg := fun _ _ => mul_nonneg
  archimedean := by
    intro x
    have hcast (n : ℕ) : (Nat.rec (0 : ℝ) (fun _ a => a + 1) n) = (n : ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        change (Nat.rec (0 : ℝ) (fun _ a => a + 1) n) + 1 = ((n + 1 : ℕ) : ℝ)
        rw [ih, Nat.cast_succ]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, ?_⟩
    rwa [hcast]

@[simp] theorem ofNat_eq (n : ℕ) : (OF.ofNat n : ℝ) = n := by
  induction n with
  | zero => simp [OF.ofNat]
  | succ n ih => rw [OF.ofNat_succ, ih, Nat.cast_succ]

@[simp] theorem absF_eq (x : ℝ) : OF.absF x = |x| := by
  by_cases hx : 0 ≤ x
  · rw [OF.absF_of_nonneg hx, abs_of_nonneg hx]
  · rw [OF.absF_of_neg hx, abs_of_neg (lt_of_not_ge hx)]

theorem sumFin_eq {n : ℕ} (f : Fin n → ℝ) : sumFin f = ∑ j, f j := by
  induction n with
  | zero => simp [sumFin_zero]
  | succ n ih =>
    rw [sumFin_succ, Fin.sum_univ_succ, ih]
    rfl

theorem matVec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matVec A v = A *ᵥ v := by
  funext i
  exact sumFin_eq _

noncomputable def spectralRadiusReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  normInf hA.eigenvalues

theorem spectralRadius_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hnz : A ≠ 0) :
    ∃ (v : Fin n → ℝ) (μ : ℝ), v ≠ (fun _ => 0) ∧
      A *ᵥ v = μ • v ∧ |μ| = spectralRadiusReal hA ∧
      0 < spectralRadiusReal hA := by
  classical
  have hval : hA.eigenvalues ≠ 0 := fun h => hnz (hA.eigenvalues_eq_zero_iff.mp h)
  have hex : ∃ i, hA.eigenvalues i ≠ 0 := by
    by_contra! h
    exact hval (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨i, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |hA.eigenvalues i|) ⟨i₀, Finset.mem_univ _⟩
  have hρi : |hA.eigenvalues i| = spectralRadiusReal hA := by
    apply le_antisymm
    · simpa only [spectralRadiusReal, normInf, absF_eq] using
        (le_maxFin (fun i => |hA.eigenvalues i|) i)
    · apply normInf_le_of_all (abs_nonneg _)
      intro j
      simpa only [absF_eq] using hmax j (Finset.mem_univ _)
  let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : v ≠ (fun _ => 0) := by
    intro hz
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext (fun j => congrFun hz j)
  refine ⟨v, hA.eigenvalues i, hv, hA.mulVec_eigenvectorBasis i, hρi, ?_⟩
  rw [← hρi]
  exact lt_of_lt_of_le (abs_pos.mpr hi₀) (hmax i₀ (Finset.mem_univ _))

theorem spectralRadius_eq_mathlib {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hnz : A ≠ 0) :
    (spectralRadius ℝ A).toReal = spectralRadiusReal hA := by
  obtain ⟨v, μ, hv, heig, hμ, hρ⟩ := spectralRadius_eigenvector hA hnz
  obtain ⟨i, hi⟩ := (by
    have hvals : ∃ i, |hA.eigenvalues i| = spectralRadiusReal hA := by
      classical
      have hval : hA.eigenvalues ≠ 0 := fun h => hnz (hA.eigenvalues_eq_zero_iff.mp h)
      have hex : ∃ i, hA.eigenvalues i ≠ 0 := by
        by_contra! h
        exact hval (funext h)
      obtain ⟨j, hj⟩ := hex
      obtain ⟨i, -, hm⟩ := Finset.exists_max_image Finset.univ
        (fun i => |hA.eigenvalues i|) ⟨j, Finset.mem_univ _⟩
      refine ⟨i, le_antisymm ?_ ?_⟩
      · simpa only [spectralRadiusReal, normInf, absF_eq] using
          (le_maxFin (fun i => |hA.eigenvalues i|) i)
      · apply normInf_le_of_all (abs_nonneg _)
        intro j
        simpa only [absF_eq] using hm j (Finset.mem_univ _)
    exact hvals : ∃ i, |hA.eigenvalues i| = spectralRadiusReal hA)
  have hrad : spectralRadius ℝ A = ENNReal.ofReal (spectralRadiusReal hA) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup_le (fun a => iSup_le (fun ha => ?_))
      rw [hA.spectrum_real_eq_range_eigenvalues] at ha
      obtain ⟨j, rfl⟩ := ha
      have hj : |hA.eigenvalues j| ≤ spectralRadiusReal hA := by
        simpa only [spectralRadiusReal, normInf, absF_eq] using
          (le_maxFin (fun j => |hA.eigenvalues j|) j)
      have ha : ENNReal.ofReal |hA.eigenvalues j| = (‖hA.eigenvalues j‖₊ : ℝ≥0∞) := by
        rw [← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
      rw [← ha]
      exact ENNReal.ofReal_le_ofReal hj
    · let e := hA.eigenvalues i
      have he : e ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i
      have hh : (‖e‖₊ : ℝ≥0∞) ≤ ⨆ a ∈ spectrum ℝ A, (‖a‖₊ : ℝ≥0∞) :=
        (le_iSup (fun _ : e ∈ spectrum ℝ A => (‖e‖₊ : ℝ≥0∞)) he).trans
          (le_iSup (fun a : ℝ => ⨆ _ : a ∈ spectrum ℝ A, (‖a‖₊ : ℝ≥0∞)) e)
      have heq : ENNReal.ofReal (spectralRadiusReal hA) = (‖e‖₊ : ℝ≥0∞) := by
        rw [← hi, ← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
      rwa [heq]

  rw [hrad, ENNReal.toReal_ofReal hρ.le]

theorem spectralRadius_le_rows {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hnz : A ≠ 0) {S : ℝ}
    (hrows : ∀ i, (∑ j, |A i j|) ≤ S) :
    spectralRadiusReal hA ≤ S := by
  classical
  obtain ⟨v, μ, hv, heig, hμ, _⟩ := spectralRadius_eigenvector hA hnz
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨i, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨i₀, Finset.mem_univ _⟩
  have hi : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hmax i₀ (Finset.mem_univ _))
  have hei : (∑ j, A i j * v j) = μ * v i := congrFun heig i
  have hbound : spectralRadiusReal hA * |v i| ≤ S * |v i| := calc
    spectralRadiusReal hA * |v i| = |∑ j, A i j * v j| := by rw [hei, abs_mul, hμ]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * |v i| :=
      Finset.sum_le_sum (fun j hj => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmax j hj) (abs_nonneg _))
    _ = (∑ j, |A i j|) * |v i| := (Finset.sum_mul ..).symm
    _ ≤ S * |v i| := mul_le_mul_of_nonneg_right (hrows i) hi.le
  exact le_of_mul_le_mul_right hbound hi

@[simp] theorem npowF_eq (x : ℝ) (n : ℕ) : OF.npowF x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OF.npowF_succ, ih, pow_succ]

theorem improved {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hnz : A ≠ 0) {K S : ℝ} (hK : 1 ≤ K)
    (hrows : ∀ i, (∑ j, |A i j|) ≤ S) (hSK : S ≤ K * spectralRadiusReal hA) :
    ∃ x : Fin n → ℝ, x ≠ (fun _ => 0) ∧
      225 * norm2Sq (A *ᵥ x) ≥ 4 * (spectralRadiusReal hA * spectralRadiusReal hA) * norm2Sq x ∧
      norm1 x * normInf x ≤ (3 * K) * norm2Sq x := by
  obtain ⟨v, μ, hv, heig, hμ, hρ⟩ := spectralRadius_eigenvector hA hnz
  have hsym : IsSymmetric A := by
    intro i j
    have h := congrFun (congrFun hA j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have heig' : matVec A v = smul μ v := by
    rw [matVec_eq, heig]
    rfl
  have hrows' (i : Fin n) : sumFin (fun j => OF.absF (A i j)) ≤ S := by
    simpa only [sumFin_eq, absF_eq] using hrows i
  obtain ⟨x, hx, hn, -, hh, -⟩ :=
    mo163104_main A hsym hv heig' (by simpa only [absF_eq] using hμ) hρ hK hrows' hSK
  exact ⟨x, hx, by simpa only [ofNat_eq, Nat.cast_ofNat, matVec_eq] using hn,
    by simpa only [ofNat_eq, Nat.cast_ofNat] using hh⟩

/-- The final, homogeneous MO target for nonzero real symmetric matrices.
    Squared Euclidean norm avoids choosing a normalization of the witness. -/
theorem exact_target {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hnz : A ≠ 0) {K S : ℝ}
    (hrows : ∀ i, (∑ j, |A i j|) ≤ S) (hSK : S ≤ K * spectralRadiusReal hA) :
    ∃ x : Fin n → ℝ, x ≠ (fun _ => 0) ∧
      100 * norm2Sq (A *ᵥ x) ≥ (spectralRadiusReal hA * spectralRadiusReal hA) * norm2Sq x ∧
      norm1 x * normInf x ≤ (10 * K ^ 10) * norm2Sq x := by
  obtain ⟨v, μ, hv, heig, hμ, hρ⟩ := spectralRadius_eigenvector hA hnz
  have hK : 1 ≤ K := by
    have h := (spectralRadius_le_rows hA hnz hrows).trans hSK
    exact le_of_mul_le_mul_right (show 1 * spectralRadiusReal hA ≤ _ by simpa only [one_mul] using h) hρ
  have hsym : IsSymmetric A := by
    intro i j
    have h := congrFun (congrFun hA j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have heig' : matVec A v = smul μ v := by
    rw [matVec_eq, heig]
    rfl
  have hrows' (i : Fin n) : sumFin (fun j => OF.absF (A i j)) ≤ S := by
    simpa only [sumFin_eq, absF_eq] using hrows i
  obtain ⟨x, hx, -, hn, -, hh⟩ :=
    mo163104_main A hsym hv heig' (by simpa only [absF_eq] using hμ) hρ hK hrows' hSK
  exact ⟨x, hx, by simpa only [ofNat_eq, Nat.cast_ofNat, matVec_eq] using hn,
    by simpa only [ofNat_eq, Nat.cast_ofNat, npowF_eq] using hh⟩

theorem euclidean_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = norm2Sq v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [norm2Sq, sumFin_eq, pow_two]

theorem mathlib_target {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hnz : A ≠ 0) {K S : ℝ} (hrows : ∀ i, (∑ j, |A i j|) ≤ S)
    (hSK : S ≤ K * (spectralRadius ℝ A).toReal) :
    ∃ x : Fin n → ℝ, x ≠ (fun _ => 0) ∧
      100 * ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≥
        (spectralRadius ℝ A).toReal ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∧
      norm1 x * normInf x ≤ (10 * K ^ 10) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have hρ := spectralRadius_eq_mathlib hA hnz
  simpa only [hρ, euclidean_norm_sq, pow_two (spectralRadiusReal hA)] using
    exact_target hA hnz hrows (by rwa [hρ] at hSK)

#print axioms spectralRadius_eigenvector
#print axioms spectralRadius_eq_mathlib
#print axioms improved
#print axioms exact_target
#print axioms mathlib_target
end RealBridge
end MO163104

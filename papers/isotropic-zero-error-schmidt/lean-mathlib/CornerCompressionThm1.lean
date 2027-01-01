import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import ShiftedSpinFlipThm1
import ParityConditionedRigidity
import BranchParityRigidity

/-!
Rank-Five Corner Compression (Part 1/2):
Theorem 1 (Rank-five corner compression lower bound on `√A₄(P)`, Eq. (1))
and the unconditional `M4` bridge for `BranchParityRigidity.thm1_sharper_universal_A4`.

Corresponds to Section 1 of
`papers/isotropic-zero-error-schmidt/rank-five-corner-compression/`
(`main 8f3d26c0ee1fed77846cab0cd19233a6f3ee672c`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip

noncomputable section

namespace IsotropicZeroErrorSchmidt.CornerCompression

/-! ## Section 1: The `++` and `--` Two-Qubit Corner Projectors -/

/-- The rank-4 `++` corner projector `P₀ = |00⟩⟨00|_{0,1} ⊗ I_{2,3}`. -/
def cornerP0 : M4 :=
  Matrix.diagonal (fun x : Q4 => if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0)

/-- The rank-4 `--` opposite corner projector `P_{--} = |11⟩⟨11|_{0,1} ⊗ I_{2,3}`. -/
def cornerPmm : M4 :=
  Matrix.diagonal (fun x : Q4 => if x 0 = true ∧ x 1 = true then (1 : ℂ) else 0)

/-- Diagonal entry formula for `pauliSiteN 4 k 3`. -/
private lemma pauliSite4_Z_apply (k : Fin 4) (x y : Q4) :
    pauliSiteN 4 k 3 x y = if x = y then (if x k then (-1 : ℂ) else 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, pauliSiteN, pauliN]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase k,
        pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j) (x j) (x j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp [pauli1]
    rw [hrest, mul_one]
    cases x k <;> simp [pauli1]
  · simp only [hxy, ↓reduceIte, pauliSiteN, pauliN]
    have hex : ∃ j : Fin 4, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all [pauli1]
    · rw [Function.update_of_ne hjk]; simp [pauli1, hj]

/-- For any diagonal matrix `D` and Pauli word `w`, `Tr(D W) = ∑ x, D x x * pauli4 w x x`. -/
private lemma trace_diag_mul_pauli4 (d : Q4 → ℂ) (w : W4) :
    (Matrix.diagonal d * pauli4 w).trace = ∑ x : Q4, d x * pauli4 w x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Diagonal entry of `pauli4 w` vanishes if any site has `w k = 1` or `w k = 2`. -/
private lemma pauli4_diag_eq_zero_of_xy (w : W4) (k : Fin 4) (hk : w k = 1 ∨ w k = 2) (x : Q4) :
    pauli4 w x x = 0 := by
  unfold pauli4
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rcases hk with h | h <;> cases x k <;> simp [h, pauli1]

/-- **Lemma 1 (Exact algebraic properties of the `++` corner projector `P₀`)**:
1. `P₀` is a rank-4 Hermitian orthoprojector with `hsNormSq P₀ = 4`.
2. `Z₀ + Z₁ = 2 (P₀ - P_{--})`.
3. `P₀` is locally `Z`-aligned with `m(P₀) = (4, 4, 0, 0)`.
4. `Tr(P₀ W) = 0` for every Pauli word `W` of weight `3` or `4`, hence `A₃(P₀) = A₄(P₀) = 0`. -/
theorem cornerP0_properties :
    cornerP0ᴴ = cornerP0 ∧
    cornerP0 * cornerP0 = cornerP0 ∧
    cornerP0.trace = 4 ∧
    hsNormSq cornerP0 = 4 ∧
    pauliSiteN 4 0 3 + pauliSiteN 4 1 3 = (2 : ℂ) • (cornerP0 - cornerPmm) ∧
    (∀ k : Fin 4, (cornerP0 * pauliSiteN 4 k 1).trace = 0 ∧ (cornerP0 * pauliSiteN 4 k 2).trace = 0) ∧
    ((cornerP0 * pauliSiteN 4 0 3).trace).re = 4 ∧
    ((cornerP0 * pauliSiteN 4 1 3).trace).re = 4 ∧
    ((cornerP0 * pauliSiteN 4 2 3).trace).re = 0 ∧
    ((cornerP0 * pauliSiteN 4 3 3).trace).re = 0 ∧
    (∀ w : W4, pauliWeight w = 3 ∨ pauliWeight w = 4 → (cornerP0 * pauli4 w).trace = 0) ∧
    A_sec 3 cornerP0 = 0 ∧
    A_sec 4 cornerP0 = 0 := by
  have hH : cornerP0ᴴ = cornerP0 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp only [cornerP0, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [cornerP0, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
  have hP2 : cornerP0 * cornerP0 = cornerP0 := by
    ext x y
    simp only [cornerP0, Matrix.diagonal_mul_diagonal]
    by_cases hxy : x = y
    · subst hxy; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [hxy]
  have hcard : (Finset.univ.filter (fun x : Q4 => x 0 = false ∧ x 1 = false)).card = 4 := by
    decide
  have hTr : cornerP0.trace = 4 := by
    simp only [cornerP0, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
  have hHS : hsNormSq cornerP0 = 4 := by
    unfold hsNormSq
    have hrow : ∀ x : Q4, ∑ y : Q4, ‖cornerP0 x y‖ ^ 2 =
        if x 0 = false ∧ x 1 = false then (1 : ℝ) else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [cornerP0, Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · intro y _ hy; simp [cornerP0, Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hrow]
    rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
  have hZ01 : pauliSiteN 4 0 3 + pauliSiteN 4 1 3 = (2 : ℂ) • (cornerP0 - cornerPmm) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      pauliSite4_Z_apply, cornerP0, cornerPmm]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      cases x 0 <;> cases x 1 <;> norm_num
    · simp [hxy]
  have halign : ∀ k : Fin 4,
      (cornerP0 * pauliSiteN 4 k 1).trace = 0 ∧ (cornerP0 * pauliSiteN 4 k 2).trace = 0 := by
    intro k
    constructor
    · rw [show pauliSiteN 4 k 1 = pauli4 (Function.update (fun _ => 0) k 1) from rfl,
        cornerP0, trace_diag_mul_pauli4]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pauli4_diag_eq_zero_of_xy _ k (Or.inl (by simp)), mul_zero]
    · rw [show pauliSiteN 4 k 2 = pauli4 (Function.update (fun _ => 0) k 2) from rfl,
        cornerP0, trace_diag_mul_pauli4]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pauli4_diag_eq_zero_of_xy _ k (Or.inr (by simp)), mul_zero]
  have hdiagZ : ∀ k : Fin 4,
      (cornerP0 * pauliSiteN 4 k 3).trace =
        ∑ x : Q4, (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) *
          (if x k then (-1 : ℂ) else 1) := by
    intro k
    rw [show pauliSiteN 4 k 3 = pauli4 (Function.update (fun _ => 0) k 3) from rfl,
      cornerP0, trace_diag_mul_pauli4]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    change pauliN 4 (Function.update (fun _ => 0) k 3) x x = _
    simpa [pauliSiteN] using pauliSite4_Z_apply k x x
  have hm0 : ((cornerP0 * pauliSiteN 4 0 3).trace).re = 4 := by
    rw [hdiagZ 0, Complex.re_sum]
    have hpt : ∀ x : Q4,
        ((if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) *
          (if x 0 then (-1 : ℂ) else 1)).re =
        if x 0 = false ∧ x 1 = false then (1 : ℝ) else 0 := by
      intro x; cases x 0 <;> cases x 1 <;> simp
    simp_rw [hpt]; rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
  have hm1 : ((cornerP0 * pauliSiteN 4 1 3).trace).re = 4 := by
    rw [hdiagZ 1, Complex.re_sum]
    have hpt : ∀ x : Q4,
        ((if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) *
          (if x 1 then (-1 : ℂ) else 1)).re =
        if x 0 = false ∧ x 1 = false then (1 : ℝ) else 0 := by
      intro x; cases x 0 <;> cases x 1 <;> simp
    simp_rw [hpt]; rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
  have hm23 : ∀ k : Fin 4, k = 2 ∨ k = 3 → (cornerP0 * pauliSiteN 4 k 3).trace = 0 := by
    intro k hk
    rw [hdiagZ k]
    let flipK : Q4 ≃ Q4 :=
      { toFun := fun x => Function.update x k !(x k)
        invFun := fun x => Function.update x k !(x k)
        left_inv := fun x => by
          ext j; by_cases h : j = k
          · subst h; simp
          · simp [Function.update_of_ne h]
        right_inv := fun x => by
          ext j; by_cases h : j = k
          · subst h; simp
          · simp [Function.update_of_ne h] }
    have hneg : (∑ x : Q4, (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) *
          (if x k then (-1 : ℂ) else 1)) =
        -(∑ x : Q4, (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) *
          (if x k then (-1 : ℂ) else 1)) := by
      conv_lhs => rw [← Equiv.sum_comp flipK]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      simp only [flipK, Equiv.coe_fn_mk, Function.update_of_ne h0k, Function.update_of_ne h1k,
        Function.update_self]
      cases x k <;> simp
    have hre := congrArg Complex.re hneg
    have him := congrArg Complex.im hneg
    simp only [Complex.neg_re, Complex.neg_im] at hre him
    exact Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
  have hm2 : ((cornerP0 * pauliSiteN 4 2 3).trace).re = 0 := by
    rw [hm23 2 (Or.inl rfl)]; simp
  have hm3 : ((cornerP0 * pauliSiteN 4 3 3).trace).re = 0 := by
    rw [hm23 3 (Or.inr rfl)]; simp
  have hwt34 : ∀ w : W4, pauliWeight w = 3 ∨ pauliWeight w = 4 →
      (cornerP0 * pauli4 w).trace = 0 := by
    intro w hwt
    rw [cornerP0, trace_diag_mul_pauli4]
    by_cases hxy : ∃ k : Fin 4, w k = 1 ∨ w k = 2
    · rcases hxy with ⟨k, hk⟩
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pauli4_diag_eq_zero_of_xy w k hk x, mul_zero]
    · push Not at hxy
      have h23 : w 2 = 3 ∨ w 3 = 3 := by
        by_contra hnone
        push Not at hnone
        have h20 : w 2 = 0 := by
          have := (w 2).isLt; have := hxy 2; omega
        have h30 : w 3 = 0 := by
          have := (w 3).isLt; have := hxy 3; omega
        have hsub : Finset.univ.filter (fun k : Fin 4 => w k ≠ 0) ⊆ ({0, 1} : Finset (Fin 4)) := by
          intro k hk
          have hkne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
          fin_cases k
          · simp
          · simp
          · exact absurd h20 hkne
          · exact absurd h30 hkne
        have hle : pauliWeight w ≤ 2 := by
          unfold pauliWeight
          exact le_trans (Finset.card_le_card hsub) (by decide)
        omega
      obtain ⟨k, hk23, hwk⟩ : ∃ k : Fin 4, (k = 2 ∨ k = 3) ∧ w k = 3 := by
        rcases h23 with h2 | h3
        · exact ⟨2, Or.inl rfl, h2⟩
        · exact ⟨3, Or.inr rfl, h3⟩
      let flipK : Q4 ≃ Q4 :=
        { toFun := fun x => Function.update x k !(x k)
          invFun := fun x => Function.update x k !(x k)
          left_inv := fun x => by
            ext j; by_cases h : j = k
            · subst h; simp
            · simp [Function.update_of_ne h]
          right_inv := fun x => by
            ext j; by_cases h : j = k
            · subst h; simp
            · simp [Function.update_of_ne h] }
      have hneg : (∑ x : Q4, (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) * pauli4 w x x) =
          -(∑ x : Q4, (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) * pauli4 w x x) := by
        conv_lhs => rw [← Equiv.sum_comp flipK]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h0k : (0 : Fin 4) ≠ k := by rcases hk23 with rfl | rfl <;> decide
        have h1k : (1 : Fin 4) ≠ k := by rcases hk23 with rfl | rfl <;> decide
        simp only [flipK, Equiv.coe_fn_mk, Function.update_of_ne h0k, Function.update_of_ne h1k]
        have hpneg : pauli4 w (Function.update x k !(x k)) (Function.update x k !(x k)) =
            -pauli4 w x x := by
          unfold pauli4
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase _ (fun j => pauli1 (w j) (x j) (x j)) (Finset.mem_univ k)]
          have hrest : ∏ j ∈ Finset.univ.erase k,
                pauli1 (w j) ((Function.update x k !(x k)) j) ((Function.update x k !(x k)) j) =
              ∏ j ∈ Finset.univ.erase k, pauli1 (w j) (x j) (x j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, hwk]
          cases x k <;> simp [pauli1]
        rw [hpneg]; ring
      have hre := congrArg Complex.re hneg
      have him := congrArg Complex.im hneg
      simp only [Complex.neg_re, Complex.neg_im] at hre him
      exact Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)
  have hA3 : A_sec 3 cornerP0 = 0 := by
    unfold A_sec
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Matrix.trace_mul_comm, hwt34 w (Or.inl (Finset.mem_filter.mp hw).2)]; simp
  have hA4 : A_sec 4 cornerP0 = 0 := by
    unfold A_sec
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Matrix.trace_mul_comm, hwt34 w (Or.inr (Finset.mem_filter.mp hw).2)]; simp
  exact ⟨hH, hP2, hTr, hHS, hZ01, halign, hm0, hm1, hm2, hm3, hwt34, hA3, hA4⟩

/-! ## Section 2: Dimension-Counting Existence of Unit `v ∈ ran P ∩ ker P₀` -/

/-- **Lemma 2 (Existence of a unit vector in `ran P ∩ ker P₀`)**:
For any rank-five Hermitian orthogonal projector `P : M4` (`Pᴴ = P`, `P * P = P`, `Tr P = 5`),
there exists a unit vector `v : Q4 → ℂ` (`∑ x, ‖v x‖² = 1`) such that
`P.mulVec v = v` and `cornerP0.mulVec v = 0`. -/
theorem exists_unit_in_range_inter_ker (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5) :
    ∃ v : Q4 → ℂ, (∑ x : Q4, ‖v x‖ ^ 2 = 1) ∧ P.mulVec v = v ∧ cornerP0.mulVec v = 0 := by
  have hP : P.IsHermitian := hPH
  let U : M4 := (hP.eigenvectorUnitary : M4)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP.eigenvectorUnitary.2
  have hspec : P = U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hP.spectral_theorem
  have hPU : P * U = U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    calc P * U = (U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ) * U :=
          congrArg (· * U) hspec
      _ = U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by rw [hU_left, Matrix.mul_one]
  have hdiag : Uᴴ * P * U = Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    calc Uᴴ * P * U = Uᴴ * (P * U) := by rw [Matrix.mul_assoc]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
          rw [hPU, ← Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by rw [hU_left, Matrix.one_mul]
  have heig01 : ∀ i : Q4, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    intro i
    have hsq : Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) *
        Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) =
        Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) := by
      calc Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) *
            Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ))
          = (Uᴴ * P * U) * (Uᴴ * P * U) := by rw [hdiag]
        _ = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * P * U := by rw [hP2]
        _ = Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) := hdiag
    have hi := congr_fun (congr_fun hsq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hre := congrArg Complex.re hi
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S : Finset Q4 := Finset.univ.filter (fun i : Q4 => hP.eigenvalues i = 1)
  have hScard : S.card = 5 := by
    have htr_eig : P.trace = ∑ i : Q4, (hP.eigenvalues i : ℂ) := by
      calc P.trace = (P * (U * Uᴴ)).trace := by rw [hU_right, Matrix.mul_one]
        _ = (Uᴴ * P * U).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ))).trace := by rw [hdiag]
        _ = ∑ i : Q4, (hP.eigenvalues i : ℂ) := by simp [Matrix.trace]
    have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
    rw [hPtr, h5] at htr_eig
    have hre := congrArg Complex.re htr_eig
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    have hsumS : ∑ i : Q4, hP.eigenvalues i = (S.card : ℝ) := by
      have hite : ∀ i : Q4, hP.eigenvalues i = if hP.eigenvalues i = 1 then (1 : ℝ) else 0 := by
        intro i; rcases heig01 i with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; simp
      rw [Finset.sum_congr rfl fun i _ => hite i, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsumS] at hre
    exact_mod_cast hre.symm
  let C4 : Finset Q4 := Finset.univ.filter (fun x : Q4 => x 0 = false ∧ x 1 = false)
  have hC4card : C4.card = 4 := by decide
  let T : ({i : Q4 // i ∈ S} → ℂ) →ₗ[ℂ] ({x : Q4 // x ∈ C4} → ℂ) :=
    { toFun := fun c x => ∑ i : {i : Q4 // i ∈ S}, U x.1 i.1 * c i
      map_add' := fun c₁ c₂ => by
        ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hbot0 : Module.finrank ℂ (⊥ : Submodule ℂ ({i : Q4 // i ∈ S} → ℂ)) = 0 := by simp
    rw [hbot, hbot0, add_zero] at hrk
    have hle : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ ({x : Q4 // x ∈ C4} → ℂ) :=
      Submodule.finrank_le _
    have hd1 : Module.finrank ℂ ({i : Q4 // i ∈ S} → ℂ) = 5 := by
      rw [Module.finrank_pi, Fintype.card_coe, hScard]
    have hd2 : Module.finrank ℂ ({x : Q4 // x ∈ C4} → ℂ) = 4 := by
      rw [Module.finrank_pi, Fintype.card_coe, hC4card]
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let u : Q4 → ℂ := fun x => ∑ i : {i : Q4 // i ∈ S}, U x i.1 * c i
  have hu_norm : ∑ x : Q4, ‖u x‖ ^ 2 = ∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2 := by
    have hC : ((∑ x : Q4, ‖u x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hsq]
      calc ∑ x : Q4, star (u x) * u x
          = ∑ i : {i : Q4 // i ∈ S}, ∑ j : {i : Q4 // i ∈ S},
              star (c i) * c j * (∑ x : Q4, star (U x i.1) * U x j.1) := by
            have hpt : ∀ x : Q4, star (u x) * u x =
                ∑ i : {i : Q4 // i ∈ S}, ∑ j : {i : Q4 // i ∈ S},
                  star (c i) * c j * (star (U x i.1) * U x j.1) := by
              intro x
              simp only [u, star_sum, star_mul']
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hpt]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = ∑ i : {i : Q4 // i ∈ S}, star (c i) * c i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · have hi := congr_fun (congr_fun hU_left i.1) i.1
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hi
              rw [hi, mul_one]
            · intro j _ hji
              have hij := congr_fun (congr_fun hU_left i.1) j.1
              have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne] at hij
              rw [hij, mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
    exact_mod_cast hC
  have hnorm_pos : 0 < ∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2 := by
    have hex : ∃ i : {i : Q4 // i ∈ S}, c i ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hpos : 0 < ‖c i₀‖ ^ 2 := by positivity
    have hle : ‖c i₀‖ ^ 2 ≤ ∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  set r : ℝ := Real.sqrt (∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let v : Q4 → ℂ := fun x => ((r⁻¹ : ℝ) : ℂ) * u x
  have hv_norm : ∑ x : Q4, ‖v x‖ ^ 2 = 1 := by
    have hpt : ∀ x : Q4, ‖v x‖ ^ 2 = r⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
      intro x
      simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      ring
    simp_rw [hpt, ← Finset.mul_sum, hu_norm]
    have hrsq : r ^ 2 = ∑ i : {i : Q4 // i ∈ S}, ‖c i‖ ^ 2 := Real.sq_sqrt (le_of_lt hnorm_pos)
    rw [← hrsq, inv_pow, inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hr_pos))]
  have hPu : P.mulVec u = u := by
    ext x
    simp only [Matrix.mulVec, dotProduct, u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcol : ∑ y : Q4, P x y * U y i.1 = U x i.1 := by
      have h1 := congr_fun (congr_fun hPU x) i.1
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
      have hi1 : hP.eigenvalues i.1 = 1 := (Finset.mem_filter.mp i.2).2
      rw [hi1] at h1; simpa using h1
    calc ∑ y : Q4, P x y * (U y i.1 * c i)
        = (∑ y : Q4, P x y * U y i.1) * c i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = U x i.1 * c i := by rw [hcol]
  have hPv : P.mulVec v = v := by
    ext x
    have h1 := congr_fun hPu x
    simp only [Matrix.mulVec, dotProduct, v] at h1 ⊢
    calc ∑ y : Q4, P x y * (((r⁻¹ : ℝ) : ℂ) * u y)
        = ((r⁻¹ : ℝ) : ℂ) * ∑ y : Q4, P x y * u y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ((r⁻¹ : ℝ) : ℂ) * u x := by rw [h1]
  have hP0v : cornerP0.mulVec v = 0 := by
    ext x
    simp only [cornerP0, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hx : x 0 = false ∧ x 1 = false
    · simp only [hx.1, hx.2, and_self, ↓reduceIte, one_mul, v]
      have hxC4 : x ∈ C4 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hTx := congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨x, hxC4⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hTx
      change ((r⁻¹ : ℝ) : ℂ) * (∑ i : {i : Q4 // i ∈ S}, U x i.1 * c i) = 0
      rw [hTx, mul_zero]
    · simp [hx]
  exact ⟨v, hv_norm, hPv, hP0v⟩

/-! ## Section 3: Pure-State Complementary Purity and Sector Identities -/

/-- Split `Q4` into site `k` and the complementary 3-qubit configuration `Fin 3 → Bool`. -/
private def splitSiteQ4 (k : Fin 4) : Q4 ≃ Bool × (Fin 3 → Bool) where
  toFun x := (x k, fun j => x (k.succAbove j))
  invFun p := fun i =>
    if h : i = k then p.1
    else p.2 (if hlt : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩)
  left_inv x := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp only [h, ↓reduceDIte]
      have hex : ∃ j : Fin 3, k.succAbove j = i := Fin.exists_succAbove_eq h
      rcases hex with ⟨j, rfl⟩
      congr 1
      revert j; fin_cases k <;> intro j <;> fin_cases j <;> decide
  right_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · simp
    · simp only
      rename_i j
      have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
      simp only [hne, ↓reduceDIte]
      congr 1
      revert j; fin_cases k <;> intro j <;> fin_cases j <;> decide

set_option maxHeartbeats 1600000 in
/-- **Lemma 3 (Pure-state complementary purity and Pauli sector identities)**:
For any four-qubit unit vector `v : Q4 → ℂ` (`∑ x, ‖v x‖² = 1`) and rank-one projector
`R = v v*`:
1. `Rᴴ = R`, `R * R = R`, `R.trace = 1`, `hsNormSq R = 1`, and `A₀(R) = 1`.
2. `A₁(R) ≤ 4` and `A₁(R) + A₃(R) ≤ 8`.
3. `A₃(R) = 12 + A₁(R) - 2 A₂(R)` (from complementary 1- and 3-qubit purity `Tr(ρ_k²) = Tr(ρ_{\k}²)`).
4. `A₄(R) = 9 - A₁(R) - (A₁(R) + A₃(R)) / 2 ≥ 1`. -/
theorem pure_state_complementary_purity (v : Q4 → ℂ) (hv : ∑ x : Q4, ‖v x‖ ^ 2 = 1) :
    let R : M4 := fun x y => v x * star (v y)
    Rᴴ = R ∧ R * R = R ∧ R.trace = 1 ∧ hsNormSq R = 1 ∧
    A_sec 0 R = 1 ∧
    A_sec 1 R ≤ 4 ∧
    A_sec 1 R + A_sec 3 R ≤ 8 ∧
    A_sec 3 R = 12 + A_sec 1 R - 2 * A_sec 2 R ∧
    A_sec 4 R = 9 - A_sec 1 R - (A_sec 1 R + A_sec 3 R) / 2 ∧
    1 ≤ A_sec 4 R := by
  dsimp only
  set R : M4 := fun x y => v x * star (v y)
  have hvC : ∑ x : Q4, star (v x) * v x = (1 : ℂ) := by
    have h1 : ((∑ x : Q4, ‖v x‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by exact_mod_cast hv
    rw [Complex.ofReal_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hRH : Rᴴ = R := by
    ext x y; rw [Matrix.conjTranspose_apply]; dsimp only [R]; rw [star_mul', star_star, mul_comm]
  have hR2 : R * R = R := by
    ext x y
    rw [Matrix.mul_apply]; dsimp only [R]
    calc ∑ z : Q4, (v x * star (v z)) * (v z * star (v y))
        = v x * star (v y) * ∑ z : Q4, star (v z) * v z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = v x * star (v y) := by rw [hvC, mul_one]
  have hRtr : R.trace = 1 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply]; dsimp only [R]
    calc ∑ x : Q4, v x * star (v x) = ∑ x : Q4, star (v x) * v x :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = 1 := hvC
  have hRHS : hsNormSq R = 1 := by
    unfold hsNormSq
    have hpt : ∀ x y : Q4, ‖R x y‖ ^ 2 = ‖v x‖ ^ 2 * ‖v y‖ ^ 2 := fun x y => by
      simp only [R, norm_mul, norm_star]; ring
    simp_rw [hpt, ← Finset.mul_sum, hv, mul_one, hv]
  have hA0 : A_sec 0 R = 1 := by
    unfold A_sec
    have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h; funext k; by_contra hne; exact h trivial hne
      · intro h k _; rw [h]; simp
    rw [hfilt, Finset.sum_singleton]
    have h01 : pauli4 (fun _ => 0) = (1 : M4) := by
      ext x y; by_cases hxy : x = y
      · subst hxy; simp [pauli4, pauli1]
      · simp only [pauli4, Matrix.one_apply, hxy, ↓reduceIte]
        have hex : ∃ k : Fin 4, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])
    rw [h01, Matrix.one_mul, hRtr]; norm_num
  have hsum16 : A_sec 0 R + A_sec 1 R + A_sec 2 R + A_sec 3 R + A_sec 4 R = 16 := by
    have hpars := (pauli4_orthonormal_and_parseval R).2.2.1
    rw [hRHS] at hpars
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hpars
    linarith
  -- Single-qubit Pauli completeness & 3-qubit Pauli completeness
  have hpauli1_comp : ∀ i j i' j' : Bool,
      (∑ a : Fin 4, star (pauli1 a i j) * pauli1 a i' j') =
      if i = i' ∧ j = j' then (2 : ℂ) else 0 := by
    intro i j i' j'
    cases i <;> cases j <;> cases i' <;> cases j' <;>
      simp [Fin.sum_univ_four, pauli1] <;> norm_num
  -- For each site `k`, compute 1-qubit reduced density matrix purity = 3-qubit reduced purity!
  have hsite_ident : ∀ k : Fin 4,
      (∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2) ≤ 2 ∧
      4 * (∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2) =
        ∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0), ‖(R * pauli4 w).trace‖ ^ 2 := by
    intro k
    let e := (splitSiteQ4 k).symm
    let M : Bool → (Fin 3 → Bool) → ℂ := fun b y => v (e (b, y))
    -- 1-qubit reduced density matrix ρ1(a, b) = ∑ y, M a y * star (M b y)
    let rho1 : Matrix Bool Bool ℂ := fun a b => ∑ y : Fin 3 → Bool, M a y * star (M b y)
    -- 3-qubit reduced density matrix ρ3(y, z) = ∑ b, M b y * star (M b z)
    let rho3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := fun y z => ∑ b : Bool, M b y * star (M b z)
    have htr_eq : (∑ a : Bool, ∑ b : Bool, ‖rho1 a b‖ ^ 2) =
        (∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ‖rho3 y z‖ ^ 2) := by
      have hC : ((∑ a : Bool, ∑ b : Bool, ‖rho1 a b‖ ^ 2 : ℝ) : ℂ) =
          ((∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ‖rho3 y z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_sum]
        have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [Complex.ofReal_sum, hsq]
        have hL : ∑ a : Bool, ∑ b : Bool, star (rho1 a b) * rho1 a b =
            ∑ a : Bool, ∑ b : Bool, ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool,
              star (M a y) * M b y * M a z * star (M b z) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [rho1, star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        have hR : ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, star (rho3 y z) * rho3 y z =
            ∑ a : Bool, ∑ b : Bool, ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool,
              star (M a y) * M b y * M a z * star (M b z) := by
          have h1 : ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, star (rho3 y z) * rho3 y z =
              ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ a : Bool, ∑ b : Bool,
                star (M a y) * M a z * M b y * star (M b z) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
            simp only [rho3, star_sum, star_mul', star_star]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [h1]
          have hswap1 : ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ a : Bool, ∑ b : Bool,
                star (M a y) * M a z * M b y * star (M b z) =
              ∑ a : Bool, ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ b : Bool,
                star (M a y) * M a z * M b y * star (M b z) := by
            rw [show (∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ a : Bool, ∑ b : Bool,
                  star (M a y) * M a z * M b y * star (M b z)) =
                ∑ y : Fin 3 → Bool, ∑ a : Bool, ∑ z : Fin 3 → Bool, ∑ b : Bool,
                  star (M a y) * M a z * M b y * star (M b z) from
              Finset.sum_congr rfl fun y _ => Finset.sum_comm]
            exact Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show (∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ b : Bool,
                star (M a y) * M a z * M b y * star (M b z)) =
              ∑ y : Fin 3 → Bool, ∑ b : Bool, ∑ z : Fin 3 → Bool,
                star (M a y) * M a z * M b y * star (M b z) from
            Finset.sum_congr rfl fun y _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
        rw [hL, hR]
      exact_mod_cast hC
    -- 1-qubit purity ≤ 1 by Cauchy-Schwarz on `M`
    have hpur1_le : ∑ a : Bool, ∑ b : Bool, ‖rho1 a b‖ ^ 2 ≤ 1 := by
      have hMnorm : ∑ a : Bool, ∑ y : Fin 3 → Bool, ‖M a y‖ ^ 2 = 1 := by
        have := Equiv.sum_comp e (fun x => ‖v x‖ ^ 2)
        rw [hv, Fintype.sum_prod_type] at this
        exact this
      have hpt : ∀ a b : Bool, ‖rho1 a b‖ ^ 2 ≤
          (∑ y : Fin 3 → Bool, ‖M a y‖ ^ 2) * (∑ y : Fin 3 → Bool, ‖M b y‖ ^ 2) := by
        intro a b
        have h1 : ‖rho1 a b‖ ≤ ∑ y : Fin 3 → Bool, ‖M a y‖ * ‖M b y‖ := by
          calc ‖∑ y : Fin 3 → Bool, M a y * star (M b y)‖
              ≤ ∑ y : Fin 3 → Bool, ‖M a y * star (M b y)‖ := norm_sum_le _ _
            _ = ∑ y : Fin 3 → Bool, ‖M a y‖ * ‖M b y‖ := by
                refine Finset.sum_congr rfl fun y _ => by rw [norm_mul, norm_star]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun y : Fin 3 → Bool => ‖M a y‖) (g := fun y : Fin 3 → Bool => ‖M b y‖)
        have hnn : 0 ≤ ‖rho1 a b‖ := norm_nonneg _
        nlinarith
      calc ∑ a : Bool, ∑ b : Bool, ‖rho1 a b‖ ^ 2
          ≤ ∑ a : Bool, ∑ b : Bool,
              (∑ y : Fin 3 → Bool, ‖M a y‖ ^ 2) * (∑ y : Fin 3 → Bool, ‖M b y‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
        _ = (∑ a : Bool, ∑ y : Fin 3 → Bool, ‖M a y‖ ^ 2) *
            (∑ b : Bool, ∑ y : Fin 3 → Bool, ‖M b y‖ ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = 1 := by rw [hMnorm]; norm_num
    -- 1-qubit Pauli Parseval: ∑ a : Fin 4, ‖Tr(R σ_a^{(k)})‖² = 2 * ∑ a b, ‖rho1 a b‖²
    have hparseval1 : (∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2) =
        2 * ∑ a : Bool, ∑ b : Bool, ‖rho1 a b‖ ^ 2 := by
      have htr1 : ∀ a : Fin 4, (R * pauliSiteN 4 k a).trace = (rho1 * pauli1 a).trace := by
        intro a
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hinner : ∀ x : Bool × (Fin 3 → Bool),
            (∑ z : Q4, R (e x) z * pauliSiteN 4 k a z (e x)) =
            ∑ b : Bool, M x.1 x.2 * star (M b x.2) * pauli1 a b x.1 := by
          intro ⟨b0, y0⟩
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single y0]
          · have hpk : pauliSiteN 4 k a (e (b, y0)) (e (b0, y0)) = pauli1 a b b0 := by
              unfold pauliSiteN pauliN
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
              have hkb : e (b, y0) k = b := by
                have := (splitSiteQ4 k).apply_symm_apply (b, y0)
                exact congrArg Prod.fst this
              have hkb0 : e (b0, y0) k = b0 := by
                have := (splitSiteQ4 k).apply_symm_apply (b0, y0)
                exact congrArg Prod.fst this
              rw [hkb, hkb0]
              have hrest : ∏ j ∈ Finset.univ.erase k,
                  pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a j)
                    (e (b, y0) j) (e (b0, y0) j) = 1 := by
                refine Finset.prod_eq_one fun j hj => ?_
                have hjk : j ≠ k := Finset.ne_of_mem_erase hj
                rw [Function.update_of_ne hjk]
                obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
                have he1 : e (b, y0) (k.succAbove i) = y0 i := by
                  have := congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b, y0))
                  exact congr_fun this i
                have he2 : e (b0, y0) (k.succAbove i) = y0 i := by
                  have := congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b0, y0))
                  exact congr_fun this i
                rw [he1, he2]; cases y0 i <;> simp [pauli1]
              rw [hrest, mul_one]
            rw [hpk]
          · intro y _ hy
            have hzero : pauliSiteN 4 k a (e (b, y)) (e (b0, y0)) = 0 := by
              have hex : ∃ i : Fin 3, y i ≠ y0 i := by
                by_contra hall; push Not at hall; exact hy (funext hall)
              rcases hex with ⟨i, hi⟩
              unfold pauliSiteN pauliN
              refine Finset.prod_eq_zero (Finset.mem_univ (k.succAbove i)) ?_
              rw [Function.update_of_ne (Fin.succAbove_ne k i)]
              have he1 : e (b, y) (k.succAbove i) = y i := by
                have := congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b, y))
                exact congr_fun this i
              have he2 : e (b0, y0) (k.succAbove i) = y0 i := by
                have := congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b0, y0))
                exact congr_fun this i
              rw [he1, he2]; simp [pauli1, hi]
            rw [hzero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ y0) h
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [rho1, Finset.sum_mul]
      simp_rw [htr1]
      have hC : ((∑ a : Fin 4, ‖(rho1 * pauli1 a).trace‖ ^ 2 : ℝ) : ℂ) =
          ((2 * ∑ x : Bool, ∑ y : Bool, ‖rho1 x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
        have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [Complex.ofReal_sum, hsq]
        have htr_exp : ∀ a : Fin 4, (rho1 * pauli1 a).trace =
            ∑ x : Bool, ∑ y : Bool, rho1 x y * pauli1 a y x := fun a => by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        simp_rw [htr_exp]
        calc ∑ a : Fin 4, star (∑ x : Bool, ∑ y : Bool, rho1 x y * pauli1 a y x) *
              (∑ x' : Bool, ∑ y' : Bool, rho1 x' y' * pauli1 a y' x')
            = ∑ x : Bool, ∑ y : Bool, ∑ x' : Bool, ∑ y' : Bool,
                star (rho1 x y) * rho1 x' y' *
                (∑ a : Fin 4, star (pauli1 a y x) * pauli1 a y' x') := by
              have hpt : ∀ a : Fin 4,
                  star (∑ x : Bool, ∑ y : Bool, rho1 x y * pauli1 a y x) *
                  (∑ x' : Bool, ∑ y' : Bool, rho1 x' y' * pauli1 a y' x') =
                  ∑ x : Bool, ∑ y : Bool, ∑ x' : Bool, ∑ y' : Bool,
                    star (rho1 x y) * rho1 x' y' * (star (pauli1 a y x) * pauli1 a y' x') := by
                intro a
                simp only [star_sum, star_mul']
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y' _ => by ring
              simp_rw [hpt]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y' _ => by rw [← Finset.mul_sum]
          _ = 2 * ∑ x : Bool, ∑ y : Bool, star (rho1 x y) * rho1 x y := by
              simp_rw [hpauli1_comp]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single x]
              · rw [Finset.sum_eq_single y]
                · simp [mul_comm]
                · intro y' _ hy'; simp [Ne.symm hy']
                · intro h; exact absurd (Finset.mem_univ y) h
              · intro x' _ hx'
                refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hx']
              · intro h; exact absurd (Finset.mem_univ x) h
      exact_mod_cast hC
    -- 3-qubit Pauli Parseval: ∑_{w : w k = 0} ‖Tr(R W)‖² = 8 * ∑ y z, ‖rho3 y z‖²
    have hparseval3 : (∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0),
          ‖(R * pauli4 w).trace‖ ^ 2) =
        8 * ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ‖rho3 y z‖ ^ 2 := by
      -- Map `w3 : WN 3` to `w : W4` with `w k = 0` and `w (k.succAbove i) = w3 i`
      let insW : WN 3 → W4 := fun w3 j =>
        if h : j = k then 0 else w3 (if hlt : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)
      have hins_k : ∀ w3 : WN 3, insW w3 k = 0 := fun w3 => by simp [insW]
      have hins_succ : ∀ (w3 : WN 3) (i : Fin 3), insW w3 (k.succAbove i) = w3 i := by
        intro w3 i
        have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
        simp only [insW, hne, ↓reduceDIte]
        congr 1; revert i; fin_cases k <;> intro i <;> fin_cases i <;> decide
      have hbij : ∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0), ‖(R * pauli4 w).trace‖ ^ 2 =
          ∑ w3 : WN 3, ‖(rho3 * pauliN 3 w3).trace‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun w3 _ => insW w3) ?_ ?_ ?_ ?_
        · intro w3 _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_k w3⟩
        · intro w3 a w3' b h
          funext i
          have := congr_fun h (k.succAbove i)
          rwa [hins_succ, hins_succ] at this
        · intro w hw
          have hwk0 : w k = 0 := (Finset.mem_filter.mp hw).2
          refine ⟨fun i => w (k.succAbove i), Finset.mem_univ _, ?_⟩
          funext j
          by_cases hjk : j = k
          · subst hjk; exact (hins_k (fun i => w (j.succAbove i))).trans hwk0.symm
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
            exact hins_succ (fun i => w (k.succAbove i)) i
        · intro w3 _
          suffices htr_eq3 : (R * pauli4 (insW w3)).trace = (rho3 * pauliN 3 w3).trace by
            rw [htr_eq3]
          have htr_lhs : (R * pauli4 (insW w3)).trace =
              ∑ x : Q4, ∑ z : Q4, R x z * pauli4 (insW w3) z x := by
            rw [Matrix.trace]; exact Finset.sum_congr rfl fun x _ => Matrix.mul_apply
          have htr_rhs : (rho3 * pauliN 3 w3).trace =
              ∑ y0 : Fin 3 → Bool, ∑ y : Fin 3 → Bool, rho3 y0 y * pauliN 3 w3 y y0 := by
            rw [Matrix.trace]; exact Finset.sum_congr rfl fun y0 _ => Matrix.mul_apply
          rw [htr_lhs, htr_rhs]
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y0 _ => ?_
          have hinner : ∀ b0 : Bool,
              (∑ z : Q4, R (e (b0, y0)) z * pauli4 (insW w3) z (e (b0, y0))) =
              ∑ y : Fin 3 → Bool, M b0 y0 * star (M b0 y) * pauliN 3 w3 y y0 := by
            intro b0
            rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single b0]
            · have hp3 : pauli4 (insW w3) (e (b0, y)) (e (b0, y0)) = pauliN 3 w3 y y0 := by
                unfold pauli4 pauliN
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hins_k]
                have hkb : e (b0, y) k = b0 :=
                  congrArg Prod.fst ((splitSiteQ4 k).apply_symm_apply (b0, y))
                have hkb0 : e (b0, y0) k = b0 :=
                  congrArg Prod.fst ((splitSiteQ4 k).apply_symm_apply (b0, y0))
                rw [hkb, hkb0]
                have h1 : pauli1 0 b0 b0 = 1 := by cases b0 <;> simp [pauli1]
                rw [h1, one_mul]
                symm
                refine Finset.prod_bij (fun i _ => k.succAbove i) ?_ ?_ ?_ ?_
                · intro i _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩
                · intro i₁ _ i₂ _ h; exact Fin.succAbove_right_injective h
                · intro j hj
                  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
                  exact ⟨i, Finset.mem_univ i, rfl⟩
                · intro i _
                  rw [hins_succ]
                  have he1 : e (b0, y) (k.succAbove i) = y i :=
                    congr_fun (congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b0, y))) i
                  have he2 : e (b0, y0) (k.succAbove i) = y0 i :=
                    congr_fun (congrArg Prod.snd ((splitSiteQ4 k).apply_symm_apply (b0, y0))) i
                  rw [he1, he2]
              rw [hp3]
            · intro b _ hb
              have hzero : pauli4 (insW w3) (e (b, y)) (e (b0, y0)) = 0 := by
                unfold pauli4
                refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                rw [hins_k]
                have hkb : e (b, y) k = b :=
                  congrArg Prod.fst ((splitSiteQ4 k).apply_symm_apply (b, y))
                have hkb0 : e (b0, y0) k = b0 :=
                  congrArg Prod.fst ((splitSiteQ4 k).apply_symm_apply (b0, y0))
                rw [hkb, hkb0]; simp [pauli1, hb]
              rw [hzero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ b0) h
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [rho3, Finset.sum_mul]
      rw [hbij]
      -- Now apply 3-qubit Pauli Parseval directly
      have hC : ((∑ w3 : WN 3, ‖(rho3 * pauliN 3 w3).trace‖ ^ 2 : ℝ) : ℂ) =
          ((8 * ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ‖rho3 y z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
        have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [Complex.ofReal_sum, hsq]
        have htr_exp : ∀ w3 : WN 3, (rho3 * pauliN 3 w3).trace =
            ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, rho3 y z * pauliN 3 w3 z y := fun w3 => by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        simp_rw [htr_exp]
        calc ∑ w3 : WN 3,
              star (∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, rho3 y z * pauliN 3 w3 z y) *
              (∑ y' : Fin 3 → Bool, ∑ z' : Fin 3 → Bool, rho3 y' z' * pauliN 3 w3 z' y')
            = ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ y' : Fin 3 → Bool, ∑ z' : Fin 3 → Bool,
                star (rho3 y z) * rho3 y' z' *
                (∑ w3 : WN 3, star (pauliN 3 w3 z y) * pauliN 3 w3 z' y') := by
              have hpt : ∀ w3 : WN 3,
                  star (∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, rho3 y z * pauliN 3 w3 z y) *
                  (∑ y' : Fin 3 → Bool, ∑ z' : Fin 3 → Bool, rho3 y' z' * pauliN 3 w3 z' y') =
                  ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, ∑ y' : Fin 3 → Bool, ∑ z' : Fin 3 → Bool,
                    star (rho3 y z) * rho3 y' z' * (star (pauliN 3 w3 z y) * pauliN 3 w3 z' y') := by
                intro w3
                simp only [star_sum, star_mul']
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z' _ => by ring
              simp_rw [hpt]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z' _ => by rw [← Finset.mul_sum]
          _ = 8 * ∑ y : Fin 3 → Bool, ∑ z : Fin 3 → Bool, star (rho3 y z) * rho3 y z := by
              have hcomp3 : ∀ z y z' y' : Fin 3 → Bool,
                  (∑ w3 : WN 3, star (pauliN 3 w3 z y) * pauliN 3 w3 z' y') =
                  if z = z' ∧ y = y' then (8 : ℂ) else 0 := by
                intro z y z' y'
                unfold pauliN
                have hprod : (∑ w3 : WN 3, star (∏ i : Fin 3, pauli1 (w3 i) (z i) (y i)) *
                    (∏ i : Fin 3, pauli1 (w3 i) (z' i) (y' i))) =
                    ∏ i : Fin 3, ∑ a : Fin 4, star (pauli1 a (z i) (y i)) * pauli1 a (z' i) (y' i) := by
                  rw [Fintype.prod_sum]
                  refine Finset.sum_congr rfl fun w3 _ => by rw [star_prod, ← Finset.prod_mul_distrib]
                rw [hprod]
                simp_rw [hpauli1_comp]
                by_cases h : z = z' ∧ y = y'
                · rcases h with ⟨rfl, rfl⟩; norm_num
                · simp only [h, ↓reduceIte]
                  have hex : ∃ i : Fin 3, ¬ (z i = z' i ∧ y i = y' i) := by
                    by_contra hall; push Not at hall
                    exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
                  rcases hex with ⟨i, hi⟩
                  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
              simp_rw [hcomp3]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single z]
                · simp [mul_comm]
                · intro z' _ hz'; simp [Ne.symm hz']
                · intro h; exact absurd (Finset.mem_univ z) h
              · intro y' _ hy'
                refine Finset.sum_eq_zero fun z' _ => by simp [Ne.symm hy']
              · intro h; exact absurd (Finset.mem_univ y) h
      exact_mod_cast hC
    exact ⟨by linarith, by linarith⟩
  -- Deduce `A₁(R) ≤ 4` and `A₃(R) = 12 + A₁(R) - 2 A₂(R)` by summing over `k : Fin 4`
  have hsum_sites : ∑ k : Fin 4, ∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2 =
      4 + A_sec 1 R := by
    have hsplit : ∀ k : Fin 4,
        ∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2 =
        1 + (‖(R * pauliSiteN 4 k 1).trace‖ ^ 2 +
             ‖(R * pauliSiteN 4 k 2).trace‖ ^ 2 +
             ‖(R * pauliSiteN 4 k 3).trace‖ ^ 2) := by
      intro k
      rw [Fin.sum_univ_four]
      have h0 : pauliSiteN 4 k 0 = (1 : M4) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; simp [pauliSiteN, pauliN, pauli1]
        · simp only [pauliSiteN, pauliN, Matrix.one_apply, hxy, ↓reduceIte]
          have hex : ∃ j : Fin 4, x j ≠ y j := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨j, hj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          by_cases hjk : j = k
          · subst hjk; simp [pauli1, hj]
          · simp [Function.update_of_ne hjk, pauli1, hj]
      rw [h0, Matrix.mul_one, hRtr]; norm_num; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h4 : ∑ _k : Fin 4, (1 : ℝ) = 4 := by norm_num
    rw [h4]
    congr 1
    -- Show ∑ k, (|Tr(R X_k)|² + |Tr(R Y_k)|² + |Tr(R Z_k)|²) = A_sec 1 R
    unfold A_sec
    let f : Fin 4 × Fin 3 → W4 := fun p => Function.update (fun _ => 0) p.1 ⟨p.2.1 + 1, by omega⟩
    have hcard_eq : (∑ k : Fin 4,
        (‖(R * pauliSiteN 4 k 1).trace‖ ^ 2 +
         ‖(R * pauliSiteN 4 k 2).trace‖ ^ 2 +
         ‖(R * pauliSiteN 4 k 3).trace‖ ^ 2)) =
        ∑ p : Fin 4 × Fin 3, ‖(pauli4 (f p) * R).trace‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_three]
      simp only [f, pauliSiteN, Matrix.trace_mul_comm R]
      rfl
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hcard_eq]
    refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold pauliWeight
      have hfilt : Finset.univ.filter (fun j : Fin 4 => f p j ≠ 0) = {p.1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
        by_cases hjk : j = p.1
        · subst hjk
          simp only [Function.update_self, iff_true]
          intro h0; have := congrArg Fin.val h0; dsimp only at this; omega
        · simp [hjk]
      rw [hfilt, Finset.card_singleton]
    · intro p _ q _ h
      by_cases hpq : p.1 = q.1
      · have h1 := congr_fun h p.1
        simp only [f, hpq, Function.update_self] at h1
        have h2 : p.2 = q.2 := by
          apply Fin.ext
          have := congrArg Fin.val h1; dsimp only at this; omega
        exact Prod.ext hpq h2
      · have h1 := congr_fun h p.1
        simp only [f, Function.update_self, Function.update_of_ne hpq] at h1
        have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · intro w hw
      have hwt1 : (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).card = 1 :=
        (Finset.mem_filter.mp hw).2
      rcases Finset.card_eq_one.mp hwt1 with ⟨k, hk⟩
      have hwk : w k ≠ 0 := by
        have hkmem : k ∈ Finset.univ.filter (fun k : Fin 4 => w k ≠ 0) := by
          rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp hkmem).2
      have hwk_pos : 0 < (w k).1 := by
        by_contra h0; exact hwk (Fin.ext (by omega))
      refine ⟨(k, ⟨(w k).1 - 1, by have := (w k).isLt; omega⟩), Finset.mem_univ _, ?_⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp only [f, Function.update_self]; omega
      · simp only [f, Function.update_of_ne hjk]
        by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => hne (congrArg Fin.val h0.symm)⟩
        rw [hk, Finset.mem_singleton] at this
        exact hjk this
    · intro p _; rfl
  have hA1_le4 : A_sec 1 R ≤ 4 := by
    have hle : ∑ k : Fin 4, ∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2 ≤ ∑ _k : Fin 4, (2 : ℝ) :=
      Finset.sum_le_sum fun k _ => (hsite_ident k).1
    rw [hsum_sites] at hle
    norm_num at hle; linarith
  have hsum_comp : ∑ k : Fin 4,
      ∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0), ‖(R * pauli4 w).trace‖ ^ 2 =
      4 * A_sec 0 R + 3 * A_sec 1 R + 2 * A_sec 2 R + A_sec 3 R := by
    have hswap : (∑ k : Fin 4,
        ∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0), ‖(R * pauli4 w).trace‖ ^ 2) =
        ∑ w : W4, ((4 - pauliWeight w : ℕ) : ℝ) * ‖(pauli4 w * R).trace‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.trace_mul_comm R (pauli4 w)]
      have hcnt : (∑ k : Fin 4, if w k = 0 then ‖(pauli4 w * R).trace‖ ^ 2 else 0) =
          ((Finset.univ.filter (fun k : Fin 4 => w k = 0)).card : ℝ) * ‖(pauli4 w * R).trace‖ ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcnt]
      congr 1
      have hpart : (Finset.univ.filter (fun k : Fin 4 => w k = 0)).card + pauliWeight w = 4 := by
        unfold pauliWeight
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hU : Finset.univ.filter (fun k : Fin 4 => w k = 0) ∪
            Finset.univ.filter (fun k : Fin 4 => w k ≠ 0) = Finset.univ := by
          ext k; simp [em]
        rw [hU]; simp
      exact_mod_cast (show (Finset.univ.filter (fun k : Fin 4 => w k = 0)).card = 4 - pauliWeight w by omega)
    rw [hswap]
    have hpartW : ∑ w : W4, ((4 - pauliWeight w : ℕ) : ℝ) * ‖(pauli4 w * R).trace‖ ^ 2 =
        ∑ j ∈ Finset.range 5, ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = j),
          ((4 - pauliWeight w : ℕ) : ℝ) * ‖(pauli4 w * R).trace‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pauliWeight) (t := Finset.range 5)]
      intro w _
      rw [Finset.mem_range]
      have hle : pauliWeight w ≤ 4 := by
        unfold pauliWeight
        exact le_trans (Finset.card_le_univ _) (by simp)
      omega
    rw [hpartW]
    have hterm : ∀ j ∈ Finset.range 5,
        ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = j),
          ((4 - pauliWeight w : ℕ) : ℝ) * ‖(pauli4 w * R).trace‖ ^ 2 =
        ((4 - j : ℕ) : ℝ) * A_sec j R := by
      intro j _
      unfold A_sec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hA3_id : A_sec 3 R = 12 + A_sec 1 R - 2 * A_sec 2 R := by
    have hsum4 : 4 * (∑ k : Fin 4, ∑ a : Fin 4, ‖(R * pauliSiteN 4 k a).trace‖ ^ 2) =
        ∑ k : Fin 4, ∑ w ∈ Finset.univ.filter (fun w : W4 => w k = 0), ‖(R * pauli4 w).trace‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (hsite_ident k).2
    rw [hsum_sites, hsum_comp, hA0] at hsum4
    linarith
  -- Odd sector bound `A₁(R) + A₃(R) ≤ 8` from `spinflip_odd_pauli_expansion`
  have hO_le8 : A_sec 1 R + A_sec 3 R ≤ 8 := by
    have hexp := spinflip_odd_pauli_expansion R hRH hR2
    -- `4 * O_secN 4 R = 16 * hsNormSqN 4 (R - spinFlipN 4 R)`? Let's use `spinFlipN` directly:
    -- `hsNormSqN 4 (R - R̃) = (4 / 16) * O_secN 4 R`? Wait: check factor!
    -- `‖R - R̃‖_F² = (1/16) ∑_w |Tr((R - R̃) W)|² = (1/16) * 4 * O(R) = O(R) / 4`.
    -- And `‖R - R̃‖_F² = Tr(R²) + Tr(R̃²) - 2 Re Tr(R R̃) = 2 - 2 Re Tr(R R̃) ≤ 2`!
    -- Because `Tr(R R̃) = ∑_{x,y} v x * star (v y) * (Y v*)(y) * star ((Y v*)(x)) = |∑_x star (v x) * (Y v*)(x)|² ≥ 0`!
    have hRRt_nn : 0 ≤ ((R * spinFlipN 4 R).trace).re := by
      -- For `R = v v*` and `R̃ = Y Rᵀ Y = w w*` with `w = Y.mulVec (star v)`:
      let w : Q4 → ℂ := (Y_all 4).mulVec (fun x => star (v x))
      have hRt_eq : spinFlipN 4 R = fun x y => w x * star (w y) := by
        ext x y
        simp only [spinFlipN, Matrix.mul_apply, R, w, Matrix.mulVec, dotProduct]
        have hY_herm : ∀ a b : Q4, star (Y_all 4 a b) = Y_all 4 b a := fun a b => by
          have := congr_fun (congr_fun (pauliN_herm 4 (fun _ => 2)) b) a
          simpa [Y_all, Matrix.conjTranspose_apply] using this
        calc ∑ z : Q4, (∑ u : Q4, Y_all 4 x u * (v z * star (v u))) * Y_all 4 z y
            = (∑ u : Q4, Y_all 4 x u * star (v u)) * (∑ z : Q4, v z * Y_all 4 z y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = (∑ u : Q4, Y_all 4 x u * star (v u)) * star (∑ z : Q4, Y_all 4 y z * star (v z)) := by
              congr 1; simp only [star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun z _ => by rw [hY_herm y z, mul_comm]
      have htr_sq : (R * spinFlipN 4 R).trace =
          (∑ x : Q4, star (v x) * w x) * star (∑ x : Q4, star (v x) * w x) := by
        let W : M4 := fun x y => w x * star (w y)
        have hRt_eq' : spinFlipN 4 R = W := hRt_eq
        rw [Matrix.trace, hRt_eq']
        have hstep : ∑ x : Q4, (R * W) x x =
            ∑ x : Q4, ∑ y : Q4, (v x * star (v y)) * (w y * star (w x)) :=
          Finset.sum_congr rfl fun x _ => Matrix.mul_apply
        change ∑ x : Q4, (R * W) x x = _
        rw [hstep, star_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [star_mul', star_star]; ring
      rw [htr_sq, Complex.star_def, Complex.mul_conj]
      simpa using Complex.normSq_nonneg (∑ x : Q4, star (v x) * w x)
    have hnorm_diff : hsNormSqN 4 (R - spinFlipN 4 R) ≤ 2 := by
      have hRtH : (spinFlipN 4 R)ᴴ = spinFlipN 4 R := hexp.1.1
      have hRt2 : spinFlipN 4 R * spinFlipN 4 R = spinFlipN 4 R := hexp.1.2.1
      have hRtTr : (spinFlipN 4 R).trace = 1 := by rw [hexp.1.2.2, hRtr]
      have hC : ((hsNormSqN 4 (R - spinFlipN 4 R) : ℝ) : ℂ) =
          ((R - spinFlipN 4 R)ᴴ * (R - spinFlipN 4 R)).trace := by
        unfold hsNormSqN
        rw [Complex.ofReal_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have htr_exp : ((R - spinFlipN 4 R)ᴴ * (R - spinFlipN 4 R)).trace =
          2 - 2 * (R * spinFlipN 4 R).trace := by
        rw [Matrix.conjTranspose_sub, hRH, hRtH, sub_mul, mul_sub, mul_sub, hR2, hRt2,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hRtr, hRtTr,
          Matrix.trace_mul_comm (spinFlipN 4 R) R]
        ring
      rw [htr_exp] at hC
      have hre := congrArg Complex.re hC
      simp at hre
      linarith
    -- Relate `hsNormSqN 4 (R - spinFlipN 4 R)` to `O_secN 4 R` via `pauli4_orthonormal_and_parseval`:
    -- Wait: `pauli4_orthonormal_and_parseval (R - spinFlipN 4 R)` gives
    -- `16 * hsNormSq (R - spinFlipN 4 R) = ∑_{j=0}^4 A_sec j (R - spinFlipN 4 R)`.
    -- And for odd weight `w`, `Tr((R - R̃) W) = 2 Tr(R W)`!
    have hparseval_diff := (pauli4_orthonormal_and_parseval (R - spinFlipN 4 R)).2.2.1
    have hodd_double : ∀ w : W4, Odd (pauliWeight w) →
        ((R - spinFlipN 4 R) * pauli4 w).trace = 2 * (R * pauli4 w).trace := by
      intro w hw
      have hsp : (spinFlipN 4 R * pauli4 w).trace = -(R * pauli4 w).trace := by
        -- `Tr(Y Rᵀ Y W) = Tr(Rᵀ (Y W Y)) = Tr(R (Y W Y)ᵀ) = Tr(R (Y Wᵀ Y))`!
        have hWsp : Y_all 4 * (pauli4 w)ᵀ * Y_all 4 = (-1 : ℂ) • pauli4 w := by
          -- use `pauli1_Y_trans_Y` via `spinFlipN`!
          have h1 : ∀ a : Fin 4, pauli1 2 * (pauli1 a)ᵀ * pauli1 2 =
              (if a = 0 then (1 : ℂ) else -1) • pauli1 a := by
            intro a; fin_cases a <;> ext i j <;>
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
                Fintype.sum_bool] <;> cases i <;> cases j <;> simp [pauli1]
          have htrans : (pauli4 w)ᵀ = fun x y => ∏ k : Fin 4, (pauli1 (w k))ᵀ (x k) (y k) := by
            ext x y; simp [pauli4, Matrix.transpose_apply]
          have hmul1 : Y_all 4 * (pauli4 w)ᵀ =
              fun x y => ∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (y k) := by
            ext x y; rw [Matrix.mul_apply, htrans]; unfold Y_all pauliN
            simp only [Matrix.mul_apply]; rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun z _ => by rw [Finset.prod_mul_distrib]
          ext x y; rw [Matrix.mul_apply, hmul1]; unfold Y_all pauliN
          have hprod : (∑ z : Q4, (∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (z k)) *
              (∏ k : Fin 4, pauli1 2 (z k) (y k))) =
              ∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ * pauli1 2) (x k) (y k) := by
            simp only [Matrix.mul_apply]; rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun z _ => by rw [← Finset.prod_mul_distrib]
          rw [hprod]
          simp_rw [h1, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
          have hsign : (∏ k : Fin 4, if w k = 0 then (1 : ℂ) else -1) = -1 := by
            have h2 : (∏ k : Fin 4, if w k = 0 then (1 : ℂ) else -1) = (-1 : ℂ) ^ pauliWeight w := by
              unfold pauliWeight
              rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
            rw [h2, Odd.neg_one_pow hw]
          rw [hsign]; rfl
        calc (spinFlipN 4 R * pauli4 w).trace
            = (Y_all 4 * Rᵀ * Y_all 4 * pauli4 w).trace := rfl
          _ = (Rᵀ * (Y_all 4 * pauli4 w * Y_all 4)).trace := by
              rw [Matrix.mul_assoc (Y_all 4) Rᵀ, Matrix.mul_assoc (Y_all 4),
                Matrix.trace_mul_comm (Y_all 4), ← Matrix.mul_assoc, Matrix.mul_assoc Rᵀ]
          _ = ((Rᵀ * (Y_all 4 * pauli4 w * Y_all 4))ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = ((Y_all 4 * pauli4 w * Y_all 4)ᵀ * R).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = ((Y_all 4)ᵀ * (pauli4 w)ᵀ * (Y_all 4)ᵀ * R).trace := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (Y_all 4 * (pauli4 w)ᵀ * Y_all 4 * R).trace := by
              -- `(Y_all 4)ᵀ = Y_all 4` since `Y^{⊗4}` has 4 factors of `Y` and `Yᵀ = -Y`, `(-1)^4 = 1`!
              have hYt : (Y_all 4)ᵀ = Y_all 4 := by
                ext x y; simp only [Matrix.transpose_apply, Y_all, pauliN]
                have h1 : ∀ k : Fin 4, pauli1 2 (y k) (x k) = -pauli1 2 (x k) (y k) := by
                  intro k; cases x k <;> cases y k <;> simp [pauli1]
                simp_rw [h1, Finset.prod_neg]; norm_num
              rw [hYt]
          _ = (((-1 : ℂ) • pauli4 w) * R).trace := by rw [hWsp]
          _ = -(R * pauli4 w).trace := by
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]; ring
      rw [sub_mul, Matrix.trace_sub, hsp]; ring
    have hA1_diff : A_sec 1 (R - spinFlipN 4 R) = 4 * A_sec 1 R := by
      unfold A_sec; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Matrix.trace_mul_comm, hodd_double w (by rw [(Finset.mem_filter.mp hw).2]; decide),
        Matrix.trace_mul_comm, norm_mul, Complex.norm_ofNat]; ring
    have hA3_diff : A_sec 3 (R - spinFlipN 4 R) = 4 * A_sec 3 R := by
      unfold A_sec; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Matrix.trace_mul_comm, hodd_double w (by rw [(Finset.mem_filter.mp hw).2]; decide),
        Matrix.trace_mul_comm, norm_mul, Complex.norm_ofNat]; ring
    have hnn0 : 0 ≤ A_sec 0 (R - spinFlipN 4 R) := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ A_sec 2 (R - spinFlipN 4 R) := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn4 : 0 ≤ A_sec 4 (R - spinFlipN 4 R) := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hparseval_diff
    have hhs_eq : hsNormSq (R - spinFlipN 4 R) = hsNormSqN 4 (R - spinFlipN 4 R) := rfl
    rw [hhs_eq, hA1_diff, hA3_diff] at hparseval_diff
    linarith
  have hA4_id : A_sec 4 R = 9 - A_sec 1 R - (A_sec 1 R + A_sec 3 R) / 2 := by
    linarith [hsum16, hA0, hA3_id]
  have hA4_ge1 : 1 ≤ A_sec 4 R := by linarith [hA4_id, hA1_le4, hO_le8]
  exact ⟨hRH, hR2, hRtr, hRHS, hA0, hA1_le4, hO_le8, hA3_id, hA4_id, hA4_ge1⟩

/-! ## Section 4: Theorem 1 (Rank-Five Corner Compression) -/

/-- `L²` triangle inequality for finite sums of complex norms:
`√(∑_{w ∈ S} ‖a w - b w‖²) ≤ √(∑_{w ∈ S} ‖a w‖²) + √(∑_{w ∈ S} ‖b w‖²)`. -/
private lemma sqrt_sum_norm_sub_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    Real.sqrt (∑ w ∈ S, ‖a w - b w‖ ^ 2) ≤
      Real.sqrt (∑ w ∈ S, ‖a w‖ ^ 2) + Real.sqrt (∑ w ∈ S, ‖b w‖ ^ 2) := by
  have hA_nn : 0 ≤ ∑ w ∈ S, ‖a w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ w ∈ S, ‖b w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR_nn : 0 ≤ Real.sqrt (∑ w ∈ S, ‖a w‖ ^ 2) + Real.sqrt (∑ w ∈ S, ‖b w‖ ^ 2) := by positivity
  rw [← Real.sqrt_sq hR_nn]
  apply Real.sqrt_le_sqrt
  have hpt : ∀ w ∈ S, ‖a w - b w‖ ^ 2 ≤ ‖a w‖ ^ 2 + 2 * (‖a w‖ * ‖b w‖) + ‖b w‖ ^ 2 := by
    intro w _
    have htri : ‖a w - b w‖ ≤ ‖a w‖ + ‖b w‖ := norm_sub_le (a w) (b w)
    have h0 : 0 ≤ ‖a w - b w‖ := norm_nonneg _
    nlinarith
  have hsum_le : ∑ w ∈ S, ‖a w - b w‖ ^ 2 ≤
      (∑ w ∈ S, ‖a w‖ ^ 2) + 2 * (∑ w ∈ S, ‖a w‖ * ‖b w‖) + (∑ w ∈ S, ‖b w‖ ^ 2) := by
    calc ∑ w ∈ S, ‖a w - b w‖ ^ 2
        ≤ ∑ w ∈ S, (‖a w‖ ^ 2 + 2 * (‖a w‖ * ‖b w‖) + ‖b w‖ ^ 2) := Finset.sum_le_sum hpt
      _ = (∑ w ∈ S, ‖a w‖ ^ 2) + 2 * (∑ w ∈ S, ‖a w‖ * ‖b w‖) + (∑ w ∈ S, ‖b w‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun w => ‖a w‖) (fun w => ‖b w‖)
  have hcross : ∑ w ∈ S, ‖a w‖ * ‖b w‖ ≤
      Real.sqrt (∑ w ∈ S, ‖a w‖ ^ 2) * Real.sqrt (∑ w ∈ S, ‖b w‖ ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq_rhs : (Real.sqrt (∑ w ∈ S, ‖a w‖ ^ 2) + Real.sqrt (∑ w ∈ S, ‖b w‖ ^ 2)) ^ 2 =
      (∑ w ∈ S, ‖a w‖ ^ 2) + 2 * (Real.sqrt (∑ w ∈ S, ‖a w‖ ^ 2) * Real.sqrt (∑ w ∈ S, ‖b w‖ ^ 2)) +
      (∑ w ∈ S, ‖b w‖ ^ 2) := by
    rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
  linarith

/-- For any Hermitian orthogonal projector `P`, `0 ≤ ((P * cornerPmm).trace).re`. -/
private lemma trace_mul_cornerPmm_nonneg (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) :
    0 ≤ ((P * cornerPmm).trace).re := by
  have hdiag_nn : ∀ x : Q4, 0 ≤ (P x x).re := by
    intro x
    have hx := congr_fun (congr_fun hP2 x) x
    rw [Matrix.mul_apply] at hx
    have hre := congrArg Complex.re hx.symm
    rw [Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_nonneg fun y _ => ?_
    have hsym : P y x = star (P x y) := by
      have := congr_fun (congr_fun hPH y) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, Complex.star_def, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (P x y)
  rw [Matrix.trace_mul_comm, cornerPmm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · simpa using hdiag_nn x
  · simp

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Rank-five corner compression, Paper Eq. (1))**:
Let `P : M4` be a rank-five locally `Z`-aligned Hermitian orthogonal projector with
`m_k = Re Tr(P Z_k)`, `s = m_0 + m_1`, `E = 4 √(8 - s)`,
`z = √((m_0 - 4)² + (m_1 - 4)² + m_2² + m_3²)`,
`U_o = min 8 ((√(z² + A₃(P)) + E)²)`, and `U_1 = min 4 (min U_o ((z + E)²))`.
Then `s ≤ 8` and
`√(A₄(P)) ≥ max 0 (√(max 1 (9 - U_1 - U_o / 2)) - E)`. -/
theorem thm1_rank_five_corner_compression (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    let s : ℝ := m 0 + m 1
    let E : ℝ := 4 * Real.sqrt (8 - s)
    let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
    let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + E) ^ 2)
    let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
    s ≤ 8 ∧ max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ Real.sqrt (A_sec 4 P) := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  set s : ℝ := m 0 + m 1
  set E : ℝ := 4 * Real.sqrt (8 - s)
  set z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
  set U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + E) ^ 2)
  set U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
  have hc0 := cornerP0_properties
  -- Bound `p_+ = Re Tr(P P₀)`: `s = 2 p_+ - 2 p_{--} ≤ 2 p_+ ≤ 8`
  have hp_rel : s = 2 * ((P * cornerP0).trace).re - 2 * ((P * cornerPmm).trace).re := by
    have h1 : (P * (pauliSiteN 4 0 3 + pauliSiteN 4 1 3)).trace =
        ((2 : ℝ) : ℂ) * ((P * cornerP0).trace - (P * cornerPmm).trace) := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [← h2, hc0.2.2.2.2.1, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_sub, Matrix.trace_sub]
    rw [mul_add, Matrix.trace_add] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re] at hre
    dsimp only [s, m]
    linarith
  have hpmm_nn : 0 ≤ ((P * cornerPmm).trace).re := trace_mul_cornerPmm_nonneg P hPH hP2
  have hp0_le4 : ((P * cornerP0).trace).re ≤ 4 := by
    have hdiag_le1 : ∀ x : Q4, (P x x).re ≤ 1 := by
      intro x
      have hx := congr_fun (congr_fun hP2 x) x
      rw [Matrix.mul_apply] at hx
      have hre := congrArg Complex.re hx.symm
      rw [Complex.re_sum] at hre
      have hsym : ∀ y : Q4, P x y * P y x = ((‖P x y‖ ^ 2 : ℝ) : ℂ) := fun y => by
        have h1 := congr_fun (congr_fun hPH y) x
        simp only [Matrix.conjTranspose_apply] at h1
        rw [← h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hsym, Complex.ofReal_re] at hre
      have hle : ‖P x x‖ ^ 2 ≤ ∑ y : Q4, ‖P x y‖ ^ 2 :=
        Finset.single_le_sum (f := fun y => ‖P x y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      have hre_le : (P x x).re ^ 2 ≤ ‖P x x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      nlinarith
    rw [Matrix.trace_mul_comm, cornerP0]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    rw [Complex.re_sum]
    have hle : ∑ x : Q4, ((if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) * P x x).re ≤
        ∑ x : Q4, if x 0 = false ∧ x 1 = false then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · simpa using hdiag_le1 x
      · simp
    have hcard4 : (∑ x : Q4, if x 0 = false ∧ x 1 = false then (1 : ℝ) else 0) = 4 := by
      rw [← Finset.sum_filter, Finset.sum_const]
      have : (Finset.univ.filter (fun x : Q4 => x 0 = false ∧ x 1 = false)).card = 4 := by decide
      rw [this]; norm_num
    linarith
  have hs_le8 : s ≤ 8 := by linarith
  refine ⟨hs_le8, ?_⟩
  -- Pick unit `v ∈ ran P ∩ ker P₀`
  obtain ⟨v, hv_norm, hPv, hP0v⟩ := exists_unit_in_range_inter_ker P hPH hP2 hPtr
  let R : M4 := fun x y => v x * star (v y)
  have hR := pure_state_complementary_purity v hv_norm
  dsimp only at hR
  have hRH : Rᴴ = R := hR.1
  have hR2 : R * R = R := hR.2.1
  have hRtr : R.trace = 1 := hR.2.2.1
  have hPR : P * R = R := by
    ext x y
    rw [Matrix.mul_apply]; dsimp only [R]
    have h1 := congr_fun hPv x
    simp only [Matrix.mulVec, dotProduct] at h1
    calc ∑ z : Q4, P x z * (v z * star (v y))
        = (∑ z : Q4, P x z * v z) * star (v y) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = v x * star (v y) := by rw [h1]
  have hRP : R * P = R := by
    calc R * P = Rᴴ * Pᴴ := by rw [hR.1, hPH]
      _ = (P * R)ᴴ := (Matrix.conjTranspose_mul P R).symm
      _ = Rᴴ := by rw [hPR]
      _ = R := hR.1
  have hP0R : cornerP0 * R = 0 := by
    ext x y
    rw [Matrix.mul_apply]; dsimp only [R]; simp only [Matrix.zero_apply]
    have h1 := congr_fun hP0v x
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    calc ∑ z : Q4, cornerP0 x z * (v z * star (v y))
        = (∑ z : Q4, cornerP0 x z * v z) * star (v y) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = 0 := by rw [h1, zero_mul]
  let Q : M4 := P - R
  have hQH : Qᴴ = Q := by simp only [Q, Matrix.conjTranspose_sub, hPH, hRH]
  have hQ2 : Q * Q = Q := by simp only [Q, sub_mul, mul_sub, hP2, hPR, hRP, hR2]; abel
  have hQtr : Q.trace = 4 := by simp only [Q, Matrix.trace_sub, hPtr, hRtr]; norm_num
  have hQP0_tr : (Q * cornerP0).trace = (P * cornerP0).trace := by
    simp only [Q, sub_mul, Matrix.trace_sub]
    have hRP0 : (R * cornerP0).trace = 0 := by
      rw [Matrix.trace_mul_comm, hP0R, Matrix.trace_zero]
    rw [hRP0, sub_zero]
  -- Frobenius distance: `hsNormSq (Q - cornerP0) = 8 - 2 p_+ ≤ 8 - s`
  have hQ_dist : hsNormSq (Q - cornerP0) ≤ 8 - s := by
    have hC : ((hsNormSq (Q - cornerP0) : ℝ) : ℂ) = ((Q - cornerP0)ᴴ * (Q - cornerP0)).trace := by
      unfold hsNormSq
      rw [Complex.ofReal_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have htr_exp : ((Q - cornerP0)ᴴ * (Q - cornerP0)).trace =
        ((8 : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * (P * cornerP0).trace := by
      rw [Matrix.conjTranspose_sub, hQH, hc0.1,
        sub_mul Q cornerP0 (Q - cornerP0),
        mul_sub Q Q cornerP0,
        mul_sub cornerP0 Q cornerP0,
        hQ2, hc0.2.1,
        Matrix.trace_sub (Q - Q * cornerP0) _, Matrix.trace_sub Q _,
        Matrix.trace_sub (cornerP0 * Q) _, hQtr, hc0.2.2.1,
        Matrix.trace_mul_comm cornerP0 Q, hQP0_tr]
      norm_num; ring
    rw [htr_exp] at hC
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_ofReal_mul] at hre
    linarith
  -- Pauli Parseval on `Q - cornerP0`: for any subset `S ⊆ W4`, `√(∑_{w ∈ S} |Tr((Q-P₀)W)|²) ≤ E`
  have hE_bound : ∀ S : Finset W4,
      Real.sqrt (∑ w ∈ S, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2) ≤ E := by
    intro S
    have hpars := (pauli4_orthonormal_and_parseval (Q - cornerP0)).2.2.1
    have htot : ∑ w : W4, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2 =
        16 * hsNormSq (Q - cornerP0) := by
      have hpart : ∑ w : W4, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2 =
          ∑ j ∈ Finset.range 5, A_sec j (Q - cornerP0) := by
        unfold A_sec
        rw [← Finset.sum_fiberwise_of_maps_to (g := pauliWeight) (t := Finset.range 5)]
        intro w _
        rw [Finset.mem_range]
        have hle : pauliWeight w ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
        omega
      rw [hpart, hpars]
    have hle : ∑ w ∈ S, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2 ≤ 16 * (8 - s) := by
      have hsub : ∑ w ∈ S, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2 ≤
          ∑ w : W4, ‖(pauli4 w * (Q - cornerP0)).trace‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      linarith
    have hE_eq : E = Real.sqrt (16 * (8 - s)) := by
      unfold E
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
    rw [hE_eq]
    exact Real.sqrt_le_sqrt hle
  -- Compute `A_sec 1 (P - cornerP0) = z²`
  have hA1_diff : A_sec 1 (P - cornerP0) = z ^ 2 := by
    have halign_diff : ∀ k : Fin 4,
        ((P - cornerP0) * pauliSiteN 4 k 1).trace = 0 ∧
        ((P - cornerP0) * pauliSiteN 4 k 2).trace = 0 := by
      intro k
      constructor
      · rw [sub_mul, Matrix.trace_sub, (halign k).1, (hc0.2.2.2.2.2.1 k).1, sub_self]
      · rw [sub_mul, Matrix.trace_sub, (halign k).2, (hc0.2.2.2.2.2.1 k).2, sub_self]
    have hH_diff : (P - cornerP0)ᴴ = P - cornerP0 := by
      rw [Matrix.conjTranspose_sub, hPH, hc0.1]
    have h1 : A_sec 1 (P - cornerP0) = A_secN 4 1 (P - cornerP0) := by
      unfold A_sec A_secN
      exact Finset.sum_congr rfl fun w _ => by
        rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    rw [h1, A_secN_one_eq_sum_sq (P - cornerP0) hH_diff halign_diff, Fin.sum_univ_four]
    have hre_sub : ∀ k : Fin 4,
        (((P - cornerP0) * pauliSiteN 4 k 3).trace).re =
        m k - ((cornerP0 * pauliSiteN 4 k 3).trace).re := fun k => by
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re]
    simp_rw [hre_sub, hc0.2.2.2.2.2.2.1, hc0.2.2.2.2.2.2.2.1, hc0.2.2.2.2.2.2.2.2.1,
      hc0.2.2.2.2.2.2.2.2.2.1]
    rw [Real.sq_sqrt (by positivity)]
    ring
  -- Helper: `R = (P - cornerP0) - (Q - cornerP0)`
  have hR_eq_sub : R = (P - cornerP0) - (Q - cornerP0) := by simp only [Q]; abel
  -- Triangle inequality on weight 1: `√(A₁(R)) ≤ z + E`
  have hA1R_zE : A_sec 1 R ≤ (z + E) ^ 2 := by
    let S1 := Finset.univ.filter (fun w : W4 => pauliWeight w = 1)
    have htri := sqrt_sum_norm_sub_le S1
      (fun w => (pauli4 w * (P - cornerP0)).trace)
      (fun w => (pauli4 w * (Q - cornerP0)).trace)
    have hL : ∑ w ∈ S1, ‖(pauli4 w * (P - cornerP0)).trace - (pauli4 w * (Q - cornerP0)).trace‖ ^ 2 =
        A_sec 1 R := by
      unfold A_sec
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Matrix.trace_sub, ← mul_sub, ← hR_eq_sub]
    have hP0 : ∑ w ∈ S1, ‖(pauli4 w * (P - cornerP0)).trace‖ ^ 2 = z ^ 2 := by
      simpa [A_sec, S1] using hA1_diff
    rw [hL, hP0, Real.sqrt_sq (Real.sqrt_nonneg _)] at htri
    have hE1 := hE_bound S1
    have hle : Real.sqrt (A_sec 1 R) ≤ z + E := by linarith
    have hA1R_nn : 0 ≤ A_sec 1 R := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rw [Real.mul_self_sqrt hA1R_nn] at hsq
    simpa [sq] using hsq
  -- Triangle inequality on odd weights `{1, 3}`: `A₁(R) + A₃(R) ≤ U_o`
  have hOR_Uo : A_sec 1 R + A_sec 3 R ≤ U_o := by
    refine le_min hR.2.2.2.2.2.2.1 ?_
    let S1 := Finset.univ.filter (fun w : W4 => pauliWeight w = 1)
    let S3 := Finset.univ.filter (fun w : W4 => pauliWeight w = 3)
    have hdisj : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro w h1 h3
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h3).2
      omega
    let Sodd := S1 ∪ S3
    have htri := sqrt_sum_norm_sub_le Sodd
      (fun w => (pauli4 w * (P - cornerP0)).trace)
      (fun w => (pauli4 w * (Q - cornerP0)).trace)
    have hL : ∑ w ∈ Sodd, ‖(pauli4 w * (P - cornerP0)).trace - (pauli4 w * (Q - cornerP0)).trace‖ ^ 2 =
        A_sec 1 R + A_sec 3 R := by
      rw [Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold A_sec
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.trace_sub, ← mul_sub, ← hR_eq_sub]
      · unfold A_sec
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.trace_sub, ← mul_sub, ← hR_eq_sub]
    have hP0_1 : ∑ w ∈ S1, ‖(pauli4 w * (P - cornerP0)).trace‖ ^ 2 = z ^ 2 := by
      simpa [A_sec, S1] using hA1_diff
    have hP0_3 : ∑ w ∈ S3, ‖(pauli4 w * (P - cornerP0)).trace‖ ^ 2 = A_sec 3 P := by
      unfold A_sec
      refine Finset.sum_congr rfl fun w hw => ?_
      have h0 : (pauli4 w * cornerP0).trace = 0 := by
        rw [Matrix.trace_mul_comm]
        exact hc0.2.2.2.2.2.2.2.2.2.2.1 w (Or.inl (Finset.mem_filter.mp hw).2)
      rw [mul_sub, Matrix.trace_sub, h0, sub_zero]
    have hP0 : ∑ w ∈ Sodd, ‖(pauli4 w * (P - cornerP0)).trace‖ ^ 2 = z ^ 2 + A_sec 3 P := by
      rw [Finset.sum_union hdisj, hP0_1, hP0_3]
    rw [hL, hP0] at htri
    have hEo := hE_bound Sodd
    have hle : Real.sqrt (A_sec 1 R + A_sec 3 R) ≤ Real.sqrt (z ^ 2 + A_sec 3 P) + E := by linarith
    have hOR_nn : 0 ≤ A_sec 1 R + A_sec 3 R := by
      apply add_nonneg <;> (unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rw [Real.mul_self_sqrt hOR_nn] at hsq
    simpa [sq] using hsq
  have hA1R_U1 : A_sec 1 R ≤ U_1 := by
    have hA3R_nn : 0 ≤ A_sec 3 R := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_min hR.2.2.2.2.2.1 (le_min (by linarith) hA1R_zE)
  have hA4R_lb : max 1 (9 - U_1 - U_o / 2) ≤ A_sec 4 R := by
    apply max_le hR.2.2.2.2.2.2.2.2.2
    linarith [hR.2.2.2.2.2.2.2.2.1, hA1R_U1, hOR_Uo]
  -- Triangle inequality on weight 4: `√(A₄(R)) ≤ √(A₄(P)) + E`
  let S4 := Finset.univ.filter (fun w : W4 => pauliWeight w = 4)
  have htri4 := sqrt_sum_norm_sub_le S4
    (fun w => (pauli4 w * (P - cornerP0)).trace)
    (fun w => (pauli4 w * (Q - cornerP0)).trace)
  have hL4 : ∑ w ∈ S4, ‖(pauli4 w * (P - cornerP0)).trace - (pauli4 w * (Q - cornerP0)).trace‖ ^ 2 =
      A_sec 4 R := by
    unfold A_sec
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.trace_sub, ← mul_sub, ← hR_eq_sub]
  have hP0_4 : ∑ w ∈ S4, ‖(pauli4 w * (P - cornerP0)).trace‖ ^ 2 = A_sec 4 P := by
    unfold A_sec
    refine Finset.sum_congr rfl fun w hw => ?_
    have h0 : (pauli4 w * cornerP0).trace = 0 := by
      rw [Matrix.trace_mul_comm]
      exact hc0.2.2.2.2.2.2.2.2.2.2.1 w (Or.inr (Finset.mem_filter.mp hw).2)
    rw [mul_sub, Matrix.trace_sub, h0, sub_zero]
  rw [hL4, hP0_4] at htri4
  have hE4 := hE_bound S4
  have hrt_lb : Real.sqrt (max 1 (9 - U_1 - U_o / 2)) ≤ Real.sqrt (A_sec 4 R) :=
    Real.sqrt_le_sqrt hA4R_lb
  exact max_le (Real.sqrt_nonneg _) (by linarith)

/-! ## Section 5: Signed-Permutation Invariance & `BranchParityRigidity` Bridge -/

/-- Signed-permutation equivalence on `Q4` sending `m_k ↦ sgn k * m (π k)`. -/
private def signedPermQ4 (π : Fin 4 ≃ Fin 4) (b : Fin 4 → Bool) : Q4 ≃ Q4 where
  toFun x j := xor (x (π.symm j)) (b (π.symm j))
  invFun y k := xor (y (π k)) (b k)
  left_inv x := by
    ext k; simp only [Equiv.symm_apply_apply]; cases x k <;> cases b k <;> rfl
  right_inv y := by
    ext j; simp only [Equiv.apply_symm_apply]; cases y j <;> cases b (π.symm j) <;> rfl

/-- **Corollary (Signed-permutation version of Theorem 1)**:
For any permutation `π : Fin 4 ≃ Fin 4` and sign vector `sgn : Fin 4 → ℝ` (`±1`),
Theorem 1 holds for the ordered nonnegative biases `m_ord k = sgn k * Re Tr(P Z_{π k})`. -/
theorem thm1_corner_compression_permuted (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (π : Fin 4 ≃ Fin 4) (sgn : Fin 4 → ℝ) (hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1) :
    let m : Fin 4 → ℝ := fun k => sgn k * ((P * pauliSiteN 4 (π k) 3).trace).re
    let s : ℝ := m 0 + m 1
    let E : ℝ := 4 * Real.sqrt (8 - s)
    let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
    let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + E) ^ 2)
    let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
    s ≤ 8 ∧ max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ Real.sqrt (A_sec 4 P) := by
  dsimp only
  let b : Fin 4 → Bool := fun k => decide (sgn k = -1)
  have hb_sign : ∀ k : Fin 4, (if b k then (-1 : ℝ) else 1) = sgn k := fun k => by
    rcases hsgn k with h | h
    · simp [b, h]; norm_num
    · simp [b, h]
  let σ : Q4 ≃ Q4 := signedPermQ4 π b
  let P' : M4 := fun x y => P (σ x) (σ y)
  have hP'H : P'ᴴ = P' := by
    ext x y; rw [Matrix.conjTranspose_apply]; dsimp only [P']
    exact congr_fun (congr_fun hPH (σ x)) (σ y)
  have hP'2 : P' * P' = P' := by
    ext x y; rw [Matrix.mul_apply]; dsimp only [P']
    rw [Equiv.sum_comp σ (fun z => P (σ x) z * P z (σ y))]
    exact congr_fun (congr_fun hP2 (σ x)) (σ y)
  have hP'tr : P'.trace = 5 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply]; dsimp only [P']
    rw [Equiv.sum_comp σ (fun z => P z z)]
    exact hPtr
  -- How `σ` conjugates `pauli4 w`: `pauli4 w (σ⁻¹ x) (σ⁻¹ y) = sign * pauli4 (w ∘ π⁻¹) x y`
  have hpauli1_xor : ∀ (a : Fin 4) (c : Bool) (u v : Bool),
      pauli1 a (xor u c) (xor v c) =
      (if c then (if a = 2 ∨ a = 3 then (-1 : ℂ) else 1) else 1) * pauli1 a u v := by
    intro a c u v; fin_cases a <;> cases c <;> cases u <;> cases v <;> simp [pauli1]
  have htr_conj : ∀ w : W4,
      (P' * pauli4 w).trace =
      (∏ k : Fin 4, if b k then (if w k = 2 ∨ w k = 3 then (-1 : ℂ) else 1) else 1) *
        (P * pauli4 (fun j => w (π.symm j))).trace := by
    intro w
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    dsimp only [P']
    rw [← Equiv.sum_comp σ.symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp σ.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply]
    have hp : pauli4 w (σ.symm y) (σ.symm x) =
        (∏ k : Fin 4, if b k then (if w k = 2 ∨ w k = 3 then (-1 : ℂ) else 1) else 1) *
        pauli4 (fun j => w (π.symm j)) y x := by
      unfold pauli4
      have h1 : ∀ k : Fin 4,
          pauli1 (w k) (σ.symm y k) (σ.symm x k) =
          (if b k then (if w k = 2 ∨ w k = 3 then (-1 : ℂ) else 1) else 1) *
          pauli1 (w k) (y (π k)) (x (π k)) := fun k => by
        simpa [σ, signedPermQ4] using hpauli1_xor (w k) (b k) (y (π k)) (x (π k))
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      conv_rhs => rw [← Equiv.prod_comp π]
      refine Finset.prod_congr rfl fun k _ => by simp
    rw [hp]; ring
  have hP'align : ∀ k : Fin 4,
      (P' * pauliSiteN 4 k 1).trace = 0 ∧ (P' * pauliSiteN 4 k 2).trace = 0 := by
    intro k
    have hupd : ∀ (a : Fin 4),
        (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a (π.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (π k) a := by
      intro a; ext j
      by_cases h : j = π k
      · subst h; simp
      · have h' : π.symm j ≠ k := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
        simp [h, h']
    constructor
    · rw [show pauliSiteN 4 k 1 = pauli4 (Function.update (fun _ => 0) k 1) from rfl,
        htr_conj, hupd 1]
      change _ * (P * pauliSiteN 4 (π k) 1).trace = 0
      rw [(halign (π k)).1, mul_zero]
    · rw [show pauliSiteN 4 k 2 = pauli4 (Function.update (fun _ => 0) k 2) from rfl,
        htr_conj, hupd 2]
      change _ * (P * pauliSiteN 4 (π k) 2).trace = 0
      rw [(halign (π k)).2, mul_zero]
  have hP'm : ∀ k : Fin 4,
      ((P' * pauliSiteN 4 k 3).trace).re = sgn k * ((P * pauliSiteN 4 (π k) 3).trace).re := by
    intro k
    rw [show pauliSiteN 4 k 3 = pauli4 (Function.update (fun _ => 0) k 3) from rfl, htr_conj]
    have hupd : (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 (π.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (π k) 3 := by
      ext j
      by_cases h : j = π k
      · subst h; simp
      · have h' : π.symm j ≠ k := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
        simp [h, h']
    rw [hupd]
    have hprod : (∏ j : Fin 4, if b j then
          (if Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 2 ∨
              Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 3 then (-1 : ℂ) else 1)
          else 1) = (sgn k : ℂ) := by
      rw [Finset.prod_eq_single k]
      · simp only [Function.update_self, or_true, ↓reduceIte]
        rw [← hb_sign k]; cases b k <;> simp
      · intro j _ hjk; simp [Function.update_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hprod]
    change (((sgn k : ℂ) * (P * pauliSiteN 4 (π k) 3).trace)).re = _
    simp
  have hP'A : ∀ r : ℕ, A_sec r P' = A_sec r P := by
    intro r
    unfold A_sec
    let eW : W4 ≃ W4 :=
      { toFun := fun w j => w (π.symm j)
        invFun := fun w k => w (π k)
        left_inv := fun w => by ext k; simp
        right_inv := fun w => by ext j; simp }
    refine Finset.sum_bij (fun w _ => eW w) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hw.2]; unfold pauliWeight
      refine Finset.card_bij (fun j _ => π.symm j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact π.symm.injective h
      · intro k hk
        refine ⟨π k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.symm_apply_apply k⟩
        simpa [eW] using (Finset.mem_filter.mp hk).2
    · intro w₁ _ w₂ _ h; exact eW.injective h
    · intro w hw
      refine ⟨eW.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eW.apply_symm_apply w⟩
      rw [← (Finset.mem_filter.mp hw).2]; unfold pauliWeight
      refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro k₁ _ k₂ _ h; exact π.injective h
      · intro j hj
        refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply j⟩
        simpa [eW] using (Finset.mem_filter.mp hj).2
    · intro w _
      rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (pauli4 (eW w)) P, htr_conj]
      have hsign_norm : ‖∏ k : Fin 4, if b k then (if w k = 2 ∨ w k = 3 then (-1 : ℂ) else 1) else 1‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun k _ => ?_
        split_ifs <;> simp
      rw [norm_mul, hsign_norm, one_mul]; rfl
  have h1 := thm1_rank_five_corner_compression P' hP'H hP'2 hP'tr hP'align
  dsimp only at h1
  simp_rw [hP'm, hP'A 3, hP'A 4] at h1
  exact h1

set_option maxHeartbeats 800000 in
/-- **Unconditional `M4` bridge for `BranchParityRigidity.thm1_sharper_universal_A4`**:
For any four-qubit locally `Z`-aligned rank-five Hermitian orthogonal projector `P : M4`,
`A₁(P) ≤ 856/25 + (32/25) √(A₄(P)) + (18/25) A₄(P)`. -/
theorem m4_sharper_universal_A4_bound (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * A_sec 4 P := by
  let e16 : Fin 16 ≃ Q4 :=
    { toFun := ParityConditionedRigidity.cubeBit
      invFun := ParityConditionedRigidity.ofBits
      left_inv := ParityConditionedRigidity.ofBits_cubeBit
      right_inv := fun b => funext (ParityConditionedRigidity.cubeBit_ofBits b) }
  let P16 : Matrix (Fin 16) (Fin 16) ℂ := fun x y => P (e16 x) (e16 y)
  have h16H : P16ᴴ = P16 := by
    ext x y; rw [Matrix.conjTranspose_apply]; dsimp only [P16]
    exact congr_fun (congr_fun hPH (e16 x)) (e16 y)
  have h16_2 : P16 * P16 = P16 := by
    ext x y; rw [Matrix.mul_apply]; dsimp only [P16]
    rw [Equiv.sum_comp e16 (fun z => P (e16 x) z * P z (e16 y))]
    exact congr_fun (congr_fun hP2 (e16 x)) (e16 y)
  have h16tr : P16.trace = 5 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply]; dsimp only [P16]
    rw [Equiv.sum_comp e16 (fun z => P z z)]
    exact hPtr
  have h16Trans : ParityConditionedRigidity.HasZeroTransverseTraces P16 := by
    intro j
    have hX : (P * pauliSiteN 4 j 1).trace =
        ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
          (P16 x (ParityConditionedRigidity.flipBit x j) +
           P16 (ParityConditionedRigidity.flipBit x j) x) := by
      have hpauliX : ∀ u v : Q4, pauliSiteN 4 j 1 u v =
          if u = Function.update v j !(v j) then (1 : ℂ) else 0 := by
        intro u v
        by_cases huv : u = Function.update v j !(v j)
        · subst huv; simp only [↓reduceIte, pauliSiteN, pauliN]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, Function.update_self]
          have hrest : ∏ k ∈ Finset.univ.erase j,
              pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) j 1 k)
                ((Function.update v j !(v j)) k) (v k) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
                Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            cases v k <;> simp [pauli1]
          rw [hrest, mul_one]; cases v j <;> simp [pauli1]
        · simp only [huv, ↓reduceIte, pauliSiteN, pauliN]
          have hex : ∃ k : Fin 4, u k ≠ (Function.update v j !(v j)) k := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          rcases hex with ⟨k, hk⟩
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          by_cases hkj : k = j
          · subst hkj; rw [Function.update_self] at hk ⊢
            cases hu : u k <;> cases hv : v k <;> simp_all [pauli1]
          · rw [Function.update_of_ne hkj] at hk ⊢; simp [pauli1, hk]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e16]
      have hterm : ∀ x : Fin 16, ∑ z : Q4, P (e16 x) z * pauliSiteN 4 j 1 z (e16 x) =
          P16 x (ParityConditionedRigidity.flipBit x j) := by
        intro x
        let fx := ParityConditionedRigidity.flipBit x j
        have hfx : e16 fx = Function.update (e16 x) j !(e16 x j) := by
          ext k; simp only [e16, Equiv.coe_fn_mk, fx, ParityConditionedRigidity.cubeBit_flipBit]
          by_cases h : k = j
          · subst h; simp
          · simp [h]
        rw [Finset.sum_eq_single (e16 fx)]
        · rw [hpauliX, ite_eq_left hfx, mul_one]
        · intro z _ hz; rw [hpauliX, ← hfx]; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      let S0 := Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false)
      let S1 := Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = true)
      have hpart : ∑ x : Fin 16, P16 x (ParityConditionedRigidity.flipBit x j) =
          (∑ x ∈ S0, P16 x (ParityConditionedRigidity.flipBit x j)) +
          (∑ x ∈ S1, P16 x (ParityConditionedRigidity.flipBit x j)) := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp [S0, S1]
        · rw [Finset.disjoint_left]; intro x h0 h1
          have := (Finset.mem_filter.mp h0).2
          have := (Finset.mem_filter.mp h1).2
          simp_all
      rw [hpart, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun x _ => ParityConditionedRigidity.flipBit x j) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [ParityConditionedRigidity.cubeBit_flipBit]; simp [hx]
      · intro x₁ _ x₂ _ h
        have := congrArg (fun z => ParityConditionedRigidity.flipBit z j) h
        simpa [ParityConditionedRigidity.flipBit_involutive] using this
      · intro y hy
        refine ⟨ParityConditionedRigidity.flipBit y j, ?_, ParityConditionedRigidity.flipBit_involutive y j⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [ParityConditionedRigidity.cubeBit_flipBit]; simp [hy]
      · intro x _; rw [ParityConditionedRigidity.flipBit_involutive]
    have hY : (P * pauliSiteN 4 j 2).trace =
        Complex.I * ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
          (P16 x (ParityConditionedRigidity.flipBit x j) -
           P16 (ParityConditionedRigidity.flipBit x j) x) := by
      have hpauliY : ∀ u v : Q4, pauliSiteN 4 j 2 u v =
          if u = Function.update v j !(v j) then (if v j then -Complex.I else Complex.I) else 0 := by
        intro u v
        by_cases huv : u = Function.update v j !(v j)
        · subst huv; simp only [↓reduceIte, pauliSiteN, pauliN]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, Function.update_self]
          have hrest : ∏ k ∈ Finset.univ.erase j,
              pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) j 2 k)
                ((Function.update v j !(v j)) k) (v k) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
                Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            cases v k <;> simp [pauli1]
          rw [hrest, mul_one]; cases v j <;> simp [pauli1]
        · simp only [huv, ↓reduceIte, pauliSiteN, pauliN]
          have hex : ∃ k : Fin 4, u k ≠ (Function.update v j !(v j)) k := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          rcases hex with ⟨k, hk⟩
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          by_cases hkj : k = j
          · subst hkj; rw [Function.update_self] at hk ⊢
            cases hu : u k <;> cases hv : v k <;> simp_all [pauli1]
          · rw [Function.update_of_ne hkj] at hk ⊢; simp [pauli1, hk]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e16]
      have hterm : ∀ x : Fin 16, ∑ z : Q4, P (e16 x) z * pauliSiteN 4 j 2 z (e16 x) =
          P16 x (ParityConditionedRigidity.flipBit x j) *
            (if ParityConditionedRigidity.cubeBit x j then -Complex.I else Complex.I) := by
        intro x
        let fx := ParityConditionedRigidity.flipBit x j
        have hfx : e16 fx = Function.update (e16 x) j !(e16 x j) := by
          ext k; simp only [e16, Equiv.coe_fn_mk, fx, ParityConditionedRigidity.cubeBit_flipBit]
          by_cases h : k = j
          · subst h; simp
          · simp [h]
        rw [Finset.sum_eq_single (e16 fx)]
        · rw [hpauliY, ite_eq_left hfx]; rfl
        · intro z _ hz; rw [hpauliY, ← hfx]; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      let S0 := Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false)
      let S1 := Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = true)
      have hpart2 : ∑ x : Fin 16, P16 x (ParityConditionedRigidity.flipBit x j) *
            (if ParityConditionedRigidity.cubeBit x j then -Complex.I else Complex.I) =
          (∑ x ∈ S0, P16 x (ParityConditionedRigidity.flipBit x j) * Complex.I) +
          (∑ x ∈ S0, P16 (ParityConditionedRigidity.flipBit x j) x * (-Complex.I)) := by
        have hU : S0 ∪ S1 = Finset.univ := by ext x; simp [S0, S1]
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x h0 h1
          have := (Finset.mem_filter.mp h0).2
          have := (Finset.mem_filter.mp h1).2
          simp_all
        have hS0 : ∑ x ∈ S0, P16 x (ParityConditionedRigidity.flipBit x j) *
            (if ParityConditionedRigidity.cubeBit x j then -Complex.I else Complex.I) =
            ∑ x ∈ S0, P16 x (ParityConditionedRigidity.flipBit x j) * Complex.I := by
          refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        have hS1 : ∑ x ∈ S1, P16 x (ParityConditionedRigidity.flipBit x j) *
            (if ParityConditionedRigidity.cubeBit x j then -Complex.I else Complex.I) =
            ∑ x ∈ S0, P16 (ParityConditionedRigidity.flipBit x j) x * (-Complex.I) := by
          refine Finset.sum_bij (fun x _ => ParityConditionedRigidity.flipBit x j) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [ParityConditionedRigidity.cubeBit_flipBit]; simp [hx]
          · intro x₁ _ x₂ _ h
            have := congrArg (fun z => ParityConditionedRigidity.flipBit z j) h
            simpa [ParityConditionedRigidity.flipBit_involutive] using this
          · intro y hy
            refine ⟨ParityConditionedRigidity.flipBit y j, ?_, ParityConditionedRigidity.flipBit_involutive y j⟩
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [ParityConditionedRigidity.cubeBit_flipBit]; simp [hy]
          · intro x hx
            rw [ParityConditionedRigidity.flipBit_involutive, (Finset.mem_filter.mp hx).2]; simp
        rw [← hU, Finset.sum_union hdisj, hS0, hS1]
      rw [hpart2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [(halign j).1] at hX
    rw [(halign j).2] at hY
    have hY0 : ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
        (P16 x (ParityConditionedRigidity.flipBit x j) -
         P16 (ParityConditionedRigidity.flipBit x j) x) = 0 := by
      have := mul_eq_zero.mp hY.symm
      exact this.resolve_left Complex.I_ne_zero
    have hadd : (∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
          (P16 x (ParityConditionedRigidity.flipBit x j) +
           P16 (ParityConditionedRigidity.flipBit x j) x)) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
          (P16 x (ParityConditionedRigidity.flipBit x j) -
           P16 (ParityConditionedRigidity.flipBit x j) x)) = 0 := by
      rw [← hX, hY0, add_zero]
    rw [← Finset.sum_add_distrib] at hadd
    have h2 : (2 : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => ParityConditionedRigidity.cubeBit x j = false),
        P16 x (ParityConditionedRigidity.flipBit x j) = 0 := by
      rw [Finset.mul_sum, ← hadd]
      refine Finset.sum_congr rfl fun x _ => by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Show `(signedParity (fun x => (P16 x x).re)) ^ 2 ≤ A_sec 4 P`
  have hA4_ge : (ParityConditionedRigidity.signedParity (fun x => (P16 x x).re)) ^ 2 ≤ A_sec 4 P := by
    let wZ4 : W4 := fun _ => 3
    have hwZ4_mem : wZ4 ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4) := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; decide
    have hle : ‖(pauli4 wZ4 * P).trace‖ ^ 2 ≤ A_sec 4 P := by
      unfold A_sec
      exact Finset.single_le_sum (f := fun w => ‖(pauli4 w * P).trace‖ ^ 2)
        (fun _ _ => sq_nonneg _) hwZ4_mem
    have htrZ4 : ((pauli4 wZ4 * P).trace).re =
        ParityConditionedRigidity.signedParity (fun x => (P16 x x).re) := by
      have hdiag4 : ∀ u v : Q4, pauli4 wZ4 u v =
          if u = v then ∏ k : Fin 4, (if u k then (-1 : ℂ) else 1) else 0 := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, pauli4, wZ4]
          refine Finset.prod_congr rfl fun k _ => by cases u k <;> simp [pauli1]
        · simp only [huv, ↓reduceIte, pauli4, wZ4]
          have hex : ∃ k : Fin 4, u k ≠ v k := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          rcases hex with ⟨k, hk⟩
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          cases hu : u k <;> cases hv : v k <;> simp_all [pauli1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e16, Complex.re_sum]
      unfold ParityConditionedRigidity.signedParity
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (e16 x)]
      · rw [hdiag4]; simp only [↓reduceIte]
        have hps : (∏ k : Fin 4, if e16 x k then (-1 : ℂ) else 1) =
            (ParityConditionedRigidity.paritySign x : ℂ) := by
          unfold ParityConditionedRigidity.paritySign ParityConditionedRigidity.zVec
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun k _ => by
            simp only [e16, Equiv.coe_fn_mk]
            split_ifs <;> simp
        rw [hps, Complex.re_ofReal_mul]
      · intro z _ hz; rw [hdiag4]; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hre_le : ((pauli4 wZ4 * P).trace).re ^ 2 ≤ ‖(pauli4 wZ4 * P).trace‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    rw [htrZ4] at hre_le
    linarith
  -- Show `magNormSq (fun x => (P16 x x).re) = A_sec 1 P`
  have hA1_eq : ParityConditionedRigidity.magNormSq (fun x => (P16 x x).re) = A_sec 1 P := by
    have hA1N : A_sec 1 P = A_secN 4 1 P := by
      unfold A_sec A_secN
      exact Finset.sum_congr rfl fun w _ => by
        rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    rw [hA1N, A_secN_one_eq_sum_sq P hPH halign]
    unfold ParityConditionedRigidity.magNormSq ParityConditionedRigidity.mag
    refine Finset.sum_congr rfl fun k _ => ?_
    have hZ : (P * pauliSiteN 4 k 3).trace =
        ∑ x : Fin 16, P16 x x * (ParityConditionedRigidity.zVec x k : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e16]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (e16 x)]
      · rw [pauliSite4_Z_apply]; simp only [↓reduceIte]
        simp only [P16, e16, Equiv.coe_fn_mk, ParityConditionedRigidity.zVec]
        split_ifs <;> simp
      · intro z _ hz; rw [pauliSite4_Z_apply]; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hreZ : ((P * pauliSiteN 4 k 3).trace).re =
        ∑ x : Fin 16, (P16 x x).re * ParityConditionedRigidity.zVec x k := by
      rw [hZ, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Complex.re_mul_ofReal]
    rw [hreZ]
  have hrig := BranchParityRigidity.thm1_sharper_universal_A4 P16 h16H h16_2 h16tr h16Trans hA4_ge
  rwa [hA1_eq] at hrig

end IsotropicZeroErrorSchmidt.CornerCompression

import Mathlib
import SingleSiteNonattainmentCore
import SingleSiteNonattainmentRank23
import JointSlackParitySimplex
import JointSlackParityCompression

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

noncomputable section

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Section 3: Unconditional `(2, 3)` Matrix Contradiction at `N = 11149/400` -/

private lemma rank2_proj_basis_jsp (R : M3) (hRH : Rᴴ = R) (hR2 : R * R = R) (hR_tr : R.trace = 2) :
    ∃ (u : Fin 2 → Q3 → ℂ),
      (∀ i j, ∑ x : Q3, star (u i x) * u j x = if i = j then 1 else 0) ∧
      R = outer3 (u 0) + outer3 (u 1) := by
  have hHerm : R.IsHermitian := hRH
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hev01 : ∀ i : Q3, ev i = 0 ∨ ev i = 1 := by
    intro i
    have hmul : R.mulVec (b i) = (ev i : ℂ) • (b i : Q3 → ℂ) := hHerm.mulVec_eigenvectorBasis i
    have h2 : R.mulVec (R.mulVec (b i)) = ((ev i : ℂ) * (ev i : ℂ)) • (b i : Q3 → ℂ) := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul]
    have h1 : R.mulVec (R.mulVec (b i)) = (ev i : ℂ) • (b i : Q3 → ℂ) := by
      rw [Matrix.mulVec_mulVec, hR2, hmul]
    have hsub : ((ev i : ℂ) * (ev i : ℂ) - (ev i : ℂ)) • (b i : Q3 → ℂ) = 0 := by
      rw [sub_smul, ← h2, ← h1, sub_self]
    have hne : (b i : Q3 → ℂ) ≠ 0 := by
      intro h0
      have h1' : ‖b i‖ = 1 := b.orthonormal.1 i
      have h0' : b i = 0 := by ext x; exact congr_fun h0 x
      rw [h0', norm_zero] at h1'; norm_num at h1'
    have hsc : (ev i : ℂ) * (ev i : ℂ) - (ev i : ℂ) = 0 := by
      by_contra hsc; exact hne ((smul_eq_zero.mp hsub).resolve_left hsc)
    have hre : ev i * ev i - ev i = 0 := by
      have := congr_arg Complex.re hsc; simpa using this
    rcases mul_eq_zero.mp (show ev i * (ev i - 1) = 0 by linarith) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have htr_ev : ∑ i : Q3, ev i = 2 := by
    have h := hHerm.trace_eq_sum_eigenvalues
    rw [hR_tr] at h
    have hre := congr_arg Complex.re h
    simpa using hre.symm
  let idxSet : Finset Q3 := Finset.univ.filter (fun i : Q3 => ev i = 1)
  have hcard : idxSet.card = 2 := by
    have hsum : ∑ i : Q3, ev i = (idxSet.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Q3 => ev i = 1)]
      have h1 : ∑ i ∈ idxSet, ev i = (idxSet.card : ℝ) := by
        calc ∑ i ∈ idxSet, ev i = ∑ _i ∈ idxSet, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (idxSet.card : ℝ) := by simp
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Q3 => ¬ev i = 1), ev i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        exact (hev01 i).resolve_right (Finset.mem_filter.mp hi).2
      linarith
    exact_mod_cast hsum.symm.trans htr_ev
  let equiv : Fin 2 ≃ {i : Q3 // i ∈ idxSet} :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let u : Fin 2 → Q3 → ℂ := fun j x => (b (equiv j).1) x
  refine ⟨u, ?_, ?_⟩
  · intro i j
    have hin : inner ℂ (b (equiv i).1) (b (equiv j).1) =
        ∑ x : Q3, star (u i x) * u j x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u, mul_comm]
    have hij : (equiv i).1 = (equiv j).1 ↔ i = j := by
      constructor
      · intro h; exact equiv.injective (Subtype.ext h)
      · rintro rfl; rfl
    have horth' := orthonormal_iff_ite.mp b.orthonormal (equiv i).1 (equiv j).1
    rw [hin] at horth'
    simpa [hij] using horth'
  · have hsp := hHerm.spectral_theorem
    rw [show outer3 (u 0) + outer3 (u 1) = ∑ j : Fin 2, outer3 (u j) from
      (Fin.sum_univ_two (fun j => outer3 (u j))).symm]
    ext x y
    conv_lhs => rw [hsp]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sum_apply, outer3, Matrix.of_apply]
    have hU : ∀ a c : Q3, (hHerm.eigenvectorUnitary : M3) a c = (b c) a := fun a c => rfl
    simp_rw [hU]
    trans (∑ i : Q3, (ev i : ℂ) * ((b i) x * star ((b i) y)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [ev]; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← Finset.sum_subset (Finset.subset_univ idxSet)]
    · symm
      refine Finset.sum_bij (fun j _ => (equiv j).1) ?_ ?_ ?_ ?_
      · intro j _; exact (equiv j).2
      · intro j₁ _ j₂ _ h; exact equiv.injective (Subtype.ext h)
      · intro i hi; exact ⟨equiv.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        have hj : ev (equiv j).1 = 1 := (Finset.mem_filter.mp (equiv j).2).2
        simp [hj, u]
    · intro i _ hi
      have h0 : ev i = 0 := (hev01 i).resolve_right (by simpa [idxSet] using hi)
      simp [h0]

set_option maxHeartbeats 2500000 in
set_option linter.constructorNameAsVariable false in
/-- **Section 3 unconditional `(2, 3)` joint-slack contradiction**:
For any rank-2 orthogonal projector `R` and rank-3 orthogonal projector `S` on three qubits
(in the aligned sorted 1-qubit basis of `S` with `m₀ ≥ m₁ ≥ m₂ ≥ 0`) with spin-flip operator norm
at most `z ≥ 0` and cross deficit `κ ≥ 0`, the joint deficit budget Eq. (1) at
`ε_jsp = 4359/103600` (`N = 11149/400`) is impossible (`False`). -/
theorem sec3_jsp_rank_two_three_contradiction (R S : M3) (z κ : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hR_tr : R.trace = 2)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hS_tr : S.trace = 3)
    (hS_align : ∀ k : Fin 3,
      (pauli3 (oneBodyWord k 1) * S).trace = 0 ∧
      (pauli3 (oneBodyWord k 2) * S).trace = 0)
    (hS_ord :
      let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * S).trace).re
      0 ≤ m 2 ∧ m 2 ≤ m 1 ∧ m 1 ≤ m 0)
    (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v)
    (hκ_def : 16 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 12 * b_rw -
      (8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
        12 * b_rw) ≤ κ)
    (hEq1 : C2_ssn * z ^ 2 + K_rw * (A_sec3 3 S - 1 + 2 * z ^ 2) +
        (p_rw + c_rw) * L3_distSq R S a_ssn + κ ≤ eps_jsp)
    (hdS_lb : 1 - 2 * z ^ 2 ≤ A_sec3 3 S) :
    False := by
  have ⟨_, hodd_ge⟩ := sec3_rank3_spinFlip_trace_le S z hSH hS2 hS_tr hop
  let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * S).trace).re
  have ⟨hm2_nn, hm21, hm10⟩ := hS_ord
  have hA1S : A_sec3 1 S = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    have hfilt : Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1) =
        Finset.univ.biUnion (fun k : Fin 3 =>
          ({oneBodyWord k 1, oneBodyWord k 2, oneBodyWord k 3} : Finset W3)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwt
        unfold pauliWeight3 at hwt
        rcases Finset.card_eq_one.mp hwt with ⟨k, hk⟩
        have hwk : w k ≠ 0 := by
          have hm : k ∈ Finset.univ.filter (fun j : Fin 3 => w j ≠ 0) := by rw [hk]; simp
          exact (Finset.mem_filter.mp hm).2
        have hother : ∀ j : Fin 3, j ≠ k → w j = 0 := by
          intro j hj; by_contra hne
          have hm : j ∈ Finset.univ.filter (fun i : Fin 3 => w i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hk, Finset.mem_singleton] at hm; exact hj hm
        refine ⟨k, ?_⟩
        have hfun : w = oneBodyWord k (w k) := by
          funext j; by_cases hjk : j = k
          · subst hjk; simp [oneBodyWord]
          · simp [oneBodyWord, hjk, hother j hjk]
        match hval : w k with
        | 0 => exact absurd hval hwk
        | 1 => left; exact hfun.trans (by rw [hval])
        | 2 => right; left; exact hfun.trans (by rw [hval])
        | 3 => right; right; exact hfun.trans (by rw [hval])
      · have hwt1 : ∀ (k : Fin 3) (a : Fin 4), a ≠ 0 → pauliWeight3 (oneBodyWord k a) = 1 := by
          intro k a ha
          unfold pauliWeight3 oneBodyWord
          have hf : Finset.univ.filter (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k a j ≠ 0) = {k} := by
            ext j; by_cases hjk : j = k <;> simp [hjk, ha]
          rw [hf]; simp
        rintro ⟨k, rfl | rfl | rfl⟩
        · exact hwt1 k 1 (by decide)
        · exact hwt1 k 2 (by decide)
        · exact hwt1 k 3 (by decide)
    unfold A_sec3
    rw [hfilt, Finset.sum_biUnion]
    · have hterm : ∀ k : Fin 3, ∑ w ∈ ({oneBodyWord k 1, oneBodyWord k 2, oneBodyWord k 3} : Finset W3),
          ‖(pauli3 w * S).trace‖ ^ 2 = m k ^ 2 := fun k => by
        have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h13 : oneBodyWord k 1 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h23 : oneBodyWord k 2 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        have ⟨hX, hY⟩ := hS_align k
        rw [hX, hY, pauli3_norm_sq_eq_re_sq _ S hSH]
        simp [m]
      simp_rw [hterm, Fin.sum_univ_three]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  set δ : ℝ := A_sec3 3 S - 1 + 2 * z ^ 2
  have hδ_nn : 0 ≤ δ := by linarith
  have hL3_nn : 0 ≤ L3_distSq R S a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set q0 : ℝ := Real.sqrt (L3_distSq R S a_ssn)
  have hq0_nn : 0 ≤ q0 := Real.sqrt_nonneg _
  have hq0_sq : q0 ^ 2 = L3_distSq R S a_ssn := Real.sq_sqrt hL3_nn
  set t : ℝ := Real.sqrt (hsNormSq3 ((1 - S) * R))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  -- Section 1 angular cancellation Eq. (2) for r = 2:
  have ht_le : t ≤ ((b_rw - 1) * Real.sqrt 2 * z +
      Real.sqrt (κ / 4 + 2 * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 := by
    have h := sec1_matrix_angular_cancellation R S 2 3 z κ
      hRH hR2 (by simpa using hR_tr) (by norm_num) hSH hS2 hz hκ hop (by linarith)
    simpa [t] using h
  -- Section 4 simplex certificate:
  have hEq1' : C2_ssn * z ^ 2 + K_rw * δ + (p_rw + c_rw) * q0 ^ 2 + κ ≤ eps_jsp := by
    rw [hq0_sq]; exact hEq1
  have ⟨hg_pos, hL2_lt1, hl_lo_pos, hl_hi_lt, hcert_gt⟩ :=
    sec4_r2_simplex_contradiction z δ q0 κ t hz hδ_nn hq0_nn hκ ht_nn hEq1' ht_le
  set e1 : ℝ := 6 * z ^ 2 + δ
  set g : ℝ := 2 - 2 * Real.sqrt e1
  set s0 : ℝ := e1 / (2 * g)
  set L2 : ℝ := (t + Real.sqrt s0) ^ 2
  set E : ℝ := q0 + 2 * L2 + 2 * a_ssn * s0
  set l_lo : ℝ := (a_ssn - E) / 2
  set l_hi : ℝ := (a_ssn + E) / 2
  set B : ℝ := (1 + Real.sqrt 2) * L2 + 2 * Real.sqrt L2 +
    a_ssn * ((1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0)
  have he1_nn : 0 ≤ e1 := by positivity
  have hs0_nn : 0 ≤ s0 := div_nonneg he1_nn (by linarith)
  -- Spectral gap and corner bound ℓ_S = ‖(I - S₀) S‖_F² ≤ s0:
  have he1_bound : 11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) ≤ e1 := by linarith
  have hSdiag_01 : ∀ x : Q3, 0 ≤ (S x x).re ∧ (S x x).re ≤ 1 := fun x => by
    have h := congr_fun (congr_fun hS2 x) x
    have hre : (S x x).re = ∑ y : Q3, ‖S x y‖ ^ 2 := by
      have hC : S x x = (∑ y : Q3, ‖S x y‖ ^ 2 : ℝ) := by
        rw [← h, Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hhy := congr_fun (congr_fun hSH y) x
        rw [Matrix.conjTranspose_apply] at hhy
        rw [← hhy, mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hC, Complex.ofReal_re]
    have him : (S x x).im = 0 := by
      have hstar : star (S x x) = S x x := by
        have h' := congr_fun (congr_fun hSH x) x
        simpa [Matrix.conjTranspose_apply] using h'
      exact Complex.conj_eq_iff_im.mp hstar
    have hxx : (S x x).re ^ 2 ≤ (S x x).re := by
      have h1 : (S x x).re ^ 2 = ‖S x x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
      rw [h1, hre]
      exact Finset.single_le_sum (f := fun y => ‖S x y‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    constructor <;> nlinarith
  have hSdiag_sum : ∑ x : Q3, (S x x).re = 3 := by
    have h := congr_arg Complex.re hS_tr
    simpa [Matrix.trace, Matrix.diag_apply] using h
  have hm_diag : ∀ k : Fin 3, m k = ∑ x : Q3, (if x k then -(1 : ℝ) else 1) * (S x x).re := fun k => by
    dsimp only [m]
    have hdiag : ∀ x y : Q3, pauli3 (oneBodyWord k 3) x y =
        if x = y then (if x k then (-1 : ℂ) else 1) else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        unfold pauli3 oneBodyWord
        rw [Finset.prod_eq_single k]
        · cases x k <;> simp [pauli1]
        · intro j _ hjk; cases x j <;> simp [hjk, pauli1]
        · intro h; exact absurd (Finset.mem_univ k) h
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ j : Fin 3, x j ≠ y j := by
          by_contra h; push Not at h; exact hxy (funext h)
        rcases hex with ⟨j, hj⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hjk : j = k
        · subst hjk; cases hx : x j <;> cases hy : y j <;> simp_all [oneBodyWord, pauli1]
        · cases hx : x j <;> cases hy : y j <;> simp_all [oneBodyWord, pauli1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag]
    have hsum : ∑ x : Q3, ∑ y : Q3, (if x = y then (if x k then (-1 : ℂ) else 1) else 0) * S y x =
        ∑ x : Q3, (if x k then (-1 : ℂ) else 1) * S x x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp
  let H_ev : Q3 → ℝ := fun x =>
    (if x 0 then -m 0 else m 0) + (if x 1 then -m 1 else m 1) + (if x 2 then -m 2 else m 2)
  have htrSH : ∑ x : Q3, (S x x).re * H_ev x = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    have hm0 : m 0 * m 0 = ∑ x : Q3, (S x x).re * (if x 0 then -m 0 else m 0) := by
      conv_lhs => rhs; rw [hm_diag 0]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hm1 : m 1 * m 1 = ∑ x : Q3, (S x x).re * (if x 1 then -m 1 else m 1) := by
      conv_lhs => rhs; rw [hm_diag 1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hm2 : m 2 * m 2 = ∑ x : Q3, (S x x).re * (if x 2 then -m 2 else m 2) := by
      conv_lhs => rhs; rw [hm_diag 2]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hmul : m 0 * m 0 + m 1 * m 1 + m 2 * m 2 = ∑ x : Q3, (S x x).re * H_ev x := by
      rw [hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [H_ev]; ring
    linarith
  let lam3 : ℝ := m 0 - m 1 + m 2
  have hrearr : (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) =
      ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) +
      ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
    have ⟨h01, h02, h12⟩ := q_distinct_jsp
    have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by ext x; simp [isCorner3]
    have htop : ∑ x ∈ Finset.univ.filter isCorner3, H_ev x = 3 * m 0 + m 1 + m 2 := by
      rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [H_ev, q0_3, q1_3, q2_3]; ring
    have hcard3 : ∑ _x ∈ Finset.univ.filter isCorner3, (1 : ℝ) = 3 := by
      rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]; norm_num
    have hbal : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) =
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 (fun x => (S x x).re)
      rw [hSdiag_sum] at htot; rw [Finset.sum_sub_distrib, hcard3]; linarith
    have hsplit_tr : ∑ x : Q3, (S x x).re * H_ev x =
        ∑ x ∈ Finset.univ.filter isCorner3, (S x x).re * H_ev x +
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * H_ev x :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 _).symm
    have hA : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) =
        ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * H_ev x -
        lam3 * ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hB : ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) =
        lam3 * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re -
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * H_ev x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hC : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * H_ev x =
        ∑ x ∈ Finset.univ.filter isCorner3, H_ev x -
        ∑ x ∈ Finset.univ.filter isCorner3, (S x x).re * H_ev x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hbal] at hA; linarith [htrSH, htop, hsplit_tr, hA, hB, hC]
  have htop_nn : 0 ≤ ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (by linarith [(hSdiag_01 x).2]) ?_
    rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
    · simp [H_ev, lam3, q0_3]; linarith
    · simp [H_ev, lam3, q1_3, q0_3]; linarith
    · simp [H_ev, lam3, q2_3, q0_3]
  have hbot_nn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (hSdiag_01 x).1 ?_
    have hnot : ¬isCorner3 x := (Finset.mem_filter.mp hx).2
    dsimp only [H_ev, lam3]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
    · exfalso; apply hnot; left; funext k; fin_cases k <;> simp [q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; left; funext k; fin_cases k <;> simp [q1_3, q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; right; funext k; fin_cases k <;> simp [q2_3, q0_3, hx0, hx1, hx2]
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
  have hm_dist : (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 ≤ e1 := by
    have hid : (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 =
        (11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) -
          2 * ((3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) := by ring
    linarith
  have hdef_ub : (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) ≤ e1 / 2 := by
    have hid : 2 * ((3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) =
        (11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) -
          ((m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2) := by ring
    have hsq_nn : 0 ≤ (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 := by positivity
    linarith
  have hgap : ∀ x : Q3, ¬isCorner3 x → g ≤ lam3 - H_ev x := by
    intro x hnot
    have hm0_dev : |m 0 - 3| ≤ Real.sqrt e1 := by
      calc |m 0 - 3| = Real.sqrt ((m 0 - 3) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt e1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (m 1 - 1), sq_nonneg (m 2 - 1)])
    have hm1_dev : |m 1 - 1| ≤ Real.sqrt e1 := by
      calc |m 1 - 1| = Real.sqrt ((m 1 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt e1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (m 0 - 3), sq_nonneg (m 2 - 1)])
    have hm2_dev : |m 2 - 1| ≤ Real.sqrt e1 := by
      calc |m 2 - 1| = Real.sqrt ((m 2 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt e1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (m 0 - 3), sq_nonneg (m 1 - 1)])
    rw [abs_le] at hm0_dev hm1_dev hm2_dev
    dsimp only [H_ev, lam3, g]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
    · exfalso; apply hnot; left; funext k; fin_cases k <;> simp [q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; left; funext k; fin_cases k <;> simp [q1_3, q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; right; funext k; fin_cases k <;> simp [q2_3, q0_3, hx0, hx1, hx2]
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
  set ℓS : ℝ := hsNormSq3 ((1 - S0_corner) * S)
  have hℓS_le : ℓS ≤ s0 := by
    dsimp only [ℓS, s0]
    rw [hsNormSq3_oneSubS0_eq S hSH hS2, le_div_iff₀ (by linarith)]
    have h1 : g * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re ≤
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hgx := hgap x (Finset.mem_filter.mp hx).2
      nlinarith [(hSdiag_01 x).1]
    have h2 : g * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re ≤ e1 / 2 := by
      linarith [h1, hrearr, htop_nn, hdef_ub]
    linarith
  -- Bound ℓR = ‖(I - S₀) R‖_F² ≤ L2 = (t + √s0)² < 1:
  set ℓR : ℝ := hsNormSq3 ((1 - S0_corner) * R)
  have hℓR_le : ℓR ≤ L2 := by
    have hrt : Real.sqrt ℓR ≤ t + Real.sqrt s0 := by
      dsimp only [ℓR]
      have hsplit : (1 - S0_corner) * R = (1 - S0_corner) * (S * R) + (1 - S0_corner) * ((1 - S) * R) := by
        rw [← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
      rw [hsplit]
      have htri := hsNormSq3_add_le ((1 - S0_corner) * (S * R)) ((1 - S0_corner) * ((1 - S) * R))
      have hp1 : hsNormSq3 ((1 - S0_corner) * (S * R)) ≤ ℓS := by
        have h1R_nn : 0 ≤ hsNormSq3 ((1 - S0_corner) * S * (1 - R)) := hsNormSq3_nonneg _
        have hsum : hsNormSq3 ((1 - S0_corner) * S * R) + hsNormSq3 ((1 - S0_corner) * S * (1 - R)) = ℓS := by
          dsimp only [ℓS]
          rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re]
          have h1RH : (1 - R)ᴴ = 1 - R := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRH]
          have h1R2 : (1 - R) * (1 - R) = 1 - R := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hR2]; abel
          have hA : (((1 - S0_corner) * S * R)ᴴ * ((1 - S0_corner) * S * R)).trace =
              (R * (((1 - S0_corner) * S)ᴴ * ((1 - S0_corner) * S))).trace := by
            rw [Matrix.conjTranspose_mul, hRH, Matrix.trace_mul_cycle]
            have h1 : (1 - S0_corner) * S * R * R * ((1 - S0_corner) * S)ᴴ =
                (1 - S0_corner) * S * R * ((1 - S0_corner) * S)ᴴ := by
              calc (1 - S0_corner) * S * R * R * ((1 - S0_corner) * S)ᴴ
                  = (1 - S0_corner) * S * (R * R) * ((1 - S0_corner) * S)ᴴ := by simp only [Matrix.mul_assoc]
                _ = (1 - S0_corner) * S * R * ((1 - S0_corner) * S)ᴴ := by rw [hR2]
            rw [h1, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
          have hB : (((1 - S0_corner) * S * (1 - R))ᴴ * ((1 - S0_corner) * S * (1 - R))).trace =
              ((1 - R) * (((1 - S0_corner) * S)ᴴ * ((1 - S0_corner) * S))).trace := by
            rw [Matrix.conjTranspose_mul, h1RH, Matrix.trace_mul_cycle]
            have h1 : (1 - S0_corner) * S * (1 - R) * (1 - R) * ((1 - S0_corner) * S)ᴴ =
                (1 - S0_corner) * S * (1 - R) * ((1 - S0_corner) * S)ᴴ := by
              calc (1 - S0_corner) * S * (1 - R) * (1 - R) * ((1 - S0_corner) * S)ᴴ
                  = (1 - S0_corner) * S * ((1 - R) * (1 - R)) * ((1 - S0_corner) * S)ᴴ := by simp only [Matrix.mul_assoc]
                _ = (1 - S0_corner) * S * (1 - R) * ((1 - S0_corner) * S)ᴴ := by rw [h1R2]
            rw [h1, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
          rw [hA, hB, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel,
            Matrix.one_mul]
        rw [← Matrix.mul_assoc]; linarith
      have hp2 : hsNormSq3 ((1 - S0_corner) * ((1 - S) * R)) ≤ hsNormSq3 ((1 - S) * R) := by
        have ⟨hS0H, hS0_2, _⟩ := S0_corner_props
        have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
        have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]; abel
        have hnn : 0 ≤ hsNormSq3 (S0_corner * ((1 - S) * R)) := hsNormSq3_nonneg _
        have hsum : hsNormSq3 ((1 - S0_corner) * ((1 - S) * R)) +
            hsNormSq3 (S0_corner * ((1 - S) * R)) = hsNormSq3 ((1 - S) * R) := by
          rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re]
          have h1 : ((1 - S0_corner) * ((1 - S) * R))ᴴ * ((1 - S0_corner) * ((1 - S) * R)) =
              ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S) * R) := by
            rw [Matrix.conjTranspose_mul, h1S0_H]
            calc ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S0_corner) * ((1 - S) * R))
                = ((1 - S) * R)ᴴ * ((1 - S0_corner) * (1 - S0_corner)) * ((1 - S) * R) := by simp only [Matrix.mul_assoc]
              _ = ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S) * R) := by rw [h1S0_2]
          have h2 : (S0_corner * ((1 - S) * R))ᴴ * (S0_corner * ((1 - S) * R)) =
              ((1 - S) * R)ᴴ * S0_corner * ((1 - S) * R) := by
            rw [Matrix.conjTranspose_mul, hS0H]
            calc ((1 - S) * R)ᴴ * S0_corner * (S0_corner * ((1 - S) * R))
                = ((1 - S) * R)ᴴ * (S0_corner * S0_corner) * ((1 - S) * R) := by simp only [Matrix.mul_assoc]
              _ = ((1 - S) * R)ᴴ * S0_corner * ((1 - S) * R) := by rw [hS0_2]
          rw [h1, h2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add,
            sub_add_cancel, Matrix.mul_one]
        linarith
      have hrt1 : Real.sqrt (hsNormSq3 ((1 - S0_corner) * (S * R))) ≤ Real.sqrt s0 :=
        Real.sqrt_le_sqrt (le_trans hp1 hℓS_le)
      have hrt2 : Real.sqrt (hsNormSq3 ((1 - S0_corner) * ((1 - S) * R))) ≤ t :=
        Real.sqrt_le_sqrt hp2
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rwa [Real.sq_sqrt (hsNormSq3_nonneg _)] at hsq
  -- Construct unit vector v supported on {q0_3, q1_3, q2_3} orthogonal to range(S₀ R):
  rcases rank2_proj_basis_jsp R hRH hR2 hR_tr with ⟨u, hu_orth, hR_eq⟩
  let a0 := u 0 q0_3; let a1 := u 0 q1_3; let a2 := u 0 q2_3
  let b0 := u 1 q0_3; let b1 := u 1 q1_3; let b2 := u 1 q2_3
  let w0 : ℂ := star (a1 * b2 - a2 * b1)
  let w1 : ℂ := star (a2 * b0 - a0 * b2)
  let w2 : ℂ := star (a0 * b1 - a1 * b0)
  have ⟨h01, h02, h12⟩ := q_distinct_jsp
  let wvec : Q3 → ℂ := fun x =>
    if x = q0_3 then w0 else if x = q1_3 then w1 else if x = q2_3 then w2 else 0
  have hw_ne0 : 0 < vecNormSq wvec := by
    by_contra hle; push Not at hle
    have h0 : vecNormSq wvec = 0 := le_antisymm hle (vecNormSq_nonneg _)
    have hw_zero : ∀ x : Q3, wvec x = 0 := fun x => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hw0_z : a1 * b2 - a2 * b1 = 0 := by
      have h := hw_zero q0_3; simp only [wvec, ↓reduceIte, w0, star_eq_zero] at h; exact h
    have hw1_z : a2 * b0 - a0 * b2 = 0 := by
      have h := hw_zero q1_3; simp only [wvec, ↓reduceIte, h01.symm, w1, star_eq_zero] at h; exact h
    have hw2_z : a0 * b1 - a1 * b0 = 0 := by
      have h := hw_zero q2_3; simp only [wvec, ↓reduceIte, h02.symm, h12.symm, w2, star_eq_zero] at h; exact h
    have hex_dep : ∃ c0 c1 : ℂ, ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 ∧
        c0 * a0 + c1 * b0 = 0 ∧ c0 * a1 + c1 * b1 = 0 ∧ c0 * a2 + c1 * b2 = 0 := by
      by_cases ha : a0 = 0 ∧ a1 = 0 ∧ a2 = 0
      · exact ⟨1, 0, by simp, by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
      · push Not at ha
        have hex_k : (a0 ≠ 0) ∨ (a1 ≠ 0) ∨ (a2 ≠ 0) := by
          by_contra h; push Not at h; exact ha h.1 h.2.1 h.2.2
        rcases hex_k with ha0 | ha1 | ha2
        · let nrm := Real.sqrt (‖b0‖ ^ 2 + ‖a0‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b0 / (nrm : ℂ), -a0 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
          · ring
          · have h1 : b0 * a1 + -a0 * b1 = -(a0 * b1 - a1 * b0) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw2_z]; simp
          · have h1 : b0 * a2 + -a0 * b2 = a2 * b0 - a0 * b2 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw1_z]; simp
        · let nrm := Real.sqrt (‖b1‖ ^ 2 + ‖a1‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b1 / (nrm : ℂ), -a1 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
          · have h1 : b1 * a0 + -a1 * b0 = a0 * b1 - a1 * b0 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw2_z]; simp
          · ring
          · have h1 : b1 * a2 + -a1 * b2 = -(a1 * b2 - a2 * b1) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw0_z]; simp
        · let nrm := Real.sqrt (‖b2‖ ^ 2 + ‖a2‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b2 / (nrm : ℂ), -a2 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
          · have h1 : b2 * a0 + -a2 * b0 = -(a2 * b0 - a0 * b2) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw1_z]; simp
          · have h1 : b2 * a1 + -a2 * b1 = a1 * b2 - a2 * b1 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw0_z]; simp
          · ring
    rcases hex_dep with ⟨c0, c1, hc_norm, hd0, hd1, hd2⟩
    let u_bad : Q3 → ℂ := fun x => c0 * u 0 x + c1 * u 1 x
    have hu_bad_norm : vecNormSq u_bad = 1 := by
      have hC : (vecNormSq u_bad : ℂ) = 1 := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        have h1 : ∑ x : Q3, ((‖u_bad x‖ ^ 2 : ℝ) : ℂ) = ∑ x : Q3, star (u_bad x) * u_bad x :=
          Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1]
        have hexp : ∑ x : Q3, star (u_bad x) * u_bad x =
            star c0 * c0 * (∑ x : Q3, star (u 0 x) * u 0 x) +
            star c0 * c1 * (∑ x : Q3, star (u 0 x) * u 1 x) +
            star c1 * c0 * (∑ x : Q3, star (u 1 x) * u 0 x) +
            star c1 * c1 * (∑ x : Q3, star (u 1 x) * u 1 x) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by
            dsimp only [u_bad]; simp only [star_add, star_mul]; ring
        rw [hexp, hu_orth 0 0, hu_orth 0 1, hu_orth 1 0, hu_orth 1 1]
        simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
        have hsq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hsq, hsq, ← Complex.ofReal_add, hc_norm]; simp
      exact_mod_cast hC
    have hS0_ubad : S0_corner.mulVec u_bad = 0 := by
      funext x
      simp only [Matrix.mulVec, dotProduct, S0_corner, Matrix.of_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single x]
      · by_cases hx : isCorner3 x
        · simp only [true_and, hx, ↓reduceIte, one_mul]
          rcases hx with rfl | rfl | rfl
          · exact hd0
          · exact hd1
          · exact hd2
        · simp [hx]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hge1 : 1 ≤ ℓR := by
      have hRu : R.mulVec u_bad = u_bad := by
        rw [hR_eq, Matrix.add_mulVec]
        funext x
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, outer3, Matrix.of_apply, u_bad]
        have hsum : ∀ i : Fin 2, ∑ y : Q3, u i x * star (u i y) * (c0 * u 0 y + c1 * u 1 y) =
            u i x * (c0 * ∑ y : Q3, star (u i y) * u 0 y + c1 * ∑ y : Q3, star (u i y) * u 1 y) := fun i => by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsum 0, hsum 1, hu_orth 0 0, hu_orth 0 1, hu_orth 1 0, hu_orth 1 1]
        simp; ring
      have h1 : ℓR ≥ vecNormSq (((1 - S0_corner) * R).mulVec u_bad) := by
        dsimp only [ℓR]; unfold vecNormSq hsNormSq3
        refine Finset.sum_le_sum fun x _ => ?_
        have hcs : ‖(((1 - S0_corner) * R).mulVec u_bad) x‖ ^ 2 ≤
            (∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ ^ 2) * vecNormSq u_bad := by
          have h1' : ‖∑ y : Q3, ((1 - S0_corner) * R) x y * u_bad y‖ ≤
              ∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ * ‖u_bad y‖ := by
            calc ‖∑ y : Q3, ((1 - S0_corner) * R) x y * u_bad y‖
                ≤ ∑ y : Q3, ‖((1 - S0_corner) * R) x y * u_bad y‖ := norm_sum_le _ _
              _ = ∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ * ‖u_bad y‖ := by
                  refine Finset.sum_congr rfl fun y _ => norm_mul _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1' 2
          exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun y : Q3 => ‖((1 - S0_corner) * R) x y‖) (fun y : Q3 => ‖u_bad y‖))
        rw [hu_bad_norm, mul_one] at hcs; exact hcs
      rw [← Matrix.mulVec_mulVec, hRu, Matrix.sub_mulVec, Matrix.one_mulVec, hS0_ubad, sub_zero,
        hu_bad_norm] at h1
      exact h1
    linarith
  let wn : ℝ := Real.sqrt (vecNormSq wvec)
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hw_ne0
  let v : Q3 → ℂ := fun x => wvec x / (wn : ℂ)
  have hv_supp : ∀ x : Q3, ¬isCorner3 x → v x = 0 := fun x hx => by
    have h0 : x ≠ q0_3 := fun h => hx (Or.inl h)
    have h1 : x ≠ q1_3 := fun h => hx (Or.inr (Or.inl h))
    have h2 : x ≠ q2_3 := fun h => hx (Or.inr (Or.inr h))
    simp [v, wvec, h0, h1, h2]
  have hv1 : vecNormSq v = 1 := by
    unfold vecNormSq
    have hterm : ∀ x : Q3, ‖v x‖ ^ 2 = ‖wvec x‖ ^ 2 / vecNormSq wvec := fun x => by
      dsimp only [v]
      rw [norm_div, Complex.norm_of_nonneg (le_of_lt hwn_pos), div_pow, Real.sq_sqrt (le_of_lt hw_ne0)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self (ne_of_gt hw_ne0)
  let R0 : M3 := S0_corner - outer3 v
  have hv_orth_u : ∀ i : Fin 2, ∑ x : Q3, star (v x) * u i x = 0 := by
    intro i
    have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [v, wvec, ↓reduceIte, h01.symm, h02.symm, h12.symm, star_div₀, w0, w1, w2,
        Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one]; dsimp only [a0, a1, a2, b0, b1, b2]; ring
    · intro x _ hx
      have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
      simp [hv_supp x hnot]
  have hovR : outer3 v * R = 0 := by
    rw [hR_eq, Matrix.mul_add]
    have hterm : ∀ i : Fin 2, outer3 v * outer3 (u i) = 0 := fun i => by
      ext x y
      simp only [Matrix.mul_apply, outer3, Matrix.of_apply, Matrix.zero_apply]
      have hfac : ∑ w : Q3, v x * star (v w) * (u i w * star (u i y)) =
          v x * (∑ w : Q3, star (v w) * u i w) * star (u i y) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hfac, hv_orth_u i]; ring
    rw [hterm 0, hterm 1, add_zero]
  have ⟨hS0H, hS0_2, hS0_tr⟩ := S0_corner_props
  have hS0_ov : S0_corner * outer3 v = outer3 v := by
    ext x y
    simp only [Matrix.mul_apply, S0_corner, outer3, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hx : isCorner3 x
      · simp [hx]
      · simp [hx, hv_supp x hx]
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hov_H : (outer3 v)ᴴ = outer3 v := by
    ext x y; simp only [outer3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
  have hov_S0 : outer3 v * S0_corner = outer3 v := by
    have h := congr_arg Matrix.conjTranspose hS0_ov
    rw [Matrix.conjTranspose_mul, hS0H, hov_H] at h; exact h
  have hov_2 : outer3 v * outer3 v = outer3 v := by
    ext x y
    simp only [outer3, Matrix.mul_apply, Matrix.of_apply]
    have hfac : ∑ w : Q3, v x * star (v w) * (v w * star (v y)) =
        v x * star (v y) * ∑ w : Q3, star (v w) * v w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    have h1 : ∑ w : Q3, star (v w) * v w = 1 := by
      have h : ∑ w : Q3, star (v w) * v w = (vecNormSq v : ℂ) := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun w _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h, hv1]; simp
    rw [hfac, h1, mul_one]
  have hov_tr : (outer3 v).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, outer3, Matrix.of_apply]
    have h : ∑ x : Q3, v x * star (v x) = (vecNormSq v : ℂ) := by
      unfold vecNormSq; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h, hv1]; simp
  have hR0H : R0ᴴ = R0 := by dsimp only [R0]; rw [Matrix.conjTranspose_sub, hS0H, hov_H]
  have hR0_2 : R0 * R0 = R0 := by
    dsimp only [R0]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS0_2, hS0_ov, hov_S0, hov_2]; abel
  have hR0_tr : R0.trace = 2 := by
    dsimp only [R0]; rw [Matrix.trace_sub, hS0_tr, hov_tr]; norm_num
  have hR0_S0_l : S0_corner * R0 = R0 := by
    dsimp only [R0]; rw [Matrix.mul_sub, hS0_2, hS0_ov]
  have hR0_S0_r : R0 * S0_corner = R0 := by
    dsimp only [R0]; rw [Matrix.sub_mul, hS0_2, hov_S0]
  have hR0_R : R0 * R = S0_corner * R := by
    dsimp only [R0]; rw [Matrix.sub_mul, hovR, sub_zero]
  -- Apply Section 3 shared compression theorem (Eqs. 4 and 5) to (R, R0) and (S, S0_corner):
  have ⟨hR_eq4, hR_eq5⟩ := sec3_corner_compression_eq4_eq5 R R0 hRH hR2 hR0H hR0_2
    (by rw [hR0_tr, hR_tr]) hR0_S0_l hR0_S0_r hR0_R
  have ⟨hS_eq4, hS_eq5⟩ := sec3_corner_compression_eq4_eq5 S S0_corner hSH hS2 hS0H hS0_2
    (by rw [hS0_tr, hS_tr]) hS0_2 hS0_2 rfl
  -- Exact corner traces of R0 and S0_corner on ZZZ and S4:
  set l0 : ℝ := ‖v q0_3‖ ^ 2
  set l1 : ℝ := ‖v q1_3‖ ^ 2
  set l2 : ℝ := ‖v q2_3‖ ^ 2
  have hl_sum : l0 + l1 + l2 = 1 := by
    have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : ∑ x : Q3, ‖v x‖ ^ 2 = l0 + l1 + l2 := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]; ring
      · intro x _ hx
        have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
        simp [hv_supp x hnot]
    have h2 : ∑ x : Q3, ‖v x‖ ^ 2 = 1 := hv1
    linarith
  have hZ3_diag : ∀ x y : Q3, pauli3 Z3_jsp x y =
      if x = y then ∏ k : Fin 3, (if x k then (-1 : ℂ) else 1) else 0 := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, pauli3, Z3_jsp]
      refine Finset.prod_congr rfl fun k _ => by cases x k <;> simp [pauli1]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ k : Fin 3, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      cases hx : x k <;> cases hy : y k <;> simp_all [Z3_jsp, pauli1]
  have hZ3_tr : ∀ M : M3, (pauli3 Z3_jsp * M).trace =
      ∑ x : Q3, (∏ k : Fin 3, (if x k then (-1 : ℂ) else 1)) * M x x := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hZ3_diag]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hpar0 : (∏ k : Fin 3, (if q0_3 k then (-1 : ℂ) else 1)) = 1 := by
    rw [Fin.prod_univ_three]; simp [q0_3]
  have hpar1 : (∏ k : Fin 3, (if q1_3 k then (-1 : ℂ) else 1)) = -1 := by
    rw [Fin.prod_univ_three]; simp [q1_3, q0_3]
  have hpar2 : (∏ k : Fin 3, (if q2_3 k then (-1 : ℂ) else 1)) = -1 := by
    rw [Fin.prod_univ_three]; simp [q2_3, q0_3]
  have hS0_ZZZ : ((pauli3 Z3_jsp * S0_corner).trace).re = -1 := by
    rw [hZ3_tr]
    have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ x : Q3, (∏ k : Fin 3, (if x k then (-1 : ℂ) else 1)) * S0_corner x x =
        ∑ x ∈ ({q0_3, q1_3, q2_3} : Finset Q3),
          (∏ k : Fin 3, (if x k then (-1 : ℂ) else 1)) * S0_corner x x := by
      symm; refine Finset.sum_subset hsub fun x _ hx => ?_
      have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
      simp [S0_corner, hnot]
    rw [hsum, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, hpar0, hpar1, hpar2]
    have hc0 : S0_corner q0_3 q0_3 = 1 := by simp [S0_corner, isCorner3]
    have hc1 : S0_corner q1_3 q1_3 = 1 := by simp [S0_corner, isCorner3]
    have hc2 : S0_corner q2_3 q2_3 = 1 := by simp [S0_corner, isCorner3]
    rw [hc0, hc1, hc2]; norm_num
  have hR0_ZZZ : ((pauli3 Z3_jsp * R0).trace).re = -2 * l0 := by
    have htr_ov : ((pauli3 Z3_jsp * outer3 v).trace).re = l0 - l1 - l2 := by
      rw [hZ3_tr]
      have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
      have hsum : ∑ x : Q3, (∏ k : Fin 3, (if x k then (-1 : ℂ) else 1)) * outer3 v x x =
          ∑ x ∈ ({q0_3, q1_3, q2_3} : Finset Q3),
            (∏ k : Fin 3, (if x k then (-1 : ℂ) else 1)) * outer3 v x x := by
        symm; refine Finset.sum_subset hsub fun x _ hx => ?_
        have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
        simp [outer3, hv_supp x hnot]
      rw [hsum, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, hpar0, hpar1, hpar2]
      have hsq : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [outer3, Matrix.of_apply, one_mul, neg_mul, Complex.add_re, Complex.neg_re, hsq]
      dsimp only [l0, l1, l2]; ring
    dsimp only [R0]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hS0_ZZZ, htr_ov]
    linarith
  -- Eq. (4): |a_ssn - 2 * l0| ≤ E, so l_lo ≤ l0 ≤ l_hi:
  have hZZZ_RS : |((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re| ≤ q0 := by
    have hZ_eq : pureToW3 (fun _ => 2) = Z3_jsp := rfl
    have hR_L3 : ((pauli3 Z3_jsp * R).trace).re = L3_vec R (fun _ => 2) := by
      unfold L3_vec; rw [hZ_eq]
    have hS_L3 : ((pauli3 Z3_jsp * S).trace).re = L3_vec S (fun _ => 2) := by
      unfold L3_vec; rw [hZ_eq]
    rw [hR_L3, hS_L3]
    have hsq : (L3_vec R (fun _ => 2) - a_ssn * L3_vec S (fun _ => 2)) ^ 2 ≤
        L3_distSq R S a_ssn :=
      Finset.single_le_sum
        (f := fun u : W3Pure => (L3_vec R u - a_ssn * L3_vec S u) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => 2))
    calc |L3_vec R (fun _ => 2) - a_ssn * L3_vec S (fun _ => 2)|
        = Real.sqrt ((L3_vec R (fun _ => 2) - a_ssn * L3_vec S (fun _ => 2)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ q0 := Real.sqrt_le_sqrt hsq
  have ha_nn : 0 ≤ a_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.1
  have hEq4 : |a_ssn - 2 * l0| ≤ E := by
    have hdecomp : a_ssn - 2 * l0 =
        (((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re) -
        ((pauli3 Z3_jsp * (R - R0)).trace).re +
        a_ssn * ((pauli3 Z3_jsp * (S - S0_corner)).trace).re := by
      have h1 : ((pauli3 Z3_jsp * (R - R0)).trace).re =
          ((pauli3 Z3_jsp * R).trace).re - ((pauli3 Z3_jsp * R0).trace).re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have h2 : ((pauli3 Z3_jsp * (S - S0_corner)).trace).re =
          ((pauli3 Z3_jsp * S).trace).re - ((pauli3 Z3_jsp * S0_corner).trace).re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [h1, h2, hR0_ZZZ, hS0_ZZZ]
      ring
    rw [hdecomp]
    have htri : |(((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re) -
        ((pauli3 Z3_jsp * (R - R0)).trace).re +
        a_ssn * ((pauli3 Z3_jsp * (S - S0_corner)).trace).re| ≤
        |((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re| +
        |((pauli3 Z3_jsp * (R - R0)).trace).re| +
        a_ssn * |((pauli3 Z3_jsp * (S - S0_corner)).trace).re| := by
      have h1 := abs_add_le
        ((((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re) -
          ((pauli3 Z3_jsp * (R - R0)).trace).re)
        (a_ssn * ((pauli3 Z3_jsp * (S - S0_corner)).trace).re)
      have h2 := abs_sub
        (((pauli3 Z3_jsp * R).trace).re - a_ssn * ((pauli3 Z3_jsp * S).trace).re)
        ((pauli3 Z3_jsp * (R - R0)).trace).re
      rw [abs_mul, abs_of_nonneg ha_nn] at h1
      linarith
    have hS_term : a_ssn * |((pauli3 Z3_jsp * (S - S0_corner)).trace).re| ≤ 2 * a_ssn * s0 := by
      nlinarith only [hS_eq4, hℓS_le, ha_nn]
    linarith only [htri, hZZZ_RS, hR_eq4, hℓR_le, hS_term]
  have hl_bounds : l_lo ≤ l0 ∧ l0 ≤ l_hi := by
    rw [abs_le] at hEq4
    dsimp only [l_lo, l_hi]
    constructor <;> linarith
  -- Exact norm of R0 on S4 = 2 √(l0 (1 - l0)), and S0_corner vanishes on S4:
  have hR0_S4 : Real.sqrt (L3_vec R0 uZZX_jsp ^ 2 + L3_vec R0 uZZY_jsp ^ 2 +
      L3_vec R0 uZXZ_jsp ^ 2 + L3_vec R0 uZYZ_jsp ^ 2) = 2 * Real.sqrt (l0 * (1 - l0)) := by
    have ⟨h2, h1⟩ := single_flip_traces_eq_complex R0 hR0H
    have hc2 : c_bit2_def R0 = -(v q0_3 * star (v q1_3)) := by
      dsimp only [c_bit2_def, R0]
      simp only [Matrix.sub_apply, S0_corner, outer3, Matrix.of_apply]
      have hnot1 : ¬isCorner3 q011_jsp := by decide
      have hnot2 : ¬isCorner3 q100_jsp := by decide
      have hnot3 : ¬isCorner3 q110_jsp := by decide
      rw [hv_supp q011_jsp hnot1, hv_supp q100_jsp hnot2, hv_supp q110_jsp hnot3]
      have hne1 : q2_3 ≠ q011_jsp := by decide
      have hne2 : q100_jsp ≠ q101_jsp := by decide
      have hne3 : q110_jsp ≠ q111_jsp := by decide
      simp [h01, hne1, hne2, hne3]
    have hc1 : c_bit1_def R0 = -(v q0_3 * star (v q2_3)) := by
      dsimp only [c_bit1_def, R0]
      simp only [Matrix.sub_apply, S0_corner, outer3, Matrix.of_apply]
      have hnot1 : ¬isCorner3 q011_jsp := by decide
      have hnot2 : ¬isCorner3 q100_jsp := by decide
      have hnot3 : ¬isCorner3 q101_jsp := by decide
      rw [hv_supp q011_jsp hnot1, hv_supp q100_jsp hnot2, hv_supp q101_jsp hnot3]
      have hne1 : q1_3 ≠ q011_jsp := by decide
      have hne2 : q100_jsp ≠ q110_jsp := by decide
      have hne3 : q101_jsp ≠ q111_jsp := by decide
      simp [h02, hne1, hne2, hne3]
    have hsum4 : L3_vec R0 uZZX_jsp ^ 2 + L3_vec R0 uZZY_jsp ^ 2 +
        L3_vec R0 uZXZ_jsp ^ 2 + L3_vec R0 uZYZ_jsp ^ 2 = 4 * (l0 * (1 - l0)) := by
      rw [hc2, norm_neg, norm_mul, norm_star, mul_pow] at h2
      rw [hc1, norm_neg, norm_mul, norm_star, mul_pow] at h1
      dsimp only [l0, l1, l2] at hl_sum ⊢
      linear_combination h2 + h1 + 4 * ‖v q0_3‖ ^ 2 * hl_sum
    rw [hsum4, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hS0_S4_zero : L3_vec S0_corner uZZX_jsp = 0 ∧ L3_vec S0_corner uZZY_jsp = 0 ∧
      L3_vec S0_corner uZXZ_jsp = 0 ∧ L3_vec S0_corner uZYZ_jsp = 0 := by
    have ⟨h2, h1⟩ := single_flip_traces_eq_complex S0_corner hS0H
    have hc2 : c_bit2_def S0_corner = 0 := by
      dsimp only [c_bit2_def, S0_corner]
      simp only [Matrix.of_apply]
      have hne1 : q2_3 ≠ q011_jsp := by decide
      have hne2 : q100_jsp ≠ q101_jsp := by decide
      have hne3 : q110_jsp ≠ q111_jsp := by decide
      simp [h01, hne1, hne2, hne3]
    have hc1 : c_bit1_def S0_corner = 0 := by
      dsimp only [c_bit1_def, S0_corner]
      simp only [Matrix.of_apply]
      have hne1 : q1_3 ≠ q011_jsp := by decide
      have hne2 : q100_jsp ≠ q110_jsp := by decide
      have hne3 : q101_jsp ≠ q111_jsp := by decide
      simp [h02, hne1, hne2, hne3]
    rw [hc2, norm_zero] at h2; rw [hc1, norm_zero] at h1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [h2, h1, sq_nonneg (L3_vec S0_corner uZZX_jsp),
      sq_nonneg (L3_vec S0_corner uZZY_jsp), sq_nonneg (L3_vec S0_corner uZXZ_jsp),
      sq_nonneg (L3_vec S0_corner uZYZ_jsp)]
  -- Eq. (6): 2 √(l0 (1 - l0)) ≤ q0 + B by 4D Euclidean triangle inequality:
  have hL3_sub : ∀ (M1 M2 : M3) (u : W3Pure), L3_vec (M1 - M2) u = L3_vec M1 u - L3_vec M2 u := by
    intro M1 M2 u; unfold L3_vec; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have htri4 : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ),
      Real.sqrt ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 + (x3 + y3) ^ 2 + (x4 + y4) ^ 2) ≤
        Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
        Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4
    rw [Real.sqrt_le_left (by positivity)]
    have hcs : (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) ^ 2 ≤
        (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
      nlinarith only [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
        sq_nonneg (x1 * y4 - x4 * y1), sq_nonneg (x2 * y3 - x3 * y2),
        sq_nonneg (x2 * y4 - x4 * y2), sq_nonneg (x3 * y4 - x4 * y3)]
    have hrt : x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 ≤
        Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) *
        Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs
    have hsq : (Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
        Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2)) ^ 2 =
        (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) + (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) +
        2 * (Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) *
          Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2)) := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    nlinarith only [hrt, hsq]
  have hS4_q0 : Real.sqrt ((L3_vec R uZZX_jsp - a_ssn * L3_vec S uZZX_jsp) ^ 2 +
      (L3_vec R uZZY_jsp - a_ssn * L3_vec S uZZY_jsp) ^ 2 +
      (L3_vec R uZXZ_jsp - a_ssn * L3_vec S uZXZ_jsp) ^ 2 +
      (L3_vec R uZYZ_jsp - a_ssn * L3_vec S uZYZ_jsp) ^ 2) ≤ q0 := by
    refine Real.sqrt_le_sqrt ?_
    let S4 : Finset W3Pure := {uZZX_jsp, uZZY_jsp, uZXZ_jsp, uZYZ_jsp}
    have hle : ∑ u ∈ S4, (L3_vec R u - a_ssn * L3_vec S u) ^ 2 ≤ L3_distSq R S a_ssn :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S4) fun _ _ _ => sq_nonneg _
    have hd1 : uZZX_jsp ∉ ({uZZY_jsp, uZXZ_jsp, uZYZ_jsp} : Finset W3Pure) := by decide
    have hd2 : uZZY_jsp ∉ ({uZXZ_jsp, uZYZ_jsp} : Finset W3Pure) := by decide
    have hd3 : uZXZ_jsp ∉ ({uZYZ_jsp} : Finset W3Pure) := by decide
    dsimp only [S4] at hle
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_singleton] at hle
    linarith only [hle]
  have hEq6 : 2 * Real.sqrt (l0 * (1 - l0)) ≤ q0 + B := by
    rw [← hR0_S4]
    have hid : ∀ u : W3Pure, L3_vec S0_corner u = 0 →
        L3_vec R0 u = ((L3_vec R u - a_ssn * L3_vec S u) + (-L3_vec (R - R0) u)) +
          (a_ssn * L3_vec (S - S0_corner) u) := fun u h0 => by
      rw [hL3_sub R R0 u, hL3_sub S S0_corner u, h0]; ring
    rw [hid uZZX_jsp hS0_S4_zero.1, hid uZZY_jsp hS0_S4_zero.2.1,
      hid uZXZ_jsp hS0_S4_zero.2.2.1, hid uZYZ_jsp hS0_S4_zero.2.2.2]
    have h1 := htri4
      ((L3_vec R uZZX_jsp - a_ssn * L3_vec S uZZX_jsp) + -L3_vec (R - R0) uZZX_jsp)
      ((L3_vec R uZZY_jsp - a_ssn * L3_vec S uZZY_jsp) + -L3_vec (R - R0) uZZY_jsp)
      ((L3_vec R uZXZ_jsp - a_ssn * L3_vec S uZXZ_jsp) + -L3_vec (R - R0) uZXZ_jsp)
      ((L3_vec R uZYZ_jsp - a_ssn * L3_vec S uZYZ_jsp) + -L3_vec (R - R0) uZYZ_jsp)
      (a_ssn * L3_vec (S - S0_corner) uZZX_jsp)
      (a_ssn * L3_vec (S - S0_corner) uZZY_jsp)
      (a_ssn * L3_vec (S - S0_corner) uZXZ_jsp)
      (a_ssn * L3_vec (S - S0_corner) uZYZ_jsp)
    have h2 := htri4
      (L3_vec R uZZX_jsp - a_ssn * L3_vec S uZZX_jsp)
      (L3_vec R uZZY_jsp - a_ssn * L3_vec S uZZY_jsp)
      (L3_vec R uZXZ_jsp - a_ssn * L3_vec S uZXZ_jsp)
      (L3_vec R uZYZ_jsp - a_ssn * L3_vec S uZYZ_jsp)
      (-L3_vec (R - R0) uZZX_jsp) (-L3_vec (R - R0) uZZY_jsp)
      (-L3_vec (R - R0) uZXZ_jsp) (-L3_vec (R - R0) uZYZ_jsp)
    have hneg : (-L3_vec (R - R0) uZZX_jsp) ^ 2 + (-L3_vec (R - R0) uZZY_jsp) ^ 2 +
        (-L3_vec (R - R0) uZXZ_jsp) ^ 2 + (-L3_vec (R - R0) uZYZ_jsp) ^ 2 =
        L3_vec (R - R0) uZZX_jsp ^ 2 + L3_vec (R - R0) uZZY_jsp ^ 2 +
        L3_vec (R - R0) uZXZ_jsp ^ 2 + L3_vec (R - R0) uZYZ_jsp ^ 2 := by ring
    have ha_pull : Real.sqrt ((a_ssn * L3_vec (S - S0_corner) uZZX_jsp) ^ 2 +
        (a_ssn * L3_vec (S - S0_corner) uZZY_jsp) ^ 2 +
        (a_ssn * L3_vec (S - S0_corner) uZXZ_jsp) ^ 2 +
        (a_ssn * L3_vec (S - S0_corner) uZYZ_jsp) ^ 2) =
        a_ssn * Real.sqrt (L3_vec (S - S0_corner) uZZX_jsp ^ 2 +
          L3_vec (S - S0_corner) uZZY_jsp ^ 2 +
          L3_vec (S - S0_corner) uZXZ_jsp ^ 2 +
          L3_vec (S - S0_corner) uZYZ_jsp ^ 2) := by
      have hfac : (a_ssn * L3_vec (S - S0_corner) uZZX_jsp) ^ 2 +
          (a_ssn * L3_vec (S - S0_corner) uZZY_jsp) ^ 2 +
          (a_ssn * L3_vec (S - S0_corner) uZXZ_jsp) ^ 2 +
          (a_ssn * L3_vec (S - S0_corner) uZYZ_jsp) ^ 2 =
          a_ssn ^ 2 * (L3_vec (S - S0_corner) uZZX_jsp ^ 2 +
            L3_vec (S - S0_corner) uZZY_jsp ^ 2 +
            L3_vec (S - S0_corner) uZXZ_jsp ^ 2 +
            L3_vec (S - S0_corner) uZYZ_jsp ^ 2) := by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg a_ssn), Real.sqrt_sq ha_nn]
    rw [hneg] at h2
    rw [ha_pull] at h1
    have hR_mono : (1 + Real.sqrt 2) * ℓR + 2 * Real.sqrt ℓR ≤
        (1 + Real.sqrt 2) * L2 + 2 * Real.sqrt L2 := by
      have hrt := Real.sqrt_le_sqrt hℓR_le
      nlinarith only [hℓR_le, hrt, Real.sqrt_nonneg 2]
    have hS_mono : a_ssn * ((1 + Real.sqrt 2) * ℓS + 2 * Real.sqrt ℓS) ≤
        a_ssn * ((1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0) := by
      have hrt := Real.sqrt_le_sqrt hℓS_le
      have h1' : (1 + Real.sqrt 2) * ℓS + 2 * Real.sqrt ℓS ≤
          (1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0 := by
        nlinarith only [hℓS_le, hrt, Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_left h1' ha_nn
    have hS_comb := mul_le_mul_of_nonneg_left hS_eq5 ha_nn
    linarith only [h1, h2, hS4_q0, hR_eq5, hR_mono, hS_comb, hS_mono]
  -- Monotonicity of x ↦ x (1 - x) on [0, 1/2] gives l_lo (1 - l_lo) ≤ l0 (1 - l0), contradicting hcert_gt:
  have hprod_le : l_lo * (1 - l_lo) ≤ l0 * (1 - l0) := by
    have h1 : l0 * (1 - l0) - l_lo * (1 - l_lo) = (l0 - l_lo) * (1 - l0 - l_lo) := by ring
    have h2 : 0 ≤ l0 - l_lo := by linarith only [hl_bounds.1]
    have h3 : 0 ≤ 1 - l0 - l_lo := by linarith only [hl_bounds.1, hl_bounds.2, hl_hi_lt]
    nlinarith only [h1, h2, h3]
  have hrt_le : Real.sqrt (l_lo * (1 - l_lo)) ≤ Real.sqrt (l0 * (1 - l0)) :=
    Real.sqrt_le_sqrt hprod_le
  linarith only [hEq6, hcert_gt, hrt_le]

end IsotropicZeroErrorSchmidt.JointSlackParity

import Mathlib
import SingleSiteNonattainmentCore
import JointSlackParitySimplex
import JointSlackParityCompression

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

noncomputable section

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Section 2: Unconditional `(1, 4)` Matrix Contradiction at `N = 11149/400` -/

set_option maxHeartbeats 2500000 in
/-- **Section 2 unconditional `(1, 4)` joint-slack contradiction**:
For any rank-1 orthogonal projector `R` and rank-4 orthogonal projector `S` on three qubits
(in the aligned 1-qubit basis of `R`) with spin-flip operator norm at most `z ≥ 0` and cross
deficit `κ ≥ 0`, the joint deficit budget Eq. (1) at `ε_jsp = 4359/103600` (`N = 11149/400`)
is impossible (`False`). -/
theorem sec2_jsp_rank_one_four_contradiction (R S : M3) (z κ : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hR1 : R.trace = 1)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hS4 : S.trace = 4)
    (hR_align : ∀ k : Fin 3,
      (pauli3 (oneBodyWord k 1) * R).trace = 0 ∧
      (pauli3 (oneBodyWord k 2) * R).trace = 0 ∧
      0 ≤ ((pauli3 (oneBodyWord k 3) * R).trace).re)
    (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v)
    (hκ_def : 8 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 8 * b_rw -
      (8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
        8 * b_rw) ≤ κ)
    (hEq1 : C1_ssn * z ^ 2 + K_rw * (A_sec3 3 R - 1) +
        (p_rw + c_rw) * L3_distSq S R a_ssn + κ ≤ eps_jsp) :
    False := by
  have hoddR : A_sec3 3 R = 4 - A_sec3 1 R := (rank1_spinFlip_zero R hRH hR2 hR1).2
  let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * R).trace).re
  have hA1R : A_sec3 1 R = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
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
      · have h1w : ∀ (k : Fin 3) (a : Fin 4), a ≠ 0 → pauliWeight3 (oneBodyWord k a) = 1 := by
          intro k a ha
          unfold pauliWeight3 oneBodyWord
          have hf : Finset.univ.filter
              (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k a j ≠ 0) =
              {k} := by
            ext j; by_cases hjk : j = k <;> simp [hjk, ha]
          rw [hf]; simp
        rintro ⟨k, rfl | rfl | rfl⟩
        · exact h1w k 1 (by decide)
        · exact h1w k 2 (by decide)
        · exact h1w k 3 (by decide)
    unfold A_sec3
    rw [hfilt, Finset.sum_biUnion]
    · have hterm : ∀ k : Fin 3, ∑ w ∈ ({oneBodyWord k 1, oneBodyWord k 2, oneBodyWord k 3} : Finset W3),
          ‖(pauli3 w * R).trace‖ ^ 2 = m k ^ 2 := fun k => by
        have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h13 : oneBodyWord k 1 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h23 : oneBodyWord k 2 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        have ⟨hX, hY, _⟩ := hR_align k
        rw [hX, hY, pauli3_norm_sq_eq_re_sq _ R hRH]
        simp [m]
      simp_rw [hterm, Fin.sum_univ_three]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  have hRdiag_nn : ∀ x : Q3, 0 ≤ (R x x).re := fun x => by
    have h := congr_fun (congr_fun hR2 x) x
    have hC : R x x = (∑ y : Q3, ‖R y x‖ ^ 2 : ℝ) := by
      rw [← h, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hhy := congr_fun (congr_fun hRH x) y
      rw [Matrix.conjTranspose_apply] at hhy
      rw [← hhy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRdiag_sum : ∑ x : Q3, (R x x).re = 1 := by
    have h := congr_arg Complex.re hR1
    simpa [Matrix.trace, Matrix.diag_apply] using h
  have hm_eq : ∀ k : Fin 3, m k = ∑ x : Q3, (if x k then -(1 : ℝ) else 1) * (R x x).re := fun k => by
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
    have hsum : ∑ x : Q3, ∑ y : Q3, (if x = y then (if x k then (-1 : ℂ) else 1) else 0) * R y x =
        ∑ x : Q3, (if x k then (-1 : ℂ) else 1) * R x x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp
  have hm_le1 : ∀ k : Fin 3, m k ≤ 1 := fun k => by
    calc m k = ∑ x : Q3, (if x k then -(1 : ℝ) else 1) * (R x x).re := hm_eq k
      _ ≤ ∑ x : Q3, (R x x).re :=
          Finset.sum_le_sum fun x _ => by cases x k <;> simp; linarith [hRdiag_nn x]
      _ = 1 := hRdiag_sum
  have h1_sub_m : ∀ k : Fin 3, (1 - m k) / 2 =
      ∑ x : Q3, (if x k then (1 : ℝ) else 0) * (R x x).re := fun k => by
    have h : 1 - m k = ∑ x : Q3, (if x k then (2 : ℝ) else 0) * (R x x).re := by
      rw [← hRdiag_sum, hm_eq k, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp; ring
    rw [h, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp
  have hunion : 1 - (R q0_3 q0_3).re ≤ (A_sec3 3 R - 1) / 2 := by
    have h1 : 1 - (R q0_3 q0_3).re = ∑ x : Q3, (if x = q0_3 then (0 : ℝ) else 1) * (R x x).re := by
      have hsplit : ∑ x : Q3, (R x x).re =
          (R q0_3 q0_3).re + ∑ x : Q3, (if x = q0_3 then (0 : ℝ) else 1) * (R x x).re := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q0_3)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q0_3)]
        simp only [↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [(Finset.mem_erase.mp hx).1]
      linarith [hRdiag_sum, hsplit]
    have h2 : ∑ x : Q3, (if x = q0_3 then (0 : ℝ) else 1) * (R x x).re ≤
        ∑ k : Fin 3, (1 - m k) / 2 := by
      simp_rw [h1_sub_m]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hRdiag_nn x)
      by_cases hx : x = q0_3
      · subst hx; simp [q0_3]
      · simp only [hx, ↓reduceIte]
        have hex : ∃ k : Fin 3, x k = true := by
          by_contra hall; push Not at hall
          apply hx; funext k; cases hk : x k
          · rfl
          · exact absurd hk (hall k)
        rcases hex with ⟨k, hk⟩
        have hle : (if x k then (1 : ℝ) else 0) ≤ ∑ j : Fin 3, (if x j then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j : Fin 3 => if x j then (1 : ℝ) else 0)
            (fun j _ => by cases x j <;> norm_num) (Finset.mem_univ k)
        simpa [hk] using hle
    have h3 : ∑ k : Fin 3, (1 - m k) / 2 ≤ ∑ k : Fin 3, (1 - m k ^ 2) / 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hm0 : 0 ≤ m k := (hR_align k).2.2
      have hm1 := hm_le1 k
      nlinarith
    have h4 : ∑ k : Fin 3, (1 - m k ^ 2) / 2 = (3 - A_sec3 1 R) / 2 := by
      rw [hA1R, Fin.sum_univ_three]; ring
    linarith
  set δ : ℝ := A_sec3 3 R - 1
  have hδ_nn : 0 ≤ δ := by
    have hle1 : (R q0_3 q0_3).re ≤ 1 := by
      rw [← hRdiag_sum]
      exact Finset.single_le_sum (fun x _ => hRdiag_nn x) (Finset.mem_univ q0_3)
    linarith
  have hL3_nn : 0 ≤ L3_distSq S R a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set q0 : ℝ := Real.sqrt (L3_distSq S R a_ssn)
  have hq0_nn : 0 ≤ q0 := Real.sqrt_nonneg _
  have hq0_sq : q0 ^ 2 = L3_distSq S R a_ssn := Real.sq_sqrt hL3_nn
  set t : ℝ := Real.sqrt (hsNormSq3 ((1 - S) * R))
  -- Section 1 angular cancellation Eq. (2):
  have ht_le : t ≤ ((b_rw - 1) * z +
      Real.sqrt (κ / 4 + (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 := by
    have h := sec1_matrix_angular_cancellation R S 1 4 z κ
      hRH hR2 (by simpa using hR1) (by norm_num) hSH hS2 hz hκ hop (by linarith)
    simpa [t] using h
  -- Section 4 simplex certificate gives L < 1/2 and q + 1 - √(1 - 2 L) < a_ssn:
  have hEq1' : C1_ssn * z ^ 2 + K_rw * δ + (p_rw + c_rw) * q0 ^ 2 + κ ≤ eps_jsp := by
    rw [hq0_sq]; exact hEq1
  have ⟨hL_lt, hqD_lt⟩ := sec4_r1_simplex_contradiction z δ q0 κ t hz hδ_nn hq0_nn hκ (Real.sqrt_nonneg _) hEq1' ht_le
  set q : ℝ := q0 + a_ssn * Real.sqrt (8 * δ)
  set ρ : ℝ := t + Real.sqrt δ
  set e : ℝ := Real.sqrt (2 * z ^ 2 + q ^ 2 / 8)
  set L : ℝ := 8 * (ρ + e) ^ 2 + e ^ 2
  -- Product approximation R0 = |000⟩⟨000|:
  let e0 : Q3 → ℂ := fun x => if x = q0_3 then 1 else 0
  let R0 : M3 := outer3 e0
  have hR0H : R0ᴴ = R0 := by
    ext x y
    by_cases hx : x = q0_3 <;> by_cases hy : y = q0_3 <;>
      simp [R0, outer3, e0, Matrix.conjTranspose_apply, hx, hy]
  have hR0_2 : R0 * R0 = R0 := by
    ext x y
    simp only [R0, outer3, e0, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single q0_3]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ q0_3) h
  have hR0_1 : R0.trace = 1 := by
    simp only [R0, outer3, e0, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single q0_3]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ q0_3) h
  have hRR0 : hsNormSq3 (R - R0) ≤ δ := by
    rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, hRH, hR0H]
    have hexp : (R - R0) * (R - R0) = R + R0 - R * R0 - R0 * R := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hR2, hR0_2]; abel
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hR1, hR0_1,
      Matrix.trace_mul_comm R0 R]
    have htrRR0 : (R * R0).trace = R q0_3 q0_3 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, R0, outer3, e0, Matrix.of_apply]
      rw [Finset.sum_eq_single q0_3]
      · rw [Finset.sum_eq_single q0_3]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ q0_3) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ q0_3) h
    rw [htrRR0]; simp only [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
  have hL3_R0 : Real.sqrt (L3_distSq S R0 a_ssn) ≤ q := by
    have ha_nn : 0 ≤ a_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.1
    have htri : Real.sqrt (L3_distSq S R0 a_ssn) ≤
        q0 + a_ssn * Real.sqrt (L3_distSq R R0 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hcs : (∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u|) ^ 2 ≤
          L3_distSq S R a_ssn * L3_distSq R R0 1 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun u : W3Pure => |L3_vec S u - a_ssn * L3_vec R u|)
          (fun u : W3Pure => |L3_vec R u - L3_vec R0 u|)
        simpa [L3_distSq, sq_abs] using h
      have hcs_rt : ∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u| ≤
          q0 * Real.sqrt (L3_distSq R R0 1) := by
        dsimp only [q0]
        rw [← Real.sqrt_mul hL3_nn]
        exact Real.le_sqrt_of_sq_le hcs
      have h1 : L3_distSq S R0 a_ssn ≤ L3_distSq S R a_ssn + a_ssn ^ 2 * L3_distSq R R0 1 +
          2 * a_ssn * ∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u| := by
        unfold L3_distSq
        calc ∑ u : W3Pure, (L3_vec S u - a_ssn * L3_vec R0 u) ^ 2
            ≤ ∑ u : W3Pure, (|L3_vec S u - a_ssn * L3_vec R u| + a_ssn * |L3_vec R u - L3_vec R0 u|) ^ 2 := by
              refine Finset.sum_le_sum fun u _ => ?_
              have hle : |L3_vec S u - a_ssn * L3_vec R0 u| ≤
                  |L3_vec S u - a_ssn * L3_vec R u| + a_ssn * |L3_vec R u - L3_vec R0 u| := by
                have heq : L3_vec S u - a_ssn * L3_vec R0 u =
                    (L3_vec S u - a_ssn * L3_vec R u) + a_ssn * (L3_vec R u - L3_vec R0 u) := by ring
                rw [heq]
                calc |(L3_vec S u - a_ssn * L3_vec R u) + a_ssn * (L3_vec R u - L3_vec R0 u)|
                    ≤ |L3_vec S u - a_ssn * L3_vec R u| + |a_ssn * (L3_vec R u - L3_vec R0 u)| :=
                      abs_add_le _ _
                  _ = |L3_vec S u - a_ssn * L3_vec R u| + a_ssn * |L3_vec R u - L3_vec R0 u| := by
                      rw [abs_mul, abs_of_nonneg ha_nn]
              rw [← sq_abs (L3_vec S u - a_ssn * L3_vec R0 u)]
              exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = ∑ u : W3Pure, (L3_vec S u - a_ssn * L3_vec R u) ^ 2 +
              a_ssn ^ 2 * ∑ u : W3Pure, (L3_vec R u - 1 * L3_vec R0 u) ^ 2 +
              2 * a_ssn * ∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u| := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by
                simp only [add_sq, sq_abs, mul_pow, one_mul]; ring
      have hL3RR0_nn : 0 ≤ L3_distSq R R0 1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (q0 + a_ssn * Real.sqrt (L3_distSq R R0 1)) ^ 2 =
          L3_distSq S R a_ssn + a_ssn ^ 2 * L3_distSq R R0 1 +
            2 * a_ssn * (q0 * Real.sqrt (L3_distSq R R0 1)) := by
        rw [add_sq, hq0_sq, mul_pow, Real.sq_sqrt hL3RR0_nn]; ring
      have h2a := mul_le_mul_of_nonneg_left hcs_rt (by positivity : (0 : ℝ) ≤ 2 * a_ssn)
      linarith [h1, hsq, h2a]
    have hu_ub : Real.sqrt (L3_distSq R R0 1) ≤ Real.sqrt (8 * δ) := by
      refine Real.sqrt_le_sqrt ?_
      have h := L3_distSq_le_8_hsNormSq R R0 hRH hR0H 1
      simp only [Complex.ofReal_one, one_smul] at h
      linarith
    have := mul_le_mul_of_nonneg_left hu_ub ha_nn
    linarith
  have hρ_ub : Real.sqrt (vecNormSq ((1 - S).mulVec e0)) ≤ ρ := by
    rcases rank1_proj_eq_outer R hRH hR2 hR1 with ⟨ψ, hψ1, hRout⟩
    let ph : ℂ := if ψ q0_3 = 0 then 1 else star (ψ q0_3) / (‖ψ q0_3‖ : ℂ)
    have hph_norm : ‖ph‖ = 1 := by
      dsimp only [ph]
      split_ifs with h0
      · simp
      · rw [norm_div, norm_star, Complex.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    let ψ' : Q3 → ℂ := fun x => ph * ψ x
    have hψ'_out : R = outer3 ψ' := by
      rw [hRout]; ext x y
      simp only [outer3, Matrix.of_apply, ψ', star_mul]
      have hph1 : ph * star ph = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hph_norm]; simp
      calc ψ x * star (ψ y) = (ph * star ph) * (ψ x * star (ψ y)) := by rw [hph1, one_mul]
        _ = ph * ψ x * (star (ψ y) * star ph) := by ring
    have hψ'_0 : ψ' q0_3 = (‖ψ q0_3‖ : ℂ) := by
      dsimp only [ψ', ph]
      split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
        have hne : (‖ψ q0_3‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        rw [sq, mul_div_cancel_right₀ _ hne]
    have hψ'_norm : vecNormSq ψ' = 1 := by
      unfold vecNormSq
      have h : ∀ x : Q3, ‖ψ' x‖ ^ 2 = ‖ψ x‖ ^ 2 := fun x => by
        dsimp only [ψ']; rw [norm_mul, hph_norm, one_mul]
      simp_rw [h]; exact hψ1
    have hR00 : (R q0_3 q0_3).re = ‖ψ q0_3‖ ^ 2 := by
      have h := congr_fun (congr_fun hRout q0_3) q0_3
      simp only [outer3, Matrix.of_apply] at h
      rw [h, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiff_ψ : vecNormSq (e0 - ψ') ≤ δ := by
      have hexp : vecNormSq (e0 - ψ') = 2 * (1 - ‖ψ q0_3‖) := by
        unfold vecNormSq
        have hterm : ∀ x : Q3, ‖e0 x - ψ' x‖ ^ 2 =
            ‖e0 x‖ ^ 2 + ‖ψ' x‖ ^ 2 - 2 * (star (e0 x) * ψ' x).re := fun x => by
          rw [Complex.sq_norm, Complex.normSq_sub]
          have hre : (e0 x * star (ψ' x)).re = (star (e0 x) * ψ' x).re := by simp
          rw [Complex.sq_norm, Complex.sq_norm, ← Complex.star_def, hre]
        simp_rw [Pi.sub_apply, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have he0_1 : ∑ x : Q3, ‖e0 x‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single q0_3]
          · simp [e0]
          · intro x _ hx; simp [e0, hx]
          · intro h; exact absurd (Finset.mem_univ q0_3) h
        have hin : ∑ x : Q3, (star (e0 x) * ψ' x).re = ‖ψ q0_3‖ := by
          rw [Finset.sum_eq_single q0_3]
          · simp [e0, hψ'_0]
          · intro x _ hx; simp [e0, hx]
          · intro h; exact absurd (Finset.mem_univ q0_3) h
        rw [he0_1, show ∑ x : Q3, ‖ψ' x‖ ^ 2 = 1 from hψ'_norm, hin]; ring
      have hle1 : ‖ψ q0_3‖ ≤ 1 := by
        have hsq : ‖ψ q0_3‖ ^ 2 ≤ 1 := by
          rw [← hψ1]
          exact Finset.single_le_sum (f := fun x => ‖ψ x‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ q0_3)
        nlinarith [norm_nonneg (ψ q0_3)]
      rw [hexp]; linarith [hunion, hR00, mul_nonneg (norm_nonneg (ψ q0_3)) (sub_nonneg.mpr hle1)]
    have h1S_ψ : vecNormSq ((1 - S).mulVec ψ') = hsNormSq3 ((1 - S) * R) := by
      rw [hψ'_out]
      unfold vecNormSq hsNormSq3
      have hterm : ∀ x y : Q3, ‖((1 - S) * outer3 ψ') x y‖ ^ 2 =
          ‖((1 - S).mulVec ψ') x‖ ^ 2 * ‖ψ' y‖ ^ 2 := fun x y => by
        have heq : ((1 - S) * outer3 ψ') x y = ((1 - S).mulVec ψ') x * star (ψ' y) := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, outer3, Matrix.of_apply,
            Finset.sum_mul, mul_assoc]
        rw [heq, norm_mul, norm_star, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      have h1 : ∑ y : Q3, ‖ψ' y‖ ^ 2 = 1 := hψ'_norm
      simp_rw [h1, mul_one]
    have h1S_contr : vecNormSq ((1 - S).mulVec (e0 - ψ')) ≤ vecNormSq (e0 - ψ') := by
      have hS_nn : 0 ≤ vecNormSq (S.mulVec (e0 - ψ')) := vecNormSq_nonneg _
      have hsum : vecNormSq ((1 - S).mulVec (e0 - ψ')) + vecNormSq (S.mulVec (e0 - ψ')) =
          vecNormSq (e0 - ψ') := by
        have hC : ((vecNormSq ((1 - S).mulVec (e0 - ψ')) + vecNormSq (S.mulVec (e0 - ψ')) : ℝ) : ℂ) =
            (vecNormSq (e0 - ψ') : ℂ) := by
          have hvec : ∀ (P : M3) (v : Q3 → ℂ), Pᴴ = P → P * P = P →
              (vecNormSq (P.mulVec v) : ℂ) = ∑ x : Q3, star (v x) * (P.mulVec v) x := by
            intro P v hPH' hP2'
            unfold vecNormSq; rw [Complex.ofReal_sum]
            have h1 : ∑ x : Q3, ((‖(P.mulVec v) x‖ ^ 2 : ℝ) : ℂ) =
                ∑ x : Q3, star ((P.mulVec v) x) * (P.mulVec v) x :=
              Finset.sum_congr rfl fun x _ => by
                rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            rw [h1]
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
            simp_rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            have h2 : ∑ x : Q3, ∑ z : Q3, star (v y) * star (P x y) * (P x z * v z) =
                star (v y) * ∑ z : Q3, (∑ x : Q3, P y x * P x z) * v z := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hxy := congr_fun (congr_fun hPH' y) x
              rw [Matrix.conjTranspose_apply] at hxy
              rw [hxy]; ring
            rw [h2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hP := congr_fun (congr_fun hP2' y) z
            simpa [Matrix.mul_apply] using congr_arg (fun c => star (v y) * (c * v z)) hP
          have h1SH : (1 - S)ᴴ = 1 - S := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSH]
          have h1S2 : (1 - S) * (1 - S) = 1 - S := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS2]; abel
          rw [Complex.ofReal_add, hvec (1 - S) _ h1SH h1S2, hvec S _ hSH hS2,
            ← Finset.sum_add_distrib]
          unfold vecNormSq; rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hadd : ((1 - S).mulVec (e0 - ψ')) x + (S.mulVec (e0 - ψ')) x = (e0 - ψ') x := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]; simp
          rw [← mul_add, hadd, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact_mod_cast hC
      linarith
    have hsplit_e0 : (1 - S).mulVec e0 = (1 - S).mulVec ψ' + (1 - S).mulVec (e0 - ψ') := by
      rw [← Matrix.mulVec_add, add_sub_cancel]
    rw [hsplit_e0]
    have htri := vecNormSq_add_le ((1 - S).mulVec ψ') ((1 - S).mulVec (e0 - ψ'))
    rw [h1S_ψ] at htri
    have hrt2 : Real.sqrt (vecNormSq ((1 - S).mulVec (e0 - ψ'))) ≤ Real.sqrt δ :=
      Real.sqrt_le_sqrt (le_trans h1S_contr hdiff_ψ)
    linarith
  have hs2_ub : A_sec3 2 S ≤ 16 * z ^ 2 := by
    rw [weight2_energy_eq_rank4 S hSH hS2 hS4]
    have htr : (S * spinFlip3 S).trace.re ≤ 4 * z ^ 2 := by
      have hhs : (S * spinFlip3 S).trace.re = hsNormSq3 (spinFlip3 S * S) := by
        have ⟨hSFH, hSF2, _⟩ := spinFlip3_proj S hSH hS2
        rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_mul, hSH, hSFH]
        have hmul : S * spinFlip3 S * (spinFlip3 S * S) = S * (spinFlip3 S * spinFlip3 S) * S := by
          simp only [Matrix.mul_assoc]
        rw [hmul, hSF2, Matrix.trace_mul_cycle, hS2]
      rw [hhs]
      have hcol : ∀ y : Q3, ∑ x : Q3, ‖(spinFlip3 S * S) x y‖ ^ 2 ≤
          z ^ 2 * ∑ x : Q3, ‖S x y‖ ^ 2 := fun y => by
        have heq : (fun x => (spinFlip3 S * S) x y) =
            (spinFlip3 S).mulVec (S.mulVec (fun k => S k y)) := by
          funext x
          have hS2_col : S.mulVec (fun k => S k y) = fun k => S k y := by
            funext k
            have h := congr_fun (congr_fun hS2 k) y
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
          rw [hS2_col]; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        have h := hop (fun k => S k y)
        unfold vecNormSq at h
        rw [← heq] at h; exact h
      have hShs : hsNormSq3 S = 4 := by
        rw [hsNormSq3_eq_trace_re, hSH, hS2, hS4]; norm_num
      calc hsNormSq3 (spinFlip3 S * S)
          = ∑ y : Q3, ∑ x : Q3, ‖(spinFlip3 S * S) x y‖ ^ 2 := by
            unfold hsNormSq3; rw [Finset.sum_comm]
        _ ≤ ∑ y : Q3, z ^ 2 * ∑ x : Q3, ‖S x y‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
        _ = z ^ 2 * hsNormSq3 S := by rw [← Finset.mul_sum]; unfold hsNormSq3; rw [Finset.sum_comm]
        _ = 4 * z ^ 2 := by rw [hShs]; ring
    linarith
  -- Pauli decomposition of S:
  let S1 : M3 := (1 / 8 : ℂ) • ∑ w ∈ Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1),
      (pauli3 w * S).trace • pauli3 w
  let E_mat : M3 := S - (1 / 2 : ℂ) • 1 - S1 - ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3_jsp
  have hE_trace : ∀ w : W3, (pauli3 w * E_mat).trace =
      if pauliWeight3 w = 0 ∨ pauliWeight3 w = 1 then 0
      else if w = Z3_jsp then (pauli3 Z3_jsp * S).trace - (a_ssn : ℂ)
      else (pauli3 w * S).trace := by
    intro w
    dsimp only [E_mat, S1]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have htr_id : (pauli3 w).trace = if pauliWeight3 w = 0 then 8 else 0 := by
      have h1 : (pauli3 w).trace = (pauli3 w * pauli3 (fun _ => 0)).trace := by
        rw [pauli3_zero, Matrix.mul_one]
      rw [h1, pauli3_ortho]
      have h0 : w = (fun _ => 0) ↔ pauliWeight3 w = 0 := by
        unfold pauliWeight3
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        constructor
        · rintro rfl k _; simp
        · intro h; funext k; by_contra hk; exact h (Finset.mem_univ k) hk
      simp [h0]
    have htr_S1 : ∑ w' ∈ Finset.univ.filter (fun w' : W3 => pauliWeight3 w' = 1),
        (pauli3 w * ((pauli3 w' * S).trace • pauli3 w')).trace =
        if pauliWeight3 w = 1 then 8 * (pauli3 w * S).trace else 0 := by
      have hterm : ∀ w' : W3,
          (pauli3 w * ((pauli3 w' * S).trace • pauli3 w')).trace =
            if w' = w then 8 * (pauli3 w * S).trace else 0 := fun w' => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauli3_ortho]
        by_cases h : w' = w
        · subst h; simp [mul_comm]
        · have h' : w ≠ w' := Ne.symm h; simp [h, h']
      simp_rw [hterm]
      by_cases hw1 : pauliWeight3 w = 1
      · simp only [hw1, ↓reduceIte]
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hne; simp [hne]
        · intro hmem; exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1⟩)
      · simp only [hw1, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' hw' => ?_
        have hne : w' ≠ w := fun h => hw1 (h ▸ (Finset.mem_filter.mp hw').2)
        simp [hne]
    rw [htr_id, htr_S1, pauli3_ortho]
    have hZ3_wt : pauliWeight3 Z3_jsp = 3 := by
      unfold pauliWeight3 Z3_jsp
      have hf : Finset.univ.filter (fun _ : Fin 3 => (3 : Fin 4) ≠ 0) = Finset.univ := by
        ext k; simp
      rw [hf]; simp
    by_cases hw0 : pauliWeight3 w = 0
    · have hw_eq : w = fun _ => 0 := by
        unfold pauliWeight3 at hw0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw0
        funext k; by_contra hk; exact hw0 (Finset.mem_univ k) hk
      have h0Z : (fun _ : Fin 3 => (0 : Fin 4)) ≠ Z3_jsp := fun h => by
        have := congr_fun h 0; simp [Z3_jsp] at this
      rw [hw0]; simp [hw_eq, h0Z, pauli3_zero, hS4]; norm_num
    · by_cases hw1 : pauliWeight3 w = 1
      · have hneZ : w ≠ Z3_jsp := fun h => by rw [h, hZ3_wt] at hw1; norm_num at hw1
        simp [hw1, hneZ]
      · by_cases hwZ : w = Z3_jsp
        · subst hwZ; simp [hw0, hw1]
        · simp [hw0, hw1, hwZ]
  have hE_norm : hsNormSq3 E_mat ≤ e ^ 2 := by
    have hpar := pauli3_parseval E_mat
    have hL3_R0_val : ∀ u : W3Pure, L3_vec R0 u = if u = fun _ => 2 then 1 else 0 := fun u => by
      unfold L3_vec R0 outer3 e0
      have htr : (pauli3 (pureToW3 u) * Matrix.of fun x y =>
          (if x = q0_3 then (1 : ℂ) else 0) * star (if y = q0_3 then (1 : ℂ) else 0)).trace =
          pauli3 (pureToW3 u) q0_3 q0_3 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single q0_3]
        · rw [Finset.sum_eq_single q0_3]
          · simp
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ q0_3) h
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ q0_3) h
      rw [htr]
      by_cases hu : u = fun _ => 2
      · subst hu
        have hp : pauli3 (pureToW3 fun _ => 2) q0_3 q0_3 = 1 := by
          simp [pauli3, pureToW3, q0_3, pauli1]
        simp [hp]
      · simp only [hu, ↓reduceIte]
        have hex : ∃ k : Fin 3, u k ≠ 2 := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        rcases hex with ⟨k, hk⟩
        have h0 : pauli3 (pureToW3 u) q0_3 q0_3 = 0 := by
          unfold pauli3
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          match huk : u k with
          | 0 => simp [pureToW3, q0_3, pauli1, huk]
          | 1 => simp [pureToW3, q0_3, pauli1, huk]
          | 2 => exact absurd huk hk
        simp [h0]
    have hE_sum : ∑ w : W3, ‖(pauli3 w * E_mat).trace‖ ^ 2 =
        A_sec3 2 S + L3_distSq S R0 a_ssn := by
      have hsplit : ∑ w : W3, ‖(pauli3 w * E_mat).trace‖ ^ 2 =
          ∑ w ∈ Finset.univ.filter (fun w : W3 => pauliWeight3 w = 2),
            ‖(pauli3 w * E_mat).trace‖ ^ 2 +
          ∑ w ∈ Finset.univ.filter (fun w : W3 => pauliWeight3 w = 3),
            ‖(pauli3 w * E_mat).trace‖ ^ 2 := by
        have h01 : ∀ w : W3, pauliWeight3 w = 0 ∨ pauliWeight3 w = 1 →
            ‖(pauli3 w * E_mat).trace‖ ^ 2 = 0 := fun w hw => by simp [hE_trace w, hw]
        have hunion : (Finset.univ.filter (fun w : W3 => pauliWeight3 w = 2) ∪
            Finset.univ.filter (fun w : W3 => pauliWeight3 w = 3)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_union, ← Finset.sum_subset hunion]
        · intro w _ hnot
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          have hlt : pauliWeight3 w < 4 := by
            unfold pauliWeight3
            have h := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun k : Fin 3 => w k ≠ 0)
            simp only [Finset.card_univ, Fintype.card_fin] at h; omega
          exact h01 w (by omega)
        · rw [Finset.disjoint_left]; intro w h2 h3
          have h2' := (Finset.mem_filter.mp h2).2
          have h3' := (Finset.mem_filter.mp h3).2
          omega
      rw [hsplit]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold A_sec3
        refine Finset.sum_congr rfl fun w hw => ?_
        have h2 := (Finset.mem_filter.mp hw).2
        have hneZ : w ≠ Z3_jsp := fun h => by
          have hZ3_wt : pauliWeight3 Z3_jsp = 3 := by
            unfold pauliWeight3 Z3_jsp
            have hf : Finset.univ.filter (fun _ : Fin 3 => (3 : Fin 4) ≠ 0) = Finset.univ := by
              ext k; simp
            rw [hf]; simp
          rw [h, hZ3_wt] at h2; norm_num at h2
        rw [hE_trace w]; simp [h2, hneZ]
      · symm
        unfold L3_distSq
        refine Finset.sum_bij (fun u _ => pureToW3 u) ?_ ?_ ?_ ?_
        · intro u _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold pauliWeight3 pureToW3
          have hf : Finset.univ.filter (fun k : Fin 3 => (u k).succ ≠ 0) = Finset.univ := by
            ext k; simp [Fin.succ_ne_zero]
          rw [hf]; simp
        · intro u₁ _ u₂ _ h; funext k; exact Fin.succ_injective _ (congr_fun h k)
        · intro w hw
          have h3 := (Finset.mem_filter.mp hw).2
          have hall : ∀ k : Fin 3, w k ≠ 0 := by
            have heq := Finset.eq_of_subset_of_card_le
              (Finset.filter_subset (fun j : Fin 3 => w j ≠ 0) Finset.univ)
              (by unfold pauliWeight3 at h3; rw [h3, Finset.card_fin])
            intro k
            have hk : k ∈ Finset.univ.filter (fun j : Fin 3 => w j ≠ 0) := by
              rw [heq]; exact Finset.mem_univ k
            exact (Finset.mem_filter.mp hk).2
          exact ⟨fun k => (w k).pred (hall k), Finset.mem_univ _, funext fun k => by simp [pureToW3]⟩
        · intro u _
          have hwt3 : pauliWeight3 (pureToW3 u) = 3 := by
            unfold pauliWeight3 pureToW3
            have hf : Finset.univ.filter (fun k : Fin 3 => (u k).succ ≠ 0) = Finset.univ := by
              ext k; simp [Fin.succ_ne_zero]
            rw [hf]; simp
          rw [hE_trace (pureToW3 u)]
          simp only [hwt3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
          have him := pauli3_trace_real_of_hermitian (pureToW3 u) S hSH
          by_cases hu : u = fun _ => 2
          · subst hu
            have heqZ : pureToW3 (fun _ => 2) = Z3_jsp := rfl
            simp only [heqZ, ↓reduceIte, hL3_R0_val, mul_one]
            rw [Complex.sq_norm, Complex.normSq_apply]
            rw [heqZ] at him
            simp [L3_vec, heqZ, him]; ring
          · have hneZ : pureToW3 u ≠ Z3_jsp := fun h => hu (funext fun k => by
              exact Fin.succ_injective _ (congr_fun h k))
            simp only [hneZ, ↓reduceIte, hL3_R0_val, hu, mul_zero, sub_zero]
            rw [pauli3_norm_sq_eq_re_sq _ S hSH]; rfl
    have hq2 : L3_distSq S R0 a_ssn ≤ q ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL3_R0 2
      have hnn : 0 ≤ L3_distSq S R0 a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Real.sq_sqrt hnn] at h
    have he2 : e ^ 2 = 2 * z ^ 2 + q ^ 2 / 8 := Real.sq_sqrt (by positivity)
    linarith [hpar, hE_sum, hs2_ub, hq2, he2]
  have he_rt : Real.sqrt (hsNormSq3 E_mat) ≤ e := by
    calc Real.sqrt (hsNormSq3 E_mat) ≤ Real.sqrt (e ^ 2) := Real.sqrt_le_sqrt hE_norm
      _ = e := Real.sqrt_sq (Real.sqrt_nonneg _)
  let S1_perp : M3 := (1 / 8 : ℂ) • ∑ k : Fin 3,
      ((pauli3 (oneBodyWord k 1) * S).trace • pauli3 (oneBodyWord k 1) +
       (pauli3 (oneBodyWord k 2) * S).trace • pauli3 (oneBodyWord k 2))
  let S1_diag : M3 := (1 / 8 : ℂ) • ∑ k : Fin 3,
      (pauli3 (oneBodyWord k 3) * S).trace • pauli3 (oneBodyWord k 3)
  have hS1_split : S1 = S1_perp + S1_diag := by
    dsimp only [S1, S1_perp, S1_diag]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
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
      · have h1w : ∀ (k : Fin 3) (a : Fin 4), a ≠ 0 → pauliWeight3 (oneBodyWord k a) = 1 := by
          intro k a ha
          unfold pauliWeight3 oneBodyWord
          have hf : Finset.univ.filter
              (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k a j ≠ 0) =
              {k} := by
            ext j; by_cases hjk : j = k <;> simp [hjk, ha]
          rw [hf]; simp
        rintro ⟨k, rfl | rfl | rfl⟩
        · exact h1w k 1 (by decide)
        · exact h1w k 2 (by decide)
        · exact h1w k 3 (by decide)
    rw [hfilt, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
        have := congr_fun h k; simp [oneBodyWord] at this
      have h13 : oneBodyWord k 1 ≠ oneBodyWord k 3 := fun h => by
        have := congr_fun h k; simp [oneBodyWord] at this
      have h23 : oneBodyWord k 2 ≠ oneBodyWord k 3 := fun h => by
        have := congr_fun h k; simp [oneBodyWord] at this
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, add_assoc]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  have hS_decomp : S = (1 / 2 : ℂ) • 1 + S1_diag + ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3_jsp +
      (S1_perp + E_mat) := by
    dsimp only [E_mat]; rw [hS1_split]; abel
  have hdiag_off : ∀ x y : Q3, x ≠ y →
      ((1 / 2 : ℂ) • (1 : M3) + S1_diag + ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3_jsp) x y = 0 := by
    intro x y hxy
    have hZ_off : ∀ w : W3, (∀ k : Fin 3, w k = 0 ∨ w k = 3) → pauli3 w x y = 0 := fun w hw => by
      have hex : ∃ k : Fin 3, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rcases hw k with h0 | h3 <;> cases hx : x k <;> cases hy : y k <;> simp_all [pauli1]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hxy, ↓reduceIte,
      smul_zero, zero_add, S1_diag, Matrix.sum_apply]
    have h1 : ∑ k : Fin 3, (pauli3 (oneBodyWord k 3) * S).trace * pauli3 (oneBodyWord k 3) x y = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hZ_off (oneBodyWord k 3) (fun j => by by_cases hjk : j = k <;> simp [oneBodyWord, hjk]),
        mul_zero]
    have h2 : pauli3 Z3_jsp x y = 0 := hZ_off Z3_jsp (fun _ => Or.inr rfl)
    simp [h1, h2]
  let e_flip : Fin 3 → Q3 := fun k => Function.update q0_3 k true
  have hS1p_e0 : ∀ k : Fin 3, (S1_perp.mulVec e0) (e_flip k) =
      ((pauli3 (oneBodyWord k 1) * S).trace + Complex.I * (pauli3 (oneBodyWord k 2) * S).trace) / 8 := by
    intro k
    have hmv : (S1_perp.mulVec e0) (e_flip k) = S1_perp (e_flip k) q0_3 := by
      simp only [Matrix.mulVec, dotProduct, e0]
      rw [Finset.sum_eq_single q0_3]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ q0_3) h
    rw [hmv]
    dsimp only [S1_perp]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · have hX : pauli3 (oneBodyWord k 1) (e_flip k) q0_3 = 1 := by
        unfold pauli3
        rw [Finset.prod_eq_single k]
        · simp [oneBodyWord, e_flip, q0_3, pauli1]
        · intro j _ hjk; simp [oneBodyWord, e_flip, q0_3, hjk, pauli1]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hY : pauli3 (oneBodyWord k 2) (e_flip k) q0_3 = Complex.I := by
        unfold pauli3
        rw [Finset.prod_eq_single k]
        · simp [oneBodyWord, e_flip, q0_3, pauli1]
        · intro j _ hjk; simp [oneBodyWord, e_flip, q0_3, hjk, pauli1]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hX, hY]; ring
    · intro j _ hjk
      have hX0 : pauli3 (oneBodyWord j 1) (e_flip k) q0_3 = 0 := by
        unfold pauli3
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [oneBodyWord, e_flip, q0_3, Ne.symm hjk, pauli1]
      have hY0 : pauli3 (oneBodyWord j 2) (e_flip k) q0_3 = 0 := by
        unfold pauli3
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [oneBodyWord, e_flip, q0_3, Ne.symm hjk, pauli1]
      simp [hX0, hY0]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hS1p_trans_ub : ∑ k : Fin 3, ‖(S1_perp.mulVec e0) (e_flip k)‖ ^ 2 ≤ (ρ + e) ^ 2 := by
    let u1 : Q3 → ℂ := fun x => if x = q0_3 then 0 else -((1 - S).mulVec e0) x
    let u2 : Q3 → ℂ := fun x => if x = q0_3 then 0 else -(E_mat.mulVec e0) x
    have hpt : ∀ k : Fin 3, (S1_perp.mulVec e0) (e_flip k) = u1 (e_flip k) + u2 (e_flip k) := by
      intro k
      have hne : e_flip k ≠ q0_3 := fun h => by
        have := congr_fun h k; simp [e_flip, q0_3] at this
      dsimp only [u1, u2]
      simp only [hne, ↓reduceIte]
      have hmv : ∀ (M : M3), (M.mulVec e0) (e_flip k) = M (e_flip k) q0_3 := fun M => by
        simp only [Matrix.mulVec, dotProduct, e0]
        rw [Finset.sum_eq_single q0_3]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ q0_3) h
      rw [hmv S1_perp, hmv (1 - S), hmv E_mat]
      have h1S : (1 - S) (e_flip k) q0_3 = -S (e_flip k) q0_3 := by
        simp [Matrix.sub_apply, hne]
      rw [h1S]
      have hS := congr_fun (congr_fun hS_decomp (e_flip k)) q0_3
      rw [Matrix.add_apply, hdiag_off (e_flip k) q0_3 hne, zero_add, Matrix.add_apply] at hS
      linear_combination -hS
    have hinj : Function.Injective e_flip := fun k₁ k₂ h => by
      by_contra hne
      have := congr_fun h k₁; simp [e_flip, q0_3, hne] at this
    have hsub : ∑ k : Fin 3, ‖(S1_perp.mulVec e0) (e_flip k)‖ ^ 2 ≤ vecNormSq (u1 + u2) := by
      simp_rw [hpt]
      have hmap : ∑ k : Fin 3, ‖u1 (e_flip k) + u2 (e_flip k)‖ ^ 2 =
          ∑ x ∈ Finset.univ.image e_flip, ‖(u1 + u2) x‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]; rfl
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hu1 : vecNormSq u1 ≤ vecNormSq ((1 - S).mulVec e0) := by
      unfold vecNormSq
      refine Finset.sum_le_sum fun x _ => ?_
      dsimp only [u1]; split_ifs <;> simp
    have hu2 : vecNormSq u2 ≤ hsNormSq3 E_mat := by
      have h1 : vecNormSq u2 ≤ vecNormSq (E_mat.mulVec e0) := by
        unfold vecNormSq
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [u2]; split_ifs <;> simp
      have h2 : vecNormSq (E_mat.mulVec e0) ≤ hsNormSq3 E_mat := by
        have hcol : vecNormSq (E_mat.mulVec e0) = ∑ x : Q3, ‖E_mat x q0_3‖ ^ 2 := by
          unfold vecNormSq
          refine Finset.sum_congr rfl fun x _ => ?_
          have hmv : (E_mat.mulVec e0) x = E_mat x q0_3 := by
            simp only [Matrix.mulVec, dotProduct, e0]
            rw [Finset.sum_eq_single q0_3]
            · simp
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ q0_3) h
          rw [hmv]
        rw [hcol]
        unfold hsNormSq3
        refine Finset.sum_le_sum fun x _ =>
          Finset.single_le_sum (f := fun y : Q3 => ‖E_mat x y‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ q0_3)
      linarith [h1, h2]
    have htri := vecNormSq_add_le u1 u2
    have hrt_u1 : Real.sqrt (vecNormSq u1) ≤ ρ := le_trans (Real.sqrt_le_sqrt hu1) hρ_ub
    have hrt_u2 : Real.sqrt (vecNormSq u2) ≤ e := le_trans (Real.sqrt_le_sqrt hu2) he_rt
    have hrt_sum : Real.sqrt (vecNormSq (u1 + u2)) ≤ ρ + e := by linarith
    have hsq : vecNormSq (u1 + u2) ≤ (ρ + e) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_sum 2
      rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h
    linarith [hsub, hsq]
  have hS1p_hs : hsNormSq3 S1_perp = 8 * ∑ k : Fin 3, ‖(S1_perp.mulVec e0) (e_flip k)‖ ^ 2 := by
    have hnorm_k : ∀ k : Fin 3, ‖(S1_perp.mulVec e0) (e_flip k)‖ ^ 2 =
        (‖(pauli3 (oneBodyWord k 1) * S).trace‖ ^ 2 +
         ‖(pauli3 (oneBodyWord k 2) * S).trace‖ ^ 2) / 64 := fun k => by
      rw [hS1p_e0 k, norm_div, Complex.norm_ofNat, div_pow]
      have hXim := pauli3_trace_real_of_hermitian (oneBodyWord k 1) S hSH
      have hYim := pauli3_trace_real_of_hermitian (oneBodyWord k 2) S hSH
      rw [Complex.sq_norm, Complex.normSq_apply, pauli3_norm_sq_eq_re_sq _ S hSH,
        pauli3_norm_sq_eq_re_sq _ S hSH]
      simp [hXim, hYim]; ring
    simp_rw [hnorm_k]
    have hpar := pauli3_parseval S1_perp
    have hS1p_tr : ∀ w : W3, (pauli3 w * S1_perp).trace =
        if ∃ k : Fin 3, w = oneBodyWord k 1 ∨ w = oneBodyWord k 2 then (pauli3 w * S).trace else 0 := by
      intro w
      dsimp only [S1_perp]
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
      have hterm : ∀ k : Fin 3,
          (pauli3 w * ((pauli3 (oneBodyWord k 1) * S).trace • pauli3 (oneBodyWord k 1) +
            (pauli3 (oneBodyWord k 2) * S).trace • pauli3 (oneBodyWord k 2))).trace =
          (if w = oneBodyWord k 1 then 8 * (pauli3 w * S).trace else 0) +
          (if w = oneBodyWord k 2 then 8 * (pauli3 w * S).trace else 0) := fun k => by
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, pauli3_ortho, pauli3_ortho]
        by_cases h1 : w = oneBodyWord k 1 <;> by_cases h2 : w = oneBodyWord k 2
        · subst h1; simp [h2, mul_comm]
        · subst h1; simp [h2, mul_comm]
        · subst h2; simp [h1, mul_comm]
        · simp [h1, h2]
      simp_rw [hterm]
      by_cases hex : ∃ k : Fin 3, w = oneBodyWord k 1 ∨ w = oneBodyWord k 2
      · simp only [hex, ↓reduceIte]
        rcases hex with ⟨k, rfl | rfl⟩
        · rw [Finset.sum_eq_single k]
          · have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
              have := congr_fun h k; simp [oneBodyWord] at this
            simp [h12]
          · intro j _ hjk
            have h1 : oneBodyWord k 1 ≠ oneBodyWord j 1 := fun h => by
              have := congr_fun h k; simp [oneBodyWord, Ne.symm hjk] at this
            have h2 : oneBodyWord k 1 ≠ oneBodyWord j 2 := fun h => by
              have := congr_fun h k; simp [oneBodyWord, Ne.symm hjk] at this
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single k]
          · have h21 : oneBodyWord k 2 ≠ oneBodyWord k 1 := fun h => by
              have := congr_fun h k; simp [oneBodyWord] at this
            simp [h21]
          · intro j _ hjk
            have h1 : oneBodyWord k 2 ≠ oneBodyWord j 1 := fun h => by
              have := congr_fun h k; simp [oneBodyWord, Ne.symm hjk] at this
            have h2 : oneBodyWord k 2 ≠ oneBodyWord j 2 := fun h => by
              have := congr_fun h k; simp [oneBodyWord, Ne.symm hjk] at this
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ k) h
      · simp only [hex, ↓reduceIte]
        push Not at hex
        have h0 : ∑ k : Fin 3, ((if w = oneBodyWord k 1 then 8 * (pauli3 w * S).trace else 0) +
            (if w = oneBodyWord k 2 then 8 * (pauli3 w * S).trace else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [(hex k).1, (hex k).2]
        rw [h0, mul_zero]
    have hsum_S1p : ∑ w : W3, ‖(pauli3 w * S1_perp).trace‖ ^ 2 =
        ∑ k : Fin 3, (‖(pauli3 (oneBodyWord k 1) * S).trace‖ ^ 2 +
          ‖(pauli3 (oneBodyWord k 2) * S).trace‖ ^ 2) := by
      simp_rw [hS1p_tr]
      have hfilt : ∑ w : W3, ‖if ∃ k : Fin 3, w = oneBodyWord k 1 ∨ w = oneBodyWord k 2 then
          (pauli3 w * S).trace else 0‖ ^ 2 =
          ∑ w ∈ Finset.univ.biUnion (fun k : Fin 3 =>
            ({oneBodyWord k 1, oneBodyWord k 2} : Finset W3)), ‖(pauli3 w * S).trace‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hw
          simp [hw]
        · intro w _ hnot
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hnot
          simp [hnot]
      rw [hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
          · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
    rw [hsum_S1p] at hpar
    rw [← Finset.sum_div]; linarith
  have hS1p_E_orth : hsNormSq3 (S1_perp + E_mat) = hsNormSq3 S1_perp + hsNormSq3 E_mat := by
    have hpar := pauli3_parseval (S1_perp + E_mat)
    have hpar1 := pauli3_parseval S1_perp
    have hpar2 := pauli3_parseval E_mat
    have hpt : ∀ w : W3, ‖(pauli3 w * (S1_perp + E_mat)).trace‖ ^ 2 =
        ‖(pauli3 w * S1_perp).trace‖ ^ 2 + ‖(pauli3 w * E_mat).trace‖ ^ 2 := by
      intro w
      rw [Matrix.mul_add, Matrix.trace_add]
      by_cases h01 : pauliWeight3 w = 0 ∨ pauliWeight3 w = 1
      · simp [hE_trace w, h01]
      · have hS1p_0 : (pauli3 w * S1_perp).trace = 0 := by
          dsimp only [S1_perp]
          rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
          have h0 : ∑ k : Fin 3, (pauli3 w * ((pauli3 (oneBodyWord k 1) * S).trace • pauli3 (oneBodyWord k 1) +
              (pauli3 (oneBodyWord k 2) * S).trace • pauli3 (oneBodyWord k 2))).trace = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne1 : w ≠ oneBodyWord k 1 := fun h => h01 (Or.inr (by
              subst h; unfold pauliWeight3 oneBodyWord
              have hf : Finset.univ.filter (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k (1 : Fin 4) j ≠ 0) = {k} := by
                ext j; by_cases hjk : j = k <;> simp [hjk]
              rw [hf]; simp))
            have hne2 : w ≠ oneBodyWord k 2 := fun h => h01 (Or.inr (by
              subst h; unfold pauliWeight3 oneBodyWord
              have hf : Finset.univ.filter (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k (2 : Fin 4) j ≠ 0) = {k} := by
                ext j; by_cases hjk : j = k <;> simp [hjk]
              rw [hf]; simp))
            rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
              pauli3_ortho, pauli3_ortho]
            simp [hne1, hne2]
          rw [h0, mul_zero]
        rw [hS1p_0]; simp
    simp_rw [hpt, Finset.sum_add_distrib] at hpar
    linarith [hpar, hpar1, hpar2]
  have hoff_ub : ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) ≤ L := by
    have hle : ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) ≤
        hsNormSq3 (S1_perp + E_mat) := by
      unfold hsNormSq3
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        have hS := congr_fun (congr_fun hS_decomp x) y
        rw [Matrix.add_apply, hdiag_off x y hxy, zero_add] at hS
        rw [hS]
    linarith [hle, hS1p_E_orth, hS1p_hs, hS1p_trans_ub, hE_norm]
  have hSdiag_id : ∀ x : Q3, (S x x).re * (1 - (S x x).re) =
      ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) := fun x => by
    have h := congr_fun (congr_fun hS2 x) x
    rw [Matrix.mul_apply] at h
    have hre : (S x x).re = ∑ y : Q3, ‖S x y‖ ^ 2 := by
      have hC : S x x = (∑ y : Q3, ‖S x y‖ ^ 2 : ℝ) := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hhy := congr_fun (congr_fun hSH y) x
        rw [Matrix.conjTranspose_apply] at hhy
        rw [← hhy, mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hC, Complex.ofReal_re]
    have him : (S x x).im = 0 := by
      have hstar : star (S x x) = S x x := by
        have h := congr_fun (congr_fun hSH x) x
        simpa [Matrix.conjTranspose_apply] using h
      exact Complex.conj_eq_iff_im.mp hstar
    have hxx : ‖S x x‖ ^ 2 = (S x x).re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
    have hsplit : ∑ y : Q3, ‖S x y‖ ^ 2 =
        ‖S x x‖ ^ 2 + ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [Ne.symm (Finset.mem_erase.mp hy).1]
    linarith
  -- Apply Section 2 sharper diagonal rounding Eq. (3):
  let d : Q3 → ℝ := fun x => (S x x).re
  have hd01 : ∀ x : Q3, 0 ≤ d x ∧ d x ≤ 1 := fun x => by
    have hnn : 0 ≤ d x * (1 - d x) := by
      dsimp only [d]; rw [hSdiag_id x]
      exact Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    constructor <;> nlinarith
  have hd_sum : ∑ x : Q3, d x = 4 := by
    have h := congr_arg Complex.re hS4
    simpa [Matrix.trace, Matrix.diag_apply, d] using h
  have hL_ge : ∑ x : Q3, d x * (1 - d x) ≤ L := by
    have heq : ∑ x : Q3, d x * (1 - d x) =
        ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) :=
      Finset.sum_congr rfl fun x _ => hSdiag_id x
    linarith
  have ⟨_, hD_le⟩ := sec2_diagonal_rounding_eq3 d L (fun x => (hd01 x).1) (fun x => (hd01 x).2)
    hd_sum hL_ge hL_lt
  -- Integer parity trace contradiction:
  let r_int : Q3 → ℤ := fun x => if (1 / 2 : ℝ) ≤ d x then 1 else 0
  let par : Q3 → ℤ := fun x => ∏ k : Fin 3, if x k then -1 else 1
  let n_int : ℤ := ∑ x : Q3, par x * r_int x
  have htr_Z3 : ((pauli3 Z3_jsp * S).trace).re = ∑ x : Q3, (par x : ℝ) * d x := by
    have hdiag : ∀ x y : Q3, pauli3 Z3_jsp x y = if x = y then (par x : ℂ) else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, pauli3, Z3_jsp, par, Int.cast_prod]
        refine Finset.prod_congr rfl fun k _ => by cases x k <;> simp [pauli1]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin 3, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases hx : x k <;> cases hy : y k <;> simp_all [Z3_jsp, pauli1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag]
    have hsum : ∑ x : Q3, ∑ y : Q3, (if x = y then (par x : ℂ) else 0) * S y x =
        ∑ x : Q3, (par x : ℂ) * S x x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]; simp [d]
  have hrnd_err : |((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ)| ≤ 1 - Real.sqrt (1 - 2 * L) := by
    have hdiff : ((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ) =
        ∑ x : Q3, (par x : ℝ) * (d x - (if (1 / 2 : ℝ) ≤ d x then (1 : ℝ) else 0)) := by
      rw [htr_Z3]
      dsimp only [n_int, r_int]
      rw [Int.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> push_cast <;> ring
    rw [hdiff]
    calc |∑ x : Q3, (par x : ℝ) * (d x - (if (1 / 2 : ℝ) ≤ d x then (1 : ℝ) else 0))|
        ≤ ∑ x : Q3, |(par x : ℝ) * (d x - (if (1 / 2 : ℝ) ≤ d x then (1 : ℝ) else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Q3, |d x - (if (1 / 2 : ℝ) ≤ d x then (1 : ℝ) else 0)| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hpar1 : |(par x : ℝ)| = 1 := by
            dsimp only [par]
            rw [Int.cast_prod, Finset.abs_prod]
            exact Finset.prod_eq_one fun k _ => by cases x k <;> norm_num
          rw [abs_mul, hpar1, one_mul]
      _ ≤ 1 - Real.sqrt (1 - 2 * L) := hD_le
  have hZ3_close : |((pauli3 Z3_jsp * S).trace).re - a_ssn| ≤ q := by
    have hsq : (((pauli3 Z3_jsp * S).trace).re - a_ssn) ^ 2 ≤ L3_distSq S R0 a_ssn := by
      have hterm : (((pauli3 Z3_jsp * S).trace).re - a_ssn) ^ 2 =
          (L3_vec S (fun _ => 2) - a_ssn * L3_vec R0 (fun _ => 2)) ^ 2 := by
        have hR0Z : L3_vec R0 (fun _ => 2) = 1 := by
          unfold L3_vec R0 outer3 e0
          have htr : (pauli3 (pureToW3 fun _ => 2) * Matrix.of fun x y =>
              (if x = q0_3 then (1 : ℂ) else 0) * star (if y = q0_3 then (1 : ℂ) else 0)).trace = 1 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single q0_3]
            · rw [Finset.sum_eq_single q0_3]
              · simp [pauli3, pureToW3, q0_3, pauli1]
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ q0_3) h
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ q0_3) h
          rw [htr]; simp
        rw [hR0Z, mul_one]; rfl
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun u : W3Pure => (L3_vec S u - a_ssn * L3_vec R0 u) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => 2))
    calc |((pauli3 Z3_jsp * S).trace).re - a_ssn|
        = Real.sqrt ((((pauli3 Z3_jsp * S).trace).re - a_ssn) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (L3_distSq S R0 a_ssn) := Real.sqrt_le_sqrt hsq
      _ ≤ q := hL3_R0
  have hn_close : |(n_int : ℝ) - a_ssn| < a_ssn := by
    have htri : |(n_int : ℝ) - a_ssn| ≤
        |((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ)| + |((pauli3 Z3_jsp * S).trace).re - a_ssn| := by
      have heq : (n_int : ℝ) - a_ssn =
          -(((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ)) + (((pauli3 Z3_jsp * S).trace).re - a_ssn) := by
        ring
      rw [heq]
      calc |-(((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ)) + (((pauli3 Z3_jsp * S).trace).re - a_ssn)|
          ≤ |-(((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ))| + |((pauli3 Z3_jsp * S).trace).re - a_ssn| :=
            abs_add_le _ _
        _ = |((pauli3 Z3_jsp * S).trace).re - (n_int : ℝ)| + |((pauli3 Z3_jsp * S).trace).re - a_ssn| := by
            rw [abs_neg]
    linarith [htri, hrnd_err, hZ3_close, hqD_lt]
  have ha_val : a_ssn = 89 / 259 := sec1_slack_identities.1.1
  rw [ha_val, abs_lt] at hn_close
  have hn_pos : (0 : ℤ) < n_int := by exact_mod_cast (by linarith [hn_close.1] : (0 : ℝ) < (n_int : ℝ))
  have hn_lt1 : n_int < (1 : ℤ) := by exact_mod_cast (by linarith [hn_close.2] : (n_int : ℝ) < (1 : ℝ))
  omega

end IsotropicZeroErrorSchmidt.JointSlackParity

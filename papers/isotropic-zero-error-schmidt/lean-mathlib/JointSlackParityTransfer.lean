import Mathlib
import PositiveSymmetryTransferCore
import PositiveSymmetryTransferPinching
import ReweightedSymmetryGapCore
import ReweightedSymmetryGapTransfer
import SingleSiteNonattainmentTransfer
import JointSlackParityTree

/-!
Module 2 (`JointSlackParityTransfer`):
Unconditional Lean 4 + Mathlib formalization of Section 6 of
`papers/isotropic-zero-error-schmidt/rank-five-joint-slack-parity/paper.tex`:
- Pinching extension at the sharpened cap `N_jsp = 11149 / 400` (`thm_jsp_pinching_extension`).
- Exact positive Bell-weight vector `w_jsp_vec` with `λ = 1612 / 10⁶`, `η = 819 / 10⁶`, and
  projector bound `b_wt_wjsp_le`.
- Exact 5-entry quantitative leakage table (`sec6_jsp_rational_table`) at
  `f - F ≤ 0, 10⁻⁷, 2·10⁻⁷, 3·10⁻⁷, 3.44·10⁻⁷` exceeding
  `0.001060, 0.000752, 0.000444, 0.000136, 0.00000122`.
- Ensemble leakage lower bounds and **Corollary 1** (`cor1_jsp_fidelity_exclusion`):
  if every pure component has nontrivial product-unitary symmetry on at least one party's
  support, then `F < 5^{1/4}/2 - 3.44 · 10⁻⁷`.

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence
open IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

noncomputable section

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Section 6: Pinching Extension and Bell Transfer at `N_jsp = 11149 / 400` -/

/-- Exact Section 6 positive Bell-weight vector
`w_j = 1 + λ (v_j - N_jsp / 80) + η (1_{j=0} - 5/16)` with `λ = 1612/10⁶`, `η = 819/10⁶`. -/
def w_jsp_vec : Fin 5 → ℝ :=
  ![8000011453 / 8000000000,
    8006355453 / 8000000000,
    7993459453 / 8000000000,
    7978951453 / 8000000000,
    7937361853 / 8000000000]

/-- **Section 6 pinching extension at `N_jsp = 11149 / 400`**:
If every commuting rank-five orthogonal projection `Q` satisfies `Ψ_rw(Q) ≤ N_jsp`, then for any
rank-five orthogonal projection `P`, `Ψ_rw(P) ≤ N_jsp + 16 (1 + c_rw) σ` and
`σ ≤ ‖[U, P]‖_F² / δ_U²`. -/
theorem thm_jsp_pinching_extension (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (hSym : ∀ Q : M4, Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat u * Q = Q * prodDiagMat u → Psi_rw Q ≤ N_jsp) :
    let R := pinch (prodDiag u) P
    Psi_rw P ≤ N_jsp + 16 * (1 + c_rw) * hsNormSq (P - R) ∧
    ∀ δ_U : ℝ, 0 < δ_U →
      (∀ x y : Q4, prodDiag u x ≠ prodDiag u y → δ_U ≤ ‖prodDiag u x - prodDiag u y‖) →
      hsNormSq (P - R) ≤ hsNormSq (prodDiagMat u * P - P * prodDiagMat u) / δ_U ^ 2 :=
  thm_reweighted_pinching_extension_cap N_jsp u hu P hPH hP2 hP5 hSym

private lemma rank5_proj_A_sec_zero_and_sum_jsp (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    A_sec 0 P = 25 ∧ ∑ k : Fin 5, A_sec k.val P = 80 := by
  have hA0 : A_sec 0 P = 25 := by
    unfold A_sec
    have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
      ext w; simp only [Finset.mem_singleton]
      constructor
      · intro h
        have hcard : (Finset.univ.filter (fun i : Fin 4 => w i ≠ 0)).card = 0 :=
          (Finset.mem_filter.mp h).2
        rw [Finset.card_eq_zero] at hcard
        funext j; by_contra hne
        have hmem : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hcard] at hmem; exact Finset.notMem_empty j hmem
      · intro hw; subst hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    rw [hfilt, Finset.sum_singleton]
    have hp0 : pauli4 (fun _ => 0) = 1 := by
      ext x y; simp only [pauli4, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        have h1 : ∀ k : Fin 4, pauli1 0 (x k) (x k) = 1 := fun k => by
          cases x k <;> simp [pauli1]
        simp [h1]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin 4, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases hx : x k <;> cases hy : y k <;> simp_all [pauli1]
    rw [hp0, Matrix.one_mul, hP5]; norm_num
  have hhs : hsNormSq P = 5 := by
    have hC : (hsNormSq P : ℂ) = (Pᴴ * P).trace := by
      unfold hsNormSq; rw [Complex.ofReal_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hPH, hP2, hP5] at hC
    exact_mod_cast hC
  have hpar := (pauli4_orthonormal_and_parseval P).2.2.1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hpar
  rw [Fin.sum_univ_five]
  change A_sec 0 P = 25 ∧ A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80
  exact ⟨hA0, by linarith⟩

/-- **Section 6 positive-weight projector bound**:
Under `Ψ_rw(P) ≤ N_jsp + 16 (1 + c_rw) σ`, the updated positive weight vector `w_jsp_vec` satisfies
`b_{w_jsp}(P) ≤ 1 + (λ (1 + c_rw) / 5) σ`. -/
theorem b_wt_wjsp_le (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (σ : ℝ) (hPsi : Psi_rw P ≤ N_jsp + 16 * (1 + c_rw) * σ) :
    b_wt w_jsp_vec P ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ := by
  have ⟨hA0, hAsum⟩ := rank5_proj_A_sec_zero_and_sum_jsp P hPH hP2 hP5
  rw [Fin.sum_univ_five] at hAsum
  change A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80 at hAsum
  unfold Psi_rw N_jsp b_rw c_rw at hPsi
  unfold b_wt q_bell w_jsp_vec lam_rw c_rw
  rw [Fin.sum_univ_five]
  change (8000011453 / 8000000000 : ℝ) * (A_sec 0 P / 80) +
    (8006355453 / 8000000000) * (A_sec 1 P / 80) +
    (7993459453 / 8000000000) * (A_sec 2 P / 80) +
    (7978951453 / 8000000000) * (A_sec 3 P / 80) +
    (7937361853 / 8000000000) * (A_sec 4 P / 80) ≤
    1 + (1612 / 10 ^ 6 * (1 + 87 / 20) / 5) * σ
  linarith

private lemma f_lo_ssn_lt_f_end_jsp : f_lo_ssn < f_end := by
  have h4 : (2 * f_lo_ssn) ^ 4 < (2 * f_end) ^ 4 := by
    have hf4 : (2 * f_end) ^ 4 = 5 := by
      unfold f_end
      rw [show (2 : ℝ) * ((5 : ℝ) ^ ((1 : ℝ) / 4) / 2) = (5 : ℝ) ^ ((1 : ℝ) / 4) by ring]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hf4]; unfold f_lo_ssn; norm_num
  have hf_nn : 0 ≤ 2 * f_end := by
    have := f_end_bounds.1; unfold f_lo_pst at this; linarith
  by_contra hge; push Not at hge
  have : (2 * f_end) ^ 4 ≤ (2 * f_lo_ssn) ^ 4 := pow_le_pow_left₀ hf_nn (by linarith) 4
  linarith

/-- **Section 6 exact rational threshold table**:
1. Strict monotonicity of `H_{w_jsp}` on `[0, 1]` via strictly decreasing Bernstein coefficients.
2. Exact 5-entry leakage table for `5 w_min / (λ (1 + c_rw)) * H_{w_jsp}(f_lo_ssn - ε)` at
   `ε ∈ {0, 10⁻⁷, 2·10⁻⁷, 3·10⁻⁷, 3.44·10⁻⁷}` exceeding
   `0.001060, 0.000752, 0.000444, 0.000136, 0.00000122`. -/
theorem sec6_jsp_rational_table :
    StrictMonoOn (H_wt w_jsp_vec) (Set.Icc 0 1) ∧
    (1060 : ℝ) / 10 ^ 6 < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_jsp_vec f_lo_ssn ∧
    (752 : ℝ) / 10 ^ 6 < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_jsp_vec (f_lo_ssn - 1 / 10 ^ 7) ∧
    (444 : ℝ) / 10 ^ 6 < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_jsp_vec (f_lo_ssn - 2 / 10 ^ 7) ∧
    (136 : ℝ) / 10 ^ 6 < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_jsp_vec (f_lo_ssn - 3 / 10 ^ 7) ∧
    (122 : ℝ) / 10 ^ 8 < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_jsp_vec (f_lo_ssn - 344 / 10 ^ 9) := by
  have hmono : StrictMonoOn (H_wt w_jsp_vec) (Set.Icc 0 1) := by
    apply H_wt_strictMono_of_bernstein_desc w_jsp_vec <;>
      · unfold w_jsp_vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        norm_num
  refine ⟨hmono, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold H_wt p_iso w_jsp_vec f_lo_ssn lam_rw c_rw
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num

/-- **Section 6 ensemble leakage bounds and Corollary 1**:
For any pure-state ensemble `{(μ_i, X_i)}` preparing the fourth isotropic tensor power at
fidelity `F ∈ [0, 1]`, with componentwise rank-five support projectors `P_i` (left or right
party) and product unitaries `U_i = prodDiagMat (u i)` satisfying `Ψ_rw(Q) ≤ N_jsp` for commuting
rank-five projections:
1. At `F ≥ f_end`, `E[σ] > 0.001060`.
2. At `F ≥ f_end - 10⁻⁷`, `E[σ] > 0.000752`.
3. At `F ≥ f_end - 2 · 10⁻⁷`, `E[σ] > 0.000444`.
4. At `F ≥ f_end - 3 · 10⁻⁷`, `E[σ] > 0.000136`.
5. At `F ≥ f_end - 3.44 · 10⁻⁷`, `E[σ] > 0.00000122`.
6. **Corollary 1**: If every pure component has exact product-unitary symmetry of its support
   on at least one party (`σ_i = 0` for all `i`), then `F < f_end - 3.44 · 10⁻⁷`. -/
theorem cor1_jsp_fidelity_exclusion {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (X P : ι → M4) (u : ι → Fin 4 → Bool → ℂ) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hX1 : ∀ i, hsNormSq (X i) = 1)
    (hPH : ∀ i, (P i)ᴴ = P i) (hP2 : ∀ i, P i * P i = P i) (hP5 : ∀ i, (P i).trace = 5)
    (hu : ∀ i k b, ‖u i k b‖ = 1)
    (hsupp : ∀ i, P i * X i = X i ∨ P i * (X i)ᴴ = (X i)ᴴ)
    (hmean_tr : ∑ i : ι, μ i * (‖(X i).trace‖ ^ 2 / 5) = 16 * F ^ 4 / 5)
    (hmean_p : ∀ k : Fin 5, ∑ i : ι, μ i * p_bell k.val (X i) = p_iso F k)
    (hSym : ∀ i (Q : M4), Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat (u i) * Q = Q * prodDiagMat (u i) → Psi_rw Q ≤ N_jsp) :
    let σ : ι → ℝ := fun i => hsNormSq (P i - pinch (prodDiag (u i)) (P i))
    (f_end ≤ F → (1060 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 1 / 10 ^ 7 ≤ F → (752 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 2 / 10 ^ 7 ≤ F → (444 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 3 / 10 ^ 7 ≤ F → (136 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 344 / 10 ^ 9 ≤ F → (122 : ℝ) / 10 ^ 8 < ∑ i : ι, μ i * σ i) ∧
    ((∀ i, σ i = 0) → F < f_end - 344 / 10 ^ 9) := by
  intro σ
  have hw_ge : ∀ k : Fin 5, (7937361853 / 8000000000 : ℝ) ≤ w_jsp_vec k := by
    intro k; fin_cases k <;> unfold w_jsp_vec <;> norm_num
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_le : ∀ i, b_wt w_jsp_vec (P i) ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ i := fun i =>
    b_wt_wjsp_le (P i) (hPH i) (hP2 i) (hP5 i) (σ i)
      (thm_jsp_pinching_extension (u i) (hu i) (P i) (hPH i) (hP2 i) (hP5 i) (hSym i)).1
  have hα_pos : (0 : ℝ) < lam_rw * (1 + c_rw) / 5 := by unfold lam_rw c_rw; norm_num
  have hσ_lb : (7937361853 / 8000000000 : ℝ) * H_wt w_jsp_vec F /
        (lam_rw * (1 + c_rw) / 5) ≤ ∑ i : ι, μ i * σ i :=
    eq3_ensemble_transfer_lower_bound μ X P F w_jsp_vec (7937361853 / 8000000000)
      (lam_rw * (1 + c_rw) / 5) σ hμ_nn hX1 hsupp hmean_tr hmean_p (by norm_num) hw_ge
      hα_pos hσ_nn hb_le
  have hrew : (7937361853 / 8000000000 : ℝ) * H_wt w_jsp_vec F /
        (lam_rw * (1 + c_rw) / 5) =
      (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) * H_wt w_jsp_vec F := by
    unfold lam_rw c_rw; ring
  rw [hrew] at hσ_lb
  have htab := sec6_jsp_rational_table
  have hfl : f_lo_ssn < f_end := f_lo_ssn_lt_f_end_jsp
  have hpref_pos : (0 : ℝ) <
      5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw)) := by
    unfold lam_rw c_rw; norm_num
  have hstep : ∀ (ε lim : ℝ), 0 ≤ ε → ε ≤ 1 / 2 →
      lim < (5 * (7937361853 / 8000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
        H_wt w_jsp_vec (f_lo_ssn - ε) →
      f_end - ε ≤ F → lim < ∑ i : ι, μ i * σ i := by
    intro ε lim hε0 hε1 hlim hFge
    have hlt : f_lo_ssn - ε < F := by linarith
    have hH_lt : H_wt w_jsp_vec (f_lo_ssn - ε) < H_wt w_jsp_vec F :=
      htab.1 ⟨by unfold f_lo_ssn; linarith, by unfold f_lo_ssn; linarith⟩ ⟨hF0, hF1⟩ hlt
    have hmul := mul_lt_mul_of_pos_left hH_lt hpref_pos
    linarith
  have h1 : f_end ≤ F → (1060 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i := fun hF =>
    hstep 0 (1060 / 10 ^ 6) (by norm_num) (by norm_num) (by simpa using htab.2.1) (by linarith)
  have h2 : f_end - 1 / 10 ^ 7 ≤ F → (752 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (1 / 10 ^ 7) (752 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.1
  have h3 : f_end - 2 / 10 ^ 7 ≤ F → (444 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (2 / 10 ^ 7) (444 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.2.1
  have h4 : f_end - 3 / 10 ^ 7 ≤ F → (136 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (3 / 10 ^ 7) (136 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.2.2.1
  have h5 : f_end - 344 / 10 ^ 9 ≤ F → (122 : ℝ) / 10 ^ 8 < ∑ i : ι, μ i * σ i :=
    hstep (344 / 10 ^ 9) (122 / 10 ^ 8) (by norm_num) (by norm_num) htab.2.2.2.2.2
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro hσ0
  by_contra hge; push Not at hge
  have hgt := h5 hge
  have h0 : ∑ i : ι, μ i * σ i = 0 := by simp [hσ0]
  linarith

end IsotropicZeroErrorSchmidt.JointSlackParity

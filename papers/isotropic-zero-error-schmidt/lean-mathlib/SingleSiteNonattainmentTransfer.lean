import Mathlib
import PositiveSymmetryTransferCore
import PositiveSymmetryTransferPinching
import ReweightedSymmetryGapCore
import ReweightedSymmetryGapTransfer
import SingleSiteNonattainmentCore
import SingleSiteNonattainmentRank23

/-!
Module 3 (`SingleSiteNonattainmentTransfer`):
Unconditional Lean 4 + Mathlib formalization of Section 4 of
`papers/isotropic-zero-error-schmidt/rank-five-single-site-nonattainment/paper.tex`:
- All inherited 1-, 2-, 3-, and 4-active-site margins lie strictly below `M' = M - 17/5000`
  (`sec4_inherited_margins_below_M_prime`).
- Pinching extension at `M'` (`thm_nonattainment_pinching_extension`).
- Positive Bell-weight projector bound (`b_wt_wssn_le`) with exact weights `w_ssn_vec`.
- Exact 5-entry rational threshold table (`sec4_nonattainment_rational_table`) for
  `f - F ≤ 0, 10⁻⁷, 1.5·10⁻⁷, 1.8·10⁻⁷, 1.98·10⁻⁷` exceeding
  `0.000612, 0.000304, 0.000150, 0.0000579, 0.0000025`.
- Ensemble leakage bounds and **Corollary 1** (`cor1_nonattainment_symmetry_gap`):
  if every pure component has nontrivial product-unitary symmetry on at least one party's
  support, then `F < 5^{1/4}/2 - 1.98 · 10⁻⁷`.

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence
open IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleSiteNonattainment

/-! ## Section 4: Inherited Margins Below M' -/

/-- **Section 4 inherited case margins**:
Every full-rank 2-active, 3-active parity, rank-imbalance, `(0, 5)`, and 4-active bound from the
prior reweighted symmetry proof lies strictly below `M' = M_rw - 17/5000 = 9036243/323750`. -/
theorem sec4_inherited_margins_below_M_prime :
    36 - 4 * b_rw - c_rw < M_prime ∧
    (18 : ℝ) < M_prime ∧
    2 + 2 * (6 / 5 : ℝ) ^ 2 + 16 * Real.sqrt 2 < M_prime ∧
    26 + 2 * (4 / 5 : ℝ) ^ 2 < M_prime ∧
    (160867 : ℝ) / 5800 < M_prime ∧
    (2791 : ℝ) / 100 < M_prime ∧
    (279 : ℝ) / 10 < M_prime ∧
    36 - 9 * b_rw < M_prime ∧
    32 - c_rw < M_prime := by
  have hsq2 : Real.sqrt 2 < 141422 / 100000 := by
    have h : (2 : ℝ) < (141422 / 100000 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((141422 / 100000 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) h
      _ = 141422 / 100000 := Real.sqrt_sq (by norm_num)
  unfold M_prime M_rw K_rw p_rw b_rw c_rw eps_ssn
  refine ⟨by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 4: Pinching Extension & Bell Transfer at M' -/

/-- Exact Section 4 positive Bell-weight vector
`w_j = 1 + λ (v_j - M' / 80) + η (1_{j=0} - 5/16)` with `λ = 1612/10⁶`, `η = 819/10⁶`. -/
def w_ssn_vec : Fin 5 → ℝ :=
  ![12950008447517 / 12950000000000,
    12960277797517 / 12950000000000,
    12939402397517 / 12950000000000,
    12915917572517 / 12950000000000,
    12848594407517 / 12950000000000]

/-- **Section 4 pinching extension at `M'`**:
If every commuting rank-five orthogonal projection `Q` satisfies `Ψ_rw(Q) ≤ M'`, then for any
rank-five orthogonal projection `P`, `Ψ_rw(P) ≤ M' + 16 (1 + c_rw) σ` and
`σ ≤ ‖[U, P]‖_F² / δ_U²`. -/
theorem thm_nonattainment_pinching_extension (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (hSym : ∀ Q : M4, Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat u * Q = Q * prodDiagMat u → Psi_rw Q ≤ M_prime) :
    let R := pinch (prodDiag u) P
    Psi_rw P ≤ M_prime + 16 * (1 + c_rw) * hsNormSq (P - R) ∧
    ∀ δ_U : ℝ, 0 < δ_U →
      (∀ x y : Q4, prodDiag u x ≠ prodDiag u y → δ_U ≤ ‖prodDiag u x - prodDiag u y‖) →
      hsNormSq (P - R) ≤ hsNormSq (prodDiagMat u * P - P * prodDiagMat u) / δ_U ^ 2 :=
  thm_reweighted_pinching_extension_cap M_prime u hu P hPH hP2 hP5 hSym

private lemma rank5_proj_A_sec_zero_and_sum_ssn (P : M4)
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

/-- **Section 4 positive-weight projector bound**:
Under `Ψ_rw(P) ≤ M' + 16 (1 + c_rw) σ`, the updated positive weight vector `w_ssn_vec` satisfies
`b_{w_ssn}(P) ≤ 1 + (λ (1 + c_rw) / 5) σ`. -/
theorem b_wt_wssn_le (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (σ : ℝ) (hPsi : Psi_rw P ≤ M_prime + 16 * (1 + c_rw) * σ) :
    b_wt w_ssn_vec P ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ := by
  have ⟨hA0, hAsum⟩ := rank5_proj_A_sec_zero_and_sum_ssn P hPH hP2 hP5
  rw [Fin.sum_univ_five] at hAsum
  change A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80 at hAsum
  unfold Psi_rw M_prime M_rw K_rw p_rw b_rw c_rw eps_ssn at hPsi
  unfold b_wt q_bell w_ssn_vec lam_rw c_rw
  rw [Fin.sum_univ_five]
  change (12950008447517 / 12950000000000 : ℝ) * (A_sec 0 P / 80) +
    (12960277797517 / 12950000000000) * (A_sec 1 P / 80) +
    (12939402397517 / 12950000000000) * (A_sec 2 P / 80) +
    (12915917572517 / 12950000000000) * (A_sec 3 P / 80) +
    (12848594407517 / 12950000000000) * (A_sec 4 P / 80) ≤
    1 + (1612 / 10 ^ 6 * (1 + 87 / 20) / 5) * σ
  linarith

/-- Tighter 11-digit rational lower bracket `f_lo_ssn = 0.74767439061 < 5^{1/4}/2`. -/\ndef f_lo_ssn : ℝ := 74767439061 / 10 ^ 11

private lemma f_lo_ssn_lt_f_end : f_lo_ssn < f_end := by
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

/-- **Section 4 exact rational threshold table**:
1. Strict monotonicity of `H_{w_ssn}` on `[0, 1]` via strictly decreasing Bernstein coefficients.
2. Exact 5-entry leakage table for `5 w_min / (λ (1 + c_rw)) * H_{w_ssn}(f_lo_ssn - ε)` at
   `ε ∈ {0, 10⁻⁷, 1.5·10⁻⁷, 1.8·10⁻⁷, 1.98·10⁻⁷}` exceeding
   `0.000612, 0.000304, 0.000150, 0.0000579, 0.0000025`. -/
theorem sec4_nonattainment_rational_table :
    StrictMonoOn (H_wt w_ssn_vec) (Set.Icc 0 1) ∧
    (612 : ℝ) / 10 ^ 6 < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_ssn_vec f_lo_ssn ∧
    (304 : ℝ) / 10 ^ 6 < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_ssn_vec (f_lo_ssn - 1 / 10 ^ 7) ∧
    (150 : ℝ) / 10 ^ 6 < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_ssn_vec (f_lo_ssn - 15 / 10 ^ 8) ∧
    (579 : ℝ) / 10 ^ 7 < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_ssn_vec (f_lo_ssn - 18 / 10 ^ 8) ∧
    (25 : ℝ) / 10 ^ 7 < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_ssn_vec (f_lo_ssn - 198 / 10 ^ 9) := by
  have hmono : StrictMonoOn (H_wt w_ssn_vec) (Set.Icc 0 1) := by
    apply H_wt_strictMono_of_bernstein_desc w_ssn_vec <;>
      · unfold w_ssn_vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        norm_num
  refine ⟨hmono, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold H_wt p_iso w_ssn_vec f_lo_ssn lam_rw c_rw
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num

/-- **Section 4 ensemble leakage bounds and Corollary 1**:
For any pure-state ensemble `{(μ_i, X_i)}` preparing the fourth isotropic tensor power at
fidelity `F ∈ [0, 1]`, with componentwise rank-five support projectors `P_i` (left or right
party) and product unitaries `U_i = prodDiagMat (u i)` satisfying `Ψ_rw(Q) ≤ M'` for commuting
rank-five projections:
1. At `F ≥ f_end`, `E[σ] > 0.000612`.
2. At `F ≥ f_end - 10⁻⁷`, `E[σ] > 0.000304`.
3. At `F ≥ f_end - 1.5 · 10⁻⁷`, `E[σ] > 0.000150`.
4. At `F ≥ f_end - 1.8 · 10⁻⁷`, `E[σ] > 0.0000579`.
5. At `F ≥ f_end - 1.98 · 10⁻⁷`, `E[σ] > 0.0000025`.
6. **Corollary 1**: If every pure component has exact product-unitary symmetry of its support
   on at least one party (`σ_i = 0` for all `i`), then `F < f_end - 1.98 · 10⁻⁷`. -/
theorem cor1_nonattainment_symmetry_gap {ι : Type*} [Fintype ι]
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
      prodDiagMat (u i) * Q = Q * prodDiagMat (u i) → Psi_rw Q ≤ M_prime) :
    let σ : ι → ℝ := fun i => hsNormSq (P i - pinch (prodDiag (u i)) (P i))
    (f_end ≤ F → (612 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 1 / 10 ^ 7 ≤ F → (304 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 15 / 10 ^ 8 ≤ F → (150 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 18 / 10 ^ 8 ≤ F → (579 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 198 / 10 ^ 9 ≤ F → (25 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i) ∧
    ((∀ i, σ i = 0) → F < f_end - 198 / 10 ^ 9) := by
  intro σ
  have hw_ge : ∀ k : Fin 5, (12848594407517 / 12950000000000 : ℝ) ≤ w_ssn_vec k := by
    intro k; fin_cases k <;> unfold w_ssn_vec <;> norm_num
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_le : ∀ i, b_wt w_ssn_vec (P i) ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ i := fun i =>
    b_wt_wssn_le (P i) (hPH i) (hP2 i) (hP5 i) (σ i)
      (thm_nonattainment_pinching_extension (u i) (hu i) (P i) (hPH i) (hP2 i) (hP5 i) (hSym i)).1
  have hα_pos : (0 : ℝ) < lam_rw * (1 + c_rw) / 5 := by unfold lam_rw c_rw; norm_num
  have hσ_lb : (12848594407517 / 12950000000000 : ℝ) * H_wt w_ssn_vec F /
        (lam_rw * (1 + c_rw) / 5) ≤ ∑ i : ι, μ i * σ i :=
    eq3_ensemble_transfer_lower_bound μ X P F w_ssn_vec (12848594407517 / 12950000000000)
      (lam_rw * (1 + c_rw) / 5) σ hμ_nn hX1 hsupp hmean_tr hmean_p (by norm_num) hw_ge
      hα_pos hσ_nn hb_le
  have hrew : (12848594407517 / 12950000000000 : ℝ) * H_wt w_ssn_vec F /
        (lam_rw * (1 + c_rw) / 5) =
      (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) * H_wt w_ssn_vec F := by
    unfold lam_rw c_rw; ring
  rw [hrew] at hσ_lb
  have htab := sec4_nonattainment_rational_table
  have hfl : f_lo_ssn < f_end := f_lo_ssn_lt_f_end
  have hpref_pos : (0 : ℝ) <
      5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw)) := by
    unfold lam_rw c_rw; norm_num
  have hstep : ∀ (ε lim : ℝ), 0 ≤ ε → ε ≤ 1 / 2 →
      lim < (5 * (12848594407517 / 12950000000000 : ℝ) / (lam_rw * (1 + c_rw))) *
        H_wt w_ssn_vec (f_lo_ssn - ε) →
      f_end - ε ≤ F → lim < ∑ i : ι, μ i * σ i := by
    intro ε lim hε0 hε1 hlim hFge
    have hlt : f_lo_ssn - ε < F := by linarith
    have hH_lt : H_wt w_ssn_vec (f_lo_ssn - ε) < H_wt w_ssn_vec F :=
      htab.1 ⟨by unfold f_lo_ssn; linarith, by unfold f_lo_ssn; linarith⟩ ⟨hF0, hF1⟩ hlt
    have hmul := mul_lt_mul_of_pos_left hH_lt hpref_pos
    linarith
  have h1 : f_end ≤ F → (612 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i := fun hF =>
    hstep 0 (612 / 10 ^ 6) (by norm_num) (by norm_num) (by simpa using htab.2.1) (by linarith)
  have h2 : f_end - 1 / 10 ^ 7 ≤ F → (304 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (1 / 10 ^ 7) (304 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.1
  have h3 : f_end - 15 / 10 ^ 8 ≤ F → (150 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (15 / 10 ^ 8) (150 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.2.1
  have h4 : f_end - 18 / 10 ^ 8 ≤ F → (579 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i :=
    hstep (18 / 10 ^ 8) (579 / 10 ^ 7) (by norm_num) (by norm_num) htab.2.2.2.2.1
  have h5 : f_end - 198 / 10 ^ 9 ≤ F → (25 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i :=
    hstep (198 / 10 ^ 9) (25 / 10 ^ 7) (by norm_num) (by norm_num) htab.2.2.2.2.2
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro hσ0
  by_contra hge; push Not at hge
  have hgt := h5 hge
  have h0 : ∑ i : ι, μ i * σ i = 0 := by simp [hσ0]
  linarith

end IsotropicZeroErrorSchmidt.SingleSiteNonattainment

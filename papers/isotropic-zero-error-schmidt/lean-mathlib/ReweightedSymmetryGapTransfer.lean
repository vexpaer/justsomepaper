import Mathlib
import PositiveSymmetryTransferCore
import PositiveSymmetryTransferPinching
import ReweightedSymmetryGapCore

/-!
Module 3 (`ReweightedSymmetryGapTransfer`):
- Section 4: Reweighted pinching extension (`thm_reweighted_pinching_extension`:
  `Ψ_rw(P) ≤ M_rw + 16(1 + c_rw) σ_U(P)` and `σ_U(P) ≤ ‖[U, P]‖_F² / δ_U²`),
  positive Bell-weight bound (`b_wt_wrw_le`), exact rational threshold table
  (`sec4_reweighted_rational_table`), and ensemble leakage bounds + Corollary 1
  (`cor1_reweighted_symmetry_gap`: `F < 5^{1/4}/2 - 1.8 · 10⁻⁷`, improving `1.9 · 10⁻⁸`
  by `180/19 > 9`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence
open IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

noncomputable section

namespace IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

/-! ## Section 4: Definitions -/

def lam_rw : ℝ := 1612 / 10 ^ 6
def eta_rw : ℝ := 819 / 10 ^ 6

/-- Section 4 positive Bell-weight vector
`w_j = 1 + λ (v_j - M_rw / 80) + η (1_{j=0} - 5/16)`. -/
def w_rw_vec : Fin 5 → ℝ :=
  ![41440024193 / 41440000000,
    41472886113 / 41440000000,
    41406084833 / 41440000000,
    41330933393 / 41440000000,
    8223099853 / 8288000000]

private def B_sec_rw (k : ℕ) (A B : M4) : ℂ :=
  ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k),
    star (pauli4 w * A).trace * (pauli4 w * B).trace

private lemma B_sec_rw_self (k : ℕ) (L : M4) : B_sec_rw k L L = (A_sec k L : ℂ) := by
  unfold B_sec_rw A_sec
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma A_sec_nonneg_rw (k : ℕ) (L : M4) : 0 ≤ A_sec k L := by
  unfold A_sec
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsNormSq_eq_trace_conj_rw (M : M4) : (hsNormSq M : ℂ) = (Mᴴ * M).trace := by
  unfold hsNormSq
  rw [Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma A_sec_sum_eq_16_hsNormSq_rw (L : M4) :
    ∑ k : Fin 5, A_sec k.val L = 16 * hsNormSq L := by
  have hpar := (pauli4_orthonormal_and_parseval L).2.2.1
  rw [Fin.sum_univ_five]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hpar
  simpa using hpar

private lemma Psi_rw_quad_bounds (L : M4) :
    -16 * c_rw * hsNormSq L ≤ Psi_rw L ∧ Psi_rw L ≤ 16 * hsNormSq L := by
  have hsum := A_sec_sum_eq_16_hsNormSq_rw L
  rw [Fin.sum_univ_five] at hsum
  change A_sec 0 L + A_sec 1 L + A_sec 2 L + A_sec 3 L + A_sec 4 L = 16 * hsNormSq L at hsum
  have h0 := A_sec_nonneg_rw 0 L
  have h1 := A_sec_nonneg_rw 1 L
  have h2 := A_sec_nonneg_rw 2 L
  have h3 := A_sec_nonneg_rw 3 L
  have h4 := A_sec_nonneg_rw 4 L
  unfold Psi_rw b_rw c_rw
  constructor <;> linarith

private lemma rank5_proj_A_sec_zero_and_sum_rw (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    A_sec 0 P = 25 ∧ ∑ k : Fin 5, A_sec k.val P = 80 := by
  have hA0 : A_sec 0 P = 25 := by
    unfold A_sec
    have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        have hcard : (Finset.univ.filter (fun i : Fin 4 => w i ≠ 0)).card = 0 :=
          (Finset.mem_filter.mp h).2
        rw [Finset.card_eq_zero] at hcard
        funext j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hcard] at hmem; exact Finset.notMem_empty j hmem
      · intro hw; subst hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    rw [hfilt, Finset.sum_singleton]
    have hp0 : pauli4 (fun _ => 0) = 1 := by
      ext x y
      simp only [pauli4, Matrix.one_apply]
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
    have h := hsNormSq_eq_trace_conj_rw P
    rw [hPH, hP2, hP5] at h
    exact_mod_cast h
  have hsum := A_sec_sum_eq_16_hsNormSq_rw P
  rw [hhs] at hsum
  exact ⟨hA0, by linarith⟩

/-! ## Part 4.1: Reweighted Quadratic Pinching Extension -/

set_option maxHeartbeats 800000 in
/-- **Section 4 reweighted pinching extension**:
For any rank-five orthogonal projection `P` and product unitary `U = prodDiagMat u`
(`‖u k b‖ = 1`), let `R = pinch (prodDiag u) P` and `σ = ‖P - R‖_F²`.
If every commuting rank-five orthogonal projection `Q` (`U Q = Q U`) satisfies `Ψ_rw(Q) ≤ M_rw`,
then:
1. `Ψ_rw(P) ≤ M_rw + 16 (1 + c_rw) σ`, and
2. for any spectral gap `δ_U > 0` separating distinct eigenvalues of `U`,
   `σ ≤ ‖[U, P]‖_F² / δ_U²`. -/
theorem thm_reweighted_pinching_extension_cap (M_cap : ℝ)
    (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (hSym : ∀ Q : M4, Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat u * Q = Q * prodDiagMat u → Psi_rw Q ≤ M_cap) :
    let R := pinch (prodDiag u) P
    Psi_rw P ≤ M_cap + 16 * (1 + c_rw) * hsNormSq (P - R) ∧
    ∀ δ_U : ℝ, 0 < δ_U →
      (∀ x y : Q4, prodDiag u x ≠ prodDiag u y → δ_U ≤ ‖prodDiag u x - prodDiag u y‖) →
      hsNormSq (P - R) ≤ hsNormSq (prodDiagMat u * P - P * prodDiagMat u) / δ_U ^ 2 := by
  intro R
  let v : Q4 → ℂ := prodDiag u
  let U : M4 := prodDiagMat u
  have horth : ∀ k : ℕ, A_sec k P = A_sec k R + A_sec k (P - R) :=
    (pinch_pauli_orthogonality u hu P).1
  have hhs_orth : hsNormSq P = hsNormSq R + hsNormSq (P - R) :=
    (pinch_pauli_orthogonality u hu P).2.2.2
  have hPsi_split : Psi_rw P = Psi_rw R + Psi_rw (P - R) := by
    unfold Psi_rw
    rw [horth 1, horth 3, horth 4]; ring
  have hRH : Rᴴ = R := by
    ext x y
    simp only [Matrix.conjTranspose_apply, R, pinch, Matrix.of_apply]
    by_cases hxy : v y = v x
    · dsimp only [v] at hxy
      simp only [hxy, eq_comm, ↓reduceIte]
      have h := congr_fun (congr_fun hPH x) y
      simpa [Matrix.conjTranspose_apply] using h.symm
    · have hyx : v x ≠ v y := Ne.symm hxy
      dsimp only [v] at hxy hyx
      simp [hxy, hyx]
  have sum_subtype_eq : ∀ (a : ℂ) (f : Q4 → ℂ), (∀ z : Q4, v z ≠ a → f z = 0) →
      ∑ z : Q4, f z = ∑ z : {x : Q4 // v x = a}, f z.1 := by
    intro a f hf
    rw [← Finset.sum_subset (Finset.filter_subset (fun z : Q4 => v z = a) Finset.univ)]
    · symm
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z _; simp [z.2]
      · intro z₁ _ z₂ _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩
      · intro z _; rfl
    · intro z _ hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hf z hz
  let Rblk : (a : ℂ) → Matrix {x : Q4 // v x = a} {x : Q4 // v x = a} ℂ :=
    fun _ x y => R x.1 y.1
  have hRblk_H : ∀ a : ℂ, (Rblk a).IsHermitian := fun a => by
    show (Rblk a)ᴴ = Rblk a
    ext x y
    rw [Matrix.conjTranspose_apply]
    have h := congr_fun (congr_fun hRH x.1) y.1
    simpa [Rblk, Matrix.conjTranspose_apply] using h
  let Wblk : (a : ℂ) → Matrix {x : Q4 // v x = a} {x : Q4 // v x = a} ℂ :=
    fun a => ((hRblk_H a).eigenvectorUnitary : Matrix _ _ ℂ)
  have hWblk_unitL : ∀ a : ℂ, (Wblk a)ᴴ * Wblk a = 1 := fun a =>
    Matrix.mem_unitaryGroup_iff'.mp (hRblk_H a).eigenvectorUnitary.2
  have hWblk_unitR : ∀ a : ℂ, Wblk a * (Wblk a)ᴴ = 1 := fun a =>
    Matrix.mem_unitaryGroup_iff.mp (hRblk_H a).eigenvectorUnitary.2
  have hWblk_diag : ∀ a : ℂ,
      (Wblk a)ᴴ * Rblk a * Wblk a =
        Matrix.diagonal (fun z : {x : Q4 // v x = a} => ((hRblk_H a).eigenvalues z : ℂ)) := by
    intro a
    have hsp := (hRblk_H a).spectral_theorem
    have h1 : Rblk a = Wblk a *
        Matrix.diagonal (fun z : {x : Q4 // v x = a} => ((hRblk_H a).eigenvalues z : ℂ)) *
        (Wblk a)ᴴ := by
      simpa [Wblk, Function.comp_def, Matrix.star_eq_conjTranspose] using hsp
    calc (Wblk a)ᴴ * Rblk a * Wblk a
        = ((Wblk a)ᴴ * Wblk a) *
            Matrix.diagonal (fun z : {x : Q4 // v x = a} => ((hRblk_H a).eigenvalues z : ℂ)) *
            ((Wblk a)ᴴ * Wblk a) := by
          conv_lhs => arg 1; arg 2; rw [h1]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWblk_unitL a, Matrix.one_mul, Matrix.mul_one]
  let lam : Q4 → ℝ := fun x => (hRblk_H (v x)).eigenvalues ⟨x, rfl⟩
  let W : M4 := Matrix.of fun x y => if h : v x = v y then Wblk (v y) ⟨x, h⟩ ⟨y, rfl⟩ else 0
  have hW_eq : ∀ {a b : ℂ} (hab : a = b) (z x : Q4) (h1 : v z = a) (h2 : v z = b)
      (hx1 : v x = a) (hx2 : v x = b),
      Wblk a ⟨z, h1⟩ ⟨x, hx1⟩ = Wblk b ⟨z, h2⟩ ⟨x, hx2⟩ := by
    intro a b hab; subst hab; intro z x _ _ _ _; rfl
  have hW_unitL : Wᴴ * W = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : v x = v y
    · rw [sum_subtype_eq (v y)]
      · have hterm : ∀ z : {t : Q4 // v t = v y},
            star (if h : v z.1 = v x then Wblk (v x) ⟨z.1, h⟩ ⟨x, rfl⟩ else 0) *
              (if h : v z.1 = v y then Wblk (v y) ⟨z.1, h⟩ ⟨y, rfl⟩ else 0) =
            (Wblk (v y))ᴴ ⟨x, hxy⟩ z * Wblk (v y) z ⟨y, rfl⟩ := by
          intro z
          have hzx : v z.1 = v x := z.2.trans hxy.symm
          rw [dite_eq_left hzx, dite_eq_left z.2, Matrix.conjTranspose_apply,
            hW_eq hxy z.1 x hzx z.2 rfl hxy]
        simp_rw [hterm]
        have hmul := congr_fun (congr_fun (hWblk_unitL (v y)) ⟨x, hxy⟩) ⟨y, rfl⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at hmul
        exact hmul
      · intro z hzy; simp [hzy]
    · have hne : x ≠ y := fun h => hxy (congrArg v h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : v z = v x
      · have hzy : v z ≠ v y := fun h => hxy (hzx.symm.trans h)
        rw [dite_eq_left hzx, dite_eq_right hzy, mul_zero]
      · rw [dite_eq_right hzx, star_zero, zero_mul]
  have hW_unitR : W * Wᴴ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : v x = v y
    · rw [sum_subtype_eq (v y)]
      · have hterm : ∀ z : {t : Q4 // v t = v y},
            (if h : v x = v z.1 then Wblk (v z.1) ⟨x, h⟩ ⟨z.1, rfl⟩ else 0) *
              star (if h : v y = v z.1 then Wblk (v z.1) ⟨y, h⟩ ⟨z.1, rfl⟩ else 0) =
            Wblk (v y) ⟨x, hxy⟩ z * (Wblk (v y))ᴴ z ⟨y, rfl⟩ := by
          intro z
          have hxz : v x = v z.1 := hxy.trans z.2.symm
          have hyz : v y = v z.1 := z.2.symm
          rw [dite_eq_left hxz, dite_eq_left hyz, Matrix.conjTranspose_apply,
            hW_eq z.2 x z.1 hxz hxy rfl z.2, hW_eq z.2 y z.1 hyz rfl rfl z.2]
        simp_rw [hterm]
        have hmul := congr_fun (congr_fun (hWblk_unitR (v y)) ⟨x, hxy⟩) ⟨y, rfl⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at hmul
        exact hmul
      · intro z hzy
        have hyz : v y ≠ v z := Ne.symm hzy
        rw [dite_eq_right hyz, star_zero, mul_zero]
    · have hne : x ≠ y := fun h => hxy (congrArg v h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : v x = v z
      · have hyz : v y ≠ v z := fun h => hxy (hxz.trans h.symm)
        rw [dite_eq_left hxz, dite_eq_right hyz, star_zero, mul_zero]
      · rw [dite_eq_right hxz, zero_mul]
  have hW_comm_U : U * W = W * U := by
    ext x y
    simp only [Matrix.mul_apply, U, prodDiagMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [↓reduceIte, W, Matrix.of_apply]
      by_cases hxy : v x = v y
      · simp [hxy, v, mul_comm]
      · simp [hxy]
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hW_diag : Wᴴ * R * W = Matrix.diagonal (fun x => (lam x : ℂ)) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hxy : v x = v y
    · rw [sum_subtype_eq (v y)]
      · have hinner : ∀ z : {t : Q4 // v t = v y},
            (∑ w : Q4, star (W w x) * R w z.1) * W z.1 y =
            ((Wblk (v y))ᴴ * Rblk (v y)) ⟨x, hxy⟩ z * Wblk (v y) z ⟨y, rfl⟩ := by
          intro z
          congr 1
          · rw [sum_subtype_eq (v y)]
            · rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hwx : v w.1 = v x := w.2.trans hxy.symm
              rw [Matrix.conjTranspose_apply]
              dsimp only [W, Rblk, Matrix.of_apply]
              rw [dite_eq_left hwx, hW_eq hxy w.1 x hwx w.2 rfl hxy]
            · intro w hwy
              have hwx : v w ≠ v x := fun h => hwy (h.trans hxy)
              simp [W, hwx]
          · simp [W, z.2]
        simp_rw [hinner]
        have hmul := congr_fun (congr_fun (hWblk_diag (v y)) ⟨x, hxy⟩) ⟨y, rfl⟩
        rw [Matrix.mul_apply, Matrix.diagonal_apply] at hmul
        simp only [Subtype.mk.injEq] at hmul
        rw [hmul]
        by_cases hxeq : x = y
        · subst hxeq; simp [lam]
        · simp [hxeq]
      · intro z hzy; simp [W, hzy]
    · have hne : x ≠ y := fun h => hxy (congrArg v h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzy : v z = v y
      · have h0 : ∑ w : Q4, star (W w x) * R w z = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hwx : v w = v x
          · have hwz : v w ≠ v z := fun h => hxy (hwx.symm.trans (h.trans hzy))
            dsimp only [v] at hwz
            simp [R, pinch, hwz]
          · simp [W, hwx]
        rw [h0, zero_mul]
      · simp [W, hzy]
  have hlam_01 : ∀ x : Q4, 0 ≤ lam x ∧ lam x ≤ 1 := by
    intro x
    let ψ : Q4 → ℂ := fun z => W z x
    have hψ_supp : ∀ z : Q4, v z ≠ v x → ψ z = 0 := fun z hzx => by simp [ψ, W, hzx]
    have hψ_norm : ∑ z : Q4, star (ψ z) * ψ z = 1 := by
      have h := congr_fun (congr_fun hW_unitL x) x
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ψ] using h
    have hlam_quad : (lam x : ℂ) = ∑ z : Q4, ∑ w : Q4, star (ψ z) * P z w * ψ w := by
      have h := congr_fun (congr_fun hW_diag x) x
      simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      rw [← h]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      change star (ψ z) * R z w * ψ w = star (ψ z) * P z w * ψ w
      by_cases hzx : v z = v x
      · by_cases hwx : v w = v x
        · have hzw : v z = v w := hzx.trans hwx.symm
          dsimp only [v] at hzw
          simp [R, pinch, hzw]
        · rw [hψ_supp w hwx, mul_zero, mul_zero]
      · rw [hψ_supp z hzx, star_zero, zero_mul, zero_mul, zero_mul, zero_mul]
    have hP_pos : (lam x : ℂ) = ((∑ t : Q4, ‖∑ w : Q4, P t w * ψ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hlam_quad, Complex.ofReal_sum]
      symm
      have h1 : ∀ t : Q4, ((‖∑ w : Q4, P t w * ψ w‖ ^ 2 : ℝ) : ℂ) =
          ∑ z : Q4, ∑ w : Q4, star (ψ z) * (star (P t z) * P t w) * ψ w := by
        intro t
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by rw [star_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hPP : Pᴴ * P = P := by rw [hPH, hP2]
      have hP2_zw : ∑ t : Q4, star (P t z) * P t w = P z w := by
        have h := congr_fun (congr_fun hPP z) w
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      rw [← Finset.sum_mul, ← Finset.mul_sum, hP2_zw]
    have h1mP_pos : ((1 - lam x : ℝ) : ℂ) =
        ((∑ t : Q4, ‖∑ w : Q4, ((1 : M4) - P) t w * ψ w‖ ^ 2 : ℝ) : ℂ) := by
      have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
        abel
      rw [Complex.ofReal_sub, Complex.ofReal_one, hlam_quad, ← hψ_norm, Complex.ofReal_sum]
      symm
      have h1 : ∀ t : Q4, ((‖∑ w : Q4, ((1 : M4) - P) t w * ψ w‖ ^ 2 : ℝ) : ℂ) =
          ∑ z : Q4, ∑ w : Q4, star (ψ z) * (star (((1 : M4) - P) t z) * ((1 : M4) - P) t w) * ψ w := by
        intro t
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by rw [star_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∑ z : Q4, ∑ t : Q4, ∑ w : Q4,
            star (ψ z) * (star (((1 : M4) - P) t z) * ((1 : M4) - P) t w) * ψ w =
          ∑ z : Q4, ∑ w : Q4, star (ψ z) * ((1 : M4) - P) z w * ψ w := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hQzw : ∑ t : Q4, star (((1 : M4) - P) t z) * ((1 : M4) - P) t w = ((1 : M4) - P) z w := by
          have h := congr_fun (congr_fun hQ z) w
          have h1s : ∀ t : Q4, star ((1 : M4) t z) = (1 : M4) z t := fun t => by
            by_cases htz : t = z
            · subst htz; simp
            · simp [htz, Ne.symm htz]
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, h1s] using h
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQzw]
      rw [h2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1z : ∑ w : Q4, star (ψ z) * (1 : M4) z w * ψ w = star (ψ z) * ψ z := by
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hwz; simp [Ne.symm hwz]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      rw [← h1z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by
        simp only [Matrix.sub_apply]; ring
    have hge0 : 0 ≤ lam x := by
      have hre : lam x = ∑ t : Q4, ‖∑ w : Q4, P t w * ψ w‖ ^ 2 := by exact_mod_cast hP_pos
      rw [hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle1 : lam x ≤ 1 := by
      have hre : 1 - lam x = ∑ t : Q4, ‖∑ w : Q4, ((1 : M4) - P) t w * ψ w‖ ^ 2 := by
        exact_mod_cast h1mP_pos
      have hnn : 0 ≤ 1 - lam x := by rw [hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    exact ⟨hge0, hle1⟩
  have hlam_sum : ∑ x : Q4, lam x = (5 : ℝ) := by
    have hC : ((∑ x : Q4, lam x : ℝ) : ℂ) = 5 := by
      rw [Complex.ofReal_sum]
      have htr : ∑ x : Q4, (lam x : ℂ) = (Wᴴ * R * W).trace := by
        rw [hW_diag]; simp [Matrix.trace]
      rw [htr, show Wᴴ * R * W = Wᴴ * (R * W) by simp [Matrix.mul_assoc], Matrix.trace_mul_comm,
        Matrix.mul_assoc, hW_unitR, Matrix.mul_one]
      have hRtr : R.trace = P.trace := by
        simp [Matrix.trace, R, pinch]
      rw [hRtr, hP5]
    exact_mod_cast hC
  obtain ⟨S, wt, hS_card, hS_nn, hS_sum, hS_eq⟩ := hypersimplex_convex_decomp 5 lam hlam_01 hlam_sum
  let Qmat : Finset Q4 → M4 := fun I =>
    W * Matrix.diagonal (fun x : Q4 => if x ∈ I then (1 : ℂ) else 0) * Wᴴ
  have hQ_props : ∀ I ∈ S,
      (Qmat I)ᴴ = Qmat I ∧ Qmat I * Qmat I = Qmat I ∧ (Qmat I).trace = 5 ∧ U * Qmat I = Qmat I * U := by
    intro I hI
    let D : M4 := Matrix.diagonal (fun x : Q4 => if x ∈ I then (1 : ℂ) else 0)
    have hDH : Dᴴ = D := by
      ext a b; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; split_ifs <;> simp
      · simp [hab, Ne.symm hab]
    have hD2 : D * D = D := by
      ext a b; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; split_ifs <;> simp
      · simp [hab]
    have hDtr : D.trace = 5 := by
      simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp [hS_card I hI]
    have hDcomm : U * D = D * U := by
      unfold U prodDiagMat D
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext a; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (W * D * Wᴴ)ᴴ = W * D * Wᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDH,
        Matrix.mul_assoc]
    · calc Qmat I * Qmat I = W * D * (Wᴴ * W) * D * Wᴴ := by simp [Qmat, D, Matrix.mul_assoc]
        _ = W * (D * D) * Wᴴ := by rw [hW_unitL, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Qmat I := by rw [hD2]
    · calc (Qmat I).trace = ((W * D) * Wᴴ).trace := rfl
        _ = (Wᴴ * (W * D)).trace := Matrix.trace_mul_comm _ _
        _ = ((Wᴴ * W) * D).trace := by simp [Matrix.mul_assoc]
        _ = 5 := by rw [hW_unitL, Matrix.one_mul, hDtr]
    · calc U * Qmat I = (U * W) * D * Wᴴ := by simp [Qmat, D, Matrix.mul_assoc]
        _ = W * (U * D) * Wᴴ := by rw [hW_comm_U]; simp [Matrix.mul_assoc]
        _ = W * D * (U * Wᴴ) := by rw [hDcomm]; simp [Matrix.mul_assoc]
        _ = Qmat I * U := by
          have hWH_comm : U * Wᴴ = Wᴴ * U := by
            calc U * Wᴴ = (Wᴴ * W) * U * Wᴴ := by rw [hW_unitL, Matrix.one_mul]
              _ = Wᴴ * (W * U) * Wᴴ := by simp [Matrix.mul_assoc]
              _ = Wᴴ * (U * W) * Wᴴ := by rw [← hW_comm_U]
              _ = Wᴴ * U * (W * Wᴴ) := by simp [Matrix.mul_assoc]
              _ = Wᴴ * U := by rw [hW_unitR, Matrix.mul_one]
          rw [hWH_comm]; simp [Qmat, D, Matrix.mul_assoc]
  have hQ_mean : ∑ I ∈ S, (wt I : ℂ) • Qmat I = R := by
    have hdiag_sum : ∑ I ∈ S, (wt I : ℂ) •
        Matrix.diagonal (fun x : Q4 => if x ∈ I then (1 : ℂ) else 0) =
        Matrix.diagonal (fun x : Q4 => (lam x : ℂ)) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have h := congrArg (fun r : ℝ => (r : ℂ)) (hS_eq a)
        rw [Complex.ofReal_sum] at h
        rw [← h]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      · simp [hab]
    calc ∑ I ∈ S, (wt I : ℂ) • Qmat I
        = W * (∑ I ∈ S, (wt I : ℂ) •
            Matrix.diagonal (fun x : Q4 => if x ∈ I then (1 : ℂ) else 0)) * Wᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun I _ => by simp [Qmat]
      _ = W * (Wᴴ * R * W) * Wᴴ := by rw [hdiag_sum, ← hW_diag]
      _ = (W * Wᴴ) * R * (W * Wᴴ) := by simp [Matrix.mul_assoc]
      _ = R := by rw [hW_unitR, Matrix.one_mul, Matrix.mul_one]
  have hB_mean_zero : ∀ k : ℕ, ∑ I ∈ S, (wt I : ℂ) * B_sec_rw k R (Qmat I - R) = 0 := by
    intro k
    have hzero : ∑ I ∈ S, (wt I : ℂ) • (Qmat I - R) = 0 := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, hQ_mean, ← Finset.sum_smul]
      have h1 : (∑ I ∈ S, (wt I : ℂ)) = 1 := by exact_mod_cast hS_sum
      rw [h1, one_smul, sub_self]
    have hB_lin : ∀ w : W4,
        ∑ I ∈ S, (wt I : ℂ) * (pauli4 w * (Qmat I - R)).trace = 0 := by
      intro w
      have h1 : ∑ I ∈ S, (wt I : ℂ) * (pauli4 w * (Qmat I - R)).trace =
          (pauli4 w * ∑ I ∈ S, (wt I : ℂ) • (Qmat I - R)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun I _ => by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [h1, hzero, Matrix.mul_zero, Matrix.trace_zero]
    unfold B_sec_rw
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h2 : ∑ I ∈ S, (wt I : ℂ) * (star (pauli4 w * R).trace * (pauli4 w * (Qmat I - R)).trace) =
        star (pauli4 w * R).trace * ∑ I ∈ S, (wt I : ℂ) * (pauli4 w * (Qmat I - R)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [h2, hB_lin w, mul_zero]
  have hA_var : ∀ k : ℕ, ∑ I ∈ S, wt I * A_sec k (Qmat I) =
      A_sec k R + ∑ I ∈ S, wt I * A_sec k (Qmat I - R) := by
    intro k
    have hC : ((∑ I ∈ S, wt I * A_sec k (Qmat I) : ℝ) : ℂ) =
        ((A_sec k R + ∑ I ∈ S, wt I * A_sec k (Qmat I - R) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, ← B_sec_rw_self]
      have hexp : ∀ I ∈ S, (wt I : ℂ) * B_sec_rw k (Qmat I) (Qmat I) =
          (wt I : ℂ) * B_sec_rw k R R + (wt I : ℂ) * B_sec_rw k R (Qmat I - R) +
          (wt I : ℂ) * star (B_sec_rw k R (Qmat I - R)) + (wt I : ℂ) * B_sec_rw k (Qmat I - R) (Qmat I - R) := by
        intro I _
        have hQeq : Qmat I = R + (Qmat I - R) := by abel
        conv_lhs => rw [hQeq]
        have h1 : B_sec_rw k (R + (Qmat I - R)) (R + (Qmat I - R)) =
            B_sec_rw k R R + B_sec_rw k R (Qmat I - R) + B_sec_rw k (Qmat I - R) R +
            B_sec_rw k (Qmat I - R) (Qmat I - R) := by
          unfold B_sec_rw
          simp_rw [Matrix.mul_add, Matrix.trace_add, star_add]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
        have hcs : B_sec_rw k (Qmat I - R) R = star (B_sec_rw k R (Qmat I - R)) := by
          unfold B_sec_rw; rw [star_sum]
          refine Finset.sum_congr rfl fun w _ => by rw [star_mul, star_star, mul_comm]
        rw [h1, hcs]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ I ∈ S, (wt I : ℂ)) = 1 := by exact_mod_cast hS_sum
      have hstar0 : ∑ I ∈ S, (wt I : ℂ) * star (B_sec_rw k R (Qmat I - R)) = 0 := by
        have hs := congrArg star (hB_mean_zero k)
        rw [star_sum, star_zero] at hs
        rw [← hs]
        refine Finset.sum_congr rfl fun I _ => by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [h1, one_mul, hB_mean_zero k, hstar0]; ring
    exact_mod_cast hC
  have hPsi_var : ∑ I ∈ S, wt I * Psi_rw (Qmat I) =
      Psi_rw R + ∑ I ∈ S, wt I * Psi_rw (Qmat I - R) := by
    unfold Psi_rw
    have hL : ∑ I ∈ S, wt I * (A_sec 1 (Qmat I) - b_rw * A_sec 3 (Qmat I) - c_rw * A_sec 4 (Qmat I)) =
        (∑ I ∈ S, wt I * A_sec 1 (Qmat I)) - b_rw * (∑ I ∈ S, wt I * A_sec 3 (Qmat I)) -
        c_rw * (∑ I ∈ S, wt I * A_sec 4 (Qmat I)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hR : ∑ I ∈ S, wt I * (A_sec 1 (Qmat I - R) - b_rw * A_sec 3 (Qmat I - R) - c_rw * A_sec 4 (Qmat I - R)) =
        (∑ I ∈ S, wt I * A_sec 1 (Qmat I - R)) - b_rw * (∑ I ∈ S, wt I * A_sec 3 (Qmat I - R)) -
        c_rw * (∑ I ∈ S, wt I * A_sec 4 (Qmat I - R)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hL, hR, hA_var 1, hA_var 3, hA_var 4]; ring
  have hhs_var : ∑ I ∈ S, wt I * hsNormSq (Qmat I - R) = hsNormSq (P - R) := by
    have hPnorm : hsNormSq P = 5 := by
      have h := hsNormSq_eq_trace_conj_rw P
      rw [hPH, hP2, hP5] at h; exact_mod_cast h
    have hC : ((∑ I ∈ S, wt I * hsNormSq (Qmat I - R) : ℝ) : ℂ) = ((5 - hsNormSq R : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sub, hsNormSq_eq_trace_conj_rw R]
      have hterm : ∀ I ∈ S, ((wt I * hsNormSq (Qmat I - R) : ℝ) : ℂ) =
          (wt I : ℂ) * 5 - (wt I : ℂ) * (Qmat I * R).trace - (wt I : ℂ) * (R * Qmat I).trace +
          (wt I : ℂ) * (Rᴴ * R).trace := by
        intro I hI
        rw [Complex.ofReal_mul, hsNormSq_eq_trace_conj_rw]
        have ⟨hQH, hQ2, hQ5, _⟩ := hQ_props I hI
        have hmul : (Qmat I - R)ᴴ * (Qmat I - R) =
            Qmat I - Qmat I * R - R * Qmat I + Rᴴ * R := by
          rw [Matrix.conjTranspose_sub, hQH, hRH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ2]
          abel
        rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hQ5]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have h1 : (∑ I ∈ S, (wt I : ℂ)) = 1 := by exact_mod_cast hS_sum
      have hQR : ∑ I ∈ S, (wt I : ℂ) * (Qmat I * R).trace = (Rᴴ * R).trace := by
        have h2 : ∑ I ∈ S, (wt I : ℂ) * (Qmat I * R).trace =
            ((∑ I ∈ S, (wt I : ℂ) • Qmat I) * R).trace := by
          rw [Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun I _ => by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [h2, hQ_mean, hRH]
      have hRQ : ∑ I ∈ S, (wt I : ℂ) * (R * Qmat I).trace = (Rᴴ * R).trace := by
        have h2 : ∑ I ∈ S, (wt I : ℂ) * (R * Qmat I).trace =
            (R * ∑ I ∈ S, (wt I : ℂ) • Qmat I).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun I _ => by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [h2, hQ_mean, hRH]
      rw [h1, hQR, hRQ]; push_cast; ring
    have hR : ∑ I ∈ S, wt I * hsNormSq (Qmat I - R) = 5 - hsNormSq R := by exact_mod_cast hC
    linarith
  have hSym_avg : ∑ I ∈ S, wt I * Psi_rw (Qmat I) ≤ M_cap := by
    calc ∑ I ∈ S, wt I * Psi_rw (Qmat I)
        ≤ ∑ I ∈ S, wt I * M_cap := by
          refine Finset.sum_le_sum fun I hI => ?_
          have ⟨hQH, hQ2, hQ5, hQcomm⟩ := hQ_props I hI
          exact mul_le_mul_of_nonneg_left (hSym (Qmat I) hQH hQ2 hQ5 hQcomm) (hS_nn I hI)
      _ = (∑ I ∈ S, wt I) * M_cap := (Finset.sum_mul _ _ _).symm
      _ = M_cap := by rw [hS_sum, one_mul]
  have hPsi_R_le : Psi_rw R ≤ M_cap + 16 * c_rw * hsNormSq (P - R) := by
    have hlb : -16 * c_rw * hsNormSq (P - R) ≤ ∑ I ∈ S, wt I * Psi_rw (Qmat I - R) := by
      rw [← hhs_var, Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI => ?_
      have h1 := (Psi_rw_quad_bounds (Qmat I - R)).1
      calc -16 * c_rw * (wt I * hsNormSq (Qmat I - R)) = wt I * (-16 * c_rw * hsNormSq (Qmat I - R)) := by ring
        _ ≤ wt I * Psi_rw (Qmat I - R) := mul_le_mul_of_nonneg_left h1 (hS_nn I hI)
    linarith
  have hmain : Psi_rw P ≤ M_cap + 16 * (1 + c_rw) * hsNormSq (P - R) := by
    have hPR_ub := (Psi_rw_quad_bounds (P - R)).2
    linarith
  refine ⟨hmain, ?_⟩
  intro δ_U hδ hgap
  rw [le_div_iff₀ (sq_pos_of_pos hδ)]
  unfold hsNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcomm_entry : (U * P - P * U) x y = (v x - v y) * P x y := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, U, prodDiagMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp [v]; ring
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hcomm_entry, norm_mul, mul_pow]
  by_cases hxy : v x = v y
  · dsimp only [v] at hxy
    simp [R, pinch, hxy]; positivity
  · dsimp only [v] at hxy
    simp only [R, pinch, Matrix.sub_apply, Matrix.of_apply, hxy, ↓reduceIte, sub_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hδ) (hgap x y hxy) 2) (sq_nonneg _)

/-- **Section 4 reweighted pinching extension** at `M_rw`. -/\ntheorem thm_reweighted_pinching_extension (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (hSym : ∀ Q : M4, Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat u * Q = Q * prodDiagMat u → Psi_rw Q ≤ M_rw) :
    let R := pinch (prodDiag u) P
    Psi_rw P ≤ M_rw + 16 * (1 + c_rw) * hsNormSq (P - R) ∧
    ∀ δ_U : ℝ, 0 < δ_U →
      (∀ x y : Q4, prodDiag u x ≠ prodDiag u y → δ_U ≤ ‖prodDiag u x - prodDiag u y‖) →
      hsNormSq (P - R) ≤ hsNormSq (prodDiagMat u * P - P * prodDiagMat u) / δ_U ^ 2 :=
  thm_reweighted_pinching_extension_cap M_rw u hu P hPH hP2 hP5 hSym

/-! ## Part 4.2: Positive Bell-Weight Bound, Rational Table & Corollary 1 -/

/-- **Section 4 positive-weight projector bound**:
Under `Ψ_rw(P) ≤ M_rw + 16 (1 + c_rw) σ`, the Section 4 positive weight vector `w_rw_vec`
satisfies `b_{w_rw}(P) ≤ 1 + (λ (1 + c_rw) / 5) σ`. -/
theorem b_wt_wrw_le (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (σ : ℝ) (hPsi : Psi_rw P ≤ M_rw + 16 * (1 + c_rw) * σ) :
    b_wt w_rw_vec P ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ := by
  have ⟨hA0, hAsum⟩ := rank5_proj_A_sec_zero_and_sum_rw P hPH hP2 hP5
  rw [Fin.sum_univ_five] at hAsum
  change A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80 at hAsum
  unfold Psi_rw M_rw K_rw p_rw b_rw c_rw at hPsi
  unfold b_wt q_bell w_rw_vec lam_rw c_rw
  rw [Fin.sum_univ_five]
  change (41440024193 / 41440000000 : ℝ) * (A_sec 0 P / 80) +
    (41472886113 / 41440000000) * (A_sec 1 P / 80) +
    (41406084833 / 41440000000) * (A_sec 2 P / 80) +
    (41330933393 / 41440000000) * (A_sec 3 P / 80) +
    (8223099853 / 8288000000) * (A_sec 4 P / 80) ≤
    1 + (1612 / 10 ^ 6 * (1 + 87 / 20) / 5) * σ
  linarith

/-- **Section 4 exact rational threshold table**:
1. Strict monotonicity of `H_{w_rw}` on `[0, 1]` via strictly decreasing Bernstein coefficients.
2. Exact four-entry leakage table for `5 w_min / (λ (1 + c_rw)) * H_{w_rw}(f_lo - ε)` at
   `ε ∈ {0, 10⁻⁷, 1.5·10⁻⁷, 1.8·10⁻⁷}` exceeding `0.000572, 0.000264, 0.000110, 0.000018`.
3. Gap improvement ratio `(1.8 · 10⁻⁷) / (1.9 · 10⁻⁸) = 180 / 19 > 9`. -/
theorem sec4_reweighted_rational_table :
    StrictMonoOn (H_wt w_rw_vec) (Set.Icc 0 1) ∧
    (572 : ℝ) / 10 ^ 6 < (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_rw_vec f_lo_pst ∧
    (264 : ℝ) / 10 ^ 6 < (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_rw_vec (f_lo_pst - 1 / 10 ^ 7) ∧
    (110 : ℝ) / 10 ^ 6 < (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_rw_vec (f_lo_pst - 15 / 10 ^ 8) ∧
    (18 : ℝ) / 10 ^ 6 < (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) *
      H_wt w_rw_vec (f_lo_pst - 18 / 10 ^ 8) ∧
    ((18 / 10 ^ 8 : ℝ) / (19 / 10 ^ 9) = 180 / 19 ∧ (9 : ℝ) < 180 / 19) := by
  have hmono : StrictMonoOn (H_wt w_rw_vec) (Set.Icc 0 1) := by
    apply H_wt_strictMono_of_bernstein_desc w_rw_vec <;>
      · unfold w_rw_vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        norm_num
  refine ⟨hmono, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;>
    · unfold H_wt p_iso w_rw_vec f_lo_pst lam_rw c_rw
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num

/-- **Section 4 ensemble leakage bounds and Corollary 1**:
For any pure-state ensemble `{(μ_i, X_i)}` preparing the fourth isotropic tensor power at
fidelity `F ∈ [0, 1]`, with componentwise rank-five support projectors `P_i` (left or right
party) and product unitaries `U_i = prodDiagMat (u i)` satisfying the reweighted symmetry
bound `Ψ_rw(Q) ≤ M_rw` for commuting rank-five projections:
1. At `F ≥ f_end`, `E[σ] > 0.000572`.
2. At `F ≥ f_end - 10⁻⁷`, `E[σ] > 0.000264`.
3. At `F ≥ f_end - 1.5 · 10⁻⁷`, `E[σ] > 0.000110`.
4. At `F ≥ f_end - 1.8 · 10⁻⁷`, `E[σ] > 0.000018`.
5. **Corollary 1**: If every pure component has exact product-unitary symmetry of its support
   on at least one party (`σ_i = 0` for all `i`), then `F < f_end - 1.8 · 10⁻⁷`. -/
theorem cor1_reweighted_symmetry_gap {ι : Type*} [Fintype ι]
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
      prodDiagMat (u i) * Q = Q * prodDiagMat (u i) → Psi_rw Q ≤ M_rw) :
    let σ : ι → ℝ := fun i => hsNormSq (P i - pinch (prodDiag (u i)) (P i))
    (f_end ≤ F → (572 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 1 / 10 ^ 7 ≤ F → (264 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 15 / 10 ^ 8 ≤ F → (110 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 18 / 10 ^ 8 ≤ F → (18 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i) ∧
    ((∀ i, σ i = 0) → F < f_end - 18 / 10 ^ 8) := by
  intro σ
  have hw_ge : ∀ k : Fin 5, (8223099853 / 8288000000 : ℝ) ≤ w_rw_vec k := by
    intro k; fin_cases k <;> unfold w_rw_vec <;> norm_num
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_le : ∀ i, b_wt w_rw_vec (P i) ≤ 1 + (lam_rw * (1 + c_rw) / 5) * σ i := fun i =>
    b_wt_wrw_le (P i) (hPH i) (hP2 i) (hP5 i) (σ i)
      (thm_reweighted_pinching_extension (u i) (hu i) (P i) (hPH i) (hP2 i) (hP5 i) (hSym i)).1
  have hα_pos : (0 : ℝ) < lam_rw * (1 + c_rw) / 5 := by unfold lam_rw c_rw; norm_num
  have hσ_lb : (8223099853 / 8288000000 : ℝ) * H_wt w_rw_vec F / (lam_rw * (1 + c_rw) / 5) ≤
      ∑ i : ι, μ i * σ i :=
    eq3_ensemble_transfer_lower_bound μ X P F w_rw_vec (8223099853 / 8288000000)
      (lam_rw * (1 + c_rw) / 5) σ hμ_nn hX1 hsupp hmean_tr hmean_p (by norm_num) hw_ge
      hα_pos hσ_nn hb_le
  have hrew : (8223099853 / 8288000000 : ℝ) * H_wt w_rw_vec F / (lam_rw * (1 + c_rw) / 5) =
      (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) * H_wt w_rw_vec F := by
    unfold lam_rw c_rw; ring
  rw [hrew] at hσ_lb
  have htab := sec4_reweighted_rational_table
  have hfl : f_lo_pst < f_end := f_end_bounds.1
  have hpref_pos : (0 : ℝ) < 5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw)) := by
    unfold lam_rw c_rw; norm_num
  have hstep : ∀ (ε lim : ℝ), 0 ≤ ε → ε ≤ 1 / 2 →
      lim < (5 * (8223099853 / 8288000000 : ℝ) / (lam_rw * (1 + c_rw))) * H_wt w_rw_vec (f_lo_pst - ε) →
      f_end - ε ≤ F → lim < ∑ i : ι, μ i * σ i := by
    intro ε lim hε0 hε1 hlim hFge
    have hlt : f_lo_pst - ε < F := by linarith
    have hH_lt : H_wt w_rw_vec (f_lo_pst - ε) < H_wt w_rw_vec F :=
      htab.1 ⟨by unfold f_lo_pst; linarith, by unfold f_lo_pst; linarith⟩ ⟨hF0, hF1⟩ hlt
    have hmul := mul_lt_mul_of_pos_left hH_lt hpref_pos
    linarith
  have h1 : f_end ≤ F → (572 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i := fun hF =>
    hstep 0 (572 / 10 ^ 6) (by norm_num) (by norm_num) (by simpa using htab.2.1) (by linarith)
  have h2 : f_end - 1 / 10 ^ 7 ≤ F → (264 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (1 / 10 ^ 7) (264 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.1
  have h3 : f_end - 15 / 10 ^ 8 ≤ F → (110 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (15 / 10 ^ 8) (110 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.2.1
  have h4 : f_end - 18 / 10 ^ 8 ≤ F → (18 : ℝ) / 10 ^ 6 < ∑ i : ι, μ i * σ i :=
    hstep (18 / 10 ^ 8) (18 / 10 ^ 6) (by norm_num) (by norm_num) htab.2.2.2.2.1
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hσ0
  by_contra hge; push Not at hge
  have hgt := h4 hge
  have h0 : ∑ i : ι, μ i * σ i = 0 := by simp [hσ0]
  linarith

end IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

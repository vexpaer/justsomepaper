import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import ShiftedSpinFlipThm1
import CornerCompressionThm1
import ParityCornerCore
import ParityCornerResidual
import OrthogonalSectorsCore

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip
open IsotropicZeroErrorSchmidt.CornerCompression
open IsotropicZeroErrorSchmidt.ParityCorner

/-!
# Orthogonal Two-Body Sectors — Operator Bridge (Sections 1, 2, 4)

Unconditional four-qubit operator bridge for
`papers/isotropic-zero-error-schmidt/rank-five-orthogonal-residual-sectors` (`28.90`):
1. Orthogonal decomposition of the weight-4 sector into the `Z₀Z₁` sector (`S_ZZ`) and the
   orthogonal single-single double-flip sector (`S_XY`), giving `z_*² + w_*² ≤ A_sec 4 P`.
2. Explicit two-qubit product Pauli test `O = (n₁·σ) ⊗ (n₂·σ)` via 2×2 Hermitian eigenvector
   construction (zero external spectral-theorem imports), yielding `O u = u` and
   `⟨v, O v⟩ ≥ 2|⟨u, v⟩|² - 1`.
3. Exact two-qubit rank-one swap inequality `∑_{a,b∈{1,2,3}} ‖Tr(|u⟩⟨w|(σ_a⊗σ_b))‖² ≥ 2‖u‖²‖w‖² - |⟨w,u⟩|²`.
4. All three Section 4 simultaneous inequalities and the Section 1 last-two-site purity bound
   for `h ≤ 1/4`, assembled in `thm1_orthogonal_sectors_bounds` and its arbitrary site-permutation /
   sign-flip version `thm1_orthogonal_sectors_permuted`.
-/

namespace IsotropicZeroErrorSchmidt.OrthogonalSectors

noncomputable section

abbrev Q2 := Bool × Bool
abbrev M2 := Matrix Q2 Q2 ℂ

def mkQ4 (b0 b1 b2 b3 : Bool) : Q4 :=
  fun k => match k.1 with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | _ => b3

def pauli2 (a b : Fin 4) : M2 :=
  fun x y => pauli1 a x.1 y.1 * pauli1 b x.2 y.2

def S_ZZ : Finset W4 :=
  Finset.univ.filter (fun w : W4 => w 0 = 3 ∧ w 1 = 3 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0)

def S_XY : Finset W4 :=
  Finset.univ.filter (fun w : W4 => (w 0 = 1 ∨ w 0 = 2) ∧ (w 1 = 1 ∨ w 1 = 2) ∧ w 2 ≠ 0 ∧ w 3 ≠ 0)

/-! ## Part 1: Elementary 1-Qubit and 2-Qubit Pauli Identities -/

private lemma pauli1_complete (i1 j1 i2 j2 : Bool) :
    ∑ a : Fin 4, pauli1 a i1 j1 * star (pauli1 a i2 j2) =
      if i1 = i2 ∧ j1 = j2 then (2 : ℂ) else 0 := by
  cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

private lemma pauli1_herm_entry (a : Fin 4) (i j : Bool) :
    star (pauli1 a j i) = pauli1 a i j := by
  fin_cases a <;> cases i <;> cases j <;> simp [pauli1]

private lemma pauli2_herm (a b : Fin 4) : (pauli2 a b)ᴴ = pauli2 a b := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauli2, star_mul', mul_comm, pauli1_herm_entry]

private lemma pauli2_parseval (M : M2) :
    ∑ a : Fin 4, ∑ b : Fin 4, ‖(M * pauli2 a b).trace‖ ^ 2 =
      4 * ∑ x : Q2, ∑ y : Q2, ‖M x y‖ ^ 2 := by
  have hC : ((∑ a : Fin 4, ∑ b : Fin 4, ‖(M * pauli2 a b).trace‖ ^ 2 : ℝ) : ℂ) =
      ((4 * ∑ x : Q2, ∑ y : Q2, ‖M x y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm]
    have htr : ∀ a b : Fin 4, (M * pauli2 a b).trace =
        ∑ x : Q2, ∑ y : Q2, M x y * (pauli1 a y.1 x.1 * pauli1 b y.2 x.2) := by
      intro a b; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2]
    simp_rw [htr, star_sum, star_mul']
    have hexp : ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ x : Q2, ∑ y : Q2, M x y * (pauli1 a y.1 x.1 * pauli1 b y.2 x.2)) *
        (∑ x' : Q2, ∑ y' : Q2, (star (pauli1 b y'.2 x'.2) * star (pauli1 a y'.1 x'.1)) * star (M x' y')) =
        ∑ x : Q2, ∑ y : Q2, ∑ x' : Q2, ∑ y' : Q2,
          (M x y * star (M x' y')) *
          ((∑ a : Fin 4, pauli1 a y.1 x.1 * star (pauli1 a y'.1 x'.1)) *
           (∑ b : Fin 4, pauli1 b y.2 x.2 * star (pauli1 b y'.2 x'.2))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ b : Fin 4, ∑ x : Q2, ∑ y : Q2, ∑ x' : Q2, ∑ y' : Q2, ∑ a : Fin 4,
          (M x y * (pauli1 a y.1 x.1 * pauli1 b y.2 x.2)) *
          ((star (pauli1 b y'.2 x'.2) * star (pauli1 a y'.1 x'.1)) * star (M x' y'))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    simp_rw [pauli1_complete]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp; ring
      · intro y' _ hy'
        have hne : ¬(y.1 = y'.1 ∧ y.2 = y'.2) := fun ⟨h1, h2⟩ => hy' (Prod.ext h1.symm h2.symm)
        by_cases h1 : y.1 = y'.1 <;> by_cases h2 : y.2 = y'.2 <;> simp_all
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y' _ => ?_
      have hne : ¬(x.1 = x'.1 ∧ x.2 = x'.2) := fun ⟨h1, h2⟩ => hx' (Prod.ext h1.symm h2.symm)
      by_cases h1 : x.1 = x'.1 <;> by_cases h2 : x.2 = x'.2 <;> simp_all
    · intro h; exact absurd (Finset.mem_univ x) h
  exact_mod_cast hC

/-- For any 2-qubit PSD matrix `X = Gᴴ * G`, the correlation norm squared
`∑_{a,b∈{1,2,3}} ‖Tr(X (σ_a ⊗ σ_b))‖²` is at most `3 * (Tr X)²`. -/
private lemma psd2_corr_norm_le {ι : Type*} [Fintype ι] (G : Matrix ι Q2 ℂ) :
    Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3,
      ‖((Gᴴ * G) * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2) ≤
      Real.sqrt 3 * ((Gᴴ * G).trace).re := by
  let X : M2 := Gᴴ * G
  have hXtr_nn : 0 ≤ (X.trace).re := by
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hXtr_im : (X.trace).im = 0 := by
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_im]
  have hX_hs : ∑ x : Q2, ∑ y : Q2, ‖X x y‖ ^ 2 ≤ ((X.trace).re) ^ 2 := by
    have hpt : ∀ x y : Q2, ‖X x y‖ ^ 2 ≤ (X x x).re * (X y y).re := by
      intro x y
      have hxx : (X x x).re = ∑ z : ι, ‖G z x‖ ^ 2 := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hyy : (X y y).re = ∑ z : ι, ‖G z y‖ ^ 2 := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hxx, hyy]
      have h1 : ‖X x y‖ ≤ ∑ z : ι, ‖G z x‖ * ‖G z y‖ := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply]
        calc ‖∑ z : ι, star (G z x) * G z y‖
            ≤ ∑ z : ι, ‖star (G z x) * G z y‖ := norm_sum_le _ _
          _ = ∑ z : ι, ‖G z x‖ * ‖G z y‖ :=
              Finset.sum_congr rfl fun z _ => by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : ι => ‖G z x‖) (fun z : ι => ‖G z y‖)
      have hsq := mul_self_le_mul_self (norm_nonneg _) h1
      simpa [sq] using le_trans hsq h2
    calc ∑ x : Q2, ∑ y : Q2, ‖X x y‖ ^ 2
        ≤ ∑ x : Q2, ∑ y : Q2, (X x x).re * (X y y).re :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x : Q2, (X x x).re) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ((X.trace).re) ^ 2 := by simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have hpars := pauli2_parseval X
  have h00 : ‖(X * pauli2 0 0).trace‖ ^ 2 = ((X.trace).re) ^ 2 := by
    have hp00 : pauli2 0 0 = 1 := by
      ext x y; simp only [pauli2, Matrix.one_apply]
      cases x.1 <;> cases x.2 <;> cases y.1 <;> cases y.2 <;> simp [pauli1]
    rw [hp00, Matrix.mul_one, Complex.sq_norm, Complex.normSq_apply, hXtr_im]; ring
  have hsub : (∑ a : Fin 3, ∑ b : Fin 3,
      ‖(X * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2) +
      ‖(X * pauli2 0 0).trace‖ ^ 2 ≤
      ∑ a : Fin 4, ∑ b : Fin 4, ‖(X * pauli2 a b).trace‖ ^ 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    have hnn : ∀ a b : Fin 4, 0 ≤ ‖(X * pauli2 a b).trace‖ ^ 2 := fun _ _ => sq_nonneg _
    linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 2 0, hnn 3 0]
  have hle : ∑ a : Fin 3, ∑ b : Fin 3,
      ‖(X * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      3 * ((X.trace).re) ^ 2 := by
    linarith only [hsub, h00, hpars, hX_hs]
  have hrt : Real.sqrt (3 * ((X.trace).re) ^ 2) = Real.sqrt 3 * (X.trace).re := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hXtr_nn]
  rw [← hrt]
  exact Real.sqrt_le_sqrt hle

/-- **Section 2 & 4 exact two-qubit rank-one swap inequality**:
For any two-qubit vectors `u, w : Q2 → ℂ`,
`2 * (∑ |u|²) * (∑ |w|²) - |⟨w, u⟩|² ≤ ∑_{a,b∈{1,2,3}} ‖Tr(|u⟩⟨w| (σ_a ⊗ σ_b))‖²`. -/
set_option maxHeartbeats 800000 in
private lemma swap_ineq_rank1 (u w : Q2 → ℂ) :
    2 * (∑ x : Q2, ‖u x‖ ^ 2) * (∑ x : Q2, ‖w x‖ ^ 2) -
      ‖∑ x : Q2, star (w x) * u x‖ ^ 2 ≤
    ∑ a : Fin 3, ∑ b : Fin 3,
      ‖((Matrix.of fun x y => u x * star (w y)) *
        pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2 := by
  let M : M2 := Matrix.of fun x y => u x * star (w y)
  have hdet : 0 ≤ 2 * ‖u (false, false) * w (true, true) - u (true, false) * w (false, true) -
      u (false, true) * w (true, false) + u (true, true) * w (false, false)‖ ^ 2 := by positivity
  suffices hid :
      (∑ a : Fin 3, ∑ b : Fin 3,
        ‖(M * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2) -
      (2 * (∑ x : Q2, ‖u x‖ ^ 2) * (∑ x : Q2, ‖w x‖ ^ 2) -
        ‖∑ x : Q2, star (w x) * u x‖ ^ 2) =
      2 * ‖u (false, false) * w (true, true) - u (true, false) * w (false, true) -
        u (false, true) * w (true, false) + u (true, true) * w (false, false)‖ ^ 2 by
    linarith only [hid, hdet]
  simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, M, pauli2, pauli1,
    Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
  ring

/-! ## Part 2: Explicit Two-Qubit Product Pauli Test `O = (n₁·σ) ⊗ (n₂·σ)` -/

/-- Any 2×2 Hermitian matrix `A` with `Aᴴ = A`, `A * A = 1`, `A.trace = 0` is a unit real
combination of `σ₁, σ₂, σ₃`. -/
private lemma herm_invol_traceless_bloch (A : Matrix Bool Bool ℂ)
    (hH : Aᴴ = A) (h2 : A * A = 1) (htr : A.trace = 0) :
    let n : Fin 3 → ℝ := fun j => ((A * pauli1 ⟨j.1 + 1, by omega⟩).trace).re / 2
    (∑ j : Fin 3, n j ^ 2 = 1) ∧
    (A = ∑ j : Fin 3, (n j : ℂ) • pauli1 ⟨j.1 + 1, by omega⟩) := by
  dsimp only
  have h00_im : (A false false).im = 0 := by
    have h := congrArg Complex.im (congr_fun (congr_fun hH false) false)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11_eq : A true true = -A false false := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have h10_eq : A true false = star (A false true) := by
    have h := congr_fun (congr_fun hH true) false
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hunit : (A false false).re ^ 2 + (A false true).re ^ 2 + (A false true).im ^ 2 = 1 := by
    have h := congrArg Complex.re (congr_fun (congr_fun h2 false) false)
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq, Complex.one_re,
      h10_eq, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h00_im] at h
    linarith
  have hn0 : ((A * pauli1 1).trace).re / 2 = (A false true).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, pauli1,
      h10_eq, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    ring
  have hn1 : ((A * pauli1 2).trace).re / 2 = -(A false true).im := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, pauli1,
      h10_eq, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
    ring
  have hn2 : ((A * pauli1 3).trace).re / 2 = (A false false).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, pauli1,
      h11_eq, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    ring
  constructor
  · rw [Fin.sum_univ_three]
    change (((A * pauli1 1).trace).re / 2) ^ 2 + (((A * pauli1 2).trace).re / 2) ^ 2 +
      (((A * pauli1 3).trace).re / 2) ^ 2 = 1
    rw [hn0, hn1, hn2]; linarith
  · ext i j
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change A i j =
      (((A * pauli1 1).trace).re / 2 : ℂ) * pauli1 1 i j +
      (((A * pauli1 2).trace).re / 2 : ℂ) * pauli1 2 i j +
      (((A * pauli1 3).trace).re / 2 : ℂ) * pauli1 3 i j
    rw [hn0, hn1, hn2]
    cases i <;> cases j <;>
      apply Complex.ext <;>
      simp [pauli1, h11_eq, h10_eq, h00_im]

/-- Every 2×2 Hermitian matrix `ρA` has a unit eigenvector `e0 : Bool → ℂ` with real eigenvalue `λ`. -/
private lemma exists_unit_eigenvector_2x2 (ρA : Matrix Bool Bool ℂ) (hH : ρAᴴ = ρA) :
    ∃ (e0 : Bool → ℂ) (lam : ℝ),
      (∑ i : Bool, ‖e0 i‖ ^ 2 = 1) ∧ ρA *ᵥ e0 = (lam : ℂ) • e0 := by
  have ha_im : (ρA false false).im = 0 := by
    have h := congrArg Complex.im (congr_fun (congr_fun hH false) false)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hd_im : (ρA true true).im = 0 := by
    have h := congrArg Complex.im (congr_fun (congr_fun hH true) true)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10 : ρA true false = star (ρA false true) := by
    have h := congr_fun (congr_fun hH true) false
    simpa [Matrix.conjTranspose_apply] using h.symm
  set α : ℝ := (ρA false false).re
  set δA : ℝ := (ρA true true).re
  set β : ℂ := ρA false true
  have h00 : ρA false false = (α : ℂ) := Complex.ext rfl ha_im
  have h11 : ρA true true = (δA : ℂ) := Complex.ext rfl hd_im
  by_cases hβ : β = 0
  · refine ⟨fun i => if i then 0 else 1, α, by simp, ?_⟩
    ext i; cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_bool, h00, h10, β, hβ]
  · set Δ : ℝ := Real.sqrt ((α - δA) ^ 2 + 4 * ‖β‖ ^ 2)
    set lam : ℝ := (α + δA + Δ) / 2
    set t : ℝ := lam - α
    have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
    have hΔ_sq : Δ ^ 2 = (α - δA) ^ 2 + 4 * ‖β‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hquad : t * (lam - δA) = ‖β‖ ^ 2 := by
      have : t * (lam - δA) = (Δ ^ 2 - (α - δA) ^ 2) / 4 := by dsimp only [t, lam]; ring
      rw [this, hΔ_sq]; ring
    set N : ℝ := ‖β‖ ^ 2 + t ^ 2
    have hN_pos : 0 < N := by positivity
    set c : ℝ := 1 / Real.sqrt N
    let e0 : Bool → ℂ := fun i => (c : ℂ) * (if i then (t : ℂ) else β)
    refine ⟨e0, lam, ?_, ?_⟩
    · simp only [Fintype.sum_bool, e0, ↓reduceIte, Bool.false_eq_true, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc2 : c ^ 2 = 1 / N := by
        simp only [c, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
      rw [← mul_add, hc2, show ‖β‖ ^ 2 + t ^ 2 = N from rfl, one_div_mul_cancel (ne_of_gt hN_pos)]
    · ext i
      cases i
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
          e0, Bool.false_eq_true, ↓reduceIte, h00]
        change (α : ℂ) * ((c : ℂ) * β) + β * ((c : ℂ) * (t : ℂ)) = (lam : ℂ) * ((c : ℂ) * β)
        have : (α : ℂ) + (t : ℂ) = (lam : ℂ) := by
          dsimp only [t]; push_cast; ring
        linear_combination (c : ℂ) * β * this
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
          e0, Bool.false_eq_true, ↓reduceIte, h10, h11]
        change star β * ((c : ℂ) * β) + (δA : ℂ) * ((c : ℂ) * (t : ℂ)) = (lam : ℂ) * ((c : ℂ) * (t : ℂ))
        have hbb : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hqC : ((‖β‖ ^ 2 : ℝ) : ℂ) = (t : ℂ) * ((lam : ℂ) - (δA : ℂ)) := by
          rw [← hquad]; push_cast; ring
        calc star β * ((c : ℂ) * β) + (δA : ℂ) * ((c : ℂ) * (t : ℂ))
            = (c : ℂ) * (star β * β) + (δA : ℂ) * ((c : ℂ) * (t : ℂ)) := by ring
          _ = (c : ℂ) * ((t : ℂ) * ((lam : ℂ) - (δA : ℂ))) + (δA : ℂ) * ((c : ℂ) * (t : ℂ)) := by
              rw [hbb, hqC]
          _ = (lam : ℂ) * ((c : ℂ) * (t : ℂ)) := by ring

/-- **Section 4 product Pauli test**: For any unit vector `u : Q2 → ℂ`, there exist unit vectors
`n1, n2 : Fin 3 → ℝ` whose product Pauli operator `O = (n₁·σ) ⊗ (n₂·σ)` is Hermitian, unitary,
traceless, fixes `u`, and satisfies `2 |⟨u, w⟩|² - 1 ≤ Re ⟨w, O w⟩` for every unit `w`. -/
set_option maxHeartbeats 800000 in
private lemma exists_product_pauli_test (u : Q2 → ℂ) (hu : ∑ x : Q2, ‖u x‖ ^ 2 = 1) :
    ∃ (n1 n2 : Fin 3 → ℝ),
      (∑ j : Fin 3, n1 j ^ 2 = 1) ∧ (∑ k : Fin 3, n2 k ^ 2 = 1) ∧
      let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
        ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
      Oᴴ = O ∧ O * O = 1 ∧ O.trace = 0 ∧ O *ᵥ u = u ∧
      (∀ w : Q2 → ℂ, (∑ x : Q2, ‖w x‖ ^ 2 = 1) →
        2 * ‖∑ x : Q2, star (u x) * w x‖ ^ 2 - 1 ≤ (∑ x : Q2, star (w x) * (O *ᵥ w) x).re) := by
  let ρA : Matrix Bool Bool ℂ := fun i j => ∑ k : Bool, u (i, k) * star (u (j, k))
  have hρH : ρAᴴ = ρA := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ρA, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  obtain ⟨e0, lam, he0_u, he0_eig⟩ := exists_unit_eigenvector_2x2 ρA hρH
  let e1 : Bool → ℂ := fun i => if i then star (e0 false) else -star (e0 true)
  have he1_u : ∑ i : Bool, ‖e1 i‖ ^ 2 = 1 := by
    simp only [Fintype.sum_bool, e1, ↓reduceIte, Bool.false_eq_true, norm_neg, norm_star]
    rw [Fintype.sum_bool] at he0_u; linarith
  have he_orth : ∑ i : Bool, star (e0 i) * e1 i = 0 := by
    simp only [Fintype.sum_bool, e1, ↓reduceIte, Bool.false_eq_true]; ring
  have he_comp : ∀ i j : Bool, e0 i * star (e0 j) + e1 i * star (e1 j) = if i = j then 1 else 0 := by
    have h01_sq : (‖e0 false‖ ^ 2 : ℝ) + (‖e0 true‖ ^ 2 : ℝ) = 1 := by
      simpa [Fintype.sum_bool] using he0_u
    have hC : e0 false * star (e0 false) + e0 true * star (e0 true) = 1 := by
      have h1 : e0 false * star (e0 false) = ((‖e0 false‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : e0 true * star (e0 true) = ((‖e0 true‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_add, h01_sq, Complex.ofReal_one]
    intro i j; cases i <;> cases j <;> simp only [e1, ↓reduceIte, Bool.false_eq_true, star_neg,
      star_star, mul_neg, neg_mul, neg_neg]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC
  let w0 : Bool → ℂ := fun k => ∑ i : Bool, star (e0 i) * u (i, k)
  let w1 : Bool → ℂ := fun k => ∑ i : Bool, star (e1 i) * u (i, k)
  have hu_expand : ∀ i k : Bool, u (i, k) = e0 i * w0 k + e1 i * w1 k := by
    intro i k
    simp only [w0, w1, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Bool, e0 i * (star (e0 j) * u (j, k)) + e1 i * (star (e1 j) * u (j, k)) =
        (if i = j then 1 else 0) * u (j, k) := fun j => by
      rw [← he_comp i j]; ring
    simp_rw [h1]; cases i <;> simp [Fintype.sum_bool]
  have hw_orth : ∑ k : Bool, star (w1 k) * w0 k = 0 := by
    have h1 : ∑ k : Bool, star (w1 k) * w0 k =
        ∑ i : Bool, e1 i * star ((ρA *ᵥ e0) i) := by
      simp only [w1, w0, ρA, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star,
        Finset.sum_mul, Finset.mul_sum]
      simp only [Fintype.sum_bool]; ring
    rw [h1, he0_eig]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    have : ∑ i : Bool, e1 i * (star (e0 i) * (lam : ℂ)) =
        (lam : ℂ) * ∑ i : Bool, star (e0 i) * e1 i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, he_orth, mul_zero]
  have hw_norm_sum : (∑ k : Bool, ‖w0 k‖ ^ 2) + (∑ k : Bool, ‖w1 k‖ ^ 2) = 1 := by
    have hC : ((∑ k : Bool, ‖w0 k‖ ^ 2 + ∑ k : Bool, ‖w1 k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hnorm]
      have hsum_u : ∑ k : Bool, ∑ i : Bool, star (u (i, k)) * u (i, k) = 1 := by
        have h1 : ((∑ x : Q2, ‖u x‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hu, Complex.ofReal_one]
        rw [Fintype.sum_prod_type, Finset.sum_comm] at h1
        rw [Complex.ofReal_sum] at h1
        simpa only [Complex.ofReal_sum, hnorm] using h1
      rw [← hsum_u, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [hu_expand _ k, star_add, star_mul', Fintype.sum_bool]
      have he00 : star (e0 false) * e0 false + star (e0 true) * e0 true = 1 := by
        have := congrArg Complex.ofReal he0_u
        simp only [Fintype.sum_bool, Complex.ofReal_add, hnorm, Complex.ofReal_one] at this
        exact this
      have he11 : star (e1 false) * e1 false + star (e1 true) * e1 true = 1 := by
        have := congrArg Complex.ofReal he1_u
        simp only [Fintype.sum_bool, Complex.ofReal_add, hnorm, Complex.ofReal_one] at this
        exact this
      have he01 : star (e0 false) * e1 false + star (e0 true) * e1 true = 0 := by
        simpa [Fintype.sum_bool] using he_orth
      have he10 : star (e1 false) * e0 false + star (e1 true) * e0 true = 0 := by
        have := congrArg star he01
        simp only [star_add, star_mul', star_star, star_zero] at this
        linear_combination this
      linear_combination -(star (w0 k) * w0 k) * he00 - (star (w1 k) * w1 k) * he11 -
        (star (w0 k) * w1 k) * he01 - (star (w1 k) * w0 k) * he10
    exact_mod_cast hC
  -- Construct orthonormal `{f0, f1}` such that `w0 = α0 • f0` and `w1 = α1 • f1`
  have hex_f : ∃ (f0 f1 : Bool → ℂ) (α0 α1 : ℂ),
      (∑ k : Bool, ‖f0 k‖ ^ 2 = 1) ∧ (∑ k : Bool, ‖f1 k‖ ^ 2 = 1) ∧
      (∑ k : Bool, star (f0 k) * f1 k = 0) ∧
      (∀ k : Bool, w0 k = α0 * f0 k ∧ w1 k = α1 * f1 k) := by
    by_cases hw0 : ∑ k : Bool, ‖w0 k‖ ^ 2 = 0
    · have hw0z : ∀ k : Bool, w0 k = 0 := by
        intro k
        have hnn : ∀ j : Bool, 0 ≤ ‖w0 j‖ ^ 2 := fun _ => sq_nonneg _
        have h0 : ‖w0 k‖ ^ 2 = 0 := by
          rw [Fintype.sum_bool] at hw0; cases k <;> linarith [hnn false, hnn true]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hw1u : ∑ k : Bool, ‖w1 k‖ ^ 2 = 1 := by linarith
      let f0 : Bool → ℂ := fun k => if k then star (w1 false) else -star (w1 true)
      refine ⟨f0, w1, 0, 1, ?_, hw1u, ?_, fun k => ⟨by simp [hw0z k], by simp⟩⟩
      · simp only [Fintype.sum_bool, f0, ↓reduceIte, Bool.false_eq_true, norm_neg, norm_star]
        rw [Fintype.sum_bool] at hw1u; linarith
      · simp only [Fintype.sum_bool, f0, ↓reduceIte, Bool.false_eq_true, star_neg, star_star]; ring
    · have hw0_pos : 0 < ∑ k : Bool, ‖w0 k‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
      set r0 : ℝ := Real.sqrt (∑ k : Bool, ‖w0 k‖ ^ 2)
      have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hw0_pos
      let f0 : Bool → ℂ := fun k => ((1 / r0 : ℝ) : ℂ) * w0 k
      let f1 : Bool → ℂ := fun k => if k then star (f0 false) else -star (f0 true)
      have hf0_u : ∑ k : Bool, ‖f0 k‖ ^ 2 = 1 := by
        simp only [f0, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ← Finset.mul_sum]
        have hr2 : (1 / r0) ^ 2 = 1 / (∑ k : Bool, ‖w0 k‖ ^ 2) := by
          rw [div_pow, one_pow, Real.sq_sqrt hw0_pos.le]
        rw [hr2, one_div_mul_cancel (ne_of_gt hw0_pos)]
      have hf1_u : ∑ k : Bool, ‖f1 k‖ ^ 2 = 1 := by
        simp only [Fintype.sum_bool, f1, ↓reduceIte, Bool.false_eq_true, norm_neg, norm_star]
        rw [Fintype.sum_bool] at hf0_u; linarith
      have hf_orth : ∑ k : Bool, star (f0 k) * f1 k = 0 := by
        simp only [Fintype.sum_bool, f1, ↓reduceIte, Bool.false_eq_true]; ring
      have hf_comp : ∀ j k : Bool, f0 j * star (f0 k) + f1 j * star (f1 k) = if j = k then 1 else 0 := by
        have h01_sq : (‖f0 false‖ ^ 2 : ℝ) + (‖f0 true‖ ^ 2 : ℝ) = 1 := by
          simpa [Fintype.sum_bool] using hf0_u
        have hC : f0 false * star (f0 false) + f0 true * star (f0 true) = 1 := by
          have h1 : f0 false * star (f0 false) = ((‖f0 false‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : f0 true * star (f0 true) = ((‖f0 true‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [h1, h2, ← Complex.ofReal_add, h01_sq, Complex.ofReal_one]
        intro j k; cases j <;> cases k <;> simp only [f1, ↓reduceIte, Bool.false_eq_true, star_neg,
          star_star, mul_neg, neg_mul, neg_neg]
        · linear_combination hC
        · ring
        · ring
        · linear_combination hC
      let α1 : ℂ := ∑ k : Bool, star (f1 k) * w1 k
      have hw1_f0 : ∑ k : Bool, star (f0 k) * w1 k = 0 := by
        have h1 : ∑ k : Bool, star (f0 k) * w1 k =
            ((1 / r0 : ℝ) : ℂ) * star (∑ k : Bool, star (w1 k) * w0 k) := by
          simp only [f0, star_sum, star_mul', star_star, Finset.mul_sum,
            Complex.star_def, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hw_orth, star_zero, mul_zero]
      refine ⟨f0, f1, (r0 : ℂ), α1, hf0_u, hf1_u, hf_orth, fun k => ⟨?_, ?_⟩⟩
      · simp only [f0]; rw [← mul_assoc]
        have : (r0 : ℂ) * ((1 / r0 : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hr0_pos), Complex.ofReal_one]
        rw [this, one_mul]
      · have hdecomp : w1 k = (∑ j : Bool, star (f0 j) * w1 j) * f0 k + α1 * f1 k := by
          dsimp only [α1]
          simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
          have h1 : ∀ j : Bool, star (f0 j) * w1 j * f0 k + star (f1 j) * w1 j * f1 k =
              (if k = j then 1 else 0) * w1 j := fun j => by
            rw [← hf_comp k j]; ring
          simp_rw [h1]; cases k <;> simp [Fintype.sum_bool]
        rw [hw1_f0, zero_mul, zero_add] at hdecomp
        exact hdecomp
  obtain ⟨f0, f1, α0, α1, hf0_u, hf1_u, hf_orth, hw_f⟩ := hex_f
  let O1 : Matrix Bool Bool ℂ := fun i j => e0 i * star (e0 j) - e1 i * star (e1 j)
  let O2 : Matrix Bool Bool ℂ := fun i j => f0 i * star (f0 j) - f1 i * star (f1 j)
  have hO_props : ∀ (g0 g1 : Bool → ℂ),
      (∑ i : Bool, ‖g0 i‖ ^ 2 = 1) → (∑ i : Bool, ‖g1 i‖ ^ 2 = 1) →
      (∑ i : Bool, star (g0 i) * g1 i = 0) →
      (∀ i j : Bool, g0 i * star (g0 j) + g1 i * star (g1 j) = if i = j then 1 else 0) →
      let A : Matrix Bool Bool ℂ := fun i j => g0 i * star (g0 j) - g1 i * star (g1 j)
      Aᴴ = A ∧ A * A = 1 ∧ A.trace = 0 ∧ A *ᵥ g0 = g0 ∧ A *ᵥ g1 = -g1 := by
    intro g0 g1 hg0 hg1 hgo hgc
    dsimp only
    have hg00 : ∑ i : Bool, star (g0 i) * g0 i = 1 := by
      have h := congrArg Complex.ofReal hg0
      simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hg11 : ∑ i : Bool, star (g1 i) * g1 i = 1 := by
      have h := congrArg Complex.ofReal hg1
      simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hg10 : ∑ i : Bool, star (g1 i) * g0 i = 0 := by
      have h := congrArg star hgo
      simp only [star_sum, star_mul', star_star, star_zero] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_sub, star_mul', star_star]; ring
    · ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply]
      have hexp : ∑ k : Bool, (g0 i * star (g0 k) - g1 i * star (g1 k)) *
          (g0 k * star (g0 j) - g1 k * star (g1 j)) =
          g0 i * star (g0 j) * (∑ k : Bool, star (g0 k) * g0 k) +
          g1 i * star (g1 j) * (∑ k : Bool, star (g1 k) * g1 k) -
          g0 i * star (g1 j) * (∑ k : Bool, star (g0 k) * g1 k) -
          g1 i * star (g0 j) * (∑ k : Bool, star (g1 k) * g0 k) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hg00, hg11, hgo, hg10]
      simpa using hgc i j
    · simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib]
      have h0 : ∑ i : Bool, g0 i * star (g0 i) = 1 := by
        rw [← hg00]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h1 : ∑ i : Bool, g1 i * star (g1 i) = 1 := by
        rw [← hg11]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h0, h1, sub_self]
    · ext i; simp only [Matrix.mulVec, dotProduct]
      have hexp : ∑ j : Bool, (g0 i * star (g0 j) - g1 i * star (g1 j)) * g0 j =
          g0 i * (∑ j : Bool, star (g0 j) * g0 j) - g1 i * (∑ j : Bool, star (g1 j) * g0 j) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hg00, hg10]; ring
    · ext i; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
      have hexp : ∑ j : Bool, (g0 i * star (g0 j) - g1 i * star (g1 j)) * g1 j =
          g0 i * (∑ j : Bool, star (g0 j) * g1 j) - g1 i * (∑ j : Bool, star (g1 j) * g1 j) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hgo, hg11]; ring
  have hf_comp : ∀ i j : Bool, f0 i * star (f0 j) + f1 i * star (f1 j) = if i = j then 1 else 0 := by
    have h01 : ∑ k : Bool, f0 k * star (f0 k) = 1 := by
      have h := congrArg Complex.ofReal hf0_u
      simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun k _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h11 : ∑ k : Bool, f1 k * star (f1 k) = 1 := by
      have h := congrArg Complex.ofReal hf1_u
      simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun k _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h01_orth : star (f0 false) * f1 false + star (f0 true) * f1 true = 0 := by
      simpa [Fintype.sum_bool] using hf_orth
    have hdet : ‖f0 false * f1 true - f0 true * f1 false‖ ^ 2 = 1 := by
      have hC : ((‖f0 false * f1 true - f0 true * f1 false‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.star_def, Complex.ofReal_pow]
        simp only [Fintype.sum_bool] at h01 h11
        have h01_s : f0 false * star (f1 false) + f0 true * star (f1 true) = 0 := by
          have := congrArg star h01_orth
          simp only [star_add, star_mul', star_star, star_zero] at this
          linear_combination this
        linear_combination h01 * h11 - h01_orth * h01_s
      exact_mod_cast hC
    -- By 2×2 unitary row-orthonormality: `Uᴴ U = 1 → U Uᴴ = 1`
    let U : Matrix Bool Bool ℂ := fun i j => if j then f1 i else f0 i
    have hUU : Uᴴ * U = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
      cases i <;> cases j
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← h01]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf_orth
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := congrArg star hf_orth
        simp only [star_sum, star_mul', star_star, star_zero] at this
        refine Eq.trans ?_ this
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · simp only [↓reduceIte]; rw [← h11]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hUUt : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp hUU
    intro i j
    have h := congr_fun (congr_fun hUUt i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
      Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] using h
  have hO1 := hO_props e0 e1 he0_u he1_u he_orth he_comp
  have hO2 := hO_props f0 f1 hf0_u hf1_u hf_orth hf_comp
  have hb1 := herm_invol_traceless_bloch O1 hO1.1 hO1.2.1 hO1.2.2.1
  have hb2 := herm_invol_traceless_bloch O2 hO2.1 hO2.2.1 hO2.2.2.1
  set n1 : Fin 3 → ℝ := fun j => ((O1 * pauli1 ⟨j.1 + 1, by omega⟩).trace).re / 2
  set n2 : Fin 3 → ℝ := fun k => ((O2 * pauli1 ⟨k.1 + 1, by omega⟩).trace).re / 2
  let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
    ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
  have hO_kron : ∀ x y : Q2, O x y = O1 x.1 y.1 * O2 x.2 y.2 := by
    intro x y
    have h1 := congr_fun (congr_fun hb1.2 x.1) y.1
    have h2 := congr_fun (congr_fun hb2.2 x.2) y.2
    rw [h1, h2]
    simp only [O, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli2,
      Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  refine ⟨n1, n2, hb1.1, hb2.1, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, hO_kron, hO_kron, star_mul']
    have h1 := congr_fun (congr_fun hO1.1 x.1) y.1
    have h2 := congr_fun (congr_fun hO2.1 x.2) y.2
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2]; ring
  · ext x y
    simp only [Matrix.mul_apply, hO_kron, Fintype.sum_prod_type, Matrix.one_apply]
    have h1 : ∑ a : Bool, ∑ b : Bool, O1 x.1 a * O2 x.2 b * (O1 a y.1 * O2 b y.2) =
        (∑ a : Bool, O1 x.1 a * O1 a y.1) * (∑ b : Bool, O2 x.2 b * O2 b y.2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    have h1' := congr_fun (congr_fun hO1.2.1 x.1) y.1
    have h2' := congr_fun (congr_fun hO2.2.1 x.2) y.2
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1' h2'
    rw [h1', h2']
    cases x.1 <;> cases x.2 <;> cases y.1 <;> cases y.2 <;> simp
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hO_kron]
    have h1 : ∑ a : Bool, ∑ b : Bool, O1 a a * O2 b b = (O1.trace) * (O2.trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    rw [h1, hO1.2.2.1, zero_mul]
  · ext ⟨i, k⟩
    simp only [Matrix.mulVec, dotProduct, hO_kron, Fintype.sum_prod_type]
    have hu_ik : ∀ a b : Bool, u (a, b) = α0 * (e0 a * f0 b) + α1 * (e1 a * f1 b) := fun a b => by
      rw [hu_expand a b, (hw_f b).1, (hw_f b).2]; ring
    simp_rw [hu_ik]
    have hsum : ∑ a : Bool, ∑ b : Bool,
        O1 i a * O2 k b * (α0 * (e0 a * f0 b) + α1 * (e1 a * f1 b)) =
        α0 * ((O1 *ᵥ e0) i * (O2 *ᵥ f0) k) + α1 * ((O1 *ᵥ e1) i * (O2 *ᵥ f1) k) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool]; ring
    rw [hsum, hO1.2.2.2.1, hO2.2.2.2.1, hO1.2.2.2.2, hO2.2.2.2.2, Pi.neg_apply, Pi.neg_apply]
    ring
  · intro w hw
    -- Orthonormal basis projections `c00, c11, c01, c10`
    let c00 : ℂ := ∑ x : Q2, star (e0 x.1 * f0 x.2) * w x
    let c11 : ℂ := ∑ x : Q2, star (e1 x.1 * f1 x.2) * w x
    let c01 : ℂ := ∑ x : Q2, star (e0 x.1 * f1 x.2) * w x
    let c10 : ℂ := ∑ x : Q2, star (e1 x.1 * f0 x.2) * w x
    have hparseval : ‖c00‖ ^ 2 + ‖c11‖ ^ 2 + ‖c01‖ ^ 2 + ‖c10‖ ^ 2 = 1 := by
      have hC : ((‖c00‖ ^ 2 + ‖c11‖ ^ 2 + ‖c01‖ ^ 2 + ‖c10‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [Complex.ofReal_add, hnorm, c00, c11, c01, c10, star_sum, star_mul', star_star]
        have h1 : ∀ x y : Q2,
            (e0 x.1 * f0 x.2) * (star (e0 y.1) * star (f0 y.2)) +
            (e1 x.1 * f1 x.2) * (star (e1 y.1) * star (f1 y.2)) +
            (e0 x.1 * f1 x.2) * (star (e0 y.1) * star (f1 y.2)) +
            (e1 x.1 * f0 x.2) * (star (e1 y.1) * star (f0 y.2)) =
            if x = y then 1 else 0 := by
          intro x y
          have hprod : (e0 x.1 * star (e0 y.1) + e1 x.1 * star (e1 y.1)) *
              (f0 x.2 * star (f0 y.2) + f1 x.2 * star (f1 y.2)) =
              if x = y then 1 else 0 := by
            rw [he_comp, hf_comp]
            cases x.1 <;> cases x.2 <;> cases y.1 <;> cases y.2 <;> simp
          linear_combination hprod
        have hsum_w : ∑ x : Q2, star (w x) * w x = 1 := by
          have := congrArg Complex.ofReal hw
          simpa only [Complex.ofReal_sum, hnorm, Complex.ofReal_one] using this
        rw [← hsum_w]
        have hexp :
            (∑ x : Q2, star (w x) * (f0 x.2 * e0 x.1)) * (∑ y : Q2, star (f0 y.2) * star (e0 y.1) * w y) +
            (∑ x : Q2, star (w x) * (f1 x.2 * e1 x.1)) * (∑ y : Q2, star (f1 y.2) * star (e1 y.1) * w y) +
            (∑ x : Q2, star (w x) * (f1 x.2 * e0 x.1)) * (∑ y : Q2, star (f1 y.2) * star (e0 y.1) * w y) +
            (∑ x : Q2, star (w x) * (f0 x.2 * e1 x.1)) * (∑ y : Q2, star (f0 y.2) * star (e1 y.1) * w y) =
            ∑ x : Q2, ∑ y : Q2, star (w x) * w y *
              ((e0 x.1 * f0 x.2) * (star (e0 y.1) * star (f0 y.2)) +
               (e1 x.1 * f1 x.2) * (star (e1 y.1) * star (f1 y.2)) +
               (e0 x.1 * f1 x.2) * (star (e0 y.1) * star (f1 y.2)) +
               (e1 x.1 * f0 x.2) * (star (e1 y.1) * star (f0 y.2))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hexp]
        simp_rw [h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      exact_mod_cast hC
    have hOw : (∑ x : Q2, star (w x) * (O *ᵥ w) x).re =
        ‖c00‖ ^ 2 + ‖c11‖ ^ 2 - ‖c01‖ ^ 2 - ‖c10‖ ^ 2 := by
      have hC : ∑ x : Q2, star (w x) * (O *ᵥ w) x =
          ((‖c00‖ ^ 2 + ‖c11‖ ^ 2 - ‖c01‖ ^ 2 - ‖c10‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [Complex.ofReal_sub, Complex.ofReal_add, hnorm, c00, c11, c01, c10,
          star_sum, star_mul', star_star, Matrix.mulVec, dotProduct, hO_kron]
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          dsimp only [O1, O2]; ring
      rw [hC, Complex.ofReal_re]
    have huw : ∑ x : Q2, star (u x) * w x = star α0 * c00 + star α1 * c11 := by
      dsimp only [c00, c11]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hux : u x = α0 * (e0 x.1 * f0 x.2) + α1 * (e1 x.1 * f1 x.2) := by
        rw [hu_expand x.1 x.2, (hw_f x.2).1, (hw_f x.2).2]; ring
      rw [hux, star_add, star_mul', star_mul']; ring
    have hα_sq : ‖α0‖ ^ 2 + ‖α1‖ ^ 2 = 1 := by
      have h0 : ∑ k : Bool, ‖w0 k‖ ^ 2 = ‖α0‖ ^ 2 := by
        have : ∀ k : Bool, ‖w0 k‖ ^ 2 = ‖α0‖ ^ 2 * ‖f0 k‖ ^ 2 := fun k => by
          rw [(hw_f k).1, norm_mul, mul_pow]
        simp_rw [this, ← Finset.mul_sum, hf0_u, mul_one]
      have h1 : ∑ k : Bool, ‖w1 k‖ ^ 2 = ‖α1‖ ^ 2 := by
        have : ∀ k : Bool, ‖w1 k‖ ^ 2 = ‖α1‖ ^ 2 * ‖f1 k‖ ^ 2 := fun k => by
          rw [(hw_f k).2, norm_mul, mul_pow]
        simp_rw [this, ← Finset.mul_sum, hf1_u, mul_one]
      linarith [hw_norm_sum, h0, h1]
    have hcs : ‖∑ x : Q2, star (u x) * w x‖ ^ 2 ≤ ‖c00‖ ^ 2 + ‖c11‖ ^ 2 := by
      rw [huw]
      have h1 : ‖star α0 * c00 + star α1 * c11‖ ≤ ‖α0‖ * ‖c00‖ + ‖α1‖ * ‖c11‖ :=
        le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul, norm_star, norm_star])
      have h2 : (‖α0‖ * ‖c00‖ + ‖α1‖ * ‖c11‖) ^ 2 ≤
          (‖α0‖ ^ 2 + ‖α1‖ ^ 2) * (‖c00‖ ^ 2 + ‖c11‖ ^ 2) := by
        nlinarith [sq_nonneg (‖α0‖ * ‖c11‖ - ‖α1‖ * ‖c00‖)]
      have hsq := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq] at hsq
      rw [hα_sq, one_mul] at h2
      exact le_trans hsq h2
    linarith [hOw, hparseval, hcs]

/-! ## Part 3: Four-Qubit Sector Energy & Operator Bridge (`thm1_orthogonal_sectors_bounds`) -/

private lemma S_ZZ_disj_S_XY : Disjoint S_ZZ S_XY := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [S_ZZ, S_XY, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h2.1 with h0 | h0 <;> rw [h1.1] at h0 <;> exact absurd h0 (by decide)

private lemma S_ZZ_sub_S4 : S_ZZ ⊆ Finset.univ.filter (fun w : W4 => pauliWeight w = 4) := by
  intro w hw
  simp only [S_ZZ, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  unfold pauliWeight
  have hall : Finset.univ.filter (fun k : Fin 4 => w k ≠ 0) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases k
    · rw [hw.1]; decide
    · rw [hw.2.1]; decide
    · exact hw.2.2.1
    · exact hw.2.2.2
  rw [hall]; simp

private lemma S_XY_sub_S4 : S_XY ⊆ Finset.univ.filter (fun w : W4 => pauliWeight w = 4) := by
  intro w hw
  simp only [S_XY, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  unfold pauliWeight
  have hall : Finset.univ.filter (fun k : Fin 4 => w k ≠ 0) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases k
    · rcases hw.1 with h | h <;> rw [h] <;> decide
    · rcases hw.2.1 with h | h <;> rw [h] <;> decide
    · exact hw.2.2.1
    · exact hw.2.2.2
  rw [hall]; simp

/-- Orthogonal decomposition: `pauliEnergy S_ZZ P + pauliEnergy S_XY P ≤ A_sec 4 P`. -/
private lemma energy_ZZ_plus_XY_le_A4 (P : M4) :
    pauliEnergy S_ZZ P + pauliEnergy S_XY P ≤ A_sec 4 P := by
  unfold pauliEnergy A_sec
  rw [← Finset.sum_union S_ZZ_disj_S_XY]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset S_ZZ_sub_S4 S_XY_sub_S4) ?_
  intro _ _ _; exact sq_nonneg _

/-- `S_XY` energy dominates `8 * ∑_{a,b∈{1,2,3}} ‖Tr(P₁₂ (σ_a ⊗ σ_b))‖²` for any Hermitian `P`. -/
set_option maxHeartbeats 800000 in
private lemma energy_XY_ge_8_P12 (P : M4) (hPH : Pᴴ = P) :
    let P12 : M2 := fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
    8 * ∑ a : Fin 3, ∑ b : Fin 3,
      ‖(P12 * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      pauliEnergy S_XY P := by
  dsimp only
  let P12 : M2 := fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
  let mkW : Fin 2 × Fin 2 × Fin 3 × Fin 3 → W4 := fun ⟨α, β, a, b⟩ =>
    fun k => match k.1 with
      | 0 => ⟨α.1 + 1, by omega⟩
      | 1 => ⟨β.1 + 1, by omega⟩
      | 2 => ⟨a.1 + 1, by omega⟩
      | _ => ⟨b.1 + 1, by omega⟩
  have hS_XY_eq : S_XY = Finset.univ.image mkW := by
    ext w
    simp only [S_XY, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have h0' : (w 0).1 = 1 ∨ (w 0).1 = 2 := by
        rcases h0 with h | h <;> [left; right] <;> exact congrArg Fin.val h
      have h1' : (w 1).1 = 1 ∨ (w 1).1 = 2 := by
        rcases h1 with h | h <;> [left; right] <;> exact congrArg Fin.val h
      have h2' : (w 2).1 ≠ 0 := fun h => h2 (Fin.ext h)
      have h3' : (w 3).1 ≠ 0 := fun h => h3 (Fin.ext h)
      refine ⟨(⟨(w 0).1 - 1, by omega⟩, ⟨(w 1).1 - 1, by omega⟩,
               ⟨(w 2).1 - 1, by omega⟩, ⟨(w 3).1 - 1, by omega⟩), ?_⟩
      ext k; fin_cases k <;> simp only [mkW] <;> exact Fin.ext (by omega)
    · rintro ⟨⟨α, β, a, b⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · fin_cases α <;> simp [mkW]
      · fin_cases β <;> simp [mkW]
      · fin_cases a <;> simp [mkW]
      · fin_cases b <;> simp [mkW]
  have hinj : Function.Injective mkW := by
    rintro ⟨α1, β1, a1, b1⟩ ⟨α2, β2, a2, b2⟩ h
    have h0 := congrArg Fin.val (congrFun h 0)
    have h1 := congrArg Fin.val (congrFun h 1)
    have h2 := congrArg Fin.val (congrFun h 2)
    have h3 := congrArg Fin.val (congrFun h 3)
    simp only [mkW] at h0 h1 h2 h3
    exact Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  unfold pauliEnergy
  rw [hS_XY_eq, Finset.sum_image (fun _ _ _ _ h => hinj h),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  -- Swap sums so `(a, b)` are outer and `(α, β)` are inner
  have hswap : ∑ α : Fin 2, ∑ β : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
      ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2,
        ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 := by
    rw [Finset.sum_comm]
    trans ∑ a : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ∑ b : Fin 3,
        ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      trans ∑ b : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2,
          ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
      · rfl
  rw [hswap]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  -- For fixed `a, b`, compute the 4 traces `c11, c22, c12, c21`
  let a4 : Fin 4 := ⟨a.1 + 1, by omega⟩
  let b4 : Fin 4 := ⟨b.1 + 1, by omega⟩
  let T12 : ℂ := (P12 * pauli2 a4 b4).trace
  let T21 : ℂ := ∑ x : Q2, ∑ y : Q2,
    P (mkQ4 true false x.1 x.2) (mkQ4 false true y.1 y.2) * pauli2 a4 b4 y x
  let T03 : ℂ := ∑ x : Q2, ∑ y : Q2,
    P (mkQ4 false false x.1 x.2) (mkQ4 true true y.1 y.2) * pauli2 a4 b4 y x
  let T30 : ℂ := ∑ x : Q2, ∑ y : Q2,
    P (mkQ4 true true x.1 x.2) (mkQ4 false false y.1 y.2) * pauli2 a4 b4 y x
  have hT21_conj : T21 = star T12 := by
    simp only [T21, T12, P12, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hP : star (P (mkQ4 false true y.1 y.2) (mkQ4 true false x.1 x.2)) =
        P (mkQ4 true false x.1 x.2) (mkQ4 false true y.1 y.2) := by
      have h := congr_fun (congr_fun hPH (mkQ4 true false x.1 x.2)) (mkQ4 false true y.1 y.2)
      simpa [Matrix.conjTranspose_apply] using h
    have hp : star (pauli2 a4 b4 x y) = pauli2 a4 b4 y x := by
      have h := congr_fun (congr_fun (pauli2_herm a4 b4) y) x
      simpa [Matrix.conjTranspose_apply] using h
    rw [hP, hp]; ring
  -- Reindex sum over `Q4` as `Bool × Bool × Q2`
  let eQ4 : (Bool × Bool × Q2) ≃ Q4 :=
    { toFun := fun ⟨b0, b1, x⟩ => mkQ4 b0 b1 x.1 x.2
      invFun := fun q => (q 0, q 1, (q 2, q 3))
      left_inv := fun ⟨b0, b1, x2, x3⟩ => rfl
      right_inv := fun q => by ext k; fin_cases k <;> rfl }
  have htr_form : ∀ α β : Fin 2,
      (pauli4 (mkW (α, β, a, b)) * P).trace =
        pauli1 ⟨α.1 + 1, by omega⟩ true false * pauli1 ⟨β.1 + 1, by omega⟩ true false * T03 +
        pauli1 ⟨α.1 + 1, by omega⟩ false true * pauli1 ⟨β.1 + 1, by omega⟩ false true * T30 +
        pauli1 ⟨α.1 + 1, by omega⟩ true false * pauli1 ⟨β.1 + 1, by omega⟩ false true * T12 +
        pauli1 ⟨α.1 + 1, by omega⟩ false true * pauli1 ⟨β.1 + 1, by omega⟩ true false * T21 := by
    intro α β
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp eQ4]
    simp_rw [← Equiv.sum_comp eQ4]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk]
    have hpf : ∀ b0 b1 c0 c1 : Bool, ∀ x y : Q2,
        pauli4 (mkW (α, β, a, b)) (mkQ4 c0 c1 y.1 y.2) (mkQ4 b0 b1 x.1 x.2) =
          pauli1 ⟨α.1 + 1, by omega⟩ c0 b0 * pauli1 ⟨β.1 + 1, by omega⟩ c1 b1 * pauli2 a4 b4 y x := by
      intro b0 b1 c0 c1 x y
      unfold pauli4 pauli2 mkW
      rw [Fin.prod_univ_four]
      simp only [mkQ4, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    simp_rw [hpf]
    have hz : ∀ (r : Fin 2) (u : Bool), pauli1 ⟨r.1 + 1, by omega⟩ u u = 0 := by
      intro r u; fin_cases r <;> cases u <;> simp [pauli1]
    simp only [hz, zero_mul, mul_zero, add_zero, zero_add]
    simp only [T03, T30, T12, T21, P12, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.mul_sum]
    have hring : ∀ (c : ℂ) (f : Q2 → Q2 → ℂ),
        ∑ x : Q2, ∑ y : Q2, P (mkQ4 false false x.1 x.2) (mkQ4 true true y.1 y.2) * (c * f x y) =
        ∑ x : Q2, ∑ y : Q2, c * (P (mkQ4 false false x.1 x.2) (mkQ4 true true y.1 y.2) * f x y) := by
      intro c f; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  set c00 : ℂ := (pauli4 (mkW (0, 0, a, b)) * P).trace
  set c11 : ℂ := (pauli4 (mkW (1, 1, a, b)) * P).trace
  set c01 : ℂ := (pauli4 (mkW (0, 1, a, b)) * P).trace
  set c10 : ℂ := (pauli4 (mkW (1, 0, a, b)) * P).trace
  have hc00 : c00 = T03 + T30 + T12 + T21 := by
    dsimp only [c00]; rw [htr_form 0 0]; simp [pauli1]; ring
  have hc11 : c11 = -T03 - T30 + T12 + T21 := by
    dsimp only [c11]; rw [htr_form 1 1]; simp [pauli1]; ring
  have hc01 : c01 = Complex.I * T03 - Complex.I * T30 - Complex.I * T12 + Complex.I * T21 := by
    dsimp only [c01]; rw [htr_form 0 1]; simp [pauli1]; ring
  have hc10 : c10 = Complex.I * T03 - Complex.I * T30 + Complex.I * T12 - Complex.I * T21 := by
    dsimp only [c10]; rw [htr_form 1 0]; simp [pauli1]; ring
  have hsum_re : c00 + c11 = 2 * (T12 + T21) := by rw [hc00, hc11]; ring
  have hdiff_im : c10 - c01 = 2 * Complex.I * (T12 - T21) := by rw [hc01, hc10]; ring
  have hn1 : ‖c00 + c11‖ ^ 2 = 16 * T12.re ^ 2 := by
    rw [hsum_re, hT21_conj, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hn2 : ‖c10 - c01‖ ^ 2 = 16 * T12.im ^ 2 := by
    rw [hdiff_im, hT21_conj, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    ring
  have hpar1 : ‖c00 + c11‖ ^ 2 ≤ 2 * (‖c00‖ ^ 2 + ‖c11‖ ^ 2) := by
    have := norm_add_le c00 c11
    nlinarith [sq_nonneg (‖c00‖ - ‖c11‖), norm_nonneg (c00 + c11)]
  have hpar2 : ‖c10 - c01‖ ^ 2 ≤ 2 * (‖c10‖ ^ 2 + ‖c01‖ ^ 2) := by
    have := norm_sub_le c10 c01
    nlinarith [sq_nonneg (‖c10‖ - ‖c01‖), norm_nonneg (c10 - c01)]
  have hT_sq : ‖T12‖ ^ 2 = T12.re ^ 2 + T12.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change 8 * ‖T12‖ ^ 2 ≤ (‖c00‖ ^ 2 + ‖c01‖ ^ 2) + (‖c10‖ ^ 2 + ‖c11‖ ^ 2)
  linarith only [hT_sq, hn1, hn2, hpar1, hpar2]

/-- **Theorem 1 (Orthogonal two-body sectors and shared Pauli-axis operator bounds)**:
For any four-qubit rank-five locally `Z`-aligned Hermitian orthogonal projector `P : M4`
with `m 0 ≥ m 1`, `m 2 ≥ 0`, `m 3 ≥ 0`, there exist `z, w, δ, p, a, b, E, s : ℝ` realizing all
Section 1, Section 2, and Section 4 bounds simultaneously. -/
set_option maxHeartbeats 2400000 in
theorem thm1_orthogonal_sectors_bounds (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (hm_ge : ((P * pauliSiteN 4 0 3).trace).re ≥ ((P * pauliSiteN 4 1 3).trace).re)
    (hm2_nn : 0 ≤ ((P * pauliSiteN 4 2 3).trace).re)
    (hm3_nn : 0 ≤ ((P * pauliSiteN 4 3 3).trace).re) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    let h : ℝ := (8 - (m 0 + m 1)) / 2
    let d : ℝ := m 0 - m 1
    ∃ z w δ p a b E s : ℝ,
      0 ≤ z ∧ 0 ≤ w ∧ z ^ 2 + w ^ 2 ≤ A_sec 4 P ∧
      0 ≤ δ ∧ δ ≤ h ∧ 0 ≤ p ∧ p ≤ h - δ ∧
      0 ≤ a ∧ 0 ≤ b ∧ a + b + p = 1 ∧
      0 ≤ E ∧ E ^ 2 + (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2 ∧
      0 ≤ s ∧ s ≤ 1 ∧
      |a - b| + (1 - p - |a - b|) * s ≤ z + p + 2 * δ ∧
      2 * Real.sqrt (a * b) * Real.sqrt s - E ≤ w / Real.sqrt 2 ∧
      2 * Real.sqrt (a * b) * Real.sqrt (2 - s) - 2 * E ≤ w / Real.sqrt 2 ∧
      (h ≤ 1 / 4 →
        Real.sqrt (max 0 (min (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m 2 ^ 2 - m 3 ^ 2)
          (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m 2 + 2 * h) ^ 2 - (m 3 + 2 * h) ^ 2))) -
          2 * Real.sqrt 3 * h ≤ z) := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  set h : ℝ := (8 - (m 0 + m 1)) / 2
  set d : ℝ := m 0 - m 1
  have hc0 := cornerP0_properties
  obtain ⟨v, hv_unit, hv_ran, hv_ker⟩ := exists_unit_in_range_inter_ker P hPH hP2 hPtr
  let R : M4 := fun x y => v x * star (v y)
  have hR := pure_state_complementary_purity v hv_unit
  have hRH : Rᴴ = R := hR.1
  have hR2 : R * R = R := hR.2.1
  have hRtr : R.trace = 1 := hR.2.2.1
  have hPR : P * R = R := by
    ext x y; rw [Matrix.mul_apply]
    have hPvx : (P *ᵥ v) x = v x := congrFun hv_ran x
    calc ∑ z : Q4, P x z * (v z * star (v y))
        = (∑ z : Q4, P x z * v z) * star (v y) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (P *ᵥ v) x * star (v y) := rfl
      _ = v x * star (v y) := by rw [hPvx]
  have hRP : R * P = R := by
    calc R * P = Rᴴ * Pᴴ := by rw [hRH, hPH]
      _ = (P * R)ᴴ := (Matrix.conjTranspose_mul P R).symm
      _ = R := by rw [hPR, hRH]
  have hP0R : cornerP0 * R = 0 := by
    ext x y; rw [Matrix.mul_apply]
    have h0x : (cornerP0 *ᵥ v) x = 0 := congrFun hv_ker x
    calc ∑ z : Q4, cornerP0 x z * (v z * star (v y))
        = (∑ z : Q4, cornerP0 x z * v z) * star (v y) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (cornerP0 *ᵥ v) x * star (v y) := rfl
      _ = 0 := by rw [h0x, zero_mul]
  have hRP0 : R * cornerP0 = 0 := by
    calc R * cornerP0 = Rᴴ * cornerP0ᴴ := by rw [hRH, hc0.1]
      _ = (cornerP0 * R)ᴴ := (Matrix.conjTranspose_mul cornerP0 R).symm
      _ = 0 := by rw [hP0R, Matrix.conjTranspose_zero]
  have hv_core : ∀ x : Q4, isCore x = true → v x = 0 := by
    intro x hx
    have h0x := congrFun hv_ker x
    simp only [Matrix.mulVec, dotProduct, cornerP0, Matrix.diagonal_apply] at h0x
    rw [Finset.sum_eq_single x] at h0x
    · simp only [isCore, Bool.and_eq_true, Bool.not_eq_true'] at hx
      simpa [hx.1, hx.2] using h0x
    · intro y _ hy; simp [Ne.symm hy]
    · intro hx'; exact absurd (Finset.mem_univ x) hx'
  let Q : M4 := P - R
  have hQH : Qᴴ = Q := by rw [Matrix.conjTranspose_sub, hPH, hRH]
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, mul_sub, hP2, hPR, hRP, hR2]; abel
  have hQtr : Q.trace = 4 := by
    dsimp only [Q]; rw [Matrix.trace_sub, hPtr, hRtr]; norm_num
  have hQP0_tr : (Q * cornerP0).trace = (P * cornerP0).trace := by
    dsimp only [Q]; rw [sub_mul, Matrix.trace_sub, hRP0, Matrix.trace_zero, sub_zero]
  -- Define `δ, pm, q00, q11, q22, q33` and exterior blocks `u1, u2, u3 : Q2 → ℂ`
  set δ : ℝ := 4 - ((P * cornerP0).trace).re
  set pm : ℝ := ((P * cornerPmm).trace).re
  have hpm_eq : pm = h - δ := by
    have hZ := hc0.2.2.2.2.1
    have hC : (P * pauliSiteN 4 0 3).trace + (P * pauliSiteN 4 1 3).trace =
        2 * (P * cornerP0).trace - 2 * (P * cornerPmm).trace := by
      rw [← Matrix.trace_add, ← mul_add, hZ, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        mul_sub, Matrix.trace_sub]; ring
    have hre := congrArg Complex.re hC
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hre
    dsimp only [pm, h, m, δ]; linarith
  have hQ_diag_nn : ∀ x : Q4, 0 ≤ (Q x x).re := by
    intro x
    have hxx := congr_fun (congr_fun hQ2 x) x
    rw [Matrix.mul_apply] at hxx
    have hC : Q x x = ((∑ y : Q4, ‖Q y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hxx, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy := congr_fun (congr_fun hQH x) y
      rw [Matrix.conjTranspose_apply] at hxy
      rw [← hxy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  set q00 : ℝ := ∑ x : Q2, (Q (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re
  set q11 : ℝ := ∑ x : Q2, (Q (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2)).re
  set q22 : ℝ := ∑ x : Q2, (Q (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2)).re
  set q33 : ℝ := ∑ x : Q2, (Q (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2)).re
  have hq11_nn : 0 ≤ q11 := Finset.sum_nonneg fun _ _ => hQ_diag_nn _
  have hq22_nn : 0 ≤ q22 := Finset.sum_nonneg fun _ _ => hQ_diag_nn _
  have hq33_nn : 0 ≤ q33 := Finset.sum_nonneg fun _ _ => hQ_diag_nn _
  let eQ4 : (Bool × Bool × Q2) ≃ Q4 :=
    { toFun := fun ⟨b0, b1, x⟩ => mkQ4 b0 b1 x.1 x.2
      invFun := fun q => (q 0, q 1, (q 2, q 3))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun q => by ext k; fin_cases k <;> rfl }
  have hq00_eq : q00 = 4 - δ := by
    have htr : ((Q * cornerP0).trace).re = q00 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerP0, Complex.re_sum]
      rw [← Equiv.sum_comp eQ4]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk]
      have hterm : ∀ b0 b1 : Bool, ∀ x : Q2,
          (∑ y : Q4, Q (mkQ4 b0 b1 x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = false ∧ z 1 = false then (1 : ℂ) else 0)
              y (mkQ4 b0 b1 x.1 x.2)).re =
          if b0 = false ∧ b1 = false then (Q (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 x.1 x.2)).re else 0 := by
        intro b0 b1 x
        rw [Finset.sum_eq_single (mkQ4 b0 b1 x.1 x.2)]
        · simp only [Matrix.diagonal_apply_eq, mkQ4]; split_ifs <;> simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      simp_rw [hterm]; simp [q00]
    dsimp only [δ]; rw [← hQP0_tr, htr]; ring
  have hq_sum : q00 + q11 + q22 + q33 = 4 := by
    have h4 : (Q.trace).re = 4 := by rw [hQtr]; rfl
    rw [Matrix.trace, Complex.re_sum, ← Equiv.sum_comp eQ4] at h4
    simp only [Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk] at h4
    dsimp only [q00, q11, q22, q33]; linarith
  have hq_ext_sum : q11 + q22 + q33 = δ := by linarith [hq00_eq, hq_sum]
  have hδ_nn : 0 ≤ δ := by linarith
  let u1 : Q2 → ℂ := fun x => v (mkQ4 false true x.1 x.2)
  let u2 : Q2 → ℂ := fun x => v (mkQ4 true false x.1 x.2)
  let u3 : Q2 → ℂ := fun x => v (mkQ4 true true x.1 x.2)
  set a : ℝ := ∑ x : Q2, ‖u1 x‖ ^ 2
  set b : ℝ := ∑ x : Q2, ‖u2 x‖ ^ 2
  set p : ℝ := ∑ x : Q2, ‖u3 x‖ ^ 2
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habp : a + b + p = 1 := by
    have h1 := hv_unit
    rw [← Equiv.sum_comp eQ4] at h1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk] at h1
    have h0 : ∑ x : Q2, ‖v (mkQ4 false false x.1 x.2)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hv_core (mkQ4 false false x.1 x.2) (by simp [isCore, mkQ4]), norm_zero, zero_pow (by norm_num)]
    dsimp only [a, b, p, u1, u2, u3]; linarith
  have hpm_decomp : pm = q33 + p := by
    have htr : pm = ∑ x : Q2, (P (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2)).re := by
      simp only [pm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerPmm, Complex.re_sum]
      rw [← Equiv.sum_comp eQ4]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk]
      have hterm : ∀ b0 b1 : Bool, ∀ x : Q2,
          (∑ y : Q4, P (mkQ4 b0 b1 x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = true ∧ z 1 = true then (1 : ℂ) else 0)
              y (mkQ4 b0 b1 x.1 x.2)).re =
          if b0 = true ∧ b1 = true then (P (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 x.1 x.2)).re else 0 := by
        intro b0 b1 x
        rw [Finset.sum_eq_single (mkQ4 b0 b1 x.1 x.2)]
        · simp only [Matrix.diagonal_apply_eq, mkQ4]; split_ifs <;> simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      simp_rw [hterm]; simp
    rw [htr]; dsimp only [q33, p, u3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hPeq : P (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2) =
        Q (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2) +
        R (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2) := by simp [Q]
    rw [hPeq, Complex.add_re]
    dsimp only [R]
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hp_le : p ≤ h - δ := by linarith [hpm_eq, hpm_decomp, hq33_nn]
  have hδ_le_h : δ ≤ h := by linarith [hp_nn, hp_le]
  -- Bias difference: `d = m 0 - m 1 = 2 * (q11 - q22) + 2 * (a - b)`
  have hd_eq : d = 2 * (q11 - q22) + 2 * (a - b) := by
    have hZ01 : (P * pauliSiteN 4 0 3).trace - (P * pauliSiteN 4 1 3).trace =
        (P * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace := by
      rw [mul_sub, Matrix.trace_sub]
    have hre := congrArg Complex.re hZ01
    rw [Complex.sub_re] at hre
    have htr : ((P * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace).re =
        2 * (∑ x : Q2, (P (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2)).re) -
        2 * (∑ x : Q2, (P (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2)).re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [← Equiv.sum_comp eQ4]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, eQ4, Equiv.coe_fn_mk]
      have hterm : ∀ b0 b1 : Bool, ∀ x : Q2,
          (∑ y : Q4, P (mkQ4 b0 b1 x.1 x.2) y *
            (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 b0 b1 x.1 x.2)).re =
          if b0 = false ∧ b1 = true then 2 * (P (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 x.1 x.2)).re
          else if b0 = true ∧ b1 = false then -(2 * (P (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 x.1 x.2)).re)
          else 0 := by
        intro b0 b1 x
        rw [Finset.sum_eq_single (mkQ4 b0 b1 x.1 x.2)]
        · rw [Z0_sub_Z1_apply]; simp only [↓reduceIte, isBlk01, isBlk10, mkQ4]
          cases b0 <;> cases b1 <;> simp [Complex.mul_re] <;> ring
        · intro y _ hy; rw [Z0_sub_Z1_apply]; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      simp_rw [hterm]
      simp [Finset.mul_sum]; ring
    have hP1 : ∑ x : Q2, (P (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2)).re = q11 + a := by
      dsimp only [q11, a, u1]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : P (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2) =
          Q (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2) +
          R (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2) := by simp [Q]
      rw [this, Complex.add_re]; dsimp only [R]
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hP2' : ∑ x : Q2, (P (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2)).re = q22 + b := by
      dsimp only [q22, b, u2]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : P (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2) =
          Q (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2) +
          R (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2) := by simp [Q]
      rw [this, Complex.add_re]; dsimp only [R]
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    dsimp only [d, m]; linarith [hre, htr, hP1, hP2']
  -- Define `z, w, E, s`
  set z : ℝ := Real.sqrt (pauliEnergy S_ZZ P)
  set w : ℝ := Real.sqrt (pauliEnergy S_XY P)
  set E : ℝ := 2 * Real.sqrt (q11 * q22)
  have hE_nn : 0 ≤ E := by positivity
  have hE_imb : E ^ 2 + (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2 := by
    have hE2 : E ^ 2 = 4 * (q11 * q22) := by
      dsimp only [E]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hq11_nn hq22_nn)]; ring
    have hd_nn : 0 ≤ d := by dsimp only [d, m]; linarith [hm_ge]
    have habs : (d / 2 - |a - b|) ^ 2 ≤ (d / 2 - (a - b)) ^ 2 := by
      have hid : (d / 2 - (a - b)) ^ 2 - (d / 2 - |a - b|) ^ 2 = d * (|a - b| - (a - b)) := by
        rw [sq_abs]; ring
      have hnn : 0 ≤ d * (|a - b| - (a - b)) := mul_nonneg hd_nn (sub_nonneg.mpr (le_abs_self _))
      linarith only [hid, hnn]
    have hq_diff : d / 2 - (a - b) = q11 - q22 := by linarith only [hd_eq]
    have hq12 : q11 + q22 ≤ δ := by linarith only [hq_ext_sum, hq33_nn]
    have hsq_id : 4 * (q11 * q22) + (q11 - q22) ^ 2 = (q11 + q22) ^ 2 := by ring
    nlinarith only [hE2, habs, hq_diff, hq12, hsq_id, hq11_nn, hq22_nn]
  -- Define `s = |⟨u1, u2⟩|² / (a * b)` (or `0` when `a * b = 0`)
  set s : ℝ := if a * b = 0 then 0 else ‖∑ x : Q2, star (u2 x) * u1 x‖ ^ 2 / (a * b)
  have hs0 : 0 ≤ s := by
    dsimp only [s]; split_ifs
    · exact le_refl 0
    · exact div_nonneg (sq_nonneg _) (mul_nonneg ha_nn hb_nn)
  have hs1 : s ≤ 1 := by
    dsimp only [s]; split_ifs with hab0
    · norm_num
    · have hab_pos : 0 < a * b := lt_of_le_of_ne (mul_nonneg ha_nn hb_nn) (Ne.symm hab0)
      rw [div_le_one hab_pos]
      have h1 : ‖∑ x : Q2, star (u2 x) * u1 x‖ ≤ ∑ x : Q2, ‖u2 x‖ * ‖u1 x‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : Q2 => ‖u2 x‖) (fun x : Q2 => ‖u1 x‖)
      have hsq := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq] at hsq
      have hcomm : (∑ x : Q2, ‖u2 x‖ ^ 2) * (∑ x : Q2, ‖u1 x‖ ^ 2) = a * b := by
        dsimp only [a, b]; ring
      linarith [hsq, h2, hcomm]
  have hu12_eq : ‖∑ x : Q2, star (u2 x) * u1 x‖ ^ 2 = a * b * s := by
    dsimp only [s]; split_ifs with hab0
    · rw [hab0, zero_mul]
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · have hu1z : ∀ x : Q2, u1 x = 0 := fun x => by
          have h0 : ‖u1 x‖ ^ 2 = 0 :=
            le_antisymm (by rw [← ha0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        simp [hu1z]
      · have hu2z : ∀ x : Q2, u2 x = 0 := fun x => by
          have h0 : ‖u2 x‖ ^ 2 = 0 :=
            le_antisymm (by rw [← hb0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        simp [hu2z]
    · exact (mul_div_cancel₀ _ hab0).symm
  -- Submatrices `P12, Q12, R12 : M2`
  let P12 : M2 := fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
  let Q12 : M2 := fun x y => Q (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
  let R12 : M2 := Matrix.of fun x y => u1 x * star (u2 y)
  have hP12_eq : P12 = Q12 + R12 := by
    ext x y; simp only [P12, Q12, R12, Matrix.add_apply, Matrix.of_apply, Q, R, u1, u2,
      Matrix.sub_apply]; ring
  have hW_P12 : 2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
      ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤ w / Real.sqrt 2 := by
    have h8 := energy_XY_ge_8_P12 P hPH
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2)) ^ 2 ≤
        (w / Real.sqrt 2) ^ 2 := by
      rw [mul_pow, div_pow, hsq2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (pauliEnergy_nonneg S_XY P)]
      linarith only [h8]
    have hnn1 : 0 ≤ 2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by positivity
    have hnn2 : 0 ≤ w / Real.sqrt 2 := by positivity
    nlinarith only [h1, hnn1, hnn2]
  -- Inequality (8): `2 √(ab) √(2 - s) - 2E ≤ w / √2` via `swap_ineq_rank1` + `pauli2_parseval`
  have hineq8 : 2 * Real.sqrt (a * b) * Real.sqrt (2 - s) - 2 * E ≤ w / Real.sqrt 2 := by
    have hswap := swap_ineq_rank1 u1 u2
    rw [hu12_eq] at hswap
    have hR12_lb : 2 * Real.sqrt (a * b) * Real.sqrt (2 - s) ≤
        2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
          ‖(R12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
      have h1 : Real.sqrt (a * b) * Real.sqrt (2 - s) = Real.sqrt (2 * a * b - a * b * s) := by
        rw [← Real.sqrt_mul (mul_nonneg ha_nn hb_nn)]; congr 1; ring
      rw [mul_assoc, h1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hswap) (by norm_num)
    have hQ12_hs : ∑ x : Q2, ∑ y : Q2, ‖Q12 x y‖ ^ 2 ≤ q11 * q22 := by
      have hminor : ∀ x y : Q4, ‖Q x y‖ ^ 2 ≤ (Q x x).re * (Q y y).re := by
        intro x y
        have hxy : Q x y = ∑ z : Q4, star (Q z x) * Q z y := by
          have h := congr_fun (congr_fun hQ2 x) y; rw [Matrix.mul_apply] at h; rw [← h]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hzx := congr_fun (congr_fun hQH x) z
          rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
        have hxx : (Q x x).re = ∑ z : Q4, ‖Q z x‖ ^ 2 := by
          have h := congr_fun (congr_fun hQ2 x) x; rw [Matrix.mul_apply] at h
          have hC : Q x x = ((∑ z : Q4, ‖Q z x‖ ^ 2 : ℝ) : ℂ) := by
            rw [← h, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hzx := congr_fun (congr_fun hQH x) z
            rw [Matrix.conjTranspose_apply] at hzx
            rw [← hzx, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          rw [hC, Complex.ofReal_re]
        have hyy : (Q y y).re = ∑ z : Q4, ‖Q z y‖ ^ 2 := by
          have h := congr_fun (congr_fun hQ2 y) y; rw [Matrix.mul_apply] at h
          have hC : Q y y = ((∑ z : Q4, ‖Q z y‖ ^ 2 : ℝ) : ℂ) := by
            rw [← h, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hzy := congr_fun (congr_fun hQH y) z
            rw [Matrix.conjTranspose_apply] at hzy
            rw [← hzy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          rw [hC, Complex.ofReal_re]
        rw [hxy, hxx, hyy]
        have h1 : ‖∑ z : Q4, star (Q z x) * Q z y‖ ≤ ∑ z : Q4, ‖Q z x‖ * ‖Q z y‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => by rw [norm_mul, norm_star])
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Q4 => ‖Q z x‖) (fun z : Q4 => ‖Q z y‖)
        have hsq := mul_self_le_mul_self (norm_nonneg _) h1
        simpa [sq] using le_trans hsq h2
      calc ∑ x : Q2, ∑ y : Q2, ‖Q12 x y‖ ^ 2
          ≤ ∑ x : Q2, ∑ y : Q2,
              (Q (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2)).re *
              (Q (mkQ4 true false y.1 y.2) (mkQ4 true false y.1 y.2)).re :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hminor _ _
        _ = q11 * q22 := by
            dsimp only [q11, q22]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have hQ12_ub : 2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤ 2 * E := by
      have hsub : ∑ j : Fin 3, ∑ k : Fin 3,
          ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
          ∑ j : Fin 4, ∑ k : Fin 4, ‖(Q12 * pauli2 j k).trace‖ ^ 2 := by
        rw [Fin.sum_univ_four, Fin.sum_univ_three]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three]
        have hnn : ∀ j k : Fin 4, 0 ≤ ‖(Q12 * pauli2 j k).trace‖ ^ 2 := fun _ _ => sq_nonneg _
        linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 2 0, hnn 3 0]
      have hle := le_trans hsub (by rw [pauli2_parseval]; exact mul_le_mul_of_nonneg_left hQ12_hs (by norm_num))
      have hrt : Real.sqrt (4 * (q11 * q22)) = E := by
        dsimp only [E]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
      rw [← hrt]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
    -- Triangle inequality on `Fin 3 × Fin 3`
    have htri : Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(R12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
          ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
          ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
      have hsq : ∑ j : Fin 3, ∑ k : Fin 3,
          ‖(R12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
          (Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
            ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
           Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
            ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2)) ^ 2 := by
        have hR_sub : R12 = P12 - Q12 := by rw [hP12_eq]; abel
        have hpt : ∀ j k : Fin 3,
            ‖(R12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
            ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
            ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
            2 * (‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ *
                 ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖) := by
          intro j k
          rw [hR_sub, sub_mul, Matrix.trace_sub]
          have h1 := norm_sub_le (P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace
            (Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace
          nlinarith [norm_nonneg ((P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace -
            (Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace)]
        have hsum := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hcs : ∑ p : Fin 3 × Fin 3,
            ‖(P12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖ *
            ‖(Q12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖ ≤
            Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
              ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) *
            Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
              ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          refine Real.sqrt_le_sqrt ?_
          simpa only [Fintype.sum_prod_type] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun p : Fin 3 × Fin 3 => ‖(P12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
              (fun p : Fin 3 × Fin 3 => ‖(Q12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
        rw [Fintype.sum_prod_type] at hcs
        rw [add_sq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    linarith [hW_P12, hR12_lb, hQ12_ub, htri]
  -- Shared Pauli-axis inequalities (6) and (7)
  have hshared_67 :
      (|a - b| + (1 - p - |a - b|) * s ≤ z + p + 2 * δ) ∧
      (2 * Real.sqrt (a * b) * Real.sqrt s - E ≤ w / Real.sqrt 2) := by
    -- Pick dominant block `udom` (normalized)
    have hex_dom : ∃ (n1 n2 : Fin 3 → ℝ),
        (∑ j : Fin 3, n1 j ^ 2 = 1) ∧ (∑ k : Fin 3, n2 k ^ 2 = 1) ∧
        let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
          ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
        Oᴴ = O ∧ O * O = 1 ∧ O.trace = 0 ∧
        |a - b| + (1 - p - |a - b|) * s ≤
          (∑ x : Q2, star (u1 x) * (O *ᵥ u1) x).re + (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x).re ∧
        Real.sqrt (a * b) * Real.sqrt s ≤ ‖(R12 * O).trace‖ := by
      by_cases hdom : b ≤ a
      · by_cases ha0 : a = 0
        · have hb0 : b = 0 := by linarith
          obtain ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, _, _⟩ :=
            exists_product_pauli_test (fun x => if x = (false, false) then 1 else 0) (by simp [Fintype.sum_prod_type, Fintype.sum_bool])
          have hu1z : ∀ x : Q2, u1 x = 0 := fun x =>
            norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
              (by rw [← ha0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)))
          have hu2z : ∀ x : Q2, u2 x = 0 := fun x =>
            norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
              (by rw [← hb0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)))
          refine ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, ?_, ?_⟩
          · have hp1 : p = 1 := by linarith [habp]
            simp [ha0, hb0, hp1, hu1z, hu2z]
          · simp [ha0, hb0]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
          let u1h : Q2 → ℂ := fun x => ((1 / Real.sqrt a : ℝ) : ℂ) * u1 x
          have hu1h_u : ∑ x : Q2, ‖u1h x‖ ^ 2 = 1 := by
            simp only [u1h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              ← Finset.mul_sum]
            rw [div_pow, one_pow, Real.sq_sqrt ha_nn, one_div_mul_cancel (ne_of_gt ha_pos)]
          obtain ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, hOu1h, hOw_lb⟩ :=
            exists_product_pauli_test u1h hu1h_u
          let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
            ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
          have hOu1 : O *ᵥ u1 = u1 := by
            ext x
            have h1 := congrFun hOu1h x
            simp only [Matrix.mulVec, dotProduct, u1h, ← Finset.mul_sum] at h1
            have h2 : ∑ y : Q2, O x y * (((1 / Real.sqrt a : ℝ) : ℂ) * u1 y) =
                ((1 / Real.sqrt a : ℝ) : ℂ) * (O *ᵥ u1) x := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
            rw [h2] at h1
            have hne : ((1 / Real.sqrt a : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr ha_pos)))
            exact mul_left_cancel₀ hne h1
          have h1_val : (∑ x : Q2, star (u1 x) * (O *ᵥ u1) x).re = a := by
            rw [hOu1, Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_re, Complex.normSq_eq_norm_sq]

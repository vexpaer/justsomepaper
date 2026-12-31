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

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
  simp only [Matrix.conjTranspose_apply, pauli2, star_mul', pauli1_herm_entry]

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
        (∑ x' : Q2, ∑ y' : Q2, star (M x' y') * (star (pauli1 a y'.1 x'.1) * star (pauli1 b y'.2 x'.2))) =
        ∑ x : Q2, ∑ y : Q2, ∑ x' : Q2, ∑ y' : Q2,
          (M x y * star (M x' y')) *
          ((∑ a : Fin 4, pauli1 a y.1 x.1 * star (pauli1 a y'.1 x'.1)) *
           (∑ b : Fin 4, pauli1 b y.2 x.2 * star (pauli1 b y'.2 x'.2))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ b : Fin 4, ∑ x : Q2, ∑ y : Q2, ∑ x' : Q2, ∑ y' : Q2, ∑ a : Fin 4,
          (M x y * (pauli1 a y.1 x.1 * pauli1 b y.2 x.2)) *
          (star (M x' y') * (star (pauli1 a y'.1 x'.1) * star (pauli1 b y'.2 x'.2)))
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
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hXtr_im : (X.trace).im = 0 := by
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hX_hs : ∑ x : Q2, ∑ y : Q2, ‖X x y‖ ^ 2 ≤ ((X.trace).re) ^ 2 := by
    have hpt : ∀ x y : Q2, ‖X x y‖ ^ 2 ≤ (X x x).re * (X y y).re := by
      intro x y
      have hxx : (X x x).re = ∑ z : ι, ‖G z x‖ ^ 2 := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hyy : (X y y).re = ∑ z : ι, ‖G z y‖ ^ 2 := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hxx, hyy]
      have h1 : ‖X x y‖ ≤ ∑ z : ι, ‖G z x‖ * ‖G z y‖ := by
        simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply]
        calc ‖∑ z : ι, star (G z x) * G z y‖
            ≤ ∑ z : ι, ‖star (G z x) * G z y‖ := norm_sum_le _ _
          _ = ∑ z : ι, ‖G z x‖ * ‖G z y‖ :=
              Finset.sum_congr rfl fun z _ => by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : ι => ‖G z x‖) (fun z : ι => ‖G z y‖)
      have hsq : ‖X x y‖ ^ 2 ≤ (∑ z : ι, ‖G z x‖ * ‖G z y‖) ^ 2 := by
        nlinarith [norm_nonneg (X x y)]
      exact le_trans hsq h2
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
      ext ⟨x1, x2⟩ ⟨y1, y2⟩; simp only [pauli2, Matrix.one_apply]
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [pauli1]
    rw [hp00, Matrix.mul_one, Complex.sq_norm, Complex.normSq_apply, hXtr_im]; ring
  have hsub : (∑ a : Fin 3, ∑ b : Fin 3,
      ‖(X * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2) +
      ‖(X * pauli2 0 0).trace‖ ^ 2 ≤
      ∑ a : Fin 4, ∑ b : Fin 4, ‖(X * pauli2 a b).trace‖ ^ 2 := by
    have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have h12 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 2 := rfl
    have h23 : (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, h01, h12, h23]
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

set_option maxHeartbeats 800000 in
/-- **Section 2 & 4 exact two-qubit rank-one swap inequality**:
For any two-qubit vectors `u, w : Q2 → ℂ`,
`2 * (∑ |u|²) * (∑ |w|²) - |⟨w, u⟩|² ≤ ∑_{a,b∈{1,2,3}} ‖Tr(|u⟩⟨w| (σ_a ⊗ σ_b))‖²`. -/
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
  have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 1 := rfl
  have h12 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 2 := rfl
  have h23 : (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 3 := rfl
  have ht11 : (M * pauli2 1 1).trace =
      u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) +
      u (true, false) * star (w (false, true)) + u (true, true) * star (w (false, false)) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht12 : (M * pauli2 1 2).trace = Complex.I *
      (u (false, false) * star (w (true, true)) - u (false, true) * star (w (true, false)) +
       u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false))) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht13 : (M * pauli2 1 3).trace =
      u (false, false) * star (w (true, false)) - u (false, true) * star (w (true, true)) +
      u (true, false) * star (w (false, false)) - u (true, true) * star (w (false, true)) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht21 : (M * pauli2 2 1).trace = Complex.I *
      (u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) -
       u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false))) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht22 : (M * pauli2 2 2).trace =
      -u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) +
      u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false)) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht23 : (M * pauli2 2 3).trace = Complex.I *
      (u (false, false) * star (w (true, false)) - u (false, true) * star (w (true, true)) -
       u (true, false) * star (w (false, false)) + u (true, true) * star (w (false, true))) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht31 : (M * pauli2 3 1).trace =
      u (false, false) * star (w (false, true)) + u (false, true) * star (w (false, false)) -
      u (true, false) * star (w (true, true)) - u (true, true) * star (w (true, false)) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht32 : (M * pauli2 3 2).trace = Complex.I *
      (u (false, false) * star (w (false, true)) - u (false, true) * star (w (false, false)) -
       u (true, false) * star (w (true, true)) + u (true, true) * star (w (true, false))) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have ht33 : (M * pauli2 3 3).trace =
      u (false, false) * star (w (false, false)) - u (false, true) * star (w (false, true)) -
      u (true, false) * star (w (true, false)) + u (true, true) * star (w (true, true)) := by
    simp [M, pauli2, pauli1, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  simp only [Fin.sum_univ_three, h01, h12, h23, Fintype.sum_prod_type, Fintype.sum_bool,
    ht11, ht12, ht13, ht21, ht22, ht23, ht31, ht32, ht33, norm_mul, Complex.norm_I, one_mul]
  have hC : (((‖u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) +
        u (true, false) * star (w (false, true)) + u (true, true) * star (w (false, false))‖ ^ 2 +
      ‖u (false, false) * star (w (true, true)) - u (false, true) * star (w (true, false)) +
        u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false))‖ ^ 2 +
      ‖u (false, false) * star (w (true, false)) - u (false, true) * star (w (true, true)) +
        u (true, false) * star (w (false, false)) - u (true, true) * star (w (false, true))‖ ^ 2) +
      (‖u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) -
        u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false))‖ ^ 2 +
      ‖-u (false, false) * star (w (true, true)) + u (false, true) * star (w (true, false)) +
        u (true, false) * star (w (false, true)) - u (true, true) * star (w (false, false))‖ ^ 2 +
      ‖u (false, false) * star (w (true, false)) - u (false, true) * star (w (true, true)) -
        u (true, false) * star (w (false, false)) + u (true, true) * star (w (false, true))‖ ^ 2) +
      (‖u (false, false) * star (w (false, true)) + u (false, true) * star (w (false, false)) -
        u (true, false) * star (w (true, true)) - u (true, true) * star (w (true, false))‖ ^ 2 +
      ‖u (false, false) * star (w (false, true)) - u (false, true) * star (w (false, false)) -
        u (true, false) * star (w (true, true)) + u (true, true) * star (w (true, false))‖ ^ 2 +
      ‖u (false, false) * star (w (false, false)) - u (false, true) * star (w (false, true)) -
        u (true, false) * star (w (true, false)) + u (true, true) * star (w (true, true))‖ ^ 2) -
      (2 * ((‖u (true, true)‖ ^ 2 + ‖u (true, false)‖ ^ 2) +
            (‖u (false, true)‖ ^ 2 + ‖u (false, false)‖ ^ 2)) *
           ((‖w (true, true)‖ ^ 2 + ‖w (true, false)‖ ^ 2) +
            (‖w (false, true)‖ ^ 2 + ‖w (false, false)‖ ^ 2)) -
        ‖(star (w (true, true)) * u (true, true) + star (w (true, false)) * u (true, false)) +
         (star (w (false, true)) * u (false, true) + star (w (false, false)) * u (false, false))‖ ^ 2) : ℝ) : ℂ) =
      ((2 * ‖u (false, false) * w (true, true) - u (true, false) * w (false, true) -
        u (false, true) * w (true, false) + u (true, true) * w (false, false)‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      hnorm, star_add, star_sub, star_mul', star_neg, star_star]
    ring
  exact_mod_cast hC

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
    exact eq_neg_of_add_eq_zero_left htr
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
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp [pauli1, h10_eq]
  have hn1 : ((A * pauli1 2).trace).re / 2 = -(A false true).im := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp [pauli1, h10_eq]
  have hn2 : ((A * pauli1 3).trace).re / 2 = (A false false).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp [pauli1, h11_eq]
  constructor
  · rw [Fin.sum_univ_three]
    change (((A * pauli1 1).trace).re / 2) ^ 2 + (((A * pauli1 2).trace).re / 2) ^ 2 +
      (((A * pauli1 3).trace).re / 2) ^ 2 = 1
    rw [hn0, hn1, hn2]; linarith
  · ext i j
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change A i j =
      ((((A * pauli1 1).trace).re / 2 : ℝ) : ℂ) * pauli1 1 i j +
      ((((A * pauli1 2).trace).re / 2 : ℝ) : ℂ) * pauli1 2 i j +
      ((((A * pauli1 3).trace).re / 2 : ℝ) : ℂ) * pauli1 3 i j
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
    ext i; cases i <;> simp [Matrix.mulVec, dotProduct, h00, h10, β, hβ]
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
      rw [← mul_add, hc2, show t ^ 2 + ‖β‖ ^ 2 = N by dsimp only [N]; ring,
        one_div_mul_cancel (ne_of_gt hN_pos)]
    · ext i
      cases i
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
          e0, Bool.false_eq_true, ↓reduceIte, h00]
        change β * ((c : ℂ) * (t : ℂ)) + (α : ℂ) * ((c : ℂ) * β) = (lam : ℂ) * ((c : ℂ) * β)
        have : (α : ℂ) + (t : ℂ) = (lam : ℂ) := by
          dsimp only [t]; push_cast; ring
        linear_combination (c : ℂ) * β * this
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
          e0, Bool.false_eq_true, ↓reduceIte, h10, h11]
        change (δA : ℂ) * ((c : ℂ) * (t : ℂ)) + star β * ((c : ℂ) * β) = (lam : ℂ) * ((c : ℂ) * (t : ℂ))
        have hbb : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hqC : ((‖β‖ ^ 2 : ℝ) : ℂ) = (t : ℂ) * ((lam : ℂ) - (δA : ℂ)) := by
          rw [← hquad]; push_cast; ring
        calc (δA : ℂ) * ((c : ℂ) * (t : ℂ)) + star β * ((c : ℂ) * β)
            = (c : ℂ) * (star β * β) + (δA : ℂ) * ((c : ℂ) * (t : ℂ)) := by ring
          _ = (c : ℂ) * ((t : ℂ) * ((lam : ℂ) - (δA : ℂ))) + (δA : ℂ) * ((c : ℂ) * (t : ℂ)) := by
              rw [hbb, hqC]
          _ = (lam : ℂ) * ((c : ℂ) * (t : ℂ)) := by ring

set_option maxHeartbeats 800000 in
/-- **Section 4 product Pauli test**: For any unit vector `u : Q2 → ℂ`, there exist unit vectors
`n1, n2 : Fin 3 → ℝ` whose product Pauli operator `O = (n₁·σ) ⊗ (n₂·σ)` is Hermitian, unitary,
traceless, fixes `u`, and satisfies `2 |⟨u, w⟩|² - 1 ≤ Re ⟨w, O w⟩` for every unit `w`. -/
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
    rw [Matrix.conjTranspose_apply]
    dsimp only [ρA]
    simp only [star_sum, star_mul', star_star]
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
      rw [Fintype.sum_bool] at he0_u; linarith
    have hC : e0 false * star (e0 false) + e0 true * star (e0 true) = 1 := by
      have h1 : e0 false * star (e0 false) = ((‖e0 false‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : e0 true * star (e0 true) = ((‖e0 true‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_add, h01_sq, Complex.ofReal_one]
    intro i j; cases i <;> cases j <;> simp only [e1, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, star_neg, star_star, mul_neg, neg_mul, neg_neg]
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
    simp_rw [h1]; cases i <;> simp
  have hw_orth : ∑ k : Bool, star (w1 k) * w0 k = 0 := by
    have h1 : ∑ k : Bool, star (w1 k) * w0 k =
        ∑ i : Bool, e1 i * star ((ρA *ᵥ e0) i) := by
      simp only [w1, w0, ρA, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star,
        Finset.sum_mul, Finset.mul_sum]
      simp only [Fintype.sum_bool]; ring
    rw [h1, he0_eig]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    have : ∑ i : Bool, e1 i * ((lam : ℂ) * (starRingEnd ℂ) (e0 i)) =
        (lam : ℂ) * ∑ i : Bool, star (e0 i) * e1 i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Complex.star_def]; ring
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
        linear_combination this
      have he11 : star (e1 false) * e1 false + star (e1 true) * e1 true = 1 := by
        have := congrArg Complex.ofReal he1_u
        simp only [Fintype.sum_bool, Complex.ofReal_add, hnorm, Complex.ofReal_one] at this
        linear_combination this
      have he01 : star (e0 false) * e1 false + star (e0 true) * e1 true = 0 := by
        have := he_orth
        rw [Fintype.sum_bool] at this
        linear_combination this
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
      (∀ j k : Bool, f0 j * star (f0 k) + f1 j * star (f1 k) = if j = k then 1 else 0) ∧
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
      have hf_comp : ∀ j k : Bool, f0 j * star (f0 k) + w1 j * star (w1 k) = if j = k then 1 else 0 := by
        have h01_sq : (‖w1 false‖ ^ 2 : ℝ) + (‖w1 true‖ ^ 2 : ℝ) = 1 := by
          rw [Fintype.sum_bool] at hw1u; linarith
        have hC : w1 false * star (w1 false) + w1 true * star (w1 true) = 1 := by
          have h1 : w1 false * star (w1 false) = ((‖w1 false‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : w1 true * star (w1 true) = ((‖w1 true‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [h1, h2, ← Complex.ofReal_add, h01_sq, Complex.ofReal_one]
        intro j k; cases j <;> cases k <;> simp only [f0, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, star_neg, star_star, mul_neg, neg_mul, neg_neg]
        · linear_combination hC
        · ring
        · ring
        · linear_combination hC
      refine ⟨f0, w1, 0, 1, ?_, hw1u, ?_, hf_comp, fun k => ⟨by simp [hw0z k], by simp⟩⟩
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
          rw [Fintype.sum_bool] at hf0_u; linarith
        have hC : f0 false * star (f0 false) + f0 true * star (f0 true) = 1 := by
          have h1 : f0 false * star (f0 false) = ((‖f0 false‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : f0 true * star (f0 true) = ((‖f0 true‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [h1, h2, ← Complex.ofReal_add, h01_sq, Complex.ofReal_one]
        intro j k; cases j <;> cases k <;> simp only [f1, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, star_neg, star_star, mul_neg, neg_mul, neg_neg]
        · linear_combination hC
        · ring
        · ring
        · linear_combination hC
      let α1 : ℂ := ∑ k : Bool, star (f1 k) * w1 k
      have hw1_f0 : ∑ k : Bool, star (f0 k) * w1 k = 0 := by
        have h1 : ∑ k : Bool, star (f0 k) * w1 k =
            ((1 / r0 : ℝ) : ℂ) * star (∑ k : Bool, star (w1 k) * w0 k) := by
          simp only [f0, star_sum, star_mul', Finset.mul_sum,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hw_orth, star_zero, mul_zero]
      refine ⟨f0, f1, (r0 : ℂ), α1, hf0_u, hf1_u, hf_orth, hf_comp, fun k => ⟨?_, ?_⟩⟩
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
          simp_rw [h1]; cases k <;> simp
        rw [hw1_f0, zero_mul, zero_add] at hdecomp
        exact hdecomp
  obtain ⟨f0, f1, α0, α1, hf0_u, hf1_u, hf_orth, hf_comp, hw_f⟩ := hex_f
  let O1 : Matrix Bool Bool ℂ := Matrix.of fun i j => e0 i * star (e0 j) - e1 i * star (e1 j)
  let O2 : Matrix Bool Bool ℂ := Matrix.of fun i j => f0 i * star (f0 j) - f1 i * star (f1 j)
  have hO_props : ∀ (g0 g1 : Bool → ℂ),
      (∑ i : Bool, ‖g0 i‖ ^ 2 = 1) → (∑ i : Bool, ‖g1 i‖ ^ 2 = 1) →
      (∑ i : Bool, star (g0 i) * g1 i = 0) →
      (∀ i j : Bool, g0 i * star (g0 j) + g1 i * star (g1 j) = if i = j then 1 else 0) →
      let A : Matrix Bool Bool ℂ := Matrix.of fun i j => g0 i * star (g0 j) - g1 i * star (g1 j)
      Aᴴ = A ∧ A * A = 1 ∧ A.trace = 0 ∧ A *ᵥ g0 = g0 ∧ A *ᵥ g1 = -g1 := by
    intro g0 g1 hg0 hg1 hgo hgc
    set A : Matrix Bool Bool ℂ := Matrix.of fun i j => g0 i * star (g0 j) - g1 i * star (g1 j)
    change Aᴴ = A ∧ A * A = 1 ∧ A.trace = 0 ∧ A *ᵥ g0 = g0 ∧ A *ᵥ g1 = -g1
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
    · ext i j; simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, star_sub, star_mul', star_star]; ring
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [A, Matrix.of_apply]
      have hexp : ∑ k : Bool, (g0 i * star (g0 k) - g1 i * star (g1 k)) *
          (g0 k * star (g0 j) - g1 k * star (g1 j)) =
          g0 i * star (g0 j) * (∑ k : Bool, star (g0 k) * g0 k) +
          g1 i * star (g1 j) * (∑ k : Bool, star (g1 k) * g1 k) -
          g0 i * star (g1 j) * (∑ k : Bool, star (g0 k) * g1 k) -
          g1 i * star (g0 j) * (∑ k : Bool, star (g1 k) * g0 k) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hg00, hg11, hgo, hg10]
      simpa using hgc i j
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, A, Matrix.of_apply]
      rw [Finset.sum_sub_distrib]
      have h0 : ∑ i : Bool, g0 i * star (g0 i) = 1 := by
        rw [← hg00]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h1 : ∑ i : Bool, g1 i * star (g1 i) = 1 := by
        rw [← hg11]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h0, h1, sub_self]
    · ext i; simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      have hexp : ∑ j : Bool, (g0 i * star (g0 j) - g1 i * star (g1 j)) * g0 j =
          g0 i * (∑ j : Bool, star (g0 j) * g0 j) - g1 i * (∑ j : Bool, star (g1 j) * g0 j) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hg00, hg10]; ring
    · ext i; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, A, Matrix.of_apply]
      have hexp : ∑ j : Bool, (g0 i * star (g0 j) - g1 i * star (g1 j)) * g1 j =
          g0 i * (∑ j : Bool, star (g0 j) * g1 j) - g1 i * (∑ j : Bool, star (g1 j) * g1 j) := by
        simp only [Fintype.sum_bool]; ring
      rw [hexp, hgo, hg11]; ring
  have hO1 := hO_props e0 e1 he0_u he1_u he_orth he_comp
  have hO2 := hO_props f0 f1 hf0_u hf1_u hf_orth hf_comp
  have hb1 := herm_invol_traceless_bloch O1 hO1.1 hO1.2.1 hO1.2.2.1
  have hb2 := herm_invol_traceless_bloch O2 hO2.1 hO2.2.1 hO2.2.2.1
  set n1 : Fin 3 → ℝ := fun j => ((O1 * pauli1 ⟨j.1 + 1, by omega⟩).trace).re / 2
  set n2 : Fin 3 → ℝ := fun k => ((O2 * pauli1 ⟨k.1 + 1, by omega⟩).trace).re / 2
  have hO_kron : ∀ x y : Q2,
      (∑ j : Fin 3, ∑ k : Fin 3,
        ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) x y =
      O1 x.1 y.1 * O2 x.2 y.2 := by
    intro x y
    have h1 := congr_fun (congr_fun hb1.2 x.1) y.1
    have h2 := congr_fun (congr_fun hb2.2 x.2) y.2
    rw [h1, h2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli2, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨n1, n2, hb1.1, hb2.1, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, hO_kron, hO_kron, star_mul']
    have h1 := congr_fun (congr_fun hO1.1 x.1) y.1
    have h2 := congr_fun (congr_fun hO2.1 x.2) y.2
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2]
  · ext x y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp_rw [hO_kron]
    have h1 : ∑ a : Bool, ∑ b : Bool, O1 x.1 a * O2 x.2 b * (O1 a y.1 * O2 b y.2) =
        (∑ a : Bool, O1 x.1 a * O1 a y.1) * (∑ b : Bool, O2 x.2 b * O2 b y.2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    have h1' := congr_fun (congr_fun hO1.2.1 x.1) y.1
    have h2' := congr_fun (congr_fun hO2.2.1 x.2) y.2
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1' h2'
    rw [h1', h2']
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    simp_rw [hO_kron]
    have h1 : ∑ a : Bool, ∑ b : Bool, O1 a a * O2 b b = (O1.trace) * (O2.trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, hO1.2.2.1, zero_mul]
  · ext ⟨i, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [hO_kron]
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
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
          linear_combination hprod
        have hsum_w : ∑ x : Q2, star (w x) * w x = 1 := by
          have := congrArg Complex.ofReal hw
          simpa only [Complex.ofReal_sum, hnorm, Complex.ofReal_one] using this
        rw [← hsum_w]
        have hexp :
            (∑ x : Q2, e0 x.1 * f0 x.2 * star (w x)) * (∑ y : Q2, star (e0 y.1) * star (f0 y.2) * w y) +
            (∑ x : Q2, e1 x.1 * f1 x.2 * star (w x)) * (∑ y : Q2, star (e1 y.1) * star (f1 y.2) * w y) +
            (∑ x : Q2, e0 x.1 * f1 x.2 * star (w x)) * (∑ y : Q2, star (e0 y.1) * star (f1 y.2) * w y) +
            (∑ x : Q2, e1 x.1 * f0 x.2 * star (w x)) * (∑ y : Q2, star (e1 y.1) * star (f0 y.2) * w y) =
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
    have hOw : (∑ x : Q2, star (w x) *
        ((∑ j : Fin 3, ∑ k : Fin 3, ((n1 j * n2 k : ℝ) : ℂ) •
          pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) *ᵥ w) x).re =
        ‖c00‖ ^ 2 + ‖c11‖ ^ 2 - ‖c01‖ ^ 2 - ‖c10‖ ^ 2 := by
      have hC : ∑ x : Q2, star (w x) *
          ((∑ j : Fin 3, ∑ k : Fin 3, ((n1 j * n2 k : ℝ) : ℂ) •
            pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) *ᵥ w) x =
          ((‖c00‖ ^ 2 + ‖c11‖ ^ 2 - ‖c01‖ ^ 2 - ‖c10‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [Complex.ofReal_sub, Complex.ofReal_add, hnorm, c00, c11, c01, c10,
          star_sum, star_mul', star_star, Matrix.mulVec, dotProduct, hO_kron]
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [O1, O2, Matrix.of_apply]; ring
      rw [hC, Complex.ofReal_re]
    have huw : ∑ x : Q2, star (u x) * w x = star α0 * c00 + star α1 * c11 := by
      dsimp only [c00, c11]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hux : u x = α0 * (e0 x.1 * f0 x.2) + α1 * (e1 x.1 * f1 x.2) := by
        rw [hu_expand x.1 x.2, (hw_f x.2).1, (hw_f x.2).2]; ring
      rw [hux]; simp only [star_add, star_mul']; ring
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
    · change w 0 ≠ 0; rw [hw.1]; decide
    · change w 1 ≠ 0; rw [hw.2.1]; decide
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
    · change w 0 ≠ 0; rcases hw.1 with h | h <;> rw [h] <;> decide
    · change w 1 ≠ 0; rcases hw.2.1 with h | h <;> rw [h] <;> decide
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

set_option maxHeartbeats 800000 in
/-- `S_XY` energy dominates `8 * ∑_{a,b∈{1,2,3}} ‖Tr(P₁₂ (σ_a ⊗ σ_b))‖²` for any Hermitian `P`. -/
private lemma energy_XY_ge_8_P12 (P : M4) (hPH : Pᴴ = P) :
    let P12 : M2 := Matrix.of fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
    8 * ∑ a : Fin 3, ∑ b : Fin 3,
      ‖(P12 * pauli2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      pauliEnergy S_XY P := by
  dsimp only
  let P12 : M2 := Matrix.of fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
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
      funext k; fin_cases k
      · exact Fin.ext (by change (w 0).1 - 1 + 1 = (w 0).1; omega)
      · exact Fin.ext (by change (w 1).1 - 1 + 1 = (w 1).1; omega)
      · exact Fin.ext (by change (w 2).1 - 1 + 1 = (w 2).1; omega)
      · exact Fin.ext (by change (w 3).1 - 1 + 1 = (w 3).1; omega)
    · rintro ⟨⟨α, β, a, b⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · fin_cases α <;> simp [mkW]
      · fin_cases β <;> simp [mkW]
      · fin_cases a <;> simp [mkW]
      · fin_cases b <;> simp [mkW]
  have hinj : Function.Injective mkW := by
    rintro ⟨α1, β1, a1, b1⟩ ⟨α2, β2, a2, b2⟩ h
    have h0 : α1.1 + 1 = α2.1 + 1 := congrArg Fin.val (congrFun h 0)
    have h1 : β1.1 + 1 = β2.1 + 1 := congrArg Fin.val (congrFun h 1)
    have h2 : a1.1 + 1 = a2.1 + 1 := congrArg Fin.val (congrFun h 2)
    have h3 : b1.1 + 1 = b2.1 + 1 := congrArg Fin.val (congrFun h 3)
    have hα : α1 = α2 := Fin.ext (by omega)
    have hβ : β1 = β2 := Fin.ext (by omega)
    have ha : a1 = a2 := Fin.ext (by omega)
    have hb : b1 = b2 := Fin.ext (by omega)
    exact Prod.ext hα (Prod.ext hβ (Prod.ext ha hb))
  unfold pauliEnergy
  rw [hS_XY_eq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  -- Swap sums so `(a, b)` are outer and `(α, β)` are inner
  have hswap : ∑ α : Fin 2, ∑ β : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
      ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2,
        ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 := by
    calc ∑ α : Fin 2, ∑ β : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
          ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2
        = ∑ α : Fin 2, ∑ a : Fin 3, ∑ β : Fin 2, ∑ b : Fin 3,
            ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ∑ b : Fin 3,
            ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 := Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ α : Fin 2, ∑ b : Fin 3, ∑ β : Fin 2,
            ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2,
            ‖(pauli4 (mkW (α, β, a, b)) * P).trace‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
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
    dsimp only [T21, T12]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, P12, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hP : star (P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)) =
        P (mkQ4 true false y.1 y.2) (mkQ4 false true x.1 x.2) := by
      have h := congr_fun (congr_fun hPH (mkQ4 true false y.1 y.2)) (mkQ4 false true x.1 x.2)
      simpa [Matrix.conjTranspose_apply] using h
    have hp : star (pauli2 a4 b4 y x) = pauli2 a4 b4 x y := by
      have h := congr_fun (congr_fun (pauli2_herm a4 b4) x) y
      simpa [Matrix.conjTranspose_apply] using h
    rw [hP, hp]
  -- Reindex sum over `Q4` as `(Bool × Bool) × Q2`
  let eQ4 : ((Bool × Bool) × Q2) ≃ Q4 :=
    { toFun := fun ⟨⟨b0, b1⟩, x⟩ => mkQ4 b0 b1 x.1 x.2
      invFun := fun q => ((q 0, q 1), (q 2, q 3))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun q => by ext k; fin_cases k <;> rfl }
  have hsum4C : ∀ f : Q4 → ℂ, ∑ q : Q4, f q =
      (∑ x : Q2, f (mkQ4 false false x.1 x.2)) + (∑ x : Q2, f (mkQ4 false true x.1 x.2)) +
      (∑ x : Q2, f (mkQ4 true false x.1 x.2)) + (∑ x : Q2, f (mkQ4 true true x.1 x.2)) := by
    intro f
    rw [← Equiv.sum_comp eQ4, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [eQ4, Equiv.coe_fn_mk]; ring
  have htr_form : ∀ α β : Fin 2,
      (pauli4 (mkW (α, β, a, b)) * P).trace =
        pauli1 ⟨α.1 + 1, by omega⟩ true false * pauli1 ⟨β.1 + 1, by omega⟩ true false * T03 +
        pauli1 ⟨α.1 + 1, by omega⟩ false true * pauli1 ⟨β.1 + 1, by omega⟩ false true * T30 +
        pauli1 ⟨α.1 + 1, by omega⟩ true false * pauli1 ⟨β.1 + 1, by omega⟩ false true * T12 +
        pauli1 ⟨α.1 + 1, by omega⟩ false true * pauli1 ⟨β.1 + 1, by omega⟩ true false * T21 := by
    intro α β
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hsum4C]
    simp_rw [hsum4C]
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
    simp only [hz, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    dsimp only [T03, T30, T12, T21]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, P12, Matrix.of_apply, Finset.mul_sum]
    have hpull : ∀ (c : ℂ) (b0 b1 c0 c1 : Bool),
        ∑ x : Q2, ∑ y : Q2,
          P (mkQ4 b0 b1 x.1 x.2) (mkQ4 c0 c1 y.1 y.2) * (c * pauli2 a4 b4 y x) =
        ∑ x : Q2, ∑ y : Q2,
          c * (P (mkQ4 b0 b1 x.1 x.2) (mkQ4 c0 c1 y.1 y.2) * pauli2 a4 b4 y x) := by
      intro c b0 b1 c0 c1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpull]; ring
  set c00 : ℂ := (pauli4 (mkW (0, 0, a, b)) * P).trace
  set c11 : ℂ := (pauli4 (mkW (1, 1, a, b)) * P).trace
  set c01 : ℂ := (pauli4 (mkW (0, 1, a, b)) * P).trace
  set c10 : ℂ := (pauli4 (mkW (1, 0, a, b)) * P).trace
  have hc00 : c00 = T03 + T30 + T12 + T21 := by
    dsimp only [c00]; rw [htr_form 0 0]; simp [pauli1]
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

private lemma pauli2_offdiag_sum_le (A : M2) (c : ℝ)
    (hhs : ∑ x : Q2, ∑ y : Q2, ‖A x y‖ ^ 2 ≤ c) :
    ∑ j : Fin 3, ∑ k : Fin 3,
      ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤ 4 * c := by
  let g : Fin 4 → Fin 4 → ℝ := fun j k => ‖(A * pauli2 j k).trace‖ ^ 2
  have hsub : ∑ j : Fin 3, ∑ k : Fin 3, g ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ ≤
      ∑ j : Fin 4, ∑ k : Fin 4, g j k := by
    have hstep : ∀ f : Fin 4 → ℝ, (∀ i, 0 ≤ f i) →
        ∑ j : Fin 3, f ⟨j.1 + 1, by omega⟩ ≤ ∑ j : Fin 4, f j := by
      intro f hf
      have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 1 := rfl
      have h12 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 2 := rfl
      have h23 : (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 3 := rfl
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, h01, h12, h23]
      linarith [hf 0]
    calc ∑ j : Fin 3, ∑ k : Fin 3, g ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
        ≤ ∑ j : Fin 3, ∑ k : Fin 4, g ⟨j.1 + 1, by omega⟩ k :=
          Finset.sum_le_sum fun j _ => hstep (g ⟨j.1 + 1, by omega⟩) (fun _ => sq_nonneg _)
      _ ≤ ∑ j : Fin 4, ∑ k : Fin 4, g j k :=
          hstep (fun j => ∑ k : Fin 4, g j k)
            (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp := pauli2_parseval A
  linarith [hsub, hp, hhs]

private lemma pauli2_parseval_split (A : M2) :
    4 * (∑ x : Q2, ∑ y : Q2, ‖A x y‖ ^ 2) =
      ‖(A * pauli2 0 0).trace‖ ^ 2 +
      (∑ j : Fin 3, ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ 0).trace‖ ^ 2) +
      (∑ k : Fin 3, ‖(A * pauli2 0 ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
  have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 1 := rfl
  have h12 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 2 := rfl
  have h23 : (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 3 := rfl
  rw [← pauli2_parseval A]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, h01, h12, h23]; ring

private lemma pauli2_corr_tri (A B : M2) :
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((A + B) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hpt : ∀ j k : Fin 3,
      ‖((A + B) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
      ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
      2 * (‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ *
           ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖) := by
    intro j k; rw [add_mul, Matrix.trace_add]
    have := norm_add_le (A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace
      (B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace
    nlinarith [norm_nonneg ((A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace +
      (B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace)]
  have hsum : ∑ j : Fin 3, ∑ k : Fin 3,
      ‖((A + B) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      ∑ j : Fin 3, ∑ k : Fin 3,
        (‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
         ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
         2 * (‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ *
              ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcs : ∑ j : Fin 3, ∑ k : Fin 3,
      ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ *
      ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ≤
      Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) *
      Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(B * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    simpa only [Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin 3 × Fin 3 => ‖(A * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
        (fun p : Fin 3 × Fin 3 => ‖(B * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
  rw [add_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

private lemma pauli2_corr_neg (A : M2) :
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((-A) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) =
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(A * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [neg_mul, Matrix.trace_neg, norm_neg])

private lemma residual_bloch_arith {mk δ x1 x2 x3 a1 a2 a3 : ℝ}
    (hmk : 0 ≤ mk) (hδ : 0 ≤ δ)
    (hXb : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ δ ^ 2)
    (hAb : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≤ δ ^ 2) :
    (0 - (x1 - a1)) ^ 2 + (0 - (x2 - a2)) ^ 2 + (mk - (x3 - a3)) ^ 2 ≤ (mk + 2 * δ) ^ 2 := by
  have hxa : (x1 - a1) ^ 2 + (x2 - a2) ^ 2 + (x3 - a3) ^ 2 ≤ (2 * δ) ^ 2 := by
    nlinarith [sq_nonneg (x1 + a1), sq_nonneg (x2 + a2), sq_nonneg (x3 + a3)]
  have h3_le : -(x3 - a3) ≤ 2 * δ := by
    nlinarith [sq_nonneg (x1 - a1), sq_nonneg (x2 - a2), hxa, hδ]
  nlinarith

set_option maxHeartbeats 800000 in
private lemma residual_site23_bloch_le (P Q R : M4)
    (hQH : Qᴴ = Q) (hQ2 : Q * Q = Q) (hQtr : Q.trace = 4)
    (hRH : Rᴴ = R) (hQ_def : Q = P - R)
    (hQP0_tr : (Q * cornerP0).trace = (P * cornerP0).trace)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (k : Fin 4) (hk : k = 2 ∨ k = 3)
    (hmk_nn : 0 ≤ ((P * pauliSiteN 4 k 3).trace).re) :
    ∑ j : Fin 3, ‖(R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace‖ ^ 2 ≤
      (((P * pauliSiteN 4 k 3).trace).re + 2 * (4 - ((P * cornerP0).trace).re)) ^ 2 := by
  have hc0 := cornerP0_properties
  set δ : ℝ := 4 - ((P * cornerP0).trace).re
  set mk : ℝ := ((P * pauliSiteN 4 k 3).trace).re
  let GA : M4 := (1 - Q) * cornerP0
  let GX : M4 := Q * (1 - cornerP0)
  have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQ2]; abel
  have h1mQH : (1 - Q)ᴴ = 1 - Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
  have hP0_tr0 : ∀ j : Fin 3, (cornerP0 * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace = 0 := by
    intro j; fin_cases j
    · exact (hc0.2.2.2.2.2.1 k).1
    · exact (hc0.2.2.2.2.2.1 k).2
    · have hre : ((cornerP0 * pauliSiteN 4 k 3).trace).re = 0 := by
        rcases hk with rfl | rfl
        · exact hc0.2.2.2.2.2.2.2.2.1
        · exact hc0.2.2.2.2.2.2.2.2.2.1
      have him : ((cornerP0 * pauliSiteN 4 k 3).trace).im = 0 := by
        have hH : (cornerP0 * pauliSiteN 4 k 3).trace = star ((cornerP0 * pauliSiteN 4 k 3).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm,
            hc0.1, Matrix.trace_mul_comm]
        have := congrArg Complex.im hH; simp at this; linarith
      exact Complex.ext hre him
  have hQ_sub : ∀ j : Fin 3,
      ((R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).re =
      ((P * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).re -
      (((GXᴴ * GX * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).re -
       ((GAᴴ * GA * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).re) := by
    intro j
    have hC : ((Q - cornerP0) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace =
        (GXᴴ * GX * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace -
        (GAᴴ * GA * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by
      have hGXX : GXᴴ * GX = (1 - cornerP0) * Q * (1 - cornerP0) := by
        dsimp only [GX]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          hc0.1, hQH, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2, ← Matrix.mul_assoc]
      have hGAA : GAᴴ * GA = cornerP0 * (1 - Q) * cornerP0 := by
        dsimp only [GA]
        rw [Matrix.conjTranspose_mul, hc0.1, h1mQH, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q),
          h1mQ2, ← Matrix.mul_assoc]
      have hcomm : cornerP0 * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ =
          pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ * cornerP0 := by
        ext x y; simp only [Matrix.mul_apply, cornerP0, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
        · by_cases hx : x 0 = false ∧ x 1 = false <;> by_cases hy : y 0 = false ∧ y 1 = false
          · simp [hx, hy]
          · have hz : pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ x y = 0 := by
              have hne01 : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
                by_contra hall; push Not at hall; exact hy ⟨hall.1 ▸ hx.1, hall.2 ▸ hx.2⟩
              rcases hne01 with h0 | h1
              · refine pauli4_zero_of_site _ x y 0 ?_
                have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
                simp only [Function.update_of_ne h0k]
                exact pauli1_eq_zero_of_ne_iz 0 (x 0) (y 0) h0 (Or.inl rfl)
              · refine pauli4_zero_of_site _ x y 1 ?_
                have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
                simp only [Function.update_of_ne h1k]
                exact pauli1_eq_zero_of_ne_iz 0 (x 1) (y 1) h1 (Or.inl rfl)
            simp [hx, hy, hz]
          · have hz : pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ x y = 0 := by
              have hne01 : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
                by_contra hall; push Not at hall; exact hx ⟨hall.1.symm ▸ hy.1, hall.2.symm ▸ hy.2⟩
              rcases hne01 with h0 | h1
              · refine pauli4_zero_of_site _ x y 0 ?_
                have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
                simp only [Function.update_of_ne h0k]
                exact pauli1_eq_zero_of_ne_iz 0 (x 0) (y 0) h0 (Or.inl rfl)
              · refine pauli4_zero_of_site _ x y 1 ?_
                have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
                simp only [Function.update_of_ne h1k]
                exact pauli1_eq_zero_of_ne_iz 0 (x 1) (y 1) h1 (Or.inl rfl)
            simp [hx, hy, hz]
          · simp [hx, hy]
        · intro z _ hz; simp [hz]
        · intro hy; exact absurd (Finset.mem_univ y) hy
        · intro z _ hz; simp [Ne.symm hz]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hGXX, hGAA]
      have h1 : ((1 - cornerP0) * Q * (1 - cornerP0) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace =
          ((1 - cornerP0) * Q * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by
        have h1c : (1 - cornerP0) * (1 - cornerP0) = 1 - cornerP0 := by
          rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hc0.2.1]; abel
        have hcomm1 : (1 - cornerP0) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ =
            pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ * (1 - cornerP0) := by
          rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
        calc ((1 - cornerP0) * Q * (1 - cornerP0) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace
            = ((1 - cornerP0) * Q * (pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ * (1 - cornerP0))).trace := by
                rw [Matrix.mul_assoc ((1 - cornerP0) * Q), hcomm1]
          _ = ((1 - cornerP0) * (1 - cornerP0) * Q * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (1 - cornerP0)]; simp [Matrix.mul_assoc]
          _ = ((1 - cornerP0) * Q * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by rw [h1c]
      have h2 : (cornerP0 * (1 - Q) * cornerP0 * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace =
          (cornerP0 * (1 - Q) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by
        calc (cornerP0 * (1 - Q) * cornerP0 * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace
            = (cornerP0 * (1 - Q) * (pauliSiteN 4 k ⟨j.1 + 1, by omega⟩ * cornerP0)).trace := by
                rw [Matrix.mul_assoc (cornerP0 * (1 - Q)), hcomm]
          _ = (cornerP0 * cornerP0 * (1 - Q) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ cornerP0]; simp [Matrix.mul_assoc]
          _ = (cornerP0 * (1 - Q) * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace := by rw [hc0.2.1]
      rw [h1, h2, ← Matrix.trace_sub, ← sub_mul]
      have hmat : Q - cornerP0 = (1 - cornerP0) * Q - cornerP0 * (1 - Q) := by
        rw [sub_mul, one_mul, mul_sub, mul_one]; abel
      rw [hmat]
    have hR_eq : R = (P - cornerP0) - (Q - cornerP0) := by rw [hQ_def]; abel
    rw [hR_eq, sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub, hP0_tr0 j, sub_zero, hC,
      Complex.sub_re, Complex.sub_re]
  have hX_tr : ((GXᴴ * GX).trace).re = δ := by
    have hGXX : GXᴴ * GX = (1 - cornerP0) * Q * (1 - cornerP0) := by
      dsimp only [GX]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hc0.1, hQH, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2, ← Matrix.mul_assoc]
    have h1c : (1 - cornerP0) * (1 - cornerP0) = 1 - cornerP0 := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hc0.2.1]; abel
    rw [hGXX, Matrix.trace_mul_comm _ (1 - cornerP0), ← Matrix.mul_assoc, h1c, sub_mul, one_mul,
      Matrix.trace_sub, hQtr, Matrix.trace_mul_comm cornerP0 Q, hQP0_tr, Complex.sub_re]
    dsimp only [δ]; norm_num
  have hA_tr : ((GAᴴ * GA).trace).re = δ := by
    have hGAA : GAᴴ * GA = cornerP0 * (1 - Q) * cornerP0 := by
      dsimp only [GA]
      rw [Matrix.conjTranspose_mul, hc0.1, h1mQH, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q),
        h1mQ2, ← Matrix.mul_assoc]
    rw [hGAA, Matrix.trace_mul_comm _ cornerP0, ← Matrix.mul_assoc, hc0.2.1, mul_sub, mul_one,
      Matrix.trace_sub, hc0.2.2.1, Matrix.trace_mul_comm cornerP0 Q, hQP0_tr, Complex.sub_re]
    dsimp only [δ]; norm_num
  have hXb := psd_bloch_norm_le_trace GX k; rw [hX_tr] at hXb
  have hAb := psd_bloch_norm_le_trace GA k; rw [hA_tr] at hAb
  have hre_sq : ∀ j : Fin 3,
      ‖(R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace‖ ^ 2 =
      (((R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).re) ^ 2 := by
    intro j
    have hH : (R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace =
        star ((R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm,
        hRH, Matrix.trace_mul_comm]
    have him : ((R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace).im = 0 := by
      have := congrArg Complex.im hH; simp at this; linarith
    rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
  rw [Fin.sum_univ_three]
  simp_rw [hre_sq, hQ_sub]
  change (((P * pauliSiteN 4 k 1).trace).re - _) ^ 2 +
      (((P * pauliSiteN 4 k 2).trace).re - _) ^ 2 +
      (((P * pauliSiteN 4 k 3).trace).re - _) ^ 2 ≤ (mk + 2 * δ) ^ 2
  rw [(halign k).1, (halign k).2, Complex.zero_re]
  have hδ_nn : 0 ≤ δ := by
    rw [← hX_tr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  exact residual_bloch_arith hmk_nn hδ_nn hXb hAb

private lemma purity_max_ab_le {a b d δ E : ℝ}
    (hδ_nn : 0 ≤ δ) (hE_imb : E ^ 2 + (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2) :
    (max 0 (d / 2 - δ)) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : d / 2 - δ ≤ |a - b| := by
    have : (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg E, hE_imb]
    nlinarith [hδ_nn]
  have h2 : max 0 (d / 2 - δ) ≤ |a - b| := max_le (abs_nonneg _) h1
  have h3 : (max 0 (d / 2 - δ)) ^ 2 ≤ |a - b| ^ 2 := by
    nlinarith [le_max_left (0 : ℝ) (d / 2 - δ), h2]
  simpa [sq_abs] using h3

private lemma purity_4pur_eq {a b p : ℝ} (habp : a + b + p = 1) :
    4 * (a ^ 2 + b ^ 2 + p ^ 2) - 1 = 1 - 4 * p + 6 * p ^ 2 + 2 * (a - b) ^ 2 := by
  have : a + b = 1 - p := by linarith
  nlinarith

private lemma purity_step_arith {Pur C2 S2 S3 a b p δ d m2 m3 : ℝ}
    (hsplit : 4 * Pur = 1 + S2 + S3 + C2)
    (hpur_lb : a ^ 2 + b ^ 2 + p ^ 2 ≤ Pur)
    (h2b : S2 ≤ (m2 + 2 * δ) ^ 2)
    (h3b : S3 ≤ (m3 + 2 * δ) ^ 2)
    (hmax_ab : (max 0 (d / 2 - δ)) ^ 2 ≤ (a - b) ^ 2)
    (h4pur : 4 * (a ^ 2 + b ^ 2 + p ^ 2) - 1 = 1 - 4 * p + 6 * p ^ 2 + 2 * (a - b) ^ 2) :
    1 - 4 * p + 6 * p ^ 2 + 2 * (max 0 (d / 2 - δ)) ^ 2 - (m2 + 2 * δ) ^ 2 - (m3 + 2 * δ) ^ 2 ≤ C2 := by
  linarith

private lemma chain5_le {x a b c d e f y1 y2 y3 y4 : ℝ}
    (t1 : x ≤ y1 + f) (t2 : y1 ≤ y2 + e) (t3 : y2 ≤ y3 + d)
    (t4 : y3 ≤ y4 + c) (t5 : y4 ≤ a + b) :
    x ≤ a + b + c + d + e + f := by
  linarith

private lemma purity_final_arith {L R z s3u s0 s1 s2 s3 p δ q11 q22 q33 h : ℝ}
    (hC2 : L ≤ R)
    (htri : R ≤ z + 2 * s3u + s0 + s1 + s2 + s3)
    (hb3u : s3u ≤ Real.sqrt 3 * p)
    (hb0 : s0 ≤ Real.sqrt 3 * δ)
    (hb1 : s1 ≤ Real.sqrt 3 * q11)
    (hb2 : s2 ≤ Real.sqrt 3 * q22)
    (hb3 : s3 ≤ Real.sqrt 3 * q33)
    (hq : q11 + q22 + q33 = δ)
    (h23h : 2 * Real.sqrt 3 * (p + δ) ≤ 2 * Real.sqrt 3 * h) :
    L - 2 * Real.sqrt 3 * h ≤ z := by
  have hq' : 2 * (Real.sqrt 3 * p) + Real.sqrt 3 * δ +
      (Real.sqrt 3 * q11 + Real.sqrt 3 * q22 + Real.sqrt 3 * q33) =
      2 * Real.sqrt 3 * (p + δ) := by
    calc 2 * (Real.sqrt 3 * p) + Real.sqrt 3 * δ +
          (Real.sqrt 3 * q11 + Real.sqrt 3 * q22 + Real.sqrt 3 * q33)
        = 2 * (Real.sqrt 3 * p) + Real.sqrt 3 * δ + Real.sqrt 3 * (q11 + q22 + q33) := by ring
      _ = 2 * (Real.sqrt 3 * p) + Real.sqrt 3 * δ + Real.sqrt 3 * δ := by rw [hq]
      _ = 2 * Real.sqrt 3 * (p + δ) := by ring
  linarith

set_option maxHeartbeats 8000000 in
/-- **Theorem 1 (Orthogonal two-body sectors and shared Pauli-axis operator bounds)**:
For any four-qubit rank-five locally `Z`-aligned Hermitian orthogonal projector `P : M4`
with `m 0 ≥ m 1`, `m 2 ≥ 0`, `m 3 ≥ 0`, there exist `z, w, δ, p, a, b, E, s : ℝ` realizing all
Section 1, Section 2, and Section 4 bounds simultaneously. -/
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
  let eQ4 : ((Bool × Bool) × Q2) ≃ Q4 :=
    { toFun := fun ⟨⟨b0, b1⟩, x⟩ => mkQ4 b0 b1 x.1 x.2
      invFun := fun q => ((q 0, q 1), (q 2, q 3))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun q => by ext k; fin_cases k <;> rfl }
  have hsum4 : ∀ f : Q4 → ℝ, ∑ q : Q4, f q =
      (∑ x : Q2, f (mkQ4 false false x.1 x.2)) + (∑ x : Q2, f (mkQ4 false true x.1 x.2)) +
      (∑ x : Q2, f (mkQ4 true false x.1 x.2)) + (∑ x : Q2, f (mkQ4 true true x.1 x.2)) := by
    intro f
    rw [← Equiv.sum_comp eQ4, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [eQ4, Equiv.coe_fn_mk]; ring
  have hq00_eq : q00 = 4 - δ := by
    have htr : ((Q * cornerP0).trace).re = q00 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerP0, Complex.re_sum]
      rw [hsum4]
      have hterm00 : ∀ x : Q2,
          ∑ y : Q4, (Q (mkQ4 false false x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = false ∧ z 1 = false then (1 : ℂ) else 0)
              y (mkQ4 false false x.1 x.2)).re =
          (Q (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re := fun x => by
        rw [Finset.sum_eq_single (mkQ4 false false x.1 x.2)]
        · simp [Matrix.diagonal_apply_eq, mkQ4]
        · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, mul_zero, Complex.zero_re]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hterm_zero : ∀ b0 b1 : Bool, ¬(b0 = false ∧ b1 = false) → ∀ x : Q2,
          ∑ y : Q4, (Q (mkQ4 b0 b1 x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = false ∧ z 1 = false then (1 : ℂ) else 0)
              y (mkQ4 b0 b1 x.1 x.2)).re = 0 := fun b0 b1 hne x => by
        rw [Finset.sum_eq_single (mkQ4 b0 b1 x.1 x.2)]
        · rw [Matrix.diagonal_apply_eq]; simp [mkQ4, hne]
        · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, mul_zero, Complex.zero_re]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [Finset.sum_congr rfl fun x _ => hterm00 x,
          Finset.sum_congr rfl fun x _ => hterm_zero false true (by decide) x,
          Finset.sum_congr rfl fun x _ => hterm_zero true false (by decide) x,
          Finset.sum_congr rfl fun x _ => hterm_zero true true (by decide) x,
          Finset.sum_const_zero, add_zero, add_zero, add_zero]
    dsimp only [δ]; rw [← hQP0_tr, htr]; ring
  have hq_sum : q00 + q11 + q22 + q33 = 4 := by
    have h4 : (Q.trace).re = 4 := by rw [hQtr]; rfl
    rw [Matrix.trace, Complex.re_sum, hsum4] at h4
    dsimp only [q00, q11, q22, q33, Matrix.diag_apply] at h4 ⊢; linarith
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
    rw [hsum4] at h1
    have h0 : ∑ x : Q2, ‖v (mkQ4 false false x.1 x.2)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hv_core (mkQ4 false false x.1 x.2) (by simp [isCore, mkQ4]), norm_zero, zero_pow (by norm_num)]
    dsimp only [a, b, p, u1, u2, u3]; linarith
  have hpm_decomp : pm = q33 + p := by
    have htr : pm = ∑ x : Q2, (P (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2)).re := by
      simp only [pm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerPmm, Complex.re_sum]
      rw [hsum4]
      have hterm11 : ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 true true x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = true ∧ z 1 = true then (1 : ℂ) else 0)
              y (mkQ4 true true x.1 x.2)).re =
          (P (mkQ4 true true x.1 x.2) (mkQ4 true true x.1 x.2)).re := fun x => by
        rw [Finset.sum_eq_single (mkQ4 true true x.1 x.2)]
        · simp [Matrix.diagonal_apply_eq, mkQ4]
        · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, mul_zero, Complex.zero_re]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hterm_zero : ∀ b0 b1 : Bool, ¬(b0 = true ∧ b1 = true) → ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 b0 b1 x.1 x.2) y *
            Matrix.diagonal (fun z : Q4 => if z 0 = true ∧ z 1 = true then (1 : ℂ) else 0)
              y (mkQ4 b0 b1 x.1 x.2)).re = 0 := fun b0 b1 hne x => by
        rw [Finset.sum_eq_single (mkQ4 b0 b1 x.1 x.2)]
        · rw [Matrix.diagonal_apply_eq]; simp [mkQ4, hne]
        · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, mul_zero, Complex.zero_re]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [Finset.sum_congr rfl fun x _ => hterm_zero false false (by decide) x,
          Finset.sum_congr rfl fun x _ => hterm_zero false true (by decide) x,
          Finset.sum_congr rfl fun x _ => hterm_zero true false (by decide) x,
          Finset.sum_congr rfl fun x _ => hterm11 x,
          Finset.sum_const_zero, zero_add, zero_add, zero_add]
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
      rw [hsum4]
      have hterm00 : ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 false false x.1 x.2) y *
            (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 false false x.1 x.2)).re = 0 := fun x => by
        rw [Finset.sum_eq_single (mkQ4 false false x.1 x.2)]
        · rw [Z0_sub_Z1_apply]; simp [isBlk01, isBlk10, mkQ4]
        · intro y _ hy
          have h0 : (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 false false x.1 x.2) = 0 := by
            rw [Z0_sub_Z1_apply]; simp [hy]
          rw [h0, mul_zero]; rfl
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hterm01 : ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 false true x.1 x.2) y *
            (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 false true x.1 x.2)).re =
          2 * (P (mkQ4 false true x.1 x.2) (mkQ4 false true x.1 x.2)).re := fun x => by
        rw [Finset.sum_eq_single (mkQ4 false true x.1 x.2)]
        · rw [Z0_sub_Z1_apply]; simp [isBlk01, mkQ4, Complex.mul_re]; ring
        · intro y _ hy
          have h0 : (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 false true x.1 x.2) = 0 := by
            rw [Z0_sub_Z1_apply]; simp [hy]
          rw [h0, mul_zero]; rfl
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hterm10 : ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 true false x.1 x.2) y *
            (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 true false x.1 x.2)).re =
          -(2 * (P (mkQ4 true false x.1 x.2) (mkQ4 true false x.1 x.2)).re) := fun x => by
        rw [Finset.sum_eq_single (mkQ4 true false x.1 x.2)]
        · rw [Z0_sub_Z1_apply]; simp [isBlk01, isBlk10, mkQ4, Complex.mul_re]; ring
        · intro y _ hy
          have h0 : (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 true false x.1 x.2) = 0 := by
            rw [Z0_sub_Z1_apply]; simp [hy]
          rw [h0, mul_zero]; rfl
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have hterm11 : ∀ x : Q2,
          ∑ y : Q4, (P (mkQ4 true true x.1 x.2) y *
            (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 true true x.1 x.2)).re = 0 := fun x => by
        rw [Finset.sum_eq_single (mkQ4 true true x.1 x.2)]
        · rw [Z0_sub_Z1_apply]; simp [isBlk01, isBlk10, mkQ4]
        · intro y _ hy
          have h0 : (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y (mkQ4 true true x.1 x.2) = 0 := by
            rw [Z0_sub_Z1_apply]; simp [hy]
          rw [h0, mul_zero]; rfl
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [Finset.sum_congr rfl fun x _ => hterm00 x,
          Finset.sum_congr rfl fun x _ => hterm01 x,
          Finset.sum_congr rfl fun x _ => hterm10 x,
          Finset.sum_congr rfl fun x _ => hterm11 x,
          Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      ring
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
        have hsq : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
        linear_combination -hsq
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
            le_antisymm (by rw [← ha0]; exact Finset.single_le_sum (f := fun y => ‖u1 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        simp [hu1z]
      · have hu2z : ∀ x : Q2, u2 x = 0 := fun x => by
          have h0 : ‖u2 x‖ ^ 2 = 0 :=
            le_antisymm (by rw [← hb0]; exact Finset.single_le_sum (f := fun y => ‖u2 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        simp [hu2z]
    · exact (mul_div_cancel₀ _ hab0).symm
  -- Submatrices `P12, Q12, R12 : M2`
  let P12 : M2 := fun x y => P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
  let Q12 : M2 := fun x y => Q (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2)
  let R12 : M2 := Matrix.of fun x y => u1 x * star (u2 y)
  have hP12_eq : P12 = Q12 + R12 := by
    ext x y
    change P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2) =
      (P (mkQ4 false true x.1 x.2) (mkQ4 true false y.1 y.2) -
        v (mkQ4 false true x.1 x.2) * star (v (mkQ4 true false y.1 y.2))) +
      v (mkQ4 false true x.1 x.2) * star (v (mkQ4 true false y.1 y.2))
    ring
  have hW_P12 : 2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
      ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤ w / Real.sqrt 2 := by
    have h8 := energy_XY_ge_8_P12 P hPH
    change 8 * ∑ j : Fin 3, ∑ k : Fin 3,
        ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
        pauliEnergy S_XY P at h8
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
        rw [← sq, ← sq] at hsq
        exact le_trans hsq h2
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
      have hle := pauli2_offdiag_sum_le Q12 (q11 * q22) hQ12_hs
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
        have hsum : ∑ j : Fin 3, ∑ k : Fin 3,
            ‖(R12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 ≤
            ∑ j : Fin 3, ∑ k : Fin 3,
              (‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
               ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 +
               2 * (‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ *
                    ‖(Q12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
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
            exists_product_pauli_test (fun x => if x = (false, false) then 1 else 0) (by simp [Fintype.sum_prod_type])
          have hu1z : ∀ x : Q2, u1 x = 0 := fun x =>
            norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
              (by rw [← ha0]; exact Finset.single_le_sum (f := fun y => ‖u1 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
              (sq_nonneg _)))
          have hu2z : ∀ x : Q2, u2 x = 0 := fun x =>
            norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
              (by rw [← hb0]; exact Finset.single_le_sum (f := fun y => ‖u2 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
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
            simp only [Matrix.mulVec, dotProduct, u1h] at h1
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
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          have h2_lb : b * (2 * s - 1) ≤ (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x).re := by
            by_cases hb0 : b = 0
            · have hu2z : ∀ x : Q2, u2 x = 0 := fun x =>
                norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
                  (by rw [← hb0]; exact Finset.single_le_sum (f := fun y => ‖u2 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
                  (sq_nonneg _)))
              simp [hb0, hu2z]
            · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
              let u2h : Q2 → ℂ := fun x => ((1 / Real.sqrt b : ℝ) : ℂ) * u2 x
              have hu2h_u : ∑ x : Q2, ‖u2h x‖ ^ 2 = 1 := by
                simp only [u2h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                  ← Finset.mul_sum]
                rw [div_pow, one_pow, Real.sq_sqrt hb_nn, one_div_mul_cancel (ne_of_gt hb_pos)]
              have hlb := hOw_lb u2h hu2h_u
              have hinner_s : ‖∑ x : Q2, star (u1h x) * u2h x‖ ^ 2 = s := by
                have h1 : ∑ x : Q2, star (u1h x) * u2h x =
                    ((1 / (Real.sqrt a * Real.sqrt b) : ℝ) : ℂ) *
                    star (∑ x : Q2, star (u2 x) * u1 x) := by
                  simp only [u1h, u2h, star_sum, star_mul', Complex.star_def,
                    Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => by push_cast; ring
                rw [h1, norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                  div_pow, one_pow, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hu12_eq]
                field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
              have hquad_b : (∑ x : Q2, star (u2h x) * (O *ᵥ u2h) x).re =
                  (1 / b) * (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x).re := by
                have h1 : ∑ x : Q2, star (u2h x) * (O *ᵥ u2h) x =
                    ((1 / b : ℝ) : ℂ) * ∑ x : Q2, star (u2 x) * (O *ᵥ u2) x := by
                  simp only [u2h, Matrix.mulVec, dotProduct, star_mul', Complex.star_def,
                    Complex.conj_ofReal, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  refine Finset.sum_congr rfl fun y _ => ?_
                  have hsqb : ((1 / Real.sqrt b : ℝ) : ℂ) * ((1 / Real.sqrt b : ℝ) : ℂ) =
                      ((1 / b : ℝ) : ℂ) := by
                    rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt hb_nn]
                  linear_combination ((starRingEnd ℂ) (u2 x) * O x y * u2 y) * hsqb
                rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [hinner_s, hquad_b] at hlb
              have := mul_le_mul_of_nonneg_left hlb hb_nn
              rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hb_pos), one_mul] at this
          have hR12O : ‖(R12 * O).trace‖ = Real.sqrt (a * b) * Real.sqrt s := by
            have htr : (R12 * O).trace = ∑ x : Q2, star (u2 x) * u1 x := by
              have hOtu : ∀ y : Q2, ∑ x : Q2, O y x * u1 x = u1 y := fun y => congrFun hOu1 y
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, R12, Matrix.of_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              have h1 : ∑ x : Q2, u1 x * star (u2 y) * O y x =
                  star (u2 y) * ∑ x : Q2, O y x * u1 x := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
              rw [h1, hOtu y]
            rw [htr, ← Real.sqrt_sq (norm_nonneg _), hu12_eq, Real.sqrt_mul (mul_nonneg ha_nn hb_nn)]
          refine ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, ?_, le_of_eq hR12O.symm⟩
          rw [h1_val, abs_of_nonneg (by linarith)]
          nlinarith [habp, h2_lb]
      · have hdom' : a < b := lt_of_not_ge hdom
        have hb_pos : 0 < b := by linarith
        let u2h : Q2 → ℂ := fun x => ((1 / Real.sqrt b : ℝ) : ℂ) * u2 x
        have hu2h_u : ∑ x : Q2, ‖u2h x‖ ^ 2 = 1 := by
          simp only [u2h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            ← Finset.mul_sum]
          rw [div_pow, one_pow, Real.sq_sqrt hb_nn, one_div_mul_cancel (ne_of_gt hb_pos)]
        obtain ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, hOu2h, hOw_lb⟩ :=
          exists_product_pauli_test u2h hu2h_u
        let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
          ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
        have hOu2 : O *ᵥ u2 = u2 := by
          ext x
          have h1 := congrFun hOu2h x
          simp only [Matrix.mulVec, dotProduct, u2h] at h1
          have h2 : ∑ y : Q2, O x y * (((1 / Real.sqrt b : ℝ) : ℂ) * u2 y) =
              ((1 / Real.sqrt b : ℝ) : ℂ) * (O *ᵥ u2) x := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [h2] at h1
          have hne : ((1 / Real.sqrt b : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hb_pos)))
          exact mul_left_cancel₀ hne h1
        have h2_val : (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x).re = b := by
          rw [hOu2, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have h1_lb : a * (2 * s - 1) ≤ (∑ x : Q2, star (u1 x) * (O *ᵥ u1) x).re := by
          by_cases ha0 : a = 0
          · have hu1z : ∀ x : Q2, u1 x = 0 := fun x =>
              norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
                (by rw [← ha0]; exact Finset.single_le_sum (f := fun y => ‖u1 y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
                (sq_nonneg _)))
            simp [ha0, hu1z]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
            let u1h : Q2 → ℂ := fun x => ((1 / Real.sqrt a : ℝ) : ℂ) * u1 x
            have hu1h_u : ∑ x : Q2, ‖u1h x‖ ^ 2 = 1 := by
              simp only [u1h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                ← Finset.mul_sum]
              rw [div_pow, one_pow, Real.sq_sqrt ha_nn, one_div_mul_cancel (ne_of_gt ha_pos)]
            have hlb := hOw_lb u1h hu1h_u
            have hinner_s : ‖∑ x : Q2, star (u2h x) * u1h x‖ ^ 2 = s := by
              have h1 : ∑ x : Q2, star (u2h x) * u1h x =
                  ((1 / (Real.sqrt a * Real.sqrt b) : ℝ) : ℂ) *
                  (∑ x : Q2, star (u2 x) * u1 x) := by
                simp only [u1h, u2h, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by push_cast; ring
              rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                div_pow, one_pow, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hu12_eq]
              field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
            have hquad_a : (∑ x : Q2, star (u1h x) * (O *ᵥ u1h) x).re =
                (1 / a) * (∑ x : Q2, star (u1 x) * (O *ᵥ u1) x).re := by
              have h1 : ∑ x : Q2, star (u1h x) * (O *ᵥ u1h) x =
                  ((1 / a : ℝ) : ℂ) * ∑ x : Q2, star (u1 x) * (O *ᵥ u1) x := by
                simp only [u1h, Matrix.mulVec, dotProduct, star_mul', Complex.star_def,
                  Complex.conj_ofReal, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                refine Finset.sum_congr rfl fun y _ => ?_
                have hsqa : ((1 / Real.sqrt a : ℝ) : ℂ) * ((1 / Real.sqrt a : ℝ) : ℂ) =
                    ((1 / a : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt ha_nn]
                linear_combination ((starRingEnd ℂ) (u1 x) * O x y * u1 y) * hsqa
              rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [hinner_s, hquad_a] at hlb
            have := mul_le_mul_of_nonneg_left hlb ha_nn
            rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt ha_pos), one_mul] at this
        have hR12O : ‖(R12 * O).trace‖ = Real.sqrt (a * b) * Real.sqrt s := by
          have htr : (R12 * O).trace = ∑ x : Q2, star (u2 x) * u1 x := by
            have hOtu2 : ∀ x : Q2, ∑ y : Q2, star (u2 y) * O y x = star (u2 x) := fun x => by
              have h := congrArg star (congrFun hOu2 x)
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul'] at h
              refine Eq.trans ?_ h
              refine Finset.sum_congr rfl fun y _ => ?_
              have hOxy := congr_fun (congr_fun hOH y) x
              rw [Matrix.conjTranspose_apply] at hOxy
              rw [hOxy]; ring
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, R12, Matrix.of_apply]
            refine Finset.sum_congr rfl fun x _ => ?_
            have h1 : ∑ y : Q2, u1 x * star (u2 y) * O y x =
                u1 x * ∑ y : Q2, star (u2 y) * O y x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            rw [h1, hOtu2 x]; ring
          rw [htr, ← Real.sqrt_sq (norm_nonneg _), hu12_eq, Real.sqrt_mul (mul_nonneg ha_nn hb_nn)]
        refine ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, ?_, le_of_eq hR12O.symm⟩
        rw [h2_val, abs_of_neg (by linarith)]
        nlinarith [habp, h1_lb]
    obtain ⟨n1, n2, hn1, hn2, hOH, hO2, hOtr, hR_dom, hR12_O⟩ := hex_dom
    let O : M2 := ∑ j : Fin 3, ∑ k : Fin 3,
      ((n1 j * n2 k : ℝ) : ℂ) • pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
    have hn12 : ∑ j : Fin 3, ∑ k : Fin 3, (n1 j * n2 k) ^ 2 = 1 := by
      simp_rw [mul_pow, ← Finset.mul_sum, hn2, mul_one, hn1]
    -- Helper: for any `G : Matrix Q4 Q2 ℂ`, `‖((Gᴴ * G) * O).trace‖ ≤ ((Gᴴ * G).trace).re`
    -- and for `G1, G2 : Matrix Q4 Q2 ℂ`, `‖(G1ᴴ * G2 * O).trace‖ ≤ √(Tr(G1ᴴ G1)) * √(Tr(G2ᴴ G2))`
    have hGO_cs : ∀ (M : M2), Mᴴ = M → M * M = 1 → ∀ (G1 G2 : Matrix Q4 Q2 ℂ),
        ‖(G1ᴴ * G2 * M).trace‖ ≤
          Real.sqrt (((G1ᴴ * G1).trace).re) * Real.sqrt (((G2ᴴ * G2).trace).re) := by
      intro M hMH hM2 G1 G2
      have htr : (G1ᴴ * G2 * M).trace = ∑ z : Q4, ∑ x : Q2, star (G1 z x) * (G2 * M) z x := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum]
        trans ∑ x : Q2, ∑ z : Q4, ∑ y : Q2, star (G1 z x) * (G2 z y * M y x)
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.sum_comm]
      have h1 : ‖(G1ᴴ * G2 * M).trace‖ ≤
          ∑ p : Q4 × Q2, ‖G1 p.1 p.2‖ * ‖(G2 * M) p.1 p.2‖ := by
        rw [htr, Fintype.sum_prod_type]
        calc ‖∑ z : Q4, ∑ x : Q2, star (G1 z x) * (G2 * M) z x‖
            ≤ ∑ z : Q4, ‖∑ x : Q2, star (G1 z x) * (G2 * M) z x‖ := norm_sum_le _ _
          _ ≤ ∑ z : Q4, ∑ x : Q2, ‖star (G1 z x) * (G2 * M) z x‖ :=
              Finset.sum_le_sum fun z _ => norm_sum_le _ _
          _ = ∑ z : Q4, ∑ x : Q2, ‖G1 z x‖ * ‖(G2 * M) z x‖ :=
              Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by
                rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Q4 × Q2 => ‖G1 p.1 p.2‖) (fun p : Q4 × Q2 => ‖(G2 * M) p.1 p.2‖)
      have hG1_tr : ∑ p : Q4 × Q2, ‖G1 p.1 p.2‖ ^ 2 = ((G1ᴴ * G1).trace).re := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hG2O_tr : ∑ p : Q4 × Q2, ‖(G2 * M) p.1 p.2‖ ^ 2 = ((G2ᴴ * G2).trace).re := by
        have htr2 : ((G2 * M)ᴴ * (G2 * M)).trace = (G2ᴴ * G2).trace := by
          rw [Matrix.conjTranspose_mul, hMH, Matrix.mul_assoc,
            Matrix.trace_mul_comm M, ← Matrix.mul_assoc, Matrix.mul_assoc (G2ᴴ * G2), hM2,
            Matrix.mul_one]
        rw [← htr2, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hG1_tr, hG2O_tr] at h2
      have htr1_nn : 0 ≤ ((G1ᴴ * G1).trace).re := by
        rw [← hG1_tr]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have htr2_nn : 0 ≤ ((G2ᴴ * G2).trace).re := by
        rw [← hG2O_tr]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sqrt_mul htr1_nn]
      exact Real.le_sqrt_of_sq_le (le_trans (by simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h1) h2)
    -- Construct the 4 column-blocks of `Q` and `1 - Q`
    let G0 : Matrix Q4 Q2 ℂ := fun z x => (1 - Q) z (mkQ4 false false x.1 x.2)
    let G1 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 false true x.1 x.2)
    let G2 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 true false x.1 x.2)
    let G3 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 true true x.1 x.2)
    have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = 1 - Q := by rw [hQ2]; abel
    have h1mQH : (1 - Q)ᴴ = 1 - Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
    have hQ12_eq : Q12 = G1ᴴ * G2 := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp only [Q12, G1, G2]
      have h := congr_fun (congr_fun hQ2 (mkQ4 false true x.1 x.2)) (mkQ4 true false y.1 y.2)
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun hQH (mkQ4 false true x.1 x.2)) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hG_blk : ∀ (b0 b1 : Bool),
        let Gb : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 b0 b1 x.1 x.2)
        Gbᴴ * Gb = (fun x y => Q (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 y.1 y.2)) := by
      intro b0 b1 Gb; ext x y
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp only [Gb]
      have h := congr_fun (congr_fun hQ2 (mkQ4 b0 b1 x.1 x.2)) (mkQ4 b0 b1 y.1 y.2)
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun hQH (mkQ4 b0 b1 x.1 x.2)) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hG0_blk : G0ᴴ * G0 = (fun x y => (1 - Q) (mkQ4 false false x.1 x.2) (mkQ4 false false y.1 y.2)) := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp only [G0]
      have h := congr_fun (congr_fun h1mQ2 (mkQ4 false false x.1 x.2)) (mkQ4 false false y.1 y.2)
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun h1mQH (mkQ4 false false x.1 x.2)) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hG0_tr : ((G0ᴴ * G0).trace).re = δ := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply]
      rw [hG0_blk]
      have hterm : ∀ x : Q2,
          ((1 - Q) (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re =
          1 - (Q (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re := fun x => by
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
      change (2 * 2 : ℕ) * (1 : ℝ) - q00 = δ
      norm_num; linarith [hq00_eq]
    have hG1_tr : ((G1ᴴ * G1).trace).re = q11 := by
      rw [hG_blk false true]; rfl
    have hG2_tr : ((G2ᴴ * G2).trace).re = q22 := by
      rw [hG_blk true false]; rfl
    have hG3_tr : ((G3ᴴ * G3).trace).re = q33 := by
      rw [hG_blk true true]; rfl
    -- Proof of (7): `2 √(ab) √s - E ≤ w / √2`
    have hineq7 : 2 * Real.sqrt (a * b) * Real.sqrt s - E ≤ w / Real.sqrt 2 := by
      have hP12_O : ‖(P12 * O).trace‖ ≤
          Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
            ‖(P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
        have hlin : (P12 * O).trace = ∑ j : Fin 3, ∑ k : Fin 3,
            ((n1 j * n2 k : ℝ) : ℂ) *
            (P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace := by
          simp only [O, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul]
        rw [hlin]
        have h1 : ‖∑ j : Fin 3, ∑ k : Fin 3,
            ((n1 j * n2 k : ℝ) : ℂ) *
            (P12 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ≤
            ∑ p : Fin 3 × Fin 3, |n1 p.1 * n2 p.2| *
              ‖(P12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖ := by
          rw [Fintype.sum_prod_type]
          calc ‖∑ j : Fin 3, ∑ k : Fin 3, _‖
              ≤ ∑ j : Fin 3, ‖∑ k : Fin 3, _‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖_‖ := Finset.sum_le_sum fun j _ => norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin 3 × Fin 3 => |n1 p.1 * n2 p.2|)
          (fun p : Fin 3 × Fin 3 => ‖(P12 * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
        have hnsq : ∑ p : Fin 3 × Fin 3, |n1 p.1 * n2 p.2| ^ 2 = 1 := by
          simp_rw [sq_abs, Fintype.sum_prod_type]; exact hn12
        rw [hnsq, one_mul] at h2
        conv_rhs at h2 => rw [Fintype.sum_prod_type]
        exact Real.le_sqrt_of_sq_le (le_trans (by rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) h1) h2)
      have hQ12_O : ‖(Q12 * O).trace‖ ≤ Real.sqrt (q11 * q22) := by
        rw [hQ12_eq]
        have h := hGO_cs O hOH hO2 G1 G2
        rw [hG1_tr, hG2_tr, ← Real.sqrt_mul hq11_nn] at h
        exact h
      have htri : ‖(R12 * O).trace‖ ≤ ‖(P12 * O).trace‖ + ‖(Q12 * O).trace‖ := by
        have hsub : R12 = P12 - Q12 := by rw [hP12_eq]; abel
        rw [hsub, sub_mul, Matrix.trace_sub]
        exact norm_sub_le _ _
      dsimp only [E]
      linarith [hW_P12, hP12_O, hQ12_O, hR12_O, htri]
    -- Proof of (6): `|a - b| + (1 - p - |a - b|) s ≤ z + p + 2δ`
    have hineq6 : |a - b| + (1 - p - |a - b|) * s ≤ z + p + 2 * δ := by
      -- Define `ρ_ZZ(M) : M2` for any `M : M4`
      let ρZZ : M4 → M2 := fun M x y =>
        M (mkQ4 false false x.1 x.2) (mkQ4 false false y.1 y.2) -
        M (mkQ4 false true x.1 x.2) (mkQ4 false true y.1 y.2) -
        M (mkQ4 true false x.1 x.2) (mkQ4 true false y.1 y.2) +
        M (mkQ4 true true x.1 x.2) (mkQ4 true true y.1 y.2)
      have hρZZ_tr : ∀ (M : M4) (j k : Fin 3),
          (pauli4 (fun i => match i.1 with | 0 => 3 | 1 => 3 | 2 => ⟨j.1 + 1, by omega⟩ | _ => ⟨k.1 + 1, by omega⟩) * M).trace =
          (ρZZ M * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace := by
        intro M j k
        have hpf : ∀ b0 b1 c0 c1 : Bool, ∀ x y : Q2,
            pauli4 (fun i => match i.1 with | 0 => 3 | 1 => 3 | 2 => ⟨j.1 + 1, by omega⟩ | _ => ⟨k.1 + 1, by omega⟩)
              (mkQ4 c0 c1 y.1 y.2) (mkQ4 b0 b1 x.1 x.2) =
            pauli1 3 c0 b0 * pauli1 3 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ y x := by
          intro b0 b1 c0 c1 x y; unfold pauli4 pauli2; rw [Fin.prod_univ_four]
          simp only [mkQ4, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp eQ4]
        simp_rw [← Equiv.sum_comp eQ4]
        trans ∑ b0 : Bool, ∑ b1 : Bool, ∑ x : Q2, ∑ c0 : Bool, ∑ c1 : Bool, ∑ y : Q2,
            M (mkQ4 b0 b1 x.1 x.2) (mkQ4 c0 c1 y.1 y.2) *
              (pauli1 3 c0 b0 * pauli1 3 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ y x)
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (hpf b0 b1 c0 c1 x y)
        · dsimp only [ρZZ]
          simp only [Fintype.sum_bool, pauli1,
            zero_mul, mul_zero, one_mul, neg_mul, mul_neg, mul_one, neg_neg, add_zero, zero_add,
            Finset.sum_const_zero, Finset.sum_neg_distrib, add_mul, sub_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
      have hP_O : ‖(ρZZ P * O).trace‖ ≤ z := by
        have hlin : (ρZZ P * O).trace = ∑ j : Fin 3, ∑ k : Fin 3,
            ((n1 j * n2 k : ℝ) : ℂ) *
            (ρZZ P * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace := by
          simp only [O, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul]
        rw [hlin]
        have h1 : ‖∑ j : Fin 3, ∑ k : Fin 3,
            ((n1 j * n2 k : ℝ) : ℂ) *
            (ρZZ P * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ≤
            ∑ p : Fin 3 × Fin 3, |n1 p.1 * n2 p.2| *
              ‖(ρZZ P * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖ := by
          rw [Fintype.sum_prod_type]
          calc ‖∑ j : Fin 3, ∑ k : Fin 3, _‖
              ≤ ∑ j : Fin 3, ‖∑ k : Fin 3, _‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖_‖ := Finset.sum_le_sum fun j _ => norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin 3 × Fin 3 => |n1 p.1 * n2 p.2|)
          (fun p : Fin 3 × Fin 3 => ‖(ρZZ P * pauli2 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩).trace‖)
        have hnsq : ∑ p : Fin 3 × Fin 3, |n1 p.1 * n2 p.2| ^ 2 = 1 := by
          simp_rw [sq_abs, Fintype.sum_prod_type]; exact hn12
        rw [hnsq, one_mul] at h2
        conv_rhs at h2 => rw [Fintype.sum_prod_type]
        -- Identify `∑_{j,k} ‖Tr(ρZZ P (σ_j ⊗ σ_k))‖² = pauliEnergy S_ZZ P`
        have hS_ZZ_eq : ∑ j : Fin 3, ∑ k : Fin 3,
            ‖(ρZZ P * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 =
            pauliEnergy S_ZZ P := by
          let fZZ : Fin 3 × Fin 3 → W4 := fun ⟨j, k⟩ i =>
            match i.1 with | 0 => 3 | 1 => 3 | 2 => ⟨j.1 + 1, by omega⟩ | _ => ⟨k.1 + 1, by omega⟩
          have hIm : S_ZZ = Finset.univ.image fZZ := by
            ext w; simp only [S_ZZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨h0, h1, h2, h3⟩
              have h2' : (w 2).1 ≠ 0 := fun h => h2 (Fin.ext h)
              have h3' : (w 3).1 ≠ 0 := fun h => h3 (Fin.ext h)
              refine ⟨(⟨(w 2).1 - 1, by omega⟩, ⟨(w 3).1 - 1, by omega⟩), ?_⟩
              funext i; rcases i with ⟨_ | _ | _ | _ | _, hi⟩
              · exact h0.symm
              · exact h1.symm
              · apply Fin.ext; dsimp only [fZZ]; change (w 2).1 - 1 + 1 = (w 2).1; omega
              · apply Fin.ext; dsimp only [fZZ]; change (w 3).1 - 1 + 1 = (w 3).1; omega
              · omega
            · rintro ⟨⟨j, k⟩, rfl⟩
              refine ⟨rfl, rfl, ?_, ?_⟩
              · fin_cases j <;> simp [fZZ]
              · fin_cases k <;> simp [fZZ]
          have hinj : Function.Injective fZZ := by
            rintro ⟨j1, k1⟩ ⟨j2, k2⟩ h
            have h2 : j1.1 + 1 = j2.1 + 1 := congrArg Fin.val (congrFun h 2)
            have h3 : k1.1 + 1 = k2.1 + 1 := congrArg Fin.val (congrFun h 3)
            have hj : j1 = j2 := Fin.ext (by omega)
            have hk : k1 = k2 := Fin.ext (by omega)
            exact Prod.ext hj hk
          unfold pauliEnergy
          rw [hIm, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hρZZ_tr P j k]
        rw [hS_ZZ_eq] at h2
        exact Real.le_sqrt_of_sq_le (le_trans (by rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) h1) h2)
      -- Split `ρZZ P = ρZZ R + ρZZ (Q - cornerP0) + ρZZ cornerP0`, note `(ρZZ cornerP0 * O).trace = 0`
      have hρ_split : ρZZ P = ρZZ R + (-(G0ᴴ * G0) - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3) + 1 := by
        ext x y
        change ρZZ P x y = ρZZ R x y + (-(G0ᴴ * G0) x y - (G1ᴴ * G1) x y -
            (G2ᴴ * G2) x y + (G3ᴴ * G3) x y) + (1 : M2) x y
        rw [hG0_blk, hG_blk false true, hG_blk true false, hG_blk true true]
        simp only [ρZZ, Q, Matrix.sub_apply, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy; simp; ring
        · have hne : mkQ4 false false x.1 x.2 ≠ mkQ4 false false y.1 y.2 := fun h =>
            hxy (Prod.ext (by simpa [mkQ4] using congrFun h 2) (by simpa [mkQ4] using congrFun h 3))
          simp only [hxy, hne, ↓reduceIte]; ring
      have hQ_O : ‖((-(G0ᴴ * G0) - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3) * O).trace‖ ≤ 2 * δ := by
        have h0 := hGO_cs O hOH hO2 G0 G0
        have h1 := hGO_cs O hOH hO2 G1 G1
        have h2 := hGO_cs O hOH hO2 G2 G2
        have h3 := hGO_cs O hOH hO2 G3 G3
        rw [hG0_tr, Real.mul_self_sqrt hδ_nn] at h0
        rw [hG1_tr, Real.mul_self_sqrt hq11_nn] at h1
        rw [hG2_tr, Real.mul_self_sqrt hq22_nn] at h2
        rw [hG3_tr, Real.mul_self_sqrt hq33_nn] at h3
        simp only [add_mul, sub_mul, neg_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
        have htri : ‖-(G0ᴴ * G0 * O).trace - (G1ᴴ * G1 * O).trace -
            (G2ᴴ * G2 * O).trace + (G3ᴴ * G3 * O).trace‖ ≤
            ‖(G0ᴴ * G0 * O).trace‖ + ‖(G1ᴴ * G1 * O).trace‖ +
            ‖(G2ᴴ * G2 * O).trace‖ + ‖(G3ᴴ * G3 * O).trace‖ := by
          have t1 := norm_add_le (-(G0ᴴ * G0 * O).trace - (G1ᴴ * G1 * O).trace - (G2ᴴ * G2 * O).trace)
            ((G3ᴴ * G3 * O).trace)
          have t2 := norm_sub_le (-(G0ᴴ * G0 * O).trace - (G1ᴴ * G1 * O).trace)
            ((G2ᴴ * G2 * O).trace)
          have t3 := norm_sub_le (-(G0ᴴ * G0 * O).trace) ((G1ᴴ * G1 * O).trace)
          rw [norm_neg] at t3
          linarith
        linarith only [htri, h0, h1, h2, h3, hq_ext_sum]
      have hR_O : (ρZZ R * O).trace =
          -(∑ x : Q2, star (u1 x) * (O *ᵥ u1) x) - (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x) +
          (∑ x : Q2, star (u3 x) * (O *ᵥ u3) x) := by
        have hv0 : ∀ x : Q2, v (mkQ4 false false x.1 x.2) = 0 := fun x =>
          hv_core _ (by simp [isCore, mkQ4])
        have hrank1 : ∀ (u : Q2 → ℂ),
            ∑ x : Q2, ∑ y : Q2, (u x * star (u y)) * O y x = ∑ x : Q2, star (u x) * (O *ᵥ u) x := by
          intro u; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        simp only [ρZZ, R, hv0, zero_mul, zero_sub, sub_mul, add_mul, neg_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        change -(∑ x : Q2, ∑ y : Q2, (u1 x * star (u1 y)) * O y x) -
            (∑ x : Q2, ∑ y : Q2, (u2 x * star (u2 y)) * O y x) +
            (∑ x : Q2, ∑ y : Q2, (u3 x * star (u3 y)) * O y x) = _
        rw [hrank1 u1, hrank1 u2, hrank1 u3]
      have hu3_O : ‖∑ x : Q2, star (u3 x) * (O *ᵥ u3) x‖ ≤ p := by
        have h1 : ‖∑ x : Q2, star (u3 x) * (O *ᵥ u3) x‖ ≤ ∑ x : Q2, ‖u3 x‖ * ‖(O *ᵥ u3) x‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star])
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x : Q2 => ‖u3 x‖) (fun x : Q2 => ‖(O *ᵥ u3) x‖)
        have hOu3_norm : ∑ x : Q2, ‖(O *ᵥ u3) x‖ ^ 2 = p := by
          have hC : ((∑ x : Q2, ‖(O *ᵥ u3) x‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
            have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            simp only [Complex.ofReal_sum, hnorm, Matrix.mulVec, dotProduct, star_sum, star_mul']
            have hexp : ∑ x : Q2, (∑ y : Q2, star (O x y) * star (u3 y)) * (∑ y' : Q2, O x y' * u3 y') =
                ∑ y : Q2, ∑ y' : Q2, star (u3 y) * u3 y' * (∑ x : Q2, O y x * O x y') := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              trans ∑ y : Q2, ∑ x : Q2, ∑ y' : Q2, star (O x y) * star (u3 y) * (O x y' * u3 y')
              · rfl
              · refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => ?_
                have hOyx := congr_fun (congr_fun hOH y) x
                rw [Matrix.conjTranspose_apply] at hOyx
                rw [hOyx]; ring
            rw [hexp]
            have hI : ∀ y y' : Q2, ∑ x : Q2, O y x * O x y' = if y = y' then 1 else 0 := fun y y' => by
              simpa only [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hO2 y) y'
            simp_rw [hI]
            dsimp only [p]
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single y]
            · simp [hnorm]
            · intro y' _ hy'; simp [Ne.symm hy']
            · intro h; exact absurd (Finset.mem_univ y) h
          exact_mod_cast hC
        rw [hOu3_norm] at h2
        have hsq := le_trans (by simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h1) h2
        have : (‖∑ x : Q2, star (u3 x) * (O *ᵥ u3) x‖) ^ 2 ≤ p ^ 2 := by
          dsimp only [p] at hsq ⊢
          rw [sq, sq]
          exact hsq
        nlinarith only [this, norm_nonneg (∑ x : Q2, star (u3 x) * (O *ᵥ u3) x), hp_nn]
      have htri_R : ‖(ρZZ R * O).trace‖ ≤ z + 2 * δ := by
        have h1 : (ρZZ P * O).trace = (ρZZ R * O).trace +
            ((-(G0ᴴ * G0) - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3) * O).trace := by
          rw [hρ_split, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.one_mul, hOtr,
            add_zero]
        have h2 : (ρZZ R * O).trace = (ρZZ P * O).trace -
            ((-(G0ᴴ * G0) - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3) * O).trace := by
          linear_combination -h1
        rw [h2]
        exact le_trans (norm_sub_le _ _) (add_le_add hP_O hQ_O)
      have hre_le : -((ρZZ R * O).trace).re ≤ z + 2 * δ :=
        le_trans (by
          have := Complex.abs_re_le_norm (ρZZ R * O).trace
          linarith [neg_le_abs ((ρZZ R * O).trace).re]) htri_R
      have hu3_re : ((∑ x : Q2, star (u3 x) * (O *ᵥ u3) x)).re ≤ p :=
        le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hu3_O
      rw [hR_O, Complex.add_re, Complex.sub_re, Complex.neg_re] at hre_le
      change |a - b| + (1 - p - |a - b|) * s ≤
        (∑ x : Q2, star (u1 x) * (O *ᵥ u1) x).re + (∑ x : Q2, star (u2 x) * (O *ᵥ u2) x).re at hR_dom
      linarith only [hR_dom, hre_le, hu3_re]
    exact ⟨hineq6, hineq7⟩
  -- Section 1 Purity bound when `h ≤ 1/4`
  have hpurity : h ≤ 1 / 4 →
      Real.sqrt (max 0 (min (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m 2 ^ 2 - m 3 ^ 2)
        (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m 2 + 2 * h) ^ 2 - (m 3 + 2 * h) ^ 2))) -
        2 * Real.sqrt 3 * h ≤ z := by
    intro hh14
    -- `ρ_last(R) = |u1⟩⟨u1| + |u2⟩⟨u2| + |u3⟩⟨u3|`
    let ρLast : M2 := fun x y => u1 x * star (u1 y) + u2 x * star (u2 y) + u3 x * star (u3 y)
    let ρZZP : M2 := fun x y =>
      P (mkQ4 false false x.1 x.2) (mkQ4 false false y.1 y.2) -
      P (mkQ4 false true x.1 x.2) (mkQ4 false true y.1 y.2) -
      P (mkQ4 true false x.1 x.2) (mkQ4 true false y.1 y.2) +
      P (mkQ4 true true x.1 x.2) (mkQ4 true true y.1 y.2)
    -- Step 1: `a² + b² + p² ≤ ∑_{x,y} ‖ρLast x y‖²`
    have hpur_lb : a ^ 2 + b ^ 2 + p ^ 2 ≤ ∑ x : Q2, ∑ y : Q2, ‖ρLast x y‖ ^ 2 := by
      have hC : ((∑ x : Q2, ∑ y : Q2, ‖ρLast x y‖ ^ 2 : ℝ) : ℂ) =
          ((a ^ 2 + b ^ 2 + p ^ 2 +
            2 * ‖∑ x : Q2, star (u1 x) * u2 x‖ ^ 2 +
            2 * ‖∑ x : Q2, star (u1 x) * u3 x‖ ^ 2 +
            2 * ‖∑ x : Q2, star (u2 x) * u3 x‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hcross : ∀ (f g : Q2 → ℂ),
            ∑ x : Q2, ∑ y : Q2, (star (f x) * f y) * (g x * star (g y)) =
            ((‖∑ x : Q2, star (f x) * g x‖ ^ 2 : ℝ) : ℂ) := by
          intro f g; rw [hnorm, star_sum, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by simp only [star_mul', star_star]; ring
        have hself : ∀ (f : Q2 → ℂ),
            ∑ x : Q2, ∑ y : Q2, (star (f x) * f y) * (f x * star (f y)) =
            (((∑ x : Q2, ‖f x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          intro f
          rw [sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hnorm, hnorm]; ring
        simp only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        conv_lhs => simp only [hnorm, ρLast, star_add, star_mul', star_star]
        have hexp : ∑ x : Q2, ∑ y : Q2,
            (star (u1 x) * u1 y + star (u2 x) * u2 y + star (u3 x) * u3 y) *
            (u1 x * star (u1 y) + u2 x * star (u2 y) + u3 x * star (u3 y)) =
            (∑ x : Q2, ∑ y : Q2, (star (u1 x) * u1 y) * (u1 x * star (u1 y))) +
            (∑ x : Q2, ∑ y : Q2, (star (u2 x) * u2 y) * (u2 x * star (u2 y))) +
            (∑ x : Q2, ∑ y : Q2, (star (u3 x) * u3 y) * (u3 x * star (u3 y))) +
            2 * (∑ x : Q2, ∑ y : Q2, (star (u1 x) * u1 y) * (u2 x * star (u2 y))) +
            2 * (∑ x : Q2, ∑ y : Q2, (star (u1 x) * u1 y) * (u3 x * star (u3 y))) +
            2 * (∑ x : Q2, ∑ y : Q2, (star (u2 x) * u2 y) * (u3 x * star (u3 y))) := by
          have hsym : ∀ (f g : Q2 → ℂ),
              ∑ x : Q2, ∑ y : Q2, (star (g x) * g y) * (f x * star (f y)) =
              ∑ x : Q2, ∑ y : Q2, (star (f x) * f y) * (g x * star (g y)) := by
            intro f g; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          simp only [add_mul, mul_add, Finset.sum_add_distrib]
          linear_combination hsym u1 u2 + hsym u1 u3 + hsym u2 u3
        rw [hexp, hself u1, hself u2, hself u3, hcross u1 u2, hcross u1 u3, hcross u2 u3]
      have hR : ∑ x : Q2, ∑ y : Q2, ‖ρLast x y‖ ^ 2 =
          a ^ 2 + b ^ 2 + p ^ 2 +
          2 * ‖∑ x : Q2, star (u1 x) * u2 x‖ ^ 2 +
          2 * ‖∑ x : Q2, star (u1 x) * u3 x‖ ^ 2 +
          2 * ‖∑ x : Q2, star (u2 x) * u3 x‖ ^ 2 := by exact_mod_cast hC
      linarith [hR, sq_nonneg ‖∑ x : Q2, star (u1 x) * u2 x‖,
        sq_nonneg ‖∑ x : Q2, star (u1 x) * u3 x‖, sq_nonneg ‖∑ x : Q2, star (u2 x) * u3 x‖]
    -- Step 2: Last-two-site Bloch vectors of `ρLast` equal those of `R` on sites 2 and 3,
    -- bounded by `(m 2 + 2δ)²` and `(m 3 + 2δ)²`
    have hρLast_00 : ‖(ρLast * pauli2 0 0).trace‖ ^ 2 = 1 := by
      have hp00 : pauli2 0 0 = 1 := by
        ext ⟨x1, x2⟩ ⟨y1, y2⟩; simp only [pauli2, Matrix.one_apply]
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [pauli1]
      rw [hp00, Matrix.mul_one]
      have htr : ρLast.trace = 1 := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply]
        simp only [ρLast, Finset.sum_add_distrib]
        have h1 : ∀ f : Q2 → ℂ, ∑ x : Q2, f x * star (f x) = ((∑ x : Q2, ‖f x‖ ^ 2 : ℝ) : ℂ) := fun f => by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [h1 u1, h1 u2, h1 u3, ← Complex.ofReal_add, ← Complex.ofReal_add]
        change ((a + b + p : ℝ) : ℂ) = 1
        rw [habp, Complex.ofReal_one]
      rw [htr]; norm_num
    -- Relate `(ρLast * pauli2 a 0).trace = (R * pauliSiteN 4 2 a).trace` and `(ρLast * pauli2 0 b).trace = (R * pauliSiteN 4 3 b).trace`
    have hR_site2 : ∀ j : Fin 3,
        (ρLast * pauli2 ⟨j.1 + 1, by omega⟩ 0).trace = (R * pauliSiteN 4 2 ⟨j.1 + 1, by omega⟩).trace := by
      intro j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      change ∑ x : Q2, ∑ y : Q2,
          (v (mkQ4 false true x.1 x.2) * star (v (mkQ4 false true y.1 y.2)) +
           v (mkQ4 true false x.1 x.2) * star (v (mkQ4 true false y.1 y.2)) +
           v (mkQ4 true true x.1 x.2) * star (v (mkQ4 true true y.1 y.2))) *
          pauli2 ⟨j.1 + 1, by omega⟩ 0 y x =
        ∑ a : Q4, ∑ b : Q4, (v a * star (v b)) * pauliSiteN 4 2 ⟨j.1 + 1, by omega⟩ b a
      have hpf : ∀ b0 b1 c0 c1 : Bool, ∀ x y : Q2,
          pauliSiteN 4 2 ⟨j.1 + 1, by omega⟩ (mkQ4 c0 c1 y.1 y.2) (mkQ4 b0 b1 x.1 x.2) =
          pauli1 0 c0 b0 * pauli1 0 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ 0 y x := by
        intro b0 b1 c0 c1 x y; unfold pauliSiteN pauliN pauli2; rw [Fin.prod_univ_four]
        simp only [Function.update_apply, mkQ4, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        simp [h02, h12, h32]; ring
      symm; rw [← Equiv.sum_comp eQ4]; simp_rw [← Equiv.sum_comp eQ4]
      trans ∑ b0 : Bool, ∑ b1 : Bool, ∑ x : Q2, ∑ c0 : Bool, ∑ c1 : Bool, ∑ y : Q2,
          (v (mkQ4 b0 b1 x.1 x.2) * star (v (mkQ4 c0 c1 y.1 y.2))) *
            (pauli1 0 c0 b0 * pauli1 0 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ 0 y x)
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
          Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (hpf b0 b1 c0 c1 x y)
      · have hv0 : ∀ x : Q2, v (mkQ4 false false x.1 x.2) = 0 := fun x =>
          hv_core _ (by simp [isCore, mkQ4])
        simp only [Fintype.sum_bool, pauli1, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
          zero_mul, mul_zero, one_mul, add_zero, zero_add, hv0, Finset.sum_const_zero,
          add_mul, Finset.sum_add_distrib]
        ring
    have hR_site3 : ∀ k : Fin 3,
        (ρLast * pauli2 0 ⟨k.1 + 1, by omega⟩).trace = (R * pauliSiteN 4 3 ⟨k.1 + 1, by omega⟩).trace := by
      intro k
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      change ∑ x : Q2, ∑ y : Q2,
          (v (mkQ4 false true x.1 x.2) * star (v (mkQ4 false true y.1 y.2)) +
           v (mkQ4 true false x.1 x.2) * star (v (mkQ4 true false y.1 y.2)) +
           v (mkQ4 true true x.1 x.2) * star (v (mkQ4 true true y.1 y.2))) *
          pauli2 0 ⟨k.1 + 1, by omega⟩ y x =
        ∑ a : Q4, ∑ b : Q4, (v a * star (v b)) * pauliSiteN 4 3 ⟨k.1 + 1, by omega⟩ b a
      have hpf : ∀ b0 b1 c0 c1 : Bool, ∀ x y : Q2,
          pauliSiteN 4 3 ⟨k.1 + 1, by omega⟩ (mkQ4 c0 c1 y.1 y.2) (mkQ4 b0 b1 x.1 x.2) =
          pauli1 0 c0 b0 * pauli1 0 c1 b1 * pauli2 0 ⟨k.1 + 1, by omega⟩ y x := by
        intro b0 b1 c0 c1 x y; unfold pauliSiteN pauliN pauli2; rw [Fin.prod_univ_four]
        simp only [Function.update_apply, mkQ4, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        simp [h03, h13, h23]; ring
      symm; rw [← Equiv.sum_comp eQ4]; simp_rw [← Equiv.sum_comp eQ4]
      trans ∑ b0 : Bool, ∑ b1 : Bool, ∑ x : Q2, ∑ c0 : Bool, ∑ c1 : Bool, ∑ y : Q2,
          (v (mkQ4 b0 b1 x.1 x.2) * star (v (mkQ4 c0 c1 y.1 y.2))) *
            (pauli1 0 c0 b0 * pauli1 0 c1 b1 * pauli2 0 ⟨k.1 + 1, by omega⟩ y x)
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
          Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (hpf b0 b1 c0 c1 x y)
      · have hv0 : ∀ x : Q2, v (mkQ4 false false x.1 x.2) = 0 := fun x =>
          hv_core _ (by simp [isCore, mkQ4])
        simp only [Fintype.sum_bool, pauli1, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
          zero_mul, mul_zero, one_mul, add_zero, zero_add, hv0, Finset.sum_const_zero,
          add_mul, Finset.sum_add_distrib]
        ring
    -- Bound last-two-site Bloch norms of `R` via `residual_site23_bloch_le`
    have hsite23_R : ∀ k : Fin 4, k = 2 ∨ k = 3 →
        ∑ j : Fin 3, ‖(R * pauliSiteN 4 k ⟨j.1 + 1, by omega⟩).trace‖ ^ 2 ≤ (m k + 2 * δ) ^ 2 := fun k hk =>
      residual_site23_bloch_le P Q R hQH hQ2 hQtr hRH rfl hQP0_tr halign k hk
        (by rcases hk with rfl | rfl; exact hm2_nn; exact hm3_nn)
    -- Step 3: `C_2(ρLast) ≥ min B0 Bh` via `pauli2_parseval` + `z_star_purity_endpoint_min`
    have hC2_last :
        min (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m 2 ^ 2 - m 3 ^ 2)
            (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m 2 + 2 * h) ^ 2 - (m 3 + 2 * h) ^ 2) ≤
        ∑ j : Fin 3, ∑ k : Fin 3,
          ‖(ρLast * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 := by
      have hsplit := pauli2_parseval_split ρLast
      have h2b := hsite23_R 2 (Or.inl rfl)
      have h3b := hsite23_R 3 (Or.inr rfl)
      simp_rw [hR_site2] at hsplit
      simp_rw [hR_site3] at hsplit
      have hmax_ab : (max 0 (d / 2 - δ)) ^ 2 ≤ (a - b) ^ 2 :=
        purity_max_ab_le hδ_nn hE_imb
      have h4pur : 4 * (a ^ 2 + b ^ 2 + p ^ 2) - 1 = 1 - 4 * p + 6 * p ^ 2 + 2 * (a - b) ^ 2 :=
        purity_4pur_eq habp
      have hstep : 1 - 4 * p + 6 * p ^ 2 + 2 * (max 0 (d / 2 - δ)) ^ 2 -
          (m 2 + 2 * δ) ^ 2 - (m 3 + 2 * δ) ^ 2 ≤
          ∑ j : Fin 3, ∑ k : Fin 3,
            ‖(ρLast * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 :=
        purity_step_arith (by rw [hρLast_00] at hsplit; exact hsplit) hpur_lb h2b h3b hmax_ab h4pur
      have hend := z_star_purity_endpoint_min (h := h) (δ := δ) (p := p) (d := d) (m3 := m 2) (m4 := m 3)
        (by linarith [hδ_nn, hδ_le_h]) hh14 hδ_nn hδ_le_h hp_nn hp_le (by dsimp only [d, m]; linarith [hm_ge])
      exact le_trans hend hstep
    -- Step 4: `ρZZP = -ρLast + 2|u3⟩⟨u3| - G0ᴴG0 - G1ᴴG1 - G2ᴴG2 + G3ᴴG3 + 1`,
    -- error norm `≤ √3 * (2p + δ + q11 + q22 + q33) = 2√3(p + δ) ≤ 2√3 h`
    let G0 : Matrix Q4 Q2 ℂ := fun z x => (1 - Q) z (mkQ4 false false x.1 x.2)
    let G1 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 false true x.1 x.2)
    let G2 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 true false x.1 x.2)
    let G3 : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 true true x.1 x.2)
    let G3u : Matrix Unit Q2 ℂ := fun _ x => star (u3 x)
    have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = 1 - Q := by rw [hQ2]; abel
    have h1mQH : (1 - Q)ᴴ = 1 - Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
    have hG_blk : ∀ (b0 b1 : Bool),
        let Gb : Matrix Q4 Q2 ℂ := fun z x => Q z (mkQ4 b0 b1 x.1 x.2)
        Gbᴴ * Gb = (fun x y => Q (mkQ4 b0 b1 x.1 x.2) (mkQ4 b0 b1 y.1 y.2)) := by
      intro b0 b1 Gb; ext x y; rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]; dsimp only [Gb]
      have h := congr_fun (congr_fun hQ2 (mkQ4 b0 b1 x.1 x.2)) (mkQ4 b0 b1 y.1 y.2)
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun hQH (mkQ4 b0 b1 x.1 x.2)) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hG0_blk : G0ᴴ * G0 = (fun x y => (1 - Q) (mkQ4 false false x.1 x.2) (mkQ4 false false y.1 y.2)) := by
      ext x y; rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]; dsimp only [G0]
      have h := congr_fun (congr_fun h1mQ2 (mkQ4 false false x.1 x.2)) (mkQ4 false false y.1 y.2)
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun h1mQH (mkQ4 false false x.1 x.2)) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hG3u_blk : G3uᴴ * G3u = (fun x y => u3 x * star (u3 y)) := by
      ext x y; rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
      simp only [G3u, star_star]
    have hρZZP_split : ρZZP =
        -ρLast + (2 : ℂ) • (G3uᴴ * G3u) - G0ᴴ * G0 - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3 + 1 := by
      ext x y
      change ρZZP x y = -ρLast x y + 2 * (G3uᴴ * G3u) x y - (G0ᴴ * G0) x y -
          (G1ᴴ * G1) x y - (G2ᴴ * G2) x y + (G3ᴴ * G3) x y + (1 : M2) x y
      rw [hG0_blk, hG_blk false true, hG_blk true false, hG_blk true true, hG3u_blk]
      have hv0 : v (mkQ4 false false x.1 x.2) = 0 := hv_core _ (by simp [isCore, mkQ4])
      have hQ_sub : ∀ a b : Q4, Q a b = P a b - v a * star (v b) := fun _ _ => rfl
      have h1mQ : ∀ a b : Q4, (1 - Q) a b = (if a = b then (1 : ℂ) else 0) - (P a b - v a * star (v b)) :=
        fun a b => by simp only [Matrix.sub_apply, Matrix.one_apply, hQ_sub]
      simp only [ρZZP, ρLast, u1, u2, u3, h1mQ, hQ_sub, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp [hv0]; ring
      · have hne : mkQ4 false false x.1 x.2 ≠ mkQ4 false false y.1 y.2 := fun h =>
          hxy (Prod.ext (by simpa [mkQ4] using congrFun h 2) (by simpa [mkQ4] using congrFun h 3))
        simp only [hxy, hne, ↓reduceIte, hv0, zero_mul, sub_zero]; ring
    have h1_zero : ∀ j k : Fin 3, ((1 : M2) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace = 0 := by
      intro j k; rw [Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool, pauli2]
      fin_cases j <;> fin_cases k <;> simp [pauli1]
    have hρLast_eq : ρLast = -ρZZP + (2 : ℂ) • (G3uᴴ * G3u) - G0ᴴ * G0 - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3 + 1 := by
      rw [hρZZP_split]; abel
    have hz_eq : Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(ρZZP * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) = z := by
      dsimp only [z]
      apply congrArg Real.sqrt
      let fZZ : Fin 3 × Fin 3 → W4 := fun ⟨j, k⟩ i =>
        match i.1 with | 0 => 3 | 1 => 3 | 2 => ⟨j.1 + 1, by omega⟩ | _ => ⟨k.1 + 1, by omega⟩
      have hIm : S_ZZ = Finset.univ.image fZZ := by
        ext w; simp only [S_ZZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h0, h1, h2, h3⟩
          have h2' : (w 2).1 ≠ 0 := fun h => h2 (Fin.ext h)
          have h3' : (w 3).1 ≠ 0 := fun h => h3 (Fin.ext h)
          refine ⟨(⟨(w 2).1 - 1, by omega⟩, ⟨(w 3).1 - 1, by omega⟩), ?_⟩
          funext i; rcases i with ⟨_ | _ | _ | _ | _, hi⟩
          · exact h0.symm
          · exact h1.symm
          · apply Fin.ext; dsimp only [fZZ]; change (w 2).1 - 1 + 1 = (w 2).1; omega
          · apply Fin.ext; dsimp only [fZZ]; change (w 3).1 - 1 + 1 = (w 3).1; omega
          · omega
        · rintro ⟨⟨j, k⟩, rfl⟩
          refine ⟨rfl, rfl, ?_, ?_⟩
          · fin_cases j <;> simp [fZZ]
          · fin_cases k <;> simp [fZZ]
      have hinj : Function.Injective fZZ := by
        rintro ⟨j1, k1⟩ ⟨j2, k2⟩ h
        have h2 : j1.1 + 1 = j2.1 + 1 := congrArg Fin.val (congrFun h 2)
        have h3 : k1.1 + 1 = k2.1 + 1 := congrArg Fin.val (congrFun h 3)
        have hj : j1 = j2 := Fin.ext (by omega)
        have hk : k1 = k2 := Fin.ext (by omega)
        exact Prod.ext hj hk
      unfold pauliEnergy
      rw [hIm, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      refine congrArg (fun c : ℂ => ‖c‖ ^ 2) ?_
      conv_rhs => rw [Matrix.trace_mul_comm]
      have hpf : ∀ b0 b1 c0 c1 : Bool, ∀ x y : Q2,
          pauli4 (fZZ (j, k)) (mkQ4 c0 c1 y.1 y.2) (mkQ4 b0 b1 x.1 x.2) =
          pauli1 3 c0 b0 * pauli1 3 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ y x := by
        intro b0 b1 c0 c1 x y; unfold pauli4 pauli2 fZZ; rw [Fin.prod_univ_four]
        simp only [mkQ4, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      symm; rw [← Equiv.sum_comp eQ4]; simp_rw [← Equiv.sum_comp eQ4]
      trans ∑ b0 : Bool, ∑ b1 : Bool, ∑ x : Q2, ∑ c0 : Bool, ∑ c1 : Bool, ∑ y : Q2,
          P (mkQ4 b0 b1 x.1 x.2) (mkQ4 c0 c1 y.1 y.2) *
            (pauli1 3 c0 b0 * pauli1 3 c1 b1 * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ y x)
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
          Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (hpf b0 b1 c0 c1 x y)
      · dsimp only [ρZZP]
        simp only [Fintype.sum_bool, pauli1,
          zero_mul, mul_zero, one_mul, neg_mul, mul_neg, mul_one, neg_neg, add_zero, zero_add,
          Finset.sum_const_zero, Finset.sum_neg_distrib, add_mul, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
    -- Apply `hcorr_tri` step by step to `ρLast`
    have hdrop1 : ∑ j : Fin 3, ∑ k : Fin 3,
        ‖(ρLast * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 =
        ∑ j : Fin 3, ∑ k : Fin 3,
        ‖((-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) + -(G0ᴴ * G0) + -(G1ᴴ * G1) + -(G2ᴴ * G2) + G3ᴴ * G3) *
          pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hρLast_eq]
      have : (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) - G0ᴴ * G0 - G1ᴴ * G1 - G2ᴴ * G2 + G3ᴴ * G3 + 1) =
          (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) + -(G0ᴴ * G0) + -(G1ᴴ * G1) + -(G2ᴴ * G2) + G3ᴴ * G3) + 1 := by abel
      rw [this, add_mul, Matrix.trace_add, h1_zero j k, add_zero]
    have htri_all :
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖(ρLast * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) ≤
        z +
        2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((G3uᴴ * G3u) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((G0ᴴ * G0) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((G1ᴴ * G1) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((G2ᴴ * G2) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) +
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, ‖((G3ᴴ * G3) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
      rw [hdrop1]
      have t1 := pauli2_corr_tri (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) + -(G0ᴴ * G0) + -(G1ᴴ * G1) + -(G2ᴴ * G2)) (G3ᴴ * G3)
      have t2 := pauli2_corr_tri (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) + -(G0ᴴ * G0) + -(G1ᴴ * G1)) (-(G2ᴴ * G2))
      have t3 := pauli2_corr_tri (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u) + -(G0ᴴ * G0)) (-(G1ᴴ * G1))
      have t4 := pauli2_corr_tri (-ρZZP + (2 : ℂ) • (G3uᴴ * G3u)) (-(G0ᴴ * G0))
      have t5 := pauli2_corr_tri (-ρZZP) ((2 : ℂ) • (G3uᴴ * G3u))
      rw [pauli2_corr_neg] at t2 t3 t4 t5
      rw [hz_eq] at t5
      have h2smul : Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
          ‖(((2 : ℂ) • (G3uᴴ * G3u)) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) =
          2 * Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
            ‖((G3uᴴ * G3u) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) := by
        have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
            ‖(((2 : ℂ) • (G3uᴴ * G3u)) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 =
            4 * ∑ j : Fin 3, ∑ k : Fin 3,
              ‖((G3uᴴ * G3u) * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_ofNat]; ring
        rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
      rw [h2smul] at t5
      exact chain5_le t1 t2 t3 t4 t5
    have hb3u := psd2_corr_norm_le G3u
    have hb0 := psd2_corr_norm_le G0
    have hb1 := psd2_corr_norm_le G1
    have hb2 := psd2_corr_norm_le G2
    have hb3 := psd2_corr_norm_le G3
    have htr3u : ((G3uᴴ * G3u).trace).re = p := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply]
      rw [hG3u_blk]
      refine Finset.sum_congr rfl fun x _ => by
        dsimp only
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have htr0 : ((G0ᴴ * G0).trace).re = δ := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply]
      rw [hG0_blk]
      have hterm : ∀ x : Q2,
          ((1 - Q) (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re =
          1 - (Q (mkQ4 false false x.1 x.2) (mkQ4 false false x.1 x.2)).re := fun x => by
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
      change (2 * 2 : ℕ) * (1 : ℝ) - q00 = δ
      norm_num; linarith [hq00_eq]
    have htr1 : ((G1ᴴ * G1).trace).re = q11 := by
      rw [Matrix.trace, Complex.re_sum]; simp only [Matrix.diag_apply]; rw [hG_blk false true]
    have htr2 : ((G2ᴴ * G2).trace).re = q22 := by
      rw [Matrix.trace, Complex.re_sum]; simp only [Matrix.diag_apply]; rw [hG_blk true false]
    have htr3 : ((G3ᴴ * G3).trace).re = q33 := by
      rw [Matrix.trace, Complex.re_sum]; simp only [Matrix.diag_apply]; rw [hG_blk true true]
    rw [htr3u] at hb3u; rw [htr0] at hb0; rw [htr1] at hb1; rw [htr2] at hb2; rw [htr3] at hb3
    have hC2_rt : Real.sqrt (max 0 (min (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m 2 ^ 2 - m 3 ^ 2)
        (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m 2 + 2 * h) ^ 2 - (m 3 + 2 * h) ^ 2))) ≤
        Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3,
          ‖(ρLast * pauli2 ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩).trace‖ ^ 2) :=
      Real.sqrt_le_sqrt (max_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hC2_last)
    have h23h : 2 * Real.sqrt 3 * (p + δ) ≤ 2 * Real.sqrt 3 * h :=
      mul_le_mul_of_nonneg_left (by linarith only [hp_le]) (by positivity)
    exact purity_final_arith hC2_rt htri_all hb3u hb0 hb1 hb2 hb3 hq_ext_sum h23h
  refine ⟨z, w, δ, p, a, b, E, s,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_,
    hδ_nn, hδ_le_h, hp_nn, hp_le, ha_nn, hb_nn, habp, hE_nn, hE_imb, hs0, hs1,
    hshared_67.1, hshared_67.2, hineq8, hpurity⟩
  rw [Real.sq_sqrt (pauliEnergy_nonneg S_ZZ P), Real.sq_sqrt (pauliEnergy_nonneg S_XY P)]
  exact energy_ZZ_plus_XY_le_A4 P

/-- **Permuted Theorem 1**: Arbitrary site permutation `σ : Equiv.Perm (Fin 4)` and sign flip
`ε : Fin 4 → Bool`, allowing `m 0 ≥ m 1 ≥ m 2 ≥ m 3 ≥ 0` without loss of generality while
preserving `A_sec 4 P`. -/
theorem thm1_orthogonal_sectors_permuted (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool)
    (hm_ge : (if ε (σ 0) then -((P * pauliSiteN 4 (σ 0) 3).trace).re else ((P * pauliSiteN 4 (σ 0) 3).trace).re) ≥
             (if ε (σ 1) then -((P * pauliSiteN 4 (σ 1) 3).trace).re else ((P * pauliSiteN 4 (σ 1) 3).trace).re))
    (hm2_nn : 0 ≤ if ε (σ 2) then -((P * pauliSiteN 4 (σ 2) 3).trace).re else ((P * pauliSiteN 4 (σ 2) 3).trace).re)
    (hm3_nn : 0 ≤ if ε (σ 3) then -((P * pauliSiteN 4 (σ 3) 3).trace).re else ((P * pauliSiteN 4 (σ 3) 3).trace).re) :
    let m : Fin 4 → ℝ := fun k =>
      if ε (σ k) then -((P * pauliSiteN 4 (σ k) 3).trace).re else ((P * pauliSiteN 4 (σ k) 3).trace).re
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
  let e : Q4 ≃ Q4 :=
    { toFun := fun x j => Bool.xor (x (σ.symm j)) (ε j)
      invFun := fun y k => Bool.xor (y (σ k)) (ε (σ k))
      left_inv := fun x => by ext k; simp
      right_inv := fun y => by ext j; simp }
  let P' : M4 := fun x y => P (e x) (e y)
  have hP'H : P'ᴴ = P' := by
    ext x y; rw [Matrix.conjTranspose_apply]; dsimp only [P']
    have h := congr_fun (congr_fun hPH (e x)) (e y)
    simpa [Matrix.conjTranspose_apply] using h
  have hP'2 : P' * P' = P' := by
    ext x y; rw [Matrix.mul_apply]; dsimp only [P']
    rw [Equiv.sum_comp e (fun z => P (e x) z * P z (e y))]
    have h := congr_fun (congr_fun hP2 (e x)) (e y)
    simpa [Matrix.mul_apply] using h
  have hP'tr : P'.trace = 5 := by
    rw [← hPtr]; simp only [Matrix.trace, Matrix.diag_apply, P']
    exact Equiv.sum_comp e (fun x => P x x)
  have hP'trW' : ∀ w : W4,
      (P' * pauli4 w).trace =
        (∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
        (P * pauli4 (fun j => w (σ.symm j))).trace := by
    intro w
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; dsimp only [P']
    simp only [Finset.mul_sum]
    have h1 : ∀ x y : Q4, pauli4 w y x =
        (∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
        pauli4 (fun j => w (σ.symm j)) (e y) (e x) := by
      intro x y; unfold pauli4
      rw [← Equiv.prod_comp σ (fun j => pauli1 (w (σ.symm j)) (e y j) (e x j)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Equiv.symm_apply_apply, e, Equiv.coe_fn_mk]
      generalize w k = a; fin_cases a <;> cases ε (σ k) <;> cases y k <;> cases x k <;>
        simp [pauli1]
    trans (∑ x : Q4, ∑ y : Q4, P (e x) (e y) *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) (e y) (e x)))
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h1]
    rw [Equiv.sum_comp e (fun u => ∑ y : Q4, P u (e y) *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) (e y) u))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Equiv.sum_comp e (fun v => P u v *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) v u))]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hP'align : ∀ k : Fin 4, (P' * pauliSiteN 4 k 1).trace = 0 ∧ (P' * pauliSiteN 4 k 2).trace = 0 := by
    intro k
    have hupd : ∀ a : Fin 4, (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a (σ.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (σ k) a := by
      intro a; ext j
      by_cases h : j = σ k
      · subst h; simp
      · have h' : σ.symm j ≠ k := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [h, h']
    constructor
    · change (P' * pauli4 (Function.update (fun _ => 0) k 1)).trace = 0
      rw [hP'trW', hupd 1]
      change _ * (P * pauliSiteN 4 (σ k) 1).trace = 0
      rw [(halign (σ k)).1, mul_zero]
    · change (P' * pauli4 (Function.update (fun _ => 0) k 2)).trace = 0
      rw [hP'trW', hupd 2]
      change _ * (P * pauliSiteN 4 (σ k) 2).trace = 0
      rw [(halign (σ k)).2, mul_zero]
  have hP'm : ∀ k : Fin 4, ((P' * pauliSiteN 4 k 3).trace).re =
      if ε (σ k) then -((P * pauliSiteN 4 (σ k) 3).trace).re else ((P * pauliSiteN 4 (σ k) 3).trace).re := by
    intro k
    have hupd : (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 (σ.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (σ k) 3 := by
      ext j; by_cases h : j = σ k
      · subst h; simp
      · have h' : σ.symm j ≠ k := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [h, h']
    change ((P' * pauli4 (Function.update (fun _ => 0) k 3)).trace).re = _
    rw [hP'trW', hupd]
    have hprod : (∏ j : Fin 4, if ε (σ j) = true ∧
        (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 2 ∨
         Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 3) then (-1 : ℂ) else 1) =
        if ε (σ k) then (-1 : ℂ) else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase k,
          (if ε (σ j) = true ∧
            (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 2 ∨
             Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 3) then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp
      rw [hrest, mul_one]; simp
    rw [hprod]
    cases ε (σ k) <;> simp [pauliSiteN] <;> rfl
  have hP'A4 : A_sec 4 P' = A_sec 4 P := by
    unfold A_sec
    let g : W4 ≃ W4 :=
      { toFun := fun w i => w (σ.symm i)
        invFun := fun w k => w (σ k)
        left_inv := fun w => by ext k; simp
        right_inv := fun w => by ext i; simp }
    have hwt : ∀ w : W4, pauliWeight (g w) = pauliWeight w := by
      intro w; unfold pauliWeight
      refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hi ⊢; exact hi
      · intro i1 _ i2 _ h; exact σ.symm.injective h
      · intro k hk; refine ⟨σ k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hk ⊢; simpa using hk
    refine Finset.sum_bij (fun w _ => g w) ?_ ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rw [hwt, hw]
    · intro w1 _ w2 _ h; exact g.injective h
    · intro w hw; refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have := hwt (g.symm w); rw [g.apply_symm_apply] at this; linarith
    · intro w _
      rw [Matrix.trace_mul_comm (pauli4 w) P', hP'trW' w, Matrix.trace_mul_comm P, norm_mul]
      have hsign_norm : ‖∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1‖ = 1 := by
        rw [norm_prod]; refine Finset.prod_eq_one fun k _ => by split_ifs <;> simp
      rw [hsign_norm, one_mul]; rfl
  have hmain := thm1_orthogonal_sectors_bounds P' hP'H hP'2 hP'tr hP'align
    (by rw [hP'm 0, hP'm 1]; exact hm_ge)
    (by rw [hP'm 2]; exact hm2_nn)
    (by rw [hP'm 3]; exact hm3_nn)
  simp only [hP'm, hP'A4] at hmain
  exact hmain

end

end IsotropicZeroErrorSchmidt.OrthogonalSectors


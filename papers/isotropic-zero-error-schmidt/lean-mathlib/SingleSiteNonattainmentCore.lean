import Mathlib
import TwoSidedResolventWitness
import SingleBitCoherenceCore
import ReweightedSymmetryGapCore

/-!
# Quantitative Nonattainment of Single-Site Pauli-Profile Bounds for Rank-Five Projectors

Unconditional Lean 4 + Mathlib formalization of
`papers/isotropic-zero-error-schmidt/rank-five-single-site-nonattainment/paper.tex`
(aligned with `main` commit `d67319aa`).

Module 1 (`SingleSiteNonattainmentCore`):
- Exact quantitative slack parameters `ε = 17/5000`, `a = 89/259`, `M' = M - ε = 9036243/323750`,
  `C₁ = 255/16`, `C₂ = 7157/2072`.
- 3-qubit Pauli & Hilbert–Schmidt infrastructure, Parseval identity, spin-flip parity identity
  `Tr(W · spinFlip3 L) = (-1)^{wt(W)} Tr(W · L)`, and rank-1 outer-product characterization.
- Section 1: Exact slack identities Eqs. (1)–(2) (`sec1_slack_identities`) and matrix-level
  cross-term leakage bound Eq. (3) (`sec1_leakage_bound_eq3`).
- Section 2: Unconditional matrix-level contradiction for the `(1, 4)` single-site rank split
  (`sec2_rank_one_four_contradiction`).

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleSiteNonattainment

/-! ## Section 0: Parameters and Three-Qubit Pauli Space -/

def eps_ssn : ℝ := 17 / 5000
def a_ssn : ℝ := (c_rw - p_rw) / (c_rw + p_rw)
def M_prime : ℝ := M_rw - eps_ssn
def C1_ssn : ℝ := 8 * p_rw - 4 * (b_rw ^ 2 - 1)
def C2_ssn : ℝ := 8 * p_rw - 2 * K_rw - 8 * (b_rw ^ 2 - 1)

abbrev Q3 := Fin 3 → Bool
abbrev M3 := Matrix Q3 Q3 ℂ
abbrev W3 := Fin 3 → Fin 4
abbrev W3Pure := Fin 3 → Fin 3

def pureToW3 (u : W3Pure) : W3 := fun k => (u k).succ

def vecNormSq (v : Q3 → ℂ) : ℝ := ∑ x : Q3, ‖v x‖ ^ 2

def hsInner3 (X Y : M3) : ℂ := ∑ x : Q3, ∑ y : Q3, star (X x y) * Y x y

def hsNormSq3 (X : M3) : ℝ := ∑ x : Q3, ∑ y : Q3, ‖X x y‖ ^ 2

def pauli3 (w : W3) : M3 := fun x y => ∏ k : Fin 3, pauli1 (w k) (x k) (y k)

def pauliWeight3 (w : W3) : ℕ := (Finset.univ.filter (fun k : Fin 3 => w k ≠ 0)).card

def A_sec3 (k : ℕ) (L : M3) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : W3 => pauliWeight3 w = k), ‖(pauli3 w * L).trace‖ ^ 2

def L3_vec (L : M3) (u : W3Pure) : ℝ := ((pauli3 (pureToW3 u) * L).trace).re

def L3_distSq (A B : M3) (a : ℝ) : ℝ := ∑ u : W3Pure, (L3_vec A u - a * L3_vec B u) ^ 2

def Y3 : M3 := pauli3 (fun _ => 2)

def spinFlip3 (L : M3) : M3 := Y3 * Lᵀ * Y3

def oneBodyWord (k : Fin 3) (a : Fin 4) : W3 := Function.update (fun _ => 0) k a

def q0_3 : Q3 := fun _ => false

def outer3 (v : Q3 → ℂ) : M3 := Matrix.of fun x y => v x * star (v y)

/-! ### Basic Three-Qubit Algebra & Pauli Lemmas -/

lemma vecNormSq_nonneg (v : Q3 → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNormSq3_nonneg (X : M3) : 0 ≤ hsNormSq3 X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsInner3_eq_trace (X Y : M3) : hsInner3 X Y = (Xᴴ * Y).trace := by
  unfold hsInner3
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

lemma hsInner3_self (X : M3) : hsInner3 X X = (hsNormSq3 X : ℂ) := by
  unfold hsInner3 hsNormSq3
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma hsNormSq3_eq_trace_re (X : M3) : hsNormSq3 X = (Xᴴ * X).trace.re := by
  have h := hsInner3_self X
  rw [hsInner3_eq_trace] at h
  have hr := congr_arg Complex.re h
  simpa using hr.symm

lemma hsNormSq3_eq_zero_iff (X : M3) : hsNormSq3 X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext x y
    unfold hsNormSq3 at h
    have hx : ∑ y' : Q3, ‖X x y'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h x (Finset.mem_univ x)
    have hxy : ‖X x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hx y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)
  · rintro rfl; simp [hsNormSq3]

lemma vecNormSq_add_le (u v : Q3 → ℂ) :
    Real.sqrt (vecNormSq (u + v)) ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) := by
  have hu := vecNormSq_nonneg u
  have hv := vecNormSq_nonneg v
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : (∑ x : Q3, ‖u x‖ * ‖v x‖) ^ 2 ≤ vecNormSq u * vecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  have hcs_rt : ∑ x : Q3, ‖u x‖ * ‖v x‖ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : vecNormSq (u + v) ≤ vecNormSq u + vecNormSq v + 2 * ∑ x : Q3, ‖u x‖ * ‖v x‖ := by
    unfold vecNormSq
    calc ∑ x : Q3, ‖u x + v x‖ ^ 2
        ≤ ∑ x : Q3, (‖u x‖ + ‖v x‖) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ x : Q3, ‖u x‖ ^ 2 + ∑ x : Q3, ‖v x‖ ^ 2 + 2 * ∑ x : Q3, ‖u x‖ * ‖v x‖ := by
          simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          ring_nf
  have hsq : (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
      vecNormSq u + vecNormSq v + 2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
  linarith

lemma hsNormSq3_add_le (A B : M3) :
    Real.sqrt (hsNormSq3 (A + B)) ≤ Real.sqrt (hsNormSq3 A) + Real.sqrt (hsNormSq3 B) := by
  have hA := hsNormSq3_nonneg A
  have hB := hsNormSq3_nonneg B
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : (∑ p : Q3 × Q3, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤ hsNormSq3 A * hsNormSq3 B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Q3 × Q3))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simpa [hsNormSq3, Fintype.sum_prod_type] using h
  have hcs_rt : ∑ p : Q3 × Q3, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤
      Real.sqrt (hsNormSq3 A) * Real.sqrt (hsNormSq3 B) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : hsNormSq3 (A + B) ≤
      hsNormSq3 A + hsNormSq3 B + 2 * ∑ p : Q3 × Q3, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    have h1 : hsNormSq3 (A + B) = ∑ p : Q3 × Q3, ‖A p.1 p.2 + B p.1 p.2‖ ^ 2 := by
      simp [hsNormSq3, Fintype.sum_prod_type]
    rw [h1]
    calc ∑ p : Q3 × Q3, ‖A p.1 p.2 + B p.1 p.2‖ ^ 2
        ≤ ∑ p : Q3 × Q3, (‖A p.1 p.2‖ + ‖B p.1 p.2‖) ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = hsNormSq3 A + hsNormSq3 B + 2 * ∑ p : Q3 × Q3, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, hsNormSq3,
            Fintype.sum_prod_type]
          ring_nf
  have hsq : (Real.sqrt (hsNormSq3 A) + Real.sqrt (hsNormSq3 B)) ^ 2 =
      hsNormSq3 A + hsNormSq3 B + 2 * (Real.sqrt (hsNormSq3 A) * Real.sqrt (hsNormSq3 B)) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  linarith

private lemma pauli1_herm_ssn (a : Fin 4) (x y : Bool) :
    star (pauli1 a y x) = pauli1 a x y := by
  fin_cases a <;> cases x <;> cases y <;> simp [pauli1]

private lemma pauli1_complete_ssn (i j i' j' : Bool) :
    (∑ a : Fin 4, star (pauli1 a i j) * pauli1 a i' j') =
      if i = i' ∧ j = j' then 2 else 0 := by
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

private lemma pauli1_ortho_ssn (a b : Fin 4) :
    (∑ x : Bool, ∑ y : Bool, star (pauli1 a x y) * pauli1 b x y) =
      if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1] <;> norm_num

private lemma pauli1_mul_self_ssn (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases a <;> cases x <;> cases y <;> simp [pauli1]

private lemma pauli1_Y_conj_trans (a : Fin 4) (x y : Bool) :
    (pauli1 2 * pauli1 a * pauli1 2) y x =
      (if a = 0 then (1 : ℂ) else -1) * pauli1 a x y := by
  simp only [Matrix.mul_apply]
  fin_cases a <;> cases x <;> cases y <;> simp [pauli1]

lemma pauli3_hermitian (w : W3) : (pauli3 w)ᴴ = pauli3 w := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold pauli3
  rw [star_prod]
  exact Finset.prod_congr rfl fun k _ => pauli1_herm_ssn (w k) (x k) (y k)

lemma pauli3_zero : pauli3 (fun _ => 0) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [pauli3, pauli1]
  · simp only [pauli3, Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ k : Fin 3, x k ≠ y k := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])

lemma pauli3_trace_real_of_hermitian (w : W3) (L : M3) (hLH : Lᴴ = L) :
    ((pauli3 w * L).trace).im = 0 := by
  have hstar : star (pauli3 w * L).trace = (pauli3 w * L).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hLH, pauli3_hermitian,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

lemma pauli3_norm_sq_eq_re_sq (w : W3) (L : M3) (hLH : Lᴴ = L) :
    ‖(pauli3 w * L).trace‖ ^ 2 = ((pauli3 w * L).trace).re ^ 2 := by
  have him := pauli3_trace_real_of_hermitian w L hLH
  rw [Complex.sq_norm, Complex.normSq_apply, him]; ring

lemma pauli3_ortho (w₁ w₂ : W3) :
    (pauli3 w₁ * pauli3 w₂).trace = if w₁ = w₂ then 8 else 0 := by
  have htr : (pauli3 w₁ * pauli3 w₂).trace = hsInner3 (pauli3 w₁) (pauli3 w₂) := by
    rw [hsInner3_eq_trace, pauli3_hermitian]
  rw [htr]
  let e : Q3 × Q3 ≃ (Fin 3 → Bool × Bool) :=
    { toFun := fun p k => (p.1 k, p.2 k)
      invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : hsInner3 (pauli3 w₁) (pauli3 w₂) =
      ∑ xy : Fin 3 → Bool × Bool,
        ∏ k : Fin 3, star (pauli1 (w₁ k) (xy k).1 (xy k).2) *
          pauli1 (w₂ k) (xy k).1 (xy k).2 := by
    unfold hsInner3 pauli3
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
    rfl
  have h2 : (∑ xy : Fin 3 → Bool × Bool,
        ∏ k : Fin 3, star (pauli1 (w₁ k) (xy k).1 (xy k).2) *
          pauli1 (w₂ k) (xy k).1 (xy k).2) =
      ∏ k : Fin 3, ∑ p : Bool × Bool,
        star (pauli1 (w₁ k) p.1 p.2) * pauli1 (w₂ k) p.1 p.2 :=
    (Fintype.prod_sum (fun k (p : Bool × Bool) =>
      star (pauli1 (w₁ k) p.1 p.2) * pauli1 (w₂ k) p.1 p.2)).symm
  rw [h1, h2]
  have hfac : ∀ k : Fin 3,
      (∑ p : Bool × Bool, star (pauli1 (w₁ k) p.1 p.2) * pauli1 (w₂ k) p.1 p.2) =
        if w₁ k = w₂ k then (2 : ℂ) else 0 := fun k => by
    rw [Fintype.sum_prod_type]
    exact pauli1_ortho_ssn (w₁ k) (w₂ k)
  simp_rw [hfac]
  by_cases heq : w₁ = w₂
  · subst heq; simp; norm_num
  · simp only [heq, ↓reduceIte]
    have hex : ∃ k : Fin 3, w₁ k ≠ w₂ k := by
      by_contra h; push Not at h; exact heq (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma pauli3_parseval (A : M3) :
    ∑ w : W3, ‖(pauli3 w * A).trace‖ ^ 2 = 8 * hsNormSq3 A := by
  have hC : ((∑ w : W3, ‖(pauli3 w * A).trace‖ ^ 2 : ℝ) : ℂ) = ((8 * hsNormSq3 A : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ w : W3, ((‖(pauli3 w * A).trace‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : Q3, ∑ y : Q3, ∑ x' : Q3, ∑ y' : Q3,
          (star (pauli3 w x y) * pauli3 w x' y') * (A x y * star (A x' y')) := fun w => by
      have ht : (pauli3 w * A).trace = hsInner3 (pauli3 w) A := by
        rw [hsInner3_eq_trace, pauli3_hermitian]
      rw [ht, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      unfold hsInner3
      simp only [star_sum, star_mul, star_star]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring
    have h1 : ∑ w : W3, ((‖(pauli3 w * A).trace‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : W3, ∑ x : Q3, ∑ y : Q3, ∑ x' : Q3, ∑ y' : Q3,
          (star (pauli3 w x y) * pauli3 w x' y') * (A x y * star (A x' y')) :=
      Finset.sum_congr rfl fun w _ => hterm w
    rw [h1, Finset.sum_comm]
    have hswap : ∀ x : Q3,
        ∑ w : W3, ∑ y : Q3, ∑ x' : Q3, ∑ y' : Q3,
          (star (pauli3 w x y) * pauli3 w x' y') * (A x y * star (A x' y')) =
        ∑ y : Q3, ∑ x' : Q3, ∑ y' : Q3,
          (∑ w : W3, star (pauli3 w x y) * pauli3 w x' y') * (A x y * star (A x' y')) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => (Finset.sum_mul _ _ _).symm
    simp_rw [hswap]
    have hcomp : ∀ x y x' y' : Q3,
        (∑ w : W3, star (pauli3 w x y) * pauli3 w x' y') =
          if x = x' ∧ y = y' then (8 : ℂ) else 0 := fun x y x' y' => by
      have hprod : ∀ w : W3, star (pauli3 w x y) * pauli3 w x' y' =
          ∏ k : Fin 3, star (pauli1 (w k) (x k) (y k)) * pauli1 (w k) (x' k) (y' k) := fun w => by
        unfold pauli3; rw [star_prod, ← Finset.prod_mul_distrib]
      simp_rw [hprod]
      have hpf : (∑ w : W3, ∏ k : Fin 3,
          star (pauli1 (w k) (x k) (y k)) * pauli1 (w k) (x' k) (y' k)) =
          ∏ k : Fin 3, ∑ a : Fin 4,
            star (pauli1 a (x k) (y k)) * pauli1 a (x' k) (y' k) :=
        (Fintype.prod_sum (fun k (a : Fin 4) =>
          star (pauli1 a (x k) (y k)) * pauli1 a (x' k) (y' k))).symm
      rw [hpf]
      simp_rw [pauli1_complete_ssn]
      by_cases hxy : x = x' ∧ y = y'
      · rcases hxy with ⟨rfl, rfl⟩; simp; norm_num
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin 3, ¬(x k = x' k ∧ y k = y' k) := by
          by_contra hall; push Not at hall
          exact hxy ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp_rw [hcomp]
    have heval : ∀ x y : Q3,
        ∑ x' : Q3, ∑ y' : Q3, (if x = x' ∧ y = y' then (8 : ℂ) else 0) * (A x y * star (A x' y')) =
          8 * (star (A x y) * A x y) := fun x y => by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [mul_comm]
        · intro y' _ hy'; simp [Ne.symm hy']
        · intro h; exact absurd (Finset.mem_univ y) h
      · intro x' _ hx'; simp [Ne.symm hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [heval]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hsInner3_self, hsInner3]
    simp only [Finset.mul_sum]
  exact_mod_cast hC

lemma A_sec3_sum (L : M3) :
    A_sec3 0 L + A_sec3 1 L + A_sec3 2 L + A_sec3 3 L = 8 * hsNormSq3 L := by
  have hpart : ∑ k ∈ Finset.range 4, A_sec3 k L = ∑ w : W3, ‖(pauli3 w * L).trace‖ ^ 2 := by
    unfold A_sec3
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      refine ⟨pauliWeight3 w, ?_, rfl⟩
      unfold pauliWeight3
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun k : Fin 3 => w k ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hpart
  linarith [pauli3_parseval L]

lemma A_sec3_nonneg (k : ℕ) (L : M3) : 0 ≤ A_sec3 k L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma A_sec3_3_eq_L3_normSq (L : M3) (hLH : Lᴴ = L) :
    A_sec3 3 L = ∑ u : W3Pure, (L3_vec L u) ^ 2 := by
  unfold A_sec3 L3_vec
  symm
  refine Finset.sum_bij (fun u _ => pureToW3 u) ?_ ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold pauliWeight3 pureToW3
    have hfilt : Finset.univ.filter (fun k : Fin 3 => (u k).succ ≠ 0) = Finset.univ := by
      ext k; simp [Fin.succ_ne_zero]
    rw [hfilt]; simp
  · intro u₁ _ u₂ _ h
    funext k
    exact Fin.succ_injective _ (congr_fun h k)
  · intro w hw
    have hcard : (Finset.univ.filter (fun k : Fin 3 => w k ≠ 0)).card = 3 :=
      (Finset.mem_filter.mp hw).2
    have hall : ∀ k : Fin 3, w k ≠ 0 := by
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun k : Fin 3 => w k ≠ 0) Finset.univ)
        (by rw [hcard, Finset.card_fin])
      intro k
      have hk : k ∈ Finset.univ.filter (fun k : Fin 3 => w k ≠ 0) := by rw [heq]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    refine ⟨fun k => (w k).pred (hall k), Finset.mem_univ _, ?_⟩
    funext k; simp [pureToW3]
  · intro u _
    exact (pauli3_norm_sq_eq_re_sq (pureToW3 u) L hLH).symm

lemma L3_distSq_le_8_hsNormSq (A B : M3) (hAH : Aᴴ = A) (hBH : Bᴴ = B) (a : ℝ) :
    L3_distSq A B a ≤ 8 * hsNormSq3 (A - (a : ℂ) • B) := by
  have hH : (A - (a : ℂ) • B)ᴴ = A - (a : ℂ) • B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hAH, hBH, Complex.star_def,
      Complex.conj_ofReal]
  have heq : L3_distSq A B a = A_sec3 3 (A - (a : ℂ) • B) := by
    rw [A_sec3_3_eq_L3_normSq _ hH]
    unfold L3_distSq L3_vec
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [heq]
  have hsum := A_sec3_sum (A - (a : ℂ) • B)
  have h0 := A_sec3_nonneg 0 (A - (a : ℂ) • B)
  have h1 := A_sec3_nonneg 1 (A - (a : ℂ) • B)
  have h2 := A_sec3_nonneg 2 (A - (a : ℂ) • B)
  linarith

lemma Y3_herm : Y3ᴴ = Y3 := pauli3_hermitian _

lemma Y3_skew : Y3ᵀ = -Y3 := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Y3, pauli3]
  have h1 : ∀ k : Fin 3, pauli1 2 (y k) (x k) = -pauli1 2 (x k) (y k) := fun k => by
    cases x k <;> cases y k <;> simp [pauli1]
  simp_rw [h1, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma Y3_mul_self : Y3 * Y3 = 1 := by
  ext x y
  simp only [Y3, pauli3, Matrix.mul_apply, Matrix.one_apply]
  have hprod : ∑ z : Q3, (∏ k : Fin 3, pauli1 2 (x k) (z k)) * (∏ k : Fin 3, pauli1 2 (z k) (y k)) =
      ∏ k : Fin 3, ∑ b : Bool, pauli1 2 (x k) b * pauli1 2 b (y k) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun k b => pauli1 2 (x k) b * pauli1 2 b (y k)).symm
  rw [hprod]
  have hfac : ∀ k : Fin 3, ∑ b : Bool, pauli1 2 (x k) b * pauli1 2 b (y k) =
      if x k = y k then 1 else 0 := fun k => by
    have h := congr_fun (congr_fun (pauli1_mul_self_ssn 2) (x k)) (y k)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin 3, x k ≠ y k := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma spinFlip3_proj (S : M3) (hSH : Sᴴ = S) (hS2 : S * S = S) :
    (spinFlip3 S)ᴴ = spinFlip3 S ∧ spinFlip3 S * spinFlip3 S = spinFlip3 S ∧
    (spinFlip3 S).trace = S.trace := by
  refine ⟨?_, ?_, ?_⟩
  · unfold spinFlip3
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Y3_herm, Matrix.mul_assoc]
    have hST : (Sᵀ)ᴴ = Sᵀ := by
      ext x y
      have h := congr_fun (congr_fun hSH y) x
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    rw [hST]
  · unfold spinFlip3
    calc Y3 * Sᵀ * Y3 * (Y3 * Sᵀ * Y3)
        = Y3 * Sᵀ * (Y3 * Y3) * Sᵀ * Y3 := by simp only [Matrix.mul_assoc]
      _ = Y3 * (Sᵀ * Sᵀ) * Y3 := by rw [Y3_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Y3 * (S * S)ᵀ * Y3 := by rw [Matrix.transpose_mul]
      _ = Y3 * Sᵀ * Y3 := by rw [hS2]
  · unfold spinFlip3
    rw [Matrix.trace_mul_cycle, Y3_mul_self, Matrix.one_mul, Matrix.trace_transpose]

lemma spinFlip3_pauli3_trace (w : W3) (L : M3) :
    (pauli3 w * spinFlip3 L).trace = (-1 : ℂ) ^ (pauliWeight3 w) * (pauli3 w * L).trace := by
  have hY : (Y3 * pauli3 w * Y3)ᵀ = (-1 : ℂ) ^ (pauliWeight3 w) • pauli3 w := by
    ext x y
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Y3, pauli3,
      Matrix.mul_apply]
    have hstep : ∑ z₁ : Q3, (∑ z₂ : Q3, (∏ k : Fin 3, pauli1 2 (y k) (z₂ k)) *
          (∏ k : Fin 3, pauli1 (w k) (z₂ k) (z₁ k))) * (∏ k : Fin 3, pauli1 2 (z₁ k) (x k)) =
        ∏ k : Fin 3, (pauli1 2 * pauli1 (w k) * pauli1 2) (y k) (x k) := by
      have hmid : ∀ z₁ : Q3,
          (∑ z₂ : Q3, (∏ k : Fin 3, pauli1 2 (y k) (z₂ k)) *
            (∏ k : Fin 3, pauli1 (w k) (z₂ k) (z₁ k))) =
          ∏ k : Fin 3, (pauli1 2 * pauli1 (w k)) (y k) (z₁ k) := fun z₁ => by
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun k b => pauli1 2 (y k) b * pauli1 (w k) b (z₁ k)).symm
      simp_rw [hmid, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun k b => (pauli1 2 * pauli1 (w k)) (y k) b * pauli1 2 b (x k)).symm
    rw [hstep]
    simp_rw [pauli1_Y_conj_trans, Finset.prod_mul_distrib]
    congr 1
    have hprod : (∏ k : Fin 3, if w k = 0 then (1 : ℂ) else -1) =
        (-1 : ℂ) ^ (pauliWeight3 w) := by
      unfold pauliWeight3
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    exact hprod
  unfold spinFlip3
  calc (pauli3 w * (Y3 * Lᵀ * Y3)).trace
      = (Y3 * pauli3 w * Y3 * Lᵀ).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
    _ = ((Y3 * pauli3 w * Y3)ᵀ * L).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
    _ = (-1 : ℂ) ^ (pauliWeight3 w) * (pauli3 w * L).trace := by
        rw [hY, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma odd_energy_eq_proj (S : M3) (hSH : Sᴴ = S) (hS2 : S * S = S) :
    A_sec3 1 S + A_sec3 3 S = 4 * S.trace.re - 4 * (S * spinFlip3 S).trace.re := by
  have hpar := pauli3_parseval (S - spinFlip3 S)
  have hterm : ∀ w : W3, ‖(pauli3 w * (S - spinFlip3 S)).trace‖ ^ 2 =
      if pauliWeight3 w = 1 ∨ pauliWeight3 w = 3 then 4 * ‖(pauli3 w * S).trace‖ ^ 2 else 0 := by
    intro w
    rw [Matrix.mul_sub, Matrix.trace_sub, spinFlip3_pauli3_trace]
    have hlt : pauliWeight3 w < 4 := by
      unfold pauliWeight3
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun k : Fin 3 => w k ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    interval_cases hwt : pauliWeight3 w
    · simp
    · simp only [pow_one, neg_mul, one_mul, sub_neg_eq_add, true_or, ↓reduceIte]
      have h2 : (pauli3 w * S).trace + (pauli3 w * S).trace = 2 * (pauli3 w * S).trace := by ring
      rw [h2, norm_mul, Complex.norm_ofNat]; ring
    · simp
    · simp only [or_true, ↓reduceIte]
      have h2 : (pauli3 w * S).trace - (-1 : ℂ) ^ 3 * (pauli3 w * S).trace =
          2 * (pauli3 w * S).trace := by ring
      rw [h2, norm_mul, Complex.norm_ofNat]; ring
  simp_rw [hterm] at hpar
  have hsum_odd : ∑ w : W3, (if pauliWeight3 w = 1 ∨ pauliWeight3 w = 3 then
      4 * ‖(pauli3 w * S).trace‖ ^ 2 else 0) = 4 * (A_sec3 1 S + A_sec3 3 S) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1 ∨ pauliWeight3 w = 3) =
        Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1) ∪
        Finset.univ.filter (fun w : W3 => pauliWeight3 w = 3) := by
      ext w; simp
    rw [hfilt, Finset.sum_union]
    · simp only [← Finset.mul_sum, A_sec3]; ring
    · rw [Finset.disjoint_left]; intro w h1 h3
      have h1' := (Finset.mem_filter.mp h1).2
      have h3' := (Finset.mem_filter.mp h3).2
      omega
  have ⟨hSFH, hSF2, hSFtr⟩ := spinFlip3_proj S hSH hS2
  have hhs : hsNormSq3 (S - spinFlip3 S) = 2 * S.trace.re - 2 * (S * spinFlip3 S).trace.re := by
    rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, hSH, hSFH]
    have hexp : (S - spinFlip3 S) * (S - spinFlip3 S) =
        S + spinFlip3 S - S * spinFlip3 S - spinFlip3 S * S := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS2, hSF2]; abel
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hSFtr,
      Matrix.trace_mul_comm (spinFlip3 S) S]
    simp only [Complex.sub_re, Complex.add_re]; ring
  linarith

lemma weight2_energy_eq_rank4 (S : M3) (hSH : Sᴴ = S) (hS2 : S * S = S) (hS4 : S.trace = 4) :
    A_sec3 2 S = 4 * (S * spinFlip3 S).trace.re := by
  have hpar := pauli3_parseval (S + spinFlip3 S - 1)
  have hterm : ∀ w : W3, ‖(pauli3 w * (S + spinFlip3 S - 1)).trace‖ ^ 2 =
      if pauliWeight3 w = 2 then 4 * ‖(pauli3 w * S).trace‖ ^ 2 else 0 := by
    intro w
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_one,
      spinFlip3_pauli3_trace]
    have hlt : pauliWeight3 w < 4 := by
      unfold pauliWeight3
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun k : Fin 3 => w k ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    have htr_w : (pauli3 w).trace = if pauliWeight3 w = 0 then 8 else 0 := by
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
    interval_cases hwt : pauliWeight3 w
    · have hw0 : w = fun _ => 0 := by
        unfold pauliWeight3 at hwt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hwt
        funext k; by_contra hk; exact hwt (Finset.mem_univ k) hk
      subst hw0
      simp [pauli3_zero, hS4]; norm_num
    · simp [htr_w]
    · simp only [htr_w, OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero]
      have h2 : (pauli3 w * S).trace + (-1 : ℂ) ^ 2 * (pauli3 w * S).trace =
          2 * (pauli3 w * S).trace := by ring
      rw [h2, norm_mul, Complex.norm_ofNat]; ring
    · simp only [htr_w, OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero]
      have h0 : (pauli3 w * S).trace + (-1 : ℂ) ^ 3 * (pauli3 w * S).trace = 0 := by ring
      rw [h0]; simp
  simp_rw [hterm] at hpar
  have hsum2 : ∑ w : W3, (if pauliWeight3 w = 2 then 4 * ‖(pauli3 w * S).trace‖ ^ 2 else 0) =
      4 * A_sec3 2 S := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]; rfl
  have ⟨hSFH, hSF2, hSFtr⟩ := spinFlip3_proj S hSH hS2
  have hhs : hsNormSq3 (S + spinFlip3 S - 1) = 2 * (S * spinFlip3 S).trace.re := by
    rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hSH, hSFH,
      Matrix.conjTranspose_one]
    have hexp : (S + spinFlip3 S - 1) * (S + spinFlip3 S - 1) =
        1 + S * spinFlip3 S + spinFlip3 S * S - S - spinFlip3 S := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hS2, hSF2]
      abel
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      hSFtr, hS4, Matrix.trace_mul_comm (spinFlip3 S) S]
    have htr1 : (1 : M3).trace = 8 := by simp [Matrix.trace]
    rw [htr1]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]; ring
  linarith

lemma rank1_proj_eq_outer (R : M3) (hRH : Rᴴ = R) (hR2 : R * R = R) (hR1 : R.trace = 1) :
    ∃ ψ : Q3 → ℂ, vecNormSq ψ = 1 ∧ R = outer3 ψ := by
  have hex : ∃ x0 : Q3, R x0 x0 ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : R.trace = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hall]
    rw [hR1] at h0; norm_num at h0
  rcases hex with ⟨x0, hx0⟩
  have hdiag : R x0 x0 = (∑ y : Q3, ‖R y x0‖ ^ 2 : ℝ) := by
    have h := congr_fun (congr_fun hR2 x0) x0
    rw [Matrix.mul_apply] at h
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hhy := congr_fun (congr_fun hRH x0) y
    rw [Matrix.conjTranspose_apply] at hhy
    rw [← hhy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hpos : 0 < (R x0 x0).re := by
    have hre : (R x0 x0).re = ∑ y : Q3, ‖R y x0‖ ^ 2 := by rw [hdiag, Complex.ofReal_re]
    have hnn : 0 ≤ ∑ y : Q3, ‖R y x0‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases lt_or_eq_of_le hnn with hlt | heq
    · linarith
    · exfalso; apply hx0; rw [hdiag, ← heq]; simp
  let s := Real.sqrt (R x0 x0).re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let ψ : Q3 → ℂ := fun y => R y x0 / (s : ℂ)
  have hψ1 : vecNormSq ψ = 1 := by
    unfold vecNormSq
    have hre : (R x0 x0).re = ∑ y : Q3, ‖R y x0‖ ^ 2 := by rw [hdiag, Complex.ofReal_re]
    have hterm : ∀ y : Q3, ‖ψ y‖ ^ 2 = ‖R y x0‖ ^ 2 / (R x0 x0).re := fun y => by
      dsimp only [ψ]
      rw [norm_div, Complex.norm_of_nonneg (le_of_lt hs_pos), div_pow, Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hterm, ← Finset.sum_div, ← hre]
    exact div_self (ne_of_gt hpos)
  refine ⟨ψ, hψ1, ?_⟩
  let Q := outer3 ψ
  have hQH : Qᴴ = Q := by
    ext x y; simp [Q, outer3, Matrix.conjTranspose_apply, mul_comm]
  have hQ2 : Q * Q = Q := by
    ext x y
    simp only [Q, outer3, Matrix.mul_apply, Matrix.of_apply]
    have hsum : ∑ z : Q3, ψ x * star (ψ z) * (ψ z * star (ψ y)) =
        (ψ x * star (ψ y)) * ∑ z : Q3, star (ψ z) * ψ z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsum]
    have h1 : ∑ z : Q3, star (ψ z) * ψ z = 1 := by
      have h : ∑ z : Q3, star (ψ z) * ψ z = (vecNormSq ψ : ℂ) := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h, hψ1]; simp
    rw [h1, mul_one]
  have hQtr : Q.trace = 1 := by
    simp only [Q, outer3, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    have h : ∑ x : Q3, ψ x * star (ψ x) = (vecNormSq ψ : ℂ) := by
      unfold vecNormSq; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h, hψ1]; simp
  have hRQ : R * Q = Q := by
    ext x y
    simp only [Q, outer3, Matrix.mul_apply, Matrix.of_apply, ψ]
    have hsum : ∑ z : Q3, R x z * (R z x0 / (s : ℂ) * star (R y x0 / (s : ℂ))) =
        (∑ z : Q3, R x z * R z x0) / (s : ℂ) * star (R y x0 / (s : ℂ)) := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsum]
    have hRx : ∑ z : Q3, R x z * R z x0 = R x x0 := by
      have h := congr_fun (congr_fun hR2 x) x0
      simpa [Matrix.mul_apply] using h
    rw [hRx]
  have hQR : Q * R = Q := by
    have h := congr_arg Matrix.conjTranspose hRQ
    rw [Matrix.conjTranspose_mul, hRH, hQH] at h
    exact h
  have hzero : hsNormSq3 (R - Q) = 0 := by
    rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, hRH, hQH]
    have hexp : (R - Q) * (R - Q) = R - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hR2, hQ2, hRQ, hQR]; abel
    rw [hexp, Matrix.trace_sub, hR1, hQtr]; simp
  exact sub_eq_zero.mp ((hsNormSq3_eq_zero_iff _).mp hzero)

lemma rank1_spinFlip_zero (R : M3) (hRH : Rᴴ = R) (hR2 : R * R = R) (hR1 : R.trace = 1) :
    (R * spinFlip3 R).trace = 0 ∧ A_sec3 3 R = 4 - A_sec3 1 R := by
  rcases rank1_proj_eq_outer R hRH hR2 hR1 with ⟨ψ, _, hRout⟩
  have htr0 : (R * spinFlip3 R).trace = 0 := by
    have hquad : ∑ p : Q3, ∑ q : Q3, star (ψ p) * Y3 p q * star (ψ q) = 0 := by
      have hneg : ∑ p : Q3, ∑ q : Q3, star (ψ p) * Y3 p q * star (ψ q) =
          -(∑ p : Q3, ∑ q : Q3, star (ψ p) * Y3 p q * star (ψ q)) := by
        calc ∑ p : Q3, ∑ q : Q3, star (ψ p) * Y3 p q * star (ψ q)
            = ∑ q : Q3, ∑ p : Q3, star (ψ p) * Y3 p q * star (ψ q) := Finset.sum_comm
          _ = ∑ q : Q3, ∑ p : Q3, -(star (ψ q) * Y3 q p * star (ψ p)) := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              have hsk := congr_fun (congr_fun Y3_skew q) p
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
              rw [hsk]; ring
          _ = -(∑ q : Q3, ∑ p : Q3, star (ψ q) * Y3 q p * star (ψ p)) := by
              simp only [Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * (∑ p : Q3, ∑ q : Q3, star (ψ p) * Y3 p q * star (ψ q)) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hRYR : R * Y3 * Rᵀ = 0 := by
      ext x p
      simp only [hRout, outer3, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.zero_apply]
      calc ∑ q : Q3, (∑ r : Q3, ψ x * star (ψ r) * Y3 r q) * (ψ p * star (ψ q))
          = ∑ q : Q3, ∑ r : Q3, ψ x * ψ p * (star (ψ r) * Y3 r q * star (ψ q)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Q3, ∑ q : Q3, ψ x * ψ p * (star (ψ r) * Y3 r q * star (ψ q)) := Finset.sum_comm
        _ = ψ x * ψ p * (∑ r : Q3, ∑ q : Q3, star (ψ r) * Y3 r q * star (ψ q)) := by
            simp only [← Finset.mul_sum]
        _ = 0 := by rw [hquad, mul_zero]
    have hprod0 : R * spinFlip3 R = 0 := by
      unfold spinFlip3
      calc R * (Y3 * Rᵀ * Y3) = (R * Y3 * Rᵀ) * Y3 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hRYR, Matrix.zero_mul]
    rw [hprod0, Matrix.trace_zero]
  have hodd := odd_energy_eq_proj R hRH hR2
  rw [hR1, htr0] at hodd
  simp only [Complex.one_re, Complex.zero_re] at hodd
  exact ⟨htr0, by linarith⟩

/-! ## Section 1: Exact Slack Identities and Leakage Bound Eq. (3) -/

/-- **Section 1 exact constants and slack identities (Eqs. (1)–(2))**:
1. Exact values `a = 89/259`, `M' = 9036243/323750`, `C₁ = 255/16 > 0`, `C₂ = 7157/2072 > 0`,
   `0 < a < 1/2`, and `(0, 5)` bound `36 - 4 b - c < M'`.
2. **Eq. (1)** for `(r, s) = (1, 4)`: retaining all slacks yields
   `M - Ψ ≥ C₁ z² + K (d_R - 1) + (p + c) dist3Sq + (C_max - C)`.
3. **Eq. (2)** for `(r, s) = (2, 3)`: retaining all slacks yields
   `M - Ψ ≥ C₂ z² + K (d_S - 1 + 2 z²) + (p + c) dist3Sq + (C_max - C)`. -/
theorem sec1_slack_identities :
    (a_ssn = 89 / 259 ∧ M_prime = 9036243 / 323750 ∧
     C1_ssn = 255 / 16 ∧ C2_ssn = 7157 / 2072 ∧
     0 < a_ssn ∧ a_ssn < 1 / 2 ∧ 0 < C1_ssn ∧ 0 < C2_ssn ∧
     36 - 4 * b_rw - c_rw < M_prime) ∧
    (∀ (Ψ z oS dR dist3Sq cross : ℝ),
      let Cmax := 8 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 2 * b_rw * 4
      oS ≤ 16 - 8 * z ^ 2 →
      Ψ ≤ 9 - b_rw * (7 + 16) + p_rw * (4 + oS) + cross - K_rw * dR - (p_rw + c_rw) * dist3Sq →
      M_rw - Ψ ≥ C1_ssn * z ^ 2 + K_rw * (dR - 1) + (p_rw + c_rw) * dist3Sq + (Cmax - cross)) ∧
    (∀ (Ψ z oR oS dS dist3Sq cross : ℝ),
      let Cmax := 16 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 2 * b_rw * 6
      oR ≤ 8 → oS ≤ 12 - 8 * z ^ 2 →
      Ψ ≤ 1 - b_rw * (12 + 15) + p_rw * (oR + oS) + cross - K_rw * dS - (p_rw + c_rw) * dist3Sq →
      M_rw - Ψ ≥ C2_ssn * z ^ 2 + K_rw * (dS - 1 + 2 * z ^ 2) +
        (p_rw + c_rw) * dist3Sq + (Cmax - cross)) := by
  have hsqrt : ∀ z : ℝ, Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2) ≤ 1 + (b_rw ^ 2 - 1) * z ^ 2 / 2 := by
    intro z
    have hnn : 0 ≤ (b_rw ^ 2 - 1) * z ^ 2 := by unfold b_rw; nlinarith [sq_nonneg z]
    have hsq : 1 + (b_rw ^ 2 - 1) * z ^ 2 ≤ (1 + (b_rw ^ 2 - 1) * z ^ 2 / 2) ^ 2 := by
      nlinarith [sq_nonneg ((b_rw ^ 2 - 1) * z ^ 2)]
    calc Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)
        ≤ Real.sqrt ((1 + (b_rw ^ 2 - 1) * z ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + (b_rw ^ 2 - 1) * z ^ 2 / 2 := Real.sqrt_sq (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold a_ssn M_prime C1_ssn C2_ssn M_rw K_rw p_rw b_rw c_rw eps_ssn
    norm_num
  · intro Ψ z oS dR dist3Sq cross Cmax hoS hΨ
    have hsq := hsqrt z
    dsimp only [Cmax]
    unfold M_rw C1_ssn K_rw p_rw b_rw c_rw at *
    nlinarith
  · intro Ψ z oR oS dS dist3Sq cross Cmax hoR hoS hΨ
    have hsq := hsqrt z
    dsimp only [Cmax]
    unfold M_rw C2_ssn K_rw p_rw b_rw c_rw at *
    nlinarith

set_option maxHeartbeats 600000 in
/-- **Section 1 matrix-level leakage bound Eq. (3)**:
For orthogonal projectors `R, S` on three qubits of ranks `r, s` with `t² = ‖(I - S) R‖_F²` and
principal-cosine bound `‖spinFlip3(S) S v‖₂ ≤ z ‖v‖₂`:
1. `Tr(R S) = r - t²`.
2. `√(Tr(R spinFlip3(S))) ≤ z √r + t`.
3. Under the cross-term lower bound `C ≥ 8 r (b + 1) - 2 b r s - ε`,
   `(3 - b) t² ≤ ε / 8 + 2 r (b - 1) z²`. -/
theorem sec1_leakage_bound_eq3 (R S : M3) (r s z : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hRr : R.trace = (r : ℂ)) (hr : 0 ≤ r)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hz : 0 ≤ z)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v) :
    let t := Real.sqrt (hsNormSq3 ((1 - S) * R))
    (R * S).trace.re = r - t ^ 2 ∧
    0 ≤ (R * spinFlip3 S).trace.re ∧
    Real.sqrt ((R * spinFlip3 S).trace.re) ≤ z * Real.sqrt r + t ∧
    (8 * r * (b_rw + 1) - 2 * b_rw * r * s - eps_ssn ≤
        8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
          2 * b_rw * r * s →
      (3 - b_rw) * t ^ 2 ≤ eps_ssn / 8 + 2 * r * (b_rw - 1) * z ^ 2) := by
  intro t
  have ht2 : t ^ 2 = hsNormSq3 ((1 - S) * R) := Real.sq_sqrt (hsNormSq3_nonneg _)
  have h1S_H : (1 - S)ᴴ = 1 - S := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSH]
  have h1S_2 : (1 - S) * (1 - S) = 1 - S := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS2]; abel
  have htrRS : (R * S).trace.re = r - t ^ 2 := by
    rw [ht2, hsNormSq3_eq_trace_re, Matrix.conjTranspose_mul, hRH, h1S_H]
    have hmul : R * (1 - S) * ((1 - S) * R) = R * ((1 - S) * (1 - S)) * R := by
      simp only [Matrix.mul_assoc]
    rw [hmul, h1S_2, Matrix.trace_mul_cycle, hR2, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, hRr, Complex.sub_re, Complex.ofReal_re]
    ring
  have ⟨hSFH, hSF2, _⟩ := spinFlip3_proj S hSH hS2
  have htrSF : hsNormSq3 (spinFlip3 S * R) = (R * spinFlip3 S).trace.re := by
    rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_mul, hRH, hSFH]
    have hmul : R * spinFlip3 S * (spinFlip3 S * R) = R * (spinFlip3 S * spinFlip3 S) * R := by
      simp only [Matrix.mul_assoc]
    rw [hmul, hSF2, Matrix.trace_mul_cycle, hR2]
  have hSF_nn : 0 ≤ (R * spinFlip3 S).trace.re := by
    rw [← htrSF]; exact hsNormSq3_nonneg _
  have hsplit : spinFlip3 S * R = spinFlip3 S * (S * R) + spinFlip3 S * ((1 - S) * R) := by
    rw [← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hpart1 : hsNormSq3 (spinFlip3 S * (S * R)) ≤ z ^ 2 * r := by
    have hcol : ∀ y : Q3, ∑ x : Q3, ‖(spinFlip3 S * (S * R)) x y‖ ^ 2 ≤
        z ^ 2 * ∑ x : Q3, ‖R x y‖ ^ 2 := fun y => by
      have heq : (fun x => (spinFlip3 S * (S * R)) x y) =
          (spinFlip3 S).mulVec (S.mulVec (fun k => R k y)) := by
        funext x
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      have h := hop (fun k => R k y)
      unfold vecNormSq at h
      rw [← heq] at h
      exact h
    have hRhs : hsNormSq3 R = r := by
      rw [hsNormSq3_eq_trace_re, hRH, hR2, hRr, Complex.ofReal_re]
    calc hsNormSq3 (spinFlip3 S * (S * R))
        = ∑ y : Q3, ∑ x : Q3, ‖(spinFlip3 S * (S * R)) x y‖ ^ 2 := by
          unfold hsNormSq3; rw [Finset.sum_comm]
      _ ≤ ∑ y : Q3, z ^ 2 * ∑ x : Q3, ‖R x y‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
      _ = z ^ 2 * hsNormSq3 R := by rw [← Finset.mul_sum]; unfold hsNormSq3; rw [Finset.sum_comm]
      _ = z ^ 2 * r := by rw [hRhs]
  have hpart2 : hsNormSq3 (spinFlip3 S * ((1 - S) * R)) ≤ hsNormSq3 ((1 - S) * R) := by
    have hA : hsNormSq3 ((1 - spinFlip3 S) * ((1 - S) * R)) ≥ 0 := hsNormSq3_nonneg _
    have hsum : hsNormSq3 (spinFlip3 S * ((1 - S) * R)) +
        hsNormSq3 ((1 - spinFlip3 S) * ((1 - S) * R)) = hsNormSq3 ((1 - S) * R) := by
      rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re]
      have h1SF_H : (1 - spinFlip3 S)ᴴ = 1 - spinFlip3 S := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSFH]
      have h1SF_2 : (1 - spinFlip3 S) * (1 - spinFlip3 S) = 1 - spinFlip3 S := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSF2]
        abel
      have h1 : (spinFlip3 S * ((1 - S) * R))ᴴ * (spinFlip3 S * ((1 - S) * R)) =
          ((1 - S) * R)ᴴ * spinFlip3 S * ((1 - S) * R) := by
        rw [Matrix.conjTranspose_mul, hSFH]
        calc ((1 - S) * R)ᴴ * spinFlip3 S * (spinFlip3 S * ((1 - S) * R))
            = ((1 - S) * R)ᴴ * (spinFlip3 S * spinFlip3 S) * ((1 - S) * R) := by
              simp only [Matrix.mul_assoc]
          _ = ((1 - S) * R)ᴴ * spinFlip3 S * ((1 - S) * R) := by rw [hSF2]
      have h2 : ((1 - spinFlip3 S) * ((1 - S) * R))ᴴ * ((1 - spinFlip3 S) * ((1 - S) * R)) =
          ((1 - S) * R)ᴴ * (1 - spinFlip3 S) * ((1 - S) * R) := by
        rw [Matrix.conjTranspose_mul, h1SF_H]
        calc ((1 - S) * R)ᴴ * (1 - spinFlip3 S) * ((1 - spinFlip3 S) * ((1 - S) * R))
            = ((1 - S) * R)ᴴ * ((1 - spinFlip3 S) * (1 - spinFlip3 S)) * ((1 - S) * R) := by
              simp only [Matrix.mul_assoc]
          _ = ((1 - S) * R)ᴴ * (1 - spinFlip3 S) * ((1 - S) * R) := by rw [h1SF_2]
      rw [h1, h2, ← Complex.add_re, ← Matrix.trace_add]
      have hadd : ((1 - S) * R)ᴴ * spinFlip3 S * ((1 - S) * R) +
          ((1 - S) * R)ᴴ * (1 - spinFlip3 S) * ((1 - S) * R) =
          ((1 - S) * R)ᴴ * ((1 - S) * R) := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      rw [hadd]
    linarith
  have hrt : Real.sqrt ((R * spinFlip3 S).trace.re) ≤ z * Real.sqrt r + t := by
    rw [← htrSF, hsplit]
    have htri := hsNormSq3_add_le (spinFlip3 S * (S * R)) (spinFlip3 S * ((1 - S) * R))
    have hrt1 : Real.sqrt (hsNormSq3 (spinFlip3 S * (S * R))) ≤ z * Real.sqrt r := by
      calc Real.sqrt (hsNormSq3 (spinFlip3 S * (S * R)))
          ≤ Real.sqrt (z ^ 2 * r) := Real.sqrt_le_sqrt hpart1
        _ = Real.sqrt (z ^ 2) * Real.sqrt r := Real.sqrt_mul (sq_nonneg z) r
        _ = z * Real.sqrt r := by rw [Real.sqrt_sq hz]
    have hrt2 : Real.sqrt (hsNormSq3 (spinFlip3 S * ((1 - S) * R))) ≤ t :=
      Real.sqrt_le_sqrt hpart2
    linarith
  refine ⟨htrRS, hSF_nn, hrt, ?_⟩
  intro hC
  have hSF_ub : (R * spinFlip3 S).trace.re ≤ 2 * r * z ^ 2 + 2 * t ^ 2 := by
    have hsq : (R * spinFlip3 S).trace.re ≤ (z * Real.sqrt r + t) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rwa [Real.sq_sqrt hSF_nn] at h
    have h2zt : 2 * z * Real.sqrt r * t ≤ r * z ^ 2 + t ^ 2 := by
      have h := sq_nonneg (z * Real.sqrt r - t)
      have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
      nlinarith
    have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    nlinarith
  rw [htrRS] at hC
  have hb1 : 0 ≤ 8 * (b_rw - 1) := by unfold b_rw; norm_num
  have hmul : 8 * (b_rw - 1) * (R * spinFlip3 S).trace.re ≤
      8 * (b_rw - 1) * (2 * r * z ^ 2 + 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left hSF_ub hb1
  have hC' : 8 * (b_rw + 1) * t ^ 2 ≤ eps_ssn + 8 * (b_rw - 1) * (R * spinFlip3 S).trace.re := by
    have heq : 8 * ((b_rw + 1) * (r - t ^ 2) + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
        2 * b_rw * r * s - (8 * r * (b_rw + 1) - 2 * b_rw * r * s - eps_ssn) =
        eps_ssn + 8 * (b_rw - 1) * (R * spinFlip3 S).trace.re - 8 * (b_rw + 1) * t ^ 2 := by ring
    linarith [hC, heq]
  have hstep2 : 8 * (3 - b_rw) * t ^ 2 ≤ eps_ssn + 16 * r * (b_rw - 1) * z ^ 2 := by
    have heq2 : 8 * (b_rw + 1) * t ^ 2 - 8 * (b_rw - 1) * (2 * r * z ^ 2 + 2 * t ^ 2) =
        8 * (3 - b_rw) * t ^ 2 - 16 * r * (b_rw - 1) * z ^ 2 := by ring
    linarith [hC', hmul, heq2]
  linarith [hstep2]

/-! ## Section 2: Unconditional Contradiction for the (1, 4) Rank Split -/

set_option maxHeartbeats 2000000 in
/-- **Section 2 unconditional `(1, 4)` nonattainment theorem**:
For any rank-1 orthogonal projector `R` on three qubits (in its aligned 1-qubit eigenbasis where
the transverse 1-body traces vanish and the `Z_k` traces are nonnegative) and any rank-4 orthogonal
projector `S` with spin-flip operator norm at most `z ≥ 0`, the Eq. (1) slack bound and Eq. (3)
cross-term lower bound at `ε = 17/5000` are jointly inconsistent (`False`). -/
theorem sec2_rank_one_four_contradiction (R S : M3) (z : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hR1 : R.trace = 1)
    (hR_align : ∀ k : Fin 3,
      (pauli3 (oneBodyWord k 1) * R).trace = 0 ∧
      (pauli3 (oneBodyWord k 2) * R).trace = 0 ∧
      0 ≤ ((pauli3 (oneBodyWord k 3) * R).trace).re)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hS4 : S.trace = 4)
    (hz : 0 ≤ z)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v)
    (hEq1 : C1_ssn * z ^ 2 + K_rw * (A_sec3 3 R - 1) +
        (p_rw + c_rw) * L3_distSq S R a_ssn ≤ eps_ssn)
    (hCross : 8 * (b_rw + 1) - 8 * b_rw - eps_ssn ≤
        8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
          8 * b_rw) :
    False := by
  have ⟨_, hR_d⟩ := rank1_spinFlip_zero R hRH hR2 hR1
  let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * R).trace).re
  have hA1R : A_sec3 1 R = ∑ k : Fin 3, m k ^ 2 := by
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
    · refine Finset.sum_congr rfl fun k _ => ?_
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
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  have hRdiag_nn : ∀ x : Q3, 0 ≤ (R x x).re := fun x => by
    have h := congr_fun (congr_fun hR2 x) x
    rw [Matrix.mul_apply] at h
    have hre : (R x x).re = ∑ y : Q3, ‖R y x‖ ^ 2 := by
      have hC : R x x = (∑ y : Q3, ‖R y x‖ ^ 2 : ℝ) := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hhy := congr_fun (congr_fun hRH x) y
        rw [Matrix.conjTranspose_apply] at hhy
        rw [← hhy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hC, Complex.ofReal_re]
    rw [hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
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
          Finset.sum_le_sum fun x _ => by cases x k <;> simp <;> linarith [hRdiag_nn x]
      _ = 1 := hRdiag_sum
  have h1_sub_m : ∀ k : Fin 3, (1 - m k) / 2 =
      ∑ x : Q3, (if x k then (1 : ℝ) else 0) * (R x x).re := fun k => by
    have h : 1 - m k = ∑ x : Q3, (if x k then (2 : ℝ) else 0) * (R x x).re := by
      rw [← hRdiag_sum, hm_eq k, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp <;> ring
    rw [h, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp <;> ring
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
      rw [hA1R, Fin.sum_univ_three, Fin.sum_univ_three]; ring
    linarith
  have hd_ge1 : 1 ≤ A_sec3 3 R := by
    have hle1 : (R q0_3 q0_3).re ≤ 1 := by
      rw [← hRdiag_sum]
      exact Finset.single_le_sum (fun x _ => hRdiag_nn x) (Finset.mem_univ q0_3)
    linarith
  set δ : ℝ := A_sec3 3 R - 1
  have hδ_nn : 0 ≤ δ := by linarith
  have hL3_nn : 0 ≤ L3_distSq S R a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz2_ub : z ^ 2 ≤ eps_ssn / C1_ssn := by
    have hC1_pos : 0 < C1_ssn := (sec1_slack_identities.1).2.2.2.2.2.2.1
    have hK_nn : 0 ≤ K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
    have hpc_nn : 0 ≤ p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
    rw [le_div_iff₀ hC1_pos]; nlinarith
  have hδ_ub : δ ≤ eps_ssn / K_rw := by
    have hC1_nn : 0 ≤ C1_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.2.2.1
    have hK_pos : 0 < K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
    have hpc_nn : 0 ≤ p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
    rw [le_div_iff₀ hK_pos]; nlinarith [sq_nonneg z]
  have hdist_ub : L3_distSq S R a_ssn ≤ eps_ssn / (p_rw + c_rw) := by
    have hC1_nn : 0 ≤ C1_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.2.2.1
    have hK_nn : 0 ≤ K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
    have hpc_pos : 0 < p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
    rw [le_div_iff₀ hpc_pos]; nlinarith [sq_nonneg z]
  have hEq3 := (sec1_leakage_bound_eq3 R S 1 4 z hRH hR2 (by simpa using hR1) (by norm_num)
    hSH hS2 hz hop).2.2.2 (by linarith)
  set t : ℝ := Real.sqrt (hsNormSq3 ((1 - S) * R))
  have ht_ub : t ≤ 1598 / 10 ^ 5 := by
    have ht2 : t ^ 2 ≤ (1598 / 10 ^ 5 : ℝ) ^ 2 := by
      have h1 : (3 - b_rw) * t ^ 2 ≤ eps_ssn / 8 + 2 * (b_rw - 1) * (eps_ssn / C1_ssn) := by
        have hb1 : 0 ≤ b_rw - 1 := by unfold b_rw; norm_num
        nlinarith
      unfold eps_ssn C1_ssn p_rw b_rw at h1
      linarith [h1]
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt ((1598 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt ht2
      _ = 1598 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
  have hδrt_ub : Real.sqrt δ ≤ 2442 / 10 ^ 5 := by
    have h1 : δ ≤ (2442 / 10 ^ 5 : ℝ) ^ 2 := by
      unfold eps_ssn K_rw p_rw b_rw c_rw at hδ_ub; linarith
    calc Real.sqrt δ ≤ Real.sqrt ((2442 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2442 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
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
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ q0_3) h
  have hR0_1 : R0.trace = 1 := by
    simp only [R0, outer3, e0, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single q0_3]
    · simp
    · intro z _ hz; simp [hz]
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
  have hL3_R0 : Real.sqrt (L3_distSq S R0 a_ssn) ≤ 467 / 10 ^ 4 := by
    have htri : Real.sqrt (L3_distSq S R0 a_ssn) ≤
        Real.sqrt (L3_distSq S R a_ssn) + a_ssn * Real.sqrt (L3_distSq R R0 1) := by
      have ha_nn : 0 ≤ a_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.1
      rw [Real.sqrt_le_left (by positivity)]
      have hcs : (∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u|) ^ 2 ≤
          L3_distSq S R a_ssn * L3_distSq R R0 1 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun u : W3Pure => |L3_vec S u - a_ssn * L3_vec R u|)
          (fun u : W3Pure => |L3_vec R u - L3_vec R0 u|)
        simpa [L3_distSq, sq_abs] using h
      have hcs_rt : ∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u| ≤
          Real.sqrt (L3_distSq S R a_ssn) * Real.sqrt (L3_distSq R R0 1) := by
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
      have hsq : (Real.sqrt (L3_distSq S R a_ssn) + a_ssn * Real.sqrt (L3_distSq R R0 1)) ^ 2 =
          L3_distSq S R a_ssn + a_ssn ^ 2 * L3_distSq R R0 1 +
            2 * a_ssn * (Real.sqrt (L3_distSq S R a_ssn) * Real.sqrt (L3_distSq R R0 1)) := by
        rw [add_sq, Real.sq_sqrt hL3_nn, mul_pow, Real.sq_sqrt hL3RR0_nn]; ring
      have h2a : 2 * a_ssn * (∑ u : W3Pure, |L3_vec S u - a_ssn * L3_vec R u| * |L3_vec R u - L3_vec R0 u|) ≤
          2 * a_ssn * (Real.sqrt (L3_distSq S R a_ssn) * Real.sqrt (L3_distSq R R0 1)) :=
        mul_le_mul_of_nonneg_left hcs_rt (by positivity)
      linarith [h1, hsq, h2a]
    have hs_ub : Real.sqrt (L3_distSq S R a_ssn) ≤ 2292 / 10 ^ 5 := by
      have h1 : L3_distSq S R a_ssn ≤ (2292 / 10 ^ 5 : ℝ) ^ 2 := by
        unfold eps_ssn p_rw b_rw c_rw at hdist_ub; linarith
      calc Real.sqrt (L3_distSq S R a_ssn) ≤ Real.sqrt ((2292 / 10 ^ 5 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = 2292 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have hu_ub : Real.sqrt (L3_distSq R R0 1) ≤ 6902 / 10 ^ 5 := by
      have h1 : L3_distSq R R0 1 ≤ 8 * δ := by
        have h := L3_distSq_le_8_hsNormSq R R0 hRH hR0H 1
        simp only [Complex.ofReal_one, one_smul] at h
        linarith
      have h2 : 8 * δ ≤ (6902 / 10 ^ 5 : ℝ) ^ 2 := by
        unfold eps_ssn K_rw p_rw b_rw c_rw at hδ_ub; linarith
      calc Real.sqrt (L3_distSq R R0 1) ≤ Real.sqrt ((6902 / 10 ^ 5 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 6902 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have ha_val : a_ssn = 89 / 259 := sec1_slack_identities.1.1
    rw [ha_val] at htri hs_ub ⊢
    linarith [htri, hs_ub, hu_ub]
  have hρ_ub : Real.sqrt (vecNormSq ((1 - S).mulVec e0)) ≤ 404 / 10 ^ 4 := by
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
          have hre : (e0 x * star (ψ' x)).re = (star (e0 x) * ψ' x).re := by
            have h := Complex.conj_re (star (e0 x) * ψ' x)
            simp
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
        have hψ'_sum : ∑ x : Q3, ‖ψ' x‖ ^ 2 = 1 := hψ'_norm
        rw [he0_1, hψ'_sum, hin]; ring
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
            intro P v hPH hP2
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
              have hxy := congr_fun (congr_fun hPH y) x
              rw [Matrix.conjTranspose_apply] at hxy
              rw [hxy]; ring
            rw [h2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hP := congr_fun (congr_fun hP2 y) z
            simpa [Matrix.mul_apply] using congr_arg (fun c => star (v y) * (c * v z)) hP
          have h1SH : (1 - S)ᴴ = 1 - S := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSH]
          have h1S2 : (1 - S) * (1 - S) = 1 - S := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS2]
            abel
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
          rw [hS2_col]
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        have h := hop (fun k => S k y)
        unfold vecNormSq at h
        rw [← heq] at h
        exact h
      have hShs : hsNormSq3 S = 4 := by
        rw [hsNormSq3_eq_trace_re, hSH, hS2, hS4]; norm_num
      calc hsNormSq3 (spinFlip3 S * S)
          = ∑ y : Q3, ∑ x : Q3, ‖(spinFlip3 S * S) x y‖ ^ 2 := by
            unfold hsNormSq3; rw [Finset.sum_comm]
        _ ≤ ∑ y : Q3, z ^ 2 * ∑ x : Q3, ‖S x y‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
        _ = z ^ 2 * hsNormSq3 S := by rw [← Finset.mul_sum]; unfold hsNormSq3; rw [Finset.sum_comm]
        _ = 4 * z ^ 2 := by rw [hShs]; ring
    linarith
  let S1 : M3 := (1 / 8 : ℂ) • ∑ w ∈ Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1),
      (pauli3 w * S).trace • pauli3 w
  let Z3 : W3 := fun _ => 3
  let E_mat : M3 := S - (1 / 2 : ℂ) • 1 - S1 - ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3
  have hE_trace : ∀ w : W3, (pauli3 w * E_mat).trace =
      if pauliWeight3 w = 0 ∨ pauliWeight3 w = 1 then 0
      else if w = Z3 then (pauli3 Z3 * S).trace - (a_ssn : ℂ)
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
    have hZ3_wt : pauliWeight3 Z3 = 3 := by
      unfold pauliWeight3 Z3
      have hf : Finset.univ.filter (fun _ : Fin 3 => (3 : Fin 4) ≠ 0) = Finset.univ := by
        ext k; simp
      rw [hf]; simp
    by_cases hw0 : pauliWeight3 w = 0
    · have hw_eq : w = fun _ => 0 := by
        unfold pauliWeight3 at hw0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw0
        funext k; by_contra hk; exact hw0 (Finset.mem_univ k) hk
      have h0Z : (fun _ : Fin 3 => (0 : Fin 4)) ≠ Z3 := fun h => by
        have := congr_fun h 0; simp [Z3] at this
      rw [hw0]; simp [hw_eq, h0Z, pauli3_zero, hS4]; norm_num
    · by_cases hw1 : pauliWeight3 w = 1
      · have hneZ : w ≠ Z3 := fun h => by rw [h, hZ3_wt] at hw1; norm_num at hw1
        simp [hw1, hneZ]
      · by_cases hwZ : w = Z3
        · subst hwZ; simp [hw0, hw1]
        · simp [hw0, hw1, hwZ]
  have hE_norm : hsNormSq3 E_mat ≤ (265 / 10 ^ 4 : ℝ) ^ 2 := by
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
            ‖(pauli3 w * E_mat).trace‖ ^ 2 = 0 := fun w hw => by
          simp [hE_trace w, hw]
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
        have hneZ : w ≠ Z3 := fun h => by
          have hZ3_wt : pauliWeight3 Z3 = 3 := by
            unfold pauliWeight3 Z3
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
            have heqZ : pureToW3 (fun _ => 2) = Z3 := rfl
            simp only [heqZ, ↓reduceIte, hL3_R0_val, mul_one]
            rw [Complex.sq_norm, Complex.normSq_apply]
            rw [heqZ] at him
            simp [L3_vec, heqZ, him]; ring
          · have hneZ : pureToW3 u ≠ Z3 := fun h => hu (funext fun k => by
              have hk := congr_fun h k
              exact Fin.succ_injective _ hk)
            simp only [hneZ, ↓reduceIte, hL3_R0_val, hu, mul_zero, sub_zero]
            rw [pauli3_norm_sq_eq_re_sq _ S hSH]; rfl
    have hq2 : L3_distSq S R0 a_ssn ≤ (467 / 10 ^ 4 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL3_R0 2
      have hnn : 0 ≤ L3_distSq S R0 a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Real.sq_sqrt hnn] at h
    have h8e : 8 * hsNormSq3 E_mat ≤ 16 * (eps_ssn / C1_ssn) + (467 / 10 ^ 4 : ℝ) ^ 2 := by
      linarith [hpar, hE_sum, hs2_ub, hz2_ub, hq2]
    unfold eps_ssn C1_ssn p_rw b_rw at h8e
    linarith [h8e]
  have he_rt : Real.sqrt (hsNormSq3 E_mat) ≤ 265 / 10 ^ 4 := by
    calc Real.sqrt (hsNormSq3 E_mat) ≤ Real.sqrt ((265 / 10 ^ 4 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hE_norm
      _ = 265 / 10 ^ 4 := Real.sqrt_sq (by norm_num)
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
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  have hS_decomp : S = (1 / 2 : ℂ) • 1 + S1_diag + ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3 +
      (S1_perp + E_mat) := by
    dsimp only [E_mat]; rw [hS1_split]; abel
  have hdiag_off : ∀ x y : Q3, x ≠ y →
      ((1 / 2 : ℂ) • (1 : M3) + S1_diag + ((a_ssn / 8 : ℝ) : ℂ) • pauli3 Z3) x y = 0 := by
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
    have h2 : pauli3 Z3 x y = 0 := hZ_off Z3 (fun _ => Or.inr rfl)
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
  have hS1p_trans_ub : ∑ k : Fin 3, ‖(S1_perp.mulVec e0) (e_flip k)‖ ^ 2 ≤
      (404 / 10 ^ 4 + 265 / 10 ^ 4 : ℝ) ^ 2 := by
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
    have hrt_u1 : Real.sqrt (vecNormSq u1) ≤ 404 / 10 ^ 4 :=
      le_trans (Real.sqrt_le_sqrt hu1) hρ_ub
    have hrt_u2 : Real.sqrt (vecNormSq u2) ≤ 265 / 10 ^ 4 :=
      le_trans (Real.sqrt_le_sqrt hu2) he_rt
    have hrt_sum : Real.sqrt (vecNormSq (u1 + u2)) ≤ 404 / 10 ^ 4 + 265 / 10 ^ 4 := by
      linarith [htri, hrt_u1, hrt_u2]
    have hsq : vecNormSq (u1 + u2) ≤ (404 / 10 ^ 4 + 265 / 10 ^ 4 : ℝ) ^ 2 := by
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
            simp [h12]; ring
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
            simp [h21]; ring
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
        change Disjoint _ _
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
  have hoff_ub : ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) < 366 / 10 ^ 4 := by
    have hle : ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) ≤
        hsNormSq3 (S1_perp + E_mat) := by
      unfold hsNormSq3
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy, sq_nonneg]
      · simp only [hxy, ↓reduceIte]
        have hS := congr_fun (congr_fun hS_decomp x) y
        rw [Matrix.add_apply, hdiag_off x y hxy, zero_add] at hS
        rw [hS]; exact le_rfl
    have hL : 8 * (404 / 10 ^ 4 + 265 / 10 ^ 4 : ℝ) ^ 2 + (265 / 10 ^ 4 : ℝ) ^ 2 < 366 / 10 ^ 4 := by
      norm_num
    linarith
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
  let d_rnd : Q3 → ℤ := fun x => if (S x x).re ≤ 1 / 2 then 0 else 1
  let par : Q3 → ℤ := fun x => ∏ k : Fin 3, if x k then -1 else 1
  let n_int : ℤ := ∑ x : Q3, par x * d_rnd x
  have htr_Z3 : ((pauli3 Z3 * S).trace).re = ∑ x : Q3, (par x : ℝ) * (S x x).re := by
    have hdiag : ∀ x y : Q3, pauli3 Z3 x y = if x = y then (par x : ℂ) else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, pauli3, Z3, par, Int.cast_prod]
        refine Finset.prod_congr rfl fun k _ => by cases x k <;> simp [pauli1]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin 3, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases hx : x k <;> cases hy : y k <;> simp_all [Z3, pauli1]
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
      rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]; ring
  have hrnd_err : |((pauli3 Z3 * S).trace).re - (n_int : ℝ)| ≤
      2 * ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) := by
    have hdiff : ((pauli3 Z3 * S).trace).re - (n_int : ℝ) =
        ∑ x : Q3, (par x : ℝ) * ((S x x).re - (d_rnd x : ℝ)) := by
      rw [htr_Z3]
      dsimp only [n_int]
      rw [Int.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [hdiff]
    calc |∑ x : Q3, (par x : ℝ) * ((S x x).re - (d_rnd x : ℝ))|
        ≤ ∑ x : Q3, |(par x : ℝ) * ((S x x).re - (d_rnd x : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Q3, 2 * ((S x x).re * (1 - (S x x).re)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hpar1 : |(par x : ℝ)| = 1 := by
            dsimp only [par]
            rw [Int.cast_prod, Finset.abs_prod]
            have h1 : ∀ k : Fin 3, |((if x k then (-1 : ℤ) else 1 : ℤ) : ℝ)| = 1 := fun k => by
              cases x k <;> norm_num
            simp [h1]
          rw [abs_mul, hpar1, one_mul]
          have hnn : 0 ≤ (S x x).re * (1 - (S x x).re) := by
            rw [hSdiag_id x]
            exact Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
          have h01 : 0 ≤ (S x x).re ∧ (S x x).re ≤ 1 := by constructor <;> nlinarith
          dsimp only [d_rnd]
          split_ifs with hhalf
          · simp only [Int.cast_zero, sub_zero, abs_of_nonneg h01.1]; nlinarith
          · push Not at hhalf
            simp only [Int.cast_one]
            rw [abs_of_nonpos (by linarith)]; nlinarith
      _ = 2 * ∑ x : Q3, ∑ y : Q3, (if x = y then (0 : ℝ) else ‖S x y‖ ^ 2) := by
          simp_rw [hSdiag_id, ← Finset.mul_sum]
  have hZ3_close : |((pauli3 Z3 * S).trace).re - a_ssn| ≤ 467 / 10 ^ 4 := by
    have hsq : (((pauli3 Z3 * S).trace).re - a_ssn) ^ 2 ≤ L3_distSq S R0 a_ssn := by
      have hterm : (((pauli3 Z3 * S).trace).re - a_ssn) ^ 2 =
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
    calc |((pauli3 Z3 * S).trace).re - a_ssn|
        = Real.sqrt ((((pauli3 Z3 * S).trace).re - a_ssn) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (L3_distSq S R0 a_ssn) := Real.sqrt_le_sqrt hsq
      _ ≤ 467 / 10 ^ 4 := hL3_R0
  have hn_close : |(n_int : ℝ) - a_ssn| < 12 / 100 := by
    have htri : |(n_int : ℝ) - a_ssn| ≤
        |((pauli3 Z3 * S).trace).re - (n_int : ℝ)| + |((pauli3 Z3 * S).trace).re - a_ssn| := by
      have heq : (n_int : ℝ) - a_ssn =
          -(((pauli3 Z3 * S).trace).re - (n_int : ℝ)) + (((pauli3 Z3 * S).trace).re - a_ssn) := by
        ring
      rw [heq]
      calc |-(((pauli3 Z3 * S).trace).re - (n_int : ℝ)) + (((pauli3 Z3 * S).trace).re - a_ssn)|
          ≤ |-(((pauli3 Z3 * S).trace).re - (n_int : ℝ))| + |((pauli3 Z3 * S).trace).re - a_ssn| :=
            abs_add_le _ _
        _ = |((pauli3 Z3 * S).trace).re - (n_int : ℝ)| + |((pauli3 Z3 * S).trace).re - a_ssn| := by
            rw [abs_neg]
    linarith [htri, hrnd_err, hoff_ub, hZ3_close]
  have ha_val : a_ssn = 89 / 259 := sec1_slack_identities.1.1
  rw [ha_val, abs_lt] at hn_close
  have hn_pos : (0 : ℤ) < n_int := by exact_mod_cast (by linarith [hn_close.1] : (0 : ℝ) < (n_int : ℝ))
  have hn_lt1 : n_int < (1 : ℤ) := by exact_mod_cast (by linarith [hn_close.2] : (n_int : ℝ) < (1 : ℝ))
  omega

end IsotropicZeroErrorSchmidt.SingleSiteNonattainment

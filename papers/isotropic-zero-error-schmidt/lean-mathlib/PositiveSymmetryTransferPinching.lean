import Mathlib
import PositiveSymmetryTransferCore

/-!
Module 2 (`PositiveSymmetryTransferPinching`):
- Section 3: Product-unitary pinching orthogonality (`pinch_pauli_orthogonality`),
  hypersimplex convex decomposition (`hypersimplex_convex_decomp`),
  Theorem 1 (`thm1_quadratic_pinching_extension`: `Ψ_Ma(P) ≤ U_* + 80 σ_U(P)` and
  `σ_U(P) ≤ ‖[U, P]‖_F² / δ_U²`), positive-weight bound (`b_wt_wa_le`), exact rational
  threshold table (`section3_all_activity_rational_table`), and all-activity / product-parity
  gaps (`section3_all_activity_and_parity_gaps`).

Note: Ma's all-local-symmetry projector bound `Ψ_Ma(Q) ≤ U_* = 17197/610` is passed explicitly as
an attributed input hypothesis, matching the paper's credit and scope.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence

noncomputable section

namespace IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

/-! ## Section 3: Definitions -/

/-- Signed Pauli profile from Section 3: `Ψ_Ma(L) = A₁(L) - (11/10) A₃(L) - 4 A₄(L)`. -/
def Psi_Ma (L : M4) : ℝ := A_sec 1 L - (11 / 10 : ℝ) * A_sec 3 L - 4 * A_sec 4 L

/-- Attributed Ma all-local-symmetry upper bound `U_* = 17197 / 610`. -/
def U_star_Ma : ℝ := 17197 / 610

/-- Diagonal entries of a product unitary `U = ⊗_{k=0}^3 diag(u_k(0), u_k(1))`. -/
def prodDiag (u : Fin 4 → Bool → ℂ) : Q4 → ℂ := fun x => ∏ k : Fin 4, u k (x k)

/-- Product unitary matrix in its product eigenbasis. -/
def prodDiagMat (u : Fin 4 → Bool → ℂ) : M4 := Matrix.diagonal (prodDiag u)

/-- Spectral pinching onto the commutant of `diag(v)`. -/
def pinch (v : Q4 → ℂ) (P : M4) : M4 :=
  Matrix.of fun x y => if v x = v y then P x y else 0

/-- Section 3 positive weight vector `4880000000 w = (4879994409, 4881263209, 4878676809, 4875831769, 4868331209)`. -/
def wa_vec : Fin 5 → ℝ :=
  ![4879994409 / 4880000000, 4881263209 / 4880000000, 4878676809 / 4880000000,
    4875831769 / 4880000000, 4868331209 / 4880000000]

/-! ## Part 3.1: Product-Unitary Pinching Orthogonality -/

/-- Complex bilinear Pauli form `B_k(A, B) = ∑_{wt W = k} star(Tr(W A)) * Tr(W B)`. -/
private def B_sec (k : ℕ) (A B : M4) : ℂ :=
  ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k),
    star (pauli4 w * A).trace * (pauli4 w * B).trace

private lemma B_sec_self (k : ℕ) (L : M4) : B_sec k L L = (A_sec k L : ℂ) := by
  unfold B_sec A_sec
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma pauli1_active_conj_sum (d : Bool → ℂ) (hd : ∀ b, ‖d b‖ = 1) (x y x' y' : Bool) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin 4 => a ≠ 0),
      star (star (d x) * pauli1 a x y * d y) * (star (d x') * pauli1 a x' y' * d y')) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin 4 => a ≠ 0),
      star (pauli1 a x y) * pauli1 a x' y' := by
  have hfac : ∀ a : Fin 4,
      star (star (d x) * pauli1 a x y * d y) * (star (d x') * pauli1 a x' y' * d y') =
      (d x * star (d y) * star (d x') * d y') * (star (pauli1 a x y) * pauli1 a x' y') := by
    intro a; simp only [star_mul, star_star]; ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin 4 => a ≠ 0),
      star (pauli1 a x y) * pauli1 a x' y' =
      (if x = x' ∧ y = y' then (2 : ℂ) else 0) - (if x = y ∧ x' = y' then 1 else 0) := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    cases x <;> cases y <;> cases x' <;> cases y' <;> simp [pauli1, Complex.I_mul_I] <;> norm_num
  rw [hsum]
  have hunit : ∀ b : Bool, d b * star (d b) = 1 := fun b => by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hd b]; norm_num
  by_cases h1 : x = x' ∧ y = y'
  · rcases h1 with ⟨rfl, rfl⟩
    have hcoeff : d x * star (d y) * star (d x) * d y = 1 := by
      calc d x * star (d y) * star (d x) * d y
          = (d x * star (d x)) * (d y * star (d y)) := by ring
        _ = 1 := by rw [hunit x, hunit y, mul_one]
    rw [hcoeff, one_mul]
  · by_cases h2 : x = y ∧ x' = y'
    · rcases h2 with ⟨rfl, rfl⟩
      have hcoeff : d x * star (d x) * star (d x') * d x' = 1 := by
        calc d x * star (d x) * star (d x') * d x'
            = (d x * star (d x)) * (d x' * star (d x')) := by ring
          _ = 1 := by rw [hunit x, hunit x', mul_one]
      rw [hcoeff, one_mul]
    · simp [h1, h2]

private lemma pauli1_zero_conj_term (d : Bool → ℂ) (hd : ∀ b, ‖d b‖ = 1) (x y x' y' : Bool) :
    star (star (d x) * pauli1 0 x y * d y) * (star (d x') * pauli1 0 x' y' * d y') =
      star (pauli1 0 x y) * pauli1 0 x' y' := by
  have hunit : ∀ b : Bool, d b * star (d b) = 1 := fun b => by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hd b]; norm_num
  have h0 : ∀ a b : Bool, pauli1 0 a b = if a = b then 1 else 0 := by
    intro a b; cases a <;> cases b <;> simp [pauli1]
  rw [h0 x y, h0 x' y']
  by_cases hxy : x = y <;> by_cases hx'y' : x' = y' <;> simp [hxy, hx'y']
  subst hxy; subst hx'y'
  calc d x * star (d x) * (star (d x') * d x')
      = (d x * star (d x)) * (d x' * star (d x')) := by ring
    _ = 1 := by rw [hunit x, hunit x', mul_one]

private lemma sum_comm5 {α β : Type*} [Fintype β] (s : Finset α)
    (F : α → β → β → β → β → ℂ) :
    ∑ w ∈ s, ∑ x : β, ∑ y : β, ∑ x' : β, ∑ y' : β, F w x y x' y' =
    ∑ x : β, ∑ y : β, ∑ x' : β, ∑ y' : β, ∑ w ∈ s, F w x y x' y' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm]

private lemma prod_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset α) (f : ι → α → ℂ) :
    ∏ j : ι, ∑ a ∈ s j, f j a = ∑ g : (j : ι) → s j, ∏ j : ι, f j (g j).1 := by
  calc ∏ j : ι, ∑ a ∈ s j, f j a
      = ∏ j : ι, ∑ a : s j, f j a.1 :=
        Finset.prod_congr rfl fun j _ => (Finset.sum_coe_sort (s j) (f j)).symm
    _ = ∑ g : (j : ι) → s j, ∏ j : ι, f j (g j).1 := Fintype.prod_sum _

set_option maxHeartbeats 800000 in
private lemma B_sec_prodDiag_conj (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (k : ℕ) (A B : M4) :
    let U := prodDiagMat u
    B_sec k (U * A * Uᴴ) (U * B * Uᴴ) = B_sec k A B := by
  intro U
  have hUH : Uᴴ = Matrix.diagonal (fun z => star (prodDiag u z)) := by
    ext a b; simp [U, prodDiagMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hentry : ∀ (w : W4) (x y : Q4),
      (Uᴴ * pauli4 w * U) x y = star (prodDiag u x) * pauli4 w x y * prodDiag u y := by
    intro w x y
    rw [hUH]
    simp only [Matrix.mul_apply, U, prodDiagMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [hzx.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have htr : ∀ (w : W4) (M : M4),
      (pauli4 w * (U * M * Uᴴ)).trace =
      ∑ x : Q4, ∑ y : Q4, (star (prodDiag u x) * pauli4 w x y * prodDiag u y) * M y x := by
    intro w M
    have hmul : (pauli4 w * (U * M * Uᴴ)).trace = (Uᴴ * pauli4 w * U * M).trace := by
      rw [show pauli4 w * (U * M * Uᴴ) = (pauli4 w * U * M) * Uᴴ by simp [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [hmul]
    change ∑ x : Q4, ∑ y : Q4, (Uᴴ * pauli4 w * U) x y * M y x = _
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hentry w x y]
  have hsupp_part : Finset.univ.filter (fun w : W4 => pauliWeight w = k) =
      (Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k)).biUnion
        (fun S => Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    unfold pauliWeight
    constructor
    · intro hk; exact ⟨Finset.univ.filter (fun j : Fin 4 => w j ≠ 0), hk, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact hS
  unfold B_sec
  rw [hsupp_part, Finset.sum_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun S _ => ?_
    have hexpL : ∀ w : W4,
        star (pauli4 w * (U * A * Uᴴ)).trace * (pauli4 w * (U * B * Uᴴ)).trace =
        ∑ x : Q4, ∑ y : Q4, ∑ x' : Q4, ∑ y' : Q4,
          (star (star (prodDiag u x) * pauli4 w x y * prodDiag u y) *
            (star (prodDiag u x') * pauli4 w x' y' * prodDiag u y')) *
          (star (A y x) * B y' x') := by
      intro w
      rw [htr w A, htr w B, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by rw [star_mul]; ring
    have hexpR : ∀ w : W4,
        star (pauli4 w * A).trace * (pauli4 w * B).trace =
        ∑ x : Q4, ∑ y : Q4, ∑ x' : Q4, ∑ y' : Q4,
          (star (pauli4 w x y) * pauli4 w x' y') * (star (A y x) * B y' x') := by
      intro w
      have h1 : ∀ M : M4, (pauli4 w * M).trace = ∑ x : Q4, ∑ y : Q4, pauli4 w x y * M y x := by
        intro M; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [h1 A, h1 B, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by rw [star_mul]; ring
    simp_rw [hexpL, hexpR]
    rw [sum_comm5, sum_comm5]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    let setJ : Fin 4 → Finset (Fin 4) := fun j =>
      if j ∈ S then Finset.univ.filter (fun a : Fin 4 => a ≠ 0) else {0}
    have hmem : ∀ w : W4, (∀ j : Fin 4, w j ∈ setJ j) ↔
        Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S := by
      intro w
      constructor
      · intro hall
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := hall j
        by_cases hjS : j ∈ S
        · simp only [setJ, hjS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨fun _ => hjS, fun _ => hj⟩
        · simp only [setJ, hjS, ↓reduceIte, Finset.mem_singleton] at hj
          exact ⟨fun h => absurd hj h, fun h => absurd h hjS⟩
      · intro hS j
        by_cases hjS : j ∈ S
        · simp only [setJ, hjS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hS] at hjS; exact (Finset.mem_filter.mp hjS).2
        · simp only [setJ, hjS, ↓reduceIte, Finset.mem_singleton]
          by_contra hne
          have hmemS : j ∈ S := by rw [← hS]; simp [hne]
          exact hjS hmemS
    have hprodL : ∑ w ∈ Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S),
        star (star (prodDiag u x) * pauli4 w x y * prodDiag u y) *
          (star (prodDiag u x') * pauli4 w x' y' * prodDiag u y') =
        ∏ j : Fin 4, ∑ a ∈ setJ j,
          star (star (u j (x j)) * pauli1 a (x j) (y j) * u j (y j)) *
            (star (u j (x' j)) * pauli1 a (x' j) (y' j) * u j (y' j)) := by
      rw [prod_finset_sum]
      refine Finset.sum_bij (fun w hw => fun j => ⟨w j, (hmem w).mpr (Finset.mem_filter.mp hw).2 j⟩) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ heq; funext j; exact congrArg Subtype.val (congr_fun heq j)
      · intro f _
        refine ⟨fun j => (f j).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem (fun j => (f j).1)).mp fun j => (f j).2
        · funext j; rfl
      · intro w _
        unfold prodDiag pauli4
        simp only [star_mul, star_prod, star_star]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by ring
    have hprodR : ∑ w ∈ Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S),
        star (pauli4 w x y) * pauli4 w x' y' =
        ∏ j : Fin 4, ∑ a ∈ setJ j, star (pauli1 a (x j) (y j)) * pauli1 a (x' j) (y' j) := by
      rw [prod_finset_sum]
      refine Finset.sum_bij (fun w hw => fun j => ⟨w j, (hmem w).mpr (Finset.mem_filter.mp hw).2 j⟩) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ heq; funext j; exact congrArg Subtype.val (congr_fun heq j)
      · intro f _
        refine ⟨fun j => (f j).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem (fun j => (f j).1)).mp fun j => (f j).2
        · funext j; rfl
      · intro w _
        unfold pauli4; rw [star_prod, ← Finset.prod_mul_distrib]
    rw [hprodL, hprodR]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjS : j ∈ S
    · simp only [setJ, hjS, ↓reduceIte]
      exact pauli1_active_conj_sum (u j) (hu j) (x j) (y j) (x' j) (y' j)
    · simp only [setJ, hjS, ↓reduceIte, Finset.sum_singleton]
      exact pauli1_zero_conj_term (u j) (hu j) (x j) (y j) (x' j) (y' j)
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- **Pinching orthogonality for Pauli sector energies (Section 3)**:
For any product unitary `U = prodDiagMat u` and any matrix `P : M4`, with `R = pinch (prodDiag u) P`:
`A_k(P) = A_k(R) + A_k(P - R)` for every `k`, `Ψ_Ma(P) = Ψ_Ma(R) + Ψ_Ma(P - R)`,
`Ψ_Ma(P - R) ≤ 16 ‖P - R‖_F²`, and `‖P‖_F² = ‖R‖_F² + ‖P - R‖_F²`. -/
theorem pinch_pauli_orthogonality (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1) (P : M4) :
    let v := prodDiag u
    let R := pinch v P
    (∀ k : ℕ, A_sec k P = A_sec k R + A_sec k (P - R)) ∧
    Psi_Ma P = Psi_Ma R + Psi_Ma (P - R) ∧
    Psi_Ma (P - R) ≤ 16 * hsNormSq (P - R) ∧
    hsNormSq P = hsNormSq R + hsNormSq (P - R) := by
  intro v R
  let U := prodDiagMat u
  have hv_unit : ∀ x : Q4, ‖v x‖ = 1 := fun x => by
    unfold v prodDiag; rw [norm_prod]; exact Finset.prod_eq_one fun k _ => hu k (x k)
  have hUH : Uᴴ = Matrix.diagonal (fun z => star (v z)) := by
    ext a b; simp [U, prodDiagMat, v, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hconj_entry : ∀ (M : M4) (x y : Q4), (U * M * Uᴴ) x y = v x * M x y * star (v y) := by
    intro M x y
    rw [hUH]
    simp only [Matrix.mul_apply, U, prodDiagMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp [v]
      · intro z _ hzx; simp [hzx.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hUR : U * R * Uᴴ = R := by
    ext x y
    rw [hconj_entry]
    unfold R pinch
    simp only [Matrix.of_apply]
    by_cases hxy : v x = v y
    · simp only [hxy, ↓reduceIte]
      have h1 : v y * star (v y) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hv_unit y]; norm_num
      calc v y * P x y * star (v y) = (v y * star (v y)) * P x y := by ring
        _ = P x y := by rw [h1, one_mul]
    · simp [hxy]
  have hB_zero : ∀ k : ℕ, B_sec k R (P - R) = 0 := by
    intro k
    let O : M4 := P - R
    let E_xy : Q4 → Q4 → M4 := fun x y => Matrix.of (fun a b => if a = x ∧ b = y then O x y else 0)
    have hO_decomp : O = ∑ x : Q4, ∑ y : Q4, E_xy x y := by
      ext a b
      simp only [E_xy, Matrix.sum_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hyb; simp [Ne.symm hyb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro x _ hxa
        refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hB_add : ∀ M₁ M₂ : M4, B_sec k R (M₁ + M₂) = B_sec k R M₁ + B_sec k R M₂ := by
      intro M₁ M₂; unfold B_sec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by
        rw [Matrix.mul_add, Matrix.trace_add, mul_add]
    have hB_sum : ∀ (s : Finset Q4) (f : Q4 → M4),
        B_sec k R (∑ a ∈ s, f a) = ∑ a ∈ s, B_sec k R (f a) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [B_sec]
      | insert a s ha ih => rw [Finset.sum_insert ha, hB_add, ih, Finset.sum_insert ha]
    change B_sec k R O = 0
    rw [hO_decomp, hB_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hB_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    let E : M4 := E_xy x y
    change B_sec k R E = 0
    by_cases hxy : v x = v y
    · have hE0 : E = 0 := by
        ext a b; simp only [E, E_xy, O, R, pinch, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply]
        by_cases hab : a = x ∧ b = y
        · rcases hab with ⟨rfl, rfl⟩; simp [hxy]
        · simp [hab]
      simp [hE0, B_sec]
    · have hUE : U * E * Uᴴ = (v x * star (v y)) • E := by
        ext a b
        rw [hconj_entry]
        simp only [E, E_xy, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hab : a = x ∧ b = y
        · rcases hab with ⟨rfl, rfl⟩; simp; ring
        · simp [hab]
      have hB_smul : ∀ (c : ℂ) (M : M4), B_sec k R (c • M) = c * B_sec k R M := by
        intro c M; unfold B_sec; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      have hinv := B_sec_prodDiag_conj u hu k R E
      dsimp only at hinv
      rw [hUR, hUE, hB_smul] at hinv
      have hne1 : v x * star (v y) ≠ 1 := by
        intro h1
        have hvy : star (v y) * v y = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hv_unit y]; norm_num
        have heq : v x = v y := by
          calc v x = v x * (star (v y) * v y) := by rw [hvy, mul_one]
            _ = (v x * star (v y)) * v y := by ring
            _ = v y := by rw [h1, one_mul]
        exact hxy heq
      have hzero : (v x * star (v y) - 1) * B_sec k R E = 0 := by linear_combination hinv
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)
  have hA_add : ∀ k : ℕ, A_sec k P = A_sec k R + A_sec k (P - R) := by
    intro k
    have hPeq : P = R + (P - R) := by abel
    have hC : (A_sec k P : ℂ) = (A_sec k R : ℂ) + (A_sec k (P - R) : ℂ) := by
      rw [← B_sec_self, ← B_sec_self, ← B_sec_self]
      conv_lhs => rw [hPeq]
      have h1 : B_sec k (R + (P - R)) (R + (P - R)) =
          B_sec k R R + B_sec k R (P - R) + B_sec k (P - R) R + B_sec k (P - R) (P - R) := by
        unfold B_sec
        simp_rw [Matrix.mul_add, Matrix.trace_add, star_add]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => by ring
      have hconj_symm : B_sec k (P - R) R = star (B_sec k R (P - R)) := by
        unfold B_sec; rw [star_sum]
        refine Finset.sum_congr rfl fun w _ => by rw [star_mul, star_star, mul_comm]
      rw [h1, hconj_symm, hB_zero k]; simp
    exact_mod_cast hC
  have hPsi_add : Psi_Ma P = Psi_Ma R + Psi_Ma (P - R) := by
    unfold Psi_Ma; rw [hA_add 1, hA_add 3, hA_add 4]; ring
  have hPsi_le : Psi_Ma (P - R) ≤ 16 * hsNormSq (P - R) := by
    have hpar := (pauli4_orthonormal_and_parseval (P - R)).2.2.1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hpar
    have hA_nn : ∀ k, 0 ≤ A_sec k (P - R) := fun k => by
      unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold Psi_Ma
    linarith [hA_nn 0, hA_nn 2, hA_nn 3, hA_nn 4]
  have hhs_add : hsNormSq P = hsNormSq R + hsNormSq (P - R) := by
    unfold hsNormSq R pinch
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.of_apply, Matrix.sub_apply]
    by_cases hxy : v x = v y <;> simp [hxy]
  exact ⟨hA_add, hPsi_add, hPsi_le, hhs_add⟩

/-! ## Part 3.2: Hypersimplex Convex Decomposition -/

/-- **Hypersimplex convex decomposition**:
Every vector `lam : ι → ℝ` in `[0, 1]^ι` with `∑ i, lam i = r` (`r : ℕ`) is a finite convex
combination of indicator vectors of `r`-element subsets of `ι`. -/
theorem hypersimplex_convex_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (lam : ι → ℝ)
    (h01 : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1) (hsum : ∑ i : ι, lam i = (r : ℝ)) :
    ∃ (S : Finset (Finset ι)) (wt : Finset ι → ℝ),
      (∀ I ∈ S, I.card = r) ∧
      (∀ I ∈ S, 0 ≤ wt I) ∧
      ∑ I ∈ S, wt I = 1 ∧
      ∀ i : ι, ∑ I ∈ S, wt I * (if i ∈ I then (1 : ℝ) else 0) = lam i := by
  classical
  let fracSet (f : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => 0 < f i ∧ f i < 1)
  suffices h : ∀ (k : ℕ) (f : ι → ℝ), (fracSet f).card ≤ k →
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) → ∑ i : ι, f i = (r : ℝ) →
      ∃ (S : Finset (Finset ι)) (wt : Finset ι → ℝ),
        (∀ I ∈ S, I.card = r) ∧ (∀ I ∈ S, 0 ≤ wt I) ∧ ∑ I ∈ S, wt I = 1 ∧
        ∀ i : ι, ∑ I ∈ S, wt I * (if i ∈ I then (1 : ℝ) else 0) = f i from
    h (fracSet lam).card lam le_rfl h01 hsum
  intro k
  induction k with
  | zero =>
    intro f hcard hf01 hfsum
    have hempty : fracSet f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have h0or1 : ∀ i, f i = 0 ∨ f i = 1 := by
      intro i
      have hnot : ¬ (0 < f i ∧ f i < 1) := by
        intro hc
        have hmem : i ∈ fracSet f := by simp [fracSet, hc]
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      have ⟨h0, h1⟩ := hf01 i
      by_cases hz : f i = 0
      · exact Or.inl hz
      · exact Or.inr (le_antisymm h1 (not_lt.mp fun hlt => hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), hlt⟩))
    let I₀ : Finset ι := Finset.univ.filter (fun i => f i = 1)
    have hcardI : I₀.card = r := by
      have h1 : (I₀.card : ℝ) = ∑ i : ι, f i := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases h0or1 i with h | h <;> simp [h]
      rw [hfsum] at h1; exact_mod_cast h1
    refine ⟨{I₀}, fun _ => 1, by simp [hcardI], by simp, by simp, fun i => ?_⟩
    simp only [Finset.sum_singleton, one_mul, I₀, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h0or1 i with h | h <;> simp [h]
  | succ m ih =>
    intro f hcard hf01 hfsum
    by_cases hle : (fracSet f).card ≤ m
    · exact ih f hle hf01 hfsum
    · have hcard_eq : (fracSet f).card = m + 1 := by omega
      have hne1 : (fracSet f).card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨i₀, hi₀⟩
        have hf_int : ∀ i ≠ i₀, f i = 0 ∨ f i = 1 := by
          intro i hne
          have hnot : i ∉ fracSet f := by rw [hi₀]; simp [hne]
          simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have ⟨h0, h1⟩ := hf01 i
          by_cases hz : f i = 0
          · exact Or.inl hz
          · exact Or.inr (le_antisymm h1 (not_lt.mp fun hlt => hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), hlt⟩))
        let J : Finset ι := (Finset.univ.erase i₀).filter (fun i => f i = 1)
        have hrest : ∑ i ∈ Finset.univ.erase i₀, f i = (J.card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          rcases hf_int i (Finset.ne_of_mem_erase hi) with h | h <;> simp [h]
        have hsum_split : f i₀ + (J.card : ℝ) = (r : ℝ) := by
          rw [← hrest, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hfsum]
        have hi0_mem : i₀ ∈ fracSet f := by rw [hi₀]; simp
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi0_mem
        have hJr : (J.card : ℝ) < (r : ℝ) := by linarith
        have hJr_nat : J.card < r := by exact_mod_cast hJr
        have hge1 : (J.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hJr_nat
        linarith
      have hge2 : 1 < (fracSet f).card := by omega
      rcases Finset.one_lt_card.mp hge2 with ⟨i₁, hi₁, i₂, hi₂, h12⟩
      simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      let t₁ : ℝ := min (1 - f i₁) (f i₂)
      let t₂ : ℝ := min (f i₁) (1 - f i₂)
      have ht1_pos : 0 < t₁ := lt_min (by linarith) hi₂.1
      have ht2_pos : 0 < t₂ := lt_min hi₁.1 (by linarith)
      let f₁ : ι → ℝ := Function.update (Function.update f i₁ (f i₁ + t₁)) i₂ (f i₂ - t₁)
      let f₂ : ι → ℝ := Function.update (Function.update f i₁ (f i₁ - t₂)) i₂ (f i₂ + t₂)
      have hf1_01 : ∀ i, 0 ≤ f₁ i ∧ f₁ i ≤ 1 := by
        intro i
        by_cases h2 : i = i₂
        · rw [h2]; simp only [f₁, Function.update_self]
          exact ⟨by linarith [min_le_right (1 - f i₁) (f i₂)], by linarith⟩
        · simp only [f₁, Function.update_of_ne h2]
          by_cases h1 : i = i₁
          · rw [h1]; simp only [Function.update_self]
            exact ⟨by linarith, by linarith [min_le_left (1 - f i₁) (f i₂)]⟩
          · simp only [Function.update_of_ne h1]; exact hf01 i
      have hf2_01 : ∀ i, 0 ≤ f₂ i ∧ f₂ i ≤ 1 := by
        intro i
        by_cases h2 : i = i₂
        · rw [h2]; simp only [f₂, Function.update_self]
          exact ⟨by linarith, by linarith [min_le_right (f i₁) (1 - f i₂)]⟩
        · simp only [f₂, Function.update_of_ne h2]
          by_cases h1 : i = i₁
          · rw [h1]; simp only [Function.update_self]
            exact ⟨by linarith [min_le_left (f i₁) (1 - f i₂)], by linarith⟩
          · simp only [Function.update_of_ne h1]; exact hf01 i
      have hf1_sum : ∑ i : ι, f₁ i = (r : ℝ) := by
        have hdiff : ∑ i : ι, (f₁ i - f i) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (f₁ i - f i) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
              have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [f₁, Function.update_of_ne hi2, Function.update_of_ne hi1]
          rw [hrest, add_zero]
          simp [f₁, Function.update_of_ne h12]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hf2_sum : ∑ i : ι, f₂ i = (r : ℝ) := by
        have hdiff : ∑ i : ι, (f₂ i - f i) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (f₂ i - f i) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
              have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [f₂, Function.update_of_ne hi2, Function.update_of_ne hi1]
          rw [hrest, add_zero]
          simp [f₂, Function.update_of_ne h12]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hf1_ssub : fracSet f₁ ⊂ fracSet f := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun heq => ?_⟩
        · simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases h2 : i = i₂
          · subst h2; exact hi₂
          · by_cases h1 : i = i₁
            · subst h1; exact hi₁
            · simp only [f₁, Function.update_of_ne h2, Function.update_of_ne h1] at hi; exact hi
        · rcases min_cases (1 - f i₁) (f i₂) with ⟨ht, _⟩ | ⟨ht, _⟩
          · have hmem : i₁ ∈ fracSet f₁ := by rw [heq]; simp [fracSet, hi₁]
            simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, f₁,
              Function.update_of_ne h12, Function.update_self] at hmem
            linarith [hmem.2]
          · have hmem : i₂ ∈ fracSet f₁ := by rw [heq]; simp [fracSet, hi₂]
            simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, f₁,
              Function.update_self] at hmem
            linarith [hmem.1]
      have hf2_ssub : fracSet f₂ ⊂ fracSet f := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun heq => ?_⟩
        · simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases h2 : i = i₂
          · subst h2; exact hi₂
          · by_cases h1 : i = i₁
            · subst h1; exact hi₁
            · simp only [f₂, Function.update_of_ne h2, Function.update_of_ne h1] at hi; exact hi
        · rcases min_cases (f i₁) (1 - f i₂) with ⟨ht, _⟩ | ⟨ht, _⟩
          · have hmem : i₁ ∈ fracSet f₂ := by rw [heq]; simp [fracSet, hi₁]
            simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, f₂,
              Function.update_of_ne h12, Function.update_self] at hmem
            linarith [hmem.1]
          · have hmem : i₂ ∈ fracSet f₂ := by rw [heq]; simp [fracSet, hi₂]
            simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, f₂,
              Function.update_self] at hmem
            linarith [hmem.2]
      have hc1 : (fracSet f₁).card ≤ m := by
        have := Finset.card_lt_card hf1_ssub; omega
      have hc2 : (fracSet f₂).card ≤ m := by
        have := Finset.card_lt_card hf2_ssub; omega
      obtain ⟨S₁, wt₁, hS1_card, hS1_nn, hS1_sum, hS1_eq⟩ := ih f₁ hc1 hf1_01 hf1_sum
      obtain ⟨S₂, wt₂, hS2_card, hS2_nn, hS2_sum, hS2_eq⟩ := ih f₂ hc2 hf2_01 hf2_sum
      let α : ℝ := t₂ / (t₁ + t₂)
      let β : ℝ := t₁ / (t₁ + t₂)
      have hα_nn : 0 ≤ α := by positivity
      have hβ_nn : 0 ≤ β := by positivity
      have hαβ : α + β = 1 := by
        dsimp [α, β]; have hne : t₁ + t₂ ≠ 0 := by linarith
        field_simp [hne]; ring
      let wt : Finset ι → ℝ := fun I =>
        α * (if I ∈ S₁ then wt₁ I else 0) + β * (if I ∈ S₂ then wt₂ I else 0)
      refine ⟨S₁ ∪ S₂, wt, ?_, ?_, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_union.mp hI with h1 | h2
        · exact hS1_card I h1
        · exact hS2_card I h2
      · intro I _
        dsimp only [wt]
        have h1 : 0 ≤ if I ∈ S₁ then wt₁ I else 0 := by
          split_ifs with h1; exact hS1_nn I h1; exact le_rfl
        have h2 : 0 ≤ if I ∈ S₂ then wt₂ I else 0 := by
          split_ifs with h2; exact hS2_nn I h2; exact le_rfl
        nlinarith
      · dsimp only [wt]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ I ∈ S₁ ∪ S₂, (if I ∈ S₁ then wt₁ I else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_left, hS1_sum]
        have hs2 : ∑ I ∈ S₁ ∪ S₂, (if I ∈ S₂ then wt₂ I else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_right, hS2_sum]
        rw [hs1, hs2]; linarith
      · intro i
        dsimp only [wt]
        have hsplit : ∑ I ∈ S₁ ∪ S₂,
            (α * (if I ∈ S₁ then wt₁ I else 0) + β * (if I ∈ S₂ then wt₂ I else 0)) *
            (if i ∈ I then (1 : ℝ) else 0) =
            α * (∑ I ∈ S₁ ∪ S₂, if I ∈ S₁ then wt₁ I * (if i ∈ I then (1 : ℝ) else 0) else 0) +
            β * (∑ I ∈ S₁ ∪ S₂, if I ∈ S₂ then wt₂ I * (if i ∈ I then (1 : ℝ) else 0) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
        rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right,
          hS1_eq i, hS2_eq i]
        have hne : t₁ + t₂ ≠ 0 := by linarith
        by_cases h2 : i = i₂
        · subst h2; simp only [f₁, f₂, Function.update_self, α, β]; field_simp [hne]; ring
        · by_cases h1 : i = i₁
          · subst h1
            simp only [f₁, f₂, Function.update_of_ne h12, Function.update_self, α, β]
            field_simp [hne]; ring
          · simp only [f₁, f₂, Function.update_of_ne h2, Function.update_of_ne h1]
            linear_combination f i * hαβ

/-! ## Part 3.3: Simultaneous Block Diagonalization & Theorem 1 -/

private lemma Psi_Ma_quad_lower (L : M4) : -64 * hsNormSq L ≤ Psi_Ma L := by
  have hpar := (pauli4_orthonormal_and_parseval L).2.2.1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hpar
  have hA_nn : ∀ k, 0 ≤ A_sec k L := fun k => by
    unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold Psi_Ma
  linarith [hA_nn 0, hA_nn 1, hA_nn 2, hA_nn 3, hA_nn 4]

private lemma hsNormSq_eq_trace_conj (M : M4) : (hsNormSq M : ℂ) = (Mᴴ * M).trace := by
  unfold hsNormSq
  rw [Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Quadratic pinching extension)**:
Let `U = prodDiagMat u` be any product unitary, `R = pinch (prodDiag u) P`, and
`σ_U(P) = ‖P - R‖_F²`. Given Ma's attributed bound `Ψ_Ma(Q) ≤ U_*` on all rank-5 projectors `Q`
commuting with `U`:
1. `Ψ_Ma(P) ≤ U_* + 80 σ_U(P)`.
2. If `δ_U > 0` is a lower bound on all nonzero distances `|u_x - u_y|` between distinct
   eigenvalues of `U`, then `σ_U(P) ≤ ‖[U, P]‖_F² / δ_U²`. -/
theorem thm1_quadratic_pinching_extension
    (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (hMa : ∀ Q : M4, Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat u * Q = Q * prodDiagMat u → Psi_Ma Q ≤ U_star_Ma) :
    let v := prodDiag u
    let U := prodDiagMat u
    let R := pinch v P
    Psi_Ma P ≤ U_star_Ma + 80 * hsNormSq (P - R) ∧
    (∀ δ_U : ℝ, 0 < δ_U → (∀ x y : Q4, v x ≠ v y → δ_U ≤ ‖v x - v y‖) →
      hsNormSq (P - R) ≤ hsNormSq (U * P - P * U) / δ_U ^ 2) := by
  classical
  intro v U R
  have horth := pinch_pauli_orthogonality u hu P
  have hRH : Rᴴ = R := by
    ext x y
    simp only [R, pinch, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hxy : v y = v x
    · simp only [hxy, eq_comm, ↓reduceIte]
      have h := congr_fun (congr_fun hPH x) y
      simpa [Matrix.conjTranspose_apply] using h.symm
    · have hyx : v x ≠ v y := Ne.symm hxy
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
  -- Block-diagonal spectral decomposition of R within each eigenspace of U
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
            · simp [Matrix.one_apply, htz, Ne.symm htz]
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
  -- Apply hypersimplex convex decomposition to lam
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
          refine Finset.sum_congr rfl fun I _ => by
            simp [Qmat]
      _ = W * (Wᴴ * R * W) * Wᴴ := by rw [hdiag_sum, ← hW_diag]
      _ = (W * Wᴴ) * R * (W * Wᴴ) := by simp [Matrix.mul_assoc]
      _ = R := by rw [hW_unitR, Matrix.one_mul, Matrix.mul_one]
  -- Variance identity for A_sec k and hsNormSq
  have hB_mean_zero : ∀ k : ℕ, ∑ I ∈ S, (wt I : ℂ) * B_sec k R (Qmat I - R) = 0 := by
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
    unfold B_sec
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
      simp_rw [Complex.ofReal_mul, ← B_sec_self]
      have hexp : ∀ I ∈ S, (wt I : ℂ) * B_sec k (Qmat I) (Qmat I) =
          (wt I : ℂ) * B_sec k R R + (wt I : ℂ) * B_sec k R (Qmat I - R) +
          (wt I : ℂ) * star (B_sec k R (Qmat I - R)) + (wt I : ℂ) * B_sec k (Qmat I - R) (Qmat I - R) := by
        intro I _
        have hQeq : Qmat I = R + (Qmat I - R) := by abel
        conv_lhs => rw [hQeq]
        have h1 : B_sec k (R + (Qmat I - R)) (R + (Qmat I - R)) =
            B_sec k R R + B_sec k R (Qmat I - R) + B_sec k (Qmat I - R) R +
            B_sec k (Qmat I - R) (Qmat I - R) := by
          unfold B_sec
          simp_rw [Matrix.mul_add, Matrix.trace_add, star_add]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
        have hcs : B_sec k (Qmat I - R) R = star (B_sec k R (Qmat I - R)) := by
          unfold B_sec; rw [star_sum]
          refine Finset.sum_congr rfl fun w _ => by rw [star_mul, star_star, mul_comm]
        rw [h1, hcs]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ I ∈ S, (wt I : ℂ)) = 1 := by exact_mod_cast hS_sum
      have hstar0 : ∑ I ∈ S, (wt I : ℂ) * star (B_sec k R (Qmat I - R)) = 0 := by
        have hs := congrArg star (hB_mean_zero k)
        rw [star_sum, star_zero] at hs
        rw [← hs]
        refine Finset.sum_congr rfl fun I _ => by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [h1, one_mul, hB_mean_zero k, hstar0]; ring
    exact_mod_cast hC
  have hPsi_var : ∑ I ∈ S, wt I * Psi_Ma (Qmat I) =
      Psi_Ma R + ∑ I ∈ S, wt I * Psi_Ma (Qmat I - R) := by
    unfold Psi_Ma
    have hL : ∑ I ∈ S, wt I * (A_sec 1 (Qmat I) - 11 / 10 * A_sec 3 (Qmat I) - 4 * A_sec 4 (Qmat I)) =
        (∑ I ∈ S, wt I * A_sec 1 (Qmat I)) - 11 / 10 * (∑ I ∈ S, wt I * A_sec 3 (Qmat I)) -
        4 * (∑ I ∈ S, wt I * A_sec 4 (Qmat I)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hR : ∑ I ∈ S, wt I * (A_sec 1 (Qmat I - R) - 11 / 10 * A_sec 3 (Qmat I - R) - 4 * A_sec 4 (Qmat I - R)) =
        (∑ I ∈ S, wt I * A_sec 1 (Qmat I - R)) - 11 / 10 * (∑ I ∈ S, wt I * A_sec 3 (Qmat I - R)) -
        4 * (∑ I ∈ S, wt I * A_sec 4 (Qmat I - R)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hL, hR, hA_var 1, hA_var 3, hA_var 4]; ring
  have hhs_var : ∑ I ∈ S, wt I * hsNormSq (Qmat I - R) = hsNormSq (P - R) := by
    have hPnorm : hsNormSq P = 5 := by
      have h := hsNormSq_eq_trace_conj P
      rw [hPH, hP2, hP5] at h; exact_mod_cast h
    have hC : ((∑ I ∈ S, wt I * hsNormSq (Qmat I - R) : ℝ) : ℂ) = ((5 - hsNormSq R : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sub, hsNormSq_eq_trace_conj R]
      have hterm : ∀ I ∈ S, ((wt I * hsNormSq (Qmat I - R) : ℝ) : ℂ) =
          (wt I : ℂ) * 5 - (wt I : ℂ) * (Qmat I * R).trace - (wt I : ℂ) * (R * Qmat I).trace +
          (wt I : ℂ) * (Rᴴ * R).trace := by
        intro I hI
        rw [Complex.ofReal_mul, hsNormSq_eq_trace_conj]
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
    linarith [horth.2.2.2]
  have hMa_avg : ∑ I ∈ S, wt I * Psi_Ma (Qmat I) ≤ U_star_Ma := by
    calc ∑ I ∈ S, wt I * Psi_Ma (Qmat I)
        ≤ ∑ I ∈ S, wt I * U_star_Ma := by
          refine Finset.sum_le_sum fun I hI => ?_
          have ⟨hQH, hQ2, hQ5, hQcomm⟩ := hQ_props I hI
          exact mul_le_mul_of_nonneg_left (hMa (Qmat I) hQH hQ2 hQ5 hQcomm) (hS_nn I hI)
      _ = (∑ I ∈ S, wt I) * U_star_Ma := (Finset.sum_mul _ _ _).symm
      _ = U_star_Ma := by rw [hS_sum, one_mul]
  have hPsi_R_le : Psi_Ma R ≤ U_star_Ma + 64 * hsNormSq (P - R) := by
    have hlb : -64 * hsNormSq (P - R) ≤ ∑ I ∈ S, wt I * Psi_Ma (Qmat I - R) := by
      rw [← hhs_var, Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI => ?_
      have h1 := Psi_Ma_quad_lower (Qmat I - R)
      calc -64 * (wt I * hsNormSq (Qmat I - R)) = wt I * (-64 * hsNormSq (Qmat I - R)) := by ring
        _ ≤ wt I * Psi_Ma (Qmat I - R) := mul_le_mul_of_nonneg_left h1 (hS_nn I hI)
    linarith
  have hmain : Psi_Ma P ≤ U_star_Ma + 80 * hsNormSq (P - R) := by
    linarith [horth.2.1, horth.2.2.1]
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
  · simp [R, pinch, hxy]
  · simp only [R, pinch, Matrix.sub_apply, Matrix.of_apply, hxy, ↓reduceIte, sub_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hδ) (hgap x y hxy) 2) (sq_nonneg _)

/-! ## Part 3.4: Section 3 Positive Weight Bound, Rational Table & All-Activity / Parity Gaps -/

/-- **Section 3 positive-weight projector bound**:
Under `Ψ_Ma(P) ≤ U_* + 80 σ_U(P)`, the Section 3 weight vector `wa_vec` satisfies
`b_{wa}(P) ≤ 1 + (53/100000) σ_U(P)`. -/
theorem b_wt_wa_le (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5)
    (σ : ℝ) (hPsi : Psi_Ma P ≤ U_star_Ma + 80 * σ) :
    b_wt wa_vec P ≤ 1 + (53 / 100000 : ℝ) * σ := by
  have ⟨hA0, hAsum⟩ := rank5_proj_A_sec_zero_and_sum P hPH hP2 hP5
  rw [Fin.sum_univ_five] at hAsum
  change A_sec 0 P + A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 80 at hAsum
  unfold Psi_Ma U_star_Ma at hPsi
  unfold b_wt q_bell wa_vec
  rw [Fin.sum_univ_five]
  change (4879994409 / 4880000000 : ℝ) * (A_sec 0 P / 80) +
    (4881263209 / 4880000000) * (A_sec 1 P / 80) +
    (4878676809 / 4880000000) * (A_sec 2 P / 80) +
    (4875831769 / 4880000000) * (A_sec 3 P / 80) +
    (4868331209 / 4880000000) * (A_sec 4 P / 80) ≤ 1 + (53 / 100000 : ℝ) * σ
  linarith

/-- **Section 3 exact rational threshold table**:
Strict monotonicity of `H_{wa}` on `[0, 1]` and all four rational lower bounds on
`w_min * H_{wa}(f_l - ε) / (53/100000)` at `ε ∈ {0, 1e-8, 1.5e-8, 1.9e-8}`. -/
theorem section3_all_activity_rational_table :
    StrictMonoOn (H_wt wa_vec) (Set.Icc 0 1) ∧
    (194 : ℝ) / 10 ^ 6 < (4868331209 / 4880000000 : ℝ) * H_wt wa_vec f_lo_pst / (53 / 100000) ∧
    (938 : ℝ) / 10 ^ 7 < (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 1 / 10 ^ 8) / (53 / 100000) ∧
    (435 : ℝ) / 10 ^ 7 < (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 15 / 10 ^ 9) / (53 / 100000) ∧
    (323 : ℝ) / 10 ^ 8 < (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 19 / 10 ^ 9) / (53 / 100000) := by
  have hmono : StrictMonoOn (H_wt wa_vec) (Set.Icc 0 1) := by
    apply H_wt_strictMono_of_bernstein_desc wa_vec <;>
      · unfold wa_vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        norm_num
  refine ⟨hmono, ?_, ?_, ?_, ?_⟩ <;>
    · unfold H_wt p_iso wa_vec f_lo_pst
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num

/-- **Section 3 all-activity symmetry gap & product-parity commutator bound**:
Given Ma's attributed bound (4) on every component's product unitary `U_i`:
1. Exact all-activity symmetry (`σ_{U_i}(P_i) = 0` for all `i`) implies `F < f - 1.9 · 10⁻⁸`.
2. At `F ≥ f - 10⁻⁸`, `∑_i μ_i σ_{U_i}(P_i) > 0.0000938`.
3. For a product parity (`δ_U = 2`) at `F ≥ f - 10⁻⁸`, `∑_i μ_i ‖[U_i, P_i]‖_F² > 0.0003752`. -/
theorem section3_all_activity_and_parity_gaps {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (X P : ι → M4) (u : ι → Fin 4 → Bool → ℂ) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hX1 : ∀ i, hsNormSq (X i) = 1)
    (hPH : ∀ i, (P i)ᴴ = P i) (hP2 : ∀ i, P i * P i = P i) (hP5 : ∀ i, (P i).trace = 5)
    (hu : ∀ i k b, ‖u i k b‖ = 1)
    (hsupp : ∀ i, P i * X i = X i ∨ P i * (X i)ᴴ = (X i)ᴴ)
    (hmean_tr : ∑ i : ι, μ i * (‖(X i).trace‖ ^ 2 / 5) = 16 * F ^ 4 / 5)
    (hmean_p : ∀ k : Fin 5, ∑ i : ι, μ i * p_bell k.val (X i) = p_iso F k)
    (hMa : ∀ i (Q : M4), Qᴴ = Q → Q * Q = Q → Q.trace = 5 →
      prodDiagMat (u i) * Q = Q * prodDiagMat (u i) → Psi_Ma Q ≤ U_star_Ma) :
    let σ : ι → ℝ := fun i => hsNormSq (P i - pinch (prodDiag (u i)) (P i))
    ((∀ i, σ i = 0) → F < f_end - 19 / 10 ^ 9) ∧
    (f_end - 1 / 10 ^ 8 ≤ F → (938 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i) ∧
    (f_end - 1 / 10 ^ 8 ≤ F →
      (∀ i (x y : Q4), prodDiag (u i) x ≠ prodDiag (u i) y → (2 : ℝ) ≤ ‖prodDiag (u i) x - prodDiag (u i) y‖) →
      (3752 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i *
        hsNormSq (prodDiagMat (u i) * P i - P i * prodDiagMat (u i))) := by
  intro σ
  have hw_ge : ∀ k : Fin 5, (4868331209 / 4880000000 : ℝ) ≤ wa_vec k := by
    intro k; fin_cases k <;> unfold wa_vec <;> norm_num
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_le : ∀ i, b_wt wa_vec (P i) ≤ 1 + (53 / 100000 : ℝ) * σ i := fun i =>
    b_wt_wa_le (P i) (hPH i) (hP2 i) (hP5 i) (σ i)
      (thm1_quadratic_pinching_extension (u i) (hu i) (P i) (hPH i) (hP2 i) (hP5 i) (hMa i)).1
  have hσ_lb : (4868331209 / 4880000000 : ℝ) * H_wt wa_vec F / (53 / 100000) ≤ ∑ i : ι, μ i * σ i :=
    eq3_ensemble_transfer_lower_bound μ X P F wa_vec (4868331209 / 4880000000) (53 / 100000)
      σ hμ_nn hX1 hsupp hmean_tr hmean_p (by norm_num) hw_ge (by norm_num) hσ_nn hb_le
  have htab := section3_all_activity_rational_table
  have hfl : f_lo_pst < f_end := f_end_bounds.1
  refine ⟨?_, ?_, ?_⟩
  · intro hσ0
    by_contra hge; push Not at hge
    have hlt : f_lo_pst - 19 / 10 ^ 9 < F := by linarith
    have hH_lt : H_wt wa_vec (f_lo_pst - 19 / 10 ^ 9) < H_wt wa_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have h0 : ∑ i : ι, μ i * σ i = 0 := by simp [hσ0]
    have hmul : (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 19 / 10 ^ 9) / (53 / 100000) <
        (4868331209 / 4880000000 : ℝ) * H_wt wa_vec F / (53 / 100000) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
    linarith [htab.2.2.2.2]
  · intro hFge
    have hlt : f_lo_pst - 1 / 10 ^ 8 < F := by linarith
    have hH_lt : H_wt wa_vec (f_lo_pst - 1 / 10 ^ 8) < H_wt wa_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have hmul : (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 1 / 10 ^ 8) / (53 / 100000) <
        (4868331209 / 4880000000 : ℝ) * H_wt wa_vec F / (53 / 100000) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
    linarith [htab.2.2.1]
  · intro hFge hpar
    have hlt : f_lo_pst - 1 / 10 ^ 8 < F := by linarith
    have hH_lt : H_wt wa_vec (f_lo_pst - 1 / 10 ^ 8) < H_wt wa_vec F :=
      htab.1 ⟨by unfold f_lo_pst; norm_num, by unfold f_lo_pst; norm_num⟩ ⟨hF0, hF1⟩ hlt
    have hmul : (4868331209 / 4880000000 : ℝ) * H_wt wa_vec (f_lo_pst - 1 / 10 ^ 8) / (53 / 100000) <
        (4868331209 / 4880000000 : ℝ) * H_wt wa_vec F / (53 / 100000) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH_lt (by norm_num)) (by norm_num)
    have hσgt : (938 : ℝ) / 10 ^ 7 < ∑ i : ι, μ i * σ i := by linarith [htab.2.2.1]
    have hcomm : 4 * ∑ i : ι, μ i * σ i ≤ ∑ i : ι, μ i *
        hsNormSq (prodDiagMat (u i) * P i - P i * prodDiagMat (u i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hc := (thm1_quadratic_pinching_extension (u i) (hu i) (P i) (hPH i) (hP2 i) (hP5 i)
        (hMa i)).2 2 (by norm_num) (hpar i)
      have h4 : 4 * σ i ≤ hsNormSq (prodDiagMat (u i) * P i - P i * prodDiagMat (u i)) := by
        dsimp only [σ]; linarith
      calc 4 * (μ i * σ i) = μ i * (4 * σ i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hμ_nn i)
    linarith

end IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

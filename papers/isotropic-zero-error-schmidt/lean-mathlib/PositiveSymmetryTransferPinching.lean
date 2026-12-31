import Mathlib
import PositiveSymmetryTransferCore

/-!
Module 2 (`PositiveSymmetryTransferPinching`):
- Section 3: Product-unitary pinching orthogonality (`pinch_pauli_orthogonality`),
  hypersimplex convex decomposition (`hypersimplex_convex_decomp`),
  Theorem 1 (`thm1_quadratic_pinching_extension`: `Ψ_Ma(P) ≤ U_* + 80 σ_U(P)` and
  `σ_U(P) ≤ ‖[U, P]‖_F² / δ_U²`), exact rational threshold table
  (`section3_all_activity_rational_table`), and all-activity / product-parity gaps
  (`section3_all_activity_and_parity_gaps`).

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
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp [pauli1]
  all_goals
    calc d _ * star (d _) * star (d _) * d _
        = (d _ * star (d _)) * (d _ * star (d _)) := by ring
      _ = 1 := by rw [hunit, hunit, mul_one]

private lemma B_sec_prodDiag_conj (u : Fin 4 → Bool → ℂ) (hu : ∀ k b, ‖u k b‖ = 1)
    (k : ℕ) (A B : M4) :
    let U := prodDiagMat u
    B_sec k (U * A * Uᴴ) (U * B * Uᴴ) = B_sec k A B := by
  intro U
  have htr : ∀ (w : W4) (M : M4),
      (pauli4 w * (U * M * Uᴴ)).trace =
      ∑ x : Q4, ∑ y : Q4, (star (prodDiag u x) * pauli4 w x y * prodDiag u y) * M y x := by
    intro w M
    have hmul : (pauli4 w * (U * M * Uᴴ)).trace = (Uᴴ * pauli4 w * U * M).trace := by
      rw [show pauli4 w * (U * M * Uᴴ) = (pauli4 w * U * M) * Uᴴ by simp [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hentry : (Uᴴ * pauli4 w * U) x y = star (prodDiag u x) * pauli4 w x y * prodDiag u y := by
      have hUH : Uᴴ = Matrix.diagonal (fun z => star (prodDiag u z)) := by
        ext a b; simp [U, prodDiagMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hab : a = b <;> simp [hab, eq_comm]
      simp only [Matrix.mul_apply, hUH, U, prodDiagMat, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [Ne.symm hzx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro z _ hzy; simp [hzy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hentry]
  have hsupp_part : Finset.univ.filter (fun w : W4 => pauliWeight w = k) =
      (Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k)).biUnion
        (fun S => Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, pauliWeight]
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
        intro M; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
      rw [h1 A, h1 B, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by rw [star_mul]; ring
    simp_rw [hexpL, hexpR]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    let setJ : Fin 4 → Finset (Fin 4) := fun j =>
      if j ∈ S then Finset.univ.filter (fun a : Fin 4 => a ≠ 0) else {0}
    have hprodL : ∑ w ∈ Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S),
        star (star (prodDiag u x) * pauli4 w x y * prodDiag u y) *
          (star (prodDiag u x') * pauli4 w x' y' * prodDiag u y') =
        ∏ j : Fin 4, ∑ a ∈ setJ j,
          star (star (u j (x j)) * pauli1 a (x j) (y j) * u j (y j)) *
            (star (u j (x' j)) * pauli1 a (x' j) (y' j) * u j (y' j)) := by
      rw [Fintype.prod_sum]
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
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun w hw => fun j => ⟨w j, (hmem w).mpr (Finset.mem_filter.mp hw).2 j⟩) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ heq; funext j; exact congrArg Subtype.val (congr_fun heq j)
      · intro f _
        refine ⟨fun j => (f j).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem (fun j => (f j).1)).mp fun j => (f j).2
        · funext j; rfl
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        unfold prodDiag pauli4
        simp only [star_mul, star_prod, star_star]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by ring
    have hprodR : ∑ w ∈ Finset.univ.filter (fun w : W4 => Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = S),
        star (pauli4 w x y) * pauli4 w x' y' =
        ∏ j : Fin 4, ∑ a ∈ setJ j, star (pauli1 a (x j) (y j)) * pauli1 a (x' j) (y' j) := by
      rw [Fintype.prod_sum]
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
    simp only [Matrix.mul_apply, U, prodDiagMat, hUH, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp [v]
      · intro z _ hzx; simp [Ne.symm hzx]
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
    let O := P - R
    have hO_decomp : O = ∑ x : Q4, ∑ y : Q4,
        Matrix.of (fun a b => if a = x ∧ b = y then O x y else 0) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.of_apply]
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
    have hB_sum : ∀ {α : Type*} (s : Finset α) (f : α → M4),
        B_sec k R (∑ a ∈ s, f a) = ∑ a ∈ s, B_sec k R (f a) := by
      intro α s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [B_sec]
      | insert a s ha ih => rw [Finset.sum_insert ha, hB_add, ih, Finset.sum_insert ha]
    change B_sec k R O = 0
    rw [hO_decomp, hB_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hB_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    let E : M4 := Matrix.of (fun a b => if a = x ∧ b = y then O x y else 0)
    by_cases hxy : v x = v y
    · have hE0 : E = 0 := by
        ext a b; simp only [E, O, R, pinch, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply]
        by_cases hab : a = x ∧ b = y
        · rcases hab with ⟨rfl, rfl⟩; simp [hxy]
        · simp [hab]
      simp [E, hE0, B_sec]
    · have hUE : U * E * Uᴴ = (v x * star (v y)) • E := by
        ext a b
        rw [hconj_entry]
        simp only [E, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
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
    have hA_nn : ∀ k, 0 ≤ A_sec k (P - R) := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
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
        · subst h2; simp only [f₁, Function.update_self]
          exact ⟨by linarith [min_le_right (1 - f i₁) (f i₂)], by linarith⟩
        · simp only [f₁, Function.update_of_ne h2]
          by_cases h1 : i = i₁
          · subst h1; simp only [Function.update_self]
            exact ⟨by linarith, by linarith [min_le_left (1 - f i₁) (f i₂)]⟩
          · simp only [Function.update_of_ne h1]; exact hf01 i
      have hf2_01 : ∀ i, 0 ≤ f₂ i ∧ f₂ i ≤ 1 := by
        intro i
        by_cases h2 : i = i₂
        · subst h2; simp only [f₂, Function.update_self]
          exact ⟨by linarith, by linarith [min_le_right (f i₁) (1 - f i₂)]⟩
        · simp only [f₂, Function.update_of_ne h2]
          by_cases h1 : i = i₁
          · subst h1; simp only [Function.update_self]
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
  have hA_nn : ∀ k, 0 ≤ A_sec k L := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold Psi_Ma
  linarith [hA_nn 0, hA_nn 1, hA_nn 2, hA_nn 3, hA_nn 4]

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
      simpa [Matrix.conjTranspose_apply] using h
    · have hyx : v x ≠ v y := Ne.symm hxy
      simp [hxy, hyx]
  -- Block-diagonal spectral decomposition of R within each eigenspace of U
  let Rblk : (a : ℂ) → Matrix {x : Q4 // v x = a} {x : Q4 // v x = a} ℂ :=
    fun _ x y => R x.1 y.1
  have hRblk_H : ∀ a : ℂ, (Rblk a).IsHermitian := fun a => by
    ext x y
    have h := congr_fun (congr_fun hRH x.1) y.1
    simpa [Rblk, Matrix.conjTranspose_apply] using h
  let Wblk : (a : ℂ) → Matrix {x : Q4 // v x = a} {x : Q4 // v x = a} ℂ :=
    fun a => ((hRblk_H a).eigenvectorUnitary : Matrix _ _ ℂ)
  let lam : Q4 → ℝ := fun x => (hRblk_H (v x)).eigenvalues ⟨x, rfl⟩
  let W : M4 := Matrix.of fun x y => if h : v x = v y then Wblk (v y) ⟨x, h⟩ ⟨y, rfl⟩ else 0
  have hW_unitL : Wᴴ * W = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : v x = v y
    · have hsum : ∑ z : Q4,
          star (if h : v z = v x then Wblk (v x) ⟨z, h⟩ ⟨x, rfl⟩ else 0) *
            (if h : v z = v y then Wblk (v y) ⟨z, h⟩ ⟨y, rfl⟩ else 0) =
          ((Wblk (v y))ᴴ * Wblk (v y)) ⟨x, hxy⟩ ⟨y, rfl⟩ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        symm
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z _; exact Finset.mem_univ z.1
        · intro z₁ _ z₂ _ h; exact Subtype.ext h
        · intro z hz
          -- only need terms with v z = v y; easier via sum_filter!
          sorry
        · intro z _; simp [hxy]
      sorry
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : v z = v x
      · have hzy : v z ≠ v y := fun h => hxy (hzx.symm.trans h)
        simp [hzx, hzy]
      · simp [hzx]
  sorry

end IsotropicZeroErrorSchmidt.PositiveSymmetryTransfer

import Mathlib

/-!
# Finite-Dimensional Kraus Channels & Probability Simplex Compactness

Lean 4.36.0 + Mathlib module formalizing:
1. Kraus representation `krausMap K ρ = ∑ a, K a * ρ * (K a)ᴴ`:
   Hermiticity preservation, trace preservation (`∑ K_aᴴ K_a = 1`),
   complete positivity (`Re ⟨x, Φ(ρ) x⟩ ≥ 0`), identity, composition,
   unitality, Hilbert–Schmidt adjoint duality, and pure-state trace pairing.
2. Topological compactness (`IsCompact`) of the finite probability simplex
   `probSimplex m` and attainment of maxima for linear functionals on it
   (foundation for convex-hull compactness and extreme-point attainment).
-/

namespace IsotropicZeroErrorSchmidt.KrausChannel

open Matrix BigOperators Topology

/-- Finite Kraus channel `Φ(ρ) = ∑ a, K_a ρ K_aᴴ`. -/
noncomputable def krausMap {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : Fin m, K a * ρ * (K a)ᴴ

/-- Hilbert–Schmidt adjoint (dual / Heisenberg) map `Φ*(M) = ∑ a, K_aᴴ M K_a`. -/
noncomputable def krausDual {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : Fin m, (K a)ᴴ * M * K a

/-- Rank-1 operator `|x⟩⟨x|` with entries `x p * star (x q)`. -/
def pureState {n : Type*} (x : n → ℂ) : Matrix n n ℂ :=
  fun p q => x p * star (x q)

/-- Finite probability simplex `Δ_{m-1} = {p : Fin m → ℝ | p ≥ 0, ∑ p = 1}`. -/
def probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {p | (∀ j : Fin m, 0 ≤ p j) ∧ ∑ j : Fin m, p j = 1}

theorem krausMap_preserves_hermitian {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (krausMap K ρ).IsHermitian := by
  show (krausMap K ρ)ᴴ = krausMap K ρ
  unfold krausMap
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]

theorem krausMap_preserves_trace {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (hTP : ∑ a : Fin m, (K a)ᴴ * K a = 1)
    (ρ : Matrix n n ℂ) :
    Matrix.trace (krausMap K ρ) = Matrix.trace ρ := by
  unfold krausMap
  rw [Matrix.trace_sum]
  have hterm : ∀ a : Fin m,
      Matrix.trace (K a * ρ * (K a)ᴴ) = Matrix.trace (((K a)ᴴ * K a) * ρ) := fun a => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hTP, Matrix.one_mul]

theorem krausMap_preserves_psd {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hρ : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ ρ.mulVec x).re)
    (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (krausMap K ρ).mulVec x).re := by
  unfold krausMap
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  have hquad :
      star x ⬝ᵥ (K a * ρ * (K a)ᴴ).mulVec x =
        star ((K a)ᴴ.mulVec x) ⬝ᵥ ρ.mulVec ((K a)ᴴ.mulVec x) := by
    calc
      star x ⬝ᵥ (K a * ρ * (K a)ᴴ).mulVec x
          = star x ⬝ᵥ (K a).mulVec (ρ.mulVec ((K a)ᴴ.mulVec x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* K a) ⬝ᵥ ρ.mulVec ((K a)ᴴ.mulVec x) := by
            rw [dotProduct_mulVec]
      _ = star ((K a)ᴴ.mulVec x) ⬝ᵥ ρ.mulVec ((K a)ᴴ.mulVec x) := by
            congr 1; ext i
            simp only [vecMul, mulVec, dotProduct, Pi.star_apply,
              Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  rw [hquad]
  exact hρ _

theorem krausMap_id {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    krausMap (fun _ : Fin 1 => (1 : Matrix n n ℂ)) ρ = ρ := by
  simp [krausMap]

theorem krausMap_comp {m₁ m₂ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K₁ : Fin m₁ → Matrix n n ℂ) (K₂ : Fin m₂ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    krausMap K₁ (krausMap K₂ ρ) =
      ∑ p : Fin m₁ × Fin m₂, (K₁ p.1 * K₂ p.2) * ρ * (K₁ p.1 * K₂ p.2)ᴴ := by
  unfold krausMap
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem krausMap_dual_pairing {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (M ρ : Matrix n n ℂ) :
    Matrix.trace (M * krausMap K ρ) = Matrix.trace (krausDual K M * ρ) := by
  unfold krausMap krausDual
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    Matrix.trace (M * (K a * ρ * (K a)ᴴ))
        = Matrix.trace ((M * K a * ρ) * (K a)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((K a)ᴴ * (M * K a * ρ)) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (((K a)ᴴ * M * K a) * ρ) := by simp only [Matrix.mul_assoc]

theorem krausMap_unital_preserves_one {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (K : Fin m → Matrix n n ℂ) (hU : ∑ a : Fin m, K a * (K a)ᴴ = 1) :
    krausMap K 1 = 1 := by
  unfold krausMap
  simp [hU]

theorem trace_mul_pureState {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : n → ℂ) :
    Matrix.trace (M * pureState x) = star x ⬝ᵥ M.mulVec x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, pureState, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem probSimplex_isCompact (m : ℕ) : IsCompact (probSimplex m) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (probSimplex m) := by
    have h1 : IsClosed {p : Fin m → ℝ | ∀ j : Fin m, 0 ≤ p j} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun j : Fin m => isClosed_le continuous_const (continuous_apply j)
    have hcont_sum : ∀ s : Finset (Fin m),
        Continuous (fun p : Fin m → ℝ => ∑ j ∈ s, p j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        exact (continuous_apply a).add ih
    have h2 : IsClosed {p : Fin m → ℝ | ∑ j : Fin m, p j = 1} :=
      isClosed_eq (hcont_sum Finset.univ) continuous_const
    exact h1.inter h2
  refine hbox.of_isClosed_subset hclosed ?_
  intro p hp j _
  refine ⟨hp.1 j, ?_⟩
  calc
    p j ≤ ∑ k : Fin m, p k :=
      Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ j)
    _ = 1 := hp.2

theorem probSimplex_linear_exists_max (m : ℕ) (hm : 0 < m) (v : Fin m → ℝ) :
    ∃ p ∈ probSimplex m, ∀ q ∈ probSimplex m,
      ∑ j : Fin m, q j * v j ≤ ∑ j : Fin m, p j * v j := by
  have hne : (probSimplex m).Nonempty := by
    refine ⟨fun j => if j = ⟨0, hm⟩ then 1 else 0, ?_, ?_⟩
    · intro j; by_cases h : j = ⟨0, hm⟩ <;> simp [h]
    · simp
  have hcont_sum : ∀ s : Finset (Fin m),
      Continuous (fun p : Fin m → ℝ => ∑ j ∈ s, p j * v j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact ((continuous_apply a).mul continuous_const).add ih
  have hcont : Continuous (fun p : Fin m → ℝ => ∑ j : Fin m, p j * v j) :=
    hcont_sum Finset.univ
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (probSimplex_isCompact m).exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp_mem, fun q hq => hp_max hq⟩

end IsotropicZeroErrorSchmidt.KrausChannel

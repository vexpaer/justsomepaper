import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Universal Quantum Non-Embeddability Obstruction for Square-Containing GPTs (F12)

This file formalizes the universal finite-dimensional complex quantum non-embeddability
theorem used to refute Open Quantum Problem F12.

Main results:
- `posSemidef_exists_sqrt`: Every complex positive semidefinite matrix `A` admits a Hermitian
  square root `S` with `Sᴴ = S` and `S * S = A`.
- `posSemidef_trace_mul_re_nonneg`: For `A, B : Matrix (Fin d) (Fin d) ℂ` positive semidefinite,
  `0 ≤ (A * B).trace.re`.
- `posSemidef_mul_eq_zero_of_trace_mul_eq_zero`: If `A.PosSemidef`, `B.PosSemidef`, and
  `(A * B).trace = 0`, then `A * B = 0`.
- `no_quantum_embedding_of_square_gadget`: Any GPT whose state space `Ω` contains four states
  `ω₀₀, ω₀₁, ω₁₀, ω₁₁` satisfying the affine square identity `ω₀₀ + ω₁₁ = ω₀₁ + ω₁₀` and whose
  effect set `Eff` contains two effects `eₓ, eᵧ` satisfying `eₓ ω₀₀ = 1`, `eᵧ ω₀₀ = 1`,
  `eₓ ω₁₀ = 0`, `eᵧ ω₀₁ = 0` admits NO linear state-and-effect embedding into finite-dimensional
  complex quantum theory `Matrix (Fin d) (Fin d) ℂ` for any `d : ℕ`.
-/

namespace F12Counterexample

open scoped BigOperators Matrix ComplexOrder

/-- A complex `d × d` matrix is a density operator if it is positive semidefinite with trace `1`. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A complex `d × d` matrix is a quantum effect if `0 ≤ E ≤ I`, i.e., `E` and `1 - E` are PSD. -/
def IsQuantumEffect {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Existence of a linear state-and-effect embedding of a GPT `(Ω, Eff)` into finite-dimensional
complex quantum theory of some dimension `d : ℕ`. -/
def HasQuantumEmbedding {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : Set V) (Eff : Set (V →ₗ[ℝ] ℝ)) : Prop :=
  ∃ (d : ℕ) (Φ : V →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ),
    (∀ ω ∈ Ω, IsDensityMatrix (Φ ω)) ∧
    (∀ e ∈ Eff, ∃ E : Matrix (Fin d) (Fin d) ℂ,
      IsQuantumEffect E ∧ ∀ ω ∈ Ω, (E * Φ ω).trace = (e ω : ℂ))

/-- Every complex positive semidefinite matrix admits a Hermitian square root `S` (`Sᴴ = S`, `S * S = A`). -/
lemma posSemidef_exists_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix (Fin d) (Fin d) ℂ, Sᴴ = S ∧ S * S = A := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hA.isHermitian.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (Real.sqrt (ev i) : ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hD_sq : D * D = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hnn : 0 ≤ ev i := hA.eigenvalues_nonneg i
    norm_cast
    exact Real.mul_self_sqrt hnn
  refine ⟨U * D * Uᴴ, ?_, ?_⟩
  · simp [Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  · calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by rw [hD_sq]
      _ = A := hspec.symm

/-- Helper: `trace (M * Mᴴ) = ∑ i j, ‖M i j‖^2` (as a real number cast to `ℂ`). -/
lemma trace_mul_conjTranspose_eq_sum_norm_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (M * Mᴴ).trace = ((∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  congr 1; ext i; congr 1; ext j
  change M i j * (starRingEnd ℂ) (M i j) = ((‖M i j‖ : ℂ) ^ 2)
  rw [Complex.mul_conj']

/-- If `(M * Mᴴ).trace = 0`, then `M = 0`. -/
lemma eq_zero_of_trace_mul_conjTranspose_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (h : (M * Mᴴ).trace = 0) : M = 0 := by
  rw [trace_mul_conjTranspose_eq_sum_norm_sq] at h
  have hreal : ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 = 0 := by
    exact_mod_cast h
  ext i j
  have hi : ∑ j' : Fin d, ‖M i j'‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg _).mp hreal i (Finset.mem_univ i)
  have hj : ‖M i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- For positive semidefinite matrices `A, B`, `(A * B).trace` has nonnegative real part. -/
lemma posSemidef_trace_mul_re_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  rcases posSemidef_exists_sqrt hA with ⟨S, hSH, hS⟩
  rcases posSemidef_exists_sqrt hB with ⟨T, hTH, hT⟩
  have htr : (A * B).trace = ((S * T) * (S * T)ᴴ).trace := by
    rw [Matrix.conjTranspose_mul, hSH, hTH]
    calc (A * B).trace
        = ((S * S) * (T * T)).trace := by rw [hS, hT]
      _ = (S * (S * T * T)).trace := by simp [Matrix.mul_assoc]
      _ = ((S * T * T) * S).trace := Matrix.trace_mul_comm S (S * T * T)
      _ = ((S * T) * (T * S)).trace := by simp [Matrix.mul_assoc]
  rw [htr, trace_mul_conjTranspose_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `A, B` are positive semidefinite and `(A * B).trace = 0`, then `A * B = 0`. -/
lemma posSemidef_mul_eq_zero_of_trace_mul_eq_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr0 : (A * B).trace = 0) : A * B = 0 := by
  rcases posSemidef_exists_sqrt hA with ⟨S, hSH, hS⟩
  rcases posSemidef_exists_sqrt hB with ⟨T, hTH, hT⟩
  have htr : ((S * T) * (S * T)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_mul, hSH, hTH]
    calc ((S * T) * (T * S)).trace
        = ((S * T * T) * S).trace := by simp [Matrix.mul_assoc]
      _ = (S * (S * T * T)).trace := (Matrix.trace_mul_comm S (S * T * T)).symm
      _ = ((S * S) * (T * T)).trace := by simp [Matrix.mul_assoc]
      _ = (A * B).trace := by rw [hS, hT]
      _ = 0 := htr0
  have hST : S * T = 0 := eq_zero_of_trace_mul_conjTranspose_eq_zero htr
  calc A * B = (S * S) * (T * T) := by rw [hS, hT]
    _ = S * (S * T) * T := by simp [Matrix.mul_assoc]
    _ = S * 0 * T := by rw [hST]
    _ = 0 := by simp

/-- **Theorem 1 (Universal Quantum Non-Embeddability of Square-Containing GPTs)**:
Any GPT `(Ω, Eff)` containing four states `ω₀₀, ω₀₁, ω₁₀, ω₁₁ ∈ Ω` with
`ω₀₀ + ω₁₁ = ω₀₁ + ω₁₀` and two effects `eₓ, eᵧ ∈ Eff` with
`eₓ ω₀₀ = 1`, `eᵧ ω₀₀ = 1`, `eₓ ω₁₀ = 0`, `eᵧ ω₀₁ = 0`
cannot embed linearly into finite-dimensional complex quantum theory of any dimension `d`. -/
theorem no_quantum_embedding_of_square_gadget {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ω : Set V} {Eff : Set (V →ₗ[ℝ] ℝ)}
    {ω₀₀ ω₀₁ ω₁₀ ω₁₁ : V}
    (h00 : ω₀₀ ∈ Ω) (h01 : ω₀₁ ∈ Ω) (h10 : ω₁₀ ∈ Ω) (h11 : ω₁₁ ∈ Ω)
    (hsq : ω₀₀ + ω₁₁ = ω₀₁ + ω₁₀)
    {eₓ eᵧ : V →ₗ[ℝ] ℝ} (hex : eₓ ∈ Eff) (hey : eᵧ ∈ Eff)
    (hx00 : eₓ ω₀₀ = 1) (hy00 : eᵧ ω₀₀ = 1)
    (hx10 : eₓ ω₁₀ = 0) (hy01 : eᵧ ω₀₁ = 0) :
    ¬ HasQuantumEmbedding Ω Eff := by
  rintro ⟨d, Φ, hΦ_dens, hΦ_eff⟩
  set ρ₀₀ := Φ ω₀₀
  set ρ₀₁ := Φ ω₀₁
  set ρ₁₀ := Φ ω₁₀
  set ρ₁₁ := Φ ω₁₁
  have hρ00 := hΦ_dens ω₀₀ h00
  have hρ01 := hΦ_dens ω₀₁ h01
  have hρ10 := hΦ_dens ω₁₀ h10
  have hρ11 := hΦ_dens ω₁₁ h11
  rcases hΦ_eff eₓ hex with ⟨Ex, hEx, hEx_eval⟩
  rcases hΦ_eff eᵧ hey with ⟨Ey, hEy, hEy_eval⟩
  have h1Ex : ((1 - Ex) * ρ₀₀).trace = 0 := by
    rw [sub_mul, one_mul, Matrix.trace_sub, hρ00.2, hEx_eval ω₀₀ h00, hx00]
    simp
  have hEx00 : Ex * ρ₀₀ = ρ₀₀ := by
    have h0 := posSemidef_mul_eq_zero_of_trace_mul_eq_zero hEx.2 hρ00.1 h1Ex
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hEx10 : Ex * ρ₁₀ = 0 :=
    posSemidef_mul_eq_zero_of_trace_mul_eq_zero hEx.1 hρ10.1 (by rw [hEx_eval ω₁₀ h10, hx10]; simp)
  have htr_00_10 : (ρ₀₀ * ρ₁₀).trace = 0 := by
    calc (ρ₀₀ * ρ₁₀).trace
        = ((Ex * ρ₀₀) * ρ₁₀).trace := by rw [hEx00]
      _ = (Ex * (ρ₀₀ * ρ₁₀)).trace := by rw [Matrix.mul_assoc]
      _ = ((ρ₀₀ * ρ₁₀) * Ex).trace := Matrix.trace_mul_comm _ _
      _ = (ρ₀₀ * (ρ₁₀ * Ex)).trace := by rw [Matrix.mul_assoc]
      _ = (ρ₀₀ * (Ex * ρ₁₀)ᴴ).trace := by
          rw [Matrix.conjTranspose_mul, hρ10.1.isHermitian, hEx.1.isHermitian]
      _ = (ρ₀₀ * (0 : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace := by rw [hEx10]
      _ = 0 := by simp
  have h1Ey : ((1 - Ey) * ρ₀₀).trace = 0 := by
    rw [sub_mul, one_mul, Matrix.trace_sub, hρ00.2, hEy_eval ω₀₀ h00, hy00]
    simp
  have hEy00 : Ey * ρ₀₀ = ρ₀₀ := by
    have h0 := posSemidef_mul_eq_zero_of_trace_mul_eq_zero hEy.2 hρ00.1 h1Ey
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hEy01 : Ey * ρ₀₁ = 0 :=
    posSemidef_mul_eq_zero_of_trace_mul_eq_zero hEy.1 hρ01.1 (by rw [hEy_eval ω₀₁ h01, hy01]; simp)
  have htr_00_01 : (ρ₀₀ * ρ₀₁).trace = 0 := by
    calc (ρ₀₀ * ρ₀₁).trace
        = ((Ey * ρ₀₀) * ρ₀₁).trace := by rw [hEy00]
      _ = (Ey * (ρ₀₀ * ρ₀₁)).trace := by rw [Matrix.mul_assoc]
      _ = ((ρ₀₀ * ρ₀₁) * Ey).trace := Matrix.trace_mul_comm _ _
      _ = (ρ₀₀ * (ρ₀₁ * Ey)).trace := by rw [Matrix.mul_assoc]
      _ = (ρ₀₀ * (Ey * ρ₀₁)ᴴ).trace := by
          rw [Matrix.conjTranspose_mul, hρ01.1.isHermitian, hEy.1.isHermitian]
      _ = (ρ₀₀ * (0 : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace := by rw [hEy01]
      _ = 0 := by simp
  have hΦsq : ρ₀₀ + ρ₁₁ = ρ₀₁ + ρ₁₀ := by
    calc ρ₀₀ + ρ₁₁ = Φ (ω₀₀ + ω₁₁) := (map_add Φ ω₀₀ ω₁₁).symm
      _ = Φ (ω₀₁ + ω₁₀) := by rw [hsq]
      _ = ρ₀₁ + ρ₁₀ := map_add Φ ω₀₁ ω₁₀
  have htr_sum : (ρ₀₀ * ρ₀₀).trace + (ρ₀₀ * ρ₁₁).trace = 0 := by
    calc (ρ₀₀ * ρ₀₀).trace + (ρ₀₀ * ρ₁₁).trace
        = (ρ₀₀ * (ρ₀₀ + ρ₁₁)).trace := by rw [mul_add, Matrix.trace_add]
      _ = (ρ₀₀ * (ρ₀₁ + ρ₁₀)).trace := by rw [hΦsq]
      _ = (ρ₀₀ * ρ₀₁).trace + (ρ₀₀ * ρ₁₀).trace := by rw [mul_add, Matrix.trace_add]
      _ = 0 := by rw [htr_00_01, htr_00_10, add_zero]
  have hre0 : (ρ₀₀ * ρ₀₀).trace.re + (ρ₀₀ * ρ₁₁).trace.re = 0 := by
    have := congrArg Complex.re htr_sum
    simpa using this
  have hnn1 : 0 ≤ (ρ₀₀ * ρ₀₀).trace.re := posSemidef_trace_mul_re_nonneg hρ00.1 hρ00.1
  have hnn2 : 0 ≤ (ρ₀₀ * ρ₁₁).trace.re := posSemidef_trace_mul_re_nonneg hρ00.1 hρ11.1
  have hsq_re0 : (ρ₀₀ * ρ₀₀).trace.re = 0 := by linarith
  have hsq_eq0 : (ρ₀₀ * ρ₀₀ᴴ).trace = 0 := by
    rw [trace_mul_conjTranspose_eq_sum_norm_sq]
    have h1 : (ρ₀₀ * ρ₀₀ᴴ).trace.re = 0 := by
      rwa [hρ00.1.isHermitian]
    rw [trace_mul_conjTranspose_eq_sum_norm_sq, Complex.ofReal_re] at h1
    simp [h1]
  have hρ00_zero : ρ₀₀ = 0 := eq_zero_of_trace_mul_conjTranspose_eq_zero hsq_eq0
  have h10' : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = ρ₀₀.trace := hρ00.2.symm
      _ = (0 : Matrix (Fin d) (Fin d) ℂ).trace := by rw [hρ00_zero]
      _ = 0 := Matrix.trace_zero _ _
  exact one_ne_zero h10'

end F12Counterexample

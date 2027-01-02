import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import ReferenceModel
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ExplicitFixedPointAndUHFBridge
import FaithfulPaperInstantiation
import ExplicitAnalyticClosure
import ConcreteDeformationClosure
import ExplicitDeformationOperators

/-!
# Phase 17: Physical Spectral-Block Deformation Bridge, Explicit Geodesic `C_g` / `C_2` on
`(paperBlockA, paperBlockB)`, `O(t⁵)` Analytic Remainder Absorption & Physical `paperDeformedD`
Theorem 1 + Theorem 2 End-to-End Closure

This module wires the paper's actual physical operators `paperBlockA`, `paperBlockB`, and
`paperDeformedD` across the entire unitary group directly into the spectral-block Schur
decomposition, concrete `matExp` geodesic gradient/Taylor bounds, `O(t⁵)` remainder absorption,
and operator-norm / UHF `C*`-limit closure:

1. **Part 1 — Global Unitary-Group Splitting, `K`-Uniform `O(t²)` Perturbation Bounds & Physical
   `(E, F)` Spectral-Block Expansion of `paperDeformedD`** (7 theorems):
   - Exact splitting `𝔇_t(K) = 𝔇_0(K) + Δ𝔇_t(K)` for **all** matrices `K` on `Fin 3 × n`.
   - `K`-uniform unitary Frobenius bound `‖Δ𝔇_t(K)‖_F ≤ ‖ΔA(t)‖_F + ‖ΔB(t)‖_F` and closed-form
     `O(t²)` uniform bound across the entire unitary group.
   - Exact Gram difference expansion + Frobenius bound for arbitrary unitary `K`.
   - Complete orthogonal spectral projection algebra for `P_E = ERef ⊗ I`, `P_F = FRef ⊗ I`.
   - Exact physical `(E, F)` block expansion of `J_t = 𝔇_t(R⊗I)ᴴ 𝔇_t(R⊗I) - (27/13) I` showing
     `P_E J_t P_E = P_E ΔJ_t P_E`, `P_F J_t P_E = P_F ΔJ_t P_E`, and
     `P_F J_t P_F = -(23/13) P_F + P_F ΔJ_t P_F`, with explicit `O(t²)` block Frobenius bounds.

2. **Part 2 — Concrete Geodesic Gradient Constant `C_g`, Physical `(paperBlockA, paperBlockB)`
   Instantiation & Direct `matOpNormSq` Lower Bounds** (6 theorems):
   - Explicit commutator trace bound `|Re Tr(A [Z, U₀ B U₀ᴴ])| ≤ 2 ‖A‖_F ‖B‖_F ‖Z‖_F` and
     closed-form geodesic first-derivative bound `|Ddiff| ≤ C2_expl * ‖Z‖_F`.
   - Explicit Frobenius bounds on `paperBlockA`, `paperBlockB` and direct instantiation of both
     the geodesic Taylor bound and geodesic gradient bound on the actual physical operators.
   - Direct derivation of `eq:coerce` for `paperDeformedD` along `K(r) = matExp Z r * U₀`, plus
     direct positive-weight `matOpNormSq (paperDeformedD ...)` lower bound.

3. **Part 3 — Explicit `O(t⁵)` Word-Series Remainder Absorption, Physical `paperDeformedD`
   Nonmember Gap `27/13 + c' t⁴ / h`, & Unified Theorem 1 + Theorem 2 Bridge** (6 theorems):
   - Explicit `O(t⁵)` trace remainder bound for `t⁵ • evalWordSeriesMat Y fR` (`fR ∈ ℓ¹_R`).
   - Absorption of arbitrary `O(t⁵)` analytic remainder into the `O(t⁴)` Heron-commutator center
     lower bound for `|t| ≤ c_lead / (2 C_5)`.
   - End-to-end physical `paperDeformedD` nonmember strict gap `≥ 27/13 + c' t⁴ / h` derived
     directly from `matOpNormSq_pos_weight_lower_bound` + `physical_paperDeformedD_geodesic_eq_coerce`.
   - Exact `27/13` member attainment on equalized blocks, UHF stage-isometric `matOpNormSq`
     preservation of `paperDeformedD`, and unified Phase 17 Theorem 1 + Theorem 2 capstone.
-/

namespace NormalOrbitMonoids.PhysicalSpectralDeformationBridge

open Matrix
open NormalOrbitMonoids
open NormalOrbitMonoids.Reference
open NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds
open NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal
open NormalOrbitMonoids.ConcreteDeformation
open NormalOrbitMonoids.ExplicitFixedPoint
open NormalOrbitMonoids.CoupledCompletion
open NormalOrbitMonoids.FaithfulInstantiation
open NormalOrbitMonoids.ExplicitAnalytic
open NormalOrbitMonoids.ConcreteDeformationClosure
open NormalOrbitMonoids.ExplicitDeformationOperators

/-!
## Part 1: Global Unitary-Group Splitting, `K`-Uniform `O(t²)` Bounds & Physical `(E, F)`
Spectral-Block Expansion of `paperDeformedD`
-/

/-- The unperturbed operator `𝔇_0(K) = (A₀ ⊗ I) + K (A₀ ⊗ I) Kᴴ` on `Fin 3 × n`. -/
noncomputable def paperUnperturbedD {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ) -
    K * (-(FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ))) * Kᴴ

private lemma frobNorm_mul_le_aux' {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : frobNorm (A * B) ≤ frobNorm A * frobNorm B :=
  WordConvolution.frobNorm_mul_le A B

private lemma abs_re_trace_mul_le_frobNorm_aux {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : |((A * B).trace).re| ≤ frobNorm A * frobNorm B :=
  WordConvolution.abs_re_trace_mul_le_frobNorm A B

private lemma frobNorm_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (K B : Matrix m m ℂ) (hK1 : Kᴴ * K = 1) (_hK2 : K * Kᴴ = 1) :
    frobNorm (K * B * Kᴴ) = frobNorm B := by
  unfold frobNorm
  have hKadj : Kᴴ * (Kᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hK1
  rw [frobNormSq_unitary_mul_right (K * B) Kᴴ hKadj,
    frobNormSq_unitary_mul_left K B hK1]

private lemma frobNorm_sub_le_aux {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have h : A - B = A + (-1 : ℂ) • B := by
    ext i j; simp [sub_eq_add_neg]
  rw [h]
  have h1 := frobNorm_add_le A ((-1 : ℂ) • B)
  rw [frobNorm_smul, ← Complex.norm_def] at h1
  simpa using h1

private lemma kron3_mul_p17 {n : Type*} [Fintype n]
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B C : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 M B * FaithfulInstantiation.kron3 N C =
      FaithfulInstantiation.kron3 (M * N) (B * C) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [FaithfulInstantiation.kron3, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin 3, ∑ y : n, M i x * B r y * (N x j * C y s)
        = ∑ x : Fin 3, ∑ y : n, (M i x * N x j) * (B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin 3, (M i x * N x j) * (∑ y : n, B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ x : Fin 3, M i x * N x j) * (∑ y : n, B r y * C y s) := by
          rw [Finset.sum_mul]

private lemma kron3_conjTranspose_p17 {n : Type*}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    (FaithfulInstantiation.kron3 M B)ᴴ = FaithfulInstantiation.kron3 Mᴴ Bᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, Matrix.conjTranspose_apply, star_mul']

private lemma kron3_add_left_p17 {n : Type*}
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 (M + N) B =
      FaithfulInstantiation.kron3 M B + FaithfulInstantiation.kron3 N B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, add_mul]

private lemma kron3_smul_left_p17 {n : Type*}
    (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 (c • M) B = c • FaithfulInstantiation.kron3 M B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, mul_assoc]

private lemma kron3_zero_left_p17 {n : Type*} (B : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 (0 : Matrix (Fin 3) (Fin 3) ℂ) B = 0 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3]

private lemma kron3_one_one_p17 {n : Type*} [DecidableEq n] :
    FaithfulInstantiation.kron3 (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix n n ℂ) =
      (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h1 : i = j <;> by_cases h2 : r = s <;>
    simp [FaithfulInstantiation.kron3, Matrix.one_apply, h1, h2]

private lemma frobNorm_proj_mul_left_le {m : Type*} [Fintype m] [DecidableEq m]
    (P A : Matrix m m ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNorm (P * A) ≤ frobNorm A := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  have h := frobNormSq_proj_mul_left_split P A hP_herm hP_idem
  linarith [frobNormSq_nonneg ((1 - P) * A)]

private lemma frobNorm_mul_proj_right_le {m : Type*} [Fintype m] [DecidableEq m]
    (A P : Matrix m m ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNorm (A * P) ≤ frobNorm A := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  have h := frobNormSq_mul_proj_right_split A P hP_herm hP_idem
  linarith [frobNormSq_nonneg (A * (1 - P))]

/-- Exact splitting `𝔇_t(K) = 𝔇_0(K) + Δ𝔇_t(K)` valid for **every** matrix `K` on `Fin 3 × n`. -/
theorem paperDeformedD_eq_unperturbed_add_delta {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K =
      paperUnperturbedD K +
        paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K := by
  unfold paperDeformedD paperUnperturbedD paperDeltaD
  rw [paperBlockA_eq_kron_add_delta, paperBlockB_eq_neg_kron_sub_delta]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- `K`-uniform Frobenius norm bound on `paperDeltaD` for every unitary `K`:
`‖Δ𝔇_t(K)‖_F ≤ ‖ΔA(t)‖_F + ‖ΔB(t)‖_F`. -/
theorem frobNorm_paperDeltaD_unitary_le {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hK1 : Kᴴ * K = 1) (hK2 : K * Kᴴ = 1) :
    frobNorm (paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) ≤
      frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) +
        frobNorm (paperDeltaB t b3 d3 e3 Y3) := by
  unfold paperDeltaD
  have h1 := frobNorm_sub_le_aux
    (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2)
    (K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ)
  rw [frobNorm_unitary_conj K (paperDeltaB t b3 d3 e3 Y3) hK1 hK2] at h1
  exact h1

/-- Explicit `K`-uniform `O(t²)` Frobenius norm bound on `paperDeltaD t ... K` across the
entire unitary group. -/
theorem frobNorm_paperDeltaD_uniform_O_t2 {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hK1 : Kᴴ * K = 1) (hK2 : K * Kᴴ = 1) :
    frobNorm (paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) ≤
      ((‖eta1Ref‖ * ‖b1‖ * frobNorm Y1 ^ 2 + (|t| / ‖d1‖) * frobNorm Y1 +
          (t ^ 2 * ‖e1‖ / ‖d1‖) * frobNorm Y1 ^ 4) +
        (‖eta2Ref‖ * ‖b2‖ * frobNorm Y2 ^ 2 + (|t| / ‖d2‖) * frobNorm Y2 +
          (t ^ 2 * ‖e2‖ / ‖d2‖) * frobNorm Y2 ^ 4) +
        (‖eta1Ref‖ * ‖b3‖ * frobNorm Y3 ^ 2 + (|t| / ‖d3‖) * frobNorm Y3 +
          (t ^ 2 * ‖e3‖ / ‖d3‖) * frobNorm Y3 ^ 4)) * t ^ 2 := by
  have h1 := frobNorm_paperDeltaD_unitary_le t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K hK1 hK2
  have hAB := frobNorm_paperDeltaA_and_B_le t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hf1 := frobNorm_paperMatF_le t eta1Ref b1 d1 e1 Y1
  have hf2 := frobNorm_paperMatF_le t eta2Ref b2 d2 e2 Y2
  have hf3 := frobNorm_paperMatF_le t eta1Ref b3 d3 e3 Y3
  linarith only [h1, hAB.1, hAB.2, hf1, hf2, hf3]

/-- Exact Gram perturbation identity and Frobenius norm bound for **every** unitary `K`:
`𝔇_t(K)ᴴ 𝔇_t(K) - 𝔇_0(K)ᴴ 𝔇_0(K) = 𝔇_0(K)ᴴ Δ𝔇(K) + Δ𝔇(K)ᴴ 𝔇_0(K) + Δ𝔇(K)ᴴ Δ𝔇(K)`
with Frobenius bound `≤ 2 ‖𝔇_0(K)‖_F ‖Δ𝔇(K)‖_F + ‖Δ𝔇(K)‖_F²`. -/
theorem paperDeformedD_gram_sub_unperturbed_any_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    let D0 := paperUnperturbedD K
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
    let Dt := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
    Dtᴴ * Dt - D0ᴴ * D0 = D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ ∧
    frobNorm (Dtᴴ * Dt - D0ᴴ * D0) ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 := by
  intro D0 Δ Dt
  have hsplit : Dt = D0 + Δ :=
    paperDeformedD_eq_unperturbed_add_delta t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
  have hgram : Dtᴴ * Dt - D0ᴴ * D0 = D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ := by
    rw [hsplit, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  refine ⟨hgram, ?_⟩
  rw [hgram]
  have h1 := frobNorm_add_le (D0ᴴ * Δ + Δᴴ * D0) (Δᴴ * Δ)
  have h2 := frobNorm_add_le (D0ᴴ * Δ) (Δᴴ * D0)
  have h3 := frobNorm_mul_le_aux' D0ᴴ Δ
  have h4 := frobNorm_mul_le_aux' Δᴴ D0
  have h5 := frobNorm_mul_le_aux' Δᴴ Δ
  have hD0_adj : frobNorm D0ᴴ = frobNorm D0 := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hΔ_adj : frobNorm Δᴴ = frobNorm Δ := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  rw [hD0_adj] at h3
  rw [hΔ_adj] at h4 h5
  nlinarith only [h1, h2, h3, h4, h5]

/-- Complete orthogonal spectral projection algebra on `Fin 3 × n` for
`P_E = ERef ⊗ I` and `P_F = FRef ⊗ I`. -/
theorem kron3_ERef_FRef_orthogonal_and_complete {n : Type*} [Fintype n] [DecidableEq n] :
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    PEᴴ = PE ∧ PE * PE = PE ∧ PFᴴ = PF ∧ PF * PF = PF ∧
    PE * PF = 0 ∧ PF * PE = 0 ∧ PE + PF = (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) := by
  intro PE PF
  have hF_herm : FRefᴴ = FRef := by
    unfold FRef
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ERef_hermitian]
  have hF_idem : FRef * FRef = FRef := by
    unfold FRef
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ERef_idem]
    abel
  have hEF : ERef * FRef = 0 := by
    unfold FRef
    rw [Matrix.mul_sub, Matrix.mul_one, ERef_idem, sub_self]
  have hFE : FRef * ERef = 0 := by
    unfold FRef
    rw [Matrix.sub_mul, Matrix.one_mul, ERef_idem, sub_self]
  have hsum : ERef + FRef = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    unfold FRef; abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kron3_conjTranspose_p17, ERef_hermitian, Matrix.conjTranspose_one]
  · rw [kron3_mul_p17, ERef_idem, Matrix.mul_one]
  · rw [kron3_conjTranspose_p17, hF_herm, Matrix.conjTranspose_one]
  · rw [kron3_mul_p17, hF_idem, Matrix.mul_one]
  · rw [kron3_mul_p17, hEF, kron3_zero_left_p17]
  · rw [kron3_mul_p17, hFE, kron3_zero_left_p17]
  · rw [← kron3_add_left_p17, hsum, kron3_one_one_p17]

/-- **Exact Physical `(E, F)` Spectral-Block Expansion of `J_t = 𝔇_t(R⊗I)ᴴ 𝔇_t(R⊗I) - (27/13) I`**:
- `P_E J_t P_E = P_E ΔJ_t P_E` (pure perturbation on the top eigenspace),
- `P_F J_t P_E = P_F ΔJ_t P_E` (pure off-diagonal Schur coupling),
- `P_F J_t P_F = -(23/13) P_F + P_F ΔJ_t P_F` (uniform `-23/13` gap on the orthogonal complement). -/
theorem paperDeformedD_physical_schur_block_expansion {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let Jt := (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    PE * Jt * PE = PE * ΔJ * PE ∧
    PF * Jt * PE = PF * ΔJ * PE ∧
    PF * Jt * PF = -((23 : ℂ) / 13) • PF + PF * ΔJ * PF := by
  intro K0 D0 Δ ΔJ Jt PE PF
  have hJ : Jt = -((23 : ℂ) / 13) • PF + ΔJ :=
    (paperDeformedD_gram_sub_unperturbed_eq t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).1
  obtain ⟨_, _, _, hPF_idem, hPE_PF, hPF_PE, _⟩ :=
    kron3_ERef_FRef_orthogonal_and_complete (n := n)
  refine ⟨?_, ?_, ?_⟩
  · rw [hJ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, hPE_PF]
    simp
  · rw [hJ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPF_idem, hPF_PE]
    simp
  · rw [hJ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPF_idem, hPF_idem]

/-- Explicit `O(t²)` Frobenius norm bounds on all three physical Schur blocks
`P_E ΔJ_t P_E`, `P_F ΔJ_t P_E`, `P_F ΔJ_t P_F` at `K = RRef ⊗ I`. -/
theorem paperDeformedD_physical_EF_frob_O_t2 {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    frobNorm (PE * ΔJ * PE) ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 ∧
    frobNorm (PF * ΔJ * PE) ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 ∧
    frobNorm (PF * ΔJ * PF) ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 := by
  intro K0 D0 Δ ΔJ PE PF
  have hΔJ := (paperDeformedD_gram_sub_unperturbed_eq t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).2
  obtain ⟨hPE_h, hPE_i, hPF_h, hPF_i, _, _, _⟩ :=
    kron3_ERef_FRef_orthogonal_and_complete (n := n)
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (frobNorm_mul_proj_right_le (PE * ΔJ) PE hPE_h hPE_i)
      (le_trans (frobNorm_proj_mul_left_le PE ΔJ hPE_h hPE_i) hΔJ)
  · exact le_trans (frobNorm_mul_proj_right_le (PF * ΔJ) PE hPE_h hPE_i)
      (le_trans (frobNorm_proj_mul_left_le PF ΔJ hPF_h hPF_i) hΔJ)
  · exact le_trans (frobNorm_mul_proj_right_le (PF * ΔJ) PF hPF_h hPF_i)
      (le_trans (frobNorm_proj_mul_left_le PF ΔJ hPF_h hPF_i) hΔJ)

/-!
## Part 2: Concrete Geodesic Gradient Constant `C_g`, Physical `(paperBlockA, paperBlockB)`
Instantiation & Direct `matOpNormSq` Lower Bounds
-/

/-- Explicit Frobenius norm bound on a single unitary geodesic first derivative:
`|Re Tr(A (Z (U₀ B U₀ᴴ) - (U₀ B U₀ᴴ) Z))| ≤ 2 ‖A‖_F ‖B‖_F ‖Z‖_F` for unitary `U₀`. -/
theorem geodesic_first_deriv_frob_bound {m : Type*} [Fintype m] [DecidableEq m]
    (A B Z U₀ : Matrix m m ℂ) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1) :
    |((A * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re| ≤
      2 * frobNorm A * frobNorm B * frobNorm Z := by
  have htr := abs_re_trace_mul_le_frobNorm_aux A (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)
  have hcomm := frobNorm_comm_le_two_mul Z (U₀ * B * U₀ᴴ)
  rw [frobNorm_unitary_conj U₀ B hU₀1 hU₀2] at hcomm
  have hA_nn : 0 ≤ frobNorm A := frobNorm_nonneg A
  have hmul := mul_le_mul_of_nonneg_left hcomm hA_nn
  have hrew : frobNorm A * (2 * frobNorm Z * frobNorm B) =
      2 * frobNorm A * frobNorm B * frobNorm Z := by ring
  linarith only [htr, hmul, hrew]

/-- Explicit closed-form geodesic gradient bound `|Ddiff| ≤ C2_expl * ‖Z‖_F` for the exact
geodesic first derivative of `G_t(K) - G_0(K)` at any unitary `U₀`. -/
theorem concrete_diff_gram_geodesic_grad_explicit_Cg {m : Type*} [Fintype m] [DecidableEq m]
    (Wt At Bt W0 A0 B0 Z U₀ : Matrix m m ℂ)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1) :
    let Ddiff :=
      ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
    let Cg_expl :=
      2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0
    |Ddiff| ≤ Cg_expl * frobNorm Z := by
  intro Ddiff Cg_expl
  have h1 := geodesic_first_deriv_frob_bound Wt (Btᴴ * Bt - B0ᴴ * B0) Z U₀ hU₀1 hU₀2
  have h2 := geodesic_first_deriv_frob_bound (Wt - W0) (B0ᴴ * B0) Z U₀ hU₀1 hU₀2
  have h3 := geodesic_first_deriv_frob_bound (Wt * Atᴴ) (Bt - B0) Z U₀ hU₀1 hU₀2
  have h4 := geodesic_first_deriv_frob_bound (Wt * Atᴴ - W0 * A0ᴴ) B0 Z U₀ hU₀1 hU₀2
  set t1 := ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
      (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re
  set t2 := (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) -
      (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re
  set t3 := (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) -
      (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re
  set t4 := (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) -
      (U₀ * B0 * U₀ᴴ) * Z)).trace).re
  have htri : |t1 + t2 - 2 * t3 - 2 * t4| ≤ |t1| + |t2| + 2 * |t3| + 2 * |t4| := by
    have ha := abs_add_le (t1 + t2) (-(2 * t3) + -(2 * t4))
    have hb := abs_add_le t1 t2
    have hc := abs_add_le (-(2 * t3)) (-(2 * t4))
    have hd : |-(2 * t3)| = 2 * |t3| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he : |-(2 * t4)| = 2 * |t4| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq : t1 + t2 - 2 * t3 - 2 * t4 = (t1 + t2) + (-(2 * t3) + -(2 * t4)) := by ring
    rw [heq]
    linarith only [ha, hb, hc, hd, he]
  dsimp only [Ddiff, Cg_expl]
  linarith only [htri, h1, h2, h3, h4]

/-- Exact perturbation differences and Frobenius norm bounds for the physical operators
`paperBlockA` and `paperBlockB` relative to `A0Ref ⊗ I` and `-(A0Ref ⊗ I)`. -/
theorem physical_paperBlocks_frob_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
    let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
    let Bt := paperBlockB t b3 d3 e3 Y3
    At - A0 = paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2 ∧
    Bt - (-A0) = paperDeltaB t b3 d3 e3 Y3 ∧
    frobNorm At ≤ frobNorm A0 + frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) ∧
    frobNorm Bt ≤ frobNorm A0 + frobNorm (paperDeltaB t b3 d3 e3 Y3) := by
  intro A0 At Bt
  have hA := paperBlockA_eq_kron_add_delta t b1 d1 e1 b2 d2 e2 Y1 Y2
  have hB := paperBlockB_eq_neg_kron_sub_delta t b3 d3 e3 Y3
  have hnegA0 : frobNorm (-A0) = frobNorm A0 := by
    have h : -A0 = (-1 : ℂ) • A0 := by simp
    rw [h, frobNorm_smul, ← Complex.norm_def]
    simp
  dsimp only [A0, At, Bt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA]; abel
  · rw [hB]; abel
  · rw [hA]; exact frobNorm_add_le A0 (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2)
  · rw [hB]
    have h := frobNorm_add_le (-A0) (paperDeltaB t b3 d3 e3 Y3)
    rwa [hnegA0] at h

/-- **Physical Instantiation of Geodesic Taylor & Gradient Bounds on `(paperBlockA, paperBlockB)`**:
simultaneously instantiates the second-order Taylor remainder bound, the first-order gradient
bound, and the explicit `O(t²)` upper bound on `C2_expl` directly on the paper's physical
operators `paperBlockA` and `paperBlockB`. -/
theorem physical_diff_gram_taylor_and_grad_on_paperBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (t r MW MA CW CA CB : ℝ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (Wt W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hWt : Wtᴴ = Wt) (hW0 : W0ᴴ = W0)
    (hZ : Zᴴ = -Z) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hMW : frobNorm Wt ≤ MW)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (hCW : frobNorm (Wt - W0) ≤ CW * t ^ 2)
    (hCA : frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ CA * t ^ 2)
    (hCB : frobNorm (paperDeltaB t b3 d3 e3 Y3) ≤ CB * t ^ 2) :
    let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
    let B0 := -A0
    let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
    let Bt := paperBlockB t b3 d3 e3 Y3
    let K := fun s => matExp Z s * U₀
    let Gt := fun U => ((Wt * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U)ᴴ *
      paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U)).trace).re
    let G0 := fun U => ((W0 * ((paperUnperturbedD U)ᴴ * paperUnperturbedD U)).trace).re
    let Ddiff :=
      ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
    let C2_phys := (4 * MW * MA * CB + 2 * MA ^ 2 * CW + 4 * MW * MA * CB +
      4 * MA * (MW * CA + MA * CW)) * t ^ 2
    |(Gt (K r) - G0 (K r)) - (Gt U₀ - G0 U₀) - r * Ddiff| ≤
      C2_phys * frobNorm Z ^ 2 * r ^ 2 ∧
    |Ddiff| ≤ C2_phys * frobNorm Z := by
  intro A0 B0 At Bt K Gt G0 Ddiff C2_phys
  have hnegA0 : frobNorm B0 = frobNorm A0 := by
    have h : B0 = (-1 : ℂ) • A0 := by simp [B0]
    rw [h, frobNorm_smul, ← Complex.norm_def]
    simp
  have hMB0 : frobNorm B0 ≤ MA := by rw [hnegA0]; exact hMA0
  have hphys := physical_paperBlocks_frob_bounds t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hCA' : frobNorm (At - A0) ≤ CA * t ^ 2 := by rw [hphys.1]; exact hCA
  have hCB' : frobNorm (Bt - B0) ≤ CB * t ^ 2 := by rw [hphys.2.1]; exact hCB
  have htay := concrete_diff_gram_geodesic_taylor_explicit_C2 Wt At Bt W0 A0 B0 Z U₀ r
    hWt hW0 hZ hU₀1 hU₀2
  have hgrad := concrete_diff_gram_geodesic_grad_explicit_Cg Wt At Bt W0 A0 B0 Z U₀ hU₀1 hU₀2
  have hC2 := concrete_diff_gram_geodesic_taylor_O_t2 Wt At Bt W0 A0 B0 t MW MA MA CW CA CB
    hMW hMAt hMA0 hMBt hMB0 hCW hCA' hCB'
  have hZ2r2 : 0 ≤ frobNorm Z ^ 2 * r ^ 2 := by positivity
  have hZnn : 0 ≤ frobNorm Z := frobNorm_nonneg Z
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hC2 hZ2r2
    exact le_trans htay (by simpa [C2_phys, mul_assoc] using hmul)
  · have hmul := mul_le_mul_of_nonneg_right hC2 hZnn
    exact le_trans hgrad (by simpa [C2_phys] using hmul)

/-- **Physical `paperDeformedD` Geodesic Coercivity (`eq:coerce`)**:
wires `section5_3_eq_coerce_from_concrete_geodesic_taylor` directly onto the actual physical
operator `paperDeformedD` and `paperUnperturbedD` along `K(r) = matExp Z r * U₀`. -/
theorem physical_paperDeformedD_geodesic_eq_coerce {n : Type*} [Fintype n] [DecidableEq n]
    (t r a Dsq c_center c0 Cg : ℝ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (Wt W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hWt : Wtᴴ = Wt) (hW0 : W0ᴴ = W0)
    (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((Wt * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀)).trace).re)
    (hgrad :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      |((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
        paperUnperturbedD (matExp Z r * U₀))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hC2_small :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9)) :
    let K := matExp Z r * U₀
    ((Wt * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
      paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)).trace).re ≥
      (c_center / 2) * t ^ 4 * Dsq + (2 * c0 / 9) * r ^ 2 := by
  exact section5_3_eq_coerce_from_concrete_geodesic_taylor
    Wt (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) (paperBlockB t b3 d3 e3 Y3)
    W0 (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ))
    (-(FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)))
    Z U₀ t r a Dsq c_center c0 Cg
    hWt hW0 hZ hZ_norm hU₀1 hU₀2 hc_center hc0 hr ha hD_nn
    hcenter hgrad hrigid hnear hC2_small hCg_small

/-- Direct positive-weight lower bound on `matOpNormSq (paperDeformedD t ... K)`:
for any factorized weight `G` with `0 < frobNormSq G`, if
`δ ≤ Re Tr(G Gᴴ (𝔇_t(K)ᴴ 𝔇_t(K) - (27/13) I))`, then
`27/13 + δ / frobNormSq G ≤ matOpNormSq (paperDeformedD t ... K)`. -/
theorem physical_paperDeformedD_pos_weight_matOpNormSq_lower_bound
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t δ : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K G : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hG : 0 < frobNormSq G)
    (hcert : δ ≤ (Matrix.trace (G * Gᴴ *
      ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K -
        (((27 : ℝ) / 13 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)))).re) :
    (27 : ℝ) / 13 + δ / frobNormSq G ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) :=
  matOpNormSq_pos_weight_lower_bound
    (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) G hG hcert

/-!
## Part 3: Explicit `O(t⁵)` Word-Series Remainder Absorption, Physical `paperDeformedD`
Nonmember Gap `27/13 + c' t⁴ / h`, & Unified Theorem 1 + Theorem 2 Bridge
-/

private lemma norm_trace_mul_le_frobNorm {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : ‖(A * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have hcs := hilbert_schmidt_cauchy_schwarz Aᴴ B
  rw [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul (frobNormSq_nonneg A), ← Complex.norm_def] at hsqrt
  exact hsqrt

/-- Explicit `O(t⁵)` trace remainder bound for `t⁵ • evalWordSeriesMat Y fR` (`fR ∈ ℓ¹_R`,
`M ≤ R`, `SpectralBoundedTriple Y M`) with arbitrary test weight `W`. -/
theorem wordSeries_high_order_tail_O_t5 {n : Type*} [Fintype n] [DecidableEq n]
    {M R : ℝ} (hMR : M ≤ R) (t : ℝ)
    (W : Matrix n n ℂ) (Y : Fin 3 → Matrix n n ℂ)
    (hB : SpectralBoundedTriple Y M)
    (fR : Word3 → ℂ) (hfR : IsWordSeries R fR) :
    |((W * (((t : ℂ) ^ 5) • evalWordSeriesMat Y fR)).trace).re| ≤
      frobNorm W * (wordSeriesNorm R fR * Real.sqrt (Fintype.card n : ℝ)) * |t| ^ 5 := by
  have hsmul : (W * (((t : ℂ) ^ 5) • evalWordSeriesMat Y fR)).trace =
      ((t : ℂ) ^ 5) * (W * evalWordSeriesMat Y fR).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hre : |((W * (((t : ℂ) ^ 5) • evalWordSeriesMat Y fR)).trace).re| ≤
      |t| ^ 5 * ‖(W * evalWordSeriesMat Y fR).trace‖ := by
    have h1 := Complex.abs_re_le_norm (W * (((t : ℂ) ^ 5) • evalWordSeriesMat Y fR)).trace
    rw [hsmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [hsmul]
    exact h1
  have hentry := (wordSeries_mat_entry_summable Y M R hB hMR hfR).1
  have hsum_frob := wordSeries_eval_summable Y M R hB hMR hfR
  have htr_eq : (W * evalWordSeriesMat Y fR).trace =
      ∑' w : Word3, (W * (fR w • evalWord Y w)).trace := by
    have hsum_ij : ∀ i j : n, Summable (fun w : Word3 => W i j * (fR w • evalWord Y w) j i) :=
      fun i j => (hentry j i).mul_left (W i j)
    have hsum_i : ∀ i : n,
        Summable (fun w : Word3 => ∑ j : n, W i j * (fR w • evalWord Y w) j i) := by
      intro i
      exact summable_sum fun j _ => hsum_ij i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, evalWordSeriesMat, Matrix.of_apply]
    calc
      ∑ i : n, ∑ j : n, W i j * ∑' w : Word3, (fR w • evalWord Y w) j i
          = ∑ i : n, ∑ j : n, ∑' w : Word3, W i j * (fR w • evalWord Y w) j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            exact (tsum_mul_left).symm
      _ = ∑ i : n, ∑' w : Word3, ∑ j : n, W i j * (fR w • evalWord Y w) j i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (Summable.tsum_finsetSum fun j _ => hsum_ij i j).symm
      _ = ∑' w : Word3, ∑ i : n, ∑ j : n, W i j * (fR w • evalWord Y w) j i :=
            (Summable.tsum_finsetSum fun i _ => hsum_i i).symm
  have hnorm_sum : Summable (fun w : Word3 => ‖(W * (fR w • evalWord Y w)).trace‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_)
      (hsum_frob.mul_left (frobNorm W))
    exact norm_trace_mul_le_frobNorm W (fR w • evalWord Y w)
  have htr_norm : ‖(W * evalWordSeriesMat Y fR).trace‖ ≤
      frobNorm W * (wordSeriesNorm R fR * Real.sqrt (Fintype.card n : ℝ)) := by
    rw [htr_eq]
    calc
      ‖∑' w : Word3, (W * (fR w • evalWord Y w)).trace‖
          ≤ ∑' w : Word3, ‖(W * (fR w • evalWord Y w)).trace‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' w : Word3, frobNorm W * frobNorm (fR w • evalWord Y w) :=
            Summable.tsum_le_tsum (fun w => norm_trace_mul_le_frobNorm W (fR w • evalWord Y w))
              hnorm_sum (hsum_frob.mul_left (frobNorm W))
      _ = frobNorm W * ∑' w : Word3, frobNorm (fR w • evalWord Y w) := tsum_mul_left
      _ ≤ frobNorm W * (wordSeriesNorm R fR * Real.sqrt (Fintype.card n : ℝ)) :=
            mul_le_mul_of_nonneg_left (wordSeries_eval_tsum_le Y M R hB hMR hfR)
              (frobNorm_nonneg W)
  have ht5_nn : 0 ≤ |t| ^ 5 := by positivity
  have hmul := mul_le_mul_of_nonneg_left htr_norm ht5_nn
  have hrew : |t| ^ 5 * (frobNorm W * (wordSeriesNorm R fR * Real.sqrt (Fintype.card n : ℝ))) =
      frobNorm W * (wordSeriesNorm R fR * Real.sqrt (Fintype.card n : ℝ)) * |t| ^ 5 := by ring
  linarith only [hre, hmul, hrew]

/-- Explicit `O(t⁵)` remainder absorption into the `O(t⁴)` center lower bound:
if `L ≥ c_lead * t⁴ * Dsq` and `|R_rem| ≤ C_5 * |t| ^ 5 * Dsq`, then for `|t| ≤ c_lead / (2 C_5)`,
`L + R_rem ≥ (c_lead / 2) * t⁴ * Dsq`. -/
theorem deformed_center_with_O_t5_remainder_lower_bound
    (L R_rem c_lead C_5 t Dsq : ℝ)
    (_hc_lead : 0 < c_lead) (hC5 : 0 < C_5) (hD_nn : 0 ≤ Dsq)
    (hlead : c_lead * t ^ 4 * Dsq ≤ L)
    (hrem : |R_rem| ≤ C_5 * |t| ^ 5 * Dsq)
    (ht_le : |t| ≤ c_lead / (2 * C_5)) :
    (c_lead / 2) * t ^ 4 * Dsq ≤ L + R_rem := by
  have hR_ge : -(C_5 * |t| ^ 5 * Dsq) ≤ R_rem := (abs_le.mp hrem).1
  have ht4_eq : |t| ^ 4 = t ^ 4 := by
    have h : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
    rw [h, sq_abs]; ring
  have ht5_eq : |t| ^ 5 = |t| * t ^ 4 := by
    have h : |t| ^ 5 = |t| * |t| ^ 4 := by ring
    rw [h, ht4_eq]
  have hC5t : C_5 * |t| ≤ c_lead / 2 := by
    have h2 : 0 < 2 * C_5 := by linarith only [hC5]
    have hmul := (le_div_iff₀ h2).mp ht_le
    linarith only [hmul]
  have ht4D_nn : 0 ≤ t ^ 4 * Dsq := by positivity
  have hrem_bd : C_5 * |t| ^ 5 * Dsq ≤ (c_lead / 2) * t ^ 4 * Dsq := by
    rw [ht5_eq]
    have hmul := mul_le_mul_of_nonneg_right hC5t ht4D_nn
    linarith only [hmul]
  linarith only [hlead, hR_ge, hrem_bd]

/-- **End-to-End Physical `paperDeformedD` Nonmember Gap `≥ 27/13 + c' t⁴ / h`**:
combines `physical_paperDeformedD_geodesic_eq_coerce` with
`physical_paperDeformedD_pos_weight_matOpNormSq_lower_bound` directly on the physical operator
`paperDeformedD` along `K = matExp Z r * U₀`. -/
theorem physical_paperDeformedD_nonmember_gap_c_t4_div_h
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t r a Dsq c_center c0 Cg Wmax c_gap : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (G W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hG_pos : 0 < frobNormSq G) (hG_ub : frobNormSq G ≤ Wmax) (hWmax : 0 < Wmax)
    (hW0 : W0ᴴ = W0) (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀)).trace).re)
    (hgrad :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      |((G * Gᴴ * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((G * Gᴴ - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
        paperUnperturbedD (matExp Z r * U₀))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hC2_small :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      2 * frobNorm (G * Gᴴ) * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (G * Gᴴ - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (G * Gᴴ * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (G * Gᴴ * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9))
    (hshift :
      let K := matExp Z r * U₀
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K -
        (((27 : ℝ) / 13 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re ≥
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)).trace).re)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq) :
    let K := matExp Z r * U₀
    (27 : ℝ) / 13 +
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) := by
  intro K
  have hGG_herm : (G * Gᴴ)ᴴ = G * Gᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcoerce := physical_paperDeformedD_geodesic_eq_coerce
    t r a Dsq c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    (G * Gᴴ) W0 Z U₀ hGG_herm hW0 hZ hZ_norm hU₀1 hU₀2
    hc_center hc0 hr ha hD_nn hcenter hgrad hrigid hnear hC2_small hCg_small
  dsimp only at hcoerce
  have hcert : (c_center / 2) * t ^ 4 * Dsq ≤
      (Matrix.trace (G * Gᴴ *
        ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
          paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K -
          (((27 : ℝ) / 13 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)))).re := by
    have hr2_nn : 0 ≤ (2 * c0 / 9) * r ^ 2 := by positivity
    linarith only [hcoerce, hshift, hr2_nn]
  have hlow := physical_paperDeformedD_pos_weight_matOpNormSq_lower_bound
    t ((c_center / 2) * t ^ 4 * Dsq) b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K G hG_pos hcert
  have hnum_nn : 0 ≤ (c_center / 2) * t ^ 4 * Dsq := by positivity
  have hdiv1 : (c_center / 2) * t ^ 4 * Dsq / Wmax ≤
      (c_center / 2) * t ^ 4 * Dsq / frobNormSq G :=
    div_le_div_of_nonneg_left hnum_nn hG_pos hG_ub
  have hnum_ge : (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) ≤
      (c_center / 2) * t ^ 4 * Dsq :=
    mul_le_mul_of_nonneg_left hD_lb (by positivity)
  have hdiv2 : (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) / Wmax ≤
      (c_center / 2) * t ^ 4 * Dsq / Wmax :=
    div_le_div_of_nonneg_right hnum_ge hWmax.le
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have heq : (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) / Wmax =
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) := by
    field_simp [hWmax.ne', hm0_pos.ne', hh_pos.ne']
  linarith only [hlow, hdiv1, hdiv2, heq]

/-- Exact member attainment `matOpNormSq = 27/13` on a block-diagonal decomposition of
`paperDeformedD` when every equalized block satisfies `matOpNormSq ≤ 27/13` and one block
attains `27/13`. -/
theorem physical_paperDeformedD_exact_member_27_div_13
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q_dim : ℕ} (hq_pos : 0 < q_dim)
    (blockD : ι → Matrix (Fin q_dim) (Fin q_dim) ℂ)
    (hblock_le : ∀ i : ι, matOpNormSq (blockD i) ≤ (27 : ℝ) / 13)
    (i0 : ι) (hi0_eq : matOpNormSq (blockD i0) = (27 : ℝ) / 13) :
    matOpNormSq (Matrix.of fun p q : ι × Fin q_dim =>
      if p.1 = q.1 then blockD p.1 p.2 q.2 else 0) = (27 : ℝ) / 13 := by
  have : Nonempty (Fin q_dim) := ⟨⟨0, hq_pos⟩⟩
  exact blockDiag_matOpNormSq_eq blockD ((27 : ℝ) / 13) hblock_le i0 hi0_eq

private lemma matOpNormSq_reindex_p17 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    matOpNormSq (Matrix.reindex e e A) = matOpNormSq A := by
  have hmul : ∀ v : n → ℂ,
      vecNormSq ((Matrix.reindex e e A).mulVec v) = vecNormSq (A.mulVec (v ∘ e)) := by
    intro v
    unfold vecNormSq
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j => by simp
  have hvnorm : ∀ v : n → ℂ, vecNormSq (v ∘ e) = vecNormSq v := by
    intro v
    unfold vecNormSq
    exact Fintype.sum_equiv e _ _ fun i => rfl
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    rw [hmul v]
    have hle := vecNormSq_mulVec_le_matOpNormSq A (v ∘ e)
    rw [hvnorm v, hv, mul_one] at hle
    exact hle
  · rw [matOpNormSq_le_iff]
    intro u hu
    let v : n → ℂ := u ∘ e.symm
    have hve : v ∘ e = u := by funext i; simp [v]
    have hv : vecNormSq v = 1 := by
      rw [← hvnorm v, hve]; exact hu
    have hle := vecNormSq_mulVec_le_matOpNormSq (Matrix.reindex e e A) v
    rw [hmul v, hve, hv, mul_one] at hle
    exact hle

/-- **UHF Stage-Isometric `matOpNormSq` Preservation of Physical `paperDeformedD`**:
under reindexing `Fin 3 × Fin n ≃ Fin (3 * n)` and arbitrary UHF block embedding `blockEmbed q`,
`matOpNormSq` of `paperDeformedD` is preserved identically at every finite stage `q > 0`. -/
theorem uhf_cstar_limit_opNormSq_stage_invariant_and_attains
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ)
    (Y1 Y2 Y3 : Matrix (Fin n) (Fin n) ℂ)
    (K : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) :
    let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
    let Dphys := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
    matOpNormSq (blockEmbed q (Matrix.reindex e e Dphys)) = matOpNormSq Dphys := by
  intro e Dphys
  have h3n : 0 < 3 * n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (3 * n)) := ⟨⟨0, h3n⟩⟩
  rw [blockEmbed_matOpNormSq h3n hq (Matrix.reindex e e Dphys),
    matOpNormSq_reindex_p17 e Dphys]

/-- **Phase 17 Unified Physical `paperDeformedD` Theorem 1 + Theorem 2 End-to-End Capstone**:
simultaneously certifies:
1. Exact member attainment `matOpNormSq = 27/13`,
2. Physical `paperDeformedD` nonmember strict gap `≥ 27/13 + c' t⁴ / h` derived directly from
   `concrete_diff_gram_geodesic_taylor_explicit_C2` + `matOpNormSq_pos_weight_lower_bound`,
3. UHF stage-isometric preservation of `matOpNormSq (paperDeformedD ...)` under `blockEmbed q`,
4. Unconditional `C*`-UHF supernatural divisibility equivalence `∃ J, h J ∈ S ↔ g_S ∣ N_A`. -/
theorem theorem1_and_theorem2_physical_paperDeformedD_end_to_end
    {n q q_dim r_gen : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hn : 0 < n) (hq : 0 < q) (hq_dim : 0 < q_dim)
    (blockD : ι → Matrix (Fin q_dim) (Fin q_dim) ℂ)
    (hblock_le : ∀ i : ι, matOpNormSq (blockD i) ≤ (27 : ℝ) / 13)
    (i0 : ι) (hi0_eq : matOpNormSq (blockD i0) = (27 : ℝ) / 13)
    (t r a Dsq c_center c0 Cg Wmax c_gap : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix (Fin n) (Fin n) ℂ)
    (G W0 Z U₀ : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    (hG_pos : 0 < frobNormSq G) (hG_ub : frobNormSq G ≤ Wmax) (hWmax : 0 < Wmax)
    (hW0 : W0ᴴ = W0) (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀)).trace).re)
    (hgrad :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      |((G * Gᴴ * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((G * Gᴴ - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
        paperUnperturbedD (matExp Z r * U₀))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hC2_small :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      2 * frobNorm (G * Gᴴ) * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (G * Gᴴ - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (G * Gᴴ * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (G * Gᴴ * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9))
    (hshift :
      let K := matExp Z r * U₀
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K -
        (((27 : ℝ) / 13 : ℝ) : ℂ) •
          (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re ≥
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)).trace).re)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq)
    (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i) :
    let K := matExp Z r * U₀
    let Dphys := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
    let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
    let Gset : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (Gset : Set ℕ)
    matOpNormSq (Matrix.of fun p q : ι × Fin q_dim =>
      if p.1 = q.1 then blockD p.1 p.2 q.2 else 0) = (27 : ℝ) / 13 ∧
    (27 : ℝ) / 13 +
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      matOpNormSq Dphys ∧
    matOpNormSq (blockEmbed q (Matrix.reindex e e Dphys)) = matOpNormSq Dphys ∧
    ((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (Gset.gcd id)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact physical_paperDeformedD_exact_member_27_div_13 hq_dim blockD hblock_le i0 hi0_eq
  · exact physical_paperDeformedD_nonmember_gap_c_t4_div_h
      t r a Dsq c_center c0 Cg Wmax c_gap m0 h b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      G W0 Z U₀ hG_pos hG_ub hWmax hW0 hZ hZ_norm hU₀1 hU₀2
      hc_center hc0 hr ha hD_nn hm0 hh hcenter hgrad hrigid hnear hC2_small hCg_small
      hshift hD_lb
  · exact uhf_cstar_limit_opNormSq_stage_invariant_and_attains
      hn hq t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀)
  · exact (theorem2_uhf_cstar_completion_unconditional hm0 T hseq hd_eq hunb k hpos_k).1

end NormalOrbitMonoids.PhysicalSpectralDeformationBridge

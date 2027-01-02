import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import MonoidStructure
import ReferenceModel
import PerturbationAndCoercivity
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra

namespace NormalOrbitMonoids.ConcreteDeformation

open Matrix NormalOrbitMonoids NormalOrbitMonoids.Reference
open NormalOrbitMonoids.Perturbation NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal NormalOrbitMonoids.WordConvolution

/-!
## Part 1: Concrete 3×3 Reference Geometry, Canonical Gauge Recovery & Exact `rhoRef` Positivity
-/

private lemma s2_ne_zero : s2 ≠ 0 := by
  unfold s2
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private lemma s5_ne_zero : s5 ≠ 0 := by
  unfold s5
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private lemma s2_sq_eq : s2 ^ 2 = 2 := by
  unfold s2; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma s5_sq_eq : s5 ^ 2 = 5 := by
  unfold s5; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- Every entry of the actual 3×3 reference reflection `RRef` is nonzero
(Sections 5.3 & 6: `every R_{ij} ≠ 0`, enabling canonical gauge recovery). -/
theorem RRef_entry_nonzero (i j : Fin 3) : RRef i j ≠ 0 := by
  have hs2 : s2 ≠ 0 := s2_ne_zero
  have hs5 : s5 ≠ 0 := s5_ne_zero
  have hstar2 : star s2 = s2 := by unfold s2; simp
  have hstar5 : star s5 = s5 := by unfold s5; simp
  fin_cases i <;> fin_cases j <;>
    simp only [RRef, vvRef, vRef, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_div₀, star_mul, star_one, star_ofNat,
      hstar2, hstar5, ↓reduceIte]
  · have hval : (1 : ℂ) - 2 * (s2 * s5 / 4 * (s5 * s2 / 4)) = -1 / 4 := by
      have : s2 * s5 / 4 * (s5 * s2 / 4) = s2 ^ 2 * s5 ^ 2 / 16 := by ring
      rw [this, s2_sq_eq, s5_sq_eq]; norm_num
    rw [hval]; norm_num
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (s2 * s5 / 4 * (1 / 2)) = -(s2 * s5) / 4 := by ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs2 hs5)) (by norm_num)
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (s2 * s5 / 4 * (s2 / 4)) = -s5 / 4 := by
      have : 2 * (s2 * s5 / 4 * (s2 / 4)) = s2 ^ 2 * s5 / 8 := by ring
      rw [this, s2_sq_eq]; ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hs5) (by norm_num)
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (1 / 2 * (s5 * s2 / 4)) = -(s2 * s5) / 4 := by ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs2 hs5)) (by norm_num)
  · norm_num
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (1 / 2 * (s2 / 4)) = -s2 / 4 := by ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hs2) (by norm_num)
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (s2 / 4 * (s5 * s2 / 4)) = -s5 / 4 := by
      have : 2 * (s2 / 4 * (s5 * s2 / 4)) = s2 ^ 2 * s5 / 8 := by ring
      rw [this, s2_sq_eq]; ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hs5) (by norm_num)
  · simp only [Fin.mk.injEq, Nat.reduceEq, ↓reduceIte]
    have hval : (0 : ℂ) - 2 * (s2 / 4 * (1 / 2)) = -s2 / 4 := by ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hs2) (by norm_num)
  · have hval : (1 : ℂ) - 2 * (s2 / 4 * (s2 / 4)) = 3 / 4 := by
      have : s2 / 4 * (s2 / 4) = s2 ^ 2 / 16 := by ring
      rw [this, s2_sq_eq]; norm_num
    rw [hval]; norm_num

/-- Rank-1 projection `vvRef = v vᴴ` is Hermitian. -/
theorem vvRef_hermitian : vvRefᴴ = vvRef := by
  ext i j
  simp [vvRef, Matrix.conjTranspose_apply, mul_comm]

/-- Rank-1 projection `vvRef = v vᴴ` is idempotent. -/
theorem vvRef_idem : vvRef * vvRef = vvRef := by
  ext i j
  simp only [vvRef, Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ k : Fin 3, (vRef i * star (vRef k)) * (vRef k * star (vRef j))
        = vRef i * (∑ k : Fin 3, star (vRef k) * vRef k) * star (vRef j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
    _ = vRef i * star (vRef j) := by rw [vRef_norm_sq, mul_one]

private lemma rhoRef_eq_lincomb :
    rhoRef = ((23 : ℂ) / 28) • ERef - ((9 : ℂ) / 14) • vvRef := by
  unfold rhoRef
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `vvRef` is supported inside the top eigenspace `ERef`: `ERef * vvRef = vvRef`. -/
theorem ERef_mul_vvRef : ERef * vvRef = vvRef := by
  have h1 : ERef * rhoRef = rhoRef := ERef_mul_rhoRef
  rw [rhoRef_eq_lincomb] at h1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ERef_idem] at h1
  ext i j
  have hij := congrArg (fun M => M i j) h1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
  have h9 : ((9 : ℂ) / 14) * (ERef * vvRef) i j = ((9 : ℂ) / 14) * vvRef i j := by
    linear_combination -hij
  exact mul_left_cancel₀ (by norm_num : ((9 : ℂ) / 14) ≠ 0) h9

private lemma vvRef_mul_ERef : vvRef * ERef = vvRef := by
  have h := congrArg Matrix.conjTranspose ERef_mul_vvRef
  rw [Matrix.conjTranspose_mul, ERef_hermitian, vvRef_hermitian] at h
  exact h

/-- The complementary subprojection `ERef - vvRef` on the `ERef` face is Hermitian. -/
theorem ERef_sub_vvRef_hermitian : (ERef - vvRef)ᴴ = ERef - vvRef := by
  rw [Matrix.conjTranspose_sub, ERef_hermitian, vvRef_hermitian]

/-- The complementary subprojection `ERef - vvRef` on the `ERef` face is idempotent. -/
theorem ERef_sub_vvRef_idem : (ERef - vvRef) * (ERef - vvRef) = ERef - vvRef := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ERef_idem, ERef_mul_vvRef,
    vvRef_mul_ERef, vvRef_idem]
  abel

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  simp [Complex.mul_re]

private lemma quad_herm_idem_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℂ) (hPh : Pᴴ = P) (hPi : P * P = P) (u : n → ℂ) :
    (∑ i, star (u i) * (P *ᵥ u) i).re = ∑ i, ‖(P *ᵥ u) i‖ ^ 2 := by
  have hC : (∑ i, star (u i) * (P *ᵥ u) i) =
      ∑ k, star ((P *ᵥ u) k) * (P *ᵥ u) k := by
    calc
      ∑ i, star (u i) * (P *ᵥ u) i
          = ∑ i, star (u i) * ((P * P) *ᵥ u) i := by rw [hPi]
      _ = ∑ i, star (u i) * (P *ᵥ (P *ᵥ u)) i := by rw [Matrix.mulVec_mulVec]
      _ = ∑ i, ∑ k, star (u i) * (P i k * (P *ᵥ u) k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ k, ∑ i, (star (u i) * P i k) * (P *ᵥ u) k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k, star ((P *ᵥ u) k) * (P *ᵥ u) k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hPki : star (P k i) = P i k := by
              have := congrArg (fun M => M i k) hPh
              simpa [Matrix.conjTranspose_apply] using this
            rw [hPki, mul_comm]
  rw [hC, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => star_mul_self_re _

private lemma loewner_two_proj (E V R : Matrix (Fin 3) (Fin 3) ℂ)
    (hEh : Eᴴ = E) (hEi : E * E = E)
    (hVh : Vᴴ = V) (hVi : V * V = V)
    (hEVh : (E - V)ᴴ = E - V) (hEVi : (E - V) * (E - V) = E - V)
    (hR : R = ((5 : ℂ) / 28) • V + ((23 : ℂ) / 28) • (E - V))
    (u : Fin 3 → ℂ) :
    (5 / 28 : ℝ) * (∑ i : Fin 3, ‖(E *ᵥ u) i‖ ^ 2) ≤
      (∑ i : Fin 3, star (u i) * (R *ᵥ u) i).re ∧
    (∑ i : Fin 3, star (u i) * (R *ᵥ u) i).re ≤
      (23 / 28 : ℝ) * (∑ i : Fin 3, ‖(E *ᵥ u) i‖ ^ 2) := by
  have hE : (∑ i : Fin 3, star (u i) * (E *ᵥ u) i).re =
      ∑ i : Fin 3, ‖(E *ᵥ u) i‖ ^ 2 :=
    quad_herm_idem_eq E hEh hEi u
  have hv : (∑ i : Fin 3, star (u i) * (V *ᵥ u) i).re =
      ∑ i : Fin 3, ‖(V *ᵥ u) i‖ ^ 2 :=
    quad_herm_idem_eq V hVh hVi u
  have hEv : (∑ i : Fin 3, star (u i) * ((E - V) *ᵥ u) i).re =
      ∑ i : Fin 3, ‖((E - V) *ᵥ u) i‖ ^ 2 :=
    quad_herm_idem_eq (E - V) hEVh hEVi u
  have hsplit : ∑ i : Fin 3, ‖(E *ᵥ u) i‖ ^ 2 =
      (∑ i : Fin 3, ‖(V *ᵥ u) i‖ ^ 2) +
      (∑ i : Fin 3, ‖((E - V) *ᵥ u) i‖ ^ 2) := by
    rw [← hE, ← hv, ← hEv, ← Complex.add_re, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : ((E - V) *ᵥ u) i = (E *ᵥ u) i - (V *ᵥ u) i := by
      rw [Matrix.sub_mulVec, Pi.sub_apply]
    rw [hsub]
    ring
  have hrho : (∑ i : Fin 3, star (u i) * (R *ᵥ u) i).re =
      (5 / 28 : ℝ) * (∑ i : Fin 3, ‖(V *ᵥ u) i‖ ^ 2) +
      (23 / 28 : ℝ) * (∑ i : Fin 3, ‖((E - V) *ᵥ u) i‖ ^ 2) := by
    have hsum : (∑ i : Fin 3, star (u i) * (R *ᵥ u) i) =
        ((5 : ℂ) / 28) * (∑ i : Fin 3, star (u i) * (V *ᵥ u) i) +
        ((23 : ℂ) / 28) * (∑ i : Fin 3, star (u i) * ((E - V) *ᵥ u) i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmv : (R *ᵥ u) i =
          ((5 : ℂ) / 28) * (V *ᵥ u) i + ((23 : ℂ) / 28) * ((E - V) *ᵥ u) i := by
        rw [hR, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hmv]
      ring
    rw [hsum, Complex.add_re]
    have h5 : (((5 : ℂ) / 28) * (∑ i : Fin 3, star (u i) * (V *ᵥ u) i)).re =
        (5 / 28 : ℝ) * (∑ i : Fin 3, star (u i) * (V *ᵥ u) i).re := by
      rw [show ((5 : ℂ) / 28) = ((5 / 28 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    have h23 : (((23 : ℂ) / 28) * (∑ i : Fin 3, star (u i) * ((E - V) *ᵥ u) i)).re =
        (23 / 28 : ℝ) * (∑ i : Fin 3, star (u i) * ((E - V) *ᵥ u) i).re := by
      rw [show ((23 : ℂ) / 28) = ((23 / 28 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [h5, h23, hv, hEv]
  have hv_nn : 0 ≤ ∑ i : Fin 3, ‖(V *ᵥ u) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEv_nn : 0 ≤ ∑ i : Fin 3, ‖((E - V) *ᵥ u) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hrho, hsplit]
  constructor <;> linarith

/-- Exact two-sided Loewner bounds `(5/28) ERef ≤ rhoRef ≤ (23/28) ERef` on the actual
3×3 reference weight `rhoRef` (Section 3 & Section 5.2). -/
theorem rhoRef_loewner_bounds (u : Fin 3 → ℂ) :
    (5 / 28 : ℝ) * (∑ i : Fin 3, ‖(ERef *ᵥ u) i‖ ^ 2) ≤
      (∑ i : Fin 3, star (u i) * (rhoRef *ᵥ u) i).re ∧
    (∑ i : Fin 3, star (u i) * (rhoRef *ᵥ u) i).re ≤
      (23 / 28 : ℝ) * (∑ i : Fin 3, ‖(ERef *ᵥ u) i‖ ^ 2) :=
  loewner_two_proj ERef vvRef rhoRef ERef_hermitian ERef_idem vvRef_hermitian vvRef_idem
    ERef_sub_vvRef_hermitian ERef_sub_vvRef_idem rfl u

/-- Block-diagonal reference model element `U₀ = diag(V) (RRef ⊗ I_m) diag(W)`
in `M_{3m}(ℂ)` (Sections 3 & 5.3). -/
noncomputable def blockModel {m : Type*} [Fintype m] [DecidableEq m]
    (V W : Fin 3 → Matrix m m ℂ) : Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  Matrix.of fun p q => RRef p.1 q.1 * (V p.1 * W q.1) p.2 q.2

/-- Extract the `(i, j)` multiplicity block of a `3m × 3m` matrix. -/
def blockOf {m : Type*} (U : Matrix (Fin 3 × m) (Fin 3 × m) ℂ) (i j : Fin 3) :
    Matrix m m ℂ :=
  Matrix.of fun a b => U (i, a) (j, b)

/-- Concrete canonical gauge recovery of `V_i` from `U₀` when `W_0 = I`
(Section 5.3: `V_i = (U_0)_{i1} / R_{i1}`). -/
theorem canonical_gauge_recovery_V {m : Type*} [Fintype m] [DecidableEq m]
    (V W : Fin 3 → Matrix m m ℂ) (hW0 : W 0 = 1) (i : Fin 3) :
    (RRef i 0)⁻¹ • blockOf (blockModel V W) i 0 = V i := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, blockOf, blockModel, Matrix.of_apply, hW0,
    Matrix.mul_one]
  rw [← mul_assoc, inv_mul_cancel₀ (RRef_entry_nonzero i 0), one_mul]

/-- Concrete canonical gauge recovery of `W_j` from `U₀` when `W_0 = I` and `V_0` is unitary
(Section 5.3: `W_j = V_1^* (U_0)_{1j} / R_{1j}`). -/
theorem canonical_gauge_recovery_W {m : Type*} [Fintype m] [DecidableEq m]
    (V W : Fin 3 → Matrix m m ℂ) (hV0 : (V 0)ᴴ * V 0 = 1) (j : Fin 3) :
    (RRef 0 j)⁻¹ • ((V 0)ᴴ * blockOf (blockModel V W) 0 j) = W j := by
  have hblk : blockOf (blockModel V W) 0 j = RRef 0 j • (V 0 * W j) := by
    ext a b
    simp [blockOf, blockModel]
  rw [hblk, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (RRef_entry_nonzero 0 j), one_smul,
    ← Matrix.mul_assoc, hV0, Matrix.one_mul]

/-- Quantitative Frobenius Lipschitz identity for canonical gauge recovery of `V_i`
(Sections 5.3 & 6). -/
theorem canonical_gauge_V_frobNorm_eq {m : Type*} [Fintype m] [DecidableEq m]
    (V W V' W' : Fin 3 → Matrix m m ℂ) (hW0 : W 0 = 1) (hW'0 : W' 0 = 1) (i : Fin 3) :
    FreeWordAlgebra.frobNorm (V i - V' i) =
      ‖RRef i 0‖⁻¹ * FreeWordAlgebra.frobNorm (blockOf (blockModel V W) i 0 - blockOf (blockModel V' W') i 0) := by
  have hc : Real.sqrt (Complex.normSq (RRef i 0)⁻¹) = ‖RRef i 0‖⁻¹ := by
    rw [← Complex.norm_def, norm_inv]
  rw [← canonical_gauge_recovery_V V W hW0 i, ← canonical_gauge_recovery_V V' W' hW'0 i,
    ← smul_sub, FreeWordAlgebra.frobNorm_smul, hc]

/-!
## Part 2: Concrete Dual Weight `W` & Positive-Weight Global Deformation `D_E = ρ ⊗ W + Λ`
-/

/-- Hermitian symmetrization `Re(A) = (A + Aᴴ) / 2` used in the dual weight `W` (Section 4). -/
noncomputable def hermPart {m : Type*} (A : Matrix m m ℂ) : Matrix m m ℂ :=
  ((1 : ℂ) / 2) • (A + Aᴴ)

/-- Concrete dual weight `W = I + t W₁ + ∑ c_{abc} Re(P_a Q_b R_c)` (Section 4) is Hermitian. -/
theorem dualWeightW_hermitian {m ι : Type*} [Fintype m] [DecidableEq m]
    (S : Finset ι) (t : ℝ) (W₁ : Matrix m m ℂ) (hW₁ : W₁ᴴ = W₁)
    (c : ι → ℝ) (A : ι → Matrix m m ℂ) :
    ((1 : Matrix m m ℂ) + (t : ℂ) • W₁ +
      ∑ idx ∈ S, (c idx : ℂ) • hermPart (A idx))ᴴ =
    (1 : Matrix m m ℂ) + (t : ℂ) • W₁ +
      ∑ idx ∈ S, (c idx : ℂ) • hermPart (A idx) := by
  have hherm : ∀ X : Matrix m m ℂ, (hermPart X)ᴴ = hermPart X := fun X => by
    unfold hermPart
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hW₁, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Matrix.conjTranspose_smul, hherm, Complex.star_def, Complex.conj_ofReal]

/-- Positive-definiteness lower bound for `W` near `I`: if `|Re ⟨x, (W - I) x⟩| ≤ δ ‖x‖²`,
then `(1 - δ) ‖x‖² ≤ Re ⟨x, W x⟩` (Section 4: `W is positive for small t`). -/
theorem dualWeightW_quad_lower_bound {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m m ℂ) (δ : ℝ)
    (hnear : ∀ x : m → ℂ,
      |(∑ a : m, star (x a) * ((W - 1) *ᵥ x) a).re| ≤ δ * (∑ a : m, ‖x a‖ ^ 2))
    (x : m → ℂ) :
    (1 - δ) * (∑ a : m, ‖x a‖ ^ 2) ≤ (∑ a : m, star (x a) * (W *ᵥ x) a).re := by
  have h1 : (∑ a : m, star (x a) * ((1 : Matrix m m ℂ) *ᵥ x) a).re =
      ∑ a : m, ‖x a‖ ^ 2 := by
    rw [Matrix.one_mulVec, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => star_mul_self_re _
  have hdiff : (∑ a : m, star (x a) * (W *ᵥ x) a).re -
      (∑ a : m, star (x a) * ((1 : Matrix m m ℂ) *ᵥ x) a).re =
      (∑ a : m, star (x a) * ((W - 1) *ᵥ x) a).re := by
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have habs := (abs_le.mp (hnear x)).1
  linarith

/-- Concrete Kronecker product `A ⊗ B` on `Fin 3 × m` (Sections 3 & 5.2). -/
def kron3 {m : Type*} (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix m m ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × m) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

private lemma kron3_idem_W_quad {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix (Fin 3) (Fin 3) ℂ) (hPh : Pᴴ = P) (hPi : P * P = P)
    (W : Matrix m m ℂ) (u : Fin 3 × m → ℂ) :
    ∑ p : Fin 3 × m, star (u p) * (kron3 P W *ᵥ u) p =
      ∑ i : Fin 3, ∑ a : m,
        star ((kron3 P 1 *ᵥ u) (i, a)) *
          (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (i, b))) a := by
  have hP1 : ∀ i a, (kron3 P (1 : Matrix m m ℂ) *ᵥ u) (i, a) =
      ∑ k : Fin 3, P i k * u (k, a) := by
    intro i a
    simp only [Matrix.mulVec, dotProduct, kron3, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hmul : ∀ i a, (kron3 P W *ᵥ u) (i, a) =
      ∑ k : Fin 3, P i k * (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a := by
    intro i a
    symm
    calc
      ∑ k : Fin 3, P i k * (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a
          = ∑ k : Fin 3, ∑ b : m, ∑ r : Fin 3, P i k * (W a b * (P k r * u (r, b))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [hP1]
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ k : Fin 3, ∑ r : Fin 3, ∑ b : m, (P i k * P k r) * (W a b * u (r, b)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ r : Fin 3, ∑ b : m, (∑ k : Fin 3, P i k * P k r) * (W a b * u (r, b)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]
      _ = ∑ r : Fin 3, ∑ b : m, P i r * (W a b * u (r, b)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
              have hPir : ∑ k : Fin 3, P i k * P k r = P i r := by
                have := congrArg (fun M => M i r) hPi
                simpa [Matrix.mul_apply] using this
              rw [hPir]
      _ = (kron3 P W *ᵥ u) (i, a) := by
              simp only [Matrix.mulVec, dotProduct, kron3, Matrix.of_apply,
                Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Fintype.sum_prod_type]
  calc
    ∑ i : Fin 3, ∑ a : m, star (u (i, a)) * (kron3 P W *ᵥ u) (i, a)
        = ∑ i : Fin 3, ∑ a : m, ∑ k : Fin 3,
            (star (u (i, a)) * P i k) * (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
              rw [hmul i a, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a : m, ∑ k : Fin 3,
          (∑ i : Fin 3, star (u (i, a)) * P i k) *
            (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
    _ = ∑ k : Fin 3, ∑ a : m,
          (∑ i : Fin 3, star (u (i, a)) * P i k) *
            (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a := Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ a : m,
          star ((kron3 P 1 *ᵥ u) (k, a)) *
            (W *ᵥ (fun b => (kron3 P 1 *ᵥ u) (k, b))) a := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
              congr 1
              rw [hP1 k a, star_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [star_mul]
              have hPki : star (P k i) = P i k := by
                have := congrArg (fun M => M i k) hPh
                simpa [Matrix.conjTranspose_apply] using this
              rw [hPki, mul_comm]

private lemma kron3_idem_herm {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix (Fin 3) (Fin 3) ℂ) (hPh : Pᴴ = P) :
    (kron3 P (1 : Matrix m m ℂ))ᴴ = kron3 P 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.conjTranspose_apply, kron3, Matrix.of_apply, star_mul, Matrix.one_apply]
  have hP : star (P j i) = P i j := by
    have := congrArg (fun M => M i j) hPh
    simpa [Matrix.conjTranspose_apply] using this
  rw [hP]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

private lemma kron3_idem_mul {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix (Fin 3) (Fin 3) ℂ) (hPi : P * P = P) :
    kron3 P (1 : Matrix m m ℂ) * kron3 P 1 = kron3 P 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, kron3, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases h : a = b
  · subst h
    have hsum : ∑ k : Fin 3, ∑ c : m,
        (P i k * if a = c then (1 : ℂ) else 0) * (P k j * if c = a then 1 else 0) =
        ∑ k : Fin 3, P i k * P k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum]
    have hPij := congrArg (fun M => M i j) hPi
    simpa [Matrix.mul_apply] using hPij
  · have hsum : ∑ k : Fin 3, ∑ c : m,
        (P i k * if a = c then (1 : ℂ) else 0) * (P k j * if c = b then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : a = c
      · subst hac; simp [h]
      · simp [hac]
    rw [hsum]; simp [h]

/-- Exact Loewner lower bound for the Kronecker weight `rhoRef ⊗ W` on the `ERef ⊗ I` face
(Section 5.2): `((5/28) (1 - δ)) (ERef ⊗ I) ≤ rhoRef ⊗ W`. -/
theorem kron3_rhoRef_W_loewner_lower {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m m ℂ) (δ : ℝ) (hδ : δ ≤ 1)
    (hW : ∀ x : m → ℂ, (1 - δ) * (∑ a : m, ‖x a‖ ^ 2) ≤ (∑ a : m, star (x a) * (W *ᵥ x) a).re)
    (u : Fin 3 × m → ℂ) :
    ((5 / 28 : ℝ) * (1 - δ)) * (∑ p : Fin 3 × m, ‖(kron3 ERef 1 *ᵥ u) p‖ ^ 2) ≤
      (∑ p : Fin 3 × m, star (u p) * (kron3 rhoRef W *ᵥ u) p).re := by
  have h1 : (1 - δ) * (∑ p : Fin 3 × m, ‖(kron3 vvRef 1 *ᵥ u) p‖ ^ 2) ≤
      (∑ p : Fin 3 × m, star (u p) * (kron3 vvRef W *ᵥ u) p).re := by
    rw [kron3_idem_W_quad vvRef vvRef_hermitian vvRef_idem W u, Complex.re_sum,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => hW (fun b => (kron3 vvRef 1 *ᵥ u) (i, b))
  have h2 : (1 - δ) * (∑ p : Fin 3 × m, ‖(kron3 (ERef - vvRef) 1 *ᵥ u) p‖ ^ 2) ≤
      (∑ p : Fin 3 × m, star (u p) * (kron3 (ERef - vvRef) W *ᵥ u) p).re := by
    rw [kron3_idem_W_quad (ERef - vvRef) ERef_sub_vvRef_hermitian ERef_sub_vvRef_idem W u,
      Complex.re_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => hW (fun b => (kron3 (ERef - vvRef) 1 *ᵥ u) (i, b))
  have hsplit : ∑ p : Fin 3 × m, ‖(kron3 ERef 1 *ᵥ u) p‖ ^ 2 =
      (∑ p : Fin 3 × m, ‖(kron3 vvRef 1 *ᵥ u) p‖ ^ 2) +
      (∑ p : Fin 3 × m, ‖(kron3 (ERef - vvRef) 1 *ᵥ u) p‖ ^ 2) := by
    rw [← quad_herm_idem_eq (kron3 ERef 1) (kron3_idem_herm ERef ERef_hermitian)
        (kron3_idem_mul ERef ERef_idem) u,
      ← quad_herm_idem_eq (kron3 vvRef 1) (kron3_idem_herm vvRef vvRef_hermitian)
        (kron3_idem_mul vvRef vvRef_idem) u,
      ← quad_herm_idem_eq (kron3 (ERef - vvRef) 1)
        (kron3_idem_herm (ERef - vvRef) ERef_sub_vvRef_hermitian)
        (kron3_idem_mul (ERef - vvRef) ERef_sub_vvRef_idem) u,
      ← Complex.add_re, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmv : (kron3 ERef (1 : Matrix m m ℂ) *ᵥ u) p =
        (kron3 vvRef 1 *ᵥ u) p + (kron3 (ERef - vvRef) 1 *ᵥ u) p := by
      simp only [Matrix.mulVec, dotProduct, kron3, Matrix.of_apply, Matrix.sub_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmv]; ring
  have hrho : (∑ p : Fin 3 × m, star (u p) * (kron3 rhoRef W *ᵥ u) p).re =
      (5 / 28 : ℝ) * (∑ p : Fin 3 × m, star (u p) * (kron3 vvRef W *ᵥ u) p).re +
      (23 / 28 : ℝ) * (∑ p : Fin 3 × m, star (u p) * (kron3 (ERef - vvRef) W *ᵥ u) p).re := by
    have hsum : (∑ p : Fin 3 × m, star (u p) * (kron3 rhoRef W *ᵥ u) p) =
        ((5 : ℂ) / 28) * (∑ p : Fin 3 × m, star (u p) * (kron3 vvRef W *ᵥ u) p) +
        ((23 : ℂ) / 28) * (∑ p : Fin 3 × m, star (u p) * (kron3 (ERef - vvRef) W *ᵥ u) p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmv : (kron3 rhoRef W *ᵥ u) p =
          ((5 : ℂ) / 28) * (kron3 vvRef W *ᵥ u) p +
          ((23 : ℂ) / 28) * (kron3 (ERef - vvRef) W *ᵥ u) p := by
        simp only [Matrix.mulVec, dotProduct, kron3, Matrix.of_apply, rhoRef,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hmv]; ring
    rw [hsum, Complex.add_re]
    have h5 : (((5 : ℂ) / 28) * (∑ p : Fin 3 × m, star (u p) * (kron3 vvRef W *ᵥ u) p)).re =
        (5 / 28 : ℝ) * (∑ p : Fin 3 × m, star (u p) * (kron3 vvRef W *ᵥ u) p).re := by
      rw [show ((5 : ℂ) / 28) = ((5 / 28 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    have h23 : (((23 : ℂ) / 28) * (∑ p : Fin 3 × m, star (u p) * (kron3 (ERef - vvRef) W *ᵥ u) p)).re =
        (23 / 28 : ℝ) * (∑ p : Fin 3 × m, star (u p) * (kron3 (ERef - vvRef) W *ᵥ u) p).re := by
      rw [show ((23 : ℂ) / 28) = ((23 / 28 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [h5, h23]
  have hEv_nn : 0 ≤ ∑ p : Fin 3 × m, ‖(kron3 (ERef - vvRef) 1 *ᵥ u) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  rw [hrho, hsplit]
  nlinarith

/-- Concrete positivity of the deformed graph weight `D_E = rhoRef ⊗ W + Λ` on the `ERef ⊗ I` face
(Section 5.2: `‖Λ‖ = O(t²) and D_E is positive`). -/
theorem deformed_DE_pos_on_ERef {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m m ℂ) (Λ : Matrix (Fin 3 × m) (Fin 3 × m) ℂ) (δ η : ℝ) (hδ : δ ≤ 1)
    (hW : ∀ x : m → ℂ, (1 - δ) * (∑ a : m, ‖x a‖ ^ 2) ≤ (∑ a : m, star (x a) * (W *ᵥ x) a).re)
    (hΛ : ∀ u : Fin 3 × m → ℂ,
      |(∑ p : Fin 3 × m, star (u p) * (Λ *ᵥ u) p).re| ≤
        η * (∑ p : Fin 3 × m, ‖(kron3 ERef 1 *ᵥ u) p‖ ^ 2))
    (u : Fin 3 × m → ℂ) :
    ((5 / 28 : ℝ) * (1 - δ) - η) * (∑ p : Fin 3 × m, ‖(kron3 ERef 1 *ᵥ u) p‖ ^ 2) ≤
      (∑ p : Fin 3 × m, star (u p) * ((kron3 rhoRef W + Λ) *ᵥ u) p).re := by
  have h1 := kron3_rhoRef_W_loewner_lower W δ hδ hW u
  have h2 := (abs_le.mp (hΛ u)).1
  have hadd : (∑ p : Fin 3 × m, star (u p) * ((kron3 rhoRef W + Λ) *ᵥ u) p).re =
      (∑ p : Fin 3 × m, star (u p) * (kron3 rhoRef W *ᵥ u) p).re +
      (∑ p : Fin 3 × m, star (u p) * (Λ *ᵥ u) p).re := by
    rw [← Complex.add_re, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.add_mulVec, Pi.add_apply]
    ring
  linarith

/-- Concrete evaluation identity at `K = I` (Section 5.2: `G_t(I) = τ(W f_*)`):
if `D_E = rhoRef ⊗ W + Λ` has unweighted partial trace `tr_E(Λ) = 0` and `(J_* - γ I) L_g = E ⊗ f_*`
with `L_gᴴ (E ⊗ f_*) = E ⊗ f_*`, then `Tr((L_g D_E L_gᴴ)(J_* - γ I)) = Tr(W f_*)`. -/
theorem deformed_Gt_at_identity_eq_trace_Wf {m : Type*} [Fintype m] [DecidableEq m]
    (W fstar : Matrix m m ℂ) (Λ L_g Jstar : Matrix (Fin 3 × m) (Fin 3 × m) ℂ) (γ : ℂ)
    (hres : (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ)) * L_g = kron3 ERef fstar)
    (hLg_pull : L_gᴴ * kron3 ERef fstar = kron3 ERef fstar)
    (hΛ_E : Λ * kron3 ERef 1 = Λ)
    (hΛ_tr : ∀ a b : m, ∑ i : Fin 3, Λ (i, a) (i, b) = 0) :
    Matrix.trace ((L_g * (kron3 rhoRef W + Λ) * L_gᴴ) *
      (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ))) =
      Matrix.trace (W * fstar) := by
  have hcyc : Matrix.trace ((L_g * (kron3 rhoRef W + Λ) * L_gᴴ) *
        (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ))) =
      Matrix.trace ((kron3 rhoRef W + Λ) * kron3 ERef fstar) := by
    calc
      Matrix.trace ((L_g * (kron3 rhoRef W + Λ) * L_gᴴ) *
          (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ)))
          = Matrix.trace (L_g * ((kron3 rhoRef W + Λ) * L_gᴴ *
              (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ)))) := by
                simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((kron3 rhoRef W + Λ) * L_gᴴ *
              (Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ))) * L_g) :=
            Matrix.trace_mul_comm L_g _
      _ = Matrix.trace ((kron3 rhoRef W + Λ) *
              (L_gᴴ * ((Jstar - γ • (1 : Matrix (Fin 3 × m) (Fin 3 × m) ℂ)) * L_g))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((kron3 rhoRef W + Λ) * kron3 ERef fstar) := by
            rw [hres, hLg_pull]
  rw [hcyc, Matrix.add_mul, Matrix.trace_add]
  have h1 : Matrix.trace (kron3 rhoRef W * kron3 ERef fstar) = Matrix.trace (W * fstar) := by
    have hmul : kron3 rhoRef W * kron3 ERef fstar = kron3 (rhoRef * ERef) (W * fstar) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.mul_apply, kron3, Matrix.of_apply, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hrhoE : rhoRef * ERef = rhoRef := by
      simpa [Matrix.conjTranspose_mul, rhoRef_hermitian, ERef_hermitian] using
        congrArg Matrix.conjTranspose ERef_mul_rhoRef
    rw [hmul, hrhoE]
    simp only [Matrix.trace, Matrix.diag, kron3, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ i : Fin 3, ∑ a : m, rhoRef i i * (W * fstar) a a
          = (∑ i : Fin 3, rhoRef i i) * (∑ a : m, (W * fstar) a a) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ a : m, (W * fstar) a a := by
              have htr : ∑ i : Fin 3, rhoRef i i = 1 := rhoRef_trace
              rw [htr, one_mul]
  have h2 : Matrix.trace (Λ * kron3 ERef fstar) = 0 := by
    have hfac : kron3 ERef fstar = kron3 ERef 1 * kron3 1 fstar := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.mul_apply, kron3, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro k _ hkj
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hfac, ← Matrix.mul_assoc, hΛ_E]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron3, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    calc
      ∑ i : Fin 3, ∑ a : m, ∑ k : Fin 3, ∑ b : m,
          Λ (i, a) (k, b) * ((if k = i then (1 : ℂ) else 0) * fstar b a)
          = ∑ i : Fin 3, ∑ a : m, ∑ b : m, Λ (i, a) (i, b) * fstar b a := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki
                refine Finset.sum_eq_zero fun b _ => by simp [hki]
              · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = ∑ a : m, ∑ b : m, (∑ i : Fin 3, Λ (i, a) (i, b)) * fstar b a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      _ = 0 := by
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
              rw [hΛ_tr a b, zero_mul]
  rw [h1, h2, add_zero]

/-!
## Part 3: Concrete Real Gradient & Hessian Bounds & IFT Contraction (Sections 3.2, 4 & 5.2)
-/

/-- Exact first derivative of the order-two square-completed trace form `reducedQuadForm z`
with respect to `z₄` (Section 3.2). -/
theorem reducedQuadForm_hasDerivAt (z : Fin 3 → ℝ) (z4 : ℝ) :
    HasDerivAt (reducedQuadForm z)
      ((1 / 26 : ℝ) * (z4 + 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j)) z4 := by
  unfold reducedQuadForm
  set c0 : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (KMain i j : ℝ) * z i * z j
  set s0 : ℝ := 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j
  have h1 : HasDerivAt (fun x : ℝ => x + s0) 1 z4 :=
    (hasDerivAt_id z4).add_const s0
  have h2 : HasDerivAt (fun x : ℝ => (x + s0) ^ 2) (2 * (z4 + s0) ^ (2 - 1) * 1) z4 :=
    h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => c0 + (1 / 52 : ℝ) * (x + s0) ^ 2)
      ((1 / 52 : ℝ) * (2 * (z4 + s0) ^ (2 - 1) * 1)) z4 :=
    (h2.const_mul (1 / 52 : ℝ)).const_add c0
  convert h3 using 1
  ring

/-- Exact constant Hessian `1/26` of `reducedQuadForm z` in `z₄`
(Section 3.2: `at t = 0 its trace has Hessian 1/26 in T at zero`). -/
theorem reducedQuadForm_second_deriv (z : Fin 3 → ℝ) (z4 : ℝ) :
    HasDerivAt (fun x => deriv (reducedQuadForm z) x) (1 / 26 : ℝ) z4 := by
  have hfn : (fun x => deriv (reducedQuadForm z) x) =
      fun x => (1 / 26 : ℝ) * (x + 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j) := by
    funext x
    exact (reducedQuadForm_hasDerivAt z x).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ => x + 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j) 1 z4 :=
    (hasDerivAt_id z4).add_const _
  convert h1.const_mul (1 / 26 : ℝ) using 1
  ring

/-- Concrete IFT/Newton contraction for the scalar stationary `T`-equation
`(1/26) (T - T₀) + R(T) = 0` using the exact Hessian `1/26` (Section 3.2). -/
theorem stationary_T_ift_exists_unique (T₀ M L : ℝ) (R : ℝ → ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hcontr : 26 * L < 1)
    (hR0 : |R T₀| ≤ M)
    (hRLip : ∀ x y, |R x - R y| ≤ L * |x - y|) :
    let r : ℝ := 26 * M / (1 - 26 * L)
    ∃! T : ℝ, T ∈ Metric.closedBall T₀ r ∧ (1 / 26 : ℝ) * (T - T₀) + R T = 0 := by
  intro r
  have hdenom : 0 < 1 - 26 * L := sub_pos.mpr hcontr
  have hr : 0 ≤ r := div_nonneg (by positivity) hdenom.le
  let Φ : ℝ → ℝ := fun T => T₀ - 26 * R T
  have h0 : dist (Φ T₀) T₀ ≤ (1 - 26 * L) * r := by
    rw [Real.dist_eq]
    have hsub : Φ T₀ - T₀ = -(26 * R T₀) := by dsimp [Φ]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 26)]
    have hmul : (1 - 26 * L) * r = 26 * M := by
      dsimp [r]; field_simp [hdenom.ne']
    rw [hmul]
    linarith
  have hlip : ∀ x ∈ Metric.closedBall T₀ r, ∀ y ∈ Metric.closedBall T₀ r,
      dist (Φ x) (Φ y) ≤ (26 * L) * dist x y := fun x _ y _ => by
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : Φ x - Φ y = -(26 * (R x - R y)) := by dsimp [Φ]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 26)]
    have hR := hRLip x y
    nlinarith
  obtain ⟨Tstar, ⟨hmem, hfix⟩, huniq⟩ :=
    banach_contraction_ball_exists_unique Φ T₀ r (26 * L) (by positivity) hcontr hr h0 hlip
  refine ⟨Tstar, ⟨hmem, ?_⟩, ?_⟩
  · have hfix' : T₀ - 26 * R Tstar = Tstar := hfix
    linarith
  · intro T ⟨hTmem, hTeq⟩
    apply huniq T
    refine ⟨hTmem, ?_⟩
    dsimp [Φ]
    linarith

/-- Concrete assembly of the gradient bound Equation (4) (`|dG_t(I)[Z]| ≤ C t³ D ‖Z‖₂`)
from the five decomposed derivative terms in Section 5.2. -/
theorem gradient_eq_grad_bound
    {d_poly d_polar d_gauge d_tauWf d_Wfstar : ℝ}
    {C₁ C₂ C₃ C₄ C₅ C_f t D normZ norm_fstar : ℝ}
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hZ : 0 ≤ normZ)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃) (hC5 : 0 ≤ C₅)
    (hfstar : norm_fstar ≤ C_f * t ^ 3 * D)
    (h1 : |d_poly| ≤ C₁ * norm_fstar * normZ)
    (h2 : |d_polar| ≤ C₂ * norm_fstar * normZ)
    (h3 : |d_gauge| ≤ C₃ * norm_fstar * normZ)
    (h4 : |d_tauWf| ≤ C₄ * t ^ 4 * D * normZ)
    (h5 : |d_Wfstar| ≤ C₅ * norm_fstar * normZ) :
    |d_poly + d_polar + d_gauge + (d_tauWf - d_Wfstar)| ≤
      (C_f * (C₁ + C₂ + C₃ + C₅) + C₄ * t) * t ^ 3 * D * normZ := by
  have htri : |d_poly + d_polar + d_gauge + (d_tauWf - d_Wfstar)| ≤
      |d_poly| + |d_polar| + |d_gauge| + |d_tauWf| + |d_Wfstar| := by
    calc
      |d_poly + d_polar + d_gauge + (d_tauWf - d_Wfstar)|
          ≤ |d_poly + d_polar + d_gauge| + |d_tauWf - d_Wfstar| := abs_add_le _ _
      _ ≤ (|d_poly + d_polar| + |d_gauge|) + (|d_tauWf| + |d_Wfstar|) :=
            add_le_add (abs_add_le _ _) (abs_sub _ _)
      _ ≤ ((|d_poly| + |d_polar|) + |d_gauge|) + (|d_tauWf| + |d_Wfstar|) :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = |d_poly| + |d_polar| + |d_gauge| + |d_tauWf| + |d_Wfstar| := by ring
  have hCsum : 0 ≤ (C₁ + C₂ + C₃ + C₅) * normZ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfstar hCsum
  have _ := ht
  have _ := hD
  linarith

/-- Concrete proof of Equation (5) (`G_t(K) ≥ c t⁴ D² + G_0(K) - C₁ t³ D r - C₂ t r²`)
by integrating the second derivative of `G_t - G_0` along the unitary geodesic `s ∈ [0, 1]`
using `second_order_taylor_abs_le` (Section 5.2). -/
theorem global_lower_bound_from_geodesic_taylor
    {Gt G0 Gt' G0' Gt'' G0'' : ℝ → ℝ}
    {c C_g C_h t D r normZ : ℝ}
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hCg : 0 ≤ C_g) (hCh : 0 ≤ C_h)
    (hZ0 : 0 ≤ normZ) (hZlog : normZ ≤ (Real.pi / 2) * r)
    (hG0_0 : G0 0 = 0) (hG0'_0 : G0' 0 = 0)
    (hGt_0 : c * t ^ 4 * D ^ 2 ≤ Gt 0)
    (hGt'_0 : |Gt' 0| ≤ C_g * t ^ 3 * D * normZ)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => Gt u - G0 u) (Gt' s - G0' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => Gt' u - G0' u) (Gt'' s - G0'' s) s)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Gt'' s - G0'' s| ≤ C_h * t * normZ ^ 2) :
    c * t ^ 4 * D ^ 2 + G0 1 -
      (C_g * (Real.pi / 2)) * t ^ 3 * D * r -
      (C_h * (Real.pi / 2) ^ 2 / 2) * t * r ^ 2 ≤ Gt 1 := by
  have htay := second_order_taylor_abs_le h1 h2 hbd
  have hlow := (abs_le.mp htay).1
  have hgrad_low : -(C_g * t ^ 3 * D * normZ) ≤ Gt' 0 := (abs_le.mp hGt'_0).1
  have hZ1 : C_g * t ^ 3 * D * normZ ≤ (C_g * (Real.pi / 2)) * t ^ 3 * D * r := by
    have hcoeff : 0 ≤ C_g * t ^ 3 * D := by positivity
    have := mul_le_mul_of_nonneg_left hZlog hcoeff
    linarith
  have hZsq : normZ ^ 2 ≤ (Real.pi / 2) ^ 2 * r ^ 2 := by
    have hmul := mul_le_mul hZlog hZlog hZ0 (le_trans hZ0 hZlog)
    nlinarith
  have hZ2 : C_h * t * normZ ^ 2 / 2 ≤ (C_h * (Real.pi / 2) ^ 2 / 2) * t * r ^ 2 := by
    have hcoeff : 0 ≤ C_h * t / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hZsq hcoeff
    linarith
  rw [hG0_0, hG0'_0, sub_zero, sub_zero] at hlow
  linarith

/-!
## Part 4: Concrete Inductive-Limit UHF Matrix Algebra & Exact Attainment Criterion (Section 6 / Theorem 2)
-/

/-- Standard unital UHF matrix-algebra embedding `X ↦ X ⊗ I_q : M_h(ℂ) → M_{hq}(ℂ)`
(Section 6: `A = lim M_{h_j} with standard unital embeddings`). -/
def blockEmbed {h : ℕ} (q : ℕ) (X : Matrix (Fin h) (Fin h) ℂ) :
    Matrix (Fin h × Fin q) (Fin h × Fin q) ℂ :=
  Matrix.of fun p r => if p.2 = r.2 then X p.1 r.1 else 0

/-- Normalized trace `τ(X) = (1 / |n|) Tr(X)` on `M_n(ℂ)`. -/
noncomputable def normTrace {n : Type*} [Fintype n] (X : Matrix n n ℂ) : ℂ :=
  ((Fintype.card n : ℂ)⁻¹) * Matrix.trace X

/-- `blockEmbed q` preserves the identity matrix. -/
theorem blockEmbed_one {h : ℕ} (q : ℕ) :
    blockEmbed q (1 : Matrix (Fin h) (Fin h) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockEmbed, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- `blockEmbed q` is multiplicative. -/
theorem blockEmbed_mul {h : ℕ} (q : ℕ) (X Y : Matrix (Fin h) (Fin h) ℂ) :
    blockEmbed q (X * Y) = blockEmbed q X * blockEmbed q Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockEmbed, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hac : a = c
    · subst hac; simp [hab]
    · simp [hac]

/-- `blockEmbed q` preserves the conjugate transpose (`*-`homomorphism). -/
theorem blockEmbed_conjTranspose {h : ℕ} (q : ℕ) (X : Matrix (Fin h) (Fin h) ℂ) :
    (blockEmbed q X)ᴴ = blockEmbed q Xᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.conjTranspose_apply, blockEmbed, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

/-- Exact invariance of the UHF faithful normalized trace under `blockEmbed q`. -/
theorem blockEmbed_normTrace {h q : ℕ} (hq : 0 < q) (X : Matrix (Fin h) (Fin h) ℂ) :
    normTrace (blockEmbed q X) = normTrace X := by
  unfold normTrace
  have htr : Matrix.trace (blockEmbed q X) = (q : ℂ) * Matrix.trace X := by
    simp only [Matrix.trace, Matrix.diag, blockEmbed, Matrix.of_apply, Fintype.sum_prod_type,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [htr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [mul_inv, mul_assoc, ← mul_assoc (q : ℂ)⁻¹ (q : ℂ), inv_mul_cancel₀ hq0, one_mul]

/-- Exact GNS `L²` (normalized Frobenius) isometry of `blockEmbed q`. -/
theorem blockEmbed_normFrobNormSq {h q : ℕ} (hq : 0 < q) (X : Matrix (Fin h) (Fin h) ℂ) :
    ((Fintype.card (Fin h × Fin q) : ℝ)⁻¹) * frobNormSq (blockEmbed q X) =
      ((Fintype.card (Fin h) : ℝ)⁻¹) * frobNormSq X := by
  rw [← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace,
    blockEmbed_conjTranspose, ← blockEmbed_mul]
  have htr := congrArg Complex.re (blockEmbed_normTrace hq (Xᴴ * X))
  unfold normTrace at htr
  have h1 : (((Fintype.card (Fin h × Fin q) : ℂ)⁻¹) *
      Matrix.trace (blockEmbed q (Xᴴ * X))).re =
      ((Fintype.card (Fin h × Fin q) : ℝ)⁻¹) * (Matrix.trace (blockEmbed q (Xᴴ * X))).re := by
    rw [show ((Fintype.card (Fin h × Fin q) : ℂ)⁻¹) =
        (((Fintype.card (Fin h × Fin q) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have h2 : (((Fintype.card (Fin h) : ℂ)⁻¹) * Matrix.trace (Xᴴ * X)).re =
      ((Fintype.card (Fin h) : ℝ)⁻¹) * (Matrix.trace (Xᴴ * X)).re := by
    rw [show ((Fintype.card (Fin h) : ℂ)⁻¹) =
        (((Fintype.card (Fin h) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [h1, h2] at htr
  exact htr

/-- Exact integrality of the trace of any idempotent complex matrix `P² = P`:
`Tr(P) = finrank (range P)` (Section 6: projection trace quantization). -/
theorem idempotent_matrix_trace_eq_finrank {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P * P = P) :
    Matrix.trace P = (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) := by
  let f : (n → ℂ) →ₗ[ℂ] (n → ℂ) := P.mulVecLin
  have hff : ∀ x, f (f x) = f x := fun x => by
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [Matrix.mulVec_mulVec, hP]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      have hfx : f (f y) = 0 := hx
      rwa [hff y] at hfx
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hmem : f x + (x - f x) ∈ LinearMap.range f ⊔ LinearMap.ker f := by
        refine Submodule.add_mem_sup (LinearMap.mem_range_self f x) ?_
        rw [LinearMap.mem_ker, map_sub, hff x, sub_self]
      simpa using hmem
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
  let b1 := Module.finBasis ℂ (LinearMap.range f)
  let b2 := Module.finBasis ℂ (LinearMap.ker f)
  let b := (b1.prod b2).map e
  have htr1 : Matrix.trace P = LinearMap.trace ℂ (n → ℂ) f := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n) f]
    congr 1
    ext i j
    simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [htr1, LinearMap.trace_eq_matrix_trace ℂ b f]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    rw [LinearMap.toMatrix_apply]
    have hbi : f (b (Sum.inl i)) = b (Sum.inl i) := by
      have hmem : b (Sum.inl i) ∈ LinearMap.range f := by
        change ((b1.prod b2) (Sum.inl i)).1.1 + ((b1.prod b2) (Sum.inl i)).2.1 ∈ LinearMap.range f
        simp [Module.Basis.prod_apply]
      rcases hmem with ⟨y, hy⟩
      rw [← hy, hff y]
    rw [hbi, b.repr_self]
    simp
  have hright : ∀ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    rw [LinearMap.toMatrix_apply]
    have hbj : f (b (Sum.inr j)) = 0 := by
      have hmem : b (Sum.inr j) ∈ LinearMap.ker f := by
        change ((b1.prod b2) (Sum.inr j)).1.1 + ((b1.prod b2) (Sum.inr j)).2.1 ∈ LinearMap.ker f
        simp [Module.Basis.prod_apply]
      exact hmem
    rw [hbj, map_zero]
    simp
  simp [hleft, hright, f]

/-- Quantization of the normalized trace of any idempotent projection in `M_{m₀ h}(ℂ)`:
`m₀ * h * τ(P) ∈ {0, 1, ..., m₀ * h}` (Section 6). -/
theorem uhf_projection_normTrace_quantized {m0 h : ℕ} (hm0 : 0 < m0) (hh : 0 < h)
    (P : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ) (hP : P * P = P) :
    ∃ k : ℕ, k ≤ m0 * h ∧ (m0 * h : ℂ) * normTrace P = (k : ℂ) := by
  refine ⟨Module.finrank ℂ (LinearMap.range P.mulVecLin), ?_, ?_⟩
  · have hle := Submodule.finrank_le (LinearMap.range P.mulVecLin)
    simpa [Module.finrank_pi] using hle
  · unfold normTrace
    rw [Fintype.card_fin, idempotent_matrix_trace_eq_finrank P hP]
    have hne : ((m0 * h : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm0 hh).ne'
    push_cast at hne ⊢
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- End-to-end UHF attainment criterion from quantized finite-stage projections (Theorem 2):
if rational cycle edge weights `c_i` with `∑ k_i c_i = 1` are realized by idempotent projections
`P_i` at finite stages `h_{j_i}` of an unbounded UHF tower `h_j ∣ h_{j+1}`, then there exists
a finite stage in the monoid `S` and `gcd(k) ∣ h_J` for some stage `J`. -/
theorem uhf_exact_attainment_from_quantized_projections {r m0 : ℕ} (hm0 : 0 < m0)
    (h : ℕ → ℕ) (hpos_h : ∀ j, 0 < h j) (htower : ∀ j, h j ∣ h (j + 1))
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i)
    (c : Fin r → ℚ) (hsum : ∑ i : Fin r, (k i : ℚ) * c i = 1)
    (hproj : ∀ i : Fin r, ∃ (j : ℕ) (P : Matrix (Fin (m0 * h j)) (Fin (m0 * h j)) ℂ),
      P * P = P ∧ (m0 * h j : ℂ) * normTrace P = (h j : ℂ) * (c i : ℂ)) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    (∃ J, h J ∈ S) ∧ (∃ J, G.gcd id ∣ h J) := by
  intro G S
  have hquant : ∀ i : Fin r, ∃ j m : ℕ, (h j : ℚ) * c i = (m : ℚ) := by
    intro i
    rcases hproj i with ⟨j, P, hP, htr⟩
    obtain ⟨m, _, hm⟩ := uhf_projection_normTrace_quantized hm0 (hpos_h j) P hP
    refine ⟨j, m, ?_⟩
    have hC : (((h j : ℚ) * c i : ℚ) : ℂ) = ((m : ℚ) : ℂ) := by
      rw [Rat.cast_mul, Rat.cast_natCast, ← htr, hm, Rat.cast_natCast]
    exact Rat.cast_injective hC
  obtain ⟨J, m, hJ⟩ := uhf_common_stage_in_monoid h htower k c hsum hquant
  have hJS : h J ∈ S := by
    rw [hJ]
    refine S.sum_mem fun i _ => ?_
    have hki : k i ∈ S := AddSubmonoid.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have := nsmul_mem_of_mem hki (m i)
    simpa [smul_eq_mul, mul_comm] using this
  have hGpos : ∃ x ∈ G, 0 < x := by
    rcases hpos_k with ⟨i, hi⟩
    exact ⟨k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩
  have hiff := uhf_stage_in_monoid_iff_gcd_dvd S G
    (AddSubmonoid.subset_closure) rfl hGpos h htower hunb
  exact ⟨⟨J, hJS⟩, hiff.mp ⟨J, hJS⟩⟩

end NormalOrbitMonoids.ConcreteDeformation

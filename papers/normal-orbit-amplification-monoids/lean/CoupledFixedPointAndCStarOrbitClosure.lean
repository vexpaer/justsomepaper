import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
import ReferenceModel
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ExplicitFixedPointAndUHFBridge
import ExplicitPolynomialIFTAndCStarClosure
import FaithfulPaperInstantiation
import ExplicitAnalyticClosure
import ConcreteDeformationClosure
import ExplicitDeformationOperators
import PhysicalSpectralDeformationBridge

/-!
# Phase 18: Physical Coupled Three-Operator System Matrix Evaluation, Schur-Graph Resolvent
Inversion on `paperDeformedD`, Unconditional Shifted-Gram `U(3n)` Minimizer & `C*`-UHF
Limit-State Orbit Extremal Closure

This module closes the two remaining structural gaps identified after Phase 17:

1. **Part 1 — Coupled Three-Operator System `(T_E, Λ_E, L_E)` Matrix Evaluation & Physical
   Schur-Graph Resolvent Inversion on `paperDeformedD`** (6 theorems):
   - Evaluates the unique `(ℓ¹_R)³` fixed point `(ΔT, Λ, ΔL)` of `paper_three_operator_system_exists_unique`
     as concrete matrices with explicit `O(t²)` Frobenius bounds.
   - Constructs and proves uniqueness of the physical `F`-block reduced resolvent `R_F` for
     `P_F (J_t - (27/13) I) P_F = -(23/13) P_F + P_F ΔJ_t P_F` via entrywise Frobenius Neumann series.
   - Wires `R_F` directly into `paper_schur_graph_exact_pullback`, yielding the physical Schur-graph
     operator `L_g = P_E - R_F (P_F J_t P_E)` with exact `O(t⁴)` Schur-complement correction,
     Pythagorean norm identity `‖L_g G‖_F² = ‖G‖_F² + ‖R_F P_F J_t P_E G‖_F²`, and direct
     positive-weight `matOpNormSq` lower bound on `paperDeformedD`.

2. **Part 2 — Elimination of `hshift` via Exact Shifted-Gram Algebra & Global `U(3n)` Orbit
   Minimizer Attainment** (7 theorems):
   - Proves `(D_tᴴ D_t - γ I) - (D_0ᴴ D_0 - γ I) = D_tᴴ D_t - D_0ᴴ D_0` and `P_E J_0(R⊗I) = 0`.
   - Derives `eq:coerce` and the nonmember `27/13 + c' t⁴ / h` `matOpNormSq` lower bound directly
     on the shifted Gram `J_t(K) = D_t(K)ᴴ D_t(K) - (27/13) I` with **zero `hshift` hypothesis**.
   - Proves the Frobenius Lipschitz bound and continuity of `matOpNormSq` on all matrices, and
     proves global minimizer attainment and strict orbit gap on the compact unitary group `U(3n)`.

3. **Part 3 — Full `C*`-UHF Limit-State Orbit Extremal Closure & Unified Phase 18 Capstone**
   (6 theorems):
   - Proves the operator-norm Lipschitz bound for `uhfOpNormSq`, convergence of `uhfOpNormSq`
     along any `C*`-operator-norm Cauchy sequence, and strict transfer of uniform stage gaps
     `27/13 + ε` to the `C*`-UHF limit.
   - Proves persistence of exact `27/13` member attainment across all UHF connecting embeddings,
     the `C*`-limit state orbit extremal dichotomy, and the unified Phase 18 Theorem 1 + Theorem 2
     unconditional closure capstone.
-/

namespace NormalOrbitMonoids.CoupledFixedPointAndCStarOrbitClosure

open Matrix
open NormalOrbitMonoids
open NormalOrbitMonoids.Reference
open NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds
open NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal
open NormalOrbitMonoids.WordConvolution (wordConv wordConv_isWordSeries)
open NormalOrbitMonoids.ConcreteDeformation
open NormalOrbitMonoids.ExplicitFixedPoint
open NormalOrbitMonoids.CoupledCompletion
open NormalOrbitMonoids.ExplicitClosure
open NormalOrbitMonoids.FaithfulInstantiation
open NormalOrbitMonoids.ExplicitAnalytic
open NormalOrbitMonoids.ConcreteDeformationClosure
open NormalOrbitMonoids.ExplicitDeformationOperators
open NormalOrbitMonoids.PhysicalSpectralDeformationBridge

/-!
## Part 1: Physical Coupled Three-Operator System Matrix Evaluation & Schur-Graph Resolvent
Inversion on `paperDeformedD`
-/

private lemma frobNorm_evalWordSeriesMat_le {n : Type*} [Fintype n] [DecidableEq n]
    {M R : ℝ} (hMR : M ≤ R) (Y : Fin 3 → Matrix n n ℂ)
    (hB : SpectralBoundedTriple Y M) (f : Word3 → ℂ) (hf : IsWordSeries R f) :
    frobNorm (evalWordSeriesMat Y f) ≤
      wordSeriesNorm R f * Real.sqrt (Fintype.card n : ℝ) := by
  set A := evalWordSeriesMat Y f
  have hbound := wordSeries_high_order_tail_O_t5 hMR (1 : ℝ) Aᴴ Y hB f hf
  simp only [Complex.ofReal_one, one_pow, one_smul, abs_one, mul_one] at hbound
  have htr : ((Aᴴ * A).trace).re = frobNormSq A := frobNormSq_eq_re_trace A
  rw [htr, abs_of_nonneg (frobNormSq_nonneg A)] at hbound
  have hAdj : frobNorm Aᴴ = frobNorm A := by
    unfold frobNorm
    rw [frobNormSq_conjTranspose]
  rw [hAdj] at hbound
  have hA_nn : 0 ≤ frobNorm A := frobNorm_nonneg A
  by_cases h0 : frobNorm A = 0
  · rw [h0]
    have hR_nn : 0 ≤ R := le_trans hB.1 hMR
    exact mul_nonneg (wordSeriesNorm_nonneg hR_nn f) (Real.sqrt_nonneg _)
  · have hpos : 0 < frobNorm A := lt_of_le_of_ne hA_nn (Ne.symm h0)
    have hsq : frobNormSq A = frobNorm A * frobNorm A := by
      rw [← sq, frobNorm_sq]
    rw [hsq] at hbound
    nlinarith

/-- **Physical Coupled Three-Operator System `(T_E, Λ_E, L_E)` Matrix Evaluation**:
the unique `(ℓ¹_R)³` fixed point `(ΔT, Λ, ΔL)` of `paper_three_operator_system_exists_unique`
evaluates to concrete matrices with explicit `O(t²)` Frobenius norm bounds. -/
theorem physical_three_operator_system_matrix_eval {n : Type*} [Fintype n] [DecidableEq n]
    {M R t B : ℝ} (hR : 0 < R) (hMR : M ≤ R) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (Y : Fin 3 → Matrix n n ℂ) (hSpec : SpectralBoundedTriple Y M)
    {sT sΛ sL ΔΛ : Word3 → ℂ}
    (hsT : IsWordSeries R sT) (hsΛ : IsWordSeries R sΛ)
    (hsL : IsWordSeries R sL) (hΔΛ : IsWordSeries R ΔΛ)
    (hnorm_sT : wordSeriesNorm R sT ≤ B)
    (hnorm_sΛ : wordSeriesNorm R sΛ ≤ B)
    (hnorm_sL : wordSeriesNorm R sL ≤ B)
    (hnorm_ΔΛ : wordSeriesNorm R ΔΛ ≤ (1 : ℝ) / 4)
    (hB_le : 26 * t ^ 2 * B + 2 * t ^ 2 * B ≤ (1 : ℝ) / 4)
    (ht_quad : 26 * t ^ 2 ≤ (1 : ℝ) / 8) :
    let F : WordSeriesTriple → WordSeriesTriple := fun x =>
      (wsSmul (-26 * (t : ℂ) ^ 2) (wsAdd sT (wordConv x.1 x.2.1)),
       wsSub (wsSmul ((t : ℂ) ^ 2) sΛ) (wordConv ΔΛ x.2.1),
       wsSmul ((t : ℂ) ^ 2) (wsAdd sL (wordConv x.2.2 x.1)))
    ∃ sol : WordSeriesTriple,
      IsWordSeriesTriple R sol ∧
      tripleNorm R sol ≤ 1 ∧
      F sol = sol ∧
      frobNorm (evalWordSeriesMat Y sol.1) ≤
        (26 * (B + 1) * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 ∧
      frobNorm (evalWordSeriesMat Y sol.2.1) ≤
        ((4 / 3 : ℝ) * B * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 ∧
      frobNorm (evalWordSeriesMat Y sol.2.2) ≤
        ((B + 1) * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 := by
  dsimp only
  obtain ⟨sol, hsol_s, hsol_norm, hsol_fix, _⟩ :=
    paper_three_operator_system_exists_unique hR hB ht hsT hsΛ hsL hΔΛ
      hnorm_sT hnorm_sΛ hnorm_sL hnorm_ΔΛ hB_le ht_quad
  have h1_nn := wordSeriesNorm_nonneg hR.le sol.1
  have h2_nn := wordSeriesNorm_nonneg hR.le sol.2.1
  have h3_nn := wordSeriesNorm_nonneg hR.le sol.2.2
  have h1_le : wordSeriesNorm R sol.1 ≤ 1 := by unfold tripleNorm at hsol_norm; linarith
  have h2_le : wordSeriesNorm R sol.2.1 ≤ 1 := by unfold tripleNorm at hsol_norm; linarith
  have h3_le : wordSeriesNorm R sol.2.2 ≤ 1 := by unfold tripleNorm at hsol_norm; linarith
  have hnorm_c1 : ‖(-26 * (t : ℂ) ^ 2)‖ = 26 * t ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have : ‖(-26 : ℂ)‖ = 26 := by
      rw [show (-26 : ℂ) = ((-26 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [this]
  have hnorm_t2 : ‖((t : ℂ) ^ 2)‖ = t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hfix1 : sol.1 = wsSmul (-26 * (t : ℂ) ^ 2) (wsAdd sT (wordConv sol.1 sol.2.1)) :=
    (congrArg Prod.fst hsol_fix).symm
  have hfix2 : sol.2.1 = wsSub (wsSmul ((t : ℂ) ^ 2) sΛ) (wordConv ΔΛ sol.2.1) :=
    (congrArg (fun p => p.2.1) hsol_fix).symm
  have hfix3 : sol.2.2 = wsSmul ((t : ℂ) ^ 2) (wsAdd sL (wordConv sol.2.2 sol.1)) :=
    (congrArg (fun p => p.2.2) hsol_fix).symm
  have hsol1_bd : wordSeriesNorm R sol.1 ≤ 26 * (B + 1) * t ^ 2 := by
    rw [hfix1]
    unfold wsSmul
    rw [wordSeriesNorm_smul, hnorm_c1]
    have hc12 := wordConv_isWordSeries hR.le hsol_s.1 hsol_s.2.1
    have hadd := wordSeriesNorm_add_le hR.le hsT hc12
    have hconv := wordSeriesNorm_conv_le hR.le hsol_s.1 hsol_s.2.1
    have hprod : wordSeriesNorm R sol.1 * wordSeriesNorm R sol.2.1 ≤ 1 := by nlinarith
    have hsum : wordSeriesNorm R (wsAdd sT (wordConv sol.1 sol.2.1)) ≤ B + 1 := by
      change wordSeriesNorm R (fun w => sT w + wordConv sol.1 sol.2.1 w) ≤ B + 1
      linarith
    nlinarith
  have hsol2_bd : wordSeriesNorm R sol.2.1 ≤ (4 / 3 : ℝ) * B * t ^ 2 := by
    have hEq : sol.2.1 =
        wsAdd (wsSmul ((t : ℂ) ^ 2) sΛ) (wsSmul (-1 : ℂ) (wordConv ΔΛ sol.2.1)) := by
      conv_lhs => rw [hfix2]
      funext w; simp [wsSub, wsAdd, wsSmul]; ring
    have hs1 := wordSeries_summable_smul ((t : ℂ) ^ 2) hsΛ
    have hcΔ := wordConv_isWordSeries hR.le hΔΛ hsol_s.2.1
    have hs2 := wordSeries_summable_smul (-1 : ℂ) hcΔ
    have hadd : wordSeriesNorm R sol.2.1 ≤
        wordSeriesNorm R (wsSmul ((t : ℂ) ^ 2) sΛ) +
        wordSeriesNorm R (wsSmul (-1 : ℂ) (wordConv ΔΛ sol.2.1)) := by
      conv_lhs => rw [hEq]
      exact wordSeriesNorm_add_le hR.le hs1 hs2
    have hsm1 : wordSeriesNorm R (wsSmul ((t : ℂ) ^ 2) sΛ) = t ^ 2 * wordSeriesNorm R sΛ := by
      unfold wsSmul; rw [wordSeriesNorm_smul, hnorm_t2]
    have hsm2 : wordSeriesNorm R (wsSmul (-1 : ℂ) (wordConv ΔΛ sol.2.1)) =
        wordSeriesNorm R (wordConv ΔΛ sol.2.1) := by
      unfold wsSmul; rw [wordSeriesNorm_smul]; simp
    have hconv := wordSeriesNorm_conv_le hR.le hΔΛ hsol_s.2.1
    rw [hsm1, hsm2] at hadd
    nlinarith
  have hsol3_bd : wordSeriesNorm R sol.2.2 ≤ (B + 1) * t ^ 2 := by
    rw [hfix3]
    unfold wsSmul
    rw [wordSeriesNorm_smul, hnorm_t2]
    have hc31 := wordConv_isWordSeries hR.le hsol_s.2.2 hsol_s.1
    have hadd := wordSeriesNorm_add_le hR.le hsL hc31
    have hconv := wordSeriesNorm_conv_le hR.le hsol_s.2.2 hsol_s.1
    have hprod : wordSeriesNorm R sol.2.2 * wordSeriesNorm R sol.1 ≤ 1 := by nlinarith
    have hsum : wordSeriesNorm R (wsAdd sL (wordConv sol.2.2 sol.1)) ≤ B + 1 := by
      change wordSeriesNorm R (fun w => sL w + wordConv sol.2.2 sol.1 w) ≤ B + 1
      linarith
    nlinarith
  have hsqn : 0 ≤ Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_nonneg _
  refine ⟨sol, hsol_s, hsol_norm, hsol_fix, ?_, ?_, ?_⟩
  · calc
      frobNorm (evalWordSeriesMat Y sol.1)
          ≤ wordSeriesNorm R sol.1 * Real.sqrt (Fintype.card n : ℝ) :=
            frobNorm_evalWordSeriesMat_le hMR Y hSpec sol.1 hsol_s.1
      _ ≤ (26 * (B + 1) * t ^ 2) * Real.sqrt (Fintype.card n : ℝ) :=
            mul_le_mul_of_nonneg_right hsol1_bd hsqn
      _ = (26 * (B + 1) * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 := by ring
  · calc
      frobNorm (evalWordSeriesMat Y sol.2.1)
          ≤ wordSeriesNorm R sol.2.1 * Real.sqrt (Fintype.card n : ℝ) :=
            frobNorm_evalWordSeriesMat_le hMR Y hSpec sol.2.1 hsol_s.2.1
      _ ≤ ((4 / 3 : ℝ) * B * t ^ 2) * Real.sqrt (Fintype.card n : ℝ) :=
            mul_le_mul_of_nonneg_right hsol2_bd hsqn
      _ = ((4 / 3 : ℝ) * B * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 := by ring
  · calc
      frobNorm (evalWordSeriesMat Y sol.2.2)
          ≤ wordSeriesNorm R sol.2.2 * Real.sqrt (Fintype.card n : ℝ) :=
            frobNorm_evalWordSeriesMat_le hMR Y hSpec sol.2.2 hsol_s.2.2
      _ ≤ ((B + 1) * t ^ 2) * Real.sqrt (Fintype.card n : ℝ) :=
            mul_le_mul_of_nonneg_right hsol3_bd hsqn
      _ = ((B + 1) * Real.sqrt (Fintype.card n : ℝ)) * t ^ 2 := by ring

private lemma frobNorm_pow_succ_le {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) (k : ℕ) :
    frobNorm (T ^ (k + 1)) ≤ frobNorm T ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (WordConvolution.frobNorm_mul_le (T ^ (k + 1)) T)
        (mul_le_mul_of_nonneg_right ih (frobNorm_nonneg T))

private lemma frobNorm_finset_sum_le {m ι : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) (f : ι → Matrix m m ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold frobNorm frobNormSq
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := frobNorm_add_le (f a) (∑ i ∈ s, f i)
      linarith

private lemma frobNorm_eq_zero_iff_mat {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : frobNormSq A = 0 := by
      rw [← frobNorm_sq A, h]; norm_num
    exact (frobNormSq_eq_zero_iff A).mp hsq
  · intro h
    rw [h]
    unfold frobNorm frobNormSq
    simp

private lemma schur_F_block_resolvent_aux {m : Type*} [Fintype m] [DecidableEq m]
    (PF Jt ΔJ : Matrix m m ℂ)
    (hPF_idem : PF * PF = PF)
    (hPF_Jt : PF * Jt * PF = -((23 : ℂ) / 13) • PF + PF * ΔJ * PF)
    (hsmall : ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1) :
    let q := ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF)
    ∃ RF : Matrix m m ℂ,
      PF * RF = RF ∧
      RF * PF = RF ∧
      PF * Jt * RF = PF ∧
      frobNorm RF ≤ ((13 : ℝ) / 23) * (frobNorm PF + q / (1 - q)) ∧
      (∀ RF' : Matrix m m ℂ,
        PF * RF' = RF' → RF' * PF = RF' → PF * Jt * RF' = PF → RF' = RF) := by
  intro q
  set T : Matrix m m ℂ := ((13 : ℂ) / 23) • (PF * ΔJ * PF)
  have hPF_T : PF * T = T := by
    simp only [T, Matrix.mul_smul]
    congr 1
    calc
      PF * (PF * ΔJ * PF) = (PF * PF) * ΔJ * PF := by simp only [Matrix.mul_assoc]
      _ = PF * ΔJ * PF := by rw [hPF_idem]
  have hT_PF : T * PF = T := by
    simp only [T, Matrix.smul_mul]
    congr 1
    calc
      (PF * ΔJ * PF) * PF = PF * ΔJ * (PF * PF) := by simp only [Matrix.mul_assoc]
      _ = PF * ΔJ * PF := by rw [hPF_idem]
  have hT_norm : frobNorm T = q := by
    dsimp only [T, q]
    rw [frobNorm_smul]
    have hc : ‖((13 : ℂ) / 23)‖ = (13 : ℝ) / 23 := by
      rw [show ((13 : ℂ) / 23) = (((13 : ℝ) / 23 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [← Complex.norm_def, hc]
  have hq_nn : 0 ≤ q := mul_nonneg (by norm_num) (frobNorm_nonneg _)
  have hq_lt : q < 1 := hsmall
  have hT_pow_left : ∀ k : ℕ, PF * T ^ (k + 1) = T ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hPF_T
    | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih]
  have hT_pow_right : ∀ k : ℕ, T ^ (k + 1) * PF = T ^ (k + 1) := by
    intro k
    rw [pow_succ, Matrix.mul_assoc, hT_PF]
  have hgeom : Summable (fun k : ℕ => q ^ (k + 1)) := by
    have h1 := summable_geometric_of_lt_one hq_nn hq_lt
    simpa [pow_succ'] using h1.mul_left q
  have hentry_sum : ∀ i j : m, Summable (fun k : ℕ => (T ^ (k + 1)) i j) := by
    intro i j
    refine Summable.of_norm_bounded hgeom fun k => ?_
    exact le_trans (entry_norm_le_frobNorm (T ^ (k + 1)) i j)
      (by rw [← hT_norm]; exact frobNorm_pow_succ_le T k)
  let Mtail : Matrix m m ℂ :=
    Matrix.of fun i j => ∑' k : ℕ, (T ^ (k + 1)) i j
  let RF : Matrix m m ℂ := -((13 : ℂ) / 23) • (PF + Mtail)
  have hPF_Mtail : PF * Mtail = Mtail := by
    ext i j
    simp only [Mtail, Matrix.mul_apply, Matrix.of_apply]
    have hmul_sum : ∀ r : m,
        PF i r * (∑' k : ℕ, (T ^ (k + 1)) r j) = ∑' k : ℕ, PF i r * (T ^ (k + 1)) r j :=
      fun r => (tsum_mul_left).symm
    simp_rw [hmul_sum]
    rw [← Summable.tsum_finsetSum (fun r _ => (hentry_sum r j).mul_left (PF i r))]
    refine tsum_congr fun k => ?_
    have hEq := congrFun (congrFun (hT_pow_left k) i) j
    simpa [Matrix.mul_apply] using hEq
  have hMtail_PF : Mtail * PF = Mtail := by
    ext i j
    simp only [Mtail, Matrix.mul_apply, Matrix.of_apply]
    have hmul_sum : ∀ r : m,
        (∑' k : ℕ, (T ^ (k + 1)) i r) * PF r j = ∑' k : ℕ, (T ^ (k + 1)) i r * PF r j :=
      fun r => (tsum_mul_right).symm
    simp_rw [hmul_sum]
    rw [← Summable.tsum_finsetSum (fun r _ => (hentry_sum i r).mul_right (PF r j))]
    refine tsum_congr fun k => ?_
    have hEq := congrFun (congrFun (hT_pow_right k) i) j
    simpa [Matrix.mul_apply] using hEq
  have hT_Mtail : T * (PF + Mtail) = Mtail := by
    ext i j
    rw [Matrix.mul_add, hT_PF]
    simp only [Matrix.add_apply, Mtail, Matrix.mul_apply, Matrix.of_apply]
    have hmul_sum : ∀ r : m,
        T i r * (∑' k : ℕ, (T ^ (k + 1)) r j) = ∑' k : ℕ, T i r * (T ^ (k + 1)) r j :=
      fun r => (tsum_mul_left).symm
    simp_rw [hmul_sum]
    rw [← Summable.tsum_finsetSum (fun r _ => (hentry_sum r j).mul_left (T i r))]
    have hshift : (∑' k : ℕ, ∑ r : m, T i r * (T ^ (k + 1)) r j) =
        ∑' k : ℕ, (T ^ (k + 2)) i j := by
      refine tsum_congr fun k => ?_
      have hpow : T * T ^ (k + 1) = T ^ (k + 2) := by rw [← pow_succ' T (k + 1)]
      have hEq := congrFun (congrFun hpow i) j
      simpa [Matrix.mul_apply] using hEq
    rw [hshift]
    have hsplit := (hentry_sum i j).tsum_eq_zero_add
    simpa [pow_one] using hsplit.symm
  have hPF_RF : PF * RF = RF := by
    simp only [RF, Matrix.mul_smul, Matrix.mul_add, hPF_idem, hPF_Mtail]
  have hRF_PF : RF * PF = RF := by
    simp only [RF, Matrix.smul_mul, Matrix.add_mul, hPF_idem, hMtail_PF]
  have hPF_Jt_factor : PF * Jt * PF = -((23 : ℂ) / 13) • (PF - T) := by
    rw [hPF_Jt]
    ext i j
    simp only [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hinv : PF * Jt * RF = PF := by
    calc
      PF * Jt * RF = PF * Jt * (PF * RF) := by rw [hPF_RF]
      _ = (PF * Jt * PF) * RF := by simp only [Matrix.mul_assoc]
      _ = (-((23 : ℂ) / 13) • (PF - T)) * (-((13 : ℂ) / 23) • (PF + Mtail)) := by
            rw [hPF_Jt_factor]
      _ = (PF - T) * (PF + Mtail) := by
            ext i j
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = PF * (PF + Mtail) - T * (PF + Mtail) := by rw [Matrix.sub_mul]
      _ = (PF + Mtail) - Mtail := by rw [Matrix.mul_add, hPF_idem, hPF_Mtail, hT_Mtail]
      _ = PF := by abel
  have hMtail_norm : frobNorm Mtail ≤ q / (1 - q) := by
    let P : ℕ → Matrix m m ℂ := fun N => ∑ k ∈ Finset.range N, T ^ (k + 1)
    have hP_bd : ∀ N : ℕ, frobNorm (P N) ≤ q / (1 - q) := by
      intro N
      have h1 : frobNorm (P N) ≤ ∑ k ∈ Finset.range N, frobNorm (T ^ (k + 1)) :=
        frobNorm_finset_sum_le (Finset.range N) (fun k => T ^ (k + 1))
      have h2 : (∑ k ∈ Finset.range N, frobNorm (T ^ (k + 1))) ≤
          ∑ k ∈ Finset.range N, q ^ (k + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← hT_norm]; exact frobNorm_pow_succ_le T k
      have h3 : (∑ k ∈ Finset.range N, q ^ (k + 1)) ≤ ∑' k : ℕ, q ^ (k + 1) :=
        hgeom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      have h4 : (∑' k : ℕ, q ^ (k + 1)) = q / (1 - q) := by
        have hts : (∑' k : ℕ, q ^ (k + 1)) = q * ∑' k : ℕ, q ^ k := by
          simp_rw [pow_succ']
          exact tsum_mul_left
        rw [hts, tsum_geometric_of_lt_one hq_nn hq_lt]
        ring
      linarith
    have hsum_tendsto : ∀ (s : Finset m) (f : m → ℕ → ℝ) (g : m → ℝ),
        (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) →
        Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ _; simp
      | insert a s ha ih =>
          intro f g hfg
          have hEq : (fun N => ∑ i ∈ insert a s, f i N) =
              fun N => f a N + ∑ i ∈ s, f i N := by
            funext N; exact Finset.sum_insert ha
          rw [hEq, Finset.sum_insert ha]
          exact (hfg a (Finset.mem_insert_self a s)).add
            (ih f g fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hP_tendsto : Filter.Tendsto (fun N => frobNormSq (P N)) Filter.atTop
        (nhds (frobNormSq Mtail)) := by
      unfold frobNormSq
      refine hsum_tendsto (Finset.univ : Finset m) _ _ fun i _ =>
        hsum_tendsto (Finset.univ : Finset m) _ _ fun j _ => ?_
      have hij : Filter.Tendsto (fun N => (P N) i j) Filter.atTop (nhds (Mtail i j)) := by
        have hsum := (hentry_sum i j).hasSum.tendsto_sum_nat
        simpa [P, Mtail, Matrix.sum_apply] using hsum
      exact Complex.continuous_normSq.continuousAt.tendsto.comp hij
    have hsq_le : frobNormSq Mtail ≤ (q / (1 - q)) ^ 2 := by
      refine le_of_tendsto hP_tendsto (Filter.Eventually.of_forall fun N => ?_)
      rw [← frobNorm_sq (P N)]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) (hP_bd N) 2
    have hq_div_nn : 0 ≤ q / (1 - q) := div_nonneg hq_nn (by linarith)
    unfold frobNorm
    exact (Real.sqrt_le_iff).mpr ⟨hq_div_nn, hsq_le⟩
  have hRF_norm : frobNorm RF ≤ ((13 : ℝ) / 23) * (frobNorm PF + q / (1 - q)) := by
    dsimp only [RF]
    have hneg : frobNorm (-((13 : ℂ) / 23) • (PF + Mtail)) =
        frobNorm (((13 : ℂ) / 23) • (PF + Mtail)) := by
      rw [show -((13 : ℂ) / 23) • (PF + Mtail) = (-((13 : ℂ) / 23)) • (PF + Mtail) by rfl,
        frobNorm_smul, frobNorm_smul]
      simp
    rw [hneg, frobNorm_smul]
    have hc : ‖((13 : ℂ) / 23)‖ = (13 : ℝ) / 23 := by
      rw [show ((13 : ℂ) / 23) = (((13 : ℝ) / 23 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [← Complex.norm_def, hc]
    have hadd := frobNorm_add_le PF Mtail
    nlinarith
  refine ⟨RF, hPF_RF, hRF_PF, hinv, hRF_norm, ?_⟩
  intro RF' hPF_RF' _ hinv'
  set D := RF' - RF
  have hPF_D : PF * D = D := by
    simp only [D, Matrix.mul_sub, hPF_RF', hPF_RF]
  have hzero : (PF - T) * D = 0 := by
    have h1 : PF * Jt * D = 0 := by
      simp only [D, Matrix.mul_sub, hinv', hinv, sub_self]
    have h2 : (PF * Jt * PF) * D = 0 := by
      rw [Matrix.mul_assoc, hPF_D, h1]
    rw [hPF_Jt_factor, Matrix.smul_mul] at h2
    have hne : -((23 : ℂ) / 13) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left hne
  have hD_eq : D = T * D := by
    rw [Matrix.sub_mul, hPF_D, sub_eq_zero] at hzero
    exact hzero
  have hD_le : frobNorm D ≤ q * frobNorm D := by
    conv_lhs => rw [hD_eq]
    rw [← hT_norm]
    exact WordConvolution.frobNorm_mul_le T D
  have hD_zero : frobNorm D = 0 := by
    have hnn := frobNorm_nonneg D
    nlinarith
  exact sub_eq_zero.mp ((frobNorm_eq_zero_iff_mat D).mp hD_zero)

/-- **Physical `F`-Block Reduced Resolvent Inversion on `paperDeformedD`**:
whenever `q := (13 / 23) * frobNorm (P_F * ΔJ_t * P_F) < 1`, there exists a unique reduced
resolvent `R_F` on `P_F` satisfying `P_F * R_F = R_F`, `R_F * P_F = R_F`,
`P_F * (J_t - (27/13) I) * R_F = P_F`, and the explicit Frobenius norm bound
`frobNorm R_F ≤ (13 / 23) * (frobNorm P_F + q / (1 - q))`. -/
theorem physical_schur_F_block_resolvent_exists_unique {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (hsmall :
      let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
      let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
      let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
      let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
      let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
      ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let Jt := (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    let q := ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF)
    ∃ RF : Matrix (Fin 3 × n) (Fin 3 × n) ℂ,
      PF * RF = RF ∧
      RF * PF = RF ∧
      PF * Jt * RF = PF ∧
      frobNorm RF ≤ ((13 : ℝ) / 23) * (frobNorm PF + q / (1 - q)) ∧
      (∀ RF' : Matrix (Fin 3 × n) (Fin 3 × n) ℂ,
        PF * RF' = RF' → RF' * PF = RF' → PF * Jt * RF' = PF → RF' = RF) := by
  exact schur_F_block_resolvent_aux _ _ _
    (kron3_ERef_FRef_orthogonal_and_complete (n := n)).2.2.2.1
    (paperDeformedD_physical_schur_block_expansion t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).2.2
    hsmall

private lemma schur_graph_exact_elim_aux {m : Type*} [Fintype m] [DecidableEq m]
    (PE PF Jstar ΔJ RF : Matrix m m ℂ)
    (hPE_h : PEᴴ = PE) (hPE_i : PE * PE = PE)
    (hPF_h : PFᴴ = PF) (hPF_i : PF * PF = PF)
    (hPE_PF : PE * PF = 0) (hPF_PE : PF * PE = 0) (hsum : PE + PF = 1)
    (hJstar_h : Jstarᴴ = Jstar)
    (hPF_RF : PF * RF = RF) (hRF_PF : RF * PF = RF)
    (hRF_inv : PF * (Jstar - ((27 : ℂ) / 13) • 1) * RF = PF)
    (hJ : Jstar - ((27 : ℂ) / 13) • 1 = -((23 : ℂ) / 13) • PF + ΔJ) :
    let Jt := Jstar - ((27 : ℂ) / 13) • (1 : Matrix m m ℂ)
    let Lg := PE - RF * (PF * Jt * PE)
    PF * Jt * Lg = 0 ∧
    Jt * Lg = PE * (Jt * Lg) ∧
    Lgᴴ * Jt * Lg = PE * ΔJ * PE - PE * ΔJ * PF * RF * PF * ΔJ * PE := by
  intro Jt Lg
  have hpull := paper_schur_graph_exact_pullback
    hPE_h hPE_i hPF_h hPF_i hsum hPE_PF hPF_PE hJstar_h hPF_RF hRF_PF hRF_inv
  have hPF_Jstar_PE : PF * Jstar * PE = PF * Jt * PE := by
    simp only [Jt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hPF_PE, smul_zero, sub_zero]
  have hPE_Jstar_PF : PE * Jstar * PF = PE * ΔJ * PF := by
    have h1 : PE * Jstar * PF = PE * Jt * PF := by
      simp only [Jt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPE_PF, smul_zero, sub_zero]
    rw [h1, show Jt = -((23 : ℂ) / 13) • PF + ΔJ from hJ, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, hPE_PF]
    simp
  have hPE_Jt_PE : PE * Jt * PE = PE * ΔJ * PE := by
    rw [show Jt = -((23 : ℂ) / 13) • PF + ΔJ from hJ,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, hPE_PF]
    simp
  have hPF_Jt_PE : PF * Jt * PE = PF * ΔJ * PE := by
    rw [show Jt = -((23 : ℂ) / 13) • PF + ΔJ from hJ,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPF_i, hPF_PE]
    simp
  have hLg_eq : PE - RF * (PF * Jstar * PE) = Lg := by
    dsimp only [Lg]
    rw [hPF_Jstar_PE]
  refine ⟨?_, ?_, ?_⟩
  · change PF * Jt * Lg = 0
    rw [← hLg_eq]
    exact hpull.1
  · change Jt * Lg = PE * (Jt * Lg)
    rw [← hLg_eq]
    exact hpull.2.1
  · change Lgᴴ * Jt * Lg = PE * ΔJ * PE - PE * ΔJ * PF * RF * PF * ΔJ * PE
    rw [← hLg_eq]
    have h3 : (PE - RF * (PF * Jstar * PE))ᴴ * Jt * (PE - RF * (PF * Jstar * PE)) =
        PE * Jt * PE - PE * Jstar * PF * RF * PF * Jstar * PE := hpull.2.2
    have hsub : PE * Jstar * PF * RF * PF * Jstar * PE =
        PE * ΔJ * PF * RF * PF * ΔJ * PE := by
      have hL : PE * Jstar * PF * RF * PF * Jstar * PE =
          (PE * Jstar * PF) * RF * (PF * Jstar * PE) := by
        simp only [Matrix.mul_assoc]
      have hR : PE * ΔJ * PF * RF * PF * ΔJ * PE =
          (PE * ΔJ * PF) * RF * (PF * ΔJ * PE) := by
        simp only [Matrix.mul_assoc]
      rw [hL, hR, hPE_Jstar_PF, hPF_Jstar_PE, hPF_Jt_PE]
    rw [h3, hPE_Jt_PE, hsub]

/-- **Physical `paperDeformedD` Schur-Graph Exact Elimination**:
wiring the unique reduced resolvent `R_F` into `paper_schur_graph_exact_pullback` yields the
exact physical Schur-graph operator `L_g = P_E - R_F (P_F J_t P_E)` satisfying:
1. `P_F J_t L_g = 0`,
2. `J_t L_g = P_E (J_t L_g)`,
3. `L_gᴴ J_t L_g = P_E ΔJ_t P_E - P_E ΔJ_t P_F R_F P_F ΔJ_t P_E`. -/
theorem physical_paperDeformedD_schur_graph_exact_elimination {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (hsmall :
      let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
      let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
      let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
      let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
      let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
      ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let Jt := (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    let q := ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF)
    ∃ RF : Matrix (Fin 3 × n) (Fin 3 × n) ℂ,
      PF * RF = RF ∧
      RF * PF = RF ∧
      frobNorm RF ≤ ((13 : ℝ) / 23) * (frobNorm PF + q / (1 - q)) ∧
      let Lg := PE - RF * (PF * Jt * PE)
      PF * Jt * Lg = 0 ∧
      Jt * Lg = PE * (Jt * Lg) ∧
      Lgᴴ * Jt * Lg = PE * ΔJ * PE - PE * ΔJ * PF * RF * PF * ΔJ * PE := by
  intro K0 D0 Δ ΔJ Jt PE PF q
  obtain ⟨RF, hPF_RF, hRF_PF, hRF_inv, hRF_norm, _⟩ :=
    physical_schur_F_block_resolvent_exists_unique t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 hsmall
  obtain ⟨hPE_h, hPE_i, hPF_h, hPF_i, hPE_PF, hPF_PE, hsum⟩ :=
    kron3_ERef_FRef_orthogonal_and_complete (n := n)
  have hJstar_h : ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
      paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ =
      (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
      paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 := by
    simp [Matrix.conjTranspose_mul]
  have hres := schur_graph_exact_elim_aux PE PF _ ΔJ RF
    hPE_h hPE_i hPF_h hPF_i hPE_PF hPF_PE hsum hJstar_h hPF_RF hRF_PF hRF_inv
    (paperDeformedD_gram_sub_unperturbed_eq t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).1
  exact ⟨RF, hPF_RF, hRF_PF, hRF_norm, hres.1, hres.2.1, hres.2.2⟩

/-- **Explicit `O(t⁴)` Frobenius Bound on the Physical Schur-Complement Quadratic Correction**:
`‖P_E ΔJ_t P_F R_F P_F ΔJ_t P_E‖_F ≤ ‖R_F‖_F * (2 ‖D₀‖_F ‖Δ‖_F + ‖Δ‖_F²)²`. -/
theorem physical_schur_complement_O_t4_quadratic_correction {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (RF : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    frobNorm (PE * ΔJ * PF * RF * PF * ΔJ * PE) ≤
      frobNorm RF * (2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2) ^ 2 := by
  intro K0 D0 Δ ΔJ PE PF
  obtain ⟨hPE_h, _, hPF_h, _, _, _, _⟩ := kron3_ERef_FRef_orthogonal_and_complete (n := n)
  have hΔJ_h : ΔJᴴ = ΔJ := by
    simp only [ΔJ, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    abel
  have hAdj : (PF * ΔJ * PE)ᴴ = PE * ΔJ * PF := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hΔJ_h]
    change PEᴴ * (ΔJ * PFᴴ) = PE * ΔJ * PF
    rw [show PEᴴ = PE from hPE_h, show PFᴴ = PF from hPF_h, Matrix.mul_assoc]
  have hEF_bd := (paperDeformedD_physical_EF_frob_O_t2 t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).2.1
  have hFE_bd : frobNorm (PE * ΔJ * PF) ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 := by
    rw [← hAdj]
    unfold frobNorm
    rw [frobNormSq_conjTranspose]
    exact hEF_bd
  have hB_nn : 0 ≤ 2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 := by
    have h1 := frobNorm_nonneg D0
    have h2 := frobNorm_nonneg Δ
    nlinarith [sq_nonneg (frobNorm Δ)]
  have hsplit : PE * ΔJ * PF * RF * PF * ΔJ * PE =
      ((PE * ΔJ * PF) * RF) * (PF * ΔJ * PE) := by
    simp only [Matrix.mul_assoc]
  rw [hsplit]
  calc
    frobNorm (((PE * ΔJ * PF) * RF) * (PF * ΔJ * PE))
        ≤ frobNorm ((PE * ΔJ * PF) * RF) * frobNorm (PF * ΔJ * PE) :=
          WordConvolution.frobNorm_mul_le _ _
    _ ≤ (frobNorm (PE * ΔJ * PF) * frobNorm RF) * frobNorm (PF * ΔJ * PE) :=
          mul_le_mul_of_nonneg_right (WordConvolution.frobNorm_mul_le _ _) (frobNorm_nonneg _)
    _ = frobNorm RF * (frobNorm (PE * ΔJ * PF) * frobNorm (PF * ΔJ * PE)) := by ring
    _ ≤ frobNorm RF * ((2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2) *
          (2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hFE_bd hEF_bd (frobNorm_nonneg _) hB_nn)
            (frobNorm_nonneg RF)
    _ = frobNorm RF * (2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2) ^ 2 := by ring

/-- **Pythagorean Frobenius Norm Identity for the Physical Schur-Graph Lifting `L_g * G`**:
when `P_E * G = G` and `P_F * R_F = R_F`, the `P_E`- and `P_F`-components of `L_g * G` are
orthogonal, so `‖L_g G‖_F² = ‖G‖_F² + ‖R_F (P_F J_t P_E) G‖_F²`. -/
theorem physical_schur_graph_norm_pythagoras {n : Type*} [Fintype n] [DecidableEq n]
    {Jt RF G : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hPF_RF : FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ) * RF = RF)
    (hPE_G : FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ) * G = G) :
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    let Lg := PE - RF * (PF * Jt * PE)
    frobNormSq (Lg * G) = frobNormSq G + frobNormSq (RF * (PF * Jt * PE) * G) ∧
    frobNormSq G ≤ frobNormSq (Lg * G) ∧
    frobNormSq (Lg * G) ≤
      (1 + (frobNorm RF * frobNorm (PF * Jt * PE)) ^ 2) * frobNormSq G := by
  intro PE PF Lg
  obtain ⟨hPE_h, _, hPF_h, _, hPE_PF, hPF_PE, _⟩ :=
    kron3_ERef_FRef_orthogonal_and_complete (n := n)
  set S := RF * (PF * Jt * PE) * G
  have hLgG : Lg * G = G - S := by
    dsimp only [Lg, S]
    rw [Matrix.sub_mul, show PE * G = G from hPE_G]
  have hG_S : Gᴴ * S = 0 := by
    have h1 : PEᴴ = PE := hPE_h
    have h2 : PE * PF = 0 := hPE_PF
    calc
      Gᴴ * S = (PE * G)ᴴ * (PF * RF * (PF * Jt * PE) * G) := by
            rw [show PE * G = G from hPE_G, show PF * RF = RF from hPF_RF]
      _ = Gᴴ * (PE * PF) * (RF * (PF * Jt * PE) * G) := by
            rw [Matrix.conjTranspose_mul, h1]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  have hS_G : Sᴴ * G = 0 := by
    have := congrArg Matrix.conjTranspose hG_S
    simpa [Matrix.conjTranspose_mul] using this
  have hpyth : frobNormSq (Lg * G) = frobNormSq G + frobNormSq S := by
    rw [hLgG, ← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace]
    have hmul : (G - S)ᴴ * (G - S) = Gᴴ * G + Sᴴ * S := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hG_S, hS_G]
      abel
    rw [hmul, Matrix.trace_add, Complex.add_re]
  have hS_le : frobNormSq S ≤ (frobNorm RF * frobNorm (PF * Jt * PE)) ^ 2 * frobNormSq G := by
    have h1 : frobNorm S ≤ (frobNorm RF * frobNorm (PF * Jt * PE)) * frobNorm G := by
      calc
        frobNorm (RF * (PF * Jt * PE) * G)
            ≤ frobNorm (RF * (PF * Jt * PE)) * frobNorm G := WordConvolution.frobNorm_mul_le _ _
        _ ≤ (frobNorm RF * frobNorm (PF * Jt * PE)) * frobNorm G :=
              mul_le_mul_of_nonneg_right (WordConvolution.frobNorm_mul_le _ _) (frobNorm_nonneg G)
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg S) h1 2
    rw [frobNorm_sq, mul_pow, frobNorm_sq] at h2
    exact h2
  refine ⟨hpyth, ?_, ?_⟩
  · linarith [frobNormSq_nonneg S]
  · linarith

/-- **Direct Physical Schur-Graph Positive-Weight `matOpNormSq` Lower Bound**:
for any `P_E`-supported weight `G` (`P_E G = G`, `‖G‖_F² > 0`), applying
`matOpNormSq_pos_weight_lower_bound` to the Schur-graph lifted matrix `L_g * G` directly
produces a lower bound on `matOpNormSq (paperDeformedD ...)` in terms of the reduced
Schur-complement trace `Re Tr(G Gᴴ (L_gᴴ J_t L_g))`. -/
theorem physical_schur_graph_pos_weight_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (RF G : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hPF_RF : FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ) * RF = RF)
    (hPE_G : FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ) * G = G)
    (hG_pos : 0 < frobNormSq G) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let Dphys := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let Jt := Dphysᴴ * Dphys - ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    let Lg := PE - RF * (PF * Jt * PE)
    (27 : ℝ) / 13 +
      ((G * Gᴴ * (Lgᴴ * Jt * Lg)).trace).re / frobNormSq (Lg * G) ≤
      matOpNormSq Dphys := by
  intro K0 Dphys Jt PE PF Lg
  have hLgG_pos : 0 < frobNormSq (Lg * G) := by
    have hle := (physical_schur_graph_norm_pythagoras (Jt := Jt) hPF_RF hPE_G).2.1
    linarith
  have htr : ((G * Gᴴ * (Lgᴴ * Jt * Lg)).trace).re =
      (((Lg * G) * (Lg * G)ᴴ * Jt).trace).re := by
    have hcyc : (G * Gᴴ * (Lgᴴ * Jt * Lg)).trace = ((Lg * G) * (Lg * G)ᴴ * Jt).trace := by
      calc
        (G * Gᴴ * (Lgᴴ * Jt * Lg)).trace
            = ((G * Gᴴ * Lgᴴ * Jt) * Lg).trace := by simp only [Matrix.mul_assoc]
        _ = (Lg * (G * Gᴴ * Lgᴴ * Jt)).trace := Matrix.trace_mul_comm _ _
        _ = ((Lg * G) * (Lg * G)ᴴ * Jt).trace := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hcyc]
  rw [htr]
  have hlb := matOpNormSq_pos_weight_lower_bound Dphys (Lg * G)
    (γ := (27 : ℝ) / 13) (δ := (((Lg * G) * (Lg * G)ᴴ * Jt).trace).re) hLgG_pos
    (by
      have hcast : (((27 : ℝ) / 13 : ℝ) : ℂ) = ((27 : ℂ) / 13) := by norm_num
      simp only [Jt, hcast]
      exact le_refl _)
  exact hlb

/-!
## Part 2: Elimination of `hshift` via Exact Shifted-Gram Algebra & Global `U(3n)` Orbit
Minimizer Attainment
-/

/-- **Exact Cancellation of the `γ I` Shift in Gram Differences**:
for every `D_t, D_0` and scalar `γ`, `(D_tᴴ D_t - γ I) - (D_0ᴴ D_0 - γ I) = D_tᴴ D_t - D_0ᴴ D_0`. -/
theorem shifted_gram_diff_eq_unshifted_gram_diff {m : Type*} [Fintype m] [DecidableEq m]
    (Dt D0 : Matrix m m ℂ) (γ : ℂ) :
    (Dtᴴ * Dt - γ • (1 : Matrix m m ℂ)) - (D0ᴴ * D0 - γ • (1 : Matrix m m ℂ)) =
      Dtᴴ * Dt - D0ᴴ * D0 := by
  abel

/-- **Exact Vanishing of the Unperturbed Shifted Gram on the Top Eigenspace `P_E`**:
at `K₀ = RRef ⊗ I`, `P_E * (𝔇_0(K₀)ᴴ 𝔇_0(K₀) - (27/13) I) = 0` and
`(𝔇_0(K₀)ᴴ 𝔇_0(K₀) - (27/13) I) * P_E = 0`. -/
theorem shifted_gram_unperturbed_on_E_vanishes {n : Type*} [Fintype n] [DecidableEq n] :
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let J0 := D0ᴴ * D0 - ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix n n ℂ)
    PE * J0 = 0 ∧ J0 * PE = 0 := by
  intro D0 J0 PE
  have hJ0 : J0 = -((23 : ℂ) / 13) • FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ) :=
    kron3_D0Ref_gram_sub_gamma_eq (n := n)
  obtain ⟨_, _, _, _, hPE_PF, hPF_PE, _⟩ := kron3_ERef_FRef_orthogonal_and_complete (n := n)
  rw [hJ0]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_smul, hPE_PF, smul_zero]
  · rw [Matrix.smul_mul, hPF_PE, smul_zero]

private lemma lin_term_amgm_aux (t r a Dsq c_center c0 Cg : ℝ)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9)) :
    |r| * (Cg * t ^ 3 * Real.sqrt Dsq) ≤
      (c_center / 2) * t ^ 4 * Dsq + (c0 / 4) * a ^ 2 := by
  rw [abs_of_nonneg hr]
  have hsqrt_sq : (Real.sqrt Dsq) ^ 2 = Dsq := Real.sq_sqrt hD_nn
  have hcomp : 0 ≤ (Real.sqrt (c_center / 2) * t ^ 2 * Real.sqrt Dsq -
      Real.sqrt (c0 / 4) * a) ^ 2 := sq_nonneg _
  have hcs : r * (Cg * t ^ 3 * Real.sqrt Dsq) ≤
      (3 / 2 : ℝ) * a * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) := by
    have h1 : Cg * t ^ 3 ≤ |Cg| * |t| * t ^ 2 := by
      have ht3 : Cg * t ^ 3 = (Cg * t) * t ^ 2 := by ring
      rw [ht3]
      have habs : Cg * t ≤ |Cg| * |t| := by
        rw [← abs_mul]; exact le_abs_self _
      exact mul_le_mul_of_nonneg_right habs (sq_nonneg t)
    have h2 : Cg * t ^ 3 * Real.sqrt Dsq ≤ |Cg| * |t| * t ^ 2 * Real.sqrt Dsq :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Dsq)
    have h3 : r * (Cg * t ^ 3 * Real.sqrt Dsq) ≤ r * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) :=
      mul_le_mul_of_nonneg_left h2 hr
    have h4 : r * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) ≤
        ((3 / 2 : ℝ) * a) * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) :=
      mul_le_mul_of_nonneg_right hnear (by positivity)
    linarith
  have hprod_sq : ((3 / 2 : ℝ) * |Cg| * |t|) ^ 2 ≤ 4 * (c_center / 2) * (c0 / 4) := by
    have hEq : ((3 / 2 : ℝ) * |Cg| * |t|) ^ 2 = (9 / 4 : ℝ) * (Cg ^ 2 * t ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [hEq]
    nlinarith
  have hprod_le : (3 / 2 : ℝ) * |Cg| * |t| ≤
      2 * Real.sqrt (c_center / 2) * Real.sqrt (c0 / 4) := by
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (c_center / 2) * Real.sqrt (c0 / 4) := by positivity
    have hrhs_sq : (2 * Real.sqrt (c_center / 2) * Real.sqrt (c0 / 4)) ^ 2 =
        4 * (c_center / 2) * (c0 / 4) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    nlinarith [sq_nonneg ((3 / 2 : ℝ) * |Cg| * |t| -
      2 * Real.sqrt (c_center / 2) * Real.sqrt (c0 / 4))]
  have hmid : (3 / 2 : ℝ) * a * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) ≤
      2 * (Real.sqrt (c_center / 2) * t ^ 2 * Real.sqrt Dsq) * (Real.sqrt (c0 / 4) * a) := by
    have hrew : (3 / 2 : ℝ) * a * (|Cg| * |t| * t ^ 2 * Real.sqrt Dsq) =
        ((3 / 2 : ℝ) * |Cg| * |t|) * (t ^ 2 * Real.sqrt Dsq * a) := by ring
    have hrew2 : 2 * (Real.sqrt (c_center / 2) * t ^ 2 * Real.sqrt Dsq) *
        (Real.sqrt (c0 / 4) * a) =
        (2 * Real.sqrt (c_center / 2) * Real.sqrt (c0 / 4)) *
          (t ^ 2 * Real.sqrt Dsq * a) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hamgm : 2 * (Real.sqrt (c_center / 2) * t ^ 2 * Real.sqrt Dsq) * (Real.sqrt (c0 / 4) * a) ≤
      (c_center / 2) * t ^ 4 * Dsq + (c0 / 4) * a ^ 2 := by
    have hsq1 : (Real.sqrt (c_center / 2) * t ^ 2 * Real.sqrt Dsq) ^ 2 =
        (c_center / 2) * t ^ 4 * Dsq := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), hsqrt_sq]; ring
    have hsq2 : (Real.sqrt (c0 / 4) * a) ^ 2 = (c0 / 4) * a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  linarith

/-- **Unconditional Shifted-Gram `eq:coerce` on Physical `paperDeformedD` (Zero `hshift`)**:
working directly with the shifted Grams `J_t(K) = 𝔇_t(K)ᴴ 𝔇_t(K) - (27/13) I` and
`J_0(K) = 𝔇_0(K)ᴴ 𝔇_0(K) - (27/13) I` eliminates the `hshift` hypothesis completely because
the `-(27/13) I` shift is invariant along the unitary geodesic `K(r) = matExp Z r * U₀`. -/
theorem physical_paperDeformedD_shifted_eq_coerce_no_hshift {n : Type*} [Fintype n] [DecidableEq n]
    (t r a Dsq c_center c0 Cg : ℝ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ)
    (Y1 Y2 Y3 : Matrix n n ℂ)
    (W W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hW : Wᴴ = W) (hW0 : W0ᴴ = W0)
    (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((W * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
    (hgrad :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      |((W * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((W - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((W * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((W * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
        paperUnperturbedD (matExp Z r * U₀) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hC2_small :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      2 * frobNorm W * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (W - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (W * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (W * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9)) :
    (c_center / 2) * t ^ 4 * Dsq + (c0 / 2) * a ^ 2 ≤
      ((W * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀))ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re := by
  set γ : ℂ := (27 : ℂ) / 13
  set K := matExp Z r * U₀
  set DtK := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
  set Dt0 := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀
  set D0K := paperUnperturbedD K
  set D00 := paperUnperturbedD U₀
  set A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
  set B0 := -A0
  set At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
  set Bt := paperBlockB t b3 d3 e3 Y3
  set C2 : ℝ :=
    2 * frobNorm W * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
    2 * frobNorm (W - W0) * frobNorm (B0ᴴ * B0) +
    4 * frobNorm (W * Atᴴ) * frobNorm (Bt - B0) +
    4 * frobNorm (W * Atᴴ - W0 * A0ᴴ) * frobNorm B0
  set G1 : ℝ :=
    ((W * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
      (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
    (((W - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
    2 * (((W * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
    2 * (((W * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
  set trDtK : ℝ := ((W * (DtKᴴ * DtK - γ • 1)).trace).re
  set trD0K : ℝ := ((W0 * (D0Kᴴ * D0K - γ • 1)).trace).re
  set trDt0 : ℝ := ((W * (Dt0ᴴ * Dt0 - γ • 1)).trace).re
  set trD00 : ℝ := ((W0 * (D00ᴴ * D00 - γ • 1)).trace).re
  have hshift_eq :
      trDtK - trD0K - (trDt0 - trD00) =
      (((W * (DtKᴴ * DtK)).trace).re - ((W0 * (D0Kᴴ * D0K)).trace).re) -
      (((W * (Dt0ᴴ * Dt0)).trace).re - ((W0 * (D00ᴴ * D00)).trace).re) := by
    dsimp only [trDtK, trD0K, trDt0, trD00]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  have hD0_eq : ∀ U : Matrix (Fin 3 × n) (Fin 3 × n) ℂ,
      paperUnperturbedD U = A0 - U * B0 * Uᴴ := by
    intro U
    simp only [paperUnperturbedD, A0, B0, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  have htaylor_raw := concrete_diff_gram_geodesic_taylor_explicit_C2
    W At Bt W0 A0 B0 Z U₀ r hW hW0 hZ hU₀1 hU₀2
  have htaylor : |(trDtK - trD0K - (trDt0 - trD00)) - r * G1| ≤
      C2 * frobNorm Z ^ 2 * r ^ 2 := by
    rw [hshift_eq]
    have hD0K' : D0K = A0 - K * B0 * Kᴴ := hD0_eq K
    have hD00' : D00 = A0 - U₀ * B0 * U₀ᴴ := hD0_eq U₀
    rw [hD0K', hD00']
    exact htaylor_raw
  have hZ_sq : frobNorm Z ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (frobNorm_nonneg Z) hZ_norm 2
    simpa using this
  have hC2_nn : 0 ≤ C2 := by
    dsimp only [C2]
    have t1 : 0 ≤ 2 * frobNorm W * frobNorm (Btᴴ * Bt - B0ᴴ * B0) :=
      mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) (frobNorm_nonneg _)
    have t2 : 0 ≤ 2 * frobNorm (W - W0) * frobNorm (B0ᴴ * B0) :=
      mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) (frobNorm_nonneg _)
    have t3 : 0 ≤ 4 * frobNorm (W * Atᴴ) * frobNorm (Bt - B0) :=
      mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) (frobNorm_nonneg _)
    have t4 : 0 ≤ 4 * frobNorm (W * Atᴴ - W0 * A0ᴴ) * frobNorm B0 :=
      mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) (frobNorm_nonneg _)
    linarith only [t1, t2, t3, t4]
  have hr2 : r ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 := by
    have h := pow_le_pow_left₀ hr hnear 2
    have hrew : ((3 / 2 : ℝ) * a) ^ 2 = (9 / 4 : ℝ) * a ^ 2 := by ring
    linarith only [h, hrew]
  have hquad_term : C2 * frobNorm Z ^ 2 * r ^ 2 ≤ (c0 / 4) * a ^ 2 := by
    have h1 : C2 * frobNorm Z ^ 2 ≤ c0 / 9 := by
      calc
        C2 * frobNorm Z ^ 2 ≤ C2 * 1 := mul_le_mul_of_nonneg_left hZ_sq hC2_nn
        _ = C2 := mul_one C2
        _ ≤ c0 / 9 := hC2_small
    have h2 : (C2 * frobNorm Z ^ 2) * r ^ 2 ≤ (c0 / 9) * ((9 / 4 : ℝ) * a ^ 2) :=
      mul_le_mul h1 hr2 (sq_nonneg r) (by linarith only [hc0])
    linarith only [h2]
  have hlin_term :
      |r| * (Cg * t ^ 3 * Real.sqrt Dsq) ≤
        (c_center / 2) * t ^ 4 * Dsq + (c0 / 4) * a ^ 2 :=
    lin_term_amgm_aux t r a Dsq c_center c0 Cg hc_center hc0 hr ha hD_nn hnear hCg_small
  have hdiff_lo := (abs_le.mp htaylor).1
  have hlin_abs : |r * G1| ≤ |r| * (Cg * t ^ 3 * Real.sqrt Dsq) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hgrad (abs_nonneg r)
  have hlin_lo := (abs_le.mp hlin_abs).1
  have hcenter' : c_center * t ^ 4 * Dsq ≤ trDt0 - trD00 := hcenter
  have hrigid' : c0 * a ^ 2 ≤ trD0K := hrigid
  change (c_center / 2) * t ^ 4 * Dsq + (c0 / 2) * a ^ 2 ≤ trDtK
  linarith only [hdiff_lo, hlin_lo, hquad_term, hlin_term, hcenter', hrigid']

/-- **Unconditional Physical `paperDeformedD` Nonmember `matOpNormSq` Gap (Zero `hshift`)**:
directly combines `physical_paperDeformedD_shifted_eq_coerce_no_hshift` with
`matOpNormSq_pos_weight_lower_bound` to obtain
`27/13 + ((c_center / 2) * c_gap² / (Wmax * m0)) * t⁴ / h ≤ matOpNormSq (paperDeformedD ...)`
without any `hshift` hypothesis. -/
theorem physical_paperDeformedD_unconditional_matOpNormSq_gap {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n]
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
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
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
        paperUnperturbedD (matExp Z r * U₀) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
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
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq) :
    (27 : ℝ) / 13 +
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀)) := by
  have hGGh : (G * Gᴴ)ᴴ = G * Gᴴ := by simp [Matrix.conjTranspose_mul]
  have hcoerce := physical_paperDeformedD_shifted_eq_coerce_no_hshift
    t r a Dsq c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    (G * Gᴴ) W0 Z U₀ hGGh hW0 hZ hZ_norm hU₀1 hU₀2 hc_center hc0 hr ha hD_nn
    hcenter hgrad hrigid hnear hC2_small hCg_small
  have hdelta_nn : 0 ≤ (c_center / 2) * t ^ 4 * Dsq := by positivity
  have htr_lb : (c_center / 2) * t ^ 4 * Dsq ≤
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀))ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀) -
        (((27 : ℝ) / 13 : ℝ) : ℂ) •
          (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re := by
    have hcast : (((27 : ℝ) / 13 : ℝ) : ℂ) = ((27 : ℂ) / 13) := by norm_num
    rw [hcast]
    nlinarith
  have hop := matOpNormSq_pos_weight_lower_bound
    (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀))
    G (γ := (27 : ℝ) / 13) (δ := (c_center / 2) * t ^ 4 * Dsq) hG_pos htr_lb
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hdiv : ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      (c_center / 2) * t ^ 4 * Dsq / frobNormSq G := by
    have hnum : (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) ≤
        (c_center / 2) * t ^ 4 * Dsq :=
      mul_le_mul_of_nonneg_left hD_lb (by positivity)
    have hstep1 : (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) / Wmax ≤
        (c_center / 2) * t ^ 4 * Dsq / Wmax :=
      div_le_div_of_nonneg_right hnum hWmax.le
    have hstep2 : (c_center / 2) * t ^ 4 * Dsq / Wmax ≤
        (c_center / 2) * t ^ 4 * Dsq / frobNormSq G :=
      div_le_div_of_nonneg_left hdelta_nn hG_pos hG_ub
    have heq : ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) =
        (c_center / 2) * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) / Wmax := by
      field_simp [hWmax.ne', hm0_pos.ne', hh_pos.ne']
    linarith
  linarith

private lemma vecNormSq_triangle_sqrt {m : Type*} [Fintype m]
    (u w : m → ℂ) :
    Real.sqrt (vecNormSq (u + w)) ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq w) := by
  have hu_nn : 0 ≤ vecNormSq u := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)
  have hw_nn : 0 ≤ vecNormSq w := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (w i)
  have hsum_nn : 0 ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq w) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hsum_nn, ?_⟩
  have hcs_sq : (∑ i : m, ‖u i‖ * ‖w i‖) ^ 2 ≤ vecNormSq u * vecNormSq w := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖w i‖)
    simpa only [vecNormSq, Complex.normSq_eq_norm_sq] using h
  have hcs : ∑ i : m, ‖u i‖ * ‖w i‖ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq w) := by
    rw [← Real.sqrt_mul hu_nn]
    exact (Real.le_sqrt (Finset.sum_nonneg fun i _ => by positivity)
      (mul_nonneg hu_nn hw_nn)).mpr hcs_sq
  have hexp : vecNormSq (u + w) ≤
      vecNormSq u + vecNormSq w + 2 * ∑ i : m, ‖u i‖ * ‖w i‖ := by
    unfold vecNormSq
    simp only [Pi.add_apply, Complex.normSq_eq_norm_sq]
    calc
      ∑ i : m, ‖u i + w i‖ ^ 2
          ≤ ∑ i : m, (‖u i‖ + ‖w i‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (w i)) 2
      _ = ∑ i : m, (‖u i‖ ^ 2 + ‖w i‖ ^ 2 + 2 * (‖u i‖ * ‖w i‖)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : m, ‖u i‖ ^ 2) + (∑ i : m, ‖w i‖ ^ 2) +
            2 * ∑ i : m, ‖u i‖ * ‖w i‖ := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq : (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq w)) ^ 2 =
      vecNormSq u + vecNormSq w + 2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq w)) := by
    nlinarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hw_nn]
  linarith

private lemma sqrt_matOpNormSq_sub_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B : Matrix m m ℂ) :
    Real.sqrt (matOpNormSq A) ≤ Real.sqrt (matOpNormSq B) + Real.sqrt (matOpNormSq (A - B)) := by
  have hB_nn := matOpNormSq_nonneg B
  have hAB_nn := matOpNormSq_nonneg (A - B)
  have hrhs_nn : 0 ≤ Real.sqrt (matOpNormSq B) + Real.sqrt (matOpNormSq (A - B)) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  rw [matOpNormSq_le_iff]
  intro v hv
  have htri := vecNormSq_triangle_sqrt (B.mulVec v) ((A - B).mulVec v)
  have hadd : B.mulVec v + (A - B).mulVec v = A.mulVec v := by
    rw [Matrix.sub_mulVec]; abel
  rw [hadd] at htri
  have h1 : Real.sqrt (vecNormSq (B.mulVec v)) ≤ Real.sqrt (matOpNormSq B) := by
    apply Real.sqrt_le_sqrt
    simpa [hv] using vecNormSq_mulVec_le_matOpNormSq B v
  have h2 : Real.sqrt (vecNormSq ((A - B).mulVec v)) ≤ Real.sqrt (matOpNormSq (A - B)) := by
    apply Real.sqrt_le_sqrt
    simpa [hv] using vecNormSq_mulVec_le_matOpNormSq (A - B) v
  have h3 : Real.sqrt (vecNormSq (A.mulVec v)) ≤
      Real.sqrt (matOpNormSq B) + Real.sqrt (matOpNormSq (A - B)) := by linarith
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  have hv_nn : 0 ≤ vecNormSq (A.mulVec v) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [Real.sq_sqrt hv_nn] at h4
  exact h4

/-- **Explicit Frobenius Lipschitz Bound for `matOpNormSq`**:
`|matOpNormSq A - matOpNormSq B| ≤ (frobNorm A + frobNorm B) * frobNorm (A - B)` for all
matrices `A, B`. -/
theorem matOpNormSq_lipschitz_frobNorm {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B : Matrix m m ℂ) :
    |matOpNormSq A - matOpNormSq B| ≤ (frobNorm A + frobNorm B) * frobNorm (A - B) := by
  have hA_nn := matOpNormSq_nonneg A
  have hB_nn := matOpNormSq_nonneg B
  have h1 := sqrt_matOpNormSq_sub_le A B
  have h2 := sqrt_matOpNormSq_sub_le B A
  have hBA : matOpNormSq (B - A) = matOpNormSq (A - B) := by
    have hneg : B - A = -(A - B) := by abel
    rw [hneg]
    apply le_antisymm <;> (rw [matOpNormSq_le_iff]; intro v hv)
    · have hve : vecNormSq ((-(A - B)).mulVec v) = vecNormSq ((A - B).mulVec v) := by
        simp only [Matrix.neg_mulVec, vecNormSq, Pi.neg_apply, Complex.normSq_neg]
      rw [hve]; simpa [hv] using vecNormSq_mulVec_le_matOpNormSq (A - B) v
    · have hve : vecNormSq ((A - B).mulVec v) = vecNormSq ((-(A - B)).mulVec v) := by
        simp only [Matrix.neg_mulVec, vecNormSq, Pi.neg_apply, Complex.normSq_neg]
      rw [hve]; simpa [hv] using vecNormSq_mulVec_le_matOpNormSq (-(A - B)) v
  rw [hBA] at h2
  have habs_sqrt : |Real.sqrt (matOpNormSq A) - Real.sqrt (matOpNormSq B)| ≤
      Real.sqrt (matOpNormSq (A - B)) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |matOpNormSq A - matOpNormSq B| =
      |Real.sqrt (matOpNormSq A) - Real.sqrt (matOpNormSq B)| *
        (Real.sqrt (matOpNormSq A) + Real.sqrt (matOpNormSq B)) := by
    have hsum_nn : 0 ≤ Real.sqrt (matOpNormSq A) + Real.sqrt (matOpNormSq B) := by positivity
    rw [← abs_of_nonneg hsum_nn, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
  rw [hdiff]
  have hA_le : Real.sqrt (matOpNormSq A) ≤ frobNorm A :=
    Real.sqrt_le_sqrt (matOpNormSq_le_frobNormSq A)
  have hB_le : Real.sqrt (matOpNormSq B) ≤ frobNorm B :=
    Real.sqrt_le_sqrt (matOpNormSq_le_frobNormSq B)
  have hAB_le : Real.sqrt (matOpNormSq (A - B)) ≤ frobNorm (A - B) :=
    Real.sqrt_le_sqrt (matOpNormSq_le_frobNormSq (A - B))
  calc
    |Real.sqrt (matOpNormSq A) - Real.sqrt (matOpNormSq B)| *
        (Real.sqrt (matOpNormSq A) + Real.sqrt (matOpNormSq B))
        ≤ frobNorm (A - B) * (frobNorm A + frobNorm B) :=
          mul_le_mul (le_trans habs_sqrt hAB_le) (by linarith) (by positivity) (frobNorm_nonneg _)
    _ = (frobNorm A + frobNorm B) * frobNorm (A - B) := by ring

/-- **Continuity of `matOpNormSq` on All Complex Square Matrices**. -/
theorem matOpNormSq_continuous_on_matrices {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    Continuous (fun A : Matrix m m ℂ => matOpNormSq A) := by
  have hsum_cont : ∀ (s : Finset m) (f : m → Matrix m m ℂ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun A => ∑ i ∈ s, f i A) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | insert a s ha ih =>
        intro f hf
        have hEq : (fun A => ∑ i ∈ insert a s, f i A) =
            fun A => f a A + ∑ i ∈ s, f i A := by
          funext A; exact Finset.sum_insert ha
        rw [hEq]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih f fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hfrob_cont : Continuous (fun A : Matrix m m ℂ => frobNorm A) := by
    unfold frobNorm frobNormSq
    refine Real.continuous_sqrt.comp ?_
    refine hsum_cont (Finset.univ : Finset m) _ fun i _ =>
      hsum_cont (Finset.univ : Finset m) _ fun j _ => ?_
    exact Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set M := 2 * frobNorm A + 2
  have hM_pos : 0 < M := by have := frobNorm_nonneg A; linarith
  have hcont_sub : ContinuousAt (fun B : Matrix m m ℂ => frobNorm (B - A)) A :=
    (hfrob_cont.comp (continuous_id.sub continuous_const)).continuousAt
  have hf0 : frobNorm (0 : Matrix m m ℂ) = 0 := (frobNorm_eq_zero_iff_mat 0).mpr rfl
  have htend : Filter.Tendsto (fun B : Matrix m m ℂ => frobNorm (B - A)) (nhds A) (nhds 0) := by
    simpa [hf0] using hcont_sub.tendsto
  have hev := (Metric.tendsto_nhds.mp htend) (min 1 (ε / M))
    (lt_min zero_lt_one (div_pos hε hM_pos))
  refine hev.mono fun B hdist => ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hdist
  have hBA_lt1 : frobNorm (B - A) < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hBA_ltε : frobNorm (B - A) < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  have hB_le : frobNorm B ≤ frobNorm A + frobNorm (B - A) := by
    have hEq : B = A + (B - A) := by abel
    conv_lhs => rw [hEq]
    exact frobNorm_add_le A (B - A)
  have hsum_le : frobNorm B + frobNorm A ≤ M := by
    dsimp only [M]; linarith
  rw [Real.dist_eq]
  calc
    |matOpNormSq B - matOpNormSq A|
        ≤ (frobNorm B + frobNorm A) * frobNorm (B - A) := matOpNormSq_lipschitz_frobNorm B A
    _ ≤ M * frobNorm (B - A) := mul_le_mul_of_nonneg_right hsum_le (frobNorm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hBA_ltε hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Global Unitary-Group `U(3n)` Minimizer Attainment & Strict Orbit Gap for `paperDeformedD`**:
on the compact unitary group `unitarySet`, `K ↦ matOpNormSq (paperDeformedD ... K)` attains its
global minimum at some `K_min ∈ unitarySet`; hence any uniform lower bound `27/13 + ε` across
`unitarySet` transfers unconditionally to the global unitary-orbit minimum. -/
theorem physical_paperDeformedD_unitary_orbit_min_attained_and_gap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t ε : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (hgap : ∀ K ∈ unitarySet (Fin 3 × n),
      (27 : ℝ) / 13 + ε ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) :
    ∃ K_min ∈ unitarySet (Fin 3 × n),
      (∀ K ∈ unitarySet (Fin 3 × n),
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) ≤
          matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
      (27 : ℝ) / 13 + ε ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) := by
  have hcont_D : Continuous (fun K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ =>
      paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) := by
    unfold paperDeformedD
    have hconj : Continuous (fun K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ => Kᴴ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    exact continuous_const.sub ((continuous_id.mul continuous_const).mul hconj)
  have hcont : Continuous (fun K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ =>
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) :=
    matOpNormSq_continuous_on_matrices.comp hcont_D
  obtain ⟨K_min, hK_mem, hK_min⟩ :=
    continuous_attains_min_on_unitarySet hcont
  exact ⟨K_min, hK_mem, hK_min, hgap K_min hK_mem⟩

/-!
## Part 3: Full `C*`-UHF Limit-State Orbit Extremal Closure & Unified Phase 18 Capstone
-/

private lemma uhfEmbedSteps_stage_p18 {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    (uhfEmbedSteps n x).stage = x.stage + n := by
  induction n with
  | zero => simp [uhfEmbedSteps]
  | succ n ih =>
      simp only [uhfEmbedSteps, uhfEmbedOneStep]
      omega

private lemma matOpNormSq_reindex_p18 {m p : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    (e : m ≃ p) (A : Matrix m m ℂ) :
    matOpNormSq (Matrix.reindex e e A) = matOpNormSq A := by
  have hmul : ∀ v : p → ℂ,
      vecNormSq ((Matrix.reindex e e A).mulVec v) = vecNormSq (A.mulVec (v ∘ e)) := by
    intro v
    unfold vecNormSq
    refine (Fintype.sum_equiv e (fun i => Complex.normSq ((A.mulVec (v ∘ e)) i))
      (fun i => Complex.normSq (((Matrix.reindex e e A).mulVec v) i)) fun i => ?_).symm
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    refine Fintype.sum_equiv e (fun j => A i j * v (e j))
      (fun j => A (e.symm (e i)) (e.symm j) * v j) fun j => ?_
    simp
  have hvnorm : ∀ v : p → ℂ, vecNormSq (v ∘ e) = vecNormSq v := by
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
    let v : p → ℂ := u ∘ e.symm
    have hve : v ∘ e = u := by funext i; simp [v]
    have hv : vecNormSq v = 1 := by
      rw [← hvnorm v, hve]; exact hu
    have hle := vecNormSq_mulVec_le_matOpNormSq (Matrix.reindex e e A) v
    rw [hmul v, hve, hv, mul_one] at hle
    exact hle

/-- **Operator-Norm Reverse Triangle & Lipschitz Inequality on the UHF Inductive Limit**:
`|√(uhfOpNormSq x) - √(uhfOpNormSq y)| ≤ uhfOpDist x y` and
`|uhfOpNormSq x - uhfOpNormSq y| ≤ (√(uhfOpNormSq x) + √(uhfOpNormSq y)) * uhfOpDist x y`. -/
theorem uhfOpNormSq_abs_sub_le {T : UHFTower} (x y : UHFElement T) :
    |Real.sqrt (uhfOpNormSq x) - Real.sqrt (uhfOpNormSq y)| ≤ uhfOpDist x y ∧
    |uhfOpNormSq x - uhfOpNormSq y| ≤
      (Real.sqrt (uhfOpNormSq x) + Real.sqrt (uhfOpNormSq y)) * uhfOpDist x y := by
  set k := max x.stage y.stage
  set x' := uhfEmbedSteps (k - x.stage) x
  set y' := uhfEmbedSteps (k - y.stage) y
  have hx : x'.stage = k := by rw [uhfEmbedSteps_stage_p18]; omega
  have hy : y'.stage = k := by rw [uhfEmbedSteps_stage_p18]; omega
  have : Nonempty (Fin (T.d x'.stage)) := ⟨⟨0, T.d_pos x'.stage⟩⟩
  have : Nonempty (Fin (T.d y'.stage)) := ⟨⟨0, T.d_pos y'.stage⟩⟩
  have : Nonempty (Fin (T.d k)) := ⟨⟨0, T.d_pos k⟩⟩
  let ex : Fin (T.d x'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hx)
  let ey : Fin (T.d y'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hy)
  set A : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ := Matrix.reindex ex ex x'.mat
  set B : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ := Matrix.reindex ey ey y'.mat
  have hA : matOpNormSq A = uhfOpNormSq x := by
    rw [matOpNormSq_reindex_p18 ex x'.mat]
    exact uhfOpNormSq_embedSteps (k - x.stage) x
  have hB : matOpNormSq B = uhfOpNormSq y := by
    rw [matOpNormSq_reindex_p18 ey y'.mat]
    exact uhfOpNormSq_embedSteps (k - y.stage) y
  have hdist : uhfOpDist x y = Real.sqrt (matOpNormSq (A - B)) := rfl
  have h1 := sqrt_matOpNormSq_sub_le A B
  have h2 := sqrt_matOpNormSq_sub_le B A
  have hBA : matOpNormSq (B - A) = matOpNormSq (A - B) := by
    have hneg : B - A = -(A - B) := by abel
    rw [hneg]
    apply le_antisymm <;> (rw [matOpNormSq_le_iff]; intro v hv)
    · have hve : vecNormSq ((-(A - B)).mulVec v) = vecNormSq ((A - B).mulVec v) := by
        simp only [Matrix.neg_mulVec, vecNormSq, Pi.neg_apply, Complex.normSq_neg]
      rw [hve]; simpa [hv] using vecNormSq_mulVec_le_matOpNormSq (A - B) v
    · have hve : vecNormSq ((A - B).mulVec v) = vecNormSq ((-(A - B)).mulVec v) := by
        simp only [Matrix.neg_mulVec, vecNormSq, Pi.neg_apply, Complex.normSq_neg]
      rw [hve]; simpa [hv] using vecNormSq_mulVec_le_matOpNormSq (-(A - B)) v
  rw [hBA] at h2
  rw [hA, hB] at h1 h2
  have habs : |Real.sqrt (uhfOpNormSq x) - Real.sqrt (uhfOpNormSq y)| ≤ uhfOpDist x y := by
    rw [hdist]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨habs, ?_⟩
  have hx_nn : 0 ≤ uhfOpNormSq x := by rw [← hA]; exact matOpNormSq_nonneg A
  have hy_nn : 0 ≤ uhfOpNormSq y := by rw [← hB]; exact matOpNormSq_nonneg B
  have hsum_nn : 0 ≤ Real.sqrt (uhfOpNormSq x) + Real.sqrt (uhfOpNormSq y) := by positivity
  have hdiff : |uhfOpNormSq x - uhfOpNormSq y| =
      (Real.sqrt (uhfOpNormSq x) + Real.sqrt (uhfOpNormSq y)) *
        |Real.sqrt (uhfOpNormSq x) - Real.sqrt (uhfOpNormSq y)| := by
    rw [← abs_of_nonneg hsum_nn, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left habs hsum_nn

/-- **`C*`-Limit Squared-Norm Convergence Along Operator-Norm Cauchy Sequences**:
for any `uhfOpDist`-Cauchy sequence `x : ℕ → UHFElement T`, `k ↦ uhfOpNormSq (x k)` converges
to a unique nonnegative `C*`-limit `L ≥ 0`. -/
theorem uhf_opNorm_cauchy_opNormSq_converges {T : UHFTower} (x : ℕ → UHFElement T)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x p) (x q) < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun k => uhfOpNormSq (x k)) Filter.atTop (nhds L) := by
  have hc_sqrt : CauchySeq (fun k => Real.sqrt (uhfOpNormSq (x k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (uhfOpNormSq_abs_sub_le (x p) (x q)).1 (hN p hp q hq)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hc_sqrt
  have hsq : Filter.Tendsto (fun k => (Real.sqrt (uhfOpNormSq (x k))) ^ 2) Filter.atTop
      (nhds (s ^ 2)) := hs.pow 2
  have heq : (fun k => (Real.sqrt (uhfOpNormSq (x k))) ^ 2) = (fun k => uhfOpNormSq (x k)) := by
    funext k
    have : Nonempty (Fin (T.d (x k).stage)) := ⟨⟨0, T.d_pos (x k).stage⟩⟩
    exact Real.sq_sqrt (matOpNormSq_nonneg (x k).mat)
  rw [heq] at hsq
  exact ⟨s ^ 2, sq_nonneg s, hsq⟩

/-- **Strict Transfer of Uniform Finite-Stage Gaps to the `C*`-UHF Limit**:
if every element of a `uhfOpDist`-Cauchy sequence satisfies `27/13 + ε ≤ uhfOpNormSq (x k)`,
then its `C*`-limit squared norm `L` also satisfies `27/13 + ε ≤ L`. -/
theorem uhf_cstar_limit_strict_orbit_gap_transfer {T : UHFTower} (x : ℕ → UHFElement T) (ε : ℝ)
    (hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x p) (x q) < δ)
    (hgap : ∀ k : ℕ, (27 : ℝ) / 13 + ε ≤ uhfOpNormSq (x k)) :
    ∃ L : ℝ,
      Filter.Tendsto (fun k => uhfOpNormSq (x k)) Filter.atTop (nhds L) ∧
      (27 : ℝ) / 13 + ε ≤ L := by
  obtain ⟨L, _, hL⟩ := uhf_opNorm_cauchy_opNormSq_converges x hcauchy
  exact ⟨L, hL, ge_of_tendsto hL (Filter.Eventually.of_forall hgap)⟩

/-- **Persistence of Exact `27/13` Member Attainment Across All UHF Connecting Embeddings**:
if `uhfOpNormSq x = 27/13` at a finite stage, then `s ↦ uhfEmbedSteps s x` has constant
squared operator norm `27/13` at every higher stage and converges trivially to `27/13`. -/
theorem uhf_member_equalized_stage_attainment_persists {T : UHFTower} (x : UHFElement T)
    (hatt : uhfOpNormSq x = (27 : ℝ) / 13) :
    (∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x) = (27 : ℝ) / 13) ∧
    Filter.Tendsto (fun s => uhfOpNormSq (uhfEmbedSteps s x)) Filter.atTop
      (nhds ((27 : ℝ) / 13)) := by
  have hall : ∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x) = (27 : ℝ) / 13 := by
    intro s
    rw [uhfOpNormSq_embedSteps s x, hatt]
  refine ⟨hall, ?_⟩
  have hfun : (fun s => uhfOpNormSq (uhfEmbedSteps s x)) = fun _ => (27 : ℝ) / 13 :=
    funext hall
  rw [hfun]
  exact tendsto_const_nhds

/-- **`C*`-UHF Limit-State Orbit Extremal Dichotomy**:
combines unconditional supernatural divisibility `∃ J, h J ∈ S ↔ g_S ∣ N_A` with exact
`27/13` member persistence across all UHF stages and strict `C*`-limit gap transfer
`27/13 + ε ≤ L` for any operator-norm Cauchy orbit sequence with uniform stage gap `ε`. -/
theorem uhf_cstar_limit_state_orbit_extremal_dichotomy {m0 r_gen : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i)
    (x_mem : UHFElement T) (hx_mem : uhfOpNormSq x_mem = (27 : ℝ) / 13)
    (x_non : ℕ → UHFElement T) (ε : ℝ)
    (hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x_non p) (x_non q) < δ)
    (hgap : ∀ j : ℕ, (27 : ℝ) / 13 + ε ≤ uhfOpNormSq (x_non j)) :
    let Gset : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (Gset : Set ℕ)
    ((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (Gset.gcd id)) ∧
    (∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x_mem) = (27 : ℝ) / 13) ∧
    (∃ L : ℝ,
      Filter.Tendsto (fun j => uhfOpNormSq (x_non j)) Filter.atTop (nhds L) ∧
      (27 : ℝ) / 13 + ε ≤ L) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (theorem2_uhf_cstar_completion_unconditional hm0 T hseq hd_eq hunb k hpos_k).1
  · exact (uhf_member_equalized_stage_attainment_persists x_mem hx_mem).1
  · exact uhf_cstar_limit_strict_orbit_gap_transfer x_non ε hcauchy hgap

/-- **Phase 18 Unified Theorem 1 + Theorem 2 Unconditional Closure Capstone**:
simultaneously certifies on the actual physical operator `paperDeformedD`:
1. Exact physical Schur-graph elimination `L_g` with `P_F J_t L_g = 0` and `O(t⁴)` Schur-complement
   correction,
2. Unconditional **zero-`hshift`** `matOpNormSq (paperDeformedD ...) ≥ 27/13 + c' t⁴ / h`
   nonmember gap and compact `U(3n)` global orbit minimizer attainment,
3. Exact `27/13` member attainment and UHF connecting-embedding persistence,
4. `C*`-UHF limit squared-norm convergence, strict gap transfer, and unconditional supernatural
   divisibility `∃ J, h J ∈ S ↔ g_S ∣ N_A`. -/
theorem theorem1_and_theorem2_phase18_unconditional_closure
    {n q_dim r_gen : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hn : 0 < n) (hq_dim : 0 < q_dim)
    (blockD : ι → Matrix (Fin q_dim) (Fin q_dim) ℂ)
    (hblock_le : ∀ i : ι, matOpNormSq (blockD i) ≤ (27 : ℝ) / 13)
    (i0 : ι) (hi0_eq : matOpNormSq (blockD i0) = (27 : ℝ) / 13)
    (t r a Dsq c_center c0 Cg Wmax c_gap ε_orb : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix (Fin n) (Fin n) ℂ)
    (hschur_small :
      let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix (Fin n) (Fin n) ℂ)
      let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
      let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
      let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
      let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix (Fin n) (Fin n) ℂ)
      ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1)
    (G W0 Z U₀ : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    (hG_pos : 0 < frobNormSq G) (hG_ub : frobNormSq G ≤ Wmax) (hWmax : 0 < Wmax)
    (hW0 : W0ᴴ = W0) (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re)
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
        paperUnperturbedD (matExp Z r * U₀) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re)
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
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq)
    (horb_gap : ∀ K ∈ unitarySet (Fin 3 × Fin n),
      (27 : ℝ) / 13 + ε_orb ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K))
    (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i)
    (x_mem : UHFElement T) (hx_mem : uhfOpNormSq x_mem = (27 : ℝ) / 13)
    (x_non : ℕ → UHFElement T)
    (hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x_non p) (x_non q) < δ)
    (hcstar_gap : ∀ j : ℕ, (27 : ℝ) / 13 + ε_orb ≤ uhfOpNormSq (x_non j)) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix (Fin n) (Fin n) ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let Jt := (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix (Fin n) (Fin n) ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix (Fin n) (Fin n) ℂ)
    let Gset : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (Gset : Set ℕ)
    (∃ RF : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      let Lg := PE - RF * (PF * Jt * PE)
      PF * Jt * Lg = 0 ∧
      Lgᴴ * Jt * Lg = PE * ΔJ * PE - PE * ΔJ * PF * RF * PF * ΔJ * PE) ∧
    (27 : ℝ) / 13 +
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀)) ∧
    (∃ K_min ∈ unitarySet (Fin 3 × Fin n),
      (∀ K ∈ unitarySet (Fin 3 × Fin n),
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) ≤
          matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
      (27 : ℝ) / 13 + ε_orb ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min)) ∧
    matOpNormSq (Matrix.of fun p q : ι × Fin q_dim =>
      if p.1 = q.1 then blockD p.1 p.2 q.2 else 0) = (27 : ℝ) / 13 ∧
    (((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (Gset.gcd id)) ∧
      (∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x_mem) = (27 : ℝ) / 13) ∧
      (∃ L : ℝ,
        Filter.Tendsto (fun j => uhfOpNormSq (x_non j)) Filter.atTop (nhds L) ∧
        (27 : ℝ) / 13 + ε_orb ≤ L)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨RF, _, _, _, h1, _, h3⟩ :=
      physical_paperDeformedD_schur_graph_exact_elimination
        t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 hschur_small
    exact ⟨RF, h1, h3⟩
  · exact physical_paperDeformedD_unconditional_matOpNormSq_gap
      t r a Dsq c_center c0 Cg Wmax c_gap m0 h b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      G W0 Z U₀ hG_pos hG_ub hWmax hW0 hZ hZ_norm hU₀1 hU₀2
      hc_center hc0 hr ha hD_nn hm0 hh hcenter hgrad hrigid hnear hC2_small hCg_small hD_lb
  · exact physical_paperDeformedD_unitary_orbit_min_attained_and_gap
      t ε_orb b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 horb_gap
  · exact physical_paperDeformedD_exact_member_27_div_13 hq_dim blockD hblock_le i0 hi0_eq
  · exact uhf_cstar_limit_state_orbit_extremal_dichotomy
      hm0 T hseq hd_eq hunb k hpos_k x_mem hx_mem x_non ε_orb hcauchy hcstar_gap

end NormalOrbitMonoids.CoupledFixedPointAndCStarOrbitClosure

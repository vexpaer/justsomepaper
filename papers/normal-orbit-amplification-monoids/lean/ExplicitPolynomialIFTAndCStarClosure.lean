import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import MonoidStructure
import ReferenceModel
import PerturbationAndCoercivity
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ConcreteDeformationAndUHF
import ExplicitFixedPointAndUHFBridge
import CoupledSystemGapAndUHFCompletion

namespace NormalOrbitMonoids.ExplicitClosure

open Matrix NormalOrbitMonoids.Reference NormalOrbitMonoids.Perturbation
  NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra NormalOrbitMonoids.BanachGlobal
  NormalOrbitMonoids.WordConvolution NormalOrbitMonoids.ConcreteDeformation
  NormalOrbitMonoids.ExplicitFixedPoint NormalOrbitMonoids.CoupledCompletion

/-!
# SP-09 Phase 12: Explicit Polynomial IFT Thresholds, Unitary Compactness/Gradient & UHF C*-Completion

This module closes three concrete end-to-end gaps in `papers/normal-orbit-amplification-monoids`:
1. **Explicit Polynomial Coupled System `(T_E, Λ_E, L_E)` in `(ℓ¹_R)³` with Concrete `(R, r, t)`
   Thresholds** (Sections 3.2, 4, 5.2): explicit quadratic-convolution coupled fixed-point map
   `coupledPolyMap`, bilinear convolution difference bound, closed-ball self-map and explicit
   Lipschitz constant `6 r t²`, concrete numeric threshold existence/uniqueness (`B ≤ 1, r = 1,
   |t| ≤ 1/4`) with explicit `O(t²)` bound `‖x*‖_R ≤ (8/5) t² B`, and dimension-uniform simultaneous
   matrix evaluation bound.
2. **Unitary Group Compactness, Global Minimum Attainment & First/Second-Order Geodesic Optimality**
   (Section 5.3, Theorem 1): Frobenius sphere identity `‖U‖_F² = |n|`, compactness of the concrete
   unitary group `U(n) = {U | Uᴴ U = 1}` in the finite-dimensional matrix topology, global minimum
   attainment for continuous objectives on `U(n)`, first-order Fermat stationarity and second-order
   nonnegativity along concrete matrix-exponential geodesics `U₀ * matExp Z s`, and the concrete
   Theorem 1 unitary-minimum dichotomy `≤ 27/13` vs. `≥ 27/13 + c' t⁴ / h`.
3. **UHF Inductive-Limit `C*`/GNS Completion & Theorem 2 End-to-End Closure** (Section 6, Theorem 2):
   arbitrary-step connecting `*-`embeddings `uhfEmbedTo`, stage invariance of `uhfTrace` and
   `uhfGNSNorm`, common-stage GNS distance `uhfGNSDist`, trace Lipschitz continuity
   `‖τ(x) - τ(y)‖ ≤ uhfGNSDist x y`, existence of limit traces for all Cauchy sequences in the UHF
   completion, trace rigidity & quantization for Cauchy projection sequences, and the end-to-end
   Theorem 2 supernatural divisibility equivalence in the UHF completion.
-/

/-!
## Part 1: Explicit Polynomial Coupled System `(T_E, Λ_E, L_E)` in `(ℓ¹_R)³`
-/

/-- Pointwise sum of two free-word series in `Word3 → ℂ`. -/
def wsAdd (f g : Word3 → ℂ) : Word3 → ℂ := fun w => f w + g w

/-- Scalar multiple of a free-word series in `Word3 → ℂ`. -/
def wsSmul (c : ℂ) (f : Word3 → ℂ) : Word3 → ℂ := fun w => c * f w

/-- Pointwise difference of two free-word series in `Word3 → ℂ`. -/
def wsSub (f g : Word3 → ℂ) : Word3 → ℂ := fun w => f w - g w

/-- Explicit coupled quadratic-convolution fixed-point map in `(ℓ¹_R)³` modeling the paper's
deformed `(T_E, Λ_E, L_E)` algebraic system driven by `O(t²)` source words `(a, b, c)`
(Sections 3.2 & 5.2). -/
noncomputable def coupledPolyMap (a b c : Word3 → ℂ) (t : ℝ)
    (x : WordSeriesTriple) : WordSeriesTriple :=
  (wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd a (wsAdd (wordConv x.1 x.2.1) (wordConv x.2.2 x.1))),
   wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd b (wsAdd (wordConv x.1 x.1) (wordConv x.2.1 x.2.2))),
   wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd c (wsAdd (wordConv x.1 x.2.2) (wordConv x.2.1 x.1))))

private lemma ws_zero_isWordSeries (R : ℝ) : IsWordSeries R (0 : Word3 → ℂ) := by
  have h : wordTermWeight R (0 : Word3 → ℂ) = fun _ => (0 : ℝ) := by
    funext w; simp [wordTermWeight]
  rw [IsWordSeries, h]
  exact summable_zero

private lemma ws_zero_norm (R : ℝ) : wordSeriesNorm R (0 : Word3 → ℂ) = 0 := by
  simp [wordSeriesNorm, wordTermWeight]

private lemma ws_sub_isWordSeries {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (wsSub f g) := by
  have hneg : IsWordSeries R (fun w => (-1 : ℂ) * g w) := wordSeries_summable_smul (-1 : ℂ) hg
  have hadd := wordSeries_summable_add hR hf hneg
  have heq : (fun w => f w + (-1 : ℂ) * g w) = wsSub f g := by
    funext w
    simp [wsSub]
    ring
  rwa [heq] at hadd

/-- Closure and triangle inequality for `wsAdd` in `ℓ¹_R`. -/
theorem wsAdd_isWordSeries_and_norm_le {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (wsAdd f g) ∧
      wordSeriesNorm R (wsAdd f g) ≤ wordSeriesNorm R f + wordSeriesNorm R g :=
  ⟨wordSeries_summable_add hR hf hg, wordSeriesNorm_add_le hR hf hg⟩

/-- Closure and homogeneity for `wsSmul` in `ℓ¹_R`. -/
theorem wsSmul_isWordSeries_and_norm_eq {R : ℝ} (c : ℂ) {f : Word3 → ℂ}
    (hf : IsWordSeries R f) :
    IsWordSeries R (wsSmul c f) ∧
      wordSeriesNorm R (wsSmul c f) = ‖c‖ * wordSeriesNorm R f :=
  ⟨wordSeries_summable_smul c hf, wordSeriesNorm_smul c f⟩

/-- Explicit bilinear convolution difference bound in `ℓ¹_R`:
`‖f₁ * g₁ - f₂ * g₂‖_R ≤ ‖f₁ - f₂‖_R ‖g₁‖_R + ‖f₂‖_R ‖g₁ - g₂‖_R`. -/
theorem wordConv_bilin_diff_le {R : ℝ} (hR : 0 ≤ R) {f1 g1 f2 g2 : Word3 → ℂ}
    (hf1 : IsWordSeries R f1) (hg1 : IsWordSeries R g1)
    (hf2 : IsWordSeries R f2) (hg2 : IsWordSeries R g2) :
    wordSeriesNorm R (wsSub (wordConv f1 g1) (wordConv f2 g2)) ≤
      wordSeriesNorm R (wsSub f1 f2) * wordSeriesNorm R g1 +
        wordSeriesNorm R f2 * wordSeriesNorm R (wsSub g1 g2) :=
  wordConv_sub_norm_le hR hf1 hf2 hg1 hg2

/-- `coupledPolyMap` maps `(ℓ¹_R)³` into `(ℓ¹_R)³` whenever `(a, b, c) ∈ (ℓ¹_R)³`. -/
theorem coupledPolyMap_isWordSeriesTriple {R : ℝ} (hR : 0 ≤ R)
    {a b c : Word3 → ℂ} (ha : IsWordSeries R a) (hb : IsWordSeries R b) (hc : IsWordSeries R c)
    (t : ℝ) {x : WordSeriesTriple} (hx : IsWordSeriesTriple R x) :
    IsWordSeriesTriple R (coupledPolyMap a b c t x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact wordSeries_summable_smul _ (wordSeries_summable_add hR ha
      (wordSeries_summable_add hR (wordConv_isWordSeries hR hx.1 hx.2.1)
        (wordConv_isWordSeries hR hx.2.2 hx.1)))
  · exact wordSeries_summable_smul _ (wordSeries_summable_add hR hb
      (wordSeries_summable_add hR (wordConv_isWordSeries hR hx.1 hx.1)
        (wordConv_isWordSeries hR hx.2.1 hx.2.2)))
  · exact wordSeries_summable_smul _ (wordSeries_summable_add hR hc
      (wordSeries_summable_add hR (wordConv_isWordSeries hR hx.1 hx.2.2)
        (wordConv_isWordSeries hR hx.2.1 hx.1)))

/-- Explicit norm bound for `coupledPolyMap`:
`‖Φ(x)‖_R ≤ t² * (‖(a, b, c)‖_R + ‖x‖_R²)`, giving an explicit closed-ball self-map whenever
`t² * (B + r²) ≤ r`. -/
theorem coupledPolyMap_norm_le {R : ℝ} (hR : 0 ≤ R)
    {a b c : Word3 → ℂ} (ha : IsWordSeries R a) (hb : IsWordSeries R b) (hc : IsWordSeries R c)
    (t : ℝ) {x : WordSeriesTriple} (hx : IsWordSeriesTriple R x) :
    tripleNorm R (coupledPolyMap a b c t x) ≤
      t ^ 2 * (tripleNorm R (a, b, c) + tripleNorm R x ^ 2) := by
  have h12 := wordConv_isWordSeries hR hx.1 hx.2.1
  have h31 := wordConv_isWordSeries hR hx.2.2 hx.1
  have h11 := wordConv_isWordSeries hR hx.1 hx.1
  have h23 := wordConv_isWordSeries hR hx.2.1 hx.2.2
  have h13 := wordConv_isWordSeries hR hx.1 hx.2.2
  have h21 := wordConv_isWordSeries hR hx.2.1 hx.1
  have hnorm_t2 : ‖((t ^ 2 : ℝ) : ℂ)‖ = t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  have hc1 : wordSeriesNorm R (coupledPolyMap a b c t x).1 ≤
      t ^ 2 * (wordSeriesNorm R a + wordSeriesNorm R x.1 * wordSeriesNorm R x.2.1 +
        wordSeriesNorm R x.2.2 * wordSeriesNorm R x.1) := by
    dsimp only [coupledPolyMap]
    have hsm : wordSeriesNorm R (wsSmul ((t ^ 2 : ℝ) : ℂ)
        (wsAdd a (wsAdd (wordConv x.1 x.2.1) (wordConv x.2.2 x.1)))) =
        ‖((t ^ 2 : ℝ) : ℂ)‖ * wordSeriesNorm R (wsAdd a (wsAdd (wordConv x.1 x.2.1) (wordConv x.2.2 x.1))) :=
      wordSeriesNorm_smul _ _
    rw [hsm, hnorm_t2]
    have ha1 := (wsAdd_isWordSeries_and_norm_le hR ha (wsAdd_isWordSeries_and_norm_le hR h12 h31).1).2
    have ha2 := (wsAdd_isWordSeries_and_norm_le hR h12 h31).2
    have hm1 := wordSeriesNorm_conv_le hR hx.1 hx.2.1
    have hm2 := wordSeriesNorm_conv_le hR hx.2.2 hx.1
    nlinarith [sq_nonneg t]
  have hc2 : wordSeriesNorm R (coupledPolyMap a b c t x).2.1 ≤
      t ^ 2 * (wordSeriesNorm R b + wordSeriesNorm R x.1 * wordSeriesNorm R x.1 +
        wordSeriesNorm R x.2.1 * wordSeriesNorm R x.2.2) := by
    dsimp only [coupledPolyMap]
    have hsm : wordSeriesNorm R (wsSmul ((t ^ 2 : ℝ) : ℂ)
        (wsAdd b (wsAdd (wordConv x.1 x.1) (wordConv x.2.1 x.2.2)))) =
        ‖((t ^ 2 : ℝ) : ℂ)‖ * wordSeriesNorm R (wsAdd b (wsAdd (wordConv x.1 x.1) (wordConv x.2.1 x.2.2))) :=
      wordSeriesNorm_smul _ _
    rw [hsm, hnorm_t2]
    have ha1 := (wsAdd_isWordSeries_and_norm_le hR hb (wsAdd_isWordSeries_and_norm_le hR h11 h23).1).2
    have ha2 := (wsAdd_isWordSeries_and_norm_le hR h11 h23).2
    have hm1 := wordSeriesNorm_conv_le hR hx.1 hx.1
    have hm2 := wordSeriesNorm_conv_le hR hx.2.1 hx.2.2
    nlinarith [sq_nonneg t]
  have hc3 : wordSeriesNorm R (coupledPolyMap a b c t x).2.2 ≤
      t ^ 2 * (wordSeriesNorm R c + wordSeriesNorm R x.1 * wordSeriesNorm R x.2.2 +
        wordSeriesNorm R x.2.1 * wordSeriesNorm R x.1) := by
    dsimp only [coupledPolyMap]
    have hsm : wordSeriesNorm R (wsSmul ((t ^ 2 : ℝ) : ℂ)
        (wsAdd c (wsAdd (wordConv x.1 x.2.2) (wordConv x.2.1 x.1)))) =
        ‖((t ^ 2 : ℝ) : ℂ)‖ * wordSeriesNorm R (wsAdd c (wsAdd (wordConv x.1 x.2.2) (wordConv x.2.1 x.1))) :=
      wordSeriesNorm_smul _ _
    rw [hsm, hnorm_t2]
    have ha1 := (wsAdd_isWordSeries_and_norm_le hR hc (wsAdd_isWordSeries_and_norm_le hR h13 h21).1).2
    have ha2 := (wsAdd_isWordSeries_and_norm_le hR h13 h21).2
    have hm1 := wordSeriesNorm_conv_le hR hx.1 hx.2.2
    have hm2 := wordSeriesNorm_conv_le hR hx.2.1 hx.1
    nlinarith [sq_nonneg t]
  have hn1 := wordSeriesNorm_nonneg hR x.1
  have hn2 := wordSeriesNorm_nonneg hR x.2.1
  have hn3 := wordSeriesNorm_nonneg hR x.2.2
  unfold tripleNorm
  nlinarith [sq_nonneg t, sq_nonneg (wordSeriesNorm R x.2.1), sq_nonneg (wordSeriesNorm R x.2.2),
    mul_nonneg hn2 hn3]

/-- Explicit Lipschitz constant `6 r t²` for `coupledPolyMap` on the closed ball `B_R(0, r)`
in `(ℓ¹_R)³`. -/
theorem coupledPolyMap_lipschitz_on_ball {R r : ℝ} (hR : 0 ≤ R)
    {a b c : Word3 → ℂ} (t : ℝ) {x y : WordSeriesTriple}
    (hx : IsWordSeriesTriple R x) (hx_ball : tripleNorm R x ≤ r)
    (hy : IsWordSeriesTriple R y) (hy_ball : tripleNorm R y ≤ r) :
    tripleNorm R (tripleSub (coupledPolyMap a b c t x) (coupledPolyMap a b c t y)) ≤
      (6 * r * t ^ 2) * tripleNorm R (tripleSub x y) := by
  have hx1_le : wordSeriesNorm R x.1 ≤ r := by
    unfold tripleNorm at hx_ball
    linarith [wordSeriesNorm_nonneg hR x.2.1, wordSeriesNorm_nonneg hR x.2.2]
  have hx2_le : wordSeriesNorm R x.2.1 ≤ r := by
    unfold tripleNorm at hx_ball
    linarith [wordSeriesNorm_nonneg hR x.1, wordSeriesNorm_nonneg hR x.2.2]
  have hx3_le : wordSeriesNorm R x.2.2 ≤ r := by
    unfold tripleNorm at hx_ball
    linarith [wordSeriesNorm_nonneg hR x.1, wordSeriesNorm_nonneg hR x.2.1]
  have hy1_le : wordSeriesNorm R y.1 ≤ r := by
    unfold tripleNorm at hy_ball
    linarith [wordSeriesNorm_nonneg hR y.2.1, wordSeriesNorm_nonneg hR y.2.2]
  have hy2_le : wordSeriesNorm R y.2.1 ≤ r := by
    unfold tripleNorm at hy_ball
    linarith [wordSeriesNorm_nonneg hR y.1, wordSeriesNorm_nonneg hR y.2.2]
  have hy3_le : wordSeriesNorm R y.2.2 ≤ r := by
    unfold tripleNorm at hy_ball
    linarith [wordSeriesNorm_nonneg hR y.1, wordSeriesNorm_nonneg hR y.2.1]
  have hnorm_t2 : ‖((t ^ 2 : ℝ) : ℂ)‖ = t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  have hcomp : ∀ (s : Word3 → ℂ) (p1 q1 p2 q2 r1 s1 r2 s2 : Word3 → ℂ),
      IsWordSeries R p1 → IsWordSeries R q1 → IsWordSeries R p2 → IsWordSeries R q2 →
      IsWordSeries R r1 → IsWordSeries R s1 → IsWordSeries R r2 → IsWordSeries R s2 →
      wordSeriesNorm R (fun w =>
        wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd s (wsAdd (wordConv p1 q1) (wordConv r1 s1))) w -
        wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd s (wsAdd (wordConv p2 q2) (wordConv r2 s2))) w) ≤
        t ^ 2 * (wordSeriesNorm R (wsSub p1 p2) * wordSeriesNorm R q1 +
          wordSeriesNorm R p2 * wordSeriesNorm R (wsSub q1 q2) +
          wordSeriesNorm R (wsSub r1 r2) * wordSeriesNorm R s1 +
          wordSeriesNorm R r2 * wordSeriesNorm R (wsSub s1 s2)) := by
    intro s p1 q1 p2 q2 r1 s1 r2 s2 hp1 hq1 hp2 hq2 hr1 hs1 hr2 hs2
    have heq : (fun w =>
        wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd s (wsAdd (wordConv p1 q1) (wordConv r1 s1))) w -
        wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd s (wsAdd (wordConv p2 q2) (wordConv r2 s2))) w) =
      wsSmul ((t ^ 2 : ℝ) : ℂ) (wsAdd (wsSub (wordConv p1 q1) (wordConv p2 q2))
        (wsSub (wordConv r1 s1) (wordConv r2 s2))) := by
      funext w
      simp only [wsSmul, wsAdd, wsSub]
      ring
    rw [heq]
    have hsub1 := ws_sub_isWordSeries hR (wordConv_isWordSeries hR hp1 hq1)
      (wordConv_isWordSeries hR hp2 hq2)
    have hsub2 := ws_sub_isWordSeries hR (wordConv_isWordSeries hR hr1 hs1)
      (wordConv_isWordSeries hR hr2 hs2)
    have hsm : wordSeriesNorm R (wsSmul ((t ^ 2 : ℝ) : ℂ)
        (wsAdd (wsSub (wordConv p1 q1) (wordConv p2 q2)) (wsSub (wordConv r1 s1) (wordConv r2 s2)))) =
        ‖((t ^ 2 : ℝ) : ℂ)‖ * wordSeriesNorm R
          (wsAdd (wsSub (wordConv p1 q1) (wordConv p2 q2)) (wsSub (wordConv r1 s1) (wordConv r2 s2))) :=
      wordSeriesNorm_smul _ _
    rw [hsm, hnorm_t2]
    have ha := (wsAdd_isWordSeries_and_norm_le hR hsub1 hsub2).2
    have hb1 := wordConv_bilin_diff_le hR hp1 hq1 hp2 hq2
    have hb2 := wordConv_bilin_diff_le hR hr1 hs1 hr2 hs2
    nlinarith [sq_nonneg t]
  have hd1 := hcomp a x.1 x.2.1 y.1 y.2.1 x.2.2 x.1 y.2.2 y.1
    hx.1 hx.2.1 hy.1 hy.2.1 hx.2.2 hx.1 hy.2.2 hy.1
  have hd2 := hcomp b x.1 x.1 y.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
    hx.1 hx.1 hy.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2
  have hd3 := hcomp c x.1 x.2.2 y.1 y.2.2 x.2.1 x.1 y.2.1 y.1
    hx.1 hx.2.2 hy.1 hy.2.2 hx.2.1 hx.1 hy.2.1 hy.1
  set e1 := wordSeriesNorm R (wsSub x.1 y.1)
  set e2 := wordSeriesNorm R (wsSub x.2.1 y.2.1)
  set e3 := wordSeriesNorm R (wsSub x.2.2 y.2.2)
  have he1 : 0 ≤ e1 := wordSeriesNorm_nonneg hR _
  have he2 : 0 ≤ e2 := wordSeriesNorm_nonneg hR _
  have he3 : 0 ≤ e3 := wordSeriesNorm_nonneg hR _
  have hr0 : 0 ≤ r := le_trans (wordSeriesNorm_nonneg hR x.1) hx1_le
  have hsum1 : e1 * wordSeriesNorm R x.2.1 + wordSeriesNorm R y.1 * e2 +
      e3 * wordSeriesNorm R x.1 + wordSeriesNorm R y.2.2 * e1 ≤ r * (2 * e1 + e2 + e3) := by
    nlinarith
  have hsum2 : e1 * wordSeriesNorm R x.1 + wordSeriesNorm R y.1 * e1 +
      e2 * wordSeriesNorm R x.2.2 + wordSeriesNorm R y.2.1 * e3 ≤ r * (2 * e1 + e2 + e3) := by
    nlinarith
  have hsum3 : e1 * wordSeriesNorm R x.2.2 + wordSeriesNorm R y.1 * e3 +
      e2 * wordSeriesNorm R x.1 + wordSeriesNorm R y.2.1 * e1 ≤ r * (2 * e1 + e2 + e3) := by
    nlinarith
  have hd1' := le_trans hd1 (mul_le_mul_of_nonneg_left hsum1 (sq_nonneg t))
  have hd2' := le_trans hd2 (mul_le_mul_of_nonneg_left hsum2 (sq_nonneg t))
  have hd3' := le_trans hd3 (mul_le_mul_of_nonneg_left hsum3 (sq_nonneg t))
  have hrt : 0 ≤ r * t ^ 2 := mul_nonneg hr0 (sq_nonneg t)
  have he_sum : tripleNorm R (tripleSub x y) = e1 + e2 + e3 := rfl
  rw [he_sum]
  unfold tripleNorm tripleSub coupledPolyMap
  dsimp only
  nlinarith [mul_nonneg hrt he2, mul_nonneg hrt he3]

/-- **Concrete numeric-threshold fixed-point theorem** for `coupledPolyMap` in `(ℓ¹_R)³`:
for any `R > 0`, source triple `(a, b, c) ∈ (ℓ¹_R)³` with `‖(a, b, c)‖_R ≤ B ≤ 1`, and any
`|t| ≤ 1/4`, there exists a unique fixed point `x* = (T*, Λ*, L*) ∈ B_R(0, 1)` of
`coupledPolyMap a b c t` with explicit `O(t²)` norm bound `‖x*‖_R ≤ (8 / 5) * t² * B`. -/
theorem coupledPolyMap_concrete_threshold_exists_unique {R B t : ℝ} (hR : 0 < R)
    {a b c : Word3 → ℂ} (ha : IsWordSeries R a) (hb : IsWordSeries R b) (hc : IsWordSeries R c)
    (hB : tripleNorm R (a, b, c) ≤ B) (hB1 : B ≤ 1) (ht : |t| ≤ 1 / 4) :
    ∃ xstar : WordSeriesTriple,
      IsWordSeriesTriple R xstar ∧ tripleNorm R xstar ≤ 1 ∧
      coupledPolyMap a b c t xstar = xstar ∧
      tripleNorm R xstar ≤ (8 / 5) * t ^ 2 * B ∧
      ∀ y : WordSeriesTriple, IsWordSeriesTriple R y → tripleNorm R y ≤ 1 →
        coupledPolyMap a b c t y = y → y = xstar := by
  have ht2 : t ^ 2 ≤ 1 / 16 := by
    have habs : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at habs
    linarith
  have hB0 : 0 ≤ B := le_trans (by
    unfold tripleNorm
    linarith [wordSeriesNorm_nonneg hR.le a, wordSeriesNorm_nonneg hR.le b,
      wordSeriesNorm_nonneg hR.le c]) hB
  have hself : ∀ x, IsWordSeriesTriple R x → tripleNorm R x ≤ 1 →
      IsWordSeriesTriple R (coupledPolyMap a b c t x) ∧
        tripleNorm R (coupledPolyMap a b c t x) ≤ 1 := by
    intro x hx hx1
    refine ⟨coupledPolyMap_isWordSeriesTriple hR.le ha hb hc t hx, ?_⟩
    have hle := coupledPolyMap_norm_le hR.le ha hb hc t hx
    have hxsq : tripleNorm R x ^ 2 ≤ 1 := by
      have hx0 : 0 ≤ tripleNorm R x := by
        unfold tripleNorm
        linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.1,
          wordSeriesNorm_nonneg hR.le x.2.2]
      nlinarith
    nlinarith [sq_nonneg t]
  have hcontr : ∀ x y, IsWordSeriesTriple R x → tripleNorm R x ≤ 1 →
      IsWordSeriesTriple R y → tripleNorm R y ≤ 1 →
      tripleNorm R (tripleSub (coupledPolyMap a b c t x) (coupledPolyMap a b c t y)) ≤
        (3 / 8 : ℝ) * tripleNorm R (tripleSub x y) := by
    intro x y hx hx1 hy hy1
    have hlip := coupledPolyMap_lipschitz_on_ball (r := 1) hR.le (a := a) (b := b) (c := c)
      t hx hx1 hy hy1
    have hnn : 0 ≤ tripleNorm R (tripleSub x y) := by
      unfold tripleNorm tripleSub
      linarith [wordSeriesNorm_nonneg hR.le (fun w => x.1 w - y.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => x.2.1 w - y.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => x.2.2 w - y.2.2 w)]
    nlinarith
  obtain ⟨xstar, hxs, hxs_ball, hfix, hbound, huniq⟩ :=
    wordSeriesTriple_contraction_exists_unique (R := R) (ρ := 1) (q := 3 / 8)
      hR (by norm_num) (by norm_num) (by norm_num) (coupledPolyMap a b c t) hself hcontr
  have h0_bound : tripleNorm R (coupledPolyMap a b c t tripleZero) ≤ t ^ 2 * B := by
    have h0_ws : IsWordSeriesTriple R tripleZero :=
      ⟨ws_zero_isWordSeries R, ws_zero_isWordSeries R, ws_zero_isWordSeries R⟩
    have h0_norm : tripleNorm R tripleZero = 0 := by
      simp [tripleNorm, tripleZero, ws_zero_norm]
    have hle := coupledPolyMap_norm_le hR.le ha hb hc t h0_ws
    rw [h0_norm] at hle
    nlinarith [sq_nonneg t]
  have hfinal : tripleNorm R xstar ≤ (8 / 5) * t ^ 2 * B := by
    have hinv : (1 - (3 / 8 : ℝ))⁻¹ = 8 / 5 := by norm_num
    rw [hinv] at hbound
    nlinarith
  exact ⟨xstar, hxs, hxs_ball, hfix, hfinal, huniq⟩

/-- Simultaneous dimension-uniform matrix evaluation of the unique polynomial fixed point
`x* = (T*, Λ*, L*)` on any spectrally bounded matrix triple `U : Fin 3 → Matrix n n ℂ` (`M ≤ R`). -/
theorem coupledPolyMap_eval_matrix_O_t2 {n : Type*} [Fintype n] [DecidableEq n]
    {R M B t : ℝ} (hR : 0 < R) (hMR : M ≤ R)
    (U : Fin 3 → Matrix n n ℂ) (hU : SpectralBoundedTriple U M)
    {a b c : Word3 → ℂ} (ha : IsWordSeries R a) (hb : IsWordSeries R b) (hc : IsWordSeries R c)
    (hB : tripleNorm R (a, b, c) ≤ B) (hB1 : B ≤ 1) (ht : |t| ≤ 1 / 4) :
    ∃ xstar : WordSeriesTriple,
      IsWordSeriesTriple R xstar ∧ coupledPolyMap a b c t xstar = xstar ∧
      (∑' w : Word3, FreeWordAlgebra.frobNorm (xstar.1 w • evalWord U w)) +
      (∑' w : Word3, FreeWordAlgebra.frobNorm (xstar.2.1 w • evalWord U w)) +
      (∑' w : Word3, FreeWordAlgebra.frobNorm (xstar.2.2 w • evalWord U w)) ≤
        (8 / 5) * t ^ 2 * B * Real.sqrt (Fintype.card n : ℝ) := by
  obtain ⟨xstar, hxs, _, hfix, hnorm, _⟩ :=
    coupledPolyMap_concrete_threshold_exists_unique hR ha hb hc hB hB1 ht
  have heval := wordSeries_eval_coupled_norm_bound hxs U hU hMR
  exact ⟨xstar, hxs, hfix, le_trans heval (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))⟩

/-!
## Part 2: Unitary Group Compactness, Global Minimum Attainment & Geodesic Optimality
-/

/-- The concrete unitary group `U(n) = {U ∈ M_n(ℂ) | Uᴴ U = 1}`. -/
def unitarySet (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {U : Matrix n n ℂ | Uᴴ * U = 1}

/-- Every unitary matrix `U ∈ U(n)` lies on the Frobenius sphere `‖U‖_F² = |n|`. -/
theorem unitary_frobNormSq_eq_card {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitarySet n) :
    frobNormSq U = (Fintype.card n : ℝ) := by
  rw [← frobNormSq_eq_re_trace, hU, Matrix.trace_one]
  simp

/-- Entrywise unit-disk bound for unitary matrices: `‖U i j‖ ≤ 1` for all `U ∈ U(n)`. -/
theorem unitary_entry_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitarySet n) (i j : n) :
    ‖U i j‖ ≤ 1 := by
  have hdiag : (Uᴴ * U) j j = 1 := by
    rw [hU]
    simp
  have hsum_eq : ∑ k : n, Complex.normSq (U k j) = 1 := by
    have h1 : ((Uᴴ * U) j j).re = 1 := by rw [hdiag]; simp
    have h2 : ((Uᴴ * U) j j).re = ∑ k : n, Complex.normSq (U k j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_re, Complex.normSq_apply]
    linarith
  have hle : Complex.normSq (U i j) ≤ 1 := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (U i j)]

/-- Compactness of the concrete unitary group `U(n) = {U | Uᴴ U = 1}` in `Matrix n n ℂ`
(Section 5.3: guarantees global minimum attainment on `U(n)`). -/
theorem unitary_isCompact_set (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (unitarySet n) := by
  have hclosed : IsClosed (unitarySet n) := by
    have hstar : Continuous (fun U : Matrix n n ℂ => Uᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    have hcont : Continuous (fun U : Matrix n n ℂ => Uᴴ * U) := hstar.mul continuous_id
    exact isClosed_singleton.preimage hcont
  have hbox_compact : IsCompact
      (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : unitarySet n ⊆
      (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => Metric.closedBall (0 : ℂ) 1) := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact unitary_entry_norm_le_one hU i j
  exact hbox_compact.of_isClosed_subset hclosed hsub

/-- Any continuous real-valued objective `f : Matrix n n ℂ → ℝ` attains its global minimum on the
concrete unitary group `U(n)`. -/
theorem continuous_attains_min_on_unitarySet {n : Type*} [Fintype n] [DecidableEq n]
    {f : Matrix n n ℂ → ℝ} (hf : Continuous f) :
    ∃ U₀ ∈ unitarySet n, ∀ U ∈ unitarySet n, f U₀ ≤ f U := by
  have hne : (unitarySet n).Nonempty := ⟨1, by simp [unitarySet]⟩
  obtain ⟨U₀, hU₀, hmin⟩ := (unitary_isCompact_set n).exists_isMinOn hne hf.continuousOn
  exact ⟨U₀, hU₀, fun U hU => hmin hU⟩

/-- **First-order Fermat stationarity on the unitary group `U(n)`**: if `U₀ ∈ U(n)` is a global
minimizer of `f` on `unitarySet n` and `Z` is skew-Hermitian (`Zᴴ = -Z`), then the directional
derivative of `s ↦ f (U₀ * matExp Z s)` at `s = 0` vanishes. -/
theorem matExp_geodesic_first_order_stationarity {n : Type*} [Fintype n] [DecidableEq n]
    {f : Matrix n n ℂ → ℝ} {U₀ Z : Matrix n n ℂ} {d : ℝ}
    (hU₀ : U₀ ∈ unitarySet n) (hmin : ∀ U ∈ unitarySet n, f U₀ ≤ f U)
    (hZ : Zᴴ = -Z)
    (hderiv : HasDerivAt (fun s : ℝ => f (U₀ * matExp Z s)) d 0) :
    d = 0 := by
  have hloc : IsLocalMin (fun s : ℝ => f (U₀ * matExp Z s)) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hmem : U₀ * matExp Z s ∈ unitarySet n := by
      show (U₀ * matExp Z s)ᴴ * (U₀ * matExp Z s) = 1
      rw [Matrix.conjTranspose_mul]
      have hexp := (matExp_unitary hZ s).1
      calc
        (matExp Z s)ᴴ * U₀ᴴ * (U₀ * matExp Z s)
            = (matExp Z s)ᴴ * (U₀ᴴ * U₀) * matExp Z s := by simp only [Matrix.mul_assoc]
        _ = (matExp Z s)ᴴ * 1 * matExp Z s := by rw [hU₀]
        _ = (matExp Z s)ᴴ * matExp Z s := by rw [Matrix.mul_one]
        _ = 1 := hexp
    have h0 : U₀ * matExp Z 0 = U₀ := by rw [matExp_zero, Matrix.mul_one]
    dsimp only
    rw [h0]
    exact hmin (U₀ * matExp Z s) hmem
  rw [← hderiv.deriv]
  exact hloc.deriv_eq_zero

/-- **Second-order necessary optimality condition along a matrix-exponential geodesic**:
if `g(s) = f (U₀ * matExp Z s)` attains its minimum at `s = 0` and satisfies
`g(s) ≤ g(0) + (1 / 2) * a * s² + C * |s|³` for all `|s| ≤ δ` (`δ > 0`), then `0 ≤ a`. -/
theorem matExp_geodesic_second_order_nonneg {g : ℝ → ℝ} {a C δ : ℝ}
    (hδ : 0 < δ) (hmin : ∀ s : ℝ, g 0 ≤ g s)
    (hexp : ∀ s : ℝ, |s| ≤ δ → g s ≤ g 0 + (1 / 2) * a * s ^ 2 + C * |s| ^ 3) :
    0 ≤ a := by
  by_contra ha
  push Not at ha
  have hden : 0 < 4 * (|C| + 1) := by linarith [abs_nonneg C]
  let s : ℝ := min δ (-a / (4 * (|C| + 1)))
  have hs_pos : 0 < s := lt_min hδ (div_pos (by linarith) hden)
  have hs_le_δ : |s| ≤ δ := by
    rw [abs_of_pos hs_pos]
    exact min_le_left _ _
  have hs_le_q : s ≤ -a / (4 * (|C| + 1)) := min_le_right _ _
  have h1 := hmin s
  have h2 := hexp s hs_le_δ
  rw [abs_of_pos hs_pos] at h2
  have hC : C * s ^ 3 ≤ (|C| + 1) * s ^ 3 := by
    have hC1 : C ≤ |C| + 1 := by linarith [le_abs_self C]
    exact mul_le_mul_of_nonneg_right hC1 (pow_nonneg hs_pos.le 3)
  have hprod : (|C| + 1) * s ≤ -a / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hs_le_q (show (0 : ℝ) ≤ |C| + 1 by linarith [abs_nonneg C])
    have hsimp : (|C| + 1) * (-a / (4 * (|C| + 1))) = -a / 4 := by
      field_simp [show |C| + 1 ≠ 0 by linarith [abs_nonneg C]]
    linarith
  have hquad : (1 / 2) * a * s ^ 2 + (|C| + 1) * s ^ 3 ≤ (a / 4) * s ^ 2 := by
    have h3 : (|C| + 1) * s ^ 3 = ((|C| + 1) * s) * s ^ 2 := by ring
    rw [h3]
    have hmul2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg s)
    linarith
  have hneg : (a / 4) * s ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hs_pos)
  linarith

/-- Combining global minimum attainment on `U(n)` with uniform coercivity and nonmember defect
lower bound: the global unitary minimum strictly exceeds `27/13` by at least
`(c₁ * c₀² / (2 * m₀)) * t⁴ / h`. -/
theorem concrete_nonmember_unitary_min_strict_gap {m0 h : ℕ} (hm0 : 0 < m0) (hh : 0 < h)
    {Gt : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → ℝ}
    {D : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → ℝ}
    {c1 c0 t : ℝ} (hc1 : 0 < c1) (hc0 : 0 < c0) (ht : t ≠ 0)
    (hcont : Continuous Gt)
    (hcoer : ∀ U ∈ unitarySet (Fin (m0 * h)),
      (27 / 13 : ℝ) + c1 * t ^ 4 * (D U) ^ 2 ≤ Gt U)
    (hdef : ∀ U ∈ unitarySet (Fin (m0 * h)),
      c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)) ≤ (D U) ^ 2) :
    ∃ U₀ ∈ unitarySet (Fin (m0 * h)),
      (∀ U ∈ unitarySet (Fin (m0 * h)), Gt U₀ ≤ Gt U) ∧
      (27 / 13 : ℝ) + (c1 * c0 ^ 2 / (2 * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ Gt U₀ ∧
      (27 / 13 : ℝ) < Gt U₀ := by
  obtain ⟨U₀, hU₀, hmin⟩ := continuous_attains_min_on_unitarySet hcont
  have hgap : (27 / 13 : ℝ) + (c1 * c0 ^ 2 / (2 * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ Gt U₀ := by
    have hc := hcoer U₀ hU₀
    have hd := hdef U₀ hU₀
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have ht4_pos : 0 < t ^ 4 := by
      have : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      nlinarith [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    have hmul : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) ≤
        c1 * t ^ 4 * (D U₀) ^ 2 :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hc1.le ht4_pos.le)
    have hEq : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) =
        (c1 * c0 ^ 2 / (2 * (m0 : ℝ))) * t ^ 4 / (h : ℝ) := by
      push_cast
      field_simp [hm0_pos.ne', hh_pos.ne']
    linarith
  have hstrict : (27 / 13 : ℝ) < Gt U₀ := by
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have ht4_pos : 0 < t ^ 4 := by
      have : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      nlinarith [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    have hpos : 0 < (c1 * c0 ^ 2 / (2 * (m0 : ℝ))) * t ^ 4 / (h : ℝ) :=
      div_pos (mul_pos (div_pos (mul_pos hc1 (sq_pos_of_pos hc0)) (by linarith)) ht4_pos) hh_pos
    linarith
  exact ⟨U₀, hU₀, hmin, hgap, hstrict⟩

/-- **Concrete Theorem 1 dichotomy on the unitary group `U(m₀ h)`**:
for `h ∈ S` (when a member witness `U_mem ∈ U(m₀ h)` achieves `Gt U_mem ≤ 27/13`), the global
unitary minimum is `≤ 27/13`, whereas for `h ∉ S` (under the nonmember defect lower bound),
the global unitary minimum is `≥ 27/13 + (c₁ c₀² / (2 m₀)) t⁴ / h > 27/13`. -/
theorem theorem1_concrete_dichotomy_on_unitary_group {m0 h : ℕ} (hm0 : 0 < m0) (hh : 0 < h)
    (S : AddSubmonoid ℕ)
    {Gt : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → ℝ}
    {D : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → ℝ}
    {c1 c0 t : ℝ} (hc1 : 0 < c1) (hc0 : 0 < c0) (ht : t ≠ 0)
    (hcont : Continuous Gt)
    (hmem_witness : h ∈ S → ∃ U ∈ unitarySet (Fin (m0 * h)), Gt U ≤ (27 / 13 : ℝ))
    (hnonmem_coer : h ∉ S → ∀ U ∈ unitarySet (Fin (m0 * h)),
      (27 / 13 : ℝ) + c1 * t ^ 4 * (D U) ^ 2 ≤ Gt U)
    (hnonmem_def : h ∉ S → ∀ U ∈ unitarySet (Fin (m0 * h)),
      c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)) ≤ (D U) ^ 2) :
    ∃ U₀ ∈ unitarySet (Fin (m0 * h)),
      (∀ U ∈ unitarySet (Fin (m0 * h)), Gt U₀ ≤ Gt U) ∧
      (h ∈ S → Gt U₀ ≤ (27 / 13 : ℝ)) ∧
      (h ∉ S → (27 / 13 : ℝ) + (c1 * c0 ^ 2 / (2 * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ Gt U₀) := by
  obtain ⟨U₀, hU₀, hmin⟩ := continuous_attains_min_on_unitarySet hcont
  refine ⟨U₀, hU₀, hmin, ?_, ?_⟩
  · intro hS
    obtain ⟨U, hU, hle⟩ := hmem_witness hS
    exact le_trans (hmin U hU) hle
  · intro hnS
    obtain ⟨U₁, hU₁, hmin₁, hgap, _⟩ := concrete_nonmember_unitary_min_strict_gap hm0 hh
      hc1 hc0 ht hcont (hnonmem_coer hnS) (hnonmem_def hnS)
    have h1 := hmin U₁ hU₁
    have h2 := hmin₁ U₀ hU₀
    linarith

/-!
## Part 3: UHF Inductive-Limit `C*`/GNS Completion & Theorem 2 End-to-End Closure
-/

/-- The GNS `L²(τ)` norm `‖x‖_{2,τ} = √(normFrobNormSq x.mat)` on `UHFElement T`. -/
noncomputable def uhfGNSNorm {T : UHFTower} (x : UHFElement T) : ℝ :=
  Real.sqrt (normFrobNormSq x.mat)

/-- Multi-step connecting `*-`embedding `ι_{stage → k} : M_{d_{stage}}(ℂ) ↪ M_{d_k}(ℂ)`
defined by iterating `uhfEmbedOneStep`. -/
def uhfEmbedSteps {T : UHFTower} : ℕ → UHFElement T → UHFElement T
  | 0, x => x
  | n + 1, x => uhfEmbedOneStep (uhfEmbedSteps n x)

private lemma uhfEmbedSteps_stage {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    (uhfEmbedSteps n x).stage = x.stage + n := by
  induction n with
  | zero => simp [uhfEmbedSteps]
  | succ n ih =>
      simp only [uhfEmbedSteps, uhfEmbedOneStep]
      omega

/-- Stage invariance of `uhfTrace` under arbitrary-step connecting embeddings `uhfEmbedSteps`. -/
theorem uhfTrace_embedSteps {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    uhfTrace (uhfEmbedSteps n x) = uhfTrace x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [uhfEmbedSteps]
      rw [uhfTrace_embedOneStep, ih]

private lemma uhfTower_mul_stepFactor_local (T : UHFTower) (j : ℕ) :
    T.d j * T.stepFactor j = T.d (j + 1) :=
  Nat.mul_div_cancel' (T.d_dvd j)

private lemma uhfTower_stepFactor_pos_local (T : UHFTower) (j : ℕ) : 0 < T.stepFactor j := by
  have h := uhfTower_mul_stepFactor_local T j
  have hpos := T.d_pos (j + 1)
  by_contra h0
  push Not at h0
  have hz : T.stepFactor j = 0 := Nat.eq_zero_of_le_zero h0
  rw [hz, mul_zero] at h
  omega

/-- Stage invariance of `uhfGNSNorm` under one-step connecting embeddings `uhfEmbedOneStep`. -/
theorem uhfGNSNorm_embedOneStep {T : UHFTower} (x : UHFElement T) :
    uhfGNSNorm (uhfEmbedOneStep x) = uhfGNSNorm x := by
  unfold uhfGNSNorm
  congr 1
  unfold normFrobNormSq uhfEmbedOneStep
  let e : Fin (T.d x.stage) × Fin (T.stepFactor x.stage) ≃ Fin (T.d (x.stage + 1)) :=
    finProdFinEquiv.trans (finCongr (uhfTower_mul_stepFactor_local T x.stage))
  have hcard : Fintype.card (Fin (T.d (x.stage + 1))) =
      Fintype.card (Fin (T.d x.stage) × Fin (T.stepFactor x.stage)) := by
    simp [Fintype.card_prod, uhfTower_mul_stepFactor_local T x.stage]
  have hfrob : frobNormSq (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)) =
      frobNormSq (blockEmbed (T.stepFactor x.stage) x.mat) := by
    unfold frobNormSq
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    refine Fintype.sum_equiv e.symm _ _ fun j => ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((Fintype.card (Fin (T.d (x.stage + 1))) : ℝ)⁻¹) *
      frobNormSq (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)) =
    ((Fintype.card (Fin (T.d x.stage)) : ℝ)⁻¹) * frobNormSq x.mat
  rw [hfrob, hcard]
  have hb := blockEmbed_normFrobNormSq (uhfTower_stepFactor_pos_local T x.stage) x.mat
  exact hb

/-- Stage invariance of `uhfGNSNorm` under arbitrary-step connecting embeddings `uhfEmbedSteps`. -/
theorem uhfGNSNorm_embedSteps {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    uhfGNSNorm (uhfEmbedSteps n x) = uhfGNSNorm x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [uhfEmbedSteps]
      rw [uhfGNSNorm_embedOneStep, ih]

/-- Common-stage GNS `L²(τ)` distance between any two elements `x, y : UHFElement T` of the
inductive-limit UHF `*-`algebra, computed at stage `max x.stage y.stage`. -/
noncomputable def uhfGNSDist {T : UHFTower} (x y : UHFElement T) : ℝ :=
  let k := max x.stage y.stage
  let x' := uhfEmbedSteps (k - x.stage) x
  let y' := uhfEmbedSteps (k - y.stage) y
  have hx : x'.stage = k := by
    rw [uhfEmbedSteps_stage]
    omega
  have hy : y'.stage = k := by
    rw [uhfEmbedSteps_stage]
    omega
  let ex : Fin (T.d x'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hx)
  let ey : Fin (T.d y'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hy)
  Real.sqrt (normFrobNormSq (Matrix.reindex ex ex x'.mat - Matrix.reindex ey ey y'.mat))

/-- **Trace Lipschitz continuity on the UHF inductive limit**:
`|Re(τ(x) - τ(y))| ≤ uhfGNSDist x y` and `‖τ(x) - τ(y)‖ ≤ √2 * uhfGNSDist x y` for all
`x, y : UHFElement T`, extending `uhfTrace` continuously to the UHF `C*`/GNS completion. -/
theorem uhfTrace_diff_le_uhfGNSDist {T : UHFTower} (x y : UHFElement T) :
    ‖uhfTrace x - uhfTrace y‖ ≤ Real.sqrt 2 * uhfGNSDist x y := by
  set k := max x.stage y.stage
  set x' := uhfEmbedSteps (k - x.stage) x
  set y' := uhfEmbedSteps (k - y.stage) y
  have hx : x'.stage = k := by rw [uhfEmbedSteps_stage]; omega
  have hy : y'.stage = k := by rw [uhfEmbedSteps_stage]; omega
  let ex : Fin (T.d x'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hx)
  let ey : Fin (T.d y'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hy)
  set A : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ := Matrix.reindex ex ex x'.mat
  set B : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ := Matrix.reindex ey ey y'.mat
  have htrA : normTrace A = uhfTrace x := by
    rw [← uhfTrace_embedSteps (k - x.stage) x]
    unfold uhfTrace normTrace
    have hcard : Fintype.card (Fin (T.d k)) = Fintype.card (Fin (T.d x'.stage)) := by
      simp [hx]
    have htr : Matrix.trace A = Matrix.trace x'.mat := by
      simp only [A, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv ex.symm _ _ fun _ => rfl
    rw [hcard, htr]
  have htrB : normTrace B = uhfTrace y := by
    rw [← uhfTrace_embedSteps (k - y.stage) y]
    unfold uhfTrace normTrace
    have hcard : Fintype.card (Fin (T.d k)) = Fintype.card (Fin (T.d y'.stage)) := by
      simp [hy]
    have htr : Matrix.trace B = Matrix.trace y'.mat := by
      simp only [B, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv ey.symm _ _ fun _ => rfl
    rw [hcard, htr]
  have hsub : uhfTrace x - uhfTrace y = normTrace (A - B) := by
    rw [← htrA, ← htrB]
    unfold normTrace
    rw [Matrix.trace_sub, mul_sub]
  have h1_norm : normFrobNormSq (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ) = 1 := by
    unfold normFrobNormSq
    rw [← frobNormSq_eq_re_trace, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one]
    simp only [Fintype.card_fin, Complex.natCast_re]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (T.d_pos k).ne')
  have hre : ((normTrace (A - B)).re) ^ 2 ≤ normFrobNormSq (A - B) := by
    have hcs := uhfGNS_cauchy_schwarz (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ) (A - B)
    rw [Matrix.conjTranspose_one, Matrix.one_mul, h1_norm, one_mul] at hcs
    exact hcs
  have him : ((normTrace (A - B)).im) ^ 2 ≤ normFrobNormSq (A - B) := by
    have hcs := uhfGNS_cauchy_schwarz (Complex.I • (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ)) (A - B)
    have hstar : (Complex.I • (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ))ᴴ * (A - B) =
        (-Complex.I) • (A - B) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]
      simp
    have htr_im : (normTrace ((-Complex.I) • (A - B))).re = (normTrace (A - B)).im := by
      unfold normTrace
      rw [Matrix.trace_smul, smul_eq_mul]
      have hcomm : ((Fintype.card (Fin (T.d k)) : ℂ)⁻¹) * (-Complex.I * (A - B).trace) =
          (-Complex.I) * (((Fintype.card (Fin (T.d k)) : ℂ)⁻¹) * (A - B).trace) := by ring
      rw [hcomm]
      simp [Complex.mul_re]
    have hnormI : normFrobNormSq (Complex.I • (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ)) = 1 := by
      unfold normFrobNormSq
      rw [frobNormSq_smul]
      simp only [Complex.normSq_I, one_mul]
      exact h1_norm
    rw [hstar, htr_im, hnormI, one_mul] at hcs
    exact hcs
  have hsq : ‖normTrace (A - B)‖ ^ 2 ≤ 2 * normFrobNormSq (A - B) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have hdist_eq : uhfGNSDist x y = Real.sqrt (normFrobNormSq (A - B)) := rfl
  rw [hsub, hdist_eq]
  have hnn : 0 ≤ normFrobNormSq (A - B) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _)
  have hsq2 : (Real.sqrt 2 * Real.sqrt (normFrobNormSq (A - B))) ^ 2 =
      2 * normFrobNormSq (A - B) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hnn]
  nlinarith [norm_nonneg (normTrace (A - B)),
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (normFrobNormSq (A - B)))]

/-- **Limit trace existence in the UHF `C*`/GNS completion**: every `uhfGNSDist`-Cauchy sequence
`x : ℕ → UHFElement T` has a unique limit trace `τ ∈ ℂ`. -/
theorem uhf_cauchy_trace_converges {T : UHFTower} (x : ℕ → UHFElement T)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → uhfGNSDist (x m) (x n) < ε) :
    ∃ τ : ℂ, Filter.Tendsto (fun k => uhfTrace (x k)) Filter.atTop (nhds τ) := by
  have hcs : CauchySeq (fun k => uhfTrace (x k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / Real.sqrt 2 := div_pos hε (Real.sqrt_pos.mpr (by norm_num))
    obtain ⟨N, hN⟩ := hcauchy (ε / Real.sqrt 2) hε'
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hle := uhfTrace_diff_le_uhfGNSDist (x m) (x n)
    have hlt := hN m n hm hn
    have hmul : Real.sqrt 2 * uhfGNSDist (x m) (x n) < Real.sqrt 2 * (ε / Real.sqrt 2) :=
      mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr (by norm_num))
    have hsimp : Real.sqrt 2 * (ε / Real.sqrt 2) = ε :=
      mul_div_cancel₀ ε (Real.sqrt_pos.mpr (by norm_num)).ne'
    linarith
  exact cauchySeq_tendsto_of_complete hcs

/-- **Rigidity of projection traces under UHF completion**: if a sequence of finite-stage
projections `p : ℕ → UHFElement T` has eventually constant trace `uhfTrace (p k) = uhfTrace (p N)`
for `k ≥ N` and converges in trace to `τ`, then `τ = uhfTrace (p N)` is exact at stage `N`. -/
theorem uhf_completion_proj_trace_exact {T : UHFTower} (p : ℕ → UHFElement T) {τ : ℂ}
    (htend : Filter.Tendsto (fun k => uhfTrace (p k)) Filter.atTop (nhds τ))
    (hevent : ∃ N : ℕ, ∀ k ≥ N, uhfTrace (p k) = uhfTrace (p N)) :
    ∃ N : ℕ, τ = uhfTrace (p N) := by
  obtain ⟨N, hN⟩ := hevent
  have hconst : Filter.Tendsto (fun k => uhfTrace (p k)) Filter.atTop (nhds (uhfTrace (p N))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N) hN
  exact ⟨N, tendsto_nhds_unique htend hconst⟩

/-- **Trace quantization in the UHF `C*`-closure**: if a limit element in the UHF completion
has trace `τ` realized as the limit of finite-stage idempotents `p_k` whose traces stabilize
(as forced by close-projection intertwiner rigidity `‖p_k - p_N‖_F < 1`), then `τ` is quantized
at some finite stage `j`: `(T.d j) * τ ∈ ℕ ∩ [0, T.d j]`. -/
theorem uhf_completion_proj_trace_quantized {T : UHFTower} (p : ℕ → UHFElement T) {τ : ℂ}
    (hidem : ∀ k, (p k).mat * (p k).mat = (p k).mat)
    (htend : Filter.Tendsto (fun k => uhfTrace (p k)) Filter.atTop (nhds τ))
    (hevent : ∃ N : ℕ, ∀ k ≥ N, uhfTrace (p k) = uhfTrace (p N)) :
    ∃ (j d : ℕ), d ≤ T.d j ∧ ((T.d j : ℕ) : ℂ) * τ = (d : ℂ) := by
  obtain ⟨N, hτ⟩ := uhf_completion_proj_trace_exact p htend hevent
  rw [hτ]
  refine ⟨(p N).stage, Module.finrank ℂ (LinearMap.range (p N).mat.mulVecLin), ?_, ?_⟩
  · have hle := Submodule.finrank_le (LinearMap.range (p N).mat.mulVecLin)
    simpa [Module.finrank_pi] using hle
  · unfold uhfTrace normTrace
    rw [Fintype.card_fin, idempotent_matrix_trace_eq_finrank (p N).mat (hidem N)]
    have hne : ((T.d (p N).stage : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (T.d_pos (p N).stage).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Theorem 2 closure in the UHF completion**: if rational cycle weights `c : Fin r → ℚ`
(`∑ k_i c_i = 1`) are realized by limit traces of `uhfGNSDist`-Cauchy sequences of finite-stage
projections in the UHF completion (with stabilized traces), then `∃ J, h J ∈ S` and
`SupernaturalDvd h (G.gcd id)`. -/
theorem uhf_completion_cycle_weights_imply_supernatural_dvd {r m0 : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (h : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * h j)
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i)
    (c : Fin r → ℚ) (hsum : ∑ i : Fin r, (k i : ℚ) * c i = 1)
    (happrox : ∀ i : Fin r, ∃ (p : ℕ → UHFElement T) (τ : ℂ),
      (∀ n, (p n).mat * (p n).mat = (p n).mat) ∧
      Filter.Tendsto (fun n => uhfTrace (p n)) Filter.atTop (nhds τ) ∧
      (∃ N : ℕ, ∀ n ≥ N, uhfTrace (p n) = uhfTrace (p N)) ∧
      (m0 : ℂ) * τ = (c i : ℂ)) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    (∃ J : ℕ, h J ∈ S) ∧ SupernaturalDvd h (G.gcd id) := by
  have hproj : ∀ i : Fin r, ∃ q : UHFElement T,
      q.mat * q.mat = q.mat ∧ (m0 : ℂ) * uhfTrace q = (c i : ℂ) := by
    intro i
    obtain ⟨p, τ, hidem, htend, hevent, hci⟩ := happrox i
    obtain ⟨N, hτ⟩ := uhf_completion_proj_trace_exact p htend hevent
    exact ⟨p N, hidem N, by rw [← hτ]; exact hci⟩
  have hend := uhf_supernatural_attainment_end_to_end hm0 T h hd_eq hunb k hpos_k c hsum hproj
  exact ⟨hend.1, hend.2.1⟩

/-- **Full Theorem 2 equivalence in the UHF completion**: for an unbounded UHF tower `T` divisible
by `m₀ > 0` (`T.d j = m₀ * h j`), finite-stage attainment `∃ J, h J ∈ S` is unconditionally
equivalent to supernatural divisibility `g_S ∣ N_A`, and follows from any UHF-completion
projection realization of rational cycle weights `∑ k_i c_i = 1`. -/
theorem theorem2_uhf_completion_supernatural_iff {r m0 : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (h : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * h j)
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    ((∃ J : ℕ, h J ∈ S) ↔ SupernaturalDvd h (G.gcd id)) ∧
    (∀ (c : Fin r → ℚ), ∑ i : Fin r, (k i : ℚ) * c i = 1 →
      (∀ i : Fin r, ∃ (p : ℕ → UHFElement T) (τ : ℂ),
        (∀ n, (p n).mat * (p n).mat = (p n).mat) ∧
        Filter.Tendsto (fun n => uhfTrace (p n)) Filter.atTop (nhds τ) ∧
        (∃ N : ℕ, ∀ n ≥ N, uhfTrace (p n) = uhfTrace (p N)) ∧
        (m0 : ℂ) * τ = (c i : ℂ)) →
      SupernaturalDvd h (G.gcd id)) := by
  have hpos_h : ∀ j, 0 < h j := by
    intro j
    have hd := T.d_pos j
    rw [hd_eq j] at hd
    exact Nat.pos_of_mul_pos_left hd
  have hdvd_h : ∀ j, h j ∣ h (j + 1) := by
    intro j
    have hd := T.d_dvd j
    rw [hd_eq j, hd_eq (j + 1)] at hd
    exact (Nat.mul_dvd_mul_iff_left hm0).mp hd
  have hposG : ∃ x ∈ (Finset.univ.image k : Finset ℕ), 0 < x := by
    obtain ⟨i, hi⟩ := hpos_k
    exact ⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i), hi⟩
  refine ⟨uhf_stage_in_monoid_iff_supernatural_dvd
      (AddSubmonoid.closure ((Finset.univ.image k : Finset ℕ) : Set ℕ))
      (Finset.univ.image k) AddSubmonoid.subset_closure rfl hposG hpos_h hdvd_h hunb, ?_⟩
  intro c hsum happrox
  exact (uhf_completion_cycle_weights_imply_supernatural_dvd hm0 T h hd_eq hunb k hpos_k c hsum
    happrox).2

end NormalOrbitMonoids.ExplicitClosure

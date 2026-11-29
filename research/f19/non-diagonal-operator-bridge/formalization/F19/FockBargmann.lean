import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Operator-Level Fock–Bargmann Space, Coherent States, Husimi Q, and Parity

This module establishes the single-mode bosonic Hilbert space `FockSpace := lp (fun _ : ℕ => ℂ) 2`,
the orthonormal Fock basis `fockState n`, normalized coherent states `coherentState α`,
the Bargmann entire function `bargmann ψ z`, the operator-defined Husimi Q-function `husimiQ ψ r`,
the exact identity `husimiBound ψ = (bargmannHusimi ψ)^2`, and the unitary parity operator `parityOp`.
-/

noncomputable section

open MeasureTheory Complex Real Filter Topology
open scoped InnerProductSpace BigOperators

namespace F19

/-- Single-mode bosonic Fock Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev FockSpace := lp (fun _ : ℕ => ℂ) 2

/-- The `n`-th Fock number state `|n⟩ ∈ ℓ²(ℕ, ℂ)`. -/
def fockState (n : ℕ) : FockSpace := lp.single 2 n (1 : ℂ)

@[simp]
lemma fockState_apply (n k : ℕ) :
    (fockState n : ℕ → ℂ) k = if k = n then 1 else 0 := by
  simp [fockState, lp.single_apply, Pi.single_apply]

lemma fockState_inner (m n : ℕ) :
    ⟪fockState m, fockState n⟫_ℂ = if m = n then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ k : ℕ, ⟪(fockState m : ℕ → ℂ) k, (fockState n : ℕ → ℂ) k⟫_ℂ =
      if k = m then (if m = n then (1 : ℂ) else 0) else 0 := by
    intro k
    by_cases hkm : k = m
    · subst hkm
      by_cases hmn : k = n
      · subst hmn; simp
      · simp [hmn]
    · simp [hkm]
  simp_rw [hterm, tsum_ite_eq]

lemma fockState_norm (n : ℕ) : ‖fockState n‖ = 1 := by
  simp [fockState, lp.norm_single]

/-- Auxiliary coefficient `exp(-|α|²/2) * α^n / √(n!)` of the coherent state `|α⟩`. -/
def coherentCoeff (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * α ^ n / (Real.sqrt (Nat.factorial n) : ℂ)

lemma coherentCoeff_norm_sq (α : ℂ) (n : ℕ) :
    ‖coherentCoeff α n‖ ^ 2 = Real.exp (-(‖α‖ ^ 2)) * (‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
  unfold coherentCoeff
  have hsqrt : 0 ≤ Real.sqrt (Nat.factorial n) := Real.sqrt_nonneg _
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hsqrt,
      div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * -(‖α‖ ^ 2 / 2) = -(‖α‖ ^ 2) := by push_cast; ring
  rw [hexp, ← pow_mul, mul_comm n 2, pow_mul]

lemma coherentCoeff_memℓp (α : ℂ) : Memℓp (coherentCoeff α) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable (fun n : ℕ => Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ))) :=
    (Real.summable_pow_div_factorial (‖α‖ ^ 2)).mul_left _
  refine hsum.congr (fun n => ?_)
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  rw [h2, Real.rpow_two, coherentCoeff_norm_sq, mul_div_assoc]

/-- The normalized coherent state `|α⟩ ∈ ℓ²(ℕ, ℂ)` for `α ∈ ℂ`. -/
def coherentState (α : ℂ) : FockSpace := ⟨coherentCoeff α, coherentCoeff_memℓp α⟩

@[simp]
lemma coherentState_apply (α : ℂ) (n : ℕ) :
    (coherentState α : ℕ → ℂ) n = coherentCoeff α n := rfl

lemma coherentState_inner (α β : ℂ) :
    ⟪coherentState α, coherentState β⟫_ℂ =
      Complex.exp (((-(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2 : ℝ) : ℂ) + starRingEnd ℂ α * β) := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ, ⟪(coherentState α : ℕ → ℂ) n, (coherentState β : ℕ → ℂ) n⟫_ℂ =
      (Real.exp (-(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2) : ℂ) *
        ((starRingEnd ℂ α * β) ^ n / (Nat.factorial n : ℂ)) := by
    intro n
    rw [RCLike.inner_apply, coherentState_apply, coherentState_apply]
    unfold coherentCoeff
    have hsq : ((Real.sqrt (Nat.factorial n) : ℂ)) * ((Real.sqrt (Nat.factorial n) : ℂ)) =
        (Nat.factorial n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal]
    have h1 : (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) * β ^ n / (Real.sqrt (Nat.factorial n) : ℂ) *
        ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (starRingEnd ℂ α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) =
        ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ)) *
        ((starRingEnd ℂ α * β) ^ n / ((Real.sqrt (Nat.factorial n) : ℂ) * (Real.sqrt (Nat.factorial n) : ℂ))) := by
      rw [mul_pow]; ring
    rw [h1, hsq, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
  simp_rw [hterm]
  have hexp_sum : (∑' n : ℕ, (starRingEnd ℂ α * β) ^ n / (Nat.factorial n : ℂ)) = Complex.exp (starRingEnd ℂ α * β) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp_sum, Complex.ofReal_exp, ← Complex.exp_add]

lemma coherentState_norm (α : ℂ) : ‖coherentState α‖ = 1 := by
  have h1 : ‖coherentState α‖ ^ 2 = 1 := by
    have hinner := coherentState_inner α α
    have hmul : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul] at hinner
    have hexp0 : (((-(‖α‖ ^ 2 / 2) - ‖α‖ ^ 2 / 2 : ℝ) : ℂ) + ((‖α‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [hexp0, Complex.exp_zero] at hinner
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    simpa using hre
  nlinarith [norm_nonneg (coherentState α)]

lemma coherentState_zero : coherentState 0 = fockState 0 := by
  ext n
  simp only [coherentState_apply, fockState_apply, coherentCoeff]
  cases n with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

/-- The Bargmann entire function `F_ψ(z) = ∑' n, ψ_n * z^n / √(n!)` for any `ψ ∈ ℓ²(ℕ, ℂ)`. -/
def bargmann (ψ : FockSpace) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (ψ : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)

lemma bargmann_summable (ψ : FockSpace) (z : ℂ) :
    Summable (fun n : ℕ => (ψ : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) := by
  have hψ : Summable (fun n : ℕ => ‖(ψ : ℕ → ℂ) n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp ψ.2
    refine h.congr (fun n => ?_)
    have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
    rw [h2, Real.rpow_two]
  have hz : Summable (fun n : ℕ => (‖z‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial (‖z‖ ^ 2)
  have hdom : Summable (fun n : ℕ => (‖(ψ : ℕ → ℂ) n‖ ^ 2 + (‖z‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) / 2) :=
    (hψ.add hz).div_const 2
  refine Summable.of_norm_bounded (g := fun n => (‖(ψ : ℕ → ℂ) n‖ ^ 2 + (‖z‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) / 2) hdom (fun n => ?_)
  have hsqrt : 0 ≤ Real.sqrt (Nat.factorial n) := Real.sqrt_nonneg _
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsqrt]
  have hb : (‖z‖ ^ n / Real.sqrt (Nat.factorial n)) ^ 2 = (‖z‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
  rw [← hb]
  have hab : ‖(ψ : ℕ → ℂ) n‖ * (‖z‖ ^ n / Real.sqrt (Nat.factorial n)) ≤
      (‖(ψ : ℕ → ℂ) n‖ ^ 2 + (‖z‖ ^ n / Real.sqrt (Nat.factorial n)) ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖(ψ : ℕ → ℂ) n‖ - ‖z‖ ^ n / Real.sqrt (Nat.factorial n))]
  simpa [mul_div_assoc] using hab

/-- Exact reproducing identity: `⟨α | ψ⟩ = exp(-|α|²/2) F_ψ(conj α)`. -/
theorem inner_coherentState_eq_bargmann (α : ℂ) (ψ : FockSpace) :
    ⟪coherentState α, ψ⟫_ℂ = (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * bargmann ψ (starRingEnd ℂ α) := by
  rw [lp.inner_eq_tsum, bargmann, ← tsum_mul_left]
  congr 1
  ext n
  rw [RCLike.inner_apply, coherentState_apply]
  unfold coherentCoeff
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal]
  ring

@[simp]
lemma bargmann_fockState (n : ℕ) (z : ℂ) :
    bargmann (fockState n) z = z ^ n / (Real.sqrt (Nat.factorial n) : ℂ) := by
  unfold bargmann
  have hterm : ∀ k : ℕ, (fockState n : ℕ → ℂ) k * z ^ k / (Real.sqrt (Nat.factorial k) : ℂ) =
      if k = n then z ^ n / (Real.sqrt (Nat.factorial n) : ℂ) else 0 := by
    intro k
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  simp_rw [hterm, tsum_ite_eq]

lemma bargmann_coherentState (α z : ℂ) :
    bargmann (coherentState α) z = (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * z) := by
  unfold bargmann
  have hterm : ∀ n : ℕ, (coherentState α : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ) =
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * ((α * z) ^ n / (Nat.factorial n : ℂ)) := by
    intro n
    rw [coherentState_apply]
    unfold coherentCoeff
    have hsq : ((Real.sqrt (Nat.factorial n) : ℂ)) * ((Real.sqrt (Nat.factorial n) : ℂ)) =
        (Nat.factorial n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [mul_pow, ← hsq]
    ring
  simp_rw [hterm]
  have hexp_sum : (∑' n : ℕ, (α * z) ^ n / (Nat.factorial n : ℂ)) = Complex.exp (α * z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp_sum]

lemma bargmann_add (φ ψ : FockSpace) (z : ℂ) :
    bargmann (φ + ψ) z = bargmann φ z + bargmann ψ z := by
  unfold bargmann
  have hadd : (fun n : ℕ => ((φ + ψ : FockSpace) : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) =
      fun n => (φ : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ) +
               (ψ : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ) := by
    ext n; simp [add_mul, add_div]
  rw [hadd, (bargmann_summable φ z).tsum_add (bargmann_summable ψ z)]

lemma bargmann_smul (c : ℂ) (ψ : FockSpace) (z : ℂ) :
    bargmann (c • ψ) z = c * bargmann ψ z := by
  unfold bargmann
  have hsmul : (fun n : ℕ => ((c • ψ : FockSpace) : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) =
      fun n => c * ((ψ : ℕ → ℂ) n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) := by
    ext n; simp [mul_assoc, mul_div_assoc]
  rw [hsmul, tsum_mul_left]

/-- Phase-space coordinate `r = (x, p) ∈ ℝ²` mapped to complex amplitude `α(r) = (x + i p)/√2` (`ℏ = 1`). -/
def phaseToComplex (r : ℝ × ℝ) : ℂ :=
  ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)

lemma norm_sq_phaseToComplex (r : ℝ × ℝ) :
    ‖phaseToComplex r‖ ^ 2 = (r.1 ^ 2 + r.2 ^ 2) / 2 := by
  unfold phaseToComplex
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h : ‖(r.1 : ℂ) + (r.2 : ℂ) * Complex.I‖ ^ 2 = r.1 ^ 2 + r.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  rw [h]

/-- Operator-defined Husimi Q-function `Q_ψ(r) = (1/(2π)) |⟨α(r)|ψ⟩|²` (`ℏ = 1`). -/
def husimiQ (ψ : FockSpace) (r : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ‖⟪coherentState (phaseToComplex r), ψ⟫_ℂ‖ ^ 2

/-- Phase-space Husimi 1/2-area `M(ψ) = ∬_{ℝ²} √(Q_ψ(r)) d²r`. -/
def husimiArea (ψ : FockSpace) : ℝ :=
  ∫ r : ℝ × ℝ, Real.sqrt (husimiQ ψ r)

/-- F19 Husimi upper bound `B(ψ) = (1/(8π)) M(ψ)²`. -/
def husimiBound (ψ : FockSpace) : ℝ :=
  (1 / (8 * Real.pi)) * (husimiArea ψ) ^ 2

/-- Bargmann Husimi integral `H(ψ) = (1/(2π)) ∬_{ℝ²} |F_ψ(u + i v)| exp(-(u² + v²)/2) du dv`. -/
def bargmannHusimi (ψ : FockSpace) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ p : ℝ × ℝ, ‖bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)

lemma sqrt_husimiQ_eq (ψ : FockSpace) (r : ℝ × ℝ) :
    Real.sqrt (husimiQ ψ r) =
      (1 / Real.sqrt (2 * Real.pi)) *
        (‖bargmann ψ (((r.1 / Real.sqrt 2 : ℝ) : ℂ) + ((-r.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)‖ *
          Real.exp (-((r.1 / Real.sqrt 2) ^ 2 + (-r.2 / Real.sqrt 2) ^ 2) / 2)) := by
  unfold husimiQ
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq (norm_nonneg _),
      inner_coherentState_eq_bargmann, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), norm_sq_phaseToComplex]
  have hconj : starRingEnd ℂ (phaseToComplex r) =
      (((r.1 / Real.sqrt 2 : ℝ) : ℂ) + ((-r.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) := by
    unfold phaseToComplex
    apply Complex.ext
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hexp : -((r.1 ^ 2 + r.2 ^ 2) / 2 / 2) =
      -((r.1 / Real.sqrt 2) ^ 2 + (-r.2 / Real.sqrt 2) ^ 2) / 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hs]
  rw [hconj, hexp]
  ring

/-- Exact operator-to-Bargmann Husimi identity: `M(ψ) = √(8π) H(ψ)` for every `ψ ∈ ℓ²(ℕ, ℂ)`. -/
theorem husimiArea_eq_sqrt_eight_pi_mul_bargmann (ψ : FockSpace) :
    husimiArea ψ = Real.sqrt (8 * Real.pi) * bargmannHusimi ψ := by
  unfold husimiArea bargmannHusimi
  simp_rw [sqrt_husimiQ_eq]
  rw [integral_const_mul]
  set g : ℝ × ℝ → ℝ := fun p =>
    ‖bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
  have hchg : (∫ r : ℝ × ℝ, g (r.1 / Real.sqrt 2, -r.2 / Real.sqrt 2)) =
      2 * ∫ p : ℝ × ℝ, g p := by
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.mulLeft₀ (1 / Real.sqrt 2) (by positivity)).prodCongr
        (MeasurableEquiv.mulLeft₀ (-(1 / Real.sqrt 2)) (by
          have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
          linarith))
    have hmap : Measure.map e (volume : Measure (ℝ × ℝ)) =
        ENNReal.ofReal 2 • (volume : Measure (ℝ × ℝ)) := by
      have h1 : Measure.map (fun x : ℝ => (1 / Real.sqrt 2) * x) volume =
          ENNReal.ofReal |(1 / Real.sqrt 2)⁻¹| • (volume : Measure ℝ) :=
        Real.map_volume_mul_left (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      have h2 : Measure.map (fun y : ℝ => -(1 / Real.sqrt 2) * y) volume =
          ENNReal.ofReal |(-(1 / Real.sqrt 2))⁻¹| • (volume : Measure ℝ) :=
        Real.map_volume_mul_left (by
          have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
          linarith)
      have hprod : Measure.map e (volume.prod volume) =
          (Measure.map (fun x : ℝ => (1 / Real.sqrt 2) * x) volume).prod
          (Measure.map (fun y : ℝ => -(1 / Real.sqrt 2) * y) volume) := by
        exact (Measure.map_prod_map volume volume
          (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)).symm
      change Measure.map e (volume.prod volume) = _
      rw [hprod, h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      congr 1
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      rw [abs_inv, abs_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
          one_div, inv_inv, Real.mul_self_sqrt (by norm_num)]
    have heval : ∀ r : ℝ × ℝ, g (r.1 / Real.sqrt 2, -r.2 / Real.sqrt 2) = g (e r) := by
      intro r
      congr 1
      ext
      · change r.1 / Real.sqrt 2 = (1 / Real.sqrt 2) * r.1; ring
      · change -r.2 / Real.sqrt 2 = -(1 / Real.sqrt 2) * r.2; ring
    simp_rw [heval]
    rw [← integral_map_equiv e g, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
  change (1 / Real.sqrt (2 * Real.pi)) * (∫ r : ℝ × ℝ, g (r.1 / Real.sqrt 2, -r.2 / Real.sqrt 2)) = _
  rw [hchg]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h8]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hne, Real.pi_ne_zero]
  rw [hsq]

/-- Exact operator-to-Bargmann F19 bound identity: `B(ψ) = H(ψ)²` for every `ψ ∈ ℓ²(ℕ, ℂ)`. -/
theorem husimiBound_eq_bargmann_sq (ψ : FockSpace) :
    husimiBound ψ = (bargmannHusimi ψ) ^ 2 := by
  unfold husimiBound
  rw [husimiArea_eq_sqrt_eight_pi_mul_bargmann, mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Unitary parity operator `Π : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` with `(Πψ)_n = (-1)^n ψ_n`. -/
def parityFun (ψ : FockSpace) : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * (ψ : ℕ → ℂ) n

lemma parityFun_memℓp (ψ : FockSpace) : Memℓp (parityFun ψ) 2 := by
  have h : Memℓp (ψ : ℕ → ℂ) 2 := ψ.2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h ⊢
  refine h.congr (fun n => ?_)
  simp [parityFun, norm_pow]

def parityOp : FockSpace ≃ₗᵢ[ℂ] FockSpace where
  toFun ψ := ⟨parityFun ψ, parityFun_memℓp ψ⟩
  invFun ψ := ⟨parityFun ψ, parityFun_memℓp ψ⟩
  left_inv ψ := by
    ext n
    simp only [parityFun, ← mul_assoc, ← mul_pow]
    norm_num
  right_inv ψ := by
    ext n
    simp only [parityFun, ← mul_assoc, ← mul_pow]
    norm_num
  map_add' φ ψ := by ext n; change (-1 : ℂ) ^ n * ((φ : ℕ → ℂ) n + (ψ : ℕ → ℂ) n) = (-1 : ℂ) ^ n * (φ : ℕ → ℂ) n + (-1 : ℂ) ^ n * (ψ : ℕ → ℂ) n; ring
  map_smul' c ψ := by ext n; simp [parityFun]; ring
  norm_map' ψ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum h2 ⟨parityFun ψ, parityFun_memℓp ψ⟩
    have h2' := lp.norm_rpow_eq_tsum h2 ψ
    have heq : ‖(⟨parityFun ψ, parityFun_memℓp ψ⟩ : FockSpace)‖ ^ (2 : ℝ) = ‖ψ‖ ^ (2 : ℝ) := by
      have ht : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
      rw [← ht, h1, h2']
      congr 1; ext n
      simp [parityFun, norm_pow]
    rw [Real.rpow_two, Real.rpow_two] at heq
    change ‖(⟨parityFun ψ, parityFun_memℓp ψ⟩ : FockSpace)‖ = ‖ψ‖
    nlinarith [norm_nonneg (⟨parityFun ψ, parityFun_memℓp ψ⟩ : FockSpace), norm_nonneg ψ]

@[simp]
lemma parityOp_apply (ψ : FockSpace) (n : ℕ) :
    (parityOp ψ : ℕ → ℂ) n = (-1 : ℂ) ^ n * (ψ : ℕ → ℂ) n := rfl

lemma parityOp_fockState (n : ℕ) :
    parityOp (fockState n) = (-1 : ℂ) ^ n • fockState n := by
  ext k
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

lemma parityOp_coherentState (α : ℂ) :
    parityOp (coherentState α) = coherentState (-α) := by
  ext n
  simp only [parityOp_apply, coherentState_apply, coherentCoeff, norm_neg]
  rw [neg_eq_neg_one_mul α, mul_pow]
  ring

lemma parityOp_involutive (ψ : FockSpace) : parityOp (parityOp ψ) = ψ :=
  parityOp.left_inv ψ

lemma parityOp_selfAdjoint (φ ψ : FockSpace) :
    ⟪parityOp φ, ψ⟫_ℂ = ⟪φ, parityOp ψ⟫_ℂ := by
  have h := parityOp.inner_map_map φ (parityOp ψ)
  rw [parityOp_involutive] at h
  exact h

lemma bargmann_parityOp (ψ : FockSpace) (z : ℂ) :
    bargmann (parityOp ψ) z = bargmann ψ (-z) := by
  unfold bargmann
  congr 1; ext n
  simp only [parityOp_apply]
  rw [neg_eq_neg_one_mul z, mul_pow]
  ring

end F19

#print axioms F19.fockState_inner
#print axioms F19.coherentState_inner
#print axioms F19.coherentState_norm
#print axioms F19.inner_coherentState_eq_bargmann
#print axioms F19.husimiArea_eq_sqrt_eight_pi_mul_bargmann
#print axioms F19.husimiBound_eq_bargmann_sq
#print axioms F19.parityOp_selfAdjoint
#print axioms F19.bargmann_parityOp

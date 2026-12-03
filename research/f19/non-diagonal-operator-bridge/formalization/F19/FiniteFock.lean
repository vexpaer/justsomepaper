import F19.OperatorTwoLevel

/-! Integrability of the operator Wigner function for arbitrary finite Fock superpositions. -/

noncomputable section

open MeasureTheory Complex Real
open scoped InnerProductSpace BigOperators

namespace F19

/-- The Gaussian dominates any fixed product of powers of the phase coordinate
and its conjugate. -/
private theorem integrable_phase_monomial (j k : ℕ) :
    Integrable (fun q : ℝ × ℝ => (Real.exp (-2 * ‖phaseToComplex q‖ ^ 2) : ℂ) *
      (2 * starRingEnd ℂ (phaseToComplex q)) ^ j * (2 * phaseToComplex q) ^ k) volume := by
  have h1 (n : ℕ) : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-x^2)) volume := by
    have h := (integrable_pow_mul_cexp_neg_sq_add (a := 1) (by norm_num) 0 n).norm
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [norm_pow, Complex.norm_exp, Complex.norm_real, ← Complex.ofReal_pow]
  have h0 : Integrable (fun x : ℝ => Real.exp (-x^2)) volume := by simpa using h1 0
  have hdom := (((h1 (j+k)).mul_prod h0).add (h0.mul_prod (h1 (j+k)))).const_mul
    ((4 : ℝ) ^ (j+k))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold phaseToComplex; fun_prop)) ?_
  refine Filter.Eventually.of_forall fun q => ?_
  have hnorm : ‖2 * phaseToComplex q‖ ≤ 2 * (|q.1| + |q.2|) := by
    have hs : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
    rw [norm_mul, Complex.norm_ofNat, phaseToComplex, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    have h := Complex.norm_le_abs_re_add_abs_im ((q.1 : ℂ) + (q.2 : ℂ) * I)
    have hb : ‖(q.1 : ℂ) + (q.2 : ℂ) * I‖ ≤ |q.1| + |q.2| := by
      simpa using h
    exact (div_le_self (norm_nonneg _) hs).trans hb
  have hpow : ‖2 * phaseToComplex q‖ ^ (j+k) ≤
      (4 : ℝ) ^ (j+k) * (|q.1| ^ (j+k) + |q.2| ^ (j+k)) := by
    have hmax : ‖2 * phaseToComplex q‖ ≤ 4 * max |q.1| |q.2| := by
      linarith [le_max_left |q.1| |q.2|, le_max_right |q.1| |q.2|]
    calc
      _ ≤ (4 * max |q.1| |q.2|) ^ (j+k) := pow_le_pow_left₀ (norm_nonneg _) hmax _
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        rcases le_total |q.1| |q.2| with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
  have hconj : ‖(2 : ℂ) * starRingEnd ℂ (phaseToComplex q)‖ = ‖2 * phaseToComplex q‖ := by
    simpa only [map_mul, map_ofNat] using Complex.norm_conj (2 * phaseToComplex q)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hconj, mul_assoc, ← pow_add,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sq_phaseToComplex]
  have hexp : Real.exp (-2 * ((q.1^2 + q.2^2) / 2)) =
      Real.exp (-q.1^2) * Real.exp (-q.2^2) := by rw [← Real.exp_add]; ring_nf
  rw [hexp]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by dsimp; ring)

/-- Every matrix element of displaced parity between two Fock basis vectors is integrable. -/
theorem integrable_wignerInner_fockState (m n : ℕ) :
    Integrable (fun q : ℝ × ℝ => wignerInner (fockState m) (fockState n) (phaseToComplex q))
      volume := by
  simp_rw [wignerInner_fockState_expansion]
  refine integrable_finsetSum _ (fun k _ => ?_)
  by_cases hk : k ≤ m
  · let C : ℂ := (n.choose k : ℂ) * (-1 : ℂ) ^ k / (Real.sqrt (Nat.factorial n) : ℂ) *
        ((Real.sqrt (Nat.factorial m) : ℂ) / (Nat.factorial (m-k) : ℂ))
    refine ((integrable_phase_monomial (n-k) (m-k)).const_mul C).congr ?_
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [C, monomialExpCoeff]
    rw [if_pos hk]
    ring
  · simp [monomialExpCoeff, hk]

/-- The real Wigner function of a finite linear combination of Fock states is integrable. -/
theorem wignerW_finite_fock_sum_integrable (S : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (wignerW (∑ n ∈ S, c n • fockState n)) volume := by
  have hint (m n : ℕ) :
      Integrable (fun q : ℝ × ℝ => star (c m) * c n *
        wignerInner (fockState m) (fockState n) (phaseToComplex q)) volume :=
    (integrable_wignerInner_fockState m n).const_mul _
  have hsum := integrable_finsetSum (μ := volume) S (fun m _ =>
    integrable_finsetSum S (fun n _ => hint m n))
  refine ((Complex.reCLM.integrable_comp hsum).const_mul (1 / Real.pi)).congr ?_
  refine Filter.Eventually.of_forall fun q => ?_
  change (1 / Real.pi) * (∑ m ∈ S, ∑ n ∈ S, star (c m) * c n *
    wignerInner (fockState m) (fockState n) (phaseToComplex q)).re = wignerW _ q
  unfold wignerW
  apply congrArg ((1 / Real.pi) * ·)
  apply congrArg Complex.re
  simp only [wignerInner, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [starRingEnd_apply]
  ring

/-- The integrability persists under any Weyl displacement. -/
theorem wignerW_displaced_finite_fock_sum_integrable (S : Finset ℕ) (c : ℕ → ℂ) (α : ℂ) :
    Integrable (wignerW (weylDisplacement α (∑ n ∈ S, c n • fockState n))) volume :=
  wignerW_weylDisplacement_integrable α (wignerW_finite_fock_sum_integrable S c)

end F19

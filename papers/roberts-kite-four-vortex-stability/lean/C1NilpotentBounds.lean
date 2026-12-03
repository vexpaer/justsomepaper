module

public import C1IteratedEscape

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace KiteDynamics

/-- For a square-zero correction the exponential acts by the scalar
exponential times a linear polynomial, with no diagonalizability premise. -/
theorem exp_scalar_add_sqzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : E →L[ℝ] E) (hn : ∀ x, N (N x) = 0)
    (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    NormedSpace.exp (T • (a • ContinuousLinearMap.id ℝ E + N)) x =
      Real.exp (T*a) • (x + T • N x) := by
  let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E + N
  let f := fun t : ℝ => NormedSpace.exp (t • A) x
  let g := fun t : ℝ => Real.exp (t*a) • (x+t • N x)
  have hf (t : ℝ) : HasDerivAt f (A (f t)) t := by
    simpa [f,Function.comp_def] using
      (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' A t)
  have hg (t : ℝ) : HasDerivAt g (A (g t)) t := by
    have he := ((hasDerivAt_id' t).mul_const a).exp
    have hlin : HasDerivAt (fun s : ℝ => x+s • N x) (N x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (N x)).const_add x
    convert he.smul hlin using 1
    simp [A,g,map_add,map_smul,hn,smul_smul,mul_comm,mul_left_comm,add_comm,add_left_comm,add_assoc]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => A) (s := fun _ => Set.univ) (K := ‖A‖₊)
    (f := f) (g := g) (a := 0) (b := T)
    (fun _ _ => A.lipschitzWith.lipschitzOnWith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp [f,g])
  exact heq ⟨hT,le_rfl⟩

/-- The square-zero correction contributes at most a linear loss or gain
to the exact scalar growth rate. -/
theorem sqzero_exp_norm_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : E →L[ℝ] E) (hn : ∀ x, N (N x) = 0)
    (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    let A := NormedSpace.exp (T • (a • ContinuousLinearMap.id ℝ E + N))
    (Real.exp (T*a)/(1+T*‖N‖))*‖x‖ ≤ ‖A x‖ ∧
      ‖A x‖ ≤ (Real.exp (T*a)*(1+T*‖N‖))*‖x‖ := by
  dsimp only
  rw [exp_scalar_add_sqzero N hn a hT x, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hu (t : ℝ) : ∀ y : E, ‖y+t • N y‖ ≤ (1+|t| *‖N‖)*‖y‖ := by
    intro y
    calc
      ‖y+t • N y‖ ≤ ‖y‖+|t| *‖N y‖ := by simpa [norm_smul, Real.norm_eq_abs] using norm_add_le y (t • N y)
      _ ≤ ‖y‖+|t| *(‖N‖*‖y‖) := by gcongr; exact N.le_opNorm y
      _ = _ := by ring
  have hback : (x+T • N x)+(-T) • N (x+T • N x) = x := by
    simp [map_add,map_smul,hn,add_assoc]
  have hlow := hu (-T) (x + T • N x)
  rw [hback,abs_neg,abs_of_nonneg hT] at hlow
  have hpos : 0 < 1+T*‖N‖ := by positivity
  refine ⟨?_,?_⟩
  · rw [show Real.exp (T*a)/(1+T*‖N‖)*‖x‖ =
        Real.exp (T*a)*(‖x‖/(1+T*‖N‖)) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 (by simpa [mul_comm] using hlow))
      (Real.exp_nonneg _)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hT] using hu T x) (Real.exp_nonneg _)

/-- Any positive spectral gap dominates two linear polynomial losses
at a sufficiently large integer multiple of a given positive time. -/
theorem exp_gap_beats_linear_losses {a b p q T : ℝ} (ha : 0 < a)
    (hab : b < a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 < T) :
    ∃ n : ℕ, let s := (n:ℝ)*T
      1 < Real.exp (s*a)/(1+s*p) ∧
      Real.exp (s*b)*(1+s*q) < Real.exp (s*a)/(1+s*p) := by
  let c := a-max b 0
  let C := (1+p)*(1+q)
  have hc : 0 < c := sub_pos.mpr (max_lt hab ha)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (6*C/c^3)/T)
  let s := (n:ℝ)*T
  have hs := (div_lt_iff₀ hT).mp hn
  have hs1 : 1 < s := (le_max_left _ _).trans_lt hs
  have hs0 : 0 ≤ s := by linarith only [hs1]
  have hsC : 6*C/c^3 < s := (le_max_right _ _).trans_lt hs
  have hmul := (div_lt_iff₀ (pow_pos hc 3)).mp hsC
  have hpoly : (1+s*p)*(1+s*q) ≤ C*s^2 := by
    calc
      _ ≤ (s*(1+p))*(s*(1+q)) := by
        apply mul_le_mul (by nlinarith only [hs1]) (by nlinarith only [hs1])
        · positivity
        · positivity
      _ = _ := by dsimp [C]; ring
  have hcub : C*s^2 < (s*c)^3/6 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 6)).2
    have h := mul_lt_mul_of_pos_right hmul (sq_pos_of_pos (by linarith only [hs1] : 0 < s))
    linarith only [h, show (s*c)^3 = s*c^3*s^2 by ring]
  have hex : (s*c)^3/6 ≤ Real.exp (s*c) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (s*c) (mul_nonneg hs0 hc.le) 3
  have hh := hpoly.trans_lt (hcub.trans_le hex)
  have hden : 0 < 1+s*p := by positivity
  have hnum : 1+s*p ≤ (1+s*p)*(1+s*q) := by
    exact le_mul_of_one_le_right hden.le (by nlinarith only [mul_nonneg hs0 hq])
  have he : Real.exp (s*c) ≤ Real.exp (s*a) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (le_max_right _ _)) hs0)
  have hsum : s*c+s*max b 0 = s*a := by dsimp [c]; ring
  refine ⟨n,(lt_div_iff₀ hden).2 ?_,(lt_div_iff₀ hden).2 ?_⟩
  · simpa using hnum.trans_lt (hh.trans_le he)
  · calc
      _ ≤ Real.exp (s*max b 0)*((1+s*p)*(1+s*q)) := by
        rw [mul_assoc,mul_comm (1+s*q)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hs0)) (by positivity)
      _ < Real.exp (s*max b 0)*Real.exp (s*c) := mul_lt_mul_of_pos_left hh (Real.exp_pos _)
      _ = _ := by rw [mul_comm, ← Real.exp_add,hsum]

end KiteDynamics

import A37Carleman.GeneralCoordinateChange
import A37Carleman.EndToEnd

/-!
# A37 for the original, arbitrary diagonalizable quadratic ODE

This removes the eigen-coordinate presentation from the main statement.
The general finite Carleman action is conjugated by tensor powers of the
same invertible change of basis. The error bound applies to the original
first tensor block, with the exact transformed nonlinearity.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

def generalQuadraticRhs (A : Matrix (Fin N) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (x : Fin N → ℂ) : Fin N → ℂ :=
  fun a => A.mulVec x a + F.mulVec (fun q => x q.1 * x q.2) a

theorem generalQuadraticRhs_coordinateChange
    (A Q : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (F G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (hF : F*pairCoordinateMatrix Q = Q*G) (x : Fin N → ℂ) :
    generalQuadraticRhs A F (Q.mulVec x) =
      Q.mulVec (generalQuadraticRhs (Matrix.diagonal lam) G x) := by
  unfold generalQuadraticRhs
  rw [← pairCoordinateMatrix_mulVec, mulVec_add_pointwise]
  funext a
  rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec, hF, ← Matrix.mulVec_mulVec]

noncomputable def spectralizedSolution (R : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) (t : ℝ) : EuclideanSpace ℂ (Fin N) :=
  matToEuclidCLM R (x t)

theorem spectralizedSolution_hasDerivAt
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (F G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (hF : F*pairCoordinateMatrix Q = Q*G)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) (t : ℝ)
    (hx : ∀ a, HasDerivAt (fun u => x u a) (generalQuadraticRhs A F (fun b => x t b) a) t)
    (a : Fin N) :
    HasDerivAt (fun u => spectralizedSolution R x u a)
      (lam a * spectralizedSolution R x t a +
        ∑ q : Fin N × Fin N, G a q *
          (spectralizedSolution R x t q.1 * spectralizedSolution R x t q.2)) t := by
  let v : Fin N → ℂ := fun b => x t b
  have hback : Q.mulVec (R.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]
  have hrhs : R.mulVec (generalQuadraticRhs A F v) =
      generalQuadraticRhs (Matrix.diagonal lam) G (R.mulVec v) := by
    calc
      _ = R.mulVec (generalQuadraticRhs A F (Q.mulVec (R.mulVec v))) := by rw [hback]
      _ = _ := by
        rw [generalQuadraticRhs_coordinateChange A Q lam F G hA hF,
          Matrix.mulVec_mulVec, hRQ, Matrix.one_mulVec]
  have h := matrix_mulVec_hasDerivAt R (fun u b => x u b)
    (generalQuadraticRhs A F v) t hx a
  rw [hrhs] at h
  simp only [generalQuadraticRhs, Matrix.mulVec_diagonal] at h
  exact h

theorem spectralizedTruncation_hasDerivAt
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (F G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (hF : F*pairCoordinateMatrix Q = Q*G)
    {k : ℕ} (y : ℝ → TruncatedIndex N k → ℂ) (t : ℝ)
    (hy : ∀ j, HasDerivAt (fun u => y u j) (generalTruncatedAction A F (y t) j) t)
    (j : TruncatedIndex N k) :
    HasDerivAt (fun u => tensorCoordinateMap R (y u) j)
      ((truncatedCarlemanMatrix lam G k).mulVec (tensorCoordinateMap R (y t)) j) t := by
  have hback : tensorCoordinateMap Q (tensorCoordinateMap R (y t)) = y t := by
    rw [tensorCoordinateMap_mul, hQR, tensorCoordinateMap_one]
  have hact : tensorCoordinateMap R (generalTruncatedAction A F (y t)) =
      (truncatedCarlemanMatrix lam G k).mulVec (tensorCoordinateMap R (y t)) := by
    calc
      _ = tensorCoordinateMap R
          (generalTruncatedAction A F (tensorCoordinateMap Q (tensorCoordinateMap R (y t)))) := by
        rw [hback]
      _ = _ := by
        rw [generalTruncatedAction_coordinateChange A Q lam F G hA hF,
          tensorCoordinateMap_mul, hRQ, tensorCoordinateMap_one]
  have h := tensorCoordinateMap_hasDerivAt R y (generalTruncatedAction A F (y t)) t hy j
  rw [hact] at h
  exact h

theorem spectralizedTruncation_init (R : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) {k : ℕ} (y : ℝ → TruncatedIndex N k → ℂ)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) k) :
    tensorCoordinateMap R (y 0) =
      truncatedTensorState (fun i => spectralizedSolution R x 0 i) k := by
  rw [hinit, tensorCoordinateMap_lift]
  rfl

theorem spectralizedError_original
    (Q R : Matrix (Fin N) (Fin N) ℂ) (hQR : Q*R = 1)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) (n : ℕ)
    (y : ℝ → TruncatedIndex N (n+1) → ℂ) (t : ℝ) :
    matToEuclidCLM Q (spectralizedSolution R x t -
      firstApproximation n (tensorCoordinateMap R (y t))) =
      x t - firstApproximation n (y t) := by
  rw [map_sub]
  congr 1
  · ext a
    change Q.mulVec (R.mulVec (fun b => x t b)) a = x t a
    rw [Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]
  · ext a
    change Q.mulVec (fun b => tensorCoordinateMap R (y t) (firstTensorIndex n b)) a =
      y t (firstTensorIndex n a)
    rw [← tensorCoordinateMap_first Q n, tensorCoordinateMap_mul, hQR, tensorCoordinateMap_one]

/-- The actual transformed quadratic matrix Q⁻¹ F₂ (Q ⊗ Q). -/
noncomputable def transformedQuadratic (R Q : Matrix (Fin N) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N) (Fin N × Fin N) ℂ :=
  R * F * pairCoordinateMatrix Q

theorem transformedQuadratic_spec (Q R : Matrix (Fin N) (Fin N) ℂ)
    (hQR : Q*R = 1) (F : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    F * pairCoordinateMatrix Q = Q * transformedQuadratic R Q F := by
  unfold transformedQuadratic
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQR, Matrix.one_mul]

/-- Quantitative A37 theorem in the original coordinates, for all
positive truncation orders n+1 and actual solutions of both ODEs. -/
theorem a37_original_error_bound
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν) (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s) (hF : IsColSparse s (transformedQuadratic R Q F))
    (n : ℕ) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) (y : ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 t, ∀ a,
      HasDerivAt (fun v => x v a) (generalQuadraticRhs A F (fun b => x u b) a) u)
    (hy : ∀ u ∈ Set.Icc 0 t, ∀ j,
      HasDerivAt (fun v => y v j) (generalTruncatedAction A F (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 t, ‖spectralizedSolution R x u‖ ≤ M) :
    ‖x t - firstApproximation n (y t)‖ ≤
      2*((n+1 : ℕ) : ℝ)*t*matOpNorm Q*matOpNorm (transformedQuadratic R Q F)*M^2*
        (R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s)^n := by
  let G := transformedQuadratic R Q F
  have hg := transformedQuadratic_spec Q R hQR F
  have h := a37_end_to_end_error_bound hD hre hs hF n hM ht Q
    (spectralizedSolution R x) (fun u => tensorCoordinateMap R (y u))
    (fun u hu => spectralizedSolution_hasDerivAt A Q R lam F G hQR hRQ hA hg x u (hx u hu))
    (fun u hu => spectralizedTruncation_hasDerivAt A Q R lam F G hQR hRQ hA hg y u (hy u hu))
    (spectralizedTruncation_init R x y hinit) hbound
  rw [spectralizedError_original Q R hQR x n y t] at h
  exact h

/-- Uniform convergence in the original coordinates. Every finite system
is the actual general block-bidiagonal Carleman truncation. -/
theorem a37_original_uniform_convergence
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν) (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s) (hF : IsColSparse s (transformedQuadratic R Q F))
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (y : (n : ℕ) → ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a,
      HasDerivAt (fun v => x v a) (generalQuadraticRhs A F (fun b => x u b) a) u)
    (hy : ∀ n u, u ∈ Set.Icc 0 T → ∀ j,
      HasDerivAt (fun v => y n v j) (generalTruncatedAction A F (y n u) j) u)
    (hinit : ∀ n, y n 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖spectralizedSolution R x u‖ ≤ M)
    (hsmall : R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ t ∈ Set.Icc 0 T,
      ‖x t - firstApproximation n (y n t)‖ ≤ ε := by
  let G := transformedQuadratic R Q F
  have hg := transformedQuadratic_spec Q R hQR F
  have h := a37_end_to_end_uniform_convergence hD hre hs hF hM hT Q
    (spectralizedSolution R x) (fun n u => tensorCoordinateMap R (y n u))
    (fun u hu => spectralizedSolution_hasDerivAt A Q R lam F G hQR hRQ hA hg x u (hx u hu))
    (fun n u hu => spectralizedTruncation_hasDerivAt A Q R lam F G hQR hRQ hA hg (y n) u (hy n u hu))
    (fun n => spectralizedTruncation_init R x (y n) (hinit n)) hbound hsmall
  intro ε hε
  obtain ⟨K,hK⟩ := h ε hε
  refine ⟨K, ?_⟩
  intro n hn t ht
  have he := hK n hn t ht
  rw [spectralizedError_original Q R hQR x n (y n) t] at he
  exact he

/-- Logarithmic truncation order in the original coordinates, with the
amplitude measured after the inverse linear change of basis. -/
theorem a37_original_logarithmic_order
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν) (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s) (hF : IsColSparse s (transformedQuadratic R Q F))
    {M T ε : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (n : ℕ) (y : ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a,
      HasDerivAt (fun v => x v a) (generalQuadraticRhs A F (fun b => x u b) a) u)
    (hy : ∀ u ∈ Set.Icc 0 T, ∀ j,
      HasDerivAt (fun v => y v j) (generalTruncatedAction A F (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖spectralizedSolution R x u‖ ≤ M)
    (hR0 : 0 < R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s)
    (hR1 : R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s < 1)
    (horder : let ρ := R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s
              let C := 2*T*matOpNorm Q*matOpNorm (transformedQuadratic R Q F)*M^2
              ((n+1 : ℕ) : ℝ) ≥
                1 + (2 / (-Real.log ρ)) * Real.log (max 1 (2*C / ((-Real.log ρ)*ε))) +
                2 / (-Real.log ρ)) :
    ∀ t ∈ Set.Icc 0 T, ‖x t - firstApproximation n (y t)‖ ≤ ε := by
  let G := transformedQuadratic R Q F
  have hg := transformedQuadratic_spec Q R hQR F
  have h := a37_end_to_end_logarithmic_order hD hre hs hF hM hT hε Q
    (spectralizedSolution R x) n (fun u => tensorCoordinateMap R (y u))
    (fun u hu => spectralizedSolution_hasDerivAt A Q R lam F G hQR hRQ hA hg x u (hx u hu))
    (fun u hu => spectralizedTruncation_hasDerivAt A Q R lam F G hQR hRQ hA hg y u (hy u hu))
    (spectralizedTruncation_init R x y hinit) hbound hR0 hR1 horder
  intro t ht
  have he := h t ht
  rw [spectralizedError_original Q R hQR x n y t] at he
  exact he

/-- The paper's uniform supremum error bound, expressed with the actual
original-coordinate solution and all points of the compact interval. -/
theorem a37_original_sup_error_bound
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν) (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s) (hF : IsColSparse s (transformedQuadratic R Q F))
    (n : ℕ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (x : ℝ → EuclideanSpace ℂ (Fin N)) (y : ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a,
      HasDerivAt (fun v => x v a) (generalQuadraticRhs A F (fun b => x u b) a) u)
    (hy : ∀ u ∈ Set.Icc 0 T, ∀ j,
      HasDerivAt (fun v => y v j) (generalTruncatedAction A F (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖spectralizedSolution R x u‖ ≤ M) :
    sSup ((fun t => ‖x t - firstApproximation n (y t)‖) '' Set.Icc 0 T) ≤
      2*((n+1 : ℕ) : ℝ)*T*matOpNorm Q*matOpNorm (transformedQuadratic R Q F)*M^2*
        (R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s)^n := by
  let G := transformedQuadratic R Q F
  let ρ := R_Siegel Δ ν (matOpNorm G) M s
  have hρ : 0 ≤ ρ := by
    unfold ρ R_Siegel
    exact div_nonneg (by have := matOpNorm_nonneg G; positivity) hD.1.le
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl,hT⟩, rfl⟩
  · rintro z ⟨t,ht,rfl⟩
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
    have he := a37_original_error_bound A Q R lam hQR hRQ hA F hD hre hs hF n hM ht.1 x y
      (fun u hu => hx u (hsub hu)) (fun u hu => hy u (hsub hu)) hinit
      (fun u hu => hbound u (hsub hu))
    apply le_trans he
    have hnn : 0 ≤ 2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n := by
      have := matOpNorm_nonneg Q
      have := matOpNorm_nonneg G
      positivity
    calc
      _ = t*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n) := by dsimp [G,ρ]; ring
      _ ≤ T*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n) :=
        mul_le_mul_of_nonneg_right ht.2 hnn
      _ = _ := by dsimp [G,ρ]; ring

end A37Carleman

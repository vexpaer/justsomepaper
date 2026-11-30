/-
  M17AmoebaUpperBound_v2.lean
  ---------------------------------------------------------------------------
  Lean 4 formalization draft of the finite-dimensional algebraic and spectral
  core of Theorems 1 and 3 for Open Quantum Problem M17.


  IMPORTANT NOTICE:
  Target toolchain: Lean 4 (v4.36.0) + Mathlib.
  Because the local VM shell execution daemon was unavailable throughout this
  session, this file has NOT yet been compiled with `lake build`. It contains
  zero `sorry` statements in its source, but exact Mathlib lemma names should
  be verified with `lake build` in a working Lean 4 environment.


  Formalized statements:
  1. `diagSim_toeplitz_entry`: D_μ T_L(a) D_μ⁻¹ = T_L(shiftedCoeff μ a).
  2. `det_diagSim_toeplitz`: det(T_L(shiftedCoeff μ a)) = det(T_L(a)).
  3. `normSq_det_le_det_conjTranspose_mul_add_eps`:
     |det A|² ≤ Re(det(Aᴴ A + ε² I)) for every complex matrix A and real ε.
  4. `toeplitz_halfPlane_blockTriangular`: For any 2D symbol supported in
     {m₁ ≥ 0}, T_L is block lower-triangular along the first lattice coordinate
     (used in Theorem 3).
-/


import Mathlib


open Matrix Complex
open scoped ComplexOrder

set_option maxHeartbeats 2000000


namespace OQP_M17


section DiagonalSimilarity


variable {d : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]


/-- Real inner product between a shift vector μ : Fin d → ℝ and a lattice site x : Fin d → ℤ. -/
noncomputable def latticeDot (μ : Fin d → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, μ i * (x i : ℝ)


lemma latticeDot_sub (μ : Fin d → ℝ) (x y : Fin d → ℤ) :
    latticeDot μ (fun i => x i - y i) = latticeDot μ x - latticeDot μ y := by
  simp only [latticeDot, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]


/-- Finite-section multilevel Toeplitz matrix on a finite index set Λ embedded in ℤ^d. -/
def toeplitzSection (pos : Λ → Fin d → ℤ) (a : (Fin d → ℤ) → ℂ) : Matrix Λ Λ ℂ :=
  fun x y => a (fun i => pos x i - pos y i)


/-- Invertible positive diagonal similarity matrix (D_μ)_{x,x} = exp(μ · pos(x)). -/
noncomputable def diagScale (pos : Λ → Fin d → ℤ) (μ : Fin d → ℝ) : Matrix Λ Λ ℂ :=
  Matrix.diagonal (fun x => ((Real.exp (latticeDot μ (pos x)) : ℝ) : ℂ))


/-- Inverse diagonal similarity matrix (D_μ⁻¹)_{x,x} = exp(-μ · pos(x)). -/
noncomputable def diagScaleInv (pos : Λ → Fin d → ℤ) (μ : Fin d → ℝ) : Matrix Λ Λ ℂ :=
  Matrix.diagonal (fun x => ((Real.exp (-latticeDot μ (pos x)) : ℝ) : ℂ))


lemma diagScale_mul_inv (pos : Λ → Fin d → ℤ) (μ : Fin d → ℝ) :
    diagScale pos μ * diagScaleInv pos μ = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [diagScale, diagScaleInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  · simp [diagScale, diagScaleInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne, Matrix.one_apply, h]


/-- Shifted symbol coefficients c_m = exp(μ · m) * a_m. -/
noncomputable def shiftedCoeff (μ : Fin d → ℝ) (a : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun m => ((Real.exp (latticeDot μ m) : ℝ) : ℂ) * a m


/-- Step 1 (Entrywise identity): D_μ T_L(a) D_μ⁻¹ = T_L(shiftedCoeff μ a). -/
theorem diagSim_toeplitz_entry (pos : Λ → Fin d → ℤ) (μ : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) :
    diagScale pos μ * toeplitzSection pos a * diagScaleInv pos μ =
      toeplitzSection pos (shiftedCoeff μ a) := by
  ext x y
  simp only [diagScale, diagScaleInv, toeplitzSection, shiftedCoeff,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [latticeDot_sub]
  have hexp : (↑(Real.exp (latticeDot μ (pos x))) : ℂ) *
      ↑(Real.exp (-latticeDot μ (pos y))) = ↑(Real.exp (latticeDot μ (pos x) - latticeDot μ (pos y))) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]
  rw [← hexp]
  ring


/-- Step 1 (Determinant invariance): det(T_L(a)) = det(T_L(shiftedCoeff μ a)). -/
theorem det_diagSim_toeplitz (pos : Λ → Fin d → ℤ) (μ : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) :
    (toeplitzSection pos (shiftedCoeff μ a)).det = (toeplitzSection pos a).det := by
  rw [← diagSim_toeplitz_entry]
  rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (toeplitzSection pos a).det _,
    ← mul_assoc, ← Matrix.det_mul, diagScale_mul_inv, Matrix.det_one, one_mul]


end DiagonalSimilarity


section PositiveDefiniteRegularization


variable {n : Type*} [Fintype n] [DecidableEq n]


/-- Step 3 (Positive-definite regularization):
    For any complex matrix A and any real ε,
    |det A|² ≤ Re(det(Aᴴ A + ε² I)). -/
theorem normSq_det_le_det_conjTranspose_mul_add_eps
    (A : Matrix n n ℂ) (ε : ℝ) :
    Complex.normSq A.det ≤ ((Aᴴ * A + ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).det).re := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hPSD : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hU_spec : Aᴴ * A = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ :=
    hH.spectral_theorem
  have hShift :
      Aᴴ * A + ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + ε ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hU_spec]
    have h1 : ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun _ => ((ε ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      have hdiag : Matrix.diagonal (fun _ : n => ((ε ^ 2 : ℝ) : ℂ)) =
          ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        · simp [Matrix.diagonal_apply_ne, Matrix.one_apply, hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    have hadd : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : n → ℂ) +
        Matrix.diagonal (fun _ : n => ((ε ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((hH.eigenvalues i + ε ^ 2 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal_apply_eq, Complex.ofReal_add, Function.comp_apply]
      · simp [Matrix.diagonal_apply_ne, hij]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, hadd]
  have hDetA : (Aᴴ * A).det = ∏ i : n, ((hH.eigenvalues i : ℝ) : ℂ) := by
    exact hH.det_eq_prod_eigenvalues
  have hDetShift :
      (Aᴴ * A + ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).det =
        ∏ i : n, ((hH.eigenvalues i + ε ^ 2 : ℝ) : ℂ) := by
    rw [hShift, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.diagonal _).det,
      ← mul_assoc, ← Matrix.det_mul, hU_mul, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hNormSq : (Complex.normSq A.det : ℂ) = (Aᴴ * A).det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    change (Complex.normSq A.det : ℂ) = starRingEnd ℂ A.det * A.det
    rw [mul_comm, Complex.mul_conj]
  have hL : Complex.normSq A.det = ∏ i : n, hH.eigenvalues i := by
    have := congrArg Complex.re (hNormSq.trans hDetA)
    simpa [← Complex.ofReal_prod] using this
  have hR : ((Aᴴ * A + ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).det).re =
      ∏ i : n, (hH.eigenvalues i + ε ^ 2) := by
    rw [hDetShift, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hL, hR]
  apply Finset.prod_le_prod₀
  · intro i _
    exact hPSD.eigenvalues_nonneg i
  · intro i _
    linarith [sq_nonneg ε]


end PositiveDefiniteRegularization


section HalfPlaneBlockTriangular


variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]


/-- Theorem 3 (Block lower-triangularity along the first lattice coordinate):
    If a 2D symbol a(m₁, m₂) vanishes whenever m₁ < 0, then T_L(a) is block
    lower-triangular with respect to the projection x ↦ (pos x) 0. -/
theorem toeplitz_halfPlane_blockTriangular
    (pos : Λ → Fin 2 → ℤ) (a : (Fin 2 → ℤ) → ℂ)
    (hHalf : ∀ m : Fin 2 → ℤ, m 0 < 0 → a m = 0) :
    (toeplitzSection pos a).BlockTriangular (fun x => - (pos x 0)) := by
  intro x y hlt
  simp only [toeplitzSection]
  apply hHalf
  change pos x 0 - pos y 0 < 0
  linarith


end HalfPlaneBlockTriangular


end OQP_M17
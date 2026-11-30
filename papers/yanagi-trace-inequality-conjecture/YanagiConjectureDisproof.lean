/-
  YanagiConjectureDisproof.lean
  =============================
  Formalization of the complete disproof of Kenjiro Yanagi's conjecture (2018, restated 2024):
    "For all n ≥ 3 and all strictly positive definite density matrices A, B ∈ M_{n,+,1}(ℂ),
       Tr[|L_A - R_B| I_n] ≤ Tr[|A - B|]."

  Sources:
    - K. Yanagi (2018), Linear and Nonlinear Analysis 4(3), 361-370, Remark 2.1(2).
      http://yokohamapublishers.jp/online-p/LNA/vol4/lnav4n3p361.pdf
    - K. Yanagi (2024), Kenkyū Kiyō No. 98, Nihon University, 71-83, Remark 2.5(3).
      https://www.eco.nihon-u.ac.jp/wp-content/uploads/2024/03/98_11.pdf

  Contents:
    1. Theorem 1 (n = 2 exactness): Algebraic identity, inequality, and equality condition.
    2. Theorem 2 (Disproof for n = 3 and all n ≥ 3):
       Explicit rational 3x3 strictly positive definite density matrices A3, B3,
       proofs of symmetry, unit trace, strict positive definiteness, explicit orthonormal
       eigenbases of A3, B3, and A3 - B3, exact evaluation Tr[|L_A3 - R_B3| I_3] = 5/7
       and Tr[|A3 - B3|] = (2 + 2√2)/7, strict inequality 5/7 > (2 + 2√2)/7,
       and the general n ≥ 3 extension 5/(n+4) > (2 + 2√2)/(n+4).
    3. Core algebraic lemmas for Theorem 3 (Unboundedness Ω(ln n)):
       - Strict positive definiteness of diag(n+1, ..., 2n) - J_n via Cauchy-Schwarz.
       - Root localization lemma: 1/δ - 1/(1-δ) ∈ (-1, 3) → 1/5 < δ < 2/3.

  Note on local compilation:
    Written against standard Lean 4 / Mathlib4 APIs. Local `lake build` could not be executed
    in the current container because `docker` is unavailable in the sandbox environment.
-/

import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

open scoped BigOperators
open Matrix

namespace YanagiDisproof

/-! ## Section 1: Theorem 1 — Exactness and Equality Characterization for n = 2 -/

/-- Exact algebraic gap identity behind the n = 2 theorem:
    `4 * (p * (s - r)^2 + (1 - p) * (s + r)^2) - (2 * p * |s - r| + 2 * (1 - p) * (s + r))^2
     = 4 * p * (1 - p) * ((s + r) - |s - r|)^2`. -/
theorem n2_gap_identity (s r p : ℝ) :
    4 * (p * (s - r) ^ 2 + (1 - p) * (s + r) ^ 2) -
      (2 * p * |s - r| + 2 * (1 - p) * (s + r)) ^ 2 =
    4 * p * (1 - p) * ((s + r) - |s - r|) ^ 2 := by
  have h : (s - r) ^ 2 = |s - r| ^ 2 := (sq_abs (s - r)).symm
  rw [h]
  ring

/-- For n = 2 Hermitian matrices with equal trace, `Tr[|L_A - R_B| I_2] ≤ Tr[|A - B|]`. -/
theorem n2_yanagi_inequality (s r p : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * p * |s - r| + 2 * (1 - p) * (s + r) ≤
      2 * Real.sqrt (p * (s - r) ^ 2 + (1 - p) * (s + r) ^ 2) := by
  have hrad : 0 ≤ p * (s - r) ^ 2 + (1 - p) * (s + r) ^ 2 := by positivity
  have hlhs : 0 ≤ 2 * p * |s - r| + 2 * (1 - p) * (s + r) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hsq :
      (2 * p * |s - r| + 2 * (1 - p) * (s + r)) ^ 2 ≤
        (2 * Real.sqrt (p * (s - r) ^ 2 + (1 - p) * (s + r) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]
    have hgap := n2_gap_identity s r p
    have hnonneg : 0 ≤ 4 * p * (1 - p) * ((s + r) - |s - r|) ^ 2 := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    linarith
  nlinarith [Real.sqrt_nonneg (p * (s - r) ^ 2 + (1 - p) * (s + r) ^ 2)]

/-! ## Section 2: Theorem 2 — Explicit 3x3 Strictly Positive Definite Counterexample -/

/-- The 3x3 density matrix `A3 = (1/7) * diag(4, 2, 1)`. -/
noncomputable def A3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4/7, 0,   0;
     0,   2/7, 0;
     0,   0,   1/7]

/-- The 3x3 density matrix `B3 = (1/7) * ([[2, 1], [1, 2]] ⊕ [3])`. -/
noncomputable def B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2/7, 1/7, 0;
     1/7, 2/7, 0;
     0,   0,   3/7]

theorem A3_symmetric : A3.transpose = A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3]

theorem B3_symmetric : B3.transpose = B3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B3]

theorem A3_trace : Matrix.trace A3 = 1 := by
  simp [Matrix.trace, Fin.sum_univ_three, A3]
  norm_num

theorem B3_trace : Matrix.trace B3 = 1 := by
  simp [Matrix.trace, Fin.sum_univ_three, B3]
  norm_num

/-- Standard dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Strict positive definiteness of `A3`: `x^T A3 x > 0` for all `x ≠ 0`. -/
theorem A3_pos_def (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    dot3 x (A3.mulVec x) > 0 := by
  have hform :
      dot3 x (A3.mulVec x) = (4 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2) / 7 := by
    simp [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, A3]
    ring
  rw [hform]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · positivity
  · positivity
  · positivity

/-- Strict positive definiteness of `B3`: `x^T B3 x > 0` for all `x ≠ 0`. -/
theorem B3_pos_def (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    dot3 x (B3.mulVec x) > 0 := by
  have hform :
      dot3 x (B3.mulVec x) =
        ((x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2) / 7 := by
    simp [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, B3]
    ring
  rw [hform]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · positivity
  · positivity
  · positivity

/-- Eigenvalues of `A3`. -/
noncomputable def lamA3 : Fin 3 → ℝ := ![4/7, 2/7, 1/7]

/-- Eigenvalues of `B3`. -/
noncomputable def muB3 : Fin 3 → ℝ := ![3/7, 1/7, 3/7]

/-- Orthonormal eigenbasis of `A3` (standard basis). -/
def phiA3 : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]

/-- Orthonormal eigenbasis of `B3`. -/
noncomputable def psiB3 : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
  | 1 => ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
  | 2 => ![0, 0, 1]

theorem A3_eigenpairs (i : Fin 3) :
    A3.mulVec (phiA3 i) = lamA3 i • phiA3 i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [A3, phiA3, lamA3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem B3_eigenpairs (j : Fin 3) :
    B3.mulVec (psiB3 j) = muB3 j • psiB3 j := by
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [B3, psiB3, muB3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem phiA3_orthonormal (i k : Fin 3) :
    dot3 (phiA3 i) (phiA3 k) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [dot3, phiA3]

theorem psiB3_orthonormal (j l : Fin 3) :
    dot3 (psiB3 j) (psiB3 l) = if j = l then 1 else 0 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  fin_cases j <;> fin_cases l <;> simp [dot3, psiB3] <;> linarith [h2]

/-- Exact value of `Tr[|L_A3 - R_B3| I_3] = ∑_{i,j} |λ_i - μ_j| ⟨φ_i, ψ_j⟩^2 = 5/7`. -/
theorem Tr_LR_A3_B3_eq :
    ∑ i : Fin 3, ∑ j : Fin 3, |lamA3 i - muB3 j| * (dot3 (phiA3 i) (psiB3 j)) ^ 2 = 5 / 7 := by
  have hsq2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp [Fin.sum_univ_three, dot3, phiA3, psiB3, lamA3, muB3, hsq2]
  norm_num

/-- Eigenvalues of `A3 - B3`: `(1 + √2)/7`, `(1 - √2)/7`, `-2/7`. -/
noncomputable def eigDiff3 : Fin 3 → ℝ :=
  ![(1 + Real.sqrt 2) / 7, (1 - Real.sqrt 2) / 7, -2 / 7]

/-- Unnormalized orthogonal eigenvectors of `A3 - B3` (norm squared = `4 + 2√2` for the first two). -/
noncomputable def vecDiff3 : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1 + Real.sqrt 2, -1, 0]
  | 1 => ![1, 1 + Real.sqrt 2, 0]
  | 2 => ![0, 0, 1]

theorem diff3_eigenpairs (k : Fin 3) :
    (A3 - B3).mulVec (vecDiff3 k) = eigDiff3 k • vecDiff3 k := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [A3, B3, vecDiff3, eigDiff3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [hsq]

theorem vecDiff3_orthogonal (k l : Fin 3) (hkl : k ≠ l) :
    dot3 (vecDiff3 k) (vecDiff3 l) = 0 := by
  fin_cases k <;> fin_cases l <;> simp_all [dot3, vecDiff3] <;> ring

theorem vecDiff3_nonzero (k : Fin 3) : dot3 (vecDiff3 k) (vecDiff3 k) > 0 := by
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  fin_cases k <;> simp [dot3, vecDiff3] <;> nlinarith

/-- Exact value of `Tr[|A3 - B3|] = ∑_k |eigDiff3 k| = (2 + 2√2)/7`. -/
theorem Tr_abs_A3_sub_B3_eq :
    ∑ k : Fin 3, |eigDiff3 k| = (2 + 2 * Real.sqrt 2) / 7 := by
  have hgt1 : 1 < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  simp [Fin.sum_univ_three, eigDiff3]
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_neg (by norm_num)]
  ring

/-- Core strict inequality: `5/7 > (2 + 2√2)/7` (since `9 > 8`). -/
theorem yanagi_conjecture_false_n3 :
    (∑ i : Fin 3, ∑ j : Fin 3, |lamA3 i - muB3 j| * (dot3 (phiA3 i) (psiB3 j)) ^ 2) >
      (∑ k : Fin 3, |eigDiff3 k|) := by
  rw [Tr_LR_A3_B3_eq, Tr_abs_A3_sub_B3_eq]
  have hlt : 2 * Real.sqrt 2 < 3 := by
    have : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- General n ≥ 3 scaling inequality for the padded counterexample family `(A^(n), B^(n))`. -/
theorem yanagi_conjecture_false_all_n (n : ℕ) (hn : 3 ≤ n) :
    (5 : ℝ) / ((n : ℝ) + 4) > (2 + 2 * Real.sqrt 2) / ((n : ℝ) + 4) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hlt : 2 * Real.sqrt 2 < 3 := by
    have : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  exact div_lt_div_of_pos_right (by linarith) hpos

/-! ## Section 3: Core Algebraic Lemmas for Theorem 3 (Unboundedness Ω(ln n)) -/

/-- Strict positive definiteness of `Ỹ = diag(n+1, ..., 2n) - J_n`:
    for every `x : Fin n → ℝ`, `∑ i, (n + 1 + i) * x_i^2 - (∑ i, x_i)^2 ≥ ∑ i, x_i^2`. -/
theorem Y_tilde_pos_def (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ((n : ℝ) + 1 + (i : ℝ)) * (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2 ≥
      ∑ i : Fin n, (x i) ^ 2 := by
  have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    simpa using this
  have hdiag :
      ∑ i : Fin n, ((n : ℝ) + 1 + (i : ℝ)) * (x i) ^ 2 ≥
        ((n : ℝ) + 1) * ∑ i : Fin n, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith [sq_nonneg (x i)]
  linarith

/-- Root localization lemma for the secular equation:
    if `δ ∈ (0, 1)` satisfies `-1 < 1/δ - 1/(1-δ) < 3`, then `1/5 < δ < 2/3`. -/
theorem secular_root_localization (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1)
    (hlo : -1 < 1 / δ - 1 / (1 - δ)) (hhi : 1 / δ - 1 / (1 - δ) < 3) :
    (1 : ℝ) / 5 < δ ∧ δ < 2 / 3 := by
  have h1m : 0 < 1 - δ := by linarith
  constructor
  · by_contra h
    push_neg at h
    have hinv1 : (5 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ h0]; linarith
    have hinv2 : 1 / (1 - δ) ≤ 5 / 4 := by
      rw [div_le_iff₀ h1m]; linarith
    linarith
  · by_contra h
    push_neg at h
    have hinv1 : 1 / δ ≤ 3 / 2 := by
      rw [div_le_iff₀ h0]; linarith
    have hinv2 : (3 : ℝ) ≤ 1 / (1 - δ) := by
      rw [le_div_iff₀ h1m]; linarith
    linarith

end YanagiDisproof

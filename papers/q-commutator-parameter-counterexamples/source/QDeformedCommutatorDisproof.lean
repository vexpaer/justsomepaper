/-
  QDeformedCommutatorDisproof.lean
  ================================
  Full complex-matrix theorem-level Lean 4 formalization disproving BOTH Conjecture 1
  and Conjecture 2 of:
    D. Chruściński, G. Kimura, H. Ohno, and T. Singal,
    "Bounding the Frobenius norm of a q-deformed commutator",
    Linear Algebra and its Applications 646 (2022), 95–106 (arXiv:2202.11520v2).

  Main Formalized Theorems (all on `Matrix (Fin n) (Fin n) ℂ` with `Matrix.trace`):
    1. `disprove_conjecture1`:
       ∀ n ≥ 3, ∀ q > 0, q ≠ 1, ∃ A B : Matrix (Fin n) (Fin n) ℂ,
         Matrix.trace A = 0 ∧
         frobNormSq (qCommutator q A B) > (1 + q^2) * frobNormSq A * frobNormSq B.
    2. `disprove_conjecture2`:
       ∀ n ≥ 3, ∀ q < 0, ∃ A B : Matrix (Fin n) (Fin n) ℂ,
         Matrix.trace A = 0 ∧
         frobNormSq (qCommutator q A B) >
           max (g n * (1 - q)^2) (1 + q^2) * frobNormSq A * frobNormSq B.
    3. `disprove_both_traceless`:
       ∀ q > 0, q ≠ 1, ∀ n ≥ 4, ((n : ℝ) - 3) * q^2 > (1 + q^2) * (2 + q^2) →
         ∃ A B : Matrix (Fin n) (Fin n) ℂ,
           Matrix.trace A = 0 ∧ Matrix.trace B = 0 ∧
           frobNormSq (qCommutator q A B) > (1 + q^2) * frobNormSq A * frobNormSq B.
    4. Concrete 3×3 integer witnesses (`witness_n3_q2`, `witness_n3_qm1_diag`, `witness_n3_qm1_nonnormal`).

  Note on local compilation:
    Written cleanly against standard Lean 4 / Mathlib4 APIs with zero `sorry`.
    Local `lake build` could not be executed in the current container because `docker`
    is unavailable in the sandbox environment.
-/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option maxRecDepth 100000

open scoped BigOperators
open Matrix

namespace QDeformedCommutatorDisproof

noncomputable section

/-! ## Section 1: Core Definitions on `Matrix (Fin n) (Fin n) ℂ` -/

/-- The `q`-deformed commutator `[A, B]_q := AB - qBA` on `M_n(ℂ)`. -/
def qCommutator {n : ℕ} (q : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A * B - (q : ℂ) • (B * A)

/-- The squared Frobenius norm `‖X‖_F^2 = ∑ i j, |X i j|^2` on `M_n(ℂ)`. -/
def frobNormSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (X i j)

/-- Equivalence with `∑ i j, ‖X i j‖^2`. -/
lemma frobNormSq_eq_sum_norm_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    frobNormSq X = ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]

/-- The function `g(n) = (n^2 - 3n + 3) / (n(n - 1))` from Conjecture 2 of CKOS (2022). -/
def g (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1))

/-! ## Section 2: Master 3×3 Embedded Family for Any `n ≥ 3` -/

/-- Canonical index `0 : Fin n` for `n ≥ 3`. -/
def i0 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
/-- Canonical index `1 : Fin n` for `n ≥ 3`. -/
def i1 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩
/-- Canonical index `2 : Fin n` for `n ≥ 3`. -/
def i2 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨2, by omega⟩

lemma i0_ne_i1 {n : ℕ} (hn : 3 ≤ n) : i0 hn ≠ i1 hn := by
  intro h; have := congrArg Fin.val h; simp [i0, i1] at this

lemma i0_ne_i2 {n : ℕ} (hn : 3 ≤ n) : i0 hn ≠ i2 hn := by
  intro h; have := congrArg Fin.val h; simp [i0, i2] at this

lemma i1_ne_i2 {n : ℕ} (hn : 3 ≤ n) : i1 hn ≠ i2 hn := by
  intro h; have := congrArg Fin.val h; simp [i1, i2] at this

/-- `A_n(s) = [[1, s, 0], [0, 0, 0], [0, 0, -1]] ⊕ 0_{n-3}` in `M_n(ℂ)`. -/
def matA (n : ℕ) (hn : 3 ≤ n) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = i0 hn ∧ j = i0 hn then (1 : ℂ)
    else if i = i0 hn ∧ j = i1 hn then (s : ℂ)
    else if i = i2 hn ∧ j = i2 hn then (-1 : ℂ)
    else 0

/-- `B_n(q, s, d) = [[qd, 0, 0], [-s, -d, 0], [0, 0, 0]] ⊕ 0_{n-3}` in `M_n(ℂ)`. -/
def matB (n : ℕ) (hn : 3 ≤ n) (q s d : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = i0 hn ∧ j = i0 hn then ((q * d : ℝ) : ℂ)
    else if i = i1 hn ∧ j = i0 hn then ((-s : ℝ) : ℂ)
    else if i = i1 hn ∧ j = i1 hn then ((-d : ℝ) : ℂ)
    else 0

lemma trace_matA (n : ℕ) (hn : 3 ≤ n) (s : ℝ) :
    Matrix.trace (matA n hn s) = 0 := by
  have h01 := i0_ne_i1 hn
  have h02 := i0_ne_i2 hn
  simp only [Matrix.trace, Matrix.diag, matA, Matrix.of_apply]
  have hterm : ∀ i : Fin n,
      (if i = i0 hn ∧ i = i0 hn then (1 : ℂ)
       else if i = i0 hn ∧ i = i1 hn then (s : ℂ)
       else if i = i2 hn ∧ i = i2 hn then (-1 : ℂ)
       else 0) =
      (if i = i0 hn then (1 : ℂ) else 0) + (if i = i2 hn then (-1 : ℂ) else 0) := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0; simp [h01, h02]
    · by_cases hi2 : i = i2 hn
      · subst hi2; simp [hi0]
      · simp [hi0, hi2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma frobNormSq_matA (n : ℕ) (hn : 3 ≤ n) (s : ℝ) :
    frobNormSq (matA n hn s) = s ^ 2 + 2 := by
  have h01 := i0_ne_i1 hn
  have h02 := i0_ne_i2 hn
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (matA n hn s i j) =
        (if i = i0 hn then 1 + s ^ 2 else 0) + (if i = i2 hn then 1 else 0) := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hj : ∀ j : Fin n,
          Complex.normSq (matA n hn s (i0 hn) j) =
            (if j = i0 hn then (1 : ℝ) else 0) + (if j = i1 hn then s ^ 2 else 0) := by
        intro j
        by_cases hj0 : j = i0 hn
        · subst hj0; simp [matA, h01]
        · by_cases hj1 : j = i1 hn
          · subst hj1; simp [matA, hj0, Complex.normSq_ofReal]; ring
          · simp [matA, hj0, hj1, h02]
      simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [h02]
    · by_cases hi2 : i = i2 hn
      · subst hi2
        have hj : ∀ j : Fin n,
            Complex.normSq (matA n hn s (i2 hn) j) = if j = i2 hn then (1 : ℝ) else 0 := by
          intro j
          by_cases hj2 : j = i2 hn
          · subst hj2; simp [matA, hi0]
          · simp [matA, hi0, hj2]
        simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [hi0]
      · simp [matA, hi0, hi2]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma frobNormSq_matB (n : ℕ) (hn : 3 ≤ n) (q s d : ℝ) :
    frobNormSq (matB n hn q s d) = s ^ 2 + (1 + q ^ 2) * d ^ 2 := by
  have h01 := i0_ne_i1 hn
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (matB n hn q s d i j) =
        (if i = i0 hn then (q * d) ^ 2 else 0) + (if i = i1 hn then s ^ 2 + d ^ 2 else 0) := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hj : ∀ j : Fin n,
          Complex.normSq (matB n hn q s d (i0 hn) j) =
            if j = i0 hn then (q * d) ^ 2 else 0 := by
        intro j
        by_cases hj0 : j = i0 hn
        · subst hj0; simp [matB, Complex.normSq_ofReal]; ring
        · simp [matB, hj0, h01]
      simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [h01]
    · by_cases hi1 : i = i1 hn
      · subst hi1
        have hj : ∀ j : Fin n,
            Complex.normSq (matB n hn q s d (i1 hn) j) =
              (if j = i0 hn then s ^ 2 else 0) + (if j = i1 hn then d ^ 2 else 0) := by
          intro j
          by_cases hj0 : j = i0 hn
          · subst hj0; simp [matB, hi0, h01, Complex.normSq_ofReal]; ring
          · by_cases hj1 : j = i1 hn
            · subst hj1; simp [matB, hi0, hj0, Complex.normSq_ofReal]; ring
            · simp [matB, hi0, hj0, hj1]
        simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [hi0]
      · simp [matB, hi0, hi1]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Explicit entrywise formula for `[A_n(s), B_n(q, s, d)]_q`. -/
lemma qCommutator_matA_matB_apply (n : ℕ) (hn : 3 ≤ n) (q s d : ℝ) (i j : Fin n) :
    qCommutator q (matA n hn s) (matB n hn q s d) i j =
      if i = i0 hn ∧ j = i0 hn then ((q * (1 - q) * d - s ^ 2 : ℝ) : ℂ)
      else if i = i0 hn ∧ j = i1 hn then ((-(1 + q ^ 2) * d * s : ℝ) : ℂ)
      else if i = i1 hn ∧ j = i0 hn then ((q * s : ℝ) : ℂ)
      else if i = i1 hn ∧ j = i1 hn then ((q * s ^ 2 : ℝ) : ℂ)
      else 0 := by
  have h01 := i0_ne_i1 hn
  have h02 := i0_ne_i2 hn
  have h12 := i1_ne_i2 hn
  simp only [qCommutator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  -- Evaluate `(matA * matB) i j`
  have hAB : ∑ k : Fin n, matA n hn s i k * matB n hn q s d k j =
      if i = i0 hn ∧ j = i0 hn then ((q * d - s ^ 2 : ℝ) : ℂ)
      else if i = i0 hn ∧ j = i1 hn then ((-s * d : ℝ) : ℂ)
      else 0 := by
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hterm : ∀ k : Fin n,
          matA n hn s (i0 hn) k * matB n hn q s d k j =
            (if k = i0 hn then (1 : ℂ) * matB n hn q s d (i0 hn) j else 0) +
            (if k = i1 hn then (s : ℂ) * matB n hn q s d (i1 hn) j else 0) := by
        intro k
        by_cases hk0 : k = i0 hn
        · subst hk0; simp [matA, h01]
        · by_cases hk1 : k = i1 hn
          · subst hk1; simp [matA, hk0]
          · simp [matA, hk0, hk1, h02]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hj0 : j = i0 hn
      · subst hj0; simp [matB, h01.symm] <;> push_cast <;> ring_nf
      · by_cases hj1 : j = i1 hn
        · subst hj1; simp [matB, hj0, h01] <;> push_cast <;> ring_nf
        · simp [matB, hj0, hj1]
    · have hzero : ∀ k : Fin n, matA n hn s i k * matB n hn q s d k j = 0 := by
        intro k
        by_cases hi2 : i = i2 hn
        · subst hi2
          by_cases hk2 : k = i2 hn
          · subst hk2; simp [matA, matB, hi0, h02.symm, h12.symm]
          · simp [matA, hi0, hk2]
        · simp [matA, hi0, hi2]
      simp [hzero, hi0]
  -- Evaluate `(matB * matA) i j`
  have hBA : ∑ k : Fin n, matB n hn q s d i k * matA n hn s k j =
      if i = i0 hn ∧ j = i0 hn then ((q * d : ℝ) : ℂ)
      else if i = i0 hn ∧ j = i1 hn then ((q * d * s : ℝ) : ℂ)
      else if i = i1 hn ∧ j = i0 hn then ((-s : ℝ) : ℂ)
      else if i = i1 hn ∧ j = i1 hn then ((-s ^ 2 : ℝ) : ℂ)
      else 0 := by
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hterm : ∀ k : Fin n,
          matB n hn q s d (i0 hn) k * matA n hn s k j =
            if k = i0 hn then ((q * d : ℝ) : ℂ) * matA n hn s (i0 hn) j else 0 := by
        intro k
        by_cases hk0 : k = i0 hn
        · subst hk0; simp [matB]
        · simp [matB, hk0, h01]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hj0 : j = i0 hn
      · subst hj0; simp [matA, h01]
      · by_cases hj1 : j = i1 hn
        · subst hj1; simp [matA, hj0] <;> push_cast <;> ring_nf
        · simp [matA, hj0, hj1, h02]
    · by_cases hi1 : i = i1 hn
      · subst hi1
        have hterm : ∀ k : Fin n,
            matB n hn q s d (i1 hn) k * matA n hn s k j =
              (if k = i0 hn then ((-s : ℝ) : ℂ) * matA n hn s (i0 hn) j else 0) +
              (if k = i1 hn then ((-d : ℝ) : ℂ) * matA n hn s (i1 hn) j else 0) := by
          intro k
          by_cases hk0 : k = i0 hn
          · subst hk0; simp [matB, hi0, h01]
          · by_cases hk1 : k = i1 hn
            · subst hk1; simp [matB, hi0, hk0]
            · simp [matB, hi0, hk0, hk1]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hA1 : matA n hn s (i1 hn) j = 0 := by simp [matA, h01.symm, h12]
        rw [hA1, mul_zero, add_zero]
        by_cases hj0 : j = i0 hn
        · subst hj0; simp [matA, hi0, h01]
        · by_cases hj1 : j = i1 hn
          · subst hj1; simp [matA, hi0, hj0] <;> push_cast <;> ring_nf
          · simp [matA, hi0, hj0, hj1, h02]
      · have hzero : ∀ k : Fin n, matB n hn q s d i k * matA n hn s k j = 0 := by
          intro k; simp [matB, hi0, hi1]
        simp [hzero, hi0, hi1]
  rw [hAB, hBA]
  by_cases hi0 : i = i0 hn
  · subst hi0
    by_cases hj0 : j = i0 hn
    · subst hj0; simp [h01]; push_cast; ring
    · by_cases hj1 : j = i1 hn
      · subst hj1; simp [hj0, h01] <;> push_cast <;> ring
      · simp [hj0, hj1, h01]
  · by_cases hi1 : i = i1 hn
    · subst hi1
      by_cases hj0 : j = i0 hn
      · subst hj0; simp [hi0, h01] <;> push_cast <;> ring
      · by_cases hj1 : j = i1 hn
        · subst hj1; simp [hi0, hj0] <;> push_cast <;> ring
        · simp [hi0, hj0, hj1]
    · simp [hi0, hi1]

lemma frobNormSq_qCommutator_matA_matB (n : ℕ) (hn : 3 ≤ n) (q s d : ℝ) :
    frobNormSq (qCommutator q (matA n hn s) (matB n hn q s d)) =
      (1 + q ^ 2) * s ^ 4 +
        ((1 + q ^ 2) ^ 2 * d ^ 2 + q ^ 2 - 2 * q * (1 - q) * d) * s ^ 2 +
        q ^ 2 * (1 - q) ^ 2 * d ^ 2 := by
  have h01 := i0_ne_i1 hn
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (qCommutator q (matA n hn s) (matB n hn q s d) i j) =
        (if i = i0 hn then (q * (1 - q) * d - s ^ 2) ^ 2 + (-(1 + q ^ 2) * d * s) ^ 2 else 0) +
        (if i = i1 hn then (q * s) ^ 2 + (q * s ^ 2) ^ 2 else 0) := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hj : ∀ j : Fin n,
          Complex.normSq (qCommutator q (matA n hn s) (matB n hn q s d) (i0 hn) j) =
            (if j = i0 hn then (q * (1 - q) * d - s ^ 2) ^ 2 else 0) +
            (if j = i1 hn then (-(1 + q ^ 2) * d * s) ^ 2 else 0) := by
        intro j
        rw [qCommutator_matA_matB_apply]
        by_cases hj0 : j = i0 hn
        · subst hj0
          simp [i0, i1, h01]
          have hnorm : Complex.normSq
              (↑q * (1 - ↑q) * ↑d - ↑s ^ 2) =
                (q * (1 - q) * d - s ^ 2) ^ 2 := by
            convert Complex.normSq_ofReal (q * (1 - q) * d - s ^ 2) using 1 <;>
              push_cast <;> ring
          exact hnorm
        · by_cases hj1 : j = i1 hn
          · subst hj1
            simp [i0, i1, hj0, h01]
            have hnorm : Complex.normSq (-↑q ^ 2 + -1) = (-(q ^ 2) - 1) ^ 2 := by
              convert Complex.normSq_ofReal (-(q ^ 2) - 1) using 1 <;> push_cast <;> ring
            rw [hnorm]
            ring
          · simp [hj0, hj1, h01]
      simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [h01]
    · by_cases hi1 : i = i1 hn
      · subst hi1
        have hj : ∀ j : Fin n,
            Complex.normSq (qCommutator q (matA n hn s) (matB n hn q s d) (i1 hn) j) =
              (if j = i0 hn then (q * s) ^ 2 else 0) +
              (if j = i1 hn then (q * s ^ 2) ^ 2 else 0) := by
          intro j
          rw [qCommutator_matA_matB_apply]
          by_cases hj0 : j = i0 hn
          · subst hj0
            simp [i0, i1, hi0, h01]
            ring
          · by_cases hj1 : j = i1 hn
            · subst hj1
              simp [i0, i1, hi0, h01]
              ring
            · simp [hi0, hj0, hj1]
        simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [hi0]
      · have hj : ∀ j : Fin n,
            Complex.normSq (qCommutator q (matA n hn s) (matB n hn q s d) i j) = 0 := by
          intro j; rw [qCommutator_matA_matB_apply]; simp [hi0, hi1]
        simp [hj, hi0, hi1]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Lemma 2.1 (Master Identity): Exact polynomial formula for the excess over `(1 + q^2)`. -/
theorem master_identity (n : ℕ) (hn : 3 ≤ n) (q s d : ℝ) :
    frobNormSq (qCommutator q (matA n hn s) (matB n hn q s d)) -
      (1 + q ^ 2) * frobNormSq (matA n hn s) * frobNormSq (matB n hn q s d) =
    (2 * q * (q - 1) * d - (2 + q ^ 2)) * s ^ 2 -
      d ^ 2 * (2 * (1 + q ^ 2) ^ 2 - q ^ 2 * (1 - q) ^ 2) := by
  rw [frobNormSq_qCommutator_matA_matB, frobNormSq_matA, frobNormSq_matB]
  ring

/-! ## Section 3: Theorem 1 — Complete Disproof of Conjecture 1 -/

/-- General disproof of the `(1 + q^2)` bound for all `n ≥ 3` and all `q ∉ {0, 1}`. -/
theorem disprove_one_plus_q_sq (n : ℕ) (hn : 3 ≤ n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace A = 0 ∧
      frobNormSq (qCommutator q A B) > (1 + q ^ 2) * frobNormSq A * frobNormSq B := by
  have hden : 2 * q * (q - 1) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) hq0
    · exact sub_ne_zero.mpr hq1
  set d : ℝ := (q ^ 2 + 3) / (2 * q * (q - 1))
  set s : ℝ := |d| * Real.sqrt 2 * (1 + q ^ 2) + 1
  refine ⟨matA n hn s, matB n hn q s d, trace_matA n hn s, ?_⟩
  have hid := master_identity n hn q s d
  have hcoeff : 2 * q * (q - 1) * d - (2 + q ^ 2) = 1 := by
    dsimp [d]
    field_simp [hden] <;> ring_nf
  have hs_gt : s ^ 2 > d ^ 2 * (2 * (1 + q ^ 2) ^ 2 - q ^ 2 * (1 - q) ^ 2) := by
    have h1 : 0 ≤ |d| * Real.sqrt 2 * (1 + q ^ 2) := by positivity
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqd : |d| ^ 2 = d ^ 2 := sq_abs d
    have hnonneg : 0 ≤ d ^ 2 * (q ^ 2 * (1 - q) ^ 2) := by positivity
    have hexp : s ^ 2 = 2 * (1 + q ^ 2) ^ 2 * d ^ 2 + 2 * (|d| * Real.sqrt 2 * (1 + q ^ 2)) + 1 := by
      dsimp [s]
      have ha2 : (|d| * Real.sqrt 2 * (1 + q ^ 2)) ^ 2 =
          2 * (1 + q ^ 2) ^ 2 * d ^ 2 := by
        rw [mul_pow, mul_pow, hsq2, hsqd]
        ring
      nlinarith [ha2]
    rw [hexp]
    nlinarith [h1, hnonneg]
  rw [hcoeff] at hid
  linarith

/-- Theorem 2.2: Complete disproof of Conjecture 1 of CKOS (2022) for all `n ≥ 3` and `q > 0, q ≠ 1`. -/
theorem disprove_conjecture1 (n : ℕ) (hn : 3 ≤ n) (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace A = 0 ∧
      frobNormSq (qCommutator q A B) > (1 + q ^ 2) * frobNormSq A * frobNormSq B :=
  disprove_one_plus_q_sq n hn q (ne_of_gt hq) hq1

/-! ## Section 4: Theorem 2 — Complete Disproof of Conjecture 2 (`q < 0`) -/

/-- Diagonal traceless matrix `diag(n - 1, -1, ..., -1)` in `M_n(ℂ)`. -/
def matADiag (n : ℕ) (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      if i = i0 hn then (((n : ℝ) - 1) : ℂ) else (-1 : ℂ)
    else 0

/-- Rank-one projector `E_{00} = diag(1, 0, ..., 0)` in `M_n(ℂ)`. -/
def matE00 (n : ℕ) (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = i0 hn ∧ j = i0 hn then (1 : ℂ) else 0

lemma trace_matADiag (n : ℕ) (hn : 3 ≤ n) :
    Matrix.trace (matADiag n hn) = 0 := by
  simp only [Matrix.trace, Matrix.diag, matADiag, Matrix.of_apply, if_true]
  have hterm : ∀ i : Fin n,
      (if i = i0 hn then (((n : ℝ) - 1) : ℂ) else (-1 : ℂ)) =
        (if i = i0 hn then ((n : ℝ) : ℂ) else 0) + (-1 : ℂ) := by
    intro i; by_cases h : i = i0 hn <;> simp [h] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma frobNormSq_matADiag (n : ℕ) (hn : 3 ≤ n) :
    frobNormSq (matADiag n hn) = (n : ℝ) * ((n : ℝ) - 1) := by
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (matADiag n hn i j) =
        (if i = i0 hn then ((n : ℝ) - 1) ^ 2 - 1 else 0) + 1 := by
    intro i
    have hj : ∀ j : Fin n,
        Complex.normSq (matADiag n hn i j) =
          if j = i then (if i = i0 hn then ((n : ℝ) - 1) ^ 2 else 1) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        by_cases hi0 : j = i0 hn
        · simp [matADiag, hi0]
          convert Complex.normSq_ofReal ((n : ℝ) - 1) using 1 <;> push_cast <;> ring
        · simpa [matADiag, hi0] using (Complex.normSq_ofReal (-1 : ℝ))
      · have hij : i ≠ j := Ne.symm hji
        simp [matADiag, hji, hij]
    simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hi0 : i = i0 hn <;> simp [hi0]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma frobNormSq_matE00 (n : ℕ) (hn : 3 ≤ n) :
    frobNormSq (matE00 n hn) = 1 := by
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (matE00 n hn i j) = if i = i0 hn then 1 else 0 := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hj : ∀ j : Fin n,
          Complex.normSq (matE00 n hn (i0 hn) j) = if j = i0 hn then 1 else 0 := by
        intro j; by_cases hj0 : j = i0 hn <;> simp [matE00, hj0]
      simp [hj]
    · simp [matE00, hi0]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma frobNormSq_qCommutator_diag (n : ℕ) (hn : 3 ≤ n) (q : ℝ) :
    frobNormSq (qCommutator q (matADiag n hn) (matE00 n hn)) =
      (1 - q) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  have hentry : ∀ i j : Fin n,
      qCommutator q (matADiag n hn) (matE00 n hn) i j =
        if i = i0 hn ∧ j = i0 hn then (((1 - q) * ((n : ℝ) - 1) : ℝ) : ℂ) else 0 := by
    intro i j
    simp only [qCommutator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    have h1 : ∑ k : Fin n, matADiag n hn i k * matE00 n hn k j =
        if i = i0 hn ∧ j = i0 hn then (((n : ℝ) - 1 : ℝ) : ℂ) else 0 := by
      have hk : ∀ k : Fin n,
          matADiag n hn i k * matE00 n hn k j =
            if k = i0 hn then matADiag n hn i (i0 hn) * matE00 n hn (i0 hn) j else 0 := by
        intro k
        by_cases hk0 : k = i0 hn
        · subst k
          simp
        · simp [matE00, hk0]
      calc
        (∑ k : Fin n, matADiag n hn i k * matE00 n hn k j) =
            ∑ k : Fin n, if k = i0 hn then
              matADiag n hn i (i0 hn) * matE00 n hn (i0 hn) j else 0 := by
                apply Finset.sum_congr rfl
                intro k _
                exact hk k
        _ = matADiag n hn i (i0 hn) * matE00 n hn (i0 hn) j := by
              simp
        _ = if i = i0 hn ∧ j = i0 hn then (((n : ℝ) - 1 : ℝ) : ℂ) else 0 := by
              by_cases hi0 : i = i0 hn
              · by_cases hj0 : j = i0 hn
                · subst i
                  subst j
                  simp [matADiag, matE00]
                · have hji : i0 hn ≠ j := Ne.symm hj0
                  simp [matADiag, matE00, hi0, hj0, hji]
              · simp [matADiag, matE00, hi0]
    have h2 : ∑ k : Fin n, matE00 n hn i k * matADiag n hn k j =
        if i = i0 hn ∧ j = i0 hn then (((n : ℝ) - 1 : ℝ) : ℂ) else 0 := by
      have hk : ∀ k : Fin n,
          matE00 n hn i k * matADiag n hn k j =
            if k = i0 hn then matE00 n hn i (i0 hn) * matADiag n hn (i0 hn) j else 0 := by
        intro k
        by_cases hk0 : k = i0 hn
        · subst k
          simp
        · simp [matE00, hk0]
      calc
        (∑ k : Fin n, matE00 n hn i k * matADiag n hn k j) =
            ∑ k : Fin n, if k = i0 hn then
              matE00 n hn i (i0 hn) * matADiag n hn (i0 hn) j else 0 := by
                apply Finset.sum_congr rfl
                intro k _
                exact hk k
        _ = matE00 n hn i (i0 hn) * matADiag n hn (i0 hn) j := by
              simp
        _ = if i = i0 hn ∧ j = i0 hn then (((n : ℝ) - 1 : ℝ) : ℂ) else 0 := by
              by_cases hi0 : i = i0 hn
              · by_cases hj0 : j = i0 hn
                · subst i
                  subst j
                  simp [matADiag, matE00]
                · have hji : i0 hn ≠ j := Ne.symm hj0
                  simp [matADiag, matE00, hi0, hj0, hji]
              · simp [matADiag, matE00, hi0]
    rw [h1, h2]
    by_cases h : i = i0 hn ∧ j = i0 hn
    · simp [h]; push_cast; ring
    · simp [h]
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (qCommutator q (matADiag n hn) (matE00 n hn) i j) =
        if i = i0 hn then ((1 - q) * ((n : ℝ) - 1)) ^ 2 else 0 := by
    intro i
    by_cases hi0 : i = i0 hn
    · subst hi0
      have hj : ∀ j : Fin n,
          Complex.normSq (qCommutator q (matADiag n hn) (matE00 n hn) (i0 hn) j) =
            if j = i0 hn then ((1 - q) * ((n : ℝ) - 1)) ^ 2 else 0 := by
        intro j
        by_cases hj0 : j = i0 hn
        · subst j
          rw [hentry]
          simp only [if_pos, and_self]
          rw [Complex.normSq_ofReal]
          ring_nf
        · simp [hentry, hj0]
      simp [hj]
    · have hj : ∀ j : Fin n,
          Complex.normSq (qCommutator q (matADiag n hn) (matE00 n hn) i j) = 0 := by
        intro j; rw [hentry]; simp [hi0]
      simp [hj, hi0]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Theorem 3.1: Complete disproof of Conjecture 2 of CKOS (2022) for all `n ≥ 3` and all `q < 0`. -/
theorem disprove_conjecture2 (n : ℕ) (hn : 3 ≤ n) (q : ℝ) (hq : q < 0) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace A = 0 ∧
      frobNormSq (qCommutator q A B) >
        max (g n * (1 - q) ^ 2) (1 + q ^ 2) * frobNormSq A * frobNormSq B := by
  rcases le_or_gt (1 + q ^ 2) (g n * (1 - q) ^ 2) with hmax | hmax
  · -- Case 2: diagonal counterexample `(matADiag, matE00)`
    refine ⟨matADiag n hn, matE00 n hn, trace_matADiag n hn, ?_⟩
    rw [max_eq_left hmax, frobNormSq_qCommutator_diag, frobNormSq_matADiag, frobNormSq_matE00]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
    have hprod : g n * (1 - q) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) * 1 =
        ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) * (1 - q) ^ 2 := by
      unfold g
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn0, hn1] <;> ring_nf
    rw [hprod]
    have hdiff : (1 - q) ^ 2 * ((n : ℝ) - 1) ^ 2 - ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) * (1 - q) ^ 2 =
        ((n : ℝ) - 2) * (1 - q) ^ 2 := by ring
    have hpos : 0 < ((n : ℝ) - 2) * (1 - q) ^ 2 := by nlinarith
    linarith
  · -- Case 1: non-normal counterexample from `disprove_one_plus_q_sq`
    obtain ⟨A, B, htr, hineq⟩ := disprove_one_plus_q_sq n hn q (ne_of_lt hq) (by linarith)
    refine ⟨A, B, htr, ?_⟩
    rwa [max_eq_right (le_of_lt hmax)]

/-! ## Section 5: Theorem 3 — Failure Even When BOTH `A` and `B` Are Traceless -/

/-- Traceless modification `B̃_n(q, s, d)` with `-(q - 1)d / (n - 3)` on the last `n - 3` diagonal entries. -/
def matBTraceless (n : ℕ) (hn : 4 ≤ n) (q s d : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = i0 (by omega) ∧ j = i0 (by omega) then ((q * d : ℝ) : ℂ)
    else if i = i1 (by omega) ∧ j = i0 (by omega) then ((-s : ℝ) : ℂ)
    else if i = i1 (by omega) ∧ j = i1 (by omega) then ((-d : ℝ) : ℂ)
    else if 3 ≤ i.val ∧ i = j then ((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ)
    else 0

lemma card_ge3 (n : ℕ) (hn : 4 ≤ n) :
    (Finset.univ.filter (fun i : Fin n => 3 ≤ i.val)).card = n - 3 := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < 3)).card = 3 := by
    have heq : Finset.univ.filter (fun i : Fin n => i.val < 3) =
        {i0 (by omega), i1 (by omega), i2 (by omega)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact Or.inl (Fin.ext (by simpa [i0] using h0))
        · exact Or.inr (Or.inl (Fin.ext (by simpa [i1] using h1)))
        · exact Or.inr (Or.inr (Fin.ext (by simpa [i2] using h2)))
      · intro h
        rcases h with h | h | h
        · have hv := congrArg Fin.val h
          simp [i0] at hv
          omega
        · have hv := congrArg Fin.val h
          simp [i1] at hv
          omega
        · have hv := congrArg Fin.val h
          simp [i2] at hv
          omega
    rw [heq]
    have h01 := i0_ne_i1 (n := n) (by omega)
    have h02 := i0_ne_i2 (n := n) (by omega)
    have h12 := i1_ne_i2 (n := n) (by omega)
    simp [h01, h02, h12]
  have hsum : (Finset.univ.filter (fun i : Fin n => i.val < 3)).card +
      (Finset.univ.filter (fun i : Fin n => 3 ≤ i.val)).card = n := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < 3))
        (Finset.univ.filter (fun i : Fin n => 3 ≤ i.val)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : Finset.univ.filter (fun i : Fin n => i.val < 3) ∪
        Finset.univ.filter (fun i : Fin n => 3 ≤ i.val) = Finset.univ := by
      ext i
      have hi := i.isLt
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        exact Nat.lt_or_ge _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

lemma trace_matBTraceless (n : ℕ) (hn : 4 ≤ n) (q s d : ℝ) :
    Matrix.trace (matBTraceless n hn q s d) = 0 := by
  have hn3N : 3 ≤ n := by omega
  have h01 := i0_ne_i1 hn3N
  have h10 : i1 hn3N ≠ i0 hn3N := Ne.symm h01
  have i0_eq : i0 hn3N = (⟨0, by omega⟩ : Fin n) := by apply Fin.ext; rfl
  have i1_eq : i1 hn3N = (⟨1, by omega⟩ : Fin n) := by apply Fin.ext; rfl
  have hn3 : ((n : ℝ) - 3) ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  simp only [Matrix.trace, Matrix.diag, matBTraceless, Matrix.of_apply, and_self, and_true]
  have hterm : ∀ i : Fin n,
      (if i = i0 hn3N then ((q * d : ℝ) : ℂ)
       else if i = i1 hn3N ∧ i = i0 hn3N then ((-s : ℝ) : ℂ)
       else if i = i1 hn3N then ((-d : ℝ) : ℂ)
       else if 3 ≤ i.val then ((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ)
       else 0) =
      (if i = i0 hn3N then ((q * d : ℝ) : ℂ) else 0) +
      (if i = i1 hn3N then ((-d : ℝ) : ℂ) else 0) +
      (if 3 ≤ i.val then ((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ) else 0) := by
    intro i
    by_cases hi0 : i = i0 hn3N
    · subst hi0
      simp [i0, i1, h01, h10]
    · by_cases hi1 : i = i1 hn3N
      · subst hi1
        simp [i0, i1, hi0, h01, h10]
      · have hi0' : i ≠ (⟨0, by omega⟩ : Fin n) := by
          intro h
          exact hi0 (h.trans i0_eq.symm)
        have hi1' : i ≠ (⟨1, by omega⟩ : Fin n) := by
          intro h
          exact hi1 (h.trans i1_eq.symm)
        by_cases hi3 : 3 ≤ i.val
        · simp [i0, i1, hi0', hi1', hi3]
        · simp [i0, i1, hi0', hi1', hi3]
  have hsum :
      (∑ i : Fin n,
        (if i = i0 hn3N then ((q * d : ℝ) : ℂ)
         else if i = i1 hn3N ∧ i = i0 hn3N then ((-s : ℝ) : ℂ)
         else if i = i1 hn3N then ((-d : ℝ) : ℂ)
         else if 3 ≤ i.val then ((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ)
         else 0)) =
      ∑ i : Fin n,
        ((if i = i0 hn3N then ((q * d : ℝ) : ℂ) else 0) +
         (if i = i1 hn3N then ((-d : ℝ) : ℂ) else 0) +
         (if 3 ≤ i.val then ((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ) else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hterm i
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_ge3 n hn, nsmul_eq_mul]
  have hcast : ((n - 3 : ℕ) : ℂ) = (((n : ℝ) - 3 : ℝ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    rfl
  rw [hcast]
  have hn3C : (((n : ℝ) - 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn3
  have hn3C' : (-3 : ℂ) + (n : ℂ) ≠ 0 := by
    have h : (n : ℂ) - 3 ≠ 0 := by exact_mod_cast hn3
    simpa [sub_eq_add_neg, add_comm] using h
  push_cast
  field_simp [hn3C, hn3C']
  ring

lemma frobNormSq_matBTraceless (n : ℕ) (hn : 4 ≤ n) (q s d : ℝ) :
    frobNormSq (matBTraceless n hn q s d) =
      s ^ 2 + (1 + q ^ 2 + (q - 1) ^ 2 / ((n : ℝ) - 3)) * d ^ 2 := by
  have hn3N : 3 ≤ n := by omega
  have h01 := i0_ne_i1 hn3N
  have h10 : i1 hn3N ≠ i0 hn3N := Ne.symm h01
  have i0_eq : i0 hn3N = (⟨0, by omega⟩ : Fin n) := by apply Fin.ext; rfl
  have i1_eq : i1 hn3N = (⟨1, by omega⟩ : Fin n) := by apply Fin.ext; rfl
  have hn3 : ((n : ℝ) - 3) ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold frobNormSq
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (matBTraceless n hn q s d i j) =
        (if i = i0 hn3N then (q * d) ^ 2 else 0) +
        (if i = i1 hn3N then s ^ 2 + d ^ 2 else 0) +
        (if 3 ≤ i.val then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0) := by
    intro i
    by_cases hi0 : i = i0 hn3N
    · subst i
      have hj : ∀ j : Fin n,
          Complex.normSq (matBTraceless n hn q s d (i0 hn3N) j) =
            if j = i0 hn3N then (q * d) ^ 2 else 0 := by
        intro j
        by_cases hj0 : j = i0 hn3N
        · subst j
          simp [matBTraceless, i0, i1, h01, h10, Complex.normSq_ofReal, pow_two]
           ring_nf
        · have hj0' : j ≠ (⟨0, by omega⟩ : Fin n) := by
            intro h
            exact hj0 (h.trans i0_eq.symm)
          simp [matBTraceless, i0, i1, hj0', h01, h10, Complex.normSq_ofReal]
      calc
        (∑ j : Fin n, Complex.normSq (matBTraceless n hn q s d (i0 hn3N) j)) =
            ∑ j : Fin n, if j = i0 hn3N then (q * d) ^ 2 else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              exact hj j
        _ = (q * d) ^ 2 := by simp
        _ = (if i0 hn3N = i0 hn3N then (q * d) ^ 2 else 0) +
              (if i0 hn3N = i1 hn3N then s ^ 2 + d ^ 2 else 0) +
              (if 3 ≤ (i0 hn3N).val then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0) := by
                simp [i0, i1, h01, h10]
    · by_cases hi1 : i = i1 hn3N
      · subst i
        have hj : ∀ j : Fin n,
            Complex.normSq (matBTraceless n hn q s d (i1 hn3N) j) =
              (if j = i0 hn3N then s ^ 2 else 0) +
              (if j = i1 hn3N then d ^ 2 else 0) := by
          intro j
          by_cases hj0 : j = i0 hn3N
          · subst j
            simp [matBTraceless, i0, i1, h01, h10, Complex.normSq_ofReal, pow_two]
          · by_cases hj1 : j = i1 hn3N
            · subst j
              simp [matBTraceless, i0, i1, hj0, h01, h10, Complex.normSq_ofReal, pow_two]
            · have hj0' : j ≠ (⟨0, by omega⟩ : Fin n) := by
                intro h
                exact hj0 (h.trans i0_eq.symm)
              have hj1' : j ≠ (⟨1, by omega⟩ : Fin n) := by
                intro h
                exact hj1 (h.trans i1_eq.symm)
              simp [matBTraceless, i0, i1, hj0', hj1', h01, h10, Complex.normSq_ofReal]
        calc
          (∑ j : Fin n, Complex.normSq (matBTraceless n hn q s d (i1 hn3N) j)) =
              ∑ j : Fin n,
                ((if j = i0 hn3N then s ^ 2 else 0) +
                 (if j = i1 hn3N then d ^ 2 else 0)) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  exact hj j
          _ = (∑ j : Fin n, if j = i0 hn3N then s ^ 2 else 0) +
                ∑ j : Fin n, if j = i1 hn3N then d ^ 2 else 0 := by
                  rw [Finset.sum_add_distrib]
          _ = s ^ 2 + d ^ 2 := by simp
          _ = (if i1 hn3N = i0 hn3N then (q * d) ^ 2 else 0) +
                (if i1 hn3N = i1 hn3N then s ^ 2 + d ^ 2 else 0) +
                (if 3 ≤ (i1 hn3N).val then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0) := by
                  simp [i0, i1, h01, h10]
      · by_cases hi3 : 3 ≤ i.val
        · have hi0' : i ≠ (⟨0, by omega⟩ : Fin n) := by
            intro h
            exact hi0 (h.trans i0_eq.symm)
          have hi1' : i ≠ (⟨1, by omega⟩ : Fin n) := by
            intro h
            exact hi1 (h.trans i1_eq.symm)
          have hj : ∀ j : Fin n,
              Complex.normSq (matBTraceless n hn q s d i j) =
                if j = i then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0 := by
            intro j
            by_cases hji : j = i
            · subst j
              have hentry : matBTraceless n hn q s d i i =
                  (((-(q - 1) * d / ((n : ℝ) - 3) : ℝ) : ℂ)) := by
                simp [matBTraceless, i0, i1, hi0', hi1', hi3]
              rw [hentry, Complex.normSq_ofReal]
              simp only [if_true]
              ring_nf
            · have hentry : matBTraceless n hn q s d i j = 0 := by
                simp [matBTraceless, i0, i1, hi0', hi1', hi3, Ne.symm hji]
              simp [hentry, hji]
          calc
            (∑ j : Fin n, Complex.normSq (matBTraceless n hn q s d i j)) =
                ∑ j : Fin n, if j = i then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0 := by
                  apply Finset.sum_congr rfl
                  intro j _
                  exact hj j
            _ = (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 := by simp
            _ = (if i = i0 hn3N then (q * d) ^ 2 else 0) +
                  (if i = i1 hn3N then s ^ 2 + d ^ 2 else 0) +
                  (if 3 ≤ i.val then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0) := by
                    simp only [if_neg hi0, if_neg hi1, if_pos hi3]
                     ring_nf
        · have hi0' : i ≠ (⟨0, by omega⟩ : Fin n) := by
            intro h
            exact hi0 (h.trans i0_eq.symm)
          have hi1' : i ≠ (⟨1, by omega⟩ : Fin n) := by
            intro h
            exact hi1 (h.trans i1_eq.symm)
          have hzero : ∀ j : Fin n, matBTraceless n hn q s d i j = 0 := by
            intro j
            simp [matBTraceless, i0, i1, hi0', hi1', hi3]
          simp [hzero, hi0, hi1, hi3]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      Complex.normSq (matBTraceless n hn q s d i j)) =
      ∑ i : Fin n,
        ((if i = i0 hn3N then (q * d) ^ 2 else 0) +
         (if i = i1 hn3N then s ^ 2 + d ^ 2 else 0) +
         (if 3 ≤ i.val then (-(q - 1) * d / ((n : ℝ) - 3)) ^ 2 else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hrow i
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_ge3 n hn, nsmul_eq_mul]
  have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    rfl
  rw [hcast]
  field_simp [hn3]
  ring

lemma qCommutator_matA_matBTraceless (n : ℕ) (hn : 4 ≤ n) (q s d : ℝ) :
    qCommutator q (matA n (by omega) s) (matBTraceless n hn q s d) =
      qCommutator q (matA n (by omega) s) (matB n (by omega) q s d) := by
  ext i j
  simp only [qCommutator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk3 : 3 ≤ k.val
    · have hA : matA n (by omega) s i k = 0 := by
        simp only [matA, Matrix.of_apply]
        have hk0 : k ≠ i0 (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          simp [i0] at hv
          omega
        have hk1 : k ≠ i1 (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          simp [i1] at hv
          omega
        have hk2 : k ≠ i2 (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          simp [i2] at hv
          omega
        simp [hk0, hk1, hk2]
      simp [hA]
    · congr 1; simp [matBTraceless, matB, hk3]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk3 : 3 ≤ k.val
    · have hA : matA n (by omega) s k j = 0 := by
        simp only [matA, Matrix.of_apply]
        have hk0 : k ≠ i0 (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          simp [i0] at hv
          omega
        have hk2 : k ≠ i2 (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          simp [i2] at hv
          omega
        simp [hk0, hk2]
      simp [hA]
    · by_cases hi3 : 3 ≤ i.val
      · have hB1 : matBTraceless n hn q s d i k = 0 := by
          have hik : i ≠ k := by intro h; subst h; exact hk3 hi3
          have hi0 : i ≠ i0 (by omega) := by
            intro h
            have hv := congrArg Fin.val h
            simp [i0] at hv
            omega
          have hi1 : i ≠ i1 (by omega) := by
            intro h
            have hv := congrArg Fin.val h
            simp [i1] at hv
            omega
          simp [matBTraceless, hi0, hi1, hik]
        have hB2 : matB n (by omega) q s d i k = 0 := by
          have hi0 : i ≠ i0 (by omega) := by
            intro h
            have hv := congrArg Fin.val h
            simp [i0] at hv
            omega
          have hi1 : i ≠ i1 (by omega) := by
            intro h
            have hv := congrArg Fin.val h
            simp [i1] at hv
            omega
          simp [matB, hi0, hi1]
        simp [hB1, hB2]
      · congr 1; simp [matBTraceless, matB, hi3]

/-- Theorem 4.1: Conjecture 1 fails even when BOTH `A` and `B` are traceless. -/
theorem disprove_both_traceless (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (n : ℕ) (hn : 4 ≤ n) (hthresh : ((n : ℝ) - 3) * q ^ 2 > (1 + q ^ 2) * (2 + q ^ 2)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace A = 0 ∧ Matrix.trace B = 0 ∧
      frobNormSq (qCommutator q A B) > (1 + q ^ 2) * frobNormSq A * frobNormSq B := by
  set m : ℝ := (n : ℝ) - 3
  have hm_pos : 0 < m := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1q2_pos : 0 < 1 + q ^ 2 := by positivity
  set d : ℝ := m * q / ((1 + q ^ 2) * (q - 1))
  set C : ℝ := (m * q ^ 2 - (1 + q ^ 2) * (2 + q ^ 2)) / (1 + q ^ 2)
  have hC_pos : 0 < C := div_pos (by linarith) h1q2_pos
  set K : ℝ :=
    q ^ 2 * (1 - q) ^ 2 * d ^ 2 -
      2 * (1 + q ^ 2) * (1 + q ^ 2 + (q - 1) ^ 2 / m) * d ^ 2
  set s : ℝ := Real.sqrt ((|K| + 1) / C)
  refine ⟨matA n (by omega) s, matBTraceless n hn q s d,
    trace_matA n (by omega) s, trace_matBTraceless n hn q s d, ?_⟩
  rw [qCommutator_matA_matBTraceless, frobNormSq_qCommutator_matA_matB,
    frobNormSq_matA, frobNormSq_matBTraceless]
  have hC_eq :
      2 * q * (q - 1) * d - (2 + q ^ 2) - (1 + q ^ 2) * (q - 1) ^ 2 / m * d ^ 2 = C := by
    dsimp [d, C]
    field_simp [ne_of_gt hm_pos, ne_of_gt h1q2_pos, hq1_ne]
    ring
  have hs2 : s ^ 2 = (|K| + 1) / C := Real.sq_sqrt (by positivity)
  have hdiff :
      ((1 + q ^ 2) * s ^ 4 +
        ((1 + q ^ 2) ^ 2 * d ^ 2 + q ^ 2 - 2 * q * (1 - q) * d) * s ^ 2 +
        q ^ 2 * (1 - q) ^ 2 * d ^ 2) -
      (1 + q ^ 2) * (s ^ 2 + 2) * (s ^ 2 + (1 + q ^ 2 + (q - 1) ^ 2 / m) * d ^ 2) =
      C * s ^ 2 + K := by
    rw [← hC_eq]
    dsimp [K, m]
    ring
  have hpos : 0 < C * s ^ 2 + K := by
    rw [hs2, mul_div_cancel₀ _ (ne_of_gt hC_pos)]
    linarith [neg_abs_le K]
  linarith

/-! ## Section 6: Concrete 3×3 Integer Witnesses -/

/-- Explicit integer witness at `n = 3, q = 2` (`61216 > 61200`). -/
theorem witness_n3_q2 :
    let A := matA 3 (by decide) 10
    let B := matB 3 (by decide) 2 10 2
    Matrix.trace A = 0 ∧
    frobNormSq (qCommutator 2 A B) = 61216 ∧
    (1 + (2 : ℝ) ^ 2) * frobNormSq A * frobNormSq B = 61200 := by
  refine ⟨trace_matA 3 (by decide) 10, ?_, ?_⟩
  · rw [frobNormSq_qCommutator_matA_matB]; norm_num
  · rw [frobNormSq_matA, frobNormSq_matB]; norm_num

/-- Explicit integer witness at `n = 3, q = -1` (diagonal, `16 > 12`). -/
theorem witness_n3_qm1_diag :
    let A := matADiag 3 (by decide)
    let B := matE00 3 (by decide)
    Matrix.trace A = 0 ∧
    frobNormSq (qCommutator (-1) A B) = 16 ∧
    max (g 3 * (1 - (-1 : ℝ)) ^ 2) (1 + (-1 : ℝ) ^ 2) * frobNormSq A * frobNormSq B = 12 := by
  refine ⟨trace_matADiag 3 (by decide), ?_, ?_⟩
  · rw [frobNormSq_qCommutator_diag]; norm_num
  · rw [frobNormSq_matADiag, frobNormSq_matE00]; unfold g; norm_num

/-- Explicit integer witness at `n = 3, q = -1` (non-normal, `247 > 242`). -/
theorem witness_n3_qm1_nonnormal :
    let A := matA 3 (by decide) 3
    let B := matB 3 (by decide) (-1) 3 1
    Matrix.trace A = 0 ∧
    frobNormSq (qCommutator (-1) A B) = 247 ∧
    (1 + (-1 : ℝ) ^ 2) * frobNormSq A * frobNormSq B = 242 := by
  refine ⟨trace_matA 3 (by decide) 3, ?_, ?_⟩
  · rw [frobNormSq_qCommutator_matA_matB]; norm_num
  · rw [frobNormSq_matA, frobNormSq_matB]; norm_num

end

end QDeformedCommutatorDisproof

#print axioms QDeformedCommutatorDisproof.disprove_conjecture1
#print axioms QDeformedCommutatorDisproof.disprove_conjecture2
#print axioms QDeformedCommutatorDisproof.disprove_both_traceless

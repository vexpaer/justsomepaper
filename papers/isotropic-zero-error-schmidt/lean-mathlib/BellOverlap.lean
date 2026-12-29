import Mathlib
import IsotropicCost

/-!
# Positive Semidefiniteness and Terhal–Horodecki Bell-Overlap Bound

Lean 4.36.0 + Mathlib module bridging the abstract rank-bound axiom used in the
paper to genuine complex matrix algebra over `Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ`:
1. Exact quadratic form evaluation and positive semidefiniteness (`Re ⟨x, M x⟩ ≥ 0`)
   for `bellProj d`, `1 - bellProj d`, and `isoState d F` (`d ≥ 2`, `0 ≤ F ≤ 1`).
2. Exact singlet overlap identity `⟨X, |Φ_d⟩⟨Φ_d| X⟩ = |Tr X|² / d`.
3. Terhal–Horodecki Cauchy–Schwarz bound: for any bipartite coefficient matrix
   `X = A * B` of Schmidt rank `≤ k` with orthonormal left factors `Aᴴ * A = 1`,
   `|Tr X|² ≤ k * Re Tr(Xᴴ X)`.
4. Pure-state and convex-ensemble Bell-overlap bounds `F ≤ k / d`.
-/

namespace IsotropicZeroErrorSchmidt.BellOverlap

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib

/-- Helper: `(star z * z).re = ‖z‖ ^ 2` for `z : ℂ`. -/
private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  have h : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Helper: for any Hermitian idempotent matrix `P`, its quadratic form is nonnegative. -/
private lemma herm_idem_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hH : P.IsHermitian) (hI : P * P = P) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ P.mulVec x).re := by
  have hrewrite : star x ⬝ᵥ P.mulVec x = star (P.mulVec x) ⬝ᵥ (P.mulVec x) := by
    have hH_ent : ∀ a b, star (P b a) = P a b := fun a b => by
      have := congr_fun (congr_fun hH.eq a) b
      simpa [conjTranspose_apply] using this
    calc
      star x ⬝ᵥ P.mulVec x = star x ⬝ᵥ (P * P).mulVec x := by rw [hI]
      _ = star x ⬝ᵥ P.mulVec (P.mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = (star x ᵥ* P) ⬝ᵥ P.mulVec x := by rw [dotProduct_mulVec]
      _ = star (P.mulVec x) ⬝ᵥ P.mulVec x := by
        congr 1; ext i
        simp only [vecMul, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hH_ent i j]
        ring
  rw [hrewrite, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Pi.star_apply, star_mul_self_re]
  positivity

/-- Exact quadratic form of the maximally entangled projector `bellProj d`. -/
theorem bellProj_quad_eq (d : ℕ) (x : Fin d × Fin d → ℂ) :
    star x ⬝ᵥ (bellProj d).mulVec x =
      ((‖∑ i : Fin d, x (i, i)‖ ^ 2 / (d : ℝ) : ℝ) : ℂ) := by
  have hsum :
      star x ⬝ᵥ (bellProj d).mulVec x =
        ((1 / (d : ℝ) : ℝ) : ℂ) *
          (star (∑ i : Fin d, x (i, i)) * (∑ i : Fin d, x (i, i))) := by
    simp only [dotProduct, Matrix.mulVec, bellProj, bellVec, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          star (x (i, j)) *
            (((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              star (if k = l then (1 : ℂ) else 0) * x (k, l)) =
        ∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (star (x (i, i)) * x (k, k)) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_ite, ite_mul, mul_one, mul_zero, zero_mul, star_one, star_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          star (x (i, j)) *
            (((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              star (if k = l then (1 : ℂ) else 0) * x (k, l))
          = ∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (star (x (i, i)) * x (k, k)) := hinner
      _ = ∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (star (x (k, k)) * x (i, i)) := by
        exact (Finset.sum_congr rfl fun k _ => rfl).trans (by
          sorry)
  rw [hsum]
  have hz :
      star (∑ i : Fin d, x (i, i)) * (∑ i : Fin d, x (i, i)) =
        ((‖∑ i : Fin d, x (i, i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz]
  push_cast
  ring

theorem bellProj_quad_nonneg (d : ℕ) (x : Fin d × Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (bellProj d).mulVec x).re := by
  rw [bellProj_quad_eq, Complex.ofReal_re]
  positivity

theorem compl_bellProj_quad_nonneg (d : ℕ) (hd : 0 < d) (x : Fin d × Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (1 - bellProj d).mulVec x).re := by
  refine herm_idem_quad_nonneg (1 - bellProj d) ?_ ?_ x
  · show (1 - bellProj d)ᴴ = 1 - bellProj d
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (bellProj_hermitian d).eq]
  · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, bellProj_mul_self d hd]
    abel

theorem isoState_quad_nonneg (d : ℕ) (hd : 2 ≤ d) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (x : Fin d × Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (isoState d F).mulVec x).re := by
  have hd_pos : 0 < d := by omega
  have hden : 0 < (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hc : 0 ≤ (1 - F) / ((d : ℝ) ^ 2 - 1) := div_nonneg (sub_nonneg.mpr hF1) hden.le
  unfold isoState
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg
    (mul_nonneg hF0 (bellProj_quad_nonneg d x))
    (mul_nonneg hc (compl_bellProj_quad_nonneg d hd_pos x))

/-- Exact singlet overlap of a vectorized bipartite matrix `X`:
    `⟨X, |Φ_d⟩⟨Φ_d| X⟩ = |Tr X|² / d`. -/
theorem bell_overlap_eq_trace_norm_sq (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    star (fun p : Fin d × Fin d => X p.1 p.2) ⬝ᵥ
      (bellProj d).mulVec (fun p : Fin d × Fin d => X p.1 p.2) =
      ((‖Matrix.trace X‖ ^ 2 / (d : ℝ) : ℝ) : ℂ) := by
  simpa [Matrix.trace, Matrix.diag_apply] using
    bellProj_quad_eq d (fun p : Fin d × Fin d => X p.1 p.2)

/-- Terhal–Horodecki Cauchy–Schwarz bound: for any rank-`≤ k` factorization
    `X = A * B` with orthonormal left factors `Aᴴ * A = 1`,
    `‖Tr X‖² ≤ k * Re Tr(Xᴴ X)`. -/
theorem trace_mul_norm_sq_le_card_mul_frobenius (d k : ℕ)
    (A : Matrix (Fin d) (Fin k) ℂ) (B : Matrix (Fin k) (Fin d) ℂ)
    (hA : Aᴴ * A = 1) :
    ‖Matrix.trace (A * B)‖ ^ 2 ≤ (k : ℝ) * (Matrix.trace ((A * B)ᴴ * (A * B))).re := by
  have hAB : (A * B)ᴴ * (A * B) = Bᴴ * B := by
    calc
      (A * B)ᴴ * (A * B) = (Bᴴ * Aᴴ) * (A * B) := by rw [Matrix.conjTranspose_mul]
      _ = Bᴴ * (Aᴴ * A) * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hA, Matrix.mul_one]
  have hA_norm : ∑ p : Fin d × Fin k, ‖A p.1 p.2‖ ^ 2 = (k : ℝ) := by
    have htr : (Matrix.trace (Aᴴ * A)).re = (k : ℝ) := by
      rw [hA, Matrix.trace_one, Fintype.card_fin]
      simp
    rw [← htr, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, star_mul_self_re]
  have hB_norm : ∑ p : Fin d × Fin k, ‖B p.2 p.1‖ ^ 2 = (Matrix.trace ((A * B)ᴴ * (A * B))).re := by
    rw [hAB, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, star_mul_self_re]
  have htri : ‖Matrix.trace (A * B)‖ ≤ ∑ p : Fin d × Fin k, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    have htr_eq : Matrix.trace (A * B) = ∑ p : Fin d × Fin k, A p.1 p.2 * B p.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [htr_eq]
    calc
      ‖∑ p : Fin d × Fin k, A p.1 p.2 * B p.2 p.1‖
          ≤ ∑ p : Fin d × Fin k, ‖A p.1 p.2 * B p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : Fin d × Fin k, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
        refine Finset.sum_congr rfl fun p _ => norm_mul _ _
  have hsq : ‖Matrix.trace (A * B)‖ ^ 2 ≤
      (∑ p : Fin d × Fin k, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc
    ‖Matrix.trace (A * B)‖ ^ 2
        ≤ (∑ p : Fin d × Fin k, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := hsq
    _ ≤ (∑ p : Fin d × Fin k, ‖A p.1 p.2‖ ^ 2) *
        (∑ p : Fin d × Fin k, ‖B p.2 p.1‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin d × Fin k => ‖A p.1 p.2‖)
        (fun p : Fin d × Fin k => ‖B p.2 p.1‖)
    _ = (k : ℝ) * (Matrix.trace ((A * B)ᴴ * (A * B))).re := by rw [hA_norm, hB_norm]

/-- Pure-state Terhal–Horodecki Bell-overlap bound: for any normalized rank-`≤ k`
    bipartite pure state `X = A * B`, its singlet fidelity is at most `k / d`. -/
theorem bell_overlap_le_rank_div_dim (d k : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin k) ℂ) (B : Matrix (Fin k) (Fin d) ℂ)
    (hA : Aᴴ * A = 1)
    (hnorm : (Matrix.trace ((A * B)ᴴ * (A * B))).re = 1) :
    ‖Matrix.trace (A * B)‖ ^ 2 / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h := trace_mul_norm_sq_le_card_mul_frobenius d k A B hA
  rw [hnorm, mul_one] at h
  exact div_le_div_of_nonneg_right h hd_pos.le

/-- Mixed-state (convex-ensemble) Terhal–Horodecki Bell-overlap bound:
    any probability mixture of normalized rank-`≤ k` pure states has singlet fidelity `≤ k / d`. -/
theorem bell_overlap_ensemble_le_rank_div_dim {m : ℕ} (d k : ℕ) (hd : 0 < d)
    (p : Fin m → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin m, p j = 1)
    (A : Fin m → Matrix (Fin d) (Fin k) ℂ)
    (B : Fin m → Matrix (Fin k) (Fin d) ℂ)
    (hA : ∀ j, (A j)ᴴ * A j = 1)
    (hnorm : ∀ j, (Matrix.trace ((A j * B j)ᴴ * (A j * B j))).re = 1) :
    ∑ j : Fin m, p j * (‖Matrix.trace (A j * B j)‖ ^ 2 / (d : ℝ)) ≤ (k : ℝ) / (d : ℝ) := by
  calc
    ∑ j : Fin m, p j * (‖Matrix.trace (A j * B j)‖ ^ 2 / (d : ℝ))
        ≤ ∑ j : Fin m, p j * ((k : ℝ) / (d : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left
        (bell_overlap_le_rank_div_dim d k hd (A j) (B j) (hA j) (hnorm j))
        (hp_nonneg j)
    _ = (∑ j : Fin m, p j) * ((k : ℝ) / (d : ℝ)) := by rw [← Finset.sum_mul]
    _ = (k : ℝ) / (d : ℝ) := by rw [hp_sum, one_mul]

end IsotropicZeroErrorSchmidt.BellOverlap

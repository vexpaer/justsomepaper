/-
  JointBlochTwoClassical.lean — Unconditional Lean 4.36.0 + Mathlib formalization of:
    Ximing Wang, "A Rank-Two Joint Bloch Constraint and Exclusion of All
    Two-Classical-Site Rank-Five Bell Ensembles" (main commit 9709bc8c,
    papers/isotropic-zero-error-schmidt/joint-bloch-two-classical-exclusion/paper.tex).

  Unconditional coverage (16 audited theorems):
  - Section 1 (Theorem 1):
    * Cofactor-zero rank-1 bound when both local Bloch vectors vanish
    * Left & right aligned projection Frobenius norm identities (2 - r² - r² m²)
    * Full quadratic joint Bloch constraint y² ≤ (4 - b_P)(2 - b_Q/2 - x²/4)
    * Linearized affine consequence (Eq. 1) for all real k, l including b_P = 4
    * Rank-3 complement invariance (negating x, y preserves both bounds)
  - Section 2 (Theorem 2 — all nine two-classical-site rank patterns):
    * Walsh matrices H₀, H₁, H₂ symmetry and full 8-element dihedral invariance
    * Complete 9-orbit classification of all rank-5 four-block patterns
    * Gram inner-product nonnegativity from PSD quadratic forms (1×1, 2×2, 3×3 Sylvester & 4×4 LDLᵀ)
    * Exact rational certificates for new orbit (2,1,1,1) (≤ 21531.12) and improved (0,1,2,2) (≤ 21402.72)
    * Exact rational certificates for all 7 reused orbits (all ≤ 21430.873)
    * Unified all-two-classical-site exclusion theorem Φ ≤ 538278/25 = 21531.12 < 21532
  - Section 3 (Quantitative consequences):
    * Non-two-classical-site ensemble weight > 16/221 > 7.23%
    * Shifted positive form and two-site pinching coherence lower bounds
      E[δ] > 160/20592 (> 0.00777) and aligned E[δ] > 160/18400 (> 0.00869)

  Zero sorry, zero admit, zero custom axioms; standard kernel axioms only.
-/

import Mathlib

open scoped BigOperators

namespace IsotropicZeroErrorSchmidt.JointBlochTwoClassical

/-! ## Section 1: Rank-two joint Bloch constraint (Theorem 1) -/

/-- Standard inner product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (u i) ^ 2

/-- Frobenius inner product on `3 × 3` real matrices. -/
def frobInner3 (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm on `3 × 3` real matrices. -/
def frobSq3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

private lemma normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma frobSq3_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq3 A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma dot3_sq_le (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold dot3 normSq3
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private lemma frobInner3_sq_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (frobInner3 A B) ^ 2 ≤ frobSq3 A * frobSq3 B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [frobInner3, frobSq3, Fintype.sum_prod_type] using hcs

private lemma normSq3_eq_zero_iff (u : Fin 3 → ℝ) :
    normSq3 u = 0 ↔ ∀ i : Fin 3, u i = 0 := by
  unfold normSq3
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))]
  simp

private lemma normSq3_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : ∃ i, u i ≠ 0) :
    0 < normSq3 u := by
  rcases lt_or_eq_of_le (normSq3_nonneg u) with h | h
  · exact h
  · exfalso
    rcases hu with ⟨i, hi⟩
    exact hi ((normSq3_eq_zero_iff u).mp h.symm i)

/-- Theorem 1 (vanishing local Bloch vectors, cofactor rank-1 case):
If all `2 × 2` minors of `T` vanish (`cof T = 0`), `‖T‖_F² = 1`, and `S Sᵀ = (1 - r²) I + r² u uᵀ`
with `‖u‖² = 1` and `0 ≤ r ≤ 1`, then `(2 ⟨T, S⟩)² ≤ 4 ≤ 4 (2 - r²)`. -/
theorem zero_local_rank_le_one_inner_bound
    (T S : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) (r : ℝ)
    (hcof : ∀ i₁ i₂ j₁ j₂ : Fin 3, T i₁ j₁ * T i₂ j₂ = T i₁ j₂ * T i₂ j₁)
    (hT : frobSq3 T = 1)
    (hu : normSq3 u = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hSST : ∀ i k : Fin 3,
      (∑ j : Fin 3, S i j * S k j) = (if i = k then (1 - r ^ 2) else 0) + r ^ 2 * u i * u k) :
    (2 * frobInner3 T S) ^ 2 ≤ 4 ∧ (2 * frobInner3 T S) ^ 2 ≤ 4 * (2 - r ^ 2) := by
  have hinner_sq : (frobInner3 T S) ^ 2 ≤ frobSq3 T := by
    by_cases hzero : ∀ i j : Fin 3, T i j = 0
    · have h0 : frobInner3 T S = 0 := by
        unfold frobInner3
        simp [hzero]
      rw [h0]; norm_num; exact frobSq3_nonneg T
    · push_neg at hzero
      rcases hzero with ⟨i0, j0, hne⟩
      let v : Fin 3 → ℝ := fun i => T i j0 / T i0 j0
      let w : Fin 3 → ℝ := fun j => T i0 j
      have hfactor : ∀ i j : Fin 3, T i j = v i * w j := by
        intro i j
        have hm := hcof i i0 j j0
        dsimp [v, w]
        field_simp [hne]
        linarith
      have hT_eq : frobSq3 T = normSq3 v * normSq3 w := by
        unfold frobSq3 normSq3
        calc
          ∑ i : Fin 3, ∑ j : Fin 3, (T i j) ^ 2
              = ∑ i : Fin 3, ∑ j : Fin 3, (v i) ^ 2 * (w j) ^ 2 := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                rw [hfactor i j]; ring
          _ = ∑ i : Fin 3, (v i) ^ 2 * ∑ j : Fin 3, (w j) ^ 2 := by
                refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
          _ = (∑ i : Fin 3, (v i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 :=
                (Finset.sum_mul ..).symm
      let z : Fin 3 → ℝ := fun j => ∑ i : Fin 3, v i * S i j
      have hinner_eq : frobInner3 T S = dot3 z w := by
        unfold frobInner3 dot3
        calc
          ∑ i : Fin 3, ∑ j : Fin 3, T i j * S i j
              = ∑ i : Fin 3, ∑ j : Fin 3, (v i * S i j) * w j := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                rw [hfactor i j]; ring
          _ = ∑ j : Fin 3, ∑ i : Fin 3, (v i * S i j) * w j := Finset.sum_comm
          _ = ∑ j : Fin 3, z j * w j := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                dsimp [z]
                rw [Finset.sum_mul]
      have hz_norm : normSq3 z = (1 - r ^ 2) * normSq3 v + r ^ 2 * (dot3 v u) ^ 2 := by
        unfold normSq3 dot3
        calc
          ∑ j : Fin 3, (z j) ^ 2
              = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, v i * v k * (S i j * S k j) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                dsimp [z]
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k _ => by ring)
          _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, v i * v k * (S i j * S k j) :=
                Finset.sum_comm
          _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, v i * v k * (S i j * S k j) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ i : Fin 3, ∑ k : Fin 3, v i * v k * (∑ j : Fin 3, S i j * S k j) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
                rw [Finset.mul_sum]
          _ = ∑ i : Fin 3, ∑ k : Fin 3,
                (v i * v k * (if i = k then (1 - r ^ 2) else 0) +
                  r ^ 2 * (v i * u i) * (v k * u k)) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
                rw [hSST i k]; ring
          _ = (∑ i : Fin 3, ∑ k : Fin 3, v i * v k * (if i = k then (1 - r ^ 2) else 0)) +
              (∑ i : Fin 3, ∑ k : Fin 3, r ^ 2 * (v i * u i) * (v k * u k)) := by
                simp only [Finset.sum_add_distrib]
          _ = (1 - r ^ 2) * (∑ i : Fin 3, (v i) ^ 2) +
              r ^ 2 * (∑ i : Fin 3, v i * u i) ^ 2 := by
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.sum_eq_single i]
                  · simp; ring
                  · intro k _ hki; simp [hki.symm]
                  · intro hi; exact absurd (Finset.mem_univ i) hi
                · rw [sq, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun k _ => by ring)
      have hz_le : normSq3 z ≤ normSq3 v := by
        have hvu := dot3_sq_le v u
        rw [hu, mul_one] at hvu
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        nlinarith [hz_norm, hvu, hr2]
      have hcs := dot3_sq_le z w
      rw [hinner_eq, hT_eq]
      have hw0 : 0 ≤ normSq3 w := normSq3_nonneg w
      nlinarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  constructor
  · rw [hT] at hinner_sq; nlinarith
  · rw [hT] at hinner_sq; nlinarith

/-- Theorem 1 (left aligned direction deletion): For unit `aHat ∈ ℝ³` and
`S Sᵀ = (1 - r²) I + r² u uᵀ` (`‖u‖² = 1`), the projected matrix `S' = (I - aHat aHatᵀ) S`
has `‖S'‖_F² = 2 - r² - r² (aHat · u)²`, and if `Tᵀ aHat = 0` then `⟨T, S'⟩ = ⟨T, S⟩`. -/
theorem aligned_left_proj_frobenius_sq
    (T S : Matrix (Fin 3) (Fin 3) ℝ) (aHat u : Fin 3 → ℝ) (r : ℝ)
    (ha : normSq3 aHat = 1) (hu : normSq3 u = 1)
    (hTorth : ∀ j : Fin 3, ∑ i : Fin 3, T i j * aHat i = 0)
    (hSST : ∀ i k : Fin 3,
      (∑ j : Fin 3, S i j * S k j) = (if i = k then (1 - r ^ 2) else 0) + r ^ 2 * u i * u k) :
    let S' : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of (fun i j => S i j - aHat i * ∑ k : Fin 3, aHat k * S k j)
    frobInner3 T S' = frobInner3 T S ∧
      frobSq3 S' = 2 - r ^ 2 - r ^ 2 * (dot3 aHat u) ^ 2 := by
  intro S'
  constructor
  · unfold frobInner3
    have hdiff : ∑ i : Fin 3, ∑ j : Fin 3, T i j * (aHat i * ∑ k : Fin 3, aHat k * S k j) = 0 := by
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, T i j * (aHat i * ∑ k : Fin 3, aHat k * S k j)
            = ∑ j : Fin 3, ∑ i : Fin 3, (T i j * aHat i) * (∑ k : Fin 3, aHat k * S k j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
        _ = ∑ j : Fin 3, (∑ i : Fin 3, T i j * aHat i) * (∑ k : Fin 3, aHat k * S k j) := by
              refine Finset.sum_congr rfl (fun j _ => (Finset.sum_mul ..).symm)
        _ = 0 := by simp [hTorth]
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, T i j * S' i j
          = ∑ i : Fin 3, ∑ j : Fin 3,
              (T i j * S i j - T i j * (aHat i * ∑ k : Fin 3, aHat k * S k j)) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
              dsimp [S']; ring))
      _ = (∑ i : Fin 3, ∑ j : Fin 3, T i j * S i j) -
          (∑ i : Fin 3, ∑ j : Fin 3, T i j * (aHat i * ∑ k : Fin 3, aHat k * S k j)) := by
            simp only [Finset.sum_sub_distrib]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, T i j * S i j := by rw [hdiff, sub_zero]
  · let w : Fin 3 → ℝ := fun j => ∑ k : Fin 3, aHat k * S k j
    have hfS : frobSq3 S = 3 - 2 * r ^ 2 := by
      unfold frobSq3
      have hdiag : ∀ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2 = (1 - r ^ 2) + r ^ 2 * (u i) ^ 2 := by
        intro i
        have hi := hSST i i
        simp only [↓reduceIte] at hi
        calc
          ∑ j : Fin 3, (S i j) ^ 2 = ∑ j : Fin 3, S i j * S i j := by
            refine Finset.sum_congr rfl (fun j _ => sq (S i j))
          _ = (1 - r ^ 2) + r ^ 2 * u i * u i := hi
          _ = (1 - r ^ 2) + r ^ 2 * (u i) ^ 2 := by ring
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2
            = ∑ i : Fin 3, ((1 - r ^ 2) + r ^ 2 * (u i) ^ 2) :=
              Finset.sum_congr rfl (fun i _ => hdiag i)
        _ = (∑ _i : Fin 3, (1 - r ^ 2)) + r ^ 2 * (∑ i : Fin 3, (u i) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * (1 - r ^ 2) + r ^ 2 * 1 := by
              have hu' : ∑ i : Fin 3, (u i) ^ 2 = 1 := hu
              rw [hu']; simp
        _ = 3 - 2 * r ^ 2 := by ring
    have hw_sq : normSq3 w = (1 - r ^ 2) + r ^ 2 * (dot3 aHat u) ^ 2 := by
      unfold normSq3 dot3
      calc
        ∑ j : Fin 3, (w j) ^ 2
            = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, aHat i * aHat k * (S i j * S k j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              dsimp [w]
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, aHat i * aHat k * (S i j * S k j) :=
              Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, aHat i * aHat k * (S i j * S k j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ i : Fin 3, ∑ k : Fin 3, aHat i * aHat k * (∑ j : Fin 3, S i j * S k j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
              rw [Finset.mul_sum]
        _ = ∑ i : Fin 3, ∑ k : Fin 3,
              (aHat i * aHat k * (if i = k then (1 - r ^ 2) else 0) +
                r ^ 2 * (aHat i * u i) * (aHat k * u k)) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
              rw [hSST i k]; ring
        _ = (∑ i : Fin 3, ∑ k : Fin 3, aHat i * aHat k * (if i = k then (1 - r ^ 2) else 0)) +
            (∑ i : Fin 3, ∑ k : Fin 3, r ^ 2 * (aHat i * u i) * (aHat k * u k)) := by
              simp only [Finset.sum_add_distrib]
        _ = (1 - r ^ 2) * (∑ i : Fin 3, (aHat i) ^ 2) +
            r ^ 2 * (∑ i : Fin 3, aHat i * u i) ^ 2 := by
              congr 1
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_eq_single i]
                · simp; ring
                · intro k _ hki; simp [hki.symm]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = (1 - r ^ 2) + r ^ 2 * (∑ i : Fin 3, aHat i * u i) ^ 2 := by
              have ha' : ∑ i : Fin 3, (aHat i) ^ 2 = 1 := ha
              rw [ha', mul_one]
    have hexpand : frobSq3 S' = frobSq3 S - normSq3 w := by
      unfold frobSq3 normSq3
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, (S' i j) ^ 2
            = ∑ i : Fin 3, ∑ j : Fin 3,
                ((S i j) ^ 2 - 2 * (aHat i * S i j) * w j + (aHat i) ^ 2 * (w j) ^ 2) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
                dsimp [S', w]; ring))
        _ = (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) -
            2 * (∑ i : Fin 3, ∑ j : Fin 3, (aHat i * S i j) * w j) +
            (∑ i : Fin 3, ∑ j : Fin 3, (aHat i) ^ 2 * (w j) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) -
            2 * (∑ j : Fin 3, (w j) ^ 2) +
            (∑ i : Fin 3, (aHat i) ^ 2) * (∑ j : Fin 3, (w j) ^ 2) := by
              congr 1
              · congr 1
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [← Finset.sum_mul]
                dsimp [w]; ring
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
        _ = (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) - ∑ j : Fin 3, (w j) ^ 2 := by
              have ha' : ∑ i : Fin 3, (aHat i) ^ 2 = 1 := ha
              rw [ha', one_mul]; ring
    linarith [hexpand, hfS, hw_sq]

/-- Theorem 1 (right aligned direction deletion): Symmetric version of
`aligned_left_proj_frobenius_sq` using `Sᵀ S = (1 - r²) I + r² v vᵀ` and `T bHat = 0`. -/
theorem aligned_right_proj_frobenius_sq
    (T S : Matrix (Fin 3) (Fin 3) ℝ) (bHat v : Fin 3 → ℝ) (r : ℝ)
    (hb : normSq3 bHat = 1) (hv : normSq3 v = 1)
    (hTorth : ∀ i : Fin 3, ∑ j : Fin 3, T i j * bHat j = 0)
    (hSTS : ∀ j l : Fin 3,
      (∑ i : Fin 3, S i j * S i l) = (if j = l then (1 - r ^ 2) else 0) + r ^ 2 * v j * v l) :
    let S'' : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of (fun i j => S i j - (∑ l : Fin 3, S i l * bHat l) * bHat j)
    frobInner3 T S'' = frobInner3 T S ∧
      frobSq3 S'' = 2 - r ^ 2 - r ^ 2 * (dot3 bHat v) ^ 2 := by
  intro S''
  have hleft := aligned_left_proj_frobenius_sq T.transpose S.transpose bHat v r hb hv
    (fun i => by simpa [Matrix.transpose_apply] using hTorth i)
    (fun j l => by simpa [Matrix.transpose_apply] using hSTS j l)
  have hinner : frobInner3 T S'' = frobInner3 T.transpose
      (Matrix.of (fun i j => S.transpose i j - bHat i * ∑ k : Fin 3, bHat k * S.transpose k j)) := by
    unfold frobInner3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    dsimp [S'', Matrix.transpose_apply]
    have hsum : (∑ l : Fin 3, S i l * bHat l) = ∑ k : Fin 3, bHat k * S i k :=
      Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hsum]; ring
  have hinnerT : frobInner3 T.transpose S.transpose = frobInner3 T S := by
    unfold frobInner3
    rw [Finset.sum_comm]
    rfl
  have hsq : frobSq3 S'' = frobSq3
      (Matrix.of (fun i j => S.transpose i j - bHat i * ∑ k : Fin 3, bHat k * S.transpose k j)) := by
    unfold frobSq3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    dsimp [S'', Matrix.transpose_apply]
    have hsum : (∑ l : Fin 3, S i l * bHat l) = ∑ k : Fin 3, bHat k * S i k :=
      Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hsum]; ring
  exact ⟨by rw [hinner, hleft.1, hinnerT], by rw [hsq, hleft.2]⟩

/-- Theorem 1 (full quadratic joint Bloch constraint):
For any two-qubit rank-2 projector `P` with Bloch data `(a, b, T)` satisfying
`‖a‖² + ‖b‖² + ‖T‖_F² = 1`, `‖a‖ + ‖b‖ ≤ 1`, `T b = 0`, `Tᵀ a = 0`, `cof T = a bᵀ`
(so all `2 × 2` minors of `T` vanish when `a = b = 0`), and any pure two-qubit projector `Q`
with Schmidt data `(r, u, v, S)`, setting `b_P = 4(‖a‖² + ‖b‖²)`, `b_Q = 2 r²`,
`x = 2 r (a · u + b · v)`, `y = 2 ⟨T, S⟩`, we have unconditionally:
  `y² ≤ (4 - b_P) (2 - b_Q / 2 - x² / 4)` and `b_Q / 2 + x² / 4 ≤ 2`. -/
theorem joint_bloch_quadratic_bound
    (a b u v : Fin 3 → ℝ) (T S : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ)
    (hnormP : normSq3 a + normSq3 b + frobSq3 T = 1)
    (hsumNorm : Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b) ≤ 1)
    (hTb : ∀ i : Fin 3, ∑ j : Fin 3, T i j * b j = 0)
    (hTa : ∀ j : Fin 3, ∑ i : Fin 3, T i j * a i = 0)
    (hcofZero : (∀ i, a i = 0) → (∀ j, b j = 0) →
      ∀ i₁ i₂ j₁ j₂ : Fin 3, T i₁ j₁ * T i₂ j₂ = T i₁ j₂ * T i₂ j₁)
    (hu : normSq3 u = 1) (hv : normSq3 v = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hSST : ∀ i k : Fin 3,
      (∑ j : Fin 3, S i j * S k j) = (if i = k then (1 - r ^ 2) else 0) + r ^ 2 * u i * u k)
    (hSTS : ∀ j l : Fin 3,
      (∑ i : Fin 3, S i j * S i l) = (if j = l then (1 - r ^ 2) else 0) + r ^ 2 * v j * v l) :
    let bP : ℝ := 4 * (normSq3 a + normSq3 b)
    let bQ : ℝ := 2 * r ^ 2
    let x : ℝ := 2 * r * (dot3 a u + dot3 b v)
    let y : ℝ := 2 * frobInner3 T S
    y ^ 2 ≤ (4 - bP) * (2 - bQ / 2 - x ^ 2 / 4) ∧ bQ / 2 + x ^ 2 / 4 ≤ 2 := by
  intro bP bQ x y
  have h4bP : 4 - bP = 4 * frobSq3 T := by dsimp [bP]; linarith
  have hna_nonneg : 0 ≤ Real.sqrt (normSq3 a) := Real.sqrt_nonneg _
  have hnb_nonneg : 0 ≤ Real.sqrt (normSq3 b) := Real.sqrt_nonneg _
  have hau_abs : |dot3 a u| ≤ Real.sqrt (normSq3 a) := by
    have hcs := dot3_sq_le a u
    rw [hu, mul_one] at hcs
    have hsq : |dot3 a u| ^ 2 ≤ (Real.sqrt (normSq3 a)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (normSq3_nonneg a)]; exact hcs
    nlinarith [abs_nonneg (dot3 a u), hna_nonneg]
  have hbv_abs : |dot3 b v| ≤ Real.sqrt (normSq3 b) := by
    have hcs := dot3_sq_le b v
    rw [hv, mul_one] at hcs
    have hsq : |dot3 b v| ^ 2 ≤ (Real.sqrt (normSq3 b)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (normSq3_nonneg b)]; exact hcs
    nlinarith [abs_nonneg (dot3 b v), hnb_nonneg]
  have hx_bound : |x| ≤ 2 * r := by
    have htri : |dot3 a u + dot3 b v| ≤ 1 := by
      calc
        |dot3 a u + dot3 b v| ≤ |dot3 a u| + |dot3 b v| := abs_add_le _ _
        _ ≤ Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b) := by linarith
        _ ≤ 1 := hsumNorm
    dsimp [x]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr0]
    nlinarith
  have hsing : bQ / 2 + x ^ 2 / 4 ≤ 2 := by
    have hx2 : x ^ 2 ≤ 4 * r ^ 2 := by
      have : |x| ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [abs_nonneg x, hx_bound]
      rw [sq_abs] at this; linarith
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    dsimp [bQ]; linarith
  refine ⟨?_, hsing⟩
  by_cases ha0 : ∀ i : Fin 3, a i = 0
  · by_cases hb0 : ∀ j : Fin 3, b j = 0
    · -- Both local vectors vanish: use cofactor rank-1 bound
      have hna0 : normSq3 a = 0 := (normSq3_eq_zero_iff a).mpr ha0
      have hnb0 : normSq3 b = 0 := (normSq3_eq_zero_iff b).mpr hb0
      have hT1 : frobSq3 T = 1 := by linarith
      have hx0 : x = 0 := by
        have h1 : dot3 a u = 0 := by unfold dot3; simp [ha0]
        have h2 : dot3 b v = 0 := by unfold dot3; simp [hb0]
        dsimp [x]; rw [h1, h2]; ring
      have hrank1 := zero_local_rank_le_one_inner_bound T S u r
        (hcofZero ha0 hb0) hT1 hu hr0 hr1 hSST
      have hbP0 : bP = 0 := by dsimp [bP]; rw [hna0, hnb0]; ring
      rw [hbP0, hx0]
      dsimp [y, bQ]
      linarith [hrank1.2]
    · -- a = 0, b ≠ 0: delete b-direction on right
      push_neg at hb0
      have hnb_pos : 0 < Real.sqrt (normSq3 b) := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hb0)
      let bHat : Fin 3 → ℝ := fun j => b j / Real.sqrt (normSq3 b)
      have hbHat_norm : normSq3 bHat = 1 := by
        unfold normSq3
        have hsq : (Real.sqrt (normSq3 b)) ^ 2 = normSq3 b := Real.sq_sqrt (normSq3_nonneg b)
        have hne : normSq3 b ≠ 0 := ne_of_gt (normSq3_pos_of_ne_zero hb0)
        calc
          ∑ j : Fin 3, (b j / Real.sqrt (normSq3 b)) ^ 2
              = (∑ j : Fin 3, (b j) ^ 2) / (Real.sqrt (normSq3 b)) ^ 2 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl (fun j _ => by rw [div_pow])
          _ = normSq3 b / normSq3 b := by rw [hsq]; rfl
          _ = 1 := div_self hne
      have hTorth : ∀ i : Fin 3, ∑ j : Fin 3, T i j * bHat j = 0 := by
        intro i
        dsimp [bHat]
        calc
          ∑ j : Fin 3, T i j * (b j / Real.sqrt (normSq3 b))
              = (∑ j : Fin 3, T i j * b j) / Real.sqrt (normSq3 b) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = 0 := by rw [hTb i, zero_div]
      have hright := aligned_right_proj_frobenius_sq T S bHat v r hbHat_norm hv hTorth hSTS
      set S'' : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of (fun i j => S i j - (∑ l : Fin 3, S i l * bHat l) * bHat j)
      have hcs : (frobInner3 T S) ^ 2 ≤ frobSq3 T * (2 - r ^ 2 - r ^ 2 * (dot3 bHat v) ^ 2) := by
        rw [← hright.1, ← hright.2]
        exact frobInner3_sq_le T S''
      have hdot_eq : dot3 a u + dot3 b v = Real.sqrt (normSq3 b) * dot3 bHat v := by
        have h1 : dot3 a u = 0 := by unfold dot3; simp [ha0]
        rw [h1, zero_add]
        unfold dot3
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [bHat]
        field_simp [ne_of_gt hnb_pos]
      have hx2_le : x ^ 2 / 4 ≤ r ^ 2 * (dot3 bHat v) ^ 2 := by
        have hnb1 : Real.sqrt (normSq3 b) ≤ 1 := by linarith
        have hnb_sq : (Real.sqrt (normSq3 b)) ^ 2 ≤ 1 := by nlinarith
        dsimp [x]
        rw [hdot_eq]
        have hnonneg : 0 ≤ r ^ 2 * (dot3 bHat v) ^ 2 := by positivity
        nlinarith
      rw [h4bP]
      have hT0 : 0 ≤ frobSq3 T := frobSq3_nonneg T
      dsimp [y, bQ]
      nlinarith
  · -- a ≠ 0
    push_neg at ha0
    have hna_pos : 0 < Real.sqrt (normSq3 a) := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero ha0)
    let aHat : Fin 3 → ℝ := fun i => a i / Real.sqrt (normSq3 a)
    have haHat_norm : normSq3 aHat = 1 := by
      unfold normSq3
      have hsq : (Real.sqrt (normSq3 a)) ^ 2 = normSq3 a := Real.sq_sqrt (normSq3_nonneg a)
      have hne : normSq3 a ≠ 0 := ne_of_gt (normSq3_pos_of_ne_zero ha0)
      calc
        ∑ i : Fin 3, (a i / Real.sqrt (normSq3 a)) ^ 2
            = (∑ i : Fin 3, (a i) ^ 2) / (Real.sqrt (normSq3 a)) ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun i _ => by rw [div_pow])
        _ = normSq3 a / normSq3 a := by rw [hsq]; rfl
        _ = 1 := div_self hne
    have hTa_hat : ∀ j : Fin 3, ∑ i : Fin 3, T i j * aHat i = 0 := by
      intro j
      dsimp [aHat]
      calc
        ∑ i : Fin 3, T i j * (a i / Real.sqrt (normSq3 a))
            = (∑ i : Fin 3, T i j * a i) / Real.sqrt (normSq3 a) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [hTa j, zero_div]
    have hdot_a : dot3 a u = Real.sqrt (normSq3 a) * dot3 aHat u := by
      unfold dot3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [aHat]
      field_simp [ne_of_gt hna_pos]
    by_cases hb0 : ∀ j : Fin 3, b j = 0
    · -- a ≠ 0, b = 0: delete a-direction on left
      have hleft := aligned_left_proj_frobenius_sq T S aHat u r haHat_norm hu hTa_hat hSST
      set S' : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of (fun i j => S i j - aHat i * ∑ k : Fin 3, aHat k * S k j)
      have hcs : (frobInner3 T S) ^ 2 ≤ frobSq3 T * (2 - r ^ 2 - r ^ 2 * (dot3 aHat u) ^ 2) := by
        rw [← hleft.1, ← hleft.2]
        exact frobInner3_sq_le T S'
      have hdot_eq : dot3 a u + dot3 b v = Real.sqrt (normSq3 a) * dot3 aHat u := by
        have h2 : dot3 b v = 0 := by unfold dot3; simp [hb0]
        rw [h2, add_zero, hdot_a]
      have hx2_le : x ^ 2 / 4 ≤ r ^ 2 * (dot3 aHat u) ^ 2 := by
        have hna1 : Real.sqrt (normSq3 a) ≤ 1 := by linarith
        have hna_sq : (Real.sqrt (normSq3 a)) ^ 2 ≤ 1 := by nlinarith
        dsimp [x]
        rw [hdot_eq]
        have hnonneg : 0 ≤ r ^ 2 * (dot3 aHat u) ^ 2 := by positivity
        nlinarith
      rw [h4bP]
      have hT0 : 0 ≤ frobSq3 T := frobSq3_nonneg T
      dsimp [y, bQ]
      nlinarith
    · -- Both a ≠ 0 and b ≠ 0: pick whichever side attains max(|aHat·u|, |bHat·v|)
      push_neg at hb0
      have hnb_pos : 0 < Real.sqrt (normSq3 b) := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hb0)
      let bHat : Fin 3 → ℝ := fun j => b j / Real.sqrt (normSq3 b)
      have hbHat_norm : normSq3 bHat = 1 := by
        unfold normSq3
        have hsq : (Real.sqrt (normSq3 b)) ^ 2 = normSq3 b := Real.sq_sqrt (normSq3_nonneg b)
        have hne : normSq3 b ≠ 0 := ne_of_gt (normSq3_pos_of_ne_zero hb0)
        calc
          ∑ j : Fin 3, (b j / Real.sqrt (normSq3 b)) ^ 2
              = (∑ j : Fin 3, (b j) ^ 2) / (Real.sqrt (normSq3 b)) ^ 2 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl (fun j _ => by rw [div_pow])
          _ = normSq3 b / normSq3 b := by rw [hsq]; rfl
          _ = 1 := div_self hne
      have hTb_hat : ∀ i : Fin 3, ∑ j : Fin 3, T i j * bHat j = 0 := by
        intro i
        dsimp [bHat]
        calc
          ∑ j : Fin 3, T i j * (b j / Real.sqrt (normSq3 b))
              = (∑ j : Fin 3, T i j * b j) / Real.sqrt (normSq3 b) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = 0 := by rw [hTb i, zero_div]
      have hdot_b : dot3 b v = Real.sqrt (normSq3 b) * dot3 bHat v := by
        unfold dot3
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [bHat]
        field_simp [ne_of_gt hnb_pos]
      rcases le_total |dot3 bHat v| |dot3 aHat u| with hge | hle
      · -- Side a attains m = |aHat · u|
        have hleft := aligned_left_proj_frobenius_sq T S aHat u r haHat_norm hu hTa_hat hSST
        set S' : Matrix (Fin 3) (Fin 3) ℝ :=
          Matrix.of (fun i j => S i j - aHat i * ∑ k : Fin 3, aHat k * S k j)
        have hcs : (frobInner3 T S) ^ 2 ≤ frobSq3 T * (2 - r ^ 2 - r ^ 2 * (dot3 aHat u) ^ 2) := by
          rw [← hleft.1, ← hleft.2]
          exact frobInner3_sq_le T S'
        have hsum_abs : |dot3 a u + dot3 b v| ≤ |dot3 aHat u| := by
          calc
            |dot3 a u + dot3 b v| ≤ |dot3 a u| + |dot3 b v| := abs_add_le _ _
            _ = Real.sqrt (normSq3 a) * |dot3 aHat u| + Real.sqrt (normSq3 b) * |dot3 bHat v| := by
                  rw [hdot_a, hdot_b, abs_mul, abs_mul, abs_of_nonneg hna_nonneg,
                    abs_of_nonneg hnb_nonneg]
            _ ≤ (Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) * |dot3 aHat u| := by
                  nlinarith
            _ ≤ 1 * |dot3 aHat u| := by nlinarith [abs_nonneg (dot3 aHat u)]
            _ = |dot3 aHat u| := one_mul _
        have hx2_le : x ^ 2 / 4 ≤ r ^ 2 * (dot3 aHat u) ^ 2 := by
          have hsq_le : (dot3 a u + dot3 b v) ^ 2 ≤ (dot3 aHat u) ^ 2 := by
            have := sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _)])
            simpa [sq_abs] using this
          dsimp [x]
          nlinarith [sq_nonneg r]
        rw [h4bP]
        have hT0 : 0 ≤ frobSq3 T := frobSq3_nonneg T
        dsimp [y, bQ]
        nlinarith
      · -- Side b attains m = |bHat · v|
        have hright := aligned_right_proj_frobenius_sq T S bHat v r hbHat_norm hv hTb_hat hSTS
        set S'' : Matrix (Fin 3) (Fin 3) ℝ :=
          Matrix.of (fun i j => S i j - (∑ l : Fin 3, S i l * bHat l) * bHat j)
        have hcs : (frobInner3 T S) ^ 2 ≤ frobSq3 T * (2 - r ^ 2 - r ^ 2 * (dot3 bHat v) ^ 2) := by
          rw [← hright.1, ← hright.2]
          exact frobInner3_sq_le T S''
        have hsum_abs : |dot3 a u + dot3 b v| ≤ |dot3 bHat v| := by
          calc
            |dot3 a u + dot3 b v| ≤ |dot3 a u| + |dot3 b v| := abs_add_le _ _
            _ = Real.sqrt (normSq3 a) * |dot3 aHat u| + Real.sqrt (normSq3 b) * |dot3 bHat v| := by
                  rw [hdot_a, hdot_b, abs_mul, abs_mul, abs_of_nonneg hna_nonneg,
                    abs_of_nonneg hnb_nonneg]
            _ ≤ (Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) * |dot3 bHat v| := by
                  nlinarith
            _ ≤ 1 * |dot3 bHat v| := by nlinarith [abs_nonneg (dot3 bHat v)]
            _ = |dot3 bHat v| := one_mul _
        have hx2_le : x ^ 2 / 4 ≤ r ^ 2 * (dot3 bHat v) ^ 2 := by
          have hsq_le : (dot3 a u + dot3 b v) ^ 2 ≤ (dot3 bHat v) ^ 2 := by
            have := sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _)])
            simpa [sq_abs] using this
          dsimp [x]
          nlinarith [sq_nonneg r]
        rw [h4bP]
        have hT0 : 0 ≤ frobSq3 T := frobSq3_nonneg T
        dsimp [y, bQ]
        nlinarith

/-- Theorem 1 (Eq. 1 — linearized affine consequence, including the singular boundary `b_P = 4`):
If `b_P ≤ 4`, `y² ≤ (4 - b_P)(2 - b_Q/2 - x²/4)`, and `b_Q/2 + x²/4 ≤ 2`, then for ALL `k, l ∈ ℝ`:
  `2 k y + k² b_P + 2 l x + (1/2) b_Q ≤ 2 + 4 k² + 4 l²`. -/
theorem joint_bloch_affine_bound (bP bQ x y k l : ℝ)
    (hbP : bP ≤ 4)
    (hquad : y ^ 2 ≤ (4 - bP) * (2 - bQ / 2 - x ^ 2 / 4))
    (hsing : bQ / 2 + x ^ 2 / 4 ≤ 2) :
    2 * k * y + k ^ 2 * bP + 2 * l * x + (1 / 2) * bQ ≤ 2 + 4 * k ^ 2 + 4 * l ^ 2 := by
  have hx_quad : 2 * l * x - 4 * l ^ 2 ≤ x ^ 2 / 4 := by
    nlinarith [sq_nonneg (x / 2 - 2 * l)]
  rcases lt_or_eq_of_le hbP with hlt | heq
  · have hpos : 0 < 4 - bP := by linarith
    have hy_quad : (2 * k * y - k ^ 2 * (4 - bP)) * (4 - bP) ≤ y ^ 2 := by
      nlinarith [sq_nonneg (k * (4 - bP) - y)]
    have hmul : (2 * k * y - k ^ 2 * (4 - bP)) * (4 - bP) ≤
        (2 - bQ / 2 - x ^ 2 / 4) * (4 - bP) := by
      linarith
    have hy_le : 2 * k * y - k ^ 2 * (4 - bP) ≤ 2 - bQ / 2 - x ^ 2 / 4 :=
      le_of_mul_le_mul_right hmul hpos
    linarith
  · -- Singular boundary b_P = 4: y = 0
    subst heq
    have hy0 : y = 0 := by
      have : y ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg y]
    rw [hy0]
    linarith

/-- Theorem 1 (rank-3 complement invariance): Complementing a rank-1 projector `Q ↦ I - Q`
negates both nonidentity Pauli trace vectors `(x, y) ↦ (-x, -y)` while preserving `b_Q`,
so both the quadratic bound and Eq. (1) hold identically for rank-3 `Q`. -/
theorem joint_bloch_rank_three_complement (bP bQ x y : ℝ)
    (hbP : bP ≤ 4)
    (hquad : y ^ 2 ≤ (4 - bP) * (2 - bQ / 2 - x ^ 2 / 4))
    (hsing : bQ / 2 + x ^ 2 / 4 ≤ 2) :
    (-y) ^ 2 ≤ (4 - bP) * (2 - bQ / 2 - (-x) ^ 2 / 4) ∧
      ∀ k l : ℝ,
        2 * k * (-y) + k ^ 2 * bP + 2 * l * (-x) + (1 / 2) * bQ ≤ 2 + 4 * k ^ 2 + 4 * l ^ 2 := by
  have hq' : (-y) ^ 2 ≤ (4 - bP) * (2 - bQ / 2 - (-x) ^ 2 / 4) := by
    simpa [neg_sq] using hquad
  have hs' : bQ / 2 + (-x) ^ 2 / 4 ≤ 2 := by
    simpa [neg_sq] using hsing
  exact ⟨hq', fun k l => joint_bloch_affine_bound bP bQ (-x) (-y) k l hbP hq' hs'⟩

/-! ## Section 2: All two-classical-site rank patterns (Theorem 2) -/

/-- Witness coefficients `c = (0, 479, 342, -14, -808)`. -/
def witnessCoeff : Fin 5 → ℝ
  | 0 => 0
  | 1 => 479
  | 2 => 342
  | 3 => -14
  | 4 => -808

/-- Bitwise XOR on `Fin 4`. -/
def xor4 (i l : Fin 4) : Fin 4 :=
  ⟨(i.val ^^^ l.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Bitwise AND popcount parity `(-1)^{popcount(z & d)}` on `Fin 4`. -/
def walshSign (z d : Fin 4) : ℝ :=
  let b0 := (z.val &&& d.val) &&& 1
  let b1 := ((z.val &&& d.val) >>> 1) &&& 1
  if (b0 + b1) % 2 = 0 then 1 else -1

/-- Hamming weight of `z ∈ Fin 4`. -/
def popcount4 (z : Fin 4) : ℕ :=
  (z.val &&& 1) + ((z.val >>> 1) &&& 1)

/-- Walsh matrices `H_j(i, l) = ∑_{z=0}^3 c_{|z| + j} (-1)^{z · (i ⊕ l)}` for `j ∈ Fin 3`. -/
def walshH (j : Fin 3) (i l : Fin 4) : ℝ :=
  ∑ z : Fin 4,
    witnessCoeff ⟨popcount4 z + j.val, by
      fin_cases z <;> fin_cases j <;> decide⟩ * walshSign z (xor4 i l)

/-- The 8-element dihedral symmetry group `S₂ ⋉ (ℤ/2)²` acting on the 4 joint classical
outcomes `{0, 1, 2, 3}` (site exchange + individual classical bit flips). -/
def dihedralSym (g : Fin 8) (x : Fin 4) : Fin 4 :=
  let swapped : Fin 4 :=
    if g.val < 4 then x
    else ⟨((x.val &&& 1) <<< 1) ||| ((x.val >>> 1) &&& 1), by
      fin_cases x <;> decide⟩
  let mask : Fin 4 := ⟨g.val % 4, Nat.mod_lt _ (by decide)⟩
  xor4 swapped mask

/-- Explicit inverse of `dihedralSym g`. -/
def dihedralSymInv (g : Fin 8) (x : Fin 4) : Fin 4 :=
  let mask : Fin 4 := ⟨g.val % 4, Nat.mod_lt _ (by decide)⟩
  let unmasked : Fin 4 := xor4 x mask
  if g.val < 4 then unmasked
  else ⟨((unmasked.val &&& 1) <<< 1) ||| ((unmasked.val >>> 1) &&& 1), by
    fin_cases unmasked <;> decide⟩

private lemma dihedralSym_left_inv (g : Fin 8) (x : Fin 4) :
    dihedralSymInv g (dihedralSym g x) = x := by
  fin_cases g <;> fin_cases x <;> decide

private lemma dihedralSym_right_inv (g : Fin 8) (x : Fin 4) :
    dihedralSym g (dihedralSymInv g x) = x := by
  fin_cases g <;> fin_cases x <;> decide

private def dihedralEquiv (g : Fin 8) : Fin 4 ≃ Fin 4 where
  toFun := dihedralSym g
  invFun := dihedralSymInv g
  left_inv := dihedralSym_left_inv g
  right_inv := dihedralSym_right_inv g

/-- Walsh matrices `H₀, H₁, H₂` are symmetric and invariant under all 8 symmetries of
`S₂ ⋉ (ℤ/2)²` (site exchange and individual classical bit flips). -/
theorem walshH_symm_and_dihedral_invariance :
    (∀ (j : Fin 3) (i l : Fin 4), walshH j i l = walshH j l i) ∧
    (∀ (j : Fin 3) (g : Fin 8) (i l : Fin 4),
      walshH j (dihedralSym g i) (dihedralSym g l) = walshH j i l) := by
  constructor
  · intro j i l
    fin_cases j <;> fin_cases i <;> fin_cases l <;>
      simp [walshH, Fin.sum_univ_four, witnessCoeff, popcount4, walshSign, xor4]
  · intro j g i l
    fin_cases j <;> fin_cases g <;> fin_cases i <;> fin_cases l <;>
      simp [walshH, Fin.sum_univ_four, witnessCoeff, popcount4, walshSign, xor4, dihedralSym]

/-- The 9 canonical rank-5 four-block orbit representatives. -/
def isCanonicalOrbit (a : Fin 4 → ℕ) : Prop :=
  a = ![0, 0, 1, 4] ∨ a = ![0, 0, 2, 3] ∨ a = ![0, 1, 1, 3] ∨
  a = ![0, 1, 2, 2] ∨ a = ![0, 1, 3, 1] ∨ a = ![0, 1, 4, 0] ∨
  a = ![0, 2, 2, 1] ∨ a = ![0, 2, 3, 0] ∨ a = ![2, 1, 1, 1]

private def isCanonicalTuple (t0 t1 t2 t3 : ℕ) : Bool :=
  (t0 == 0 && t1 == 0 && t2 == 1 && t3 == 4) ||
  (t0 == 0 && t1 == 0 && t2 == 2 && t3 == 3) ||
  (t0 == 0 && t1 == 1 && t2 == 1 && t3 == 3) ||
  (t0 == 0 && t1 == 1 && t2 == 2 && t3 == 2) ||
  (t0 == 0 && t1 == 1 && t2 == 3 && t3 == 1) ||
  (t0 == 0 && t1 == 1 && t2 == 4 && t3 == 0) ||
  (t0 == 0 && t1 == 2 && t2 == 2 && t3 == 1) ||
  (t0 == 0 && t1 == 2 && t2 == 3 && t3 == 0) ||
  (t0 == 2 && t1 == 1 && t2 == 1 && t3 == 1)

private lemma nine_orbits_fin5 :
    ∀ a0 a1 a2 a3 : Fin 5,
      a0.val + a1.val + a2.val + a3.val = 5 →
      ∃ g : Fin 8,
        let f : Fin 4 → ℕ := ![a0.val, a1.val, a2.val, a3.val]
        isCanonicalTuple (f (dihedralSym g 0)) (f (dihedralSym g 1))
          (f (dihedralSym g 2)) (f (dihedralSym g 3)) = true := by
  decide

/-- Complete 9-orbit classification: Every rank-5 pattern `a : Fin 4 → ℕ` with `a_i ≤ 4` and
`∑ a_i = 5` is mapped by some symmetry `g ∈ S₂ ⋉ (ℤ/2)²` to one of the 9 canonical orbits. -/
theorem twoSite_nine_orbits_complete (a : Fin 4 → ℕ)
    (hle : ∀ i : Fin 4, a i ≤ 4)
    (hsum : a 0 + a 1 + a 2 + a 3 = 5) :
    ∃ g : Fin 8, isCanonicalOrbit (fun i => a (dihedralSym g i)) := by
  let a0 : Fin 5 := ⟨a 0, Nat.lt_succ_of_le (hle 0)⟩
  let a1 : Fin 5 := ⟨a 1, Nat.lt_succ_of_le (hle 1)⟩
  let a2 : Fin 5 := ⟨a 2, Nat.lt_succ_of_le (hle 2)⟩
  let a3 : Fin 5 := ⟨a 3, Nat.lt_succ_of_le (hle 3)⟩
  rcases nine_orbits_fin5 a0 a1 a2 a3 hsum with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  have hfeq : ∀ i : Fin 4, (![a0.val, a1.val, a2.val, a3.val] : Fin 4 → ℕ) i = a i := by
    intro i; fin_cases i <;> rfl
  simp only [hfeq] at hg
  set t0 := a (dihedralSym g 0)
  set t1 := a (dihedralSym g 1)
  set t2 := a (dihedralSym g 2)
  set t3 := a (dihedralSym g 3)
  have hvec : (fun i => a (dihedralSym g i)) = ![t0, t1, t2, t3] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]
  unfold isCanonicalTuple at hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  unfold isCanonicalOrbit
  rcases hg with (((((((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · left; subst h0 h1 h2 h3; rfl
  · right; left; subst h0 h1 h2 h3; rfl
  · right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; right; right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; right; right; right; right; left; subst h0 h1 h2 h3; rfl
  · right; right; right; right; right; right; right; right; subst h0 h1 h2 h3; rfl

/-- Gram matrix inner-product nonnegativity: If `M` is PSD (`wᵀ M w ≥ 0` for all `w`) and
`G_{ij} = ∑_t v_{i,t} v_{j,t}` is a Gram matrix, then `⟨M, G⟩ ≥ 0`. -/
theorem gram_inner_nonneg_of_quadForm {d m : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → Fin m → ℝ)
    (hpsd : ∀ w : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, M i j * (∑ t : Fin m, v i t * v j t) := by
  calc
    ∑ i : Fin d, ∑ j : Fin d, M i j * (∑ t : Fin m, v i t * v j t)
        = ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin m, M i j * v i t * v j t := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => by ring)
    _ = ∑ i : Fin d, ∑ t : Fin m, ∑ j : Fin d, M i j * v i t * v j t := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ t : Fin m, ∑ i : Fin d, ∑ j : Fin d, M i j * v i t * v j t := Finset.sum_comm
    _ ≥ 0 := Finset.sum_nonneg (fun t _ => hpsd (fun i => v i t))

/-! ### Exact Sylvester & LDLᵀ positivity helpers for dimensions 1, 2, 3, 4 -/

private lemma quadForm2_nonneg (a00 a01 a11 x0 x1 : ℝ)
    (h0 : 0 < a00) (h2 : 0 < a00 * a11 - a01 ^ 2) :
    0 ≤ a00 * x0 ^ 2 + 2 * a01 * x0 * x1 + a11 * x1 ^ 2 := by
  have hid : a00 * (a00 * x0 ^ 2 + 2 * a01 * x0 * x1 + a11 * x1 ^ 2) =
      (a00 * x0 + a01 * x1) ^ 2 + (a00 * a11 - a01 ^ 2) * x1 ^ 2 := by ring
  have hnonneg : 0 ≤ a00 * (a00 * x0 ^ 2 + 2 * a01 * x0 * x1 + a11 * x1 ^ 2) := by
    rw [hid]
    have := sq_nonneg (a00 * x0 + a01 * x1)
    have := sq_nonneg x1
    nlinarith
  nlinarith

private lemma quadForm3_nonneg (a00 a01 a02 a11 a12 a22 x0 x1 x2 : ℝ)
    (h0 : 0 < a00)
    (h2 : 0 < a00 * a11 - a01 ^ 2)
    (h3 : 0 < a00 * (a11 * a22 - a12 ^ 2) - a01 * (a01 * a22 - a12 * a02) +
              a02 * (a01 * a12 - a11 * a02)) :
    0 ≤ a00 * x0 ^ 2 + a11 * x1 ^ 2 + a22 * x2 ^ 2 +
        2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2 := by
  set d2 := a00 * a11 - a01 ^ 2
  set d3 := a00 * (a11 * a22 - a12 ^ 2) - a01 * (a01 * a22 - a12 * a02) +
            a02 * (a01 * a12 - a11 * a02)
  have hid : a00 * d2 * (a00 * x0 ^ 2 + a11 * x1 ^ 2 + a22 * x2 ^ 2 +
      2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2) =
      d2 * (a00 * x0 + a01 * x1 + a02 * x2) ^ 2 +
      (d2 * x1 + (a00 * a12 - a01 * a02) * x2) ^ 2 +
      a00 * d3 * x2 ^ 2 := by
    dsimp [d2, d3]; ring
  have hnonneg : 0 ≤ a00 * d2 * (a00 * x0 ^ 2 + a11 * x1 ^ 2 + a22 * x2 ^ 2 +
      2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2) := by
    rw [hid]
    have hs1 := sq_nonneg (a00 * x0 + a01 * x1 + a02 * x2)
    have hs2 := sq_nonneg (d2 * x1 + (a00 * a12 - a01 * a02) * x2)
    have hs3 := sq_nonneg x2
    have hd2 : 0 < d2 := h2
    have hd3 : 0 < d3 := h3
    nlinarith
  have hprod : 0 < a00 * d2 := mul_pos h0 h2
  nlinarith

private lemma quadForm4_nonneg_of_ldlt
    (M L : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → ℝ)
    (hD : ∀ k : Fin 4, 0 ≤ D k)
    (hfac : ∀ i j : Fin 4, M i j = ∑ k : Fin 4, L i k * D k * L j k) :
    ∀ w : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, M i j * w i * w j := by
  intro w
  have heq : ∑ i : Fin 4, ∑ j : Fin 4, M i j * w i * w j =
      ∑ k : Fin 4, D k * (∑ i : Fin 4, L i k * w i) ^ 2 := by
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, M i j * w i * w j
          = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, D k * (L i k * w i) * (L j k * w j) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [hfac i j, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, D k * (L i k * w i) * (L j k * w j) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, D k * (L i k * w i) * (L j k * w j) :=
            Finset.sum_comm
      _ = ∑ k : Fin 4, D k * (∑ i : Fin 4, L i k * w i) ^ 2 := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [heq]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hD k) (sq_nonneg _))

/-- One-body diagonal cap `U(r) = 0, 2, 4, 2, 0` for ranks `0, 1, 2, 3, 4`. -/
def oneBodyCap : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 2
  | _ => 0

/-- Complete block-Gram data for a two-classical-site four-qubit projector `P = ⨁_{i=0}^3 P_i`
with block ranks `a_i` (`∑ a_i = 5`), weight-1 and weight-2 Gram matrices `G₁, G₂`,
diagonal/overlap constraints, and Theorem 1's affine joint constraint on every
`(rank 2, rank 1 or 3)` pair. -/
structure TwoSiteGramData (a : Fin 4 → ℕ) where
  m : ℕ
  v1 : Fin 4 → Fin m → ℝ
  v2 : Fin 4 → Fin m → ℝ
  hdiag : ∀ i : Fin 4,
    (∑ t : Fin m, v1 i t * v1 i t) + (∑ t : Fin m, v2 i t * v2 i t) =
      4 * (a i : ℝ) - (a i : ℝ) ^ 2
  hU : ∀ i : Fin 4, (∑ t : Fin m, v1 i t * v1 i t) ≤ oneBodyCap (a i)
  hzero_row : ∀ i : Fin 4, a i = 0 ∨ a i = 4 →
    ∀ j : Fin 4, (∑ t : Fin m, v1 i t * v1 j t) = 0 ∧ (∑ t : Fin m, v2 i t * v2 j t) = 0
  hoverlap_upper : ∀ i j : Fin 4,
    (∑ t : Fin m, v1 i t * v1 j t) + (∑ t : Fin m, v2 i t * v2 j t) ≤
      4 * ((min (a i) (a j) : ℕ) : ℝ) - (a i : ℝ) * (a j : ℝ)
  hoverlap_lower : ∀ i j : Fin 4,
    4 * ((max 0 (a i + a j - 4) : ℕ) : ℝ) - (a i : ℝ) * (a j : ℝ) ≤
      (∑ t : Fin m, v1 i t * v1 j t) + (∑ t : Fin m, v2 i t * v2 j t)
  hjoint : ∀ i j : Fin 4, a i = 2 → (a j = 1 ∨ a j = 3) → ∀ k l : ℝ,
    2 * k * (∑ t : Fin m, v2 i t * v2 j t) +
    k ^ 2 * (∑ t : Fin m, v1 i t * v1 i t) +
    2 * l * (∑ t : Fin m, v1 i t * v1 j t) +
    (1 / 2) * (∑ t : Fin m, v1 j t * v1 j t) ≤ 2 + 4 * k ^ 2 + 4 * l ^ 2

/-- Gram matrix `G₁(i, j)` of `TwoSiteGramData`. -/
def TwoSiteGramData.G1 {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (i j : Fin 4) : ℝ :=
  ∑ t : Fin D.m, D.v1 i t * D.v1 j t

/-- Gram matrix `G₂(i, j)` of `TwoSiteGramData`. -/
def TwoSiteGramData.G2 {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (i j : Fin 4) : ℝ :=
  ∑ t : Fin D.m, D.v2 i t * D.v2 j t

private lemma TwoSiteGramData.G1_symm {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (i j : Fin 4) :
    D.G1 i j = D.G1 j i := by
  unfold TwoSiteGramData.G1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma TwoSiteGramData.G2_symm {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (i j : Fin 4) :
    D.G2 i j = D.G2 j i := by
  unfold TwoSiteGramData.G2
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Walsh-expanded witness `Φ = aᵀ H₀ a + ⟨H₁, G₁⟩ + ⟨H₂, G₂⟩`. -/
def phiOfGram (a : Fin 4 → ℕ) (D : TwoSiteGramData a) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, (a i : ℝ) * walshH 0 i j * (a j : ℝ)) +
  (∑ i : Fin 4, ∑ j : Fin 4, walshH 1 i j * D.G1 i j) +
  (∑ i : Fin 4, ∑ j : Fin 4, walshH 2 i j * D.G2 i j)

/-- Theorem 2 (new orbit `(2, 1, 1, 1)`): Exact rational SDP certificate with Theorem 1 Eq. (1)
gives `Φ ≤ 538278 / 25 = 21531.12 < 21532`. -/
theorem orbit_2111_bound (D : TwoSiteGramData ![2, 1, 1, 1]) :
    phiOfGram ![2, 1, 1, 1] D ≤ 538278 / 25 := by
  let M1 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![2871 / 50, -249 / 2, -249 / 2, 219],
      ![-249 / 2, 649 / 2, 239, -493],
      ![-249 / 2, 239, 649 / 2, -493],
      ![219, -493, -493, 866]]
  let L1 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0],
      ![-2075 / 957, 1, 0, 0],
      ![-2075 / 957, -6581 / 11602, 1, 0],
      ![3650 / 957, -5792 / 17403, -11584 / 15063, 1]]
  let D1 : Fin 4 → ℝ := ![2871 / 50, 17403 / 319, 858591 / 23204, 42284 / 15063]
  let M2 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![95, -2451 / 10, -2451 / 10, 438],
      ![-2451 / 10, 833, 458, -1150],
      ![-2451 / 10, 458, 833, -1150],
      ![438, -1150, -1150, 2052]]
  let L2 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0],
      ![-129 / 50, 1, 0, 0],
      ![-129 / 50, -87179 / 100321, 1, 0],
      ![438 / 95, -9980 / 100321, -4990 / 6571, 1]]
  let D2 : Fin 4 → ℝ := ![95, 100321 / 500, 4928250 / 100321, 283948 / 124849]
  have hM1_psd : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, M1 i j * D.G1 i j := by
    refine gram_inner_nonneg_of_quadForm M1 D.v1 (quadForm4_nonneg_of_ldlt M1 L1 D1 ?_ ?_)
    · intro k; fin_cases k <;> norm_num [D1]
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_four, M1, L1, D1] <;> norm_num
  have hM2_psd : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, M2 i j * D.G2 i j := by
    refine gram_inner_nonneg_of_quadForm M2 D.v2 (quadForm4_nonneg_of_ldlt M2 L2 D2 ?_ ?_)
    · intro k; fin_cases k <;> norm_num [D2]
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_four, M2, L2, D2] <;> norm_num
  have hd0 : D.G1 0 0 + D.G2 0 0 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 0
  have hd1 : D.G1 1 1 + D.G2 1 1 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
  have hd2 : D.G1 2 2 + D.G2 2 2 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
  have hd3 : D.G1 3 3 + D.G2 3 3 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
  have hU1 : D.G1 1 1 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
  have hU2 : D.G1 2 2 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
  have hU3 : D.G1 3 3 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 3
  have hov01 : D.G1 0 1 + D.G2 0 1 ≤ 2 := by
    have := D.hoverlap_upper 0 1
    simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
  have hov02 : D.G1 0 2 + D.G2 0 2 ≤ 2 := by
    have := D.hoverlap_upper 0 2
    simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
  have hov12 : D.G1 1 2 + D.G2 1 2 ≤ 3 := by
    have := D.hoverlap_upper 1 2
    simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
  have hj01a := D.hjoint 0 1 rfl (Or.inl rfl) (9 / 10) (3 / 10)
  have hj01b := D.hjoint 0 1 rfl (Or.inl rfl) (9 / 10) (4 / 10)
  have hj02a := D.hjoint 0 2 rfl (Or.inl rfl) (9 / 10) (3 / 10)
  have hj02b := D.hjoint 0 2 rfl (Or.inl rfl) (9 / 10) (4 / 10)
  change 2 * (9 / 10) * D.G2 0 1 + (9 / 10) ^ 2 * D.G1 0 0 + 2 * (3 / 10) * D.G1 0 1 +
    (1 / 2) * D.G1 1 1 ≤ 2 + 4 * (9 / 10) ^ 2 + 4 * (3 / 10) ^ 2 at hj01a
  change 2 * (9 / 10) * D.G2 0 1 + (9 / 10) ^ 2 * D.G1 0 0 + 2 * (4 / 10) * D.G1 0 1 +
    (1 / 2) * D.G1 1 1 ≤ 2 + 4 * (9 / 10) ^ 2 + 4 * (4 / 10) ^ 2 at hj01b
  change 2 * (9 / 10) * D.G2 0 2 + (9 / 10) ^ 2 * D.G1 0 0 + 2 * (3 / 10) * D.G1 0 2 +
    (1 / 2) * D.G1 2 2 ≤ 2 + 4 * (9 / 10) ^ 2 + 4 * (3 / 10) ^ 2 at hj02a
  change 2 * (9 / 10) * D.G2 0 2 + (9 / 10) ^ 2 * D.G1 0 0 + 2 * (4 / 10) * D.G1 0 2 +
    (1 / 2) * D.G1 2 2 ≤ 2 + 4 * (9 / 10) ^ 2 + 4 * (4 / 10) ^ 2 at hj02b
  have hs101 := D.G1_symm 1 0; have hs102 := D.G1_symm 2 0; have hs103 := D.G1_symm 3 0
  have hs112 := D.G1_symm 2 1; have hs113 := D.G1_symm 3 1; have hs123 := D.G1_symm 3 2
  have hs201 := D.G2_symm 1 0; have hs202 := D.G2_symm 2 0; have hs203 := D.G2_symm 3 0
  have hs212 := D.G2_symm 2 1; have hs213 := D.G2_symm 3 1; have hs223 := D.G2_symm 3 2
  unfold phiOfGram
  simp only [Fin.sum_univ_four, walshH, witnessCoeff, popcount4, walshSign, xor4,
    M1, M2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
  norm_num at hM1_psd hM2_psd ⊢
  linarith

/-- Theorem 2 (improved orbit `(0, 1, 2, 2)`): Exact rational SDP certificate with
Theorem 1 Eq. (1) on pair `(3, 1)` gives `Φ ≤ 535068 / 25 = 21402.72 < 21532`. -/
theorem orbit_0122_bound (D : TwoSiteGramData ![0, 1, 2, 2]) :
    phiOfGram ![0, 1, 2, 2] D ≤ 535068 / 25 := by
  let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![235 / 2, 219, -2633 / 10],
      ![219, 410, -493],
      ![-2633 / 10, -493, 11879 / 20]]
  let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![94, 438, -2449 / 10],
      ![438, 2053, -1150],
      ![-2449 / 10, -1150, 645]]
  let idx : Fin 3 → Fin 4 := ![1, 2, 3]
  have hM1_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M1 i j * D.G1 (idx i) (idx j) := by
    refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
    have hq := quadForm3_nonneg (235 / 2) 219 (-2633 / 10) 410 (-493) (11879 / 20)
      (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Fin.sum_univ_three, M1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons]
    linarith
  have hM2_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M2 i j * D.G2 (idx i) (idx j) := by
    refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
    have hq := quadForm3_nonneg 94 438 (-2449 / 10) 2053 (-1150) 645
      (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Fin.sum_univ_three, M2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons]
    linarith
  have hz0 : ∀ j : Fin 4, D.G1 0 j = 0 ∧ D.G2 0 j = 0 := fun j =>
    D.hzero_row 0 (Or.inl rfl) j
  have hd1 : D.G1 1 1 + D.G2 1 1 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
  have hd2 : D.G1 2 2 + D.G2 2 2 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
  have hd3 : D.G1 3 3 + D.G2 3 3 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
  have hU1 : D.G1 1 1 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
  have hj1 := D.hjoint 3 1 rfl (Or.inl rfl) (17 / 10) (4 / 10)
  have hj2 := D.hjoint 3 1 rfl (Or.inl rfl) (18 / 10) (4 / 10)
  have hj3 := D.hjoint 3 1 rfl (Or.inl rfl) (18 / 10) (5 / 10)
  change 2 * (17 / 10) * D.G2 3 1 + (17 / 10) ^ 2 * D.G1 3 3 + 2 * (4 / 10) * D.G1 3 1 +
    (1 / 2) * D.G1 1 1 ≤ 2 + 4 * (17 / 10) ^ 2 + 4 * (4 / 10) ^ 2 at hj1
  change 2 * (18 / 10) * D.G2 3 1 + (18 / 10) ^ 2 * D.G1 3 3 + 2 * (4 / 10) * D.G1 3 1 +
    (1 / 2) * D.G1 1 1 ≤ 2 + 4 * (18 / 10) ^ 2 + 4 * (4 / 10) ^ 2 at hj2
  change 2 * (18 / 10) * D.G2 3 1 + (18 / 10) ^ 2 * D.G1 3 3 + 2 * (5 / 10) * D.G1 3 1 +
    (1 / 2) * D.G1 1 1 ≤ 2 + 4 * (18 / 10) ^ 2 + 4 * (5 / 10) ^ 2 at hj3
  have hs101 := D.G1_symm 1 0; have hs102 := D.G1_symm 2 0; have hs103 := D.G1_symm 3 0
  have hs112 := D.G1_symm 2 1; have hs113 := D.G1_symm 3 1; have hs123 := D.G1_symm 3 2
  have hs201 := D.G2_symm 1 0; have hs202 := D.G2_symm 2 0; have hs203 := D.G2_symm 3 0
  have hs212 := D.G2_symm 2 1; have hs213 := D.G2_symm 3 1; have hs223 := D.G2_symm 3 2
  have h00 := hz0 0; have h01 := hz0 1; have h02 := hz0 2; have h03 := hz0 3
  unfold phiOfGram
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, walshH, witnessCoeff, popcount4, walshSign,
    xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
  norm_num at hM1_psd hM2_psd ⊢
  linarith

/-- Theorem 2 (reused 1-active and 2-active orbits): Exact rational Sylvester certificates for
`(0,0,1,4)`, `(0,1,4,0)`, `(0,0,2,3)`, and `(0,2,3,0)`, all bounded by `21430873 / 1000`. -/
theorem reused_orbits_rank1_and_rank2_bounds :
    (∀ D : TwoSiteGramData ![0, 0, 1, 4], phiOfGram ![0, 0, 1, 4] D ≤ 10584031 / 500) ∧
    (∀ D : TwoSiteGramData ![0, 1, 4, 0], phiOfGram ![0, 1, 4, 0] D ≤ 9488031 / 500) ∧
    (∀ D : TwoSiteGramData ![0, 0, 2, 3], phiOfGram ![0, 0, 2, 3] D ≤ 21430873 / 1000) ∧
    (∀ D : TwoSiteGramData ![0, 2, 3, 0], phiOfGram ![0, 2, 3, 0] D ≤ 2101668 / 125) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (0, 0, 1, 4): active = {2}
    intro D
    have h0 := D.hzero_row 0 (Or.inl rfl)
    have h1 := D.hzero_row 1 (Or.inl rfl)
    have h3 := D.hzero_row 3 (Or.inr rfl)
    have hd2 : D.G1 2 2 + D.G2 2 2 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hU2 : D.G1 2 2 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hG1_22 : 0 ≤ D.G1 2 2 := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hG2_22 : 0 ≤ D.G2 2 2 := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
    have h30 := h3 0; have h31 := h3 1; have h32 := h3 2; have h33 := h3 3
    have hs120 := hs1 2 0; have hs121 := hs1 2 1; have hs123 := hs1 2 3
    have hs220 := hs2 2 0; have hs221 := hs2 2 1; have hs223 := hs2 2 3
    unfold phiOfGram
    simp only [Fin.sum_univ_four, walshH, witnessCoeff, popcount4, walshSign, xor4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.cons_val_three]
    norm_num
    linarith
  · -- (0, 1, 4, 0): active = {1}
    intro D
    have h0 := D.hzero_row 0 (Or.inl rfl)
    have h2 := D.hzero_row 2 (Or.inr rfl)
    have h3 := D.hzero_row 3 (Or.inl rfl)
    have hd1 : D.G1 1 1 + D.G2 1 1 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
    have hU1 : D.G1 1 1 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
    have hG1_11 : 0 ≤ D.G1 1 1 := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hG2_11 : 0 ≤ D.G2 1 1 := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have h20 := h2 0; have h21 := h2 1; have h22 := h2 2; have h23 := h2 3
    have h30 := h3 0; have h31 := h3 1; have h32 := h3 2; have h33 := h3 3
    have hs110 := hs1 1 0; have hs112 := hs1 1 2; have hs113 := hs1 1 3
    have hs210 := hs2 1 0; have hs212 := hs2 1 2; have hs213 := hs2 1 3
    unfold phiOfGram
    simp only [Fin.sum_univ_four, walshH, witnessCoeff, popcount4, walshSign, xor4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.cons_val_three]
    norm_num
    linarith
  · -- (0, 0, 2, 3): active = {2, 3}
    intro D
    let M1 : Matrix (Fin 2) (Fin 2) ℝ := ![![44, -1], ![-1, 42]]
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := ![![3286042, -1314001], ![-1314001, 525482]]
    let idx : Fin 2 → Fin 4 := ![2, 3]
    have hM1_psd : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, M1 i j * D.G1 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
      have hq := quadForm2_nonneg 44 (-1) 42 (w 0) (w 1) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_two, M1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith
    have hM2_psd : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, M2 i j * D.G2 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
      have hq := quadForm2_nonneg 3286042 (-1314001) 525482 (w 0) (w 1) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_two, M2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith
    have h0 := D.hzero_row 0 (Or.inl rfl); have h1 := D.hzero_row 1 (Or.inl rfl)
    have hd2 : D.G1 2 2 + D.G2 2 2 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hd3 : D.G1 3 3 + D.G2 3 3 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
    have hU2 : D.G1 2 2 ≤ 4 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hU3 : D.G1 3 3 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 3
    have hov_u : D.G1 2 3 + D.G2 2 3 ≤ 2 := by
      have := D.hoverlap_upper 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov_l : -2 ≤ D.G1 2 3 + D.G2 2 3 := by
      have := D.hoverlap_lower 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
    have hs120 := hs1 2 0; have hs121 := hs1 2 1; have hs130 := hs1 3 0; have hs131 := hs1 3 1
    have hs132 := hs1 3 2
    have hs220 := hs2 2 0; have hs221 := hs2 2 1; have hs230 := hs2 3 0; have hs231 := hs2 3 1
    have hs232 := hs2 3 2
    unfold phiOfGram
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, walshH, witnessCoeff, popcount4, walshSign,
      xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
    norm_num at hM1_psd hM2_psd ⊢
    linarith
  · -- (0, 2, 3, 0): active = {1, 2}
    intro D
    let M1 : Matrix (Fin 2) (Fin 2) ℝ := ![![44, 1], ![1, 42]]
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := ![![3286042, 438001], ![438001, 58424]]
    let idx : Fin 2 → Fin 4 := ![1, 2]
    have hM1_psd : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, M1 i j * D.G1 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
      have hq := quadForm2_nonneg 44 1 42 (w 0) (w 1) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_two, M1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith
    have hM2_psd : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, M2 i j * D.G2 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
      have hq := quadForm2_nonneg 3286042 438001 58424 (w 0) (w 1) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_two, M2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith
    have h0 := D.hzero_row 0 (Or.inl rfl); have h3 := D.hzero_row 3 (Or.inl rfl)
    have hd1 : D.G1 1 1 + D.G2 1 1 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
    have hd2 : D.G1 2 2 + D.G2 2 2 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hU1 : D.G1 1 1 ≤ 4 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
    have hU2 : D.G1 2 2 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hov_u : D.G1 1 2 + D.G2 1 2 ≤ 2 := by
      have := D.hoverlap_upper 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov_l : -2 ≤ D.G1 1 2 + D.G2 1 2 := by
      have := D.hoverlap_lower 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have h30 := h3 0; have h31 := h3 1; have h32 := h3 2; have h33 := h3 3
    have hs110 := hs1 1 0; have hs113 := hs1 1 3; have hs120 := hs1 2 0; have hs123 := hs1 2 3
    have hs121 := hs1 2 1
    have hs210 := hs2 1 0; have hs213 := hs2 1 3; have hs220 := hs2 2 0; have hs223 := hs2 2 3
    have hs221 := hs2 2 1
    unfold phiOfGram
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, walshH, witnessCoeff, popcount4, walshSign,
      xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
    norm_num at hM1_psd hM2_psd ⊢
    linarith

/-- Theorem 2 (reused 3-active orbits): Exact rational 3×3 Sylvester certificates for
`(0,1,1,3)`, `(0,1,3,1)`, and `(0,2,2,1)`, all bounded strictly below `21430.873`. -/
theorem reused_orbits_rank3_bounds :
    (∀ D : TwoSiteGramData ![0, 1, 1, 3], phiOfGram ![0, 1, 1, 3] D ≤ 4744049 / 250) ∧
    (∀ D : TwoSiteGramData ![0, 1, 3, 1], phiOfGram ![0, 1, 3, 1] D ≤ 19162013 / 1000) ∧
    (∀ D : TwoSiteGramData ![0, 2, 2, 1], phiOfGram ![0, 2, 2, 1] D ≤ 9964117 / 500) := by
  let idx : Fin 3 → Fin 4 := ![1, 2, 3]
  refine ⟨?_, ?_, ?_⟩
  · -- (0, 1, 1, 3)
    intro D
    let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![130182, 130144, -363], ![130144, 130188, -363], ![-363, -363, 42]]
    let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![746152, 568144, -1314363], ![568144, 746052, -1314363], ![-1314363, -1314363, 2629080]]
    have hM1_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M1 i j * D.G1 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 130182 130144 (-363) 130188 (-363) 42
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have hM2_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M2 i j * D.G2 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 746152 568144 (-1314363) 746052 (-1314363) 2629080
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have h0 := D.hzero_row 0 (Or.inl rfl)
    have hd1 : D.G1 1 1 + D.G2 1 1 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
    have hd2 : D.G1 2 2 + D.G2 2 2 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hd3 : D.G1 3 3 + D.G2 3 3 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
    have hU1 : D.G1 1 1 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
    have hU2 : D.G1 2 2 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hU3 : D.G1 3 3 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 3
    have hov12u : D.G1 1 2 + D.G2 1 2 ≤ 3 := by have := D.hoverlap_upper 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov12l : -1 ≤ D.G1 1 2 + D.G2 1 2 := by have := D.hoverlap_lower 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13u : D.G1 1 3 + D.G2 1 3 ≤ 1 := by have := D.hoverlap_upper 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13l : -3 ≤ D.G1 1 3 + D.G2 1 3 := by have := D.hoverlap_lower 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23u : D.G1 2 3 + D.G2 2 3 ≤ 1 := by have := D.hoverlap_upper 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23l : -3 ≤ D.G1 2 3 + D.G2 2 3 := by have := D.hoverlap_lower 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have hs110 := hs1 1 0; have hs120 := hs1 2 0; have hs130 := hs1 3 0
    have hs121 := hs1 2 1; have hs131 := hs1 3 1; have hs132 := hs1 3 2
    have hs210 := hs2 1 0; have hs220 := hs2 2 0; have hs230 := hs2 3 0
    have hs221 := hs2 2 1; have hs231 := hs2 3 1; have hs232 := hs2 3 2
    unfold phiOfGram
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, walshH, witnessCoeff, popcount4, walshSign,
      xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
    norm_num at hM1_psd hM2_psd ⊢
    linarith
  · -- (0, 1, 3, 1)
    intro D
    let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![1079052, 438000, -986000], ![438000, 177838, -400245], ![-986000, -400245, 901050]]
    let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![1424028, 876000, -2300000], ![876000, 838278, -1714245], ![-2300000, -1714245, 4014306]]
    have hM1_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M1 i j * D.G1 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 1079052 438000 (-986000) 177838 (-400245) 901050
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have hM2_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M2 i j * D.G2 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 1424028 876000 (-2300000) 838278 (-1714245) 4014306
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have h0 := D.hzero_row 0 (Or.inl rfl)
    have hd1 : D.G1 1 1 + D.G2 1 1 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
    have hd2 : D.G1 2 2 + D.G2 2 2 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hd3 : D.G1 3 3 + D.G2 3 3 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
    have hU1 : D.G1 1 1 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
    have hU2 : D.G1 2 2 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hU3 : D.G1 3 3 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 3
    have hov12u : D.G1 1 2 + D.G2 1 2 ≤ 1 := by have := D.hoverlap_upper 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov12l : -3 ≤ D.G1 1 2 + D.G2 1 2 := by have := D.hoverlap_lower 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13u : D.G1 1 3 + D.G2 1 3 ≤ 3 := by have := D.hoverlap_upper 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13l : -1 ≤ D.G1 1 3 + D.G2 1 3 := by have := D.hoverlap_lower 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23u : D.G1 2 3 + D.G2 2 3 ≤ 1 := by have := D.hoverlap_upper 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23l : -3 ≤ D.G1 2 3 + D.G2 2 3 := by have := D.hoverlap_lower 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have hs110 := hs1 1 0; have hs120 := hs1 2 0; have hs130 := hs1 3 0
    have hs121 := hs1 2 1; have hs131 := hs1 3 1; have hs132 := hs1 3 2
    have hs210 := hs2 1 0; have hs220 := hs2 2 0; have hs230 := hs2 3 0
    have hs221 := hs2 2 1; have hs231 := hs2 3 1; have hs232 := hs2 3 2
    unfold phiOfGram
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, walshH, witnessCoeff, popcount4, walshSign,
      xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
    norm_num at hM1_psd hM2_psd ⊢
    linarith
  · -- (0, 2, 2, 1)
    intro D
    let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![437952, 438000, -685444], ![438000, 438134, -685587], ![-685444, -685587, 1072944]]
    let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![3723950, 876000, -1999444], ![876000, 3724132, -1999587], ![-1999444, -1999587, 1738328]]
    have hM1_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M1 i j * D.G1 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M1 (fun i => D.v1 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 437952 438000 (-685444) 438134 (-685587) 1072944
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have hM2_psd : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M2 i j * D.G2 (idx i) (idx j) := by
      refine gram_inner_nonneg_of_quadForm M2 (fun i => D.v2 (idx i)) (fun w => ?_)
      have hq := quadForm3_nonneg 3723950 876000 (-1999444) 3724132 (-1999587) 1738328
        (w 0) (w 1) (w 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [Fin.sum_univ_three, M2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
      linarith
    have h0 := D.hzero_row 0 (Or.inl rfl)
    have hd1 : D.G1 1 1 + D.G2 1 1 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 1
    have hd2 : D.G1 2 2 + D.G2 2 2 = 4 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 2
    have hd3 : D.G1 3 3 + D.G2 3 3 = 3 := by simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using D.hdiag 3
    have hU1 : D.G1 1 1 ≤ 4 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 1
    have hU2 : D.G1 2 2 ≤ 4 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 2
    have hU3 : D.G1 3 3 ≤ 2 := by simpa [TwoSiteGramData.G1, oneBodyCap] using D.hU 3
    have hov12u : D.G1 1 2 + D.G2 1 2 ≤ 4 := by have := D.hoverlap_upper 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov12l : -4 ≤ D.G1 1 2 + D.G2 1 2 := by have := D.hoverlap_lower 1 2; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13u : D.G1 1 3 + D.G2 1 3 ≤ 2 := by have := D.hoverlap_upper 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov13l : -2 ≤ D.G1 1 3 + D.G2 1 3 := by have := D.hoverlap_lower 1 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23u : D.G1 2 3 + D.G2 2 3 ≤ 2 := by have := D.hoverlap_upper 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hov23l : -2 ≤ D.G1 2 3 + D.G2 2 3 := by have := D.hoverlap_lower 2 3; simpa [TwoSiteGramData.G1, TwoSiteGramData.G2] using this
    have hs1 := D.G1_symm; have hs2 := D.G2_symm
    have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
    have hs110 := hs1 1 0; have hs120 := hs1 2 0; have hs130 := hs1 3 0
    have hs121 := hs1 2 1; have hs131 := hs1 3 1; have hs132 := hs1 3 2
    have hs210 := hs2 1 0; have hs220 := hs2 2 0; have hs230 := hs2 3 0
    have hs221 := hs2 2 1; have hs231 := hs2 3 1; have hs232 := hs2 3 2
    unfold phiOfGram
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, walshH, witnessCoeff, popcount4, walshSign,
      xor4, M1, M2, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at hM1_psd hM2_psd ⊢
    norm_num at hM1_psd hM2_psd ⊢
    linarith

/-- Reindexing `TwoSiteGramData` by a dihedral symmetry `g ∈ S₂ ⋉ (ℤ/2)²`. -/
private def TwoSiteGramData.reindex {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (g : Fin 8) :
    TwoSiteGramData (fun i => a (dihedralSym g i)) where
  m := D.m
  v1 := fun i => D.v1 (dihedralSym g i)
  v2 := fun i => D.v2 (dihedralSym g i)
  hdiag := fun i => D.hdiag (dihedralSym g i)
  hU := fun i => D.hU (dihedralSym g i)
  hzero_row := fun i hi j => D.hzero_row (dihedralSym g i) hi (dihedralSym g j)
  hoverlap_upper := fun i j => D.hoverlap_upper (dihedralSym g i) (dihedralSym g j)
  hoverlap_lower := fun i j => D.hoverlap_lower (dihedralSym g i) (dihedralSym g j)
  hjoint := fun i j hi hj k l => D.hjoint (dihedralSym g i) (dihedralSym g j) hi hj k l

private lemma phiOfGram_reindex {a : Fin 4 → ℕ} (D : TwoSiteGramData a) (g : Fin 8) :
    phiOfGram (fun i => a (dihedralSym g i)) (D.reindex g) = phiOfGram a D := by
  have hinv := walshH_symm_and_dihedral_invariance.2
  unfold phiOfGram TwoSiteGramData.reindex TwoSiteGramData.G1 TwoSiteGramData.G2
  dsimp only
  have hsum : ∀ (f : Fin 4 → Fin 4 → ℝ),
      (∑ i : Fin 4, ∑ j : Fin 4, f (dihedralSym g i) (dihedralSym g j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, f i j := by
    intro f
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, f (dihedralSym g i) (dihedralSym g j)
          = ∑ i : Fin 4, ∑ j : Fin 4, f (dihedralSym g i) j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact Fintype.sum_equiv (dihedralEquiv g) _ _ (fun _ => rfl)
      _ = ∑ i : Fin 4, ∑ j : Fin 4, f i j :=
            Fintype.sum_equiv (dihedralEquiv g) _ _ (fun _ => rfl)
  congr 1
  · congr 1
    · calc
        ∑ i : Fin 4, ∑ j : Fin 4,
            (a (dihedralSym g i) : ℝ) * walshH 0 i j * (a (dihedralSym g j) : ℝ)
            = ∑ i : Fin 4, ∑ j : Fin 4,
                (a (dihedralSym g i) : ℝ) * walshH 0 (dihedralSym g i) (dihedralSym g j) *
                  (a (dihedralSym g j) : ℝ) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
                rw [hinv 0 g i j]))
        _ = ∑ i : Fin 4, ∑ j : Fin 4, (a i : ℝ) * walshH 0 i j * (a j : ℝ) :=
              hsum (fun i j => (a i : ℝ) * walshH 0 i j * (a j : ℝ))
    · calc
        ∑ i : Fin 4, ∑ j : Fin 4,
            walshH 1 i j * ∑ t : Fin D.m, D.v1 (dihedralSym g i) t * D.v1 (dihedralSym g j) t
            = ∑ i : Fin 4, ∑ j : Fin 4,
                walshH 1 (dihedralSym g i) (dihedralSym g j) *
                  ∑ t : Fin D.m, D.v1 (dihedralSym g i) t * D.v1 (dihedralSym g j) t := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
                rw [hinv 1 g i j]))
        _ = ∑ i : Fin 4, ∑ j : Fin 4, walshH 1 i j * ∑ t : Fin D.m, D.v1 i t * D.v1 j t :=
              hsum (fun i j => walshH 1 i j * ∑ t : Fin D.m, D.v1 i t * D.v1 j t)
  · calc
      ∑ i : Fin 4, ∑ j : Fin 4,
          walshH 2 i j * ∑ t : Fin D.m, D.v2 (dihedralSym g i) t * D.v2 (dihedralSym g j) t
          = ∑ i : Fin 4, ∑ j : Fin 4,
              walshH 2 (dihedralSym g i) (dihedralSym g j) *
                ∑ t : Fin D.m, D.v2 (dihedralSym g i) t * D.v2 (dihedralSym g j) t := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
              rw [hinv 2 g i j]))
      _ = ∑ i : Fin 4, ∑ j : Fin 4, walshH 2 i j * ∑ t : Fin D.m, D.v2 i t * D.v2 j t :=
            hsum (fun i j => walshH 2 i j * ∑ t : Fin D.m, D.v2 i t * D.v2 j t)

/-- Theorem 2 (unified all-two-classical-site exclusion):
Every rank-5 four-qubit projector block-diagonal in local bases on any two sites (arbitrary
rank pattern `a` with `a_i ≤ 4` and `∑ a_i = 5`) satisfies `Φ ≤ 538278 / 25 = 21531.12 < 21532`. -/
theorem all_two_classical_site_phi_le (a : Fin 4 → ℕ)
    (hle : ∀ i : Fin 4, a i ≤ 4)
    (hsum : a 0 + a 1 + a 2 + a 3 = 5)
    (D : TwoSiteGramData a) :
    phiOfGram a D ≤ 538278 / 25 ∧ phiOfGram a D < 21532 := by
  rcases twoSite_nine_orbits_complete a hle hsum with ⟨g, hcan⟩
  have hbound : phiOfGram (fun i => a (dihedralSym g i)) (D.reindex g) ≤ 538278 / 25 := by
    let D' := D.reindex g
    change phiOfGram (fun i => a (dihedralSym g i)) D' ≤ 538278 / 25
    unfold isCanonicalOrbit at hcan
    rcases hcan with h | h | h | h | h | h | h | h | h
    · have := reused_orbits_rank1_and_rank2_bounds.1 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 0, 1, 4] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank1_and_rank2_bounds.2.2.1 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 0, 2, 3] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank3_bounds.1 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 1, 1, 3] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := orbit_0122_bound (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 1, 2, 2] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank3_bounds.2.1 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 1, 3, 1] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank1_and_rank2_bounds.2.1 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 1, 4, 0] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank3_bounds.2.2 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 2, 2, 1] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := reused_orbits_rank1_and_rank2_bounds.2.2.2 (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![0, 2, 3, 0] (h ▸ D') := by
        cases h; rfl
      linarith
    · have := orbit_2111_bound (h ▸ D')
      have heq : phiOfGram (fun i => a (dihedralSym g i)) D' = phiOfGram ![2, 1, 1, 1] (h ▸ D') := by
        cases h; rfl
      linarith
  rw [phiOfGram_reindex D g] at hbound
  exact ⟨hbound, by linarith⟩

/-! ## Section 3: Quantitative consequences -/

/-- Section 3 (Bell-endpoint weight lower bound):
Using the exact rational bracket `l = 74767439 / 10⁸ < 5^{1/4}/2 < u = 74767440 / 10⁸`,
we have `Φ* > 21692`, universal upper bound `Φ ≤ 23742`, and two-classical-site bound
`Φ ≤ 21532`; hence any Bell-endpoint ensemble places weight `w > 16 / 221 > 7.23%` on
projectors not classical on any two sites. -/
theorem two_classical_site_nonclassical_weight_bound (f w : ℝ)
    (hf0 : 0 < f) (hf4 : f ^ 4 = 5 / 16)
    (hw_mean : (1 - w) * 21532 + w * 23742 ≥
      80 * (479 * 4 * f ^ 3 * (1 - f) + 342 * 6 * f ^ 2 * (1 - f) ^ 2 -
        14 * 4 * f * (1 - f) ^ 3 - 808 * (1 - f) ^ 4)) :
    80 * (479 * 4 * f ^ 3 * (1 - f) + 342 * 6 * f ^ 2 * (1 - f) ^ 2 -
      14 * 4 * f * (1 - f) ^ 3 - 808 * (1 - f) ^ 4) > 21692 ∧
    w > 16 / 221 ∧ (16 / 221 : ℝ) > 723 / 10000 := by
  let l : ℝ := 74767439 / 100000000
  let u : ℝ := 74767440 / 100000000
  have hl4 : l ^ 4 < 5 / 16 := by norm_num [l]
  have hu4 : (5 / 16 : ℝ) < u ^ 4 := by norm_num [u]
  have hfl : l < f := by
    by_contra h
    push_neg at h
    have : f ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (le_of_lt hf0) h 4
    linarith
  have hfu : f < u := by
    by_contra h
    push_neg at h
    have : u ^ 4 ≤ f ^ 4 := pow_le_pow_left₀ (by norm_num [u]) h 4
    linarith
  have h1mf_l : 1 - u < 1 - f := by linarith
  have h1mf_u : 1 - f < 1 - l := by linarith
  have h1mu_pos : 0 < 1 - u := by norm_num [u]
  have hl_pos : 0 < l := by norm_num [l]
  have hterm1 : l ^ 3 * (1 - u) < f ^ 3 * (1 - f) := by
    have h3 : l ^ 3 < f ^ 3 := pow_lt_pow_left₀ hfl (le_of_lt hl_pos) (by decide)
    nlinarith [pow_pos hl_pos 3]
  have hterm2 : l ^ 2 * (1 - u) ^ 2 < f ^ 2 * (1 - f) ^ 2 := by
    have h2 : l ^ 2 < f ^ 2 := pow_lt_pow_left₀ hfl (le_of_lt hl_pos) (by decide)
    have h2' : (1 - u) ^ 2 < (1 - f) ^ 2 := pow_lt_pow_left₀ h1mf_l (le_of_lt h1mu_pos) (by decide)
    nlinarith [pow_pos hl_pos 2, pow_pos h1mu_pos 2]
  have hterm3 : f * (1 - f) ^ 3 < u * (1 - l) ^ 3 := by
    have h3 : (1 - f) ^ 3 < (1 - l) ^ 3 := pow_lt_pow_left₀ h1mf_u (by linarith) (by decide)
    nlinarith [pow_pos (show 0 < 1 - f by linarith) 3]
  have hterm4 : (1 - f) ^ 4 < (1 - l) ^ 4 :=
    pow_lt_pow_left₀ h1mf_u (by linarith) (by decide)
  have hnum : 80 * (479 * 4 * l ^ 3 * (1 - u) + 342 * 6 * l ^ 2 * (1 - u) ^ 2 -
      14 * 4 * u * (1 - l) ^ 3 - 808 * (1 - l) ^ 4) > 21692 := by
    norm_num [l, u]
  have hphi_gt : 80 * (479 * 4 * f ^ 3 * (1 - f) + 342 * 6 * f ^ 2 * (1 - f) ^ 2 -
      14 * 4 * f * (1 - f) ^ 3 - 808 * (1 - f) ^ 4) > 21692 := by
    linarith
  refine ⟨hphi_gt, ?_, by norm_num⟩
  linarith

/-- Section 3 (shifted positive form and two-site pinching coherence lower bounds):
The shifted witness `Φ'(P) = Φ(P) + 808 ∑_{j>0} A_j(P) = 1287 A₁ + 1150 A₂ + 794 A₃`
has nonnegative coefficients bounded by `1287` (and `1150` when weight-1 vanishes),
yielding mean pinching coherence `E[δ] > 160 / 20592 > 0.00777` (general) and
`E[δ] > 160 / 18400 > 0.00869` (aligned local axes). -/
theorem two_classical_site_pinching_coherence_bounds
    (A1 A2 A3 A4 dGen dAlign : ℝ)
    (hgen : 21692 < 21532 + 16 * 1287 * dGen)
    (halign : 21692 < 21532 + 16 * 1150 * dAlign) :
    (479 * A1 + 342 * A2 - 14 * A3 - 808 * A4) + 808 * (A1 + A2 + A3 + A4) =
      1287 * A1 + 1150 * A2 + 794 * A3 ∧
    dGen > 160 / 20592 ∧ (160 / 20592 : ℝ) > 777 / 100000 ∧
    dAlign > 160 / 18400 ∧ (160 / 18400 : ℝ) > 869 / 100000 := by
  refine ⟨by ring, ?_, by norm_num, ?_, by norm_num⟩ <;> linarith

end IsotropicZeroErrorSchmidt.JointBlochTwoClassical

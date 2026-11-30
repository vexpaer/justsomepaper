/-
  F19/LacunaryMultiLevel.lean (v1.2.2)
  ==============================================================================
  STATUS LABEL: Lean 4 Formalization Draft — M1 Partial, 3 sorry, Uncompiled

  Target: Theorem 3.3 of f19_lacunary_multilevel_v1.2.2.tex (finite support
  S ⊆ ℕ_{≥ 8} with explicit overlap-sum hypothesis `h_lac` and arbitrary Weyl
  displacement α ∈ ℂ), NOW ALIGNED 1-to-1 WITH THE QUANTITATIVE GAP `1520/1521`
  (addressing P2 from the 2026-11-30 review).

  HONEST STATUS & M1 ROADMAP PROGRESS:
  - NOT Lean-verified: `lake build` and `#print axioms` have NOT been run
    (sandbox `leantar` extraction of ~9,000 Mathlib `.ltar` files hit
    `Os { code: 5, message: "I/O error" }` on container overlayfs).
  - Completed proof bodies (0 sorry):
      * `cross_second_moment_algebraic_bound`
      * `min_le_sqrt_mul`
      * `lacunary_constants_comparison_quantitative` (exact `1520/1521` comparison!)
      * `norm_sum_ge_sum_norm_sub_two_min` (M1 Step 1)
  - Remaining 3 sorrys (M1 Steps 2–5):
      1. `crossWignerL1_lt_sqrt_two_mul_B` (Steps 2–3)
      2. `wignerW_displaced_finiteFockSuperposition_integrable` (Step 4)
      3. `operator_displaced_lacunary_multilevel_gap_f19` (Step 5, quantitative `1520/1521`)
  - Scope strictly limited to M1. Does NOT formalize geometric lacunarity
    corollaries (Lemma 2.6), countable support (Theorem 3.6), Fejér summability
    (Lemma 3.5), or low-level 1 ≤ n ≤ 7 certificates (M2).
-/

import Mathlib
import F19.DiagonalCertificate
import F19.TwoLevelHighOrder
import F19.FockBargmann
import F19.WeylDisplacement
import F19.OperatorWigner
import F19.OperatorTwoLevel

noncomputable section

open MeasureTheory Real Complex Filter Topology Finset

namespace F19

/-! ### Step 1: Elementary Algebraic, Quantitative-Gap & Finite Pairwise-Sum Lemmas (0 sorry) -/

/-- Exact algebraic bound `2*m*n + m + n + 1 ≤ 4*m*n` for all `1 ≤ m < n`. -/
lemma cross_second_moment_algebraic_bound {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    2 * m * n + m + n + 1 ≤ 4 * m * n := by
  have hn : 2 ≤ n := by omega
  nlinarith

/-- Elementary `min a b ≤ √(a * b)` for nonnegative reals. -/
lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  rw [Real.le_sqrt (le_min ha hb) (mul_nonneg ha hb)]
  rcases le_total a b with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Quantitative gap comparison (aligned with Theorem 3.3 / Corollary 3.4):
    for `δ ≤ 1/40`, both diagonal coefficient `19/20` and cross coefficient `4*√2/π`
    are bounded by `(1520/1521) * (1 - δ)^2` and `(1520/1521) * (2 * (1 - δ)^2)`. -/
lemma lacunary_constants_comparison_quantitative {δ : ℝ} (hδ : δ ≤ 1 / 40) :
    (19 : ℝ) / 20 ≤ (1520 / 1521 : ℝ) * (1 - δ) ^ 2 ∧
    4 * Real.sqrt 2 / Real.pi ≤ (1520 / 1521 : ℝ) * (2 * (1 - δ) ^ 2) := by
  have h1 : (39 : ℝ) / 40 ≤ 1 - δ := by linarith
  have hsq : ((39 : ℝ) / 40) ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith
  constructor
  · linarith
  · have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq2 : Real.sqrt 2 < 1.415 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv : 4 * Real.sqrt 2 / Real.pi < 4 * 1.415 / 3.14 := by
      have hnum : 4 * Real.sqrt 2 < 4 * 1.415 := by linarith
      have hpos : (0 : ℝ) < 3.14 := by norm_num
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      calc 4 * Real.sqrt 2 / Real.pi
          < 4 * 1.415 / Real.pi := div_lt_div_of_pos_right hnum hpi_pos
        _ < 4 * 1.415 / 3.14 := div_lt_div_of_pos_left (by norm_num) hpos hpi
    norm_num at hsq hdiv ⊢
    linarith

/-- **M1 Step 1 (0 sorry):** Pointwise reverse-triangle inequality for finite complex sums:
    `∑ n ∈ s, ‖v n‖ - 2 * ∑ m ∈ s, ∑ k ∈ s.filter (m < ·), min ‖v m‖ ‖v k‖ ≤ ‖∑ n ∈ s, v n‖`. -/
lemma norm_sum_ge_sum_norm_sub_two_min (s : Finset ℕ) (v : ℕ → ℂ) :
    (∑ n ∈ s, ‖v n‖) -
      2 * ∑ m ∈ s, ∑ k ∈ s.filter (fun k => m < k), min ‖v m‖ ‖v k‖
    ≤ ‖∑ n ∈ s, v n‖ := by
  by_cases hs : s.Nonempty
  · obtain ⟨nStar, hnStar_mem, hnStar_max⟩ := s.exists_max_image (fun n => ‖v n‖) hs
    have h_rev : ‖v nStar‖ - ∑ n ∈ s.erase nStar, ‖v n‖ ≤ ‖∑ n ∈ s, v n‖ := by
      have hsplit : ∑ n ∈ s, v n = v nStar + ∑ n ∈ s.erase nStar, v n :=
        (Finset.add_sum_erase s v hnStar_mem).symm
      rw [hsplit]
      have h1 := norm_sub_norm_le (v nStar) (-(∑ n ∈ s.erase nStar, v n))
      rw [sub_neg_eq_add, norm_neg] at h1
      have h2 : ‖∑ n ∈ s.erase nStar, v n‖ ≤ ∑ n ∈ s.erase nStar, ‖v n‖ :=
        norm_sum_le _ _
      linarith
    have h_id : ‖v nStar‖ - ∑ n ∈ s.erase nStar, ‖v n‖ =
        (∑ n ∈ s, ‖v n‖) - 2 * ∑ n ∈ s.erase nStar, ‖v n‖ := by
      have hsum : ∑ n ∈ s, ‖v n‖ = ‖v nStar‖ + ∑ n ∈ s.erase nStar, ‖v n‖ :=
        (Finset.add_sum_erase s (fun n => ‖v n‖) hnStar_mem).symm
      linarith
    have h_pair : ∑ n ∈ s.erase nStar, ‖v n‖ ≤
        ∑ m ∈ s, ∑ k ∈ s.filter (fun k => m < k), min ‖v m‖ ‖v k‖ := by
      let f : ℕ → ℝ := fun m => ∑ k ∈ s.filter (fun k => m < k), min ‖v m‖ ‖v k‖
      have hf_nonneg : ∀ m, 0 ≤ f m := fun m =>
        Finset.sum_nonneg (fun k _ => le_min (norm_nonneg _) (norm_nonneg _))
      let s_lt := s.filter (fun n => n < nStar)
      let s_gt := s.filter (fun n => nStar < n)
      have h_union : s.erase nStar = s_lt ∪ s_gt := by
        ext n
        simp only [s_lt, s_gt, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hmem⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hmem, hlt⟩
          · exact Or.inr ⟨hmem, hgt⟩
        · rintro (⟨hmem, hlt⟩ | ⟨hmem, hgt⟩)
          · exact ⟨ne_of_lt hlt, hmem⟩
          · exact ⟨ne_of_gt hgt, hmem⟩
      have h_disj : Disjoint s_lt s_gt := by
        refine Finset.disjoint_filter.mpr (fun _ _ h1 h2 => ?_)
        omega
      have h_lhs : ∑ n ∈ s.erase nStar, ‖v n‖ =
          (∑ n ∈ s_lt, ‖v n‖) + (∑ n ∈ s_gt, ‖v n‖) := by
        rw [h_union, Finset.sum_union h_disj]
      have h_rhs : ∑ m ∈ s, f m = f nStar + ∑ m ∈ s.erase nStar, f m :=
        (Finset.add_sum_erase s f hnStar_mem).symm
      have h_gt : ∑ n ∈ s_gt, ‖v n‖ ≤ f nStar := by
        refine le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))
        have hk_mem : k ∈ s := (Finset.mem_filter.mp hk).1
        exact (min_eq_right (hnStar_max k hk_mem)).symm
      have h_lt_sub : s_lt ⊆ s.erase nStar := by
        intro m hm
        rw [Finset.mem_erase]
        exact ⟨ne_of_lt (Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hm).1⟩
      have h_lt : ∑ m ∈ s_lt, ‖v m‖ ≤ ∑ m ∈ s.erase nStar, f m := by
        calc ∑ m ∈ s_lt, ‖v m‖
            ≤ ∑ m ∈ s_lt, f m := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hm_mem : m ∈ s := (Finset.mem_filter.mp hm).1
              have hm_lt : m < nStar := (Finset.mem_filter.mp hm).2
              have h_in : nStar ∈ s.filter (fun k => m < k) :=
                Finset.mem_filter.mpr ⟨hnStar_mem, hm_lt⟩
              have h_le : min ‖v m‖ ‖v nStar‖ ≤ f m :=
                Finset.single_le_sum (fun k _ => le_min (norm_nonneg _) (norm_nonneg _)) h_in
              rwa [min_eq_left (hnStar_max m hm_mem)] at h_le
          _ ≤ ∑ m ∈ s.erase nStar, f m :=
              Finset.sum_le_sum_of_subset_of_nonneg h_lt_sub (fun m _ _ => hf_nonneg m)
      linarith
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-! ### Definitions for M1 Steps 2–5 -/

/-- Radial Bargmann geometric-mean overlap ratio `ρ(m, n)`. -/
def gammaOverlapRho (m n : ℕ) : ℝ :=
  Real.Gamma (((m + n : ℝ) / 4) + 1) /
    Real.sqrt (Real.Gamma ((m : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1))

/-- Generalized Laguerre polynomial `L_m^(α)(v)` for `m, α : ℕ`. -/
def genLaguerre (m α : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ j) * (Nat.choose (m + α) (m - j) : ℝ) * (v ^ j) / (Nat.factorial j : ℝ)

/-- Radial off-diagonal Wigner profile `g_{m,n}(u)` for `m ≤ n`. -/
def crossWignerRadial (m n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) * Real.sqrt ((Nat.factorial m : ℝ) / (Nat.factorial n : ℝ)) *
    ((2 * u) ^ (((n - m : ℕ) : ℝ) / 2)) * genLaguerre m (n - m) (2 * u)

/-- Radial off-diagonal Wigner L¹ integral `I_{m,n} = ∫_0^∞ |g_{m,n}(u)| du`. -/
def crossWignerL1 (m n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), |crossWignerRadial m n u|

/-- Finite Fock superposition vector `∑ n ∈ S, c n • |n⟩ ∈ ℓ²(ℕ, ℂ)`. -/
def finiteFockSuperposition (S : Finset ℕ) (c : ℕ → ℂ) : FockSpace :=
  ∑ n ∈ S, c n • fockState n

/-! ### Steps 2–5 (3 remaining sorrys, uncompiled) -/

/-- **M1 Step 3 (sorry 1/3):** Centered second-moment bound
    `I_{m,n} < √2 * √(B_n m * B_n n)` for all `0 ≤ m < n`. -/
theorem crossWignerL1_lt_sqrt_two_mul_B {m n : ℕ} (hmn : m < n) :
    crossWignerL1 m n <
      Real.sqrt 2 * Real.sqrt (B_n m * B_n n) := by
  sorry

/-- **M1 Step 4 (sorry 2/3):** Explicit Wigner integrability for any displaced finite
    Fock superposition (ensuring `wignerL1NormENNReal ψ = ENNReal.ofReal (wignerL1Norm ψ)`
    via `F19.wignerL1NormENNReal_eq_ofReal`). -/
theorem wignerW_displaced_finiteFockSuperposition_integrable
    (S : Finset ℕ) (c : ℕ → ℂ) (α : ℂ) :
    Integrable (wignerW (weylDisplacement α (finiteFockSuperposition S c))) volume := by
  sorry

/-- **M1 Step 5 (sorry 3/3):** Operator-Level Quantitative Gap F19 bound (exact match to
    Theorem 3.3 of `f19_lacunary_multilevel_v1.2.2.tex`: `‖W_ψ‖₁ ≤ (1520/1521) B(ψ) < B(ψ)`
    with explicit Wigner integrability) for Finite Lacunary Fock Superpositions on
    `S ⊆ ℕ_{≥ 8}` with Arbitrary Weyl Displacements. -/
theorem operator_displaced_lacunary_multilevel_gap_f19
    (S : Finset ℕ) (c : ℕ → ℂ) (α : ℂ)
    (hS_ge8 : ∀ n ∈ S, 8 ≤ n)
    (h_lac : ∀ m ∈ S, ∑ n ∈ S.erase m, gammaOverlapRho m n ≤ 1 / 40)
    (h_nz : ∃ n ∈ S, c n ≠ 0) :
    let ψ := weylDisplacement α (finiteFockSuperposition S c)
    Integrable (wignerW ψ) volume ∧
      wignerL1Norm ψ ≤ (1520 / 1521 : ℝ) * husimiBound ψ ∧
      wignerL1Norm ψ < husimiBound ψ := by
  sorry

/-- Immediate strict constant-1 F19 corollary of `operator_displaced_lacunary_multilevel_gap_f19`. -/
theorem operator_displaced_lacunary_multilevel_sharp_f19
    (S : Finset ℕ) (c : ℕ → ℂ) (α : ℂ)
    (hS_ge8 : ∀ n ∈ S, 8 ≤ n)
    (h_lac : ∀ m ∈ S, ∑ n ∈ S.erase m, gammaOverlapRho m n ≤ 1 / 40)
    (h_nz : ∃ n ∈ S, c n ≠ 0) :
    let ψ := weylDisplacement α (finiteFockSuperposition S c)
    Integrable (wignerW ψ) volume ∧ wignerL1Norm ψ < husimiBound ψ := by
  have h := operator_displaced_lacunary_multilevel_gap_f19 S c α hS_ge8 h_lac h_nz
  exact ⟨h.1, h.2.2⟩

end F19

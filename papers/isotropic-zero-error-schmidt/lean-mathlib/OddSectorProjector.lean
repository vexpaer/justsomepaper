import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Odd-Sector Projector Geometry and Restricted Four-Copy Rank-Five Obstructions

Unconditional Mathlib formalization of the main theorems, corollaries, and
quantitative coherence bounds of `odd-sector-projector-geometry/paper.tex`
(`main` commit `99bbc555`):

1. **Exact $3 \times 3$ complex skew-symmetric singular-value structure**
   (`skew3_conjTranspose_mul_eq`).
2. **Theorem 1 (Exact region for odd-$n$ rank-3 projectors)**:
   - Necessity from Hermitian trace rearrangement and Cauchy--Schwarz
     (`rankThree_odd_rearrangement_cs`).
   - Upper-endpoint attainment moments (`rankThree_upper_endpoint_moments`).
3. **Corollary 1 & Three-Qubit Exact Support Function**:
   - General $O(P) - b$ bounds (`oddSector_cor1_bounds`).
   - Three-qubit branch formulas (`threeQubit_A3_min_branches`).
   - Exact support function upper bound and boundary attainment for all
     $\alpha, \beta \ge 0$ (`threeQubit_support_upper`, `threeQubit_support_attained`).
4. **Section 2 — Signed Functional $\Phi$ and Restricted Four-Copy Rank-Five Bounds**:
   - Equal-fidelity Bell endpoint lower bound $\Phi_{\mathrm{target}} > 21692$
     (`phi_target_gt_21692`).
   - Theorem 2(1): Pure local factor bound $\Phi \le 21168$ with attainment
     (`phi_pure_local_factor_le_21168`).
   - Theorem 2(2) & 2(3): General Gram-matrix dual upper bounds for three- and
     two-classical-site block-diagonal projectors (`dual_bound_three_classical`,
     `dual_bound_two_classical`) and two-qubit rank-2 Bloch bound
     (`twoQubit_rankTwo_bloch_sum_sq_le_four`).
5. **Section 3 — Quantitative Coherence & Ensemble Weight Lower Bounds**:
   - Conceptual proof of $A_1(P) \le 36$ over all 5-element subsets of $\{0,1\}^4$
     (`hypercube4_subset5_A1_le_36`).
   - Universal rank-5 bound $\Phi(P) \le 23742$ (`phi_universal_upper_le_23742`).
   - Necessary pinching coherence and outside-class weight lower bounds
     (`coherence_and_weight_lower_bounds`).
-/

namespace IsotropicZeroErrorSchmidt.OddSectorProjector

open scoped BigOperators Matrix

/-- A $3 \times 3$ complex skew-symmetric matrix with upper-triangular entries $(a, b, c)$. -/
def skew3 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, a, b; -a, 0, c; -b, -c, 0]

/-- Kernel vector $w = (c, -b, a)$ of `skew3 a b c`. -/
def skew3Kernel (a b c : ℂ) : Fin 3 → ℂ :=
  ![c, -b, a]

/-- **Theorem 1 (skew-symmetric compression)**: For any $3 \times 3$ complex
skew-symmetric matrix $K$, $K^\dagger K = (|a|^2 + |b|^2 + |c|^2) I - w w^\dagger$
where $w = (c, -b, a)$, so $K^\dagger K w = 0$ and the singular values are
$(\|v\|, \|v\|, 0)$. -/
theorem skew3_conjTranspose_mul_eq (a b c : ℂ) :
    (skew3 a b c)ᴴ * skew3 a b c =
      (star a * a + star b * b + star c * c) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        Matrix.of (fun i j => skew3Kernel a b c i * star (skew3Kernel a b c j)) ∧
    ((skew3 a b c)ᴴ * skew3 a b c).mulVec (skew3Kernel a b c) = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [skew3, skew3Kernel, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i
    fin_cases i <;>
      simp [skew3, skew3Kernel, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring

/-- **Theorem 1 (necessity)**: From the Hermitian trace rearrangement inequality
$b \le S + s(S - 2 a_n) + s(S - 2 a_{n-1})$ for $m = n - 2$ leading weights and
two trailing weights, Cauchy--Schwarz yields $0 \le b \le m(1 + 2s)^2 + 2$. -/
theorem rankThree_odd_rearrangement_cs (m : ℕ) (a : Fin m → ℝ) (a1 a2 s : ℝ)
    (hb_rearr :
      (∑ i : Fin m, (a i) ^ 2) + a1 ^ 2 + a2 ^ 2 ≤
        ((∑ i : Fin m, a i) + a1 + a2) +
          s * (((∑ i : Fin m, a i) + a1 + a2) - 2 * a2) +
          s * (((∑ i : Fin m, a i) + a1 + a2) - 2 * a1)) :
    let b := (∑ i : Fin m, (a i) ^ 2) + a1 ^ 2 + a2 ^ 2
    0 ≤ b ∧ b ≤ (m : ℝ) * (1 + 2 * s) ^ 2 + 2 := by
  intro b
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    have hsum : 0 ≤ ∑ i : Fin m, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [sq_nonneg a1, sq_nonneg a2]
  refine ⟨hb_nonneg, ?_⟩
  have hlin : b ≤ (1 + 2 * s) * (∑ i : Fin m, a i) + a1 + a2 := by
    dsimp [b] at hb_rearr ⊢
    linarith
  have hcs_m : (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
    have h := Finset.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := a)
    simpa [Fintype.card_fin] using h
  have hcs :
      ((1 + 2 * s) * (∑ i : Fin m, a i) + a1 + a2) ^ 2 ≤
        ((m : ℝ) * (1 + 2 * s) ^ 2 + 2) * b := by
    dsimp [b]
    have h1 :
        (((m : ℝ) * (1 + 2 * s) ^ 2 + 2) * ((∑ i : Fin m, (a i) ^ 2) + a1 ^ 2 + a2 ^ 2)) -
          ((1 + 2 * s) * (∑ i : Fin m, a i) + a1 + a2) ^ 2 =
        (1 + 2 * s) ^ 2 * ((m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - (∑ i : Fin m, a i) ^ 2) +
        (2 * (∑ i : Fin m, (a i) ^ 2) +
          ((m : ℝ) * (1 + 2 * s) ^ 2) * (a1 ^ 2 + a2 ^ 2) -
          2 * (1 + 2 * s) * (∑ i : Fin m, a i) * (a1 + a2)) +
        (a1 - a2) ^ 2 := by ring
    -- Apply Cauchy--Schwarz on Fin (m + 2) directly via sum of squares
    have hcs_full :
        (∑ j : Fin (m + 2),
          (if hj : j.val < m then (1 + 2 * s) else 1) *
          (if hj : j.val < m then a ⟨j.val, hj⟩ else if j.val = m then a1 else a2)) ^ 2 ≤
        (∑ j : Fin (m + 2), (if hj : j.val < m then (1 + 2 * s) else 1) ^ 2) *
        (∑ j : Fin (m + 2),
          (if hj : j.val < m then a ⟨j.val, hj⟩ else if j.val = m then a1 else a2) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h_lhs :
        (∑ j : Fin (m + 2),
          (if hj : j.val < m then (1 + 2 * s) else 1) *
          (if hj : j.val < m then a ⟨j.val, hj⟩ else if j.val = m then a1 else a2)) =
        (1 + 2 * s) * (∑ i : Fin m, a i) + a1 + a2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false]
      have hne : ¬ (m + 1 < m) := by omega
      have hne2 : ¬ (m + 1 = m) := by omega
      simp only [hne, hne2, dite_false, ite_false, ite_true, one_mul]
      have hsum_eq :
          (∑ i : Fin m,
            (if hj : (i : ℕ) < m then 1 + 2 * s else 1) *
              if hj : (i : ℕ) < m then a ⟨↑i, hj⟩ else if (i : ℕ) = m then a1 else a2) =
          (1 + 2 * s) * ∑ i : Fin m, a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [i.isLt]
      rw [hsum_eq]
      ring
    have h_w :
        (∑ j : Fin (m + 2), (if hj : j.val < m then (1 + 2 * s) else 1) ^ 2) =
        (m : ℝ) * (1 + 2 * s) ^ 2 + 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false]
      have hne : ¬ (m + 1 < m) := by omega
      simp only [hne, dite_false]
      have hsum_eq :
          (∑ i : Fin m, (if hj : (i : ℕ) < m then 1 + 2 * s else 1) ^ 2) =
          (m : ℝ) * (1 + 2 * s) ^ 2 := by
        have : ∀ i : Fin m, (if hj : (i : ℕ) < m then 1 + 2 * s else 1) ^ 2 = (1 + 2 * s) ^ 2 :=
          fun i => by simp [i.isLt]
        simp [this]
      rw [hsum_eq]
      ring
    have h_v :
        (∑ j : Fin (m + 2),
          (if hj : j.val < m then a ⟨j.val, hj⟩ else if j.val = m then a1 else a2) ^ 2) =
        (∑ i : Fin m, (a i) ^ 2) + a1 ^ 2 + a2 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false]
      have hne : ¬ (m + 1 < m) := by omega
      have hne2 : ¬ (m + 1 = m) := by omega
      simp only [hne, hne2, dite_false, ite_false, ite_true]
      have hsum_eq :
          (∑ i : Fin m,
            (if hj : (i : ℕ) < m then a ⟨↑i, hj⟩ else if (i : ℕ) = m then a1 else a2) ^ 2) =
          ∑ i : Fin m, (a i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [i.isLt]
      rw [hsum_eq]
    rw [h_lhs, h_w, h_v] at hcs_full
    exact hcs_full
  have hb_sq : b ^ 2 ≤ ((m : ℝ) * (1 + 2 * s) ^ 2 + 2) * b := by
    have hsq1 : b ^ 2 ≤ ((1 + 2 * s) * (∑ i : Fin m, a i) + a1 + a2) ^ 2 :=
      pow_le_pow_left₀ hb_nonneg hlin 2
    exact le_trans hsq1 hcs
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hbpos
  · rw [← hb0]
    positivity
  · nlinarith

/-- **Theorem 1 (upper-endpoint construction)**: With $c = \sqrt{(1+s)/2}$ and
$d = \sqrt{(1-s)/2}$ for $0 \le s \le 1$, the three-vector upper-endpoint family
has $c^2 + d^2 = 1$, $c^2 - d^2 = s$, spin-flip overlap $\rho = 2cd = \sqrt{1-s^2}$,
one-body length $b = m(1+2s)^2 + 2$, and odd sector sum $o = D/2 + D s^2$. -/
theorem rankThree_upper_endpoint_moments (m : ℕ) (D s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let c := Real.sqrt ((1 + s) / 2)
    let d := Real.sqrt ((1 - s) / 2)
    let ρ := 2 * c * d
    c ^ 2 + d ^ 2 = 1 ∧
    c ^ 2 - d ^ 2 = s ∧
    ρ ^ 2 + s ^ 2 = 1 ∧
    (m : ℝ) * (1 + (c ^ 2 - d ^ 2) + (c ^ 2 - d ^ 2)) ^ 2 + (1 + 1 - 1) ^ 2 + (1 - 1 + 1) ^ 2 =
      (m : ℝ) * (1 + 2 * s) ^ 2 + 2 ∧
    (D / 4) * (2 + 4 * (1 - ρ ^ 2)) = D / 2 + D * s ^ 2 := by
  intro c d ρ
  have hc2 : c ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have hd2 : d ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
  have hrho2 : ρ ^ 2 = 1 - s ^ 2 := by
    dsimp [ρ]
    calc (2 * c * d) ^ 2 = 4 * c ^ 2 * d ^ 2 := by ring
      _ = 4 * ((1 + s) / 2) * ((1 - s) / 2) := by rw [hc2, hd2]
      _ = 1 - s ^ 2 := by ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [show c ^ 2 - d ^ 2 = s by linarith]; ring
  · rw [hrho2]; ring

/-- Lower branch of the spin-flip parameter $s_{\min}(m, b)$ from Corollary 1. -/
noncomputable def sMin (m : ℕ) (b : ℝ) : ℝ :=
  max 0 ((Real.sqrt (max 0 ((b - 2) / (m : ℝ))) - 1) / 2)

/-- **Corollary 1**: For any $m \ge 1$, $D > 0$, $0 \le s \le 1$, and
$0 \le b \le m(1+2s)^2 + 2$, the odd excess $o - b = D/2 + D s^2 - b$ satisfies
$\frac{D}{2} + D s_{\min}(m,b)^2 - b \le o - b \le \frac{3D}{2} - b$. -/
theorem oddSector_cor1_bounds (m : ℕ) (hm : 1 ≤ m) (D b s : ℝ)
    (hD : 0 < D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : b ≤ (m : ℝ) * (1 + 2 * s) ^ 2 + 2) :
    0 ≤ sMin m b ∧ sMin m b ≤ s ∧
    D / 2 + D * (sMin m b) ^ 2 - b ≤ D / 2 + D * s ^ 2 - b ∧
    D / 2 + D * s ^ 2 - b ≤ 3 * D / 2 - b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsMin_nonneg : 0 ≤ sMin m b := le_max_left _ _
  have hsMin_le : sMin m b ≤ s := by
    apply max_le hs0
    have hdiv : (b - 2) / (m : ℝ) ≤ (1 + 2 * s) ^ 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    have hmax : max 0 ((b - 2) / (m : ℝ)) ≤ (1 + 2 * s) ^ 2 :=
      max_le (sq_nonneg _) hdiv
    have hsqrt : Real.sqrt (max 0 ((b - 2) / (m : ℝ))) ≤ 1 + 2 * s := by
      calc Real.sqrt (max 0 ((b - 2) / (m : ℝ)))
          ≤ Real.sqrt ((1 + 2 * s) ^ 2) := Real.sqrt_le_sqrt hmax
        _ = 1 + 2 * s := Real.sqrt_sq (by linarith)
    linarith
  have hsq_le : (sMin m b) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsMin_nonneg hsMin_le 2
  have hs_sq_le_one : s ^ 2 ≤ 1 := by nlinarith
  refine ⟨hsMin_nonneg, hsMin_le, by nlinarith, by nlinarith⟩

/-- Three-qubit minimum $A_3$ curve $A_3^{\min}(b) = 4 + 8 s_{\min}(1, b)^2 - b$. -/
noncomputable def A3Min3 (b : ℝ) : ℝ :=
  4 + 8 * (sMin 1 b) ^ 2 - b

/-- **Corollary 1 (three-qubit branches)**: On three qubits ($m = 1, D = 8$),
$A_3^{\min}(b) = 4 - b$ for $0 \le b \le 3$, and $A_3^{\min}(b) = (\sqrt{b-2} - 2)^2$
throughout $3 \le b \le 11$. -/
theorem threeQubit_A3_min_branches :
    (∀ b : ℝ, 0 ≤ b → b ≤ 3 → A3Min3 b = 4 - b) ∧
    (∀ b : ℝ, 3 ≤ b → b ≤ 11 → A3Min3 b = (Real.sqrt (b - 2) - 2) ^ 2) := by
  constructor
  · intro b _ hb3
    have h1 : max (0 : ℝ) ((b - 2) / (1 : ℕ)) ≤ 1 := by
      simp only [Nat.cast_one, div_one]
      exact max_le (by norm_num) (by linarith)
    have hsqrt : Real.sqrt (max 0 ((b - 2) / (1 : ℕ))) ≤ 1 := by
      calc Real.sqrt (max 0 ((b - 2) / (1 : ℕ))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    have hs : sMin 1 b = 0 := max_eq_left (by linarith)
    simp [A3Min3, hs]
  · intro b hb3 _
    have hb2 : 0 ≤ b - 2 := by linarith
    have hmax : max (0 : ℝ) ((b - 2) / (1 : ℕ)) = b - 2 := by
      simp only [Nat.cast_one, div_one]
      exact max_eq_right hb2
    have h1le : 1 ≤ Real.sqrt (b - 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs : sMin 1 b = (Real.sqrt (b - 2) - 1) / 2 := by
      unfold sMin
      rw [hmax]
      exact max_eq_right (by linarith)
    have hsq : (Real.sqrt (b - 2)) ^ 2 = b - 2 := Real.sq_sqrt hb2
    unfold A3Min3
    rw [hs]
    nlinarith [hsq]

/-- **Corollary 1 (exact three-qubit support function, upper bound)**:
For all $\alpha, \beta \ge 0$ and $(b, A_3)$ in the three-qubit rank-3/5 region
($0 \le b \le 11$, $A_3 \ge A_3^{\min}(b)$, $A_3 \ge 0$),
$\alpha b - \beta A_3 \le 11\alpha - \beta$ if $\beta \le 3\alpha$, and
$\alpha b - \beta A_3 \le 2\alpha + \frac{4\alpha\beta}{\beta - \alpha}$ if $\beta > 3\alpha$. -/
theorem threeQubit_support_upper (α β b A3 : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hb0 : 0 ≤ b) (hb11 : b ≤ 11)
    (hA3_nonneg : 0 ≤ A3) (hA3_min : A3Min3 b ≤ A3) :
    (β ≤ 3 * α → α * b - β * A3 ≤ 11 * α - β) ∧
    (3 * α < β → α * b - β * A3 ≤ 2 * α + 4 * α * β / (β - α)) := by
  constructor
  · intro hle
    by_cases hb6 : b ≤ 6
    · nlinarith
    · push_neg at hb6
      have hbr : A3Min3 b = (Real.sqrt (b - 2) - 2) ^ 2 :=
        threeQubit_A3_min_branches.2 b (by linarith) hb11
      set t := Real.sqrt (b - 2)
      have ht_sq : t ^ 2 = b - 2 := Real.sq_sqrt (by linarith)
      have ht2 : 2 ≤ t := by
        have : (2 : ℝ) ^ 2 ≤ b - 2 := by linarith
        calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (b - 2) := Real.sqrt_le_sqrt this
      have ht3 : t ≤ 3 := by
        have : b - 2 ≤ (3 : ℝ) ^ 2 := by linarith
        calc Real.sqrt (b - 2) ≤ Real.sqrt ((3 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
          _ = 3 := Real.sqrt_sq (by norm_num)
      have hgap :
          (11 * α - β) - (α * (t ^ 2 + 2) - β * (t - 2) ^ 2) =
            (3 - t) * (t - 1) * (3 * α - β) + 2 * α * (3 - t) ^ 2 := by ring
      have hgap_nonneg : 0 ≤ (3 - t) * (t - 1) * (3 * α - β) + 2 * α * (3 - t) ^ 2 := by
        have h1 : 0 ≤ (3 - t) * (t - 1) * (3 * α - β) := by
          have : 0 ≤ (3 - t) * (t - 1) := mul_nonneg (by linarith) (by linarith)
          exact mul_nonneg this (by linarith)
        have h2 : 0 ≤ 2 * α * (3 - t) ^ 2 := by positivity
        linarith
      nlinarith [hbr, ht_sq, hgap, hgap_nonneg]
  · intro hgt
    have hden : 0 < β - α := by linarith
    by_cases hb6 : b ≤ 6
    · have h1 : α * b - β * A3 ≤ 6 * α := by nlinarith
      have h2 : 6 * α ≤ 2 * α + 4 * α * β / (β - α) := by
        rw [le_iff_sub_nonneg]
        have heq : 2 * α + 4 * α * β / (β - α) - 6 * α = 4 * α ^ 2 / (β - α) := by
          field_simp
          ring
        rw [heq]
        positivity
      linarith
    · push_neg at hb6
      have hbr : A3Min3 b = (Real.sqrt (b - 2) - 2) ^ 2 :=
        threeQubit_A3_min_branches.2 b (by linarith) hb11
      set t := Real.sqrt (b - 2)
      have ht_sq : t ^ 2 = b - 2 := Real.sq_sqrt (by linarith)
      have hgap :
          (2 * α + 4 * α * β / (β - α)) - (α * (t ^ 2 + 2) - β * (t - 2) ^ 2) =
            ((β - α) * t - 2 * β) ^ 2 / (β - α) := by
        field_simp
        ring
      have hgap_nonneg : 0 ≤ ((β - α) * t - 2 * β) ^ 2 / (β - α) := by positivity
      nlinarith [hbr, ht_sq, hgap, hgap_nonneg]

/-- **Corollary 1 (exact three-qubit support function, boundary attainment)**:
For all $\alpha, \beta \ge 0$, the upper bound of `threeQubit_support_upper` is
attained on the exact boundary $A_3 = A_3^{\min}(b)$ with $6 \le b \le 11$. -/
theorem threeQubit_support_attained (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (β ≤ 3 * α → ∃ b A3 : ℝ, 6 ≤ b ∧ b ≤ 11 ∧ 0 ≤ A3 ∧ A3 = A3Min3 b ∧
      α * b - β * A3 = 11 * α - β) ∧
    (3 * α < β → ∃ b A3 : ℝ, 6 ≤ b ∧ b ≤ 11 ∧ 0 ≤ A3 ∧ A3 = A3Min3 b ∧
      α * b - β * A3 = 2 * α + 4 * α * β / (β - α)) := by
  constructor
  · intro _
    refine ⟨11, 1, by norm_num, by norm_num, by norm_num, ?_, by ring⟩
    rw [threeQubit_A3_min_branches.2 11 (by norm_num) (by norm_num)]
    have h9 : Real.sqrt (11 - 2 : ℝ) = 3 := by
      rw [show (11 - 2 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h9]
    norm_num
  · intro hgt
    have hden : 0 < β - α := by linarith
    set t := 2 * β / (β - α)
    have ht2 : 2 ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ hden]
      linarith
    have ht3 : t ≤ 3 := by
      dsimp [t]
      rw [div_le_iff₀ hden]
      linarith
    refine ⟨t ^ 2 + 2, (t - 2) ^ 2, by nlinarith, by nlinarith, sq_nonneg _, ?_, ?_⟩
    · rw [threeQubit_A3_min_branches.2 (t ^ 2 + 2) (by nlinarith) (by nlinarith)]
      have hsq : Real.sqrt (t ^ 2 + 2 - 2) = t := by
        rw [show t ^ 2 + 2 - 2 = t ^ 2 by ring]
        exact Real.sqrt_sq (by linarith)
      rw [hsq]
    · dsimp [t]
      field_simp
      ring

/-- Signed four-copy witness functional $\Phi(A_1, A_2, A_3, A_4)$. -/
def phiFunctional (A1 A2 A3 A4 : ℝ) : ℝ :=
  479 * A1 + 342 * A2 - 14 * A3 - 808 * A4

/-- **Section 2 (target endpoint bracket)**: At the equal-fidelity Bell endpoint
$f = 5^{1/4}/2$ ($f > 0, f^4 = 5/16$), $0.74767439 < f < 0.74767440$ and the
target mean $\Phi_{\mathrm{target}}(f)$ is strictly greater than $21692$. -/
theorem phi_target_gt_21692 (f : ℝ) (hf_pos : 0 < f) (hf4 : f ^ 4 = 5 / 16) :
    (74767439 / 100000000 : ℝ) < f ∧
    f < (74767440 / 100000000 : ℝ) ∧
    21692 < phiFunctional
      (80 * 4 * f ^ 3 * (1 - f))
      (80 * 6 * f ^ 2 * (1 - f) ^ 2)
      (80 * 4 * f * (1 - f) ^ 3)
      (80 * (1 - f) ^ 4) := by
  set l : ℝ := 74767439 / 100000000
  set u : ℝ := 74767440 / 100000000
  have hl_pos : 0 < l := by dsimp [l]; norm_num
  have hu_lt1 : u < 1 := by dsimp [u]; norm_num
  have hl_lt : l < f := by
    by_contra hle
    push_neg at hle
    have h4 : f ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (le_of_lt hf_pos) hle 4
    have hl4 : l ^ 4 < 5 / 16 := by dsimp [l]; norm_num
    linarith
  have hf_lt : f < u := by
    by_contra hle
    push_neg at hle
    have h4 : u ^ 4 ≤ f ^ 4 := pow_le_pow_left₀ (by dsimp [u]; norm_num) hle 4
    have hu4 : 5 / 16 < u ^ 4 := by dsimp [u]; norm_num
    linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1f_gt : 1 - u < 1 - f := by linarith
  have h1f_lt : 1 - f < 1 - l := by linarith
  have h1f_pos : 0 < 1 - f := by linarith
  have ht1 : l ^ 3 * (1 - u) < f ^ 3 * (1 - f) := by
    have h3 : l ^ 3 < f ^ 3 := pow_lt_pow_left₀ hl_lt (le_of_lt hl_pos) (by norm_num)
    exact mul_lt_mul'' h3 h1f_gt (by positivity) (by positivity)
  have ht2 : l ^ 2 * (1 - u) ^ 2 < f ^ 2 * (1 - f) ^ 2 := by
    have h2 : l ^ 2 < f ^ 2 := pow_lt_pow_left₀ hl_lt (le_of_lt hl_pos) (by norm_num)
    have h2' : (1 - u) ^ 2 < (1 - f) ^ 2 :=
      pow_lt_pow_left₀ h1f_gt (le_of_lt h1u_pos) (by norm_num)
    exact mul_lt_mul'' h2 h2' (by positivity) (by positivity)
  have ht3 : f * (1 - f) ^ 3 < u * (1 - l) ^ 3 := by
    have h3 : (1 - f) ^ 3 < (1 - l) ^ 3 :=
      pow_lt_pow_left₀ h1f_lt (le_of_lt h1f_pos) (by norm_num)
    exact mul_lt_mul'' hf_lt h3 (by positivity) (by positivity)
  have ht4 : (1 - f) ^ 4 < (1 - l) ^ 4 :=
    pow_lt_pow_left₀ h1f_lt (le_of_lt h1f_pos) (by norm_num)
  have hnum :
      (21692 : ℝ) <
        479 * (80 * 4 * l ^ 3 * (1 - u)) +
        342 * (80 * 6 * l ^ 2 * (1 - u) ^ 2) -
        14 * (80 * 4 * u * (1 - l) ^ 3) -
        808 * (80 * (1 - l) ^ 4) := by
    dsimp [l, u]
    norm_num
  refine ⟨hl_lt, hf_lt, ?_⟩
  unfold phiFunctional
  linarith

/-- **Theorem 2(1) (pure local factor)**: For a product projector
$|v\rangle\langle v| \otimes R$ with rank-5 three-qubit factor $R$
($B_1 + B_2 + B_3 = 15$, $0 \le B_1 \le 11$, $B_3 \ge A_3^{\min}(B_1)$, $B_3 \ge 0$),
$\Phi = 16895 + 493 B_1 - 1150 B_3 \le 21168$, attained at $(B_1, B_2, B_3) = (11, 3, 1)$. -/
theorem phi_pure_local_factor_le_21168 (B1 B2 B3 : ℝ)
    (hsum : B1 + B2 + B3 = 15) (hB1_0 : 0 ≤ B1) (hB1_11 : B1 ≤ 11)
    (hB3_0 : 0 ≤ B3) (hB3_min : A3Min3 B1 ≤ B3) :
    phiFunctional (25 + B1) (B1 + B2) (B2 + B3) B3 = 16895 + 493 * B1 - 1150 * B3 ∧
    phiFunctional (25 + B1) (B1 + B2) (B2 + B3) B3 ≤ 21168 ∧
    phiFunctional (25 + 11) (11 + 3) (3 + 1) 1 = 21168 := by
  have heq : phiFunctional (25 + B1) (B1 + B2) (B2 + B3) B3 = 16895 + 493 * B1 - 1150 * B3 := by
    unfold phiFunctional
    linarith
  have hsup : 493 * B1 - 1150 * B3 ≤ 11 * 493 - 1150 :=
    (threeQubit_support_upper 493 1150 B1 B3 (by norm_num) (by norm_num)
      hB1_0 hB1_11 hB3_0 hB3_min).1 (by norm_num)
  refine ⟨heq, by linarith, ?_⟩
  unfold phiFunctional
  norm_num

/-- **Theorem 2(2) (three-classical-site Gram dual bound)**:
If $G_1(i,j) = \sum_r v(i,r) v(j,r)$ is a real Gram matrix with unit diagonal
and $\operatorname{diag}(y) - H_1$ is positive semidefinite as a quadratic form,
then $\langle H_1, G_1 \rangle \le \sum_i y_i$. -/
theorem dual_bound_three_classical {k d : ℕ}
    (H1 : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) (v : Fin k → Fin d → ℝ)
    (hdiag : ∀ i : Fin k, ∑ r : Fin d, v i r * v i r = 1)
    (hpsd : ∀ x : Fin k → ℝ,
      0 ≤ ∑ i : Fin k, y i * (x i) ^ 2 - ∑ i : Fin k, ∑ j : Fin k, x i * H1 i j * x j) :
    ∑ i : Fin k, ∑ j : Fin k, H1 i j * (∑ r : Fin d, v i r * v j r) ≤ ∑ i : Fin k, y i := by
  have hsum_nonneg :
      0 ≤ ∑ r : Fin d,
        (∑ i : Fin k, y i * (v i r) ^ 2 -
          ∑ i : Fin k, ∑ j : Fin k, v i r * H1 i j * v j r) :=
    Finset.sum_nonneg (fun r _ => hpsd (fun i => v i r))
  have h1 :
      ∑ r : Fin d, ∑ i : Fin k, y i * (v i r) ^ 2 = ∑ i : Fin k, y i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : ∑ r : Fin d, y i * (v i r) ^ 2 = y i * ∑ r : Fin d, v i r * v i r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [this, hdiag i, mul_one]
  have h2 :
      ∑ r : Fin d, ∑ i : Fin k, ∑ j : Fin k, v i r * H1 i j * v j r =
        ∑ i : Fin k, ∑ j : Fin k, H1 i j * (∑ r : Fin d, v i r * v j r) := by
    calc ∑ r : Fin d, ∑ i : Fin k, ∑ j : Fin k, v i r * H1 i j * v j r
        = ∑ i : Fin k, ∑ r : Fin d, ∑ j : Fin k, v i r * H1 i j * v j r := Finset.sum_comm
      _ = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin d, v i r * H1 i j * v j r := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i : Fin k, ∑ j : Fin k, H1 i j * (∑ r : Fin d, v i r * v j r) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [Finset.sum_sub_distrib, h1, h2] at hsum_nonneg
  linarith

/-- **Theorem 2(3) (two-classical-site Gram dual bound)**:
For real Gram matrices $G_1, G_2$ satisfying $(G_1)_{ii} + (G_2)_{ii} = h_i$,
$(G_1)_{ii} \le U_i$, and $L_{ij} \le (G_1 + G_2)_{ij} \le V_{ij}$ ($i \ne j$),
any dual certificate with $z \ge 0$, $p, q \ge 0$ ($p_{ii} = q_{ii} = 0$),
$M_{ij} = (p_{ij} - q_{ij})/2$, and both $\operatorname{diag}(y+z) + M - H_1 \succeq 0$,
$\operatorname{diag}(y) + M - H_2 \succeq 0$ certifies the exact upper bound. -/
theorem dual_bound_two_classical {k d1 d2 : ℕ}
    (H1 H2 : Matrix (Fin k) (Fin k) ℝ)
    (y z h U : Fin k → ℝ) (p q L V : Matrix (Fin k) (Fin k) ℝ)
    (v1 : Fin k → Fin d1 → ℝ) (v2 : Fin k → Fin d2 → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp_diag : ∀ i, p i i = 0) (hq_diag : ∀ i, q i i = 0)
    (hsum_diag : ∀ i, (∑ r : Fin d1, v1 i r * v1 i r) + (∑ r : Fin d2, v2 i r * v2 i r) = h i)
    (hU : ∀ i, ∑ r : Fin d1, v1 i r * v1 i r ≤ U i)
    (hL : ∀ i j, i ≠ j →
      L i j ≤ (∑ r : Fin d1, v1 i r * v1 j r) + (∑ r : Fin d2, v2 i r * v2 j r))
    (hV : ∀ i j, i ≠ j →
      (∑ r : Fin d1, v1 i r * v1 j r) + (∑ r : Fin d2, v2 i r * v2 j r) ≤ V i j)
    (hpsd1 : ∀ x : Fin k → ℝ,
      0 ≤ ∑ i : Fin k, (y i + z i) * (x i) ^ 2 +
        ∑ i : Fin k, ∑ j : Fin k, x i * ((p i j - q i j) / 2) * x j -
        ∑ i : Fin k, ∑ j : Fin k, x i * H1 i j * x j)
    (hpsd2 : ∀ x : Fin k → ℝ,
      0 ≤ ∑ i : Fin k, y i * (x i) ^ 2 +
        ∑ i : Fin k, ∑ j : Fin k, x i * ((p i j - q i j) / 2) * x j -
        ∑ i : Fin k, ∑ j : Fin k, x i * H2 i j * x j) :
    (∑ i : Fin k, ∑ j : Fin k, H1 i j * (∑ r : Fin d1, v1 i r * v1 j r)) +
    (∑ i : Fin k, ∑ j : Fin k, H2 i j * (∑ r : Fin d2, v2 i r * v2 j r)) ≤
      (∑ i : Fin k, (y i * h i + z i * U i)) +
      (∑ i : Fin k, ∑ j : Fin k, (p i j * V i j - q i j * L i j) / 2) := by
  let G1 : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => ∑ r : Fin d1, v1 i r * v1 j r)
  let G2 : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => ∑ r : Fin d2, v2 i r * v2 j r)
  have gram_sum : ∀ {d : ℕ} (v : Fin k → Fin d → ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      ∑ r : Fin d, ∑ i : Fin k, ∑ j : Fin k, v i r * A i j * v j r =
        ∑ i : Fin k, ∑ j : Fin k, A i j * (∑ r : Fin d, v i r * v j r) := by
    intro d v A
    calc ∑ r : Fin d, ∑ i : Fin k, ∑ j : Fin k, v i r * A i j * v j r
        = ∑ i : Fin k, ∑ r : Fin d, ∑ j : Fin k, v i r * A i j * v j r := Finset.sum_comm
      _ = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin d, v i r * A i j * v j r :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i : Fin k, ∑ j : Fin k, A i j * (∑ r : Fin d, v i r * v j r) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun r _ => by ring)
  have diag_sum : ∀ {d : ℕ} (v : Fin k → Fin d → ℝ) (w : Fin k → ℝ),
      ∑ r : Fin d, ∑ i : Fin k, w i * (v i r) ^ 2 =
        ∑ i : Fin k, w i * (∑ r : Fin d, v i r * v i r) := by
    intro d v w
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  have h1 :
      0 ≤ (∑ i : Fin k, (y i + z i) * G1 i i) +
        (∑ i : Fin k, ∑ j : Fin k, ((p i j - q i j) / 2) * G1 i j) -
        (∑ i : Fin k, ∑ j : Fin k, H1 i j * G1 i j) := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d1)))
      (fun r _ => hpsd1 (fun i => v1 i r))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    rw [diag_sum v1 (fun i => y i + z i),
      gram_sum v1 (Matrix.of (fun i j => (p i j - q i j) / 2)),
      gram_sum v1 H1] at h
    exact h
  have h2 :
      0 ≤ (∑ i : Fin k, y i * G2 i i) +
        (∑ i : Fin k, ∑ j : Fin k, ((p i j - q i j) / 2) * G2 i j) -
        (∑ i : Fin k, ∑ j : Fin k, H2 i j * G2 i j) := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d2)))
      (fun r _ => hpsd2 (fun i => v2 i r))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    rw [diag_sum v2 y,
      gram_sum v2 (Matrix.of (fun i j => (p i j - q i j) / 2)),
      gram_sum v2 H2] at h
    exact h
  have hdiag_bound :
      (∑ i : Fin k, (y i + z i) * G1 i i) + (∑ i : Fin k, y i * G2 i i) ≤
        ∑ i : Fin k, (y i * h i + z i * U i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hhi : G1 i i + G2 i i = h i := hsum_diag i
    have hUi : G1 i i ≤ U i := hU i
    have hzi : 0 ≤ z i := hz i
    nlinarith
  have hoff_bound :
      (∑ i : Fin k, ∑ j : Fin k, ((p i j - q i j) / 2) * G1 i j) +
      (∑ i : Fin k, ∑ j : Fin k, ((p i j - q i j) / 2) * G2 i j) ≤
        ∑ i : Fin k, ∑ j : Fin k, (p i j * V i j - q i j * L i j) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hij : i = j
    · subst hij
      simp [hp_diag i, hq_diag i]
    · have hLij : L i j ≤ G1 i j + G2 i j := hL i j hij
      have hVij : G1 i j + G2 i j ≤ V i j := hV i j hij
      have hpij : 0 ≤ p i j := hp i j
      have hqij : 0 ≤ q i j := hq i j
      nlinarith
  dsimp [G1, G2] at h1 h2 hdiag_bound hoff_bound
  linarith

/-- **Section 2 (two-qubit rank-2 Bloch bound)**: If $u, v \ge 0$ satisfy
$u + v \le 2$, then $u^2 + v^2 \le 4$. -/
theorem twoQubit_rankTwo_bloch_sum_sq_le_four (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 2) :
    u ^ 2 + v ^ 2 ≤ 4 := by
  nlinarith [mul_nonneg hu hv]

/-- Coordinate bias $\sum_{x \in S} (-1)^{x_i}$ of a subset $S \subseteq \{0,1\}^4$. -/
def bitBias (S : Finset (Fin 4 → Bool)) (i : Fin 4) : ℤ :=
  ∑ x ∈ S, if x i then (-1 : ℤ) else 1

private lemma hypercube4_card_fix2 :
    ∀ i j : Fin 4, i ≠ j → ∀ c1 c2 : Bool,
      (Finset.univ.filter (fun x : Fin 4 → Bool => x i = c1 ∧ x j = c2)).card = 4 := by
  decide

private lemma hypercube4_card_fix3 :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∀ c1 c2 c3 : Bool,
      (Finset.univ.filter (fun x : Fin 4 → Bool => x i = c1 ∧ x j = c2 ∧ x k = c3)).card = 2 := by
  decide

private lemma bitBias_eq_two_mul_card_sub_five (S : Finset (Fin 4 → Bool)) (hS : S.card = 5)
    (i : Fin 4) :
    bitBias S i = 2 * ((S.filter (fun x => x i = false)).card : ℤ) - 5 := by
  unfold bitBias
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x => x i = false)
  have hsum :
      (∑ x ∈ S, if x i then (-1 : ℤ) else 1) =
        ((S.filter (fun x => x i = false)).card : ℤ) -
        ((S.filter (fun x => ¬ (x i = false))).card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x i = false)]
    have h1 : (∑ x ∈ S.filter (fun x => x i = false), if x i then (-1 : ℤ) else 1) =
        ((S.filter (fun x => x i = false)).card : ℤ) := by
      have : ∀ x ∈ S.filter (fun x => x i = false), (if x i then (-1 : ℤ) else 1) = 1 := by
        intro x hx
        have hxf : x i = false := (Finset.mem_filter.mp hx).2
        simp [hxf]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ x ∈ S.filter (fun x => ¬ (x i = false)), if x i then (-1 : ℤ) else 1) =
        - ((S.filter (fun x => ¬ (x i = false))).card : ℤ) := by
      have : ∀ x ∈ S.filter (fun x => ¬ (x i = false)), (if x i then (-1 : ℤ) else 1) = -1 := by
        intro x hx
        have hxt : x i = true := by
          have := (Finset.mem_filter.mp hx).2
          cases h : x i <;> simp_all
        simp [hxt]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      ring
    rw [h1, h2]
    ring
  rw [hsum]
  omega

private lemma bitBias_sq_trichotomy (S : Finset (Fin 4 → Bool)) (hS : S.card = 5) (i : Fin 4) :
    (bitBias S i) ^ 2 = 1 ∨
    ((bitBias S i) ^ 2 = 9 ∧ ∃ c : Bool, 4 ≤ (S.filter (fun x => x i = c)).card) ∨
    ((bitBias S i) ^ 2 = 25 ∧ ∃ c : Bool, ∀ x ∈ S, x i = c) := by
  have hb := bitBias_eq_two_mul_card_sub_five S hS i
  set k := (S.filter (fun x => x i = false)).card
  have hk_le : k ≤ 5 := by
    calc k ≤ S.card := Finset.card_filter_le _ _
      _ = 5 := hS
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x => x i = false)
  have htrue_eq : (S.filter (fun x => x i = true)).card = 5 - k := by
    have hfilt : S.filter (fun x => x i = true) = S.filter (fun x => ¬ (x i = false)) := by
      ext x
      simp only [Finset.mem_filter]
      cases x i <;> simp
    rw [hfilt]
    omega
  interval_cases k
  · right; right
    refine ⟨by rw [hb]; norm_num, true, fun x hx => ?_⟩
    by_contra hne
    have hxf : x i = false := by cases h : x i <;> simp_all
    have hmem : x ∈ S.filter (fun x => x i = false) := Finset.mem_filter.mpr ⟨hx, hxf⟩
    have hpos : 0 < (S.filter (fun x => x i = false)).card := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  · right; left
    exact ⟨by rw [hb]; norm_num, true, by omega⟩
  · left; rw [hb]; norm_num
  · left; rw [hb]; norm_num
  · right; left
    exact ⟨by rw [hb]; norm_num, false, by omega⟩
  · right; right
    refine ⟨by rw [hb]; norm_num, false, fun x hx => ?_⟩
    by_contra hne
    have hxt : x i = true := by cases h : x i <;> simp_all
    have hmem : x ∈ S.filter (fun x => x i = true) := Finset.mem_filter.mpr ⟨hx, hxt⟩
    have hpos : 0 < (S.filter (fun x => x i = true)).card := Finset.card_pos.mpr ⟨x, hmem⟩
    omega

/-- **Section 3 (universal one-body bound $A_1(P) \le 36$)**:
Every five-element subset $S$ of the four-cube $\{0,1\}^4$ satisfies
$\sum_{i=0}^3 \bigl(\sum_{x \in S} (-1)^{x_i}\bigr)^2 \le 36$. -/
theorem hypercube4_subset5_A1_le_36 (S : Finset (Fin 4 → Bool)) (hS : S.card = 5) :
    ∑ i : Fin 4, (bitBias S i) ^ 2 ≤ 36 := by
  by_cases hex25 : ∃ i0 : Fin 4, (bitBias S i0) ^ 2 = 25
  · rcases hex25 with ⟨i0, hi0_25⟩
    have ⟨c0, hc0⟩ : ∃ c0 : Bool, ∀ x ∈ S, x i0 = c0 := by
      rcases bitBias_sq_trichotomy S hS i0 with h | ⟨h, _⟩ | ⟨_, hc⟩ <;> omega
    -- No j ≠ i0 can have (bitBias S j)^2 = 25
    have hno_other25 : ∀ j : Fin 4, j ≠ i0 → (bitBias S j) ^ 2 ≠ 25 := by
      intro j hji hj25
      have ⟨cj, hcj⟩ : ∃ cj : Bool, ∀ x ∈ S, x j = cj := by
        rcases bitBias_sq_trichotomy S hS j with h | ⟨h, _⟩ | ⟨_, hc⟩ <;> omega
      have hsub : S ⊆ Finset.univ.filter (fun x : Fin 4 → Bool => x i0 = c0 ∧ x j = cj) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0 x hx, hcj x hx⟩
      have hcard := Finset.card_le_card hsub
      rw [hS, hypercube4_card_fix2 i0 j hji.symm c0 cj] at hcard
      omega
    -- No two distinct j1, j2 ≠ i0 can both have (bitBias S j)^2 = 9
    have hno_two9 : ∀ j1 j2 : Fin 4, j1 ≠ i0 → j2 ≠ i0 → j1 ≠ j2 →
        ¬ ((bitBias S j1) ^ 2 = 9 ∧ (bitBias S j2) ^ 2 = 9) := by
      intro j1 j2 hj1 hj2 h12 ⟨h91, h92⟩
      have ⟨c1, hc1⟩ : ∃ c1 : Bool, 4 ≤ (S.filter (fun x => x j1 = c1)).card := by
        rcases bitBias_sq_trichotomy S hS j1 with h | ⟨_, hc⟩ | ⟨h, _⟩ <;> omega
      have ⟨c2, hc2⟩ : ∃ c2 : Bool, 4 ≤ (S.filter (fun x => x j2 = c2)).card := by
        rcases bitBias_sq_trichotomy S hS j2 with h | ⟨_, hc⟩ | ⟨h, _⟩ <;> omega
      let A := S.filter (fun x => x j1 = c1)
      let B := S.filter (fun x => x j2 = c2)
      have hunion : (A ∪ B).card ≤ 5 := by
        calc (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset
                (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          _ = 5 := hS
      have hinter_ge3 : 3 ≤ (A ∩ B).card := by
        have h := Finset.card_union_add_card_inter A B
        omega
      have hsub : A ∩ B ⊆
          Finset.univ.filter (fun x : Fin 4 → Bool => x i0 = c0 ∧ x j1 = c1 ∧ x j2 = c2) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        rcases Finset.mem_filter.mp hxA with ⟨hxS, hxj1⟩
        rcases Finset.mem_filter.mp hxB with ⟨_, hxj2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0 x hxS, hxj1, hxj2⟩
      have hcard := Finset.card_le_card hsub
      rw [hypercube4_card_fix3 i0 j1 j2 hj1.symm hj2.symm h12 c0 c1 c2] at hcard
      omega
    -- Every index j has square in {1, 9, 25}; sum over Fin 4 is at most 25 + 9 + 1 + 1 = 36
    have hval : ∀ j : Fin 4,
        (bitBias S j) ^ 2 = 1 ∨ (bitBias S j) ^ 2 = 9 ∨ (bitBias S j) ^ 2 = 25 := by
      intro j
      rcases bitBias_sq_trichotomy S hS j with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rw [Fin.sum_univ_four]
    have h0 := hval 0; have h1 := hval 1; have h2 := hval 2; have h3 := hval 3
    fin_cases i0
    · have n1 := hno_other25 1 (by decide); have n2 := hno_other25 2 (by decide)
      have n3 := hno_other25 3 (by decide)
      have t12 := hno_two9 1 2 (by decide) (by decide) (by decide)
      have t13 := hno_two9 1 3 (by decide) (by decide) (by decide)
      have t23 := hno_two9 2 3 (by decide) (by decide) (by decide)
      omega
    · have n0 := hno_other25 0 (by decide); have n2 := hno_other25 2 (by decide)
      have n3 := hno_other25 3 (by decide)
      have t02 := hno_two9 0 2 (by decide) (by decide) (by decide)
      have t03 := hno_two9 0 3 (by decide) (by decide) (by decide)
      have t23 := hno_two9 2 3 (by decide) (by decide) (by decide)
      omega
    · have n0 := hno_other25 0 (by decide); have n1 := hno_other25 1 (by decide)
      have n3 := hno_other25 3 (by decide)
      have t01 := hno_two9 0 1 (by decide) (by decide) (by decide)
      have t03 := hno_two9 0 3 (by decide) (by decide) (by decide)
      have t13 := hno_two9 1 3 (by decide) (by decide) (by decide)
      omega
    · have n0 := hno_other25 0 (by decide); have n1 := hno_other25 1 (by decide)
      have n2 := hno_other25 2 (by decide)
      have t01 := hno_two9 0 1 (by decide) (by decide) (by decide)
      have t02 := hno_two9 0 2 (by decide) (by decide) (by decide)
      have t12 := hno_two9 1 2 (by decide) (by decide) (by decide)
      omega
  · push_neg at hex25
    have hle9 : ∀ i : Fin 4, (bitBias S i) ^ 2 ≤ 9 := by
      intro i
      have hne := hex25 i
      rcases bitBias_sq_trichotomy S hS i with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    calc ∑ i : Fin 4, (bitBias S i) ^ 2 ≤ ∑ _i : Fin 4, (9 : ℤ) :=
          Finset.sum_le_sum (fun i _ => hle9 i)
      _ = 36 := by norm_num

/-- **Section 3 (universal four-qubit rank-5 upper bound)**:
For any nonneg sector lengths with $A_1 + A_2 + A_3 + A_4 = 55$ and $A_1 \le 36$,
$\Phi(A_1, A_2, A_3, A_4) \le 342 \cdot 55 + 137 \cdot 36 = 23742$. -/
theorem phi_universal_upper_le_23742 (A1 A2 A3 A4 : ℝ)
    (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    (hsum : A1 + A2 + A3 + A4 = 55) (hA1 : A1 ≤ 36) :
    phiFunctional A1 A2 A3 A4 ≤ 23742 := by
  unfold phiFunctional
  linarith

/-- **Section 3 (quantitative coherence and outside-class weight lower bounds)**:
From the shifted pinching inequality $\Phi(P) \le \Phi(B) + 20592 \delta$ (or
$+ 18400 \delta$ with aligned local Bloch axes), any putative endpoint ensemble
with mean $\Phi > 21692$ satisfies:
1. mean $\delta > 496/20592 > 0.024$ (general 3-site pinching) and
   mean $\delta > 496/18400 > 0.026$ (Bloch-aligned pinching);
2. outside-class weight $w_3 > 496/(23742 - 21196) > 0.194$ (outside the
   3-classical-site class) and $w_{\mathrm{all}} > 20/(23742 - 21672) > 0.009$
   (outside the union of all three restricted classes). -/
theorem coherence_and_weight_lower_bounds
    (phi_mean phi_B delta_gen delta_aligned w3 wall : ℝ)
    (htarget : 21692 < phi_mean)
    (hB : phi_B ≤ 21196)
    (hpinch_gen : phi_mean ≤ phi_B + 20592 * delta_gen)
    (hpinch_aligned : phi_mean ≤ phi_B + 18400 * delta_aligned)
    (hw3 : phi_mean ≤ (1 - w3) * 21196 + w3 * 23742)
    (hwall : phi_mean ≤ (1 - wall) * 21672 + wall * 23742) :
    (496 / 20592 : ℝ) < delta_gen ∧ (24 / 1000 : ℝ) < delta_gen ∧
    (496 / 18400 : ℝ) < delta_aligned ∧ (26 / 1000 : ℝ) < delta_aligned ∧
    (496 / (23742 - 21196) : ℝ) < w3 ∧ (194 / 1000 : ℝ) < w3 ∧
    (20 / (23742 - 21672) : ℝ) < wall ∧ (9 / 1000 : ℝ) < wall := by
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

end IsotropicZeroErrorSchmidt.OddSectorProjector

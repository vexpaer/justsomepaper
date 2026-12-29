import Mathlib

/-!
# Complete Bell-Saturation Criterion for Two-Factor Isotropic Products

Lean 4.36.0 + Mathlib module formalizing the core theorems of
`papers/isotropic-zero-error-schmidt/two-factor-bell-saturation/paper.tex`
(commit `378778f0`):

1. Combinatorial Ferrers majorization core of Theorem 1:
   double-counting of row/column sums (`binaryDiagram_row_sum_eq_col_sum`),
   prefix column-sum upper bound (`binaryDiagram_col_sum_le_ferrers_prefix`),
   and exact attainment by left-aligned Ferrers diagrams (`ferrers_prefix_col_sum_eq`).
2. Product-slice automatic lower-rectangle criterion of Theorem 2:
   exact identity `k³ - C_min * R_max = m * s * (d - s) * ((m - 1) * d + 2 * s)`
   (`product_slice_k_cube_sub_Cmin_Rmax`), nonnegativity
   (`product_slice_Cmin_mul_Rmax_le_k_cube`), and automatic lower bound
   `q ≥ q_min` on the product slice `q * p = k / (a * d)`
   (`product_slice_auto_q_lower_bound`).
3. Qubit–qudit trapezoid and closed saturation criterion of Theorem 3:
   exact row-count bracket (`qubitQudit_f_row_bounds`), convexity of `f(t)`
   (`qubitQudit_f_convex`), automatic lower bounds `q ≥ q_-` and `p ≥ p_min`
   on the product slice (`qubitQudit_lower_q_identity`, `qubitQudit_lower_q_bound`,
   `qubitQudit_lower_p_bound`), closed even/odd saturation intervals
   (`qubitQudit_chord_even_iff`, `qubitQudit_chord_odd_iff`), and the
   four-qubit rank-5 saturation cutoff `F₁ ≤ 5/6 < 9/10`
   (`four_qubit_rank5_saturation_cutoff`).
-/

namespace IsotropicZeroErrorSchmidt.TwoFactorBellSat

/-- Row count `r_i` of a binary diagram `S ⊆ Fin a × Fin d`. -/
def rowCount {a d : ℕ} (S : Finset (Fin a × Fin d)) (i : Fin a) : ℕ :=
  (Finset.univ.filter fun j : Fin d => (i, j) ∈ S).card

/-- Column count `c_j` of a binary diagram `S ⊆ Fin a × Fin d`. -/
def colCount {a d : ℕ} (S : Finset (Fin a × Fin d)) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin a => (i, j) ∈ S).card

/-- Left-aligned Ferrers diagram in `Fin a × Fin d` with row lengths `r`. -/
def ferrersDiagram {a d : ℕ} (r : Fin a → ℕ) : Finset (Fin a × Fin d) :=
  Finset.univ.filter fun p : Fin a × Fin d => p.2.1 < r p.1

/-- Quadratic upper-boundary profile `f(t) = ((k - t)² + t²) / (d * k)` for
qubit–qudit Bell saturation. -/
noncomputable def qubitQuditF (k d : ℕ) (t : ℝ) : ℝ :=
  (((k : ℝ) - t) ^ 2 + t ^ 2) / ((d : ℝ) * (k : ℝ))

/-- Upper chord `L(q)` of the qubit–qudit saturation trapezoid. -/
noncomputable def qubitQuditChord (k d : ℕ) (q : ℝ) : ℝ :=
  let tMinus : ℝ := max 0 ((k : ℝ) - (d : ℝ))
  let tPlus : ℝ := ((k / 2 : ℕ) : ℝ)
  let qMinus : ℝ := (1 / 2 : ℝ) + tMinus / (k : ℝ)
  let qPlus : ℝ := (1 / 2 : ℝ) + tPlus / (k : ℝ)
  let fMinus : ℝ := qubitQuditF k d tMinus
  let fPlus : ℝ := qubitQuditF k d tPlus
  if tMinus < tPlus then
    fMinus + (fPlus - fMinus) / (qPlus - qMinus) * (q - qMinus)
  else fMinus

private lemma sum_colCount_eq_sum_rowFilter {a d : ℕ}
    (S : Finset (Fin a × Fin d)) (J : Finset (Fin d)) :
    ∑ j ∈ J, colCount S j =
      ∑ i : Fin a, (J.filter fun j => (i, j) ∈ S).card := by
  have hcol : ∀ j : Fin d,
      colCount S j = ∑ i : Fin a, if (i, j) ∈ S then 1 else 0 := fun j => by
    rw [colCount, Finset.card_filter]
  have hrow : ∀ i : Fin a,
      (J.filter fun j => (i, j) ∈ S).card = ∑ j ∈ J, if (i, j) ∈ S then 1 else 0 := fun i => by
    rw [Finset.card_filter]
  simp_rw [hcol, hrow]
  exact Finset.sum_comm

/-- Double counting: total row counts equal total column counts in any binary diagram. -/
theorem binaryDiagram_row_sum_eq_col_sum {a d : ℕ} (S : Finset (Fin a × Fin d)) :
    ∑ i : Fin a, rowCount S i = ∑ j : Fin d, colCount S j := by
  rw [sum_colCount_eq_sum_rowFilter]
  rfl

/-- Majorization prefix upper bound (Theorem 1): the sum of any `|J|` column counts
is at most `∑_i min(|J|, r_i)`. -/
theorem binaryDiagram_col_sum_le_ferrers_prefix {a d : ℕ}
    (S : Finset (Fin a × Fin d)) (J : Finset (Fin d)) :
    ∑ j ∈ J, colCount S j ≤ ∑ i : Fin a, min J.card (rowCount S i) := by
  rw [sum_colCount_eq_sum_rowFilter]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_min (Finset.card_filter_le J _) ?_
  exact Finset.card_le_card (fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2)

private lemma card_fin_lt {d n : ℕ} (hn : n ≤ d) :
    (Finset.univ.filter fun j : Fin d => j.1 < n).card = n := by
  trans (Finset.univ : Finset (Fin n)).card
  · refine Finset.card_bij
      (fun (j : Fin d) (hj : j ∈ Finset.univ.filter fun j : Fin d => j.1 < n) =>
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => by ext; exact congrArg Fin.val h)
      (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
  · simp

/-- Exact attainment of the majorization prefix bound by left-aligned Ferrers diagrams. -/
theorem ferrers_prefix_col_sum_eq {a d m : ℕ} (hm : m ≤ d) (r : Fin a → ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m),
        colCount (ferrersDiagram (d := d) r) j =
      ∑ i : Fin a, min m (r i) := by
  rw [sum_colCount_eq_sum_rowFilter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt :
      ((Finset.univ.filter fun j : Fin d => j.1 < m).filter
        fun j => (i, j) ∈ ferrersDiagram (d := d) r) =
      (Finset.univ.filter fun j : Fin d => j.1 < min m (r i)) := by
    ext j
    simp [ferrersDiagram, lt_min_iff]
  rw [hfilt]
  exact card_fin_lt (le_trans (min_le_left m (r i)) hm)

/-- Exact polynomial identity of Theorem 2: `k³ - C_min * R_max = m s (d - s)((m - 1)d + 2s)`. -/
theorem product_slice_k_cube_sub_Cmin_Rmax (d m s : ℝ) :
    (d * m + s) ^ 3 - (d * m ^ 2 + (2 * m + 1) * s) * (m * d ^ 2 + s ^ 2) =
      m * s * (d - s) * ((m - 1) * d + 2 * s) := by
  ring

/-- Nonnegativity `C_min * R_max ≤ k³` for every `k = d * m + s` with `s < d`. -/
theorem product_slice_Cmin_mul_Rmax_le_k_cube (d m s : ℕ) (hs : s < d) :
    ((d : ℝ) * (m : ℝ) ^ 2 + (2 * (m : ℝ) + 1) * (s : ℝ)) *
      ((m : ℝ) * (d : ℝ) ^ 2 + (s : ℝ) ^ 2) ≤ ((d : ℝ) * (m : ℝ) + (s : ℝ)) ^ 3 := by
  rcases m with _ | m'
  · simp
    nlinarith
  · have hdiff := product_slice_k_cube_sub_Cmin_Rmax (d : ℝ) ((m' + 1 : ℕ) : ℝ) (s : ℝ)
    have hds : (0 : ℝ) ≤ (d : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.le
      linarith
    have hm1 : (0 : ℝ) ≤ (((m' + 1 : ℕ) : ℝ) - 1) * (d : ℝ) + 2 * (s : ℝ) := by
      have hm_eq : ((m' + 1 : ℕ) : ℝ) - 1 = (m' : ℝ) := by push_cast; ring
      rw [hm_eq]
      positivity
    have hprod_nonneg : 0 ≤ (((m' + 1 : ℕ) : ℝ)) * (s : ℝ) * ((d : ℝ) - (s : ℝ)) *
        ((((m' + 1 : ℕ) : ℝ) - 1) * (d : ℝ) + 2 * (s : ℝ)) := by
      positivity
    linarith

/-- Theorem 2 automatic lower-rectangle bound on the product slice `q * p = k / (a * d)`:
`p ≤ R_max / (d * k)` automatically implies `q ≥ C_min / (a * k) = q_min`. -/
theorem product_slice_auto_q_lower_bound (a d m s : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hs : s < d) (hk : 0 < d * m + s)
    (q p : ℝ) (hp : 0 < p)
    (hprod : q * p = ((d * m + s : ℕ) : ℝ) / ((a : ℝ) * (d : ℝ)))
    (hp_le : p ≤ ((m : ℝ) * (d : ℝ) ^ 2 + (s : ℝ) ^ 2) /
      ((d : ℝ) * ((d * m + s : ℕ) : ℝ))) :
    ((d : ℝ) * (m : ℝ) ^ 2 + (2 * (m : ℝ) + 1) * (s : ℝ)) /
      ((a : ℝ) * ((d * m + s : ℕ) : ℝ)) ≤ q := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < ((d * m + s : ℕ) : ℝ) := by exact_mod_cast hk
  have hk_eq : ((d * m + s : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) + (s : ℝ) := by push_cast; ring
  set kR : ℝ := ((d * m + s : ℕ) : ℝ)
  set Rmax : ℝ := (m : ℝ) * (d : ℝ) ^ 2 + (s : ℝ) ^ 2
  set Cmin : ℝ := (d : ℝ) * (m : ℝ) ^ 2 + (2 * (m : ℝ) + 1) * (s : ℝ)
  have hp_mul : p * ((d : ℝ) * kR) ≤ Rmax := (le_div_iff₀ (mul_pos hd_pos hk_pos)).mp hp_le
  have hRmax_pos : 0 < Rmax := lt_of_lt_of_le (mul_pos hp (mul_pos hd_pos hk_pos)) hp_mul
  have hq_pos : 0 < q := by
    have hqp_pos : 0 < q * p := by rw [hprod]; exact div_pos hk_pos (mul_pos ha_pos hd_pos)
    nlinarith
  have hq_Rmax : kR ^ 2 / (a : ℝ) ≤ q * Rmax := by
    have h1 : q * (p * ((d : ℝ) * kR)) ≤ q * Rmax := mul_le_mul_of_nonneg_left hp_mul hq_pos.le
    have h2 : q * (p * ((d : ℝ) * kR)) = kR ^ 2 / (a : ℝ) := by
      calc
        q * (p * ((d : ℝ) * kR)) = (q * p) * ((d : ℝ) * kR) := by ring
        _ = (kR / ((a : ℝ) * (d : ℝ))) * ((d : ℝ) * kR) := by rw [hprod]
        _ = kR ^ 2 / (a : ℝ) := by field_simp
    linarith
  have hcube : Cmin * Rmax ≤ kR ^ 3 := by
    rw [hk_eq]
    exact product_slice_Cmin_mul_Rmax_le_k_cube d m s hs
  have hstep : Cmin * Rmax ≤ q * ((a : ℝ) * kR) * Rmax := by
    have hmul : kR ^ 3 ≤ q * ((a : ℝ) * kR) * Rmax := by
      have h1 : kR ^ 2 ≤ q * Rmax * (a : ℝ) := (div_le_iff₀ ha_pos).mp hq_Rmax
      have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
      nlinarith
    linarith
  have hCmin_le : Cmin ≤ q * ((a : ℝ) * kR) := le_of_mul_le_mul_right hstep hRmax_pos
  exact (div_le_iff₀ (mul_pos ha_pos hk_pos)).mpr hCmin_le

/-- Theorem 3 row-count bracket: for `t ≤ h ≤ k - t`,
`p_min = f(⌊k/2⌋) ≤ (h² + (k - h)²) / (d * k) ≤ f(t)`. -/
theorem qubitQudit_f_row_bounds (k d t h : ℕ) (hd : 0 < d) (hk : 0 < k)
    (ht : t ≤ h) (hh : h ≤ k - t) :
    qubitQuditF k d ((k / 2 : ℕ) : ℝ) ≤
      (((h : ℝ) ^ 2 + ((k : ℝ) - (h : ℝ)) ^ 2) / ((d : ℝ) * (k : ℝ))) ∧
    (((h : ℝ) ^ 2 + ((k : ℝ) - (h : ℝ)) ^ 2) / ((d : ℝ) * (k : ℝ))) ≤
      qubitQuditF k d (t : ℝ) := by
  have hdk : (0 : ℝ) < (d : ℝ) * (k : ℝ) := by positivity
  unfold qubitQuditF
  constructor
  · refine div_le_div_of_nonneg_right ?_ hdk.le
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      push_cast
      nlinarith [sq_nonneg ((h : ℝ) - (m : ℝ))]
    · have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      push_cast
      have hdiff : (1 : ℝ) ≤ (2 * (h : ℝ) - (2 * (m : ℝ) + 1)) ^ 2 := by
        rcases le_or_gt h m with hle | hgt
        · have hle' : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
          nlinarith
        · have hge' : (m : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hgt
          nlinarith
      nlinarith
  · refine div_le_div_of_nonneg_right ?_ hdk.le
    have ht' : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast ht
    have hh' : (h : ℝ) + (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show h + t ≤ k by omega)
    nlinarith

/-- Convexity of the qubit–qudit upper profile `f(t) = ((k - t)² + t²) / (d * k)`. -/
theorem qubitQudit_f_convex (k d : ℕ) (hd : 0 < d) (hk : 0 < k)
    (t₁ t₂ u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    qubitQuditF k d ((1 - u) * t₁ + u * t₂) ≤
      (1 - u) * qubitQuditF k d t₁ + u * qubitQuditF k d t₂ := by
  have hdk : (0 : ℝ) < (d : ℝ) * (k : ℝ) := by positivity
  unfold qubitQuditF
  have hident :
      ((1 - u) * ((((k : ℝ) - t₁) ^ 2 + t₁ ^ 2) / ((d : ℝ) * (k : ℝ))) +
        u * ((((k : ℝ) - t₂) ^ 2 + t₂ ^ 2) / ((d : ℝ) * (k : ℝ)))) -
      ((((k : ℝ) - ((1 - u) * t₁ + u * t₂)) ^ 2 + ((1 - u) * t₁ + u * t₂) ^ 2) /
        ((d : ℝ) * (k : ℝ))) =
      (2 * u * (1 - u) * (t₁ - t₂) ^ 2) / ((d : ℝ) * (k : ℝ)) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (2 * u * (1 - u) * (t₁ - t₂) ^ 2) / ((d : ℝ) * (k : ℝ)) := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    positivity
  linarith

/-- Exact cubic factorization used in Theorem 3 for `q ≥ q_-` when `d < k ≤ 2d`. -/
theorem qubitQudit_lower_q_identity (z : ℝ) :
    1 - (4 * z ^ 2 - 4 * z + 2) * (3 / 2 - z) = 2 * (2 * z - 1) * (z - 1) ^ 2 := by
  ring

/-- Theorem 3 automatic lower bound `q ≥ q_-` on the qubit–qudit product slice. -/
theorem qubitQudit_lower_q_bound (k d : ℕ) (hd : 0 < d) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * d)
    (q p : ℝ) (hp : 0 < p)
    (hprod : q * p = (k : ℝ) / (2 * (d : ℝ)))
    (hp_le : p ≤ qubitQuditF k d (max 0 ((k : ℝ) - (d : ℝ)))) :
    (1 / 2 : ℝ) + max 0 ((k : ℝ) - (d : ℝ)) / (k : ℝ) ≤ q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rcases le_or_gt k d with hkd | hdk
  · have hkd' : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hmax : max (0 : ℝ) ((k : ℝ) - (d : ℝ)) = 0 := max_eq_left (by linarith)
    rw [hmax] at hp_le ⊢
    have hf0 : qubitQuditF k d 0 = (k : ℝ) / (d : ℝ) := by
      unfold qubitQuditF; field_simp; ring
    rw [hf0] at hp_le
    have hq_ge : (1 / 2 : ℝ) ≤ q := by
      have h1 : q * p ≤ q * ((k : ℝ) / (d : ℝ)) := by
        have hq_pos : 0 < q := by
          have : 0 < q * p := by rw [hprod]; positivity
          nlinarith
        exact mul_le_mul_of_nonneg_left hp_le hq_pos.le
      rw [hprod] at h1
      have hkd_pos : 0 < (k : ℝ) / (d : ℝ) := div_pos hk_pos hd_pos
      have h2 : (1 / 2 : ℝ) * ((k : ℝ) / (d : ℝ)) ≤ q * ((k : ℝ) / (d : ℝ)) := by
        have hhalf : (1 / 2 : ℝ) * ((k : ℝ) / (d : ℝ)) = (k : ℝ) / (2 * (d : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_right h2 hkd_pos
    simp only [zero_div, add_zero]
    exact hq_ge
  · have hdk' : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    have hk2' : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk2
    have hmax : max (0 : ℝ) ((k : ℝ) - (d : ℝ)) = (k : ℝ) - (d : ℝ) := max_eq_right (by linarith)
    rw [hmax] at hp_le ⊢
    set z : ℝ := (d : ℝ) / (k : ℝ)
    have hz_ge : (1 / 2 : ℝ) ≤ z := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hpoly_pos : 0 < 4 * z ^ 2 - 4 * z + 2 := by nlinarith [sq_nonneg (2 * z - 1)]
    have hf_eq : qubitQuditF k d ((k : ℝ) - (d : ℝ)) =
        ((k : ℝ) / (2 * (d : ℝ))) * (4 * z ^ 2 - 4 * z + 2) := by
      unfold qubitQuditF
      dsimp only [z]
      field_simp
      ring
    rw [hf_eq] at hp_le
    have hq_pos : 0 < q := by
      have : 0 < q * p := by rw [hprod]; positivity
      nlinarith
    have h1 : q * p ≤ q * (((k : ℝ) / (2 * (d : ℝ))) * (4 * z ^ 2 - 4 * z + 2)) :=
      mul_le_mul_of_nonneg_left hp_le hq_pos.le
    rw [hprod] at h1
    have hfactor : 0 < (k : ℝ) / (2 * (d : ℝ)) := by positivity
    have hq_poly : 1 ≤ q * (4 * z ^ 2 - 4 * z + 2) := by
      have h2 : 1 * ((k : ℝ) / (2 * (d : ℝ))) ≤
          (q * (4 * z ^ 2 - 4 * z + 2)) * ((k : ℝ) / (2 * (d : ℝ))) := by linarith
      exact le_of_mul_le_mul_right h2 hfactor
    have hid := qubitQudit_lower_q_identity z
    have hrhs : 0 ≤ 2 * (2 * z - 1) * (z - 1) ^ 2 := by
      have h2z : 0 ≤ 2 * z - 1 := by linarith
      positivity
    have hcomp : (4 * z ^ 2 - 4 * z + 2) * (3 / 2 - z) ≤ q * (4 * z ^ 2 - 4 * z + 2) := by
      linarith
    have hq_ge : 3 / 2 - z ≤ q := by
      have hcomp' : (3 / 2 - z) * (4 * z ^ 2 - 4 * z + 2) ≤ q * (4 * z ^ 2 - 4 * z + 2) := by
        linarith
      exact le_of_mul_le_mul_right hcomp' hpoly_pos
    have hq_minus : (1 / 2 : ℝ) + ((k : ℝ) - (d : ℝ)) / (k : ℝ) = 3 / 2 - z := by
      dsimp only [z]
      field_simp
      ring
    linarith

/-- Theorem 3 automatic lower bound `p ≥ p_min` on the qubit–qudit product slice. -/
theorem qubitQudit_lower_p_bound (k d : ℕ) (hd : 0 < d) (hk1 : 1 ≤ k)
    (q p : ℝ) (hq : 0 < q)
    (hprod : q * p = (k : ℝ) / (2 * (d : ℝ)))
    (hq_le : q ≤ (1 / 2 : ℝ) + ((k / 2 : ℕ) : ℝ) / (k : ℝ)) :
    qubitQuditF k d ((k / 2 : ℕ) : ℝ) ≤ p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp_pos : 0 < p := by
    have : 0 < q * p := by rw [hprod]; positivity
    nlinarith
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [hdiv] at hq_le ⊢
    have hq1 : q ≤ 1 := by
      have hval : (1 / 2 : ℝ) + (m : ℝ) / ((m + m : ℕ) : ℝ) = 1 := by
        push_cast; field_simp; ring
      linarith
    have hf : qubitQuditF (m + m) d (m : ℝ) = ((m + m : ℕ) : ℝ) / (2 * (d : ℝ)) := by
      unfold qubitQuditF; push_cast; field_simp; ring
    rw [hf, ← hprod]
    nlinarith
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv] at hq_le ⊢
    set kR : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    have hkR_pos : 0 < kR := hk_pos
    have hkR_eq : kR = 2 * (m : ℝ) + 1 := by dsimp [kR]; push_cast; ring
    have hq_bound : q * (2 * kR) ≤ 2 * kR - 1 := by
      have h1 : (1 / 2 : ℝ) + (m : ℝ) / kR = (2 * kR - 1) / (2 * kR) := by
        rw [hkR_eq]; field_simp; ring
      rw [h1] at hq_le
      exact (le_div_iff₀ (by positivity)).mp hq_le
    have hf : qubitQuditF (2 * m + 1) d (m : ℝ) = (kR ^ 2 + 1) / (2 * (d : ℝ) * kR) := by
      unfold qubitQuditF
      change (((kR - (m : ℝ)) ^ 2 + (m : ℝ) ^ 2) / ((d : ℝ) * kR)) =
        (kR ^ 2 + 1) / (2 * (d : ℝ) * kR)
      rw [hkR_eq]; field_simp; ring
    rw [hf]
    have hmul : 2 * kR ^ 3 ≤ p * (2 * (d : ℝ) * kR) * (2 * kR - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hq_bound (show 0 ≤ p * (2 * (d : ℝ) * kR) by positivity)
      have h2 : p * (2 * (d : ℝ) * kR) * (q * (2 * kR)) = 2 * kR ^ 3 := by
        calc
          p * (2 * (d : ℝ) * kR) * (q * (2 * kR)) = (q * p) * (4 * (d : ℝ) * kR ^ 2) := by ring
          _ = (kR / (2 * (d : ℝ))) * (4 * (d : ℝ) * kR ^ 2) := by rw [hprod]
          _ = 2 * kR ^ 3 := by field_simp; ring
      linarith
    have hgap : (kR ^ 2 + 1) * (2 * kR - 1) ≤ 2 * kR ^ 3 := by
      nlinarith [sq_nonneg (kR - 1)]
    have h2k1 : 0 < 2 * kR - 1 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hkR_eq]
    have hle : kR ^ 2 + 1 ≤ p * (2 * (d : ℝ) * kR) :=
      le_of_mul_le_mul_right (le_trans hgap hmul) h2k1
    exact (div_le_iff₀ (by positivity)).mpr hle

/-- Theorem 3 closed interval for even `k` (`2 ≤ k ≤ d`): on `q * p = k / (2 * d)`,
`p ≤ L(q)` holds iff `1 / 2 ≤ q ≤ 1`. -/
theorem qubitQudit_chord_even_iff (k d : ℕ) (hk2 : 2 ≤ k) (hkd : k ≤ d) (heven : Even k)
    (q p : ℝ) (hq : 0 < q) (hprod : q * p = (k : ℝ) / (2 * (d : ℝ))) :
    p ≤ qubitQuditChord k d q ↔ (1 / 2 : ℝ) ≤ q ∧ q ≤ 1 := by
  rcases heven with ⟨m, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + m by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdiv : (m + m) / 2 = m := by omega
  have hmax : max (0 : ℝ) (((m + m : ℕ) : ℝ) - (d : ℝ)) = 0 := by
    have : ((m + m : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    exact max_eq_left (by linarith)
  have hchord : qubitQuditChord (m + m) d q = (((m + m : ℕ) : ℝ) / (d : ℝ)) * (3 / 2 - q) := by
    unfold qubitQuditChord qubitQuditF
    rw [hmax, hdiv]
    simp only [hm_pos, ↓reduceIte, zero_div, sub_zero, add_zero]
    push_cast
    have hsub : (1 / 2 : ℝ) + (m : ℝ) / ((m : ℝ) + (m : ℝ)) - 1 / 2 = 1 / 2 := by
      field_simp
      ring
    rw [hsub]
    field_simp
    ring
  rw [hchord]
  have hp_eq : p = ((m + m : ℕ) : ℝ) / (2 * (d : ℝ) * q) := by
    have h1 : q * p = ((m + m : ℕ) : ℝ) / (2 * (d : ℝ)) := hprod
    field_simp at h1 ⊢
    linarith
  rw [hp_eq]
  constructor
  · intro hle
    have h1 : 1 ≤ q * (3 - 2 * q) := by
      have h2 := (div_le_iff₀ (show 0 < 2 * (d : ℝ) * q by positivity)).mp hle
      have h3 : ((m + m : ℕ) : ℝ) * (1 - q * (3 - 2 * q)) ≤ 0 := by
        have h4 : (((m + m : ℕ) : ℝ) / (d : ℝ)) * (3 / 2 - q) * (2 * (d : ℝ) * q) =
            ((m + m : ℕ) : ℝ) * (q * (3 - 2 * q)) := by field_simp
        linarith
      nlinarith
    have hprod_le : (2 * q - 1) * (q - 1) ≤ 0 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨hq1, hq2⟩
    rw [div_le_iff₀ (show 0 < 2 * (d : ℝ) * q by positivity)]
    have h4 : (((m + m : ℕ) : ℝ) / (d : ℝ)) * (3 / 2 - q) * (2 * (d : ℝ) * q) =
        ((m + m : ℕ) : ℝ) * (q * (3 - 2 * q)) := by field_simp
    rw [h4]
    have hpoly : 1 ≤ q * (3 - 2 * q) := by nlinarith
    nlinarith

/-- Theorem 3 closed interval for odd `k` (`3 ≤ k ≤ d`): on `q * p = k / (2 * d)`,
`p ≤ L(q)` holds iff `1 / 2 ≤ q ≤ k / (k + 1)`. -/
theorem qubitQudit_chord_odd_iff (k d : ℕ) (hk3 : 3 ≤ k) (hkd : k ≤ d) (hodd : Odd k)
    (q p : ℝ) (hq : 0 < q) (hprod : q * p = (k : ℝ) / (2 * (d : ℝ))) :
    p ≤ qubitQuditChord k d q ↔ (1 / 2 : ℝ) ≤ q ∧ q ≤ (k : ℝ) / ((k : ℝ) + 1) := by
  rcases hodd with ⟨m, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmax : max (0 : ℝ) (((2 * m + 1 : ℕ) : ℝ) - (d : ℝ)) = 0 := by
    have : ((2 * m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    exact max_eq_left (by linarith)
  set kR : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hkR_eq : kR = 2 * (m : ℝ) + 1 := by dsimp [kR]; push_cast; ring
  have hchord : qubitQuditChord (2 * m + 1) d q =
      (3 * kR + 1 - 2 * (kR + 1) * q) / (2 * (d : ℝ)) := by
    unfold qubitQuditChord qubitQuditF
    rw [hmax, hdiv]
    simp only [hm_pos, ↓reduceIte]
    change (((kR - 0) ^ 2 + 0 ^ 2) / ((d : ℝ) * kR)) +
      ((((kR - (m : ℝ)) ^ 2 + (m : ℝ) ^ 2) / ((d : ℝ) * kR) -
        ((kR - 0) ^ 2 + 0 ^ 2) / ((d : ℝ) * kR)) /
        ((1 / 2 + (m : ℝ) / kR) - (1 / 2 + 0 / kR))) *
      (q - (1 / 2 + 0 / kR)) =
      (3 * kR + 1 - 2 * (kR + 1) * q) / (2 * (d : ℝ))
    rw [hkR_eq]
    field_simp
    ring
  rw [hchord]
  have hp_eq : p = kR / (2 * (d : ℝ) * q) := by
    have h1 : q * p = kR / (2 * (d : ℝ)) := hprod
    field_simp at h1 ⊢
    linarith
  rw [hp_eq]
  have h2dq : 0 < 2 * (d : ℝ) * q := by positivity
  have hk1_pos : 0 < kR + 1 := by rw [hkR_eq]; positivity
  have hle_iff : kR / (2 * (d : ℝ) * q) ≤ (3 * kR + 1 - 2 * (kR + 1) * q) / (2 * (d : ℝ)) ↔
      (2 * q - 1) * ((kR + 1) * q - kR) ≤ 0 := by
    rw [div_le_div_iff₀ h2dq (by positivity)]
    constructor <;> intro h
    · have h' : (2 * (d : ℝ)) * ((2 * q - 1) * ((kR + 1) * q - kR)) ≤ 0 := by linarith
      nlinarith
    · nlinarith
  rw [hle_iff]
  constructor
  · intro hpoly
    have hhalf_lt : (1 / 2 : ℝ) < kR / (kR + 1) := by
      rw [lt_div_iff₀ hk1_pos, hkR_eq]; linarith
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : 2 * q - 1 < 0 := by linarith
      have h2 : (kR + 1) * q - kR < 0 := by
        have : q < kR / (kR + 1) := lt_trans hlt hhalf_lt
        have := (lt_div_iff₀ hk1_pos).mp this
        linarith
      nlinarith
    · rw [le_div_iff₀ hk1_pos]
      by_contra hgt
      push Not at hgt
      have h1 : 0 < (kR + 1) * q - kR := by linarith
      have h2 : 0 < 2 * q - 1 := by
        have : kR / (kR + 1) < q := (div_lt_iff₀ hk1_pos).mpr hgt
        linarith
      nlinarith
  · rintro ⟨hq1, hq2⟩
    have h1 : 0 ≤ 2 * q - 1 := by linarith
    have h2 : (kR + 1) * q - kR ≤ 0 := by
      have := (le_div_iff₀ hk1_pos).mp hq2
      linarith
    nlinarith

/-- Four-qubit rank-5 implication (`k = 5, d = 8`): at joint Bell fidelity `5/16`,
the saturation chord holds iff `1/2 ≤ F₁ ≤ 5/6`, strictly strengthening `9/10`. -/
theorem four_qubit_rank5_saturation_cutoff (F₁ p : ℝ) (hF₁ : 0 < F₁)
    (hprod : F₁ * p = 5 / 16) :
    (p ≤ qubitQuditChord 5 8 F₁ ↔ (1 / 2 : ℝ) ≤ F₁ ∧ F₁ ≤ 5 / 6) ∧
    (5 / 6 : ℝ) < 9 / 10 := by
  constructor
  · have h := qubitQudit_chord_odd_iff 5 8 (by decide) (by decide) ⟨2, rfl⟩ F₁ p hF₁
      (by rw [hprod]; norm_num)
    norm_num at h
    exact h
  · norm_num

end IsotropicZeroErrorSchmidt.TwoFactorBellSat

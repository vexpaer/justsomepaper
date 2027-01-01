import Mathlib

/-!
# Exact Positive Bell-Marginal Witnesses by Grid Downsets

Lean 4.36.0 + Mathlib module formalizing the core grid-downset support operator,
moment expansion, Perron nonnegativity, strict three-moment four-qubit and
`(2, 4)` separations, exact rational `LDL^T` spectral certificates, and
heterogeneous open-box Schmidt-number bounds of
`papers/isotropic-zero-error-schmidt/positive-bell-grid-witnesses/paper.tex`
(commit `287d92b5`):

1. General grid-downset operator `H_S` on arbitrary `m`-block grids:
   symmetry (`gridH_symmetric`), entrywise nonnegativity (`gridH_nonneg`),
   exact nonnegative diagonal moment expansion (`gridH_quadForm_eq_moments`),
   and Perron entrywise-absolute-value monotonicity (`gridH_quadForm_le_abs`).
2. Section 2 — Four-qubit `(a, d, k) = (4, 4, 5)`, `(u, t, v) = (1, 1, 2)`:
   sharp `(4, 1)` Rayleigh bound `1 + √3 / 2` (`fourQubit_H41_rayleigh_le`),
   exact eigenvector attainment (`fourQubit_H41_eigenvector_attains`),
   strict `(3, 2)` bound `< 7/4` (`fourQubit_H32_rayleigh_lt_seven_fourths`),
   exact `(3, 1, 1)` bound `≤ 7/4` (`fourQubit_H311_rayleigh_le_seven_fourths`),
   rational bracket `7/4 < 1 + √3/2 < 1867/1000` (`fourQubit_support_lt_rational`),
   target `(13/40, 187/200, 2431/8000)` violation & pairwise rank-5 domination
   (`fourQubit_target_violation_and_pairwise_domination`), and Corollary 2
   four-qubit heterogeneous open box of exact Schmidt number 6
   (`fourQubit_open_box_cor`).
3. Section 3 — `(a, d, k) = (2, 4, 5)`, `(u, t, v) = (1, 1, 1)`:
   strict `(4, 1)` and `(3, 2)` bounds `< 4411/2000`
   (`dim2x4_H41_rayleigh_lt_bound`, `dim2x4_H32_rayleigh_lt_bound`),
   target `(407/600, 91/100, 37037/60000)` violation, pairwise rank-5 domination,
   and three-qubit quarter-disk upper bound (`dim2x4_target_violation_pairwise_and_upper`).
-/

namespace IsotropicZeroErrorSchmidt.PositiveBellGrid

/-- Total grid dimension `D = ∏_i d_i`. -/
noncomputable def gridD {m : ℕ} (d : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, (d i : ℝ)

/-- Grid-downset support matrix `H_S(s, t) = w_0 / D + ∑_i (w_i / (D / d_i)) 1_{s_i = t_i}`. -/
noncomputable def gridH {S : Type*} {m : ℕ} (d : Fin m → ℕ)
    (c : S → (i : Fin m) → Fin (d i)) (w0 : ℝ) (w : Fin m → ℝ) (s t : S) : ℝ :=
  w0 / gridD d +
    ∑ i : Fin m, (w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)

/-- `H_S` is symmetric. -/
theorem gridH_symmetric {S : Type*} {m : ℕ} (d : Fin m → ℕ)
    (c : S → (i : Fin m) → Fin (d i)) (w0 : ℝ) (w : Fin m → ℝ) (s t : S) :
    gridH d c w0 w s t = gridH d c w0 w t s := by
  unfold gridH
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c s i = c t i
  · simp [h]
  · have h' : c t i ≠ c s i := Ne.symm h
    simp [h, h']

/-- `H_S` is entrywise nonnegative for nonnegative weights and positive dimensions. -/
theorem gridH_nonneg {S : Type*} {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i)
    (c : S → (i : Fin m) → Fin (d i)) (w0 : ℝ) (w : Fin m → ℝ)
    (hw0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (s t : S) :
    0 ≤ gridH d c w0 w s t := by
  have hD : 0 < gridD d := by
    unfold gridD
    exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hd i)
  unfold gridH
  refine add_nonneg (div_nonneg hw0 hD.le) ?_
  refine Finset.sum_nonneg fun i _ => ?_
  have hdi : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  have hcoeff : 0 ≤ w i / (gridD d / (d i : ℝ)) :=
    div_nonneg (hw i) (div_nonneg hD.le hdi.le)
  split_ifs <;> linarith

/-- Exact moment expansion for any diagonal state `x ∈ ℝ^S`:
`xᵀ H_S x = (w_0 / D)(∑_s x_s)² + ∑_i (w_i / (D / d_i)) ∑_a (∑_{s : c(s, i) = a} x_s)²`. -/
theorem gridH_quadForm_eq_moments {S : Type*} [Fintype S] {m : ℕ} (d : Fin m → ℕ)
    (c : S → (i : Fin m) → Fin (d i)) (w0 : ℝ) (w : Fin m → ℝ) (x : S → ℝ) :
    ∑ s : S, ∑ t : S, x s * gridH d c w0 w s t * x t =
      (w0 / gridD d) * (∑ s : S, x s) ^ 2 +
        ∑ i : Fin m, (w i / (gridD d / (d i : ℝ))) *
          ∑ a : Fin (d i), (∑ s : S, if c s i = a then x s else 0) ^ 2 := by
  have hterm0 :
      ∑ s : S, ∑ t : S, x s * (w0 / gridD d) * x t =
        (w0 / gridD d) * (∑ s : S, x s) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have htermi : ∀ i : Fin m,
      ∑ s : S, ∑ t : S,
          x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t =
        (w i / (gridD d / (d i : ℝ))) *
          ∑ a : Fin (d i), (∑ s : S, if c s i = a then x s else 0) ^ 2 := by
    intro i
    have hinner :
        ∑ a : Fin (d i), (∑ s : S, if c s i = a then x s else 0) ^ 2 =
          ∑ s : S, ∑ t : S, x s * (if c s i = c t i then (1 : ℝ) else 0) * x t := by
      calc
        ∑ a : Fin (d i), (∑ s : S, if c s i = a then x s else 0) ^ 2
          = ∑ a : Fin (d i), ∑ s : S, ∑ t : S,
              (if c s i = a then x s else 0) * (if c t i = a then x t else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [sq, Finset.sum_mul_sum]
        _ = ∑ s : S, ∑ a : Fin (d i), ∑ t : S,
              (if c s i = a then x s else 0) * (if c t i = a then x t else 0) :=
                Finset.sum_comm
        _ = ∑ s : S, ∑ t : S, ∑ a : Fin (d i),
              (if c s i = a then x s else 0) * (if c t i = a then x t else 0) := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ s : S, ∑ t : S, x s * (if c s i = c t i then (1 : ℝ) else 0) * x t := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_eq_single (c s i)]
                · by_cases h : c s i = c t i
                  · simp [h]
                  · have h' : c t i ≠ c s i := Ne.symm h
                    simp [h, h']
                · intro a _ hne
                  have hne' : c s i ≠ a := Ne.symm hne
                  simp [hne']
                · intro hmem
                  exact (hmem (Finset.mem_univ _)).elim
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  calc
    ∑ s : S, ∑ t : S, x s * gridH d c w0 w s t * x t
      = ∑ s : S, ∑ t : S,
          (x s * (w0 / gridD d) * x t +
            ∑ i : Fin m,
              x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
            unfold gridH
            rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    _ = (∑ s : S, ∑ t : S, x s * (w0 / gridD d) * x t) +
          ∑ s : S, ∑ t : S, ∑ i : Fin m,
            x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t := by
            simp only [Finset.sum_add_distrib]
    _ = (w0 / gridD d) * (∑ s : S, x s) ^ 2 +
          ∑ i : Fin m, ∑ s : S, ∑ t : S,
            x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t := by
            rw [hterm0]
            congr 1
            calc
              ∑ s : S, ∑ t : S, ∑ i : Fin m,
                  x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t
                = ∑ s : S, ∑ i : Fin m, ∑ t : S,
                    x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t := by
                      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ s : S, ∑ t : S,
                    x s * ((w i / (gridD d / (d i : ℝ))) * (if c s i = c t i then (1 : ℝ) else 0)) * x t :=
                      Finset.sum_comm
    _ = (w0 / gridD d) * (∑ s : S, x s) ^ 2 +
          ∑ i : Fin m, (w i / (gridD d / (d i : ℝ))) *
            ∑ a : Fin (d i), (∑ s : S, if c s i = a then x s else 0) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => htermi i

/-- Perron nonnegativity: replacing `x` by `|x|` never decreases `xᵀ H_S x`. -/
theorem gridH_quadForm_le_abs {S : Type*} [Fintype S] {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i)
    (c : S → (i : Fin m) → Fin (d i)) (w0 : ℝ) (w : Fin m → ℝ)
    (hw0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (x : S → ℝ) :
    ∑ s : S, ∑ t : S, x s * gridH d c w0 w s t * x t ≤
      ∑ s : S, ∑ t : S, |x s| * gridH d c w0 w s t * |x t| := by
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  have hH : 0 ≤ gridH d c w0 w s t := gridH_nonneg d hd c w0 w hw0 hw s t
  have hle : x s * x t ≤ |x s| * |x t| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hmul := mul_le_mul_of_nonneg_left hle hH
  linarith

/-! ### Two-block Ferrers matrices on 5 cells -/

/-- Row-major coordinates of Ferrers shape `(4, 1)`. -/
def coords41 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (1, 0)

/-- Row-major coordinates of Ferrers shape `(3, 2)`. -/
def coords32 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 0)
  | 4 => (1, 1)

/-- Row-major coordinates of Ferrers shape `(3, 1, 1)`. -/
def coords311 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 0)
  | 4 => (2, 0)

/-- Two-block Ferrers support matrix `H_S(p, q) = u/a · 1_{j=j'} + t/d · 1_{i=i'} + v/(a d)`. -/
noncomputable def ferrersH (coords : Fin 5 → ℕ × ℕ) (a d u t v : ℝ) (p q : Fin 5) : ℝ :=
  (if (coords p).2 = (coords q).2 then u / a else 0) +
  (if (coords p).1 = (coords q).1 then t / d else 0) +
  v / (a * d)

private lemma pos_sos5 (a0 a1 a2 a3 a4 l0 l1 l2 l3 l4 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (h : a0 * l0 ^ 2 + a1 * l1 ^ 2 + a2 * l2 ^ 2 + a3 * l3 ^ 2 + a4 * l4 ^ 2 ≤ 0) :
    l0 = 0 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 0 ∧ l4 = 0 := by
  have h0 : 0 ≤ a0 * l0 ^ 2 := mul_nonneg ha0.le (sq_nonneg l0)
  have h1 : 0 ≤ a1 * l1 ^ 2 := mul_nonneg ha1.le (sq_nonneg l1)
  have h2 : 0 ≤ a2 * l2 ^ 2 := mul_nonneg ha2.le (sq_nonneg l2)
  have h3 : 0 ≤ a3 * l3 ^ 2 := mul_nonneg ha3.le (sq_nonneg l3)
  have h4 : 0 ≤ a4 * l4 ^ 2 := mul_nonneg ha4.le (sq_nonneg l4)
  have e0 : a0 * l0 ^ 2 = 0 := by linarith
  have e1 : a1 * l1 ^ 2 = 0 := by linarith
  have e2 : a2 * l2 ^ 2 = 0 := by linarith
  have e3 : a3 * l3 ^ 2 = 0 := by linarith
  have e4 : a4 * l4 ^ 2 = 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e0).resolve_left ha0.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e1).resolve_left ha1.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e2).resolve_left ha2.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e3).resolve_left ha3.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e4).resolve_left ha4.ne')

/-- Quadratic form `xᵀ H x` on `Fin 5`. -/
def quad5 (H : Fin 5 → Fin 5 → ℝ) (x : Fin 5 → ℝ) : ℝ :=
  ∑ p : Fin 5, ∑ q : Fin 5, x p * H p q * x q

/-- Squared Euclidean norm `∑_i x_i²` on `Fin 5`. -/
def normSq5 (x : Fin 5 → ℝ) : ℝ :=
  ∑ p : Fin 5, x p ^ 2

/-- Section 2 sharp spectral bound for shape `(4, 1)` on `(a, d, u, t, v) = (4, 4, 1, 1, 2)`:
`xᵀ H_{(4,1)} x ≤ (1 + √3 / 2) ‖x‖²`. -/
theorem fourQubit_H41_rayleigh_le (x : Fin 5 → ℝ) :
    quad5 (ferrersH coords41 4 4 1 1 2) x ≤ (1 + Real.sqrt 3 / 2) * normSq5 x := by
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  set x3 := x 3
  set x4 := x 4
  set s := x1 + x2 + x3
  set s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have h4s3 : 0 < 4 * s3 - 3 := by
    have : (3 : ℝ) ^ 2 < (4 * s3) ^ 2 := by nlinarith
    nlinarith
  have hgap :
      (1 + s3 / 2) * normSq5 x - quad5 (ferrersH coords41 4 4 1 1 2) x =
        (3 / 12 + s3 / 6) * ((x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x1) ^ 2) +
        (3 / 8 + s3 / 2) * (x0 + ((3 - 4 * s3) / 13) * (s + x4)) ^ 2 +
        ((4 * s3 - 3) / 78) * (s - (3 + s3) * x4) ^ 2 := by
    unfold quad5 normSq5 ferrersH coords41
    simp only [Fin.sum_univ_five]
    norm_num
    have hpoly :
        (1 + s3 / 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) -
          (x0 * (5 / 8) * x0 + x0 * (3 / 8) * x1 + x0 * (3 / 8) * x2 + x0 * (3 / 8) * x3 + x0 * (3 / 8) * x4 +
          (x1 * (3 / 8) * x0 + x1 * (5 / 8) * x1 + x1 * (3 / 8) * x2 + x1 * (3 / 8) * x3 + x1 * (1 / 8) * x4) +
          (x2 * (3 / 8) * x0 + x2 * (3 / 8) * x1 + x2 * (5 / 8) * x2 + x2 * (3 / 8) * x3 + x2 * (1 / 8) * x4) +
          (x3 * (3 / 8) * x0 + x3 * (3 / 8) * x1 + x3 * (3 / 8) * x2 + x3 * (5 / 8) * x3 + x3 * (1 / 8) * x4) +
          (x4 * (3 / 8) * x0 + x4 * (1 / 8) * x1 + x4 * (1 / 8) * x2 + x4 * (1 / 8) * x3 + x4 * (5 / 8) * x4)) -
        ((3 / 12 + s3 / 6) * ((x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x1) ^ 2) +
          (3 / 8 + s3 / 2) * (x0 + ((3 - 4 * s3) / 13) * (s + x4)) ^ 2 +
          ((4 * s3 - 3) / 78) * (s - (3 + s3) * x4) ^ 2) =
        (s3 ^ 2 - 3) *
          ((-48 * s3 * s ^ 2 - 96 * s3 * s * x4 - 100 * s3 * x4 ^ 2 +
            312 * x0 * (s + x4) + 36 * s ^ 2 + 176 * s * x4 - 237 * x4 ^ 2) / 1014) := by
      dsimp only [s]
      ring
    rw [hs3] at hpoly
    linarith
  have hnonneg :
      0 ≤ (3 / 12 + s3 / 6) * ((x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x1) ^ 2) +
        (3 / 8 + s3 / 2) * (x0 + ((3 - 4 * s3) / 13) * (s + x4)) ^ 2 +
        ((4 * s3 - 3) / 78) * (s - (3 + s3) * x4) ^ 2 := by
    positivity
  linarith

/-- Exact eigenvector attainment for shape `(4, 1)`: the explicit positive vector
`v = (3 √3, 3 + √3, 3 + √3, 3 + √3, 3)` achieves `vᵀ H_{(4,1)} v = (1 + √3/2) ‖v‖²`. -/
theorem fourQubit_H41_eigenvector_attains :
    let v : Fin 5 → ℝ := ![3 * Real.sqrt 3, 3 + Real.sqrt 3, 3 + Real.sqrt 3, 3 + Real.sqrt 3, 3]
    0 < normSq5 v ∧
    quad5 (ferrersH coords41 4 4 1 1 2) v = (1 + Real.sqrt 3 / 2) * normSq5 v := by
  intro v
  set s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · unfold normSq5
    simp only [Fin.sum_univ_five, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  · unfold quad5 normSq5 ferrersH coords41
    simp only [Fin.sum_univ_five, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    nlinarith [hs3]

/-- Section 2 strict spectral bound for shape `(3, 2)` on `(a, d, u, t, v) = (4, 4, 1, 1, 2)`:
`xᵀ H_{(3,2)} x < (7/4) ‖x‖²` for every nonzero `x` (exact rational `LDLᵀ` certificate). -/
theorem fourQubit_H32_rayleigh_lt_seven_fourths (x : Fin 5 → ℝ) (hx : 0 < normSq5 x) :
    quad5 (ferrersH coords32 4 4 1 1 2) x < (7 / 4 : ℝ) * normSq5 x := by
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  set x3 := x 3
  set x4 := x 4
  set l0 := x0 + (-1 / 3 : ℝ) * x1 + (-1 / 3) * x2 + (-1 / 3) * x3 + (-1 / 9) * x4
  set l1 := x1 + (-1 / 2 : ℝ) * x2 + (-1 / 4) * x3 + (-5 / 12) * x4
  set l2 := x2 + (-1 / 2 : ℝ) * x3 + (-1 / 2) * x4
  set l3 := x3 + (-17 / 18 : ℝ) * x4
  have hgap :
      (7 / 4 : ℝ) * normSq5 x - quad5 (ferrersH coords32 4 4 1 1 2) x =
        (9 / 8 : ℝ) * l0 ^ 2 + 1 * l1 ^ 2 + (3 / 4) * l2 ^ 2 + (3 / 4) * l3 ^ 2 +
          (35 / 432) * x4 ^ 2 := by
    unfold quad5 normSq5 ferrersH coords32
    simp only [Fin.sum_univ_five]
    norm_num
    dsimp only [l0, l1, l2, l3]
    ring
  by_contra hnot
  have hle : (7 / 4 : ℝ) * normSq5 x ≤ quad5 (ferrersH coords32 4 4 1 1 2) x := le_of_not_gt hnot
  have hsum_le : (9 / 8 : ℝ) * l0 ^ 2 + 1 * l1 ^ 2 + (3 / 4) * l2 ^ 2 + (3 / 4) * l3 ^ 2 +
      (35 / 432) * x4 ^ 2 ≤ 0 := by linarith
  rcases pos_sos5 _ _ _ _ _ l0 l1 l2 l3 x4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsum_le with ⟨hl0, hl1, hl2, hl3, hx4⟩
  have hx3 : x3 = 0 := by dsimp only [l3] at hl3; linarith
  have hx2 : x2 = 0 := by dsimp only [l2] at hl2; linarith
  have hx1 : x1 = 0 := by dsimp only [l1] at hl1; linarith
  have hx0 : x0 = 0 := by dsimp only [l0] at hl0; linarith
  unfold normSq5 at hx
  simp only [Fin.sum_univ_five] at hx
  have hzero : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 0 := by
    rw [hx0, hx1, hx2, hx3, hx4]; norm_num
  linarith

/-- Section 2 exact spectral bound for shape `(3, 1, 1)` on `(a, d, u, t, v) = (4, 4, 1, 1, 2)`:
`xᵀ H_{(3,1,1)} x ≤ (7/4) ‖x‖²`. -/
theorem fourQubit_H311_rayleigh_le_seven_fourths (x : Fin 5 → ℝ) :
    quad5 (ferrersH coords311 4 4 1 1 2) x ≤ (7 / 4 : ℝ) * normSq5 x := by
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  set x3 := x 3
  set x4 := x 4
  set l0 := x0 + (-1 / 3 : ℝ) * x1 + (-1 / 3) * x2 + (-1 / 3) * x3 + (-1 / 3) * x4
  set l1 := x1 + (-1 / 2 : ℝ) * x2 + (-1 / 4) * x3 + (-1 / 4) * x4
  set l2 := x2 + (-1 / 2 : ℝ) * x3 + (-1 / 2) * x4
  set l3 := x3 - x4
  have hgap :
      (7 / 4 : ℝ) * normSq5 x - quad5 (ferrersH coords311 4 4 1 1 2) x =
        (9 / 8 : ℝ) * l0 ^ 2 + 1 * l1 ^ 2 + (3 / 4) * l2 ^ 2 + (3 / 4) * l3 ^ 2 := by
    unfold quad5 normSq5 ferrersH coords311
    simp only [Fin.sum_univ_five]
    norm_num
    dsimp only [l0, l1, l2, l3]
    ring
  have hnonneg : 0 ≤ (9 / 8 : ℝ) * l0 ^ 2 + 1 * l1 ^ 2 + (3 / 4) * l2 ^ 2 + (3 / 4) * l3 ^ 2 := by
    positivity
  linarith

/-- Rational bracket for the four-qubit support value: `7/4 < 1 + √3 / 2 < 1867 / 1000`. -/
theorem fourQubit_support_lt_rational :
    (7 / 4 : ℝ) < 1 + Real.sqrt 3 / 2 ∧
    1 + Real.sqrt 3 / 2 < (1867 / 1000 : ℝ) := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- Moments of a normalized `(4, 1)` rank-5 diagonal state `(x, y, y, y, z)` on `(a, d)`. -/
noncomputable def shape41Moments (a d x y z : ℝ) : ℝ × ℝ × ℝ :=
  let N := x ^ 2 + 3 * y ^ 2 + z ^ 2
  (((x + z) ^ 2 + 3 * y ^ 2) / (a * N),
   ((x + 3 * y) ^ 2 + z ^ 2) / (d * N),
   (x + 3 * y + z) ^ 2 / (a * d * N))

/-- Section 2 target violation and pairwise rank-5 domination:
`(q_0, p_0, b_0) = (13/40, 187/200, 2431/8000)` has global Bell lower bound 5,
strictly violates `q + p + 2b ≤ 1 + √3/2 < 1867/1000`, yet is coordinatewise dominated
on each pair `(q, p)`, `(q, b)`, `(p, b)` by an explicit `(4, 1)` rank-5 diagonal state. -/
theorem fourQubit_target_violation_and_pairwise_domination :
    let q0 : ℝ := 13 / 40
    let p0 : ℝ := 187 / 200
    let b0 : ℝ := 2431 / 8000
    b0 = q0 * p0 ∧
    4 < 16 * b0 ∧ 16 * b0 < 5 ∧
    (1867 / 1000 : ℝ) < q0 + p0 + 2 * b0 ∧
    shape41Moments 4 4 6 5 3 = (13 / 40, 15 / 16, 3 / 10) ∧
    (q0 ≤ 13 / 40 ∧ p0 ≤ 15 / 16) ∧
    shape41Moments 4 4 1 1 1 = (7 / 20, 17 / 20, 5 / 16) ∧
    (q0 ≤ 7 / 20 ∧ b0 ≤ 5 / 16) ∧
    shape41Moments 4 4 13 13 8 = (237 / 740, 173 / 185, 45 / 148) ∧
    (p0 ≤ 173 / 185 ∧ b0 ≤ 45 / 148) := by
  unfold shape41Moments
  norm_num

/-- Corollary 2 — Exact four-qubit heterogeneous open box of Schmidt number 6:
for `F₁ ∈ [0.51000, 0.51001]`, `F₂ ∈ [0.6371, 0.6372]`, `F₃, F₄ ∈ [0.96693, 0.96695]`,
the grouped moments `(q, p, b) = (F₁ F₂, F₃ F₄, q p)` satisfy:
(1) `q ≤ 13/40`, `p ≤ 187/200`, `b ≤ 2431/8000` (all three pairwise rank-5 tests pass),
(2) `1 + √3/2 < 1867/1000 < 93364901/50000000 ≤ q + p + 2b` (rank 5 excluded),
(3) `4 < 16b < 5` (global Bell lower bound is 5),
(4) `F₁ F₃ ≤ 986308339/2000000000 < 1/2` (rank ≤ 2 on pair `(1, 3)`), and
(5) `(F₂ - 1/2)² + (F₄ - 1/2)² ≤ 94746457/400000000 < 1/4` (rank ≤ 3 on pair `(2, 4)`). -/
theorem fourQubit_open_box_cor (F₁ F₂ F₃ F₄ : ℝ)
    (h1l : (51000 / 100000 : ℝ) ≤ F₁) (h1u : F₁ ≤ 51001 / 100000)
    (h2l : (6371 / 10000 : ℝ) ≤ F₂) (h2u : F₂ ≤ 6372 / 10000)
    (h3l : (96693 / 100000 : ℝ) ≤ F₃) (h3u : F₃ ≤ 96695 / 100000)
    (h4l : (96693 / 100000 : ℝ) ≤ F₄) (h4u : F₄ ≤ 96695 / 100000) :
    let q := F₁ * F₂
    let p := F₃ * F₄
    let b := q * p
    q ≤ 13 / 40 ∧ p ≤ 187 / 200 ∧ b ≤ 2431 / 8000 ∧
    (93364901 / 50000000 : ℝ) ≤ q + p + 2 * b ∧
    (1867 / 1000 : ℝ) < q + p + 2 * b ∧
    4 < 16 * b ∧ 16 * b < 5 ∧
    F₁ * F₃ ≤ 986308339 / 2000000000 ∧ F₁ * F₃ < 1 / 2 ∧
    (F₂ - 1 / 2) ^ 2 + (F₄ - 1 / 2) ^ 2 ≤ 94746457 / 400000000 ∧
    (F₂ - 1 / 2) ^ 2 + (F₄ - 1 / 2) ^ 2 < 1 / 4 := by
  intro q p b
  have hq_lo : (51000 / 100000 : ℝ) * (6371 / 10000) ≤ q :=
    mul_le_mul h1l h2l (by norm_num) (by linarith)
  have hq_hi : q ≤ (51001 / 100000 : ℝ) * (6372 / 10000) :=
    mul_le_mul h1u h2u (by linarith) (by norm_num)
  have hp_lo : (96693 / 100000 : ℝ) * (96693 / 100000) ≤ p :=
    mul_le_mul h3l h4l (by norm_num) (by linarith)
  have hp_hi : p ≤ (96695 / 100000 : ℝ) * (96695 / 100000) :=
    mul_le_mul h3u h4u (by linarith) (by norm_num)
  have hb_lo : ((51000 / 100000 : ℝ) * (6371 / 10000)) * ((96693 / 100000) * (96693 / 100000)) ≤ b :=
    mul_le_mul hq_lo hp_lo (by norm_num) (by linarith)
  have hb_hi : b ≤ ((51001 / 100000 : ℝ) * (6372 / 10000)) * ((96695 / 100000) * (96695 / 100000)) :=
    mul_le_mul hq_hi hp_hi (by linarith) (by norm_num)
  have h13_hi : F₁ * F₃ ≤ (51001 / 100000 : ℝ) * (96695 / 100000) :=
    mul_le_mul h1u h3u (by linarith) (by norm_num)
  have h2sq : (F₂ - 1 / 2) ^ 2 ≤ (6372 / 10000 - 1 / 2 : ℝ) ^ 2 := by nlinarith
  have h4sq : (F₄ - 1 / 2) ^ 2 ≤ (96695 / 100000 - 1 / 2 : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-- Section 3 strict spectral bound for shape `(4, 1)` on `(a, d, u, t, v) = (2, 4, 1, 1, 1)`:
`xᵀ H^{(2,4)}_{(4,1)} x < (4411 / 2000) ‖x‖²` for every nonzero `x`. -/
theorem dim2x4_H41_rayleigh_lt_bound (x : Fin 5 → ℝ) (hx : 0 < normSq5 x) :
    quad5 (ferrersH coords41 2 4 1 1 1) x < (4411 / 2000 : ℝ) * normSq5 x := by
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  set x3 := x 3
  set x4 := x 4
  set l0 := x0 + (-250 / 887 : ℝ) * x1 + (-250 / 887) * x2 + (-250 / 887) * x3 + (-1250 / 2661) * x4
  set l1 := x1 + (-250 / 637 : ℝ) * x2 + (-250 / 637) * x3 + (-534250 / 2172807) * x4
  set l2 := x2 + (-250 / 387 : ℝ) * x3 + (-534250 / 1320057) * x4
  set l3 := x3 + (-534250 / 467307 : ℝ) * x4
  have hgap :
      (4411 / 2000 : ℝ) * normSq5 x - quad5 (ferrersH coords41 2 4 1 1 1) x =
        (2661 / 2000 : ℝ) * l0 ^ 2 + (2172807 / 1774000) * l1 ^ 2 +
        (1320057 / 1274000) * l2 ^ 2 + (51923 / 86000) * l3 ^ 2 +
        (417103 / 103846000) * x4 ^ 2 := by
    unfold quad5 normSq5 ferrersH coords41
    simp only [Fin.sum_univ_five]
    norm_num
    dsimp only [l0, l1, l2, l3]
    ring
  by_contra hnot
  have hle : (4411 / 2000 : ℝ) * normSq5 x ≤ quad5 (ferrersH coords41 2 4 1 1 1) x := le_of_not_gt hnot
  have hsum_le :
      (2661 / 2000 : ℝ) * l0 ^ 2 + (2172807 / 1774000) * l1 ^ 2 +
      (1320057 / 1274000) * l2 ^ 2 + (51923 / 86000) * l3 ^ 2 +
      (417103 / 103846000) * x4 ^ 2 ≤ 0 := by linarith
  rcases pos_sos5 _ _ _ _ _ l0 l1 l2 l3 x4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsum_le with ⟨hl0, hl1, hl2, hl3, hx4⟩
  have hx3 : x3 = 0 := by dsimp only [l3] at hl3; linarith
  have hx2 : x2 = 0 := by dsimp only [l2] at hl2; linarith
  have hx1 : x1 = 0 := by dsimp only [l1] at hl1; linarith
  have hx0 : x0 = 0 := by dsimp only [l0] at hl0; linarith
  unfold normSq5 at hx
  simp only [Fin.sum_univ_five] at hx
  have hzero : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 0 := by
    rw [hx0, hx1, hx2, hx3, hx4]; norm_num
  linarith

/-- Section 3 strict spectral bound for shape `(3, 2)` on `(a, d, u, t, v) = (2, 4, 1, 1, 1)`:
`xᵀ H^{(2,4)}_{(3,2)} x < (4411 / 2000) ‖x‖²` for every nonzero `x`. -/
theorem dim2x4_H32_rayleigh_lt_bound (x : Fin 5 → ℝ) (hx : 0 < normSq5 x) :
    quad5 (ferrersH coords32 2 4 1 1 1) x < (4411 / 2000 : ℝ) * normSq5 x := by
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  set x3 := x 3
  set x4 := x 4
  set l0 := x0 + (-250 / 887 : ℝ) * x1 + (-250 / 887) * x2 + (-1250 / 2661) * x3 + (-250 / 2661) * x4
  set l1 := x1 + (-250 / 637 : ℝ) * x2 + (-534250 / 2172807) * x3 + (-1171250 / 2172807) * x4
  set l2 := x2 + (-534250 / 1320057 : ℝ) * x3 + (-534250 / 1320057) * x4
  set l3 := x3 + (-2021730250 / 2093984177 : ℝ) * x4
  have hgap :
      (4411 / 2000 : ℝ) * normSq5 x - quad5 (ferrersH coords32 2 4 1 1 1) x =
        (2661 / 2000 : ℝ) * l0 ^ 2 + (2172807 / 1774000) * l1 ^ 2 +
        (1320057 / 1274000) * l2 ^ 2 + (2093984177 / 2640114000) * l3 ^ 2 +
        (768414805584767 / 14285160055494000) * x4 ^ 2 := by
    unfold quad5 normSq5 ferrersH coords32
    simp only [Fin.sum_univ_five]
    norm_num
    dsimp only [l0, l1, l2, l3]
    ring
  by_contra hnot
  have hle : (4411 / 2000 : ℝ) * normSq5 x ≤ quad5 (ferrersH coords32 2 4 1 1 1) x := le_of_not_gt hnot
  have hsum_le :
      (2661 / 2000 : ℝ) * l0 ^ 2 + (2172807 / 1774000) * l1 ^ 2 +
      (1320057 / 1274000) * l2 ^ 2 + (2093984177 / 2640114000) * l3 ^ 2 +
      (768414805584767 / 14285160055494000) * x4 ^ 2 ≤ 0 := by linarith
  rcases pos_sos5 _ _ _ _ _ l0 l1 l2 l3 x4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsum_le with ⟨hl0, hl1, hl2, hl3, hx4⟩
  have hx3 : x3 = 0 := by dsimp only [l3] at hl3; linarith
  have hx2 : x2 = 0 := by dsimp only [l2] at hl2; linarith
  have hx1 : x1 = 0 := by dsimp only [l1] at hl1; linarith
  have hx0 : x0 = 0 := by dsimp only [l0] at hl0; linarith
  unfold normSq5 at hx
  simp only [Fin.sum_univ_five] at hx
  have hzero : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 0 := by
    rw [hx0, hx1, hx2, hx3, hx4]; norm_num
  linarith

/-- Section 3 target `(407/600, 91/100, 37037/60000)` violation, pairwise rank-5 domination,
and three-qubit quarter-disk upper bound `(q - 1/2)² + (√p - 1/2)² < 1/4`. -/
theorem dim2x4_target_violation_pairwise_and_upper :
    let q : ℝ := 407 / 600
    let p : ℝ := 91 / 100
    let b : ℝ := 37037 / 60000
    b = q * p ∧
    4 < 8 * b ∧ 8 * b < 5 ∧
    (4411 / 2000 : ℝ) < q + p + b ∧
    shape41Moments 2 4 14 10 7 = (741 / 1090, 397 / 436, 2601 / 4360) ∧
    (q ≤ 741 / 1090 ∧ p ≤ 397 / 436) ∧
    shape41Moments 2 4 1 1 1 = (7 / 10, 17 / 20, 5 / 8) ∧
    (q ≤ 7 / 10 ∧ b ≤ 5 / 8) ∧
    shape41Moments 2 4 19 19 14 = (543 / 820, 1493 / 1640, 405 / 656) ∧
    (p ≤ 1493 / 1640 ∧ b ≤ 405 / 656) ∧
    (q - 1 / 2) ^ 2 + (Real.sqrt p - 1 / 2) ^ 2 < 1 / 4 := by
  have hsqrt_sq : (Real.sqrt (91 / 100 : ℝ)) ^ 2 = 91 / 100 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (91 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lo : (1 / 2 : ℝ) < Real.sqrt (91 / 100 : ℝ) := by nlinarith
  have hsqrt_hi : Real.sqrt (91 / 100 : ℝ) < 954 / 1000 := by nlinarith
  have hdisk : ((407 / 600 : ℝ) - 1 / 2) ^ 2 + (Real.sqrt (91 / 100 : ℝ) - 1 / 2) ^ 2 < 1 / 4 := by
    nlinarith
  unfold shape41Moments
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩,
    hdisk⟩

end IsotropicZeroErrorSchmidt.PositiveBellGrid

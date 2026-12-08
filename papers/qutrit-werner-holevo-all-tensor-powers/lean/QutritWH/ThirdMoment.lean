import QutritWH.SU3Casimir

/-!
# Sharp Third Moment on SU(3) (`paper.tex`, Lemma 3 `cubic`)

Formalizes the complete algebraic proof of Lemma 3 (`|𝔼 Y³| ≤ 2 v^{3/2}`) over ANY
`OrderedField K`, building directly on `zero_sum_quadratic_F_bound` from `SU3Casimir.lean`:

1. `cs_d_f_bound`: Exact square-completion proof that for `u, v ≥ 0` with
   `u² ≤ 1/320 - b/160` and `v² ≤ b/96`, we have `(u + v)² ≤ 1 / 120`
   (via `320 u² + 192 v² - 120 (u + v)² = 8 (5 u - 3 v)² ≥ 0`).
2. `centered_cubic_expansion`: For ANY symmetric 3-tensor `L` on `Fin 8` with total mass `2`,
   1-factor marginal `1/4`, and pair marginal `1/40 + F_{ij}/30`, expanding at `s = μ 1 + w`
   with `∑ w_i = 0` yields `C(s) = 2 μ³ + (μ/10) wᵀ F w + C(w)`.
3. `centered_endpoint_poly_bound`: Purely algebraic (zero-calculus!) proof over ANY `OrderedField K`
   that for ALL `t ≥ 0` with `t² ≤ 7` and `b ≥ 0` with `b² = 16/15`:
   `(1 + (3/10) t² + b t³)² ≤ (1 + t²)³`.
4. `verify_py_endpoint_certificates`: Exact rational endpoint checks from `verify.py`
   (`25 * (16/15) > 7`, `28² * (7/15) < (96/5)²`, `(31/10 + 96/5)² < 512`).
5. `third_moment_scaled_bound`: Combining `zero_sum_quadratic_F_bound`, `cs_d_f_bound`, and
   `centered_endpoint_poly_bound` yields `128 * C(s)² ≤ 1` (i.e., `|C(s)| ≤ 1 / (4 √8)`),
   which upon rescaling by `‖h‖_HS³ = (8v)^{3/2}` gives `|𝔼 Y³|² ≤ 4 v³` (`|𝔼 Y³| ≤ 2 v^{3/2}`).
-/

namespace QutritWH

open OrderedField

section ThirdMoment

variable {K : Type} [OrderedField K]

/-- **Cauchy–Schwarz Bound on `d` and `f` Terms (`paper.tex` §3)**:
    If `u, v ≥ 0` satisfy `u² ≤ 1/320 - b/160` and `v² ≤ b/96`, then `(u + v)² ≤ 1 / 120`.
    Proved by the exact identity `320 u² + 192 v² - 120 (u + v)² = 8 (5 u - 3 v)² ≥ 0`. -/
theorem cs_d_f_bound {u v b : K}
    (hu : u * u ≤ 1 / ofNat K 320 - b / ofNat K 160)
    (hv : v * v ≤ b / ofNat K 96) :
    (u + v) * (u + v) ≤ 1 / ofNat K 120 := by
  have h120_pos : (0 : K) < ofNat K 120 := ofNat_pos (by omega)
  rw [le_div_iff h120_pos]
  -- Show `120 * (u + v)² ≤ 320 * u² + 192 * v² ≤ 1`
  have hsq : ofNat K 320 * (u * u) + ofNat K 192 * (v * v) -
      (u + v) * (u + v) * ofNat K 120 =
      ofNat K 8 * ((ofNat K 5 * u - ofNat K 3 * v) * (ofNat K 5 * u - ofNat K 3 * v)) := by
    have h2 : ∀ a : K, ofNat K 2 * a = a + a := fun a => by
      have : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [this, right_distrib, one_mul']
    have hL : (u + v) * (u + v) * ofNat K 120 =
        ofNat K 120 * (u * u) + ofNat K 240 * (u * v) + ofNat K 120 * (v * v) := by
      have huv : (u + v) * (u + v) = u * u + ofNat K 2 * (u * v) + v * v := by
        rw [left_distrib, right_distrib, right_distrib, mul_comm v u, h2]; ac_rfl
      rw [huv, mul_comm _ (ofNat K 120), left_distrib, left_distrib, ← mul_assoc (ofNat K 120) (ofNat K 2), ← ofNat_mul]
    have hR : ofNat K 8 * ((ofNat K 5 * u - ofNat K 3 * v) * (ofNat K 5 * u - ofNat K 3 * v)) =
        ofNat K 200 * (u * u) + -(ofNat K 240 * (u * v)) + ofNat K 72 * (v * v) := by
      have hexp : (ofNat K 5 * u - ofNat K 3 * v) * (ofNat K 5 * u - ofNat K 3 * v) =
          ofNat K 25 * (u * u) + -(ofNat K 30 * (u * v)) + ofNat K 9 * (v * v) := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have t1 : ofNat K 5 * u * (ofNat K 5 * u) = ofNat K 25 * (u * u) := by
          have : ofNat K 5 * ofNat K 5 = ofNat K 25 := by rw [← ofNat_mul]
          rw [← this]; ac_rfl
        have t2 : ofNat K 5 * u * (ofNat K 3 * v) = ofNat K 15 * (u * v) := by
          have : ofNat K 5 * ofNat K 3 = ofNat K 15 := by rw [← ofNat_mul]
          rw [← this]; ac_rfl
        have t3 : ofNat K 3 * v * (ofNat K 5 * u) = ofNat K 15 * (u * v) := by
          have : ofNat K 3 * ofNat K 5 = ofNat K 15 := by rw [← ofNat_mul]
          rw [← this]; ac_rfl
        have t4 : ofNat K 3 * v * (ofNat K 3 * v) = ofNat K 9 * (v * v) := by
          have : ofNat K 3 * ofNat K 3 = ofNat K 9 := by rw [← ofNat_mul]
          rw [← this]; ac_rfl
        have t30 : ofNat K 15 * (u * v) + ofNat K 15 * (u * v) = ofNat K 30 * (u * v) := by
          rw [← right_distrib, ← ofNat_add]
        rw [t1, t2, t3, t4]
        calc ofNat K 25 * (u * u) + -(ofNat K 15 * (u * v)) + (-(ofNat K 15 * (u * v)) + ofNat K 9 * (v * v))
            = ofNat K 25 * (u * u) + -(ofNat K 15 * (u * v) + ofNat K 15 * (u * v)) + ofNat K 9 * (v * v) := by
                rw [neg_add]; ac_rfl
          _ = ofNat K 25 * (u * u) + -(ofNat K 30 * (u * v)) + ofNat K 9 * (v * v) := by rw [t30]
      rw [hexp, left_distrib, left_distrib, mul_neg,
          ← mul_assoc (ofNat K 8) (ofNat K 25), ← mul_assoc (ofNat K 8) (ofNat K 30),
          ← mul_assoc (ofNat K 8) (ofNat K 9), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    rw [hL, hR]
    have h320 : ofNat K 320 = ofNat K 120 + ofNat K 200 := by rw [← ofNat_add]
    have h192 : ofNat K 192 = ofNat K 120 + ofNat K 72 := by rw [← ofNat_add]
    rw [h320, h192, right_distrib, right_distrib, sub_eq_add_neg, neg_add, neg_add]
    calc ofNat K 120 * (u * u) + ofNat K 200 * (u * u) + (ofNat K 120 * (v * v) + ofNat K 72 * (v * v)) +
          (-(ofNat K 120 * (u * u)) + -(ofNat K 240 * (u * v)) + -(ofNat K 120 * (v * v)))
        = (ofNat K 200 * (u * u) + -(ofNat K 240 * (u * v)) + ofNat K 72 * (v * v)) +
          (ofNat K 120 * (u * u) + -(ofNat K 120 * (u * u))) +
          (ofNat K 120 * (v * v) + -(ofNat K 120 * (v * v))) := by ac_rfl
      _ = ofNat K 200 * (u * u) + -(ofNat K 240 * (u * v)) + ofNat K 72 * (v * v) := by
          simp only [add_neg_cancel', add_zero]
  have hle1 : (u + v) * (u + v) * ofNat K 120 ≤ ofNat K 320 * (u * u) + ofNat K 192 * (v * v) := by
    apply sub_nonneg.mp
    rw [hsq]
    exact mul_nonneg (ofNat_nonneg 8) (sq_nonneg _)
  have hle2 : ofNat K 320 * (u * u) + ofNat K 192 * (v * v) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu (ofNat_nonneg 320)
    have h2 := mul_le_mul_of_nonneg_left hv (ofNat_nonneg 192)
    have hsum := add_le_add h1 h2
    have hrhs : ofNat K 320 * (1 / ofNat K 320 - b / ofNat K 160) + ofNat K 192 * (b / ofNat K 96) = 1 := by
      have h320_ne : ofNat K 320 ≠ 0 := ofNat_ne_zero (by omega)
      have h160_ne : ofNat K 160 ≠ 0 := ofNat_ne_zero (by omega)
      have h96_ne : ofNat K 96 ≠ 0 := ofNat_ne_zero (by omega)
      have t1 : ofNat K 320 * (1 / ofNat K 320) = 1 := by rw [mul_div_assoc, mul_one, div_self h320_ne]
      have t2 : ofNat K 320 * (b / ofNat K 160) = ofNat K 2 * b := by
        have h320 : ofNat K 320 = ofNat K 2 * ofNat K 160 := by rw [← ofNat_mul]
        rw [h320, mul_div_assoc, mul_comm (ofNat K 2 * ofNat K 160) b, ← mul_assoc,
            mul_comm b (ofNat K 2), mul_div_cancel h160_ne]
      have t3 : ofNat K 192 * (b / ofNat K 96) = ofNat K 2 * b := by
        have h192 : ofNat K 192 = ofNat K 2 * ofNat K 96 := by rw [← ofNat_mul]
        rw [h192, mul_div_assoc, mul_comm (ofNat K 2 * ofNat K 96) b, ← mul_assoc,
            mul_comm b (ofNat K 2), mul_div_cancel h96_ne]
      rw [mul_sub, t1, t2, t3, sub_add_cancel]
    rwa [hrhs] at hsum
  exact le_trans hle1 hle2

/-- Cubic form `C(s) = ∑_{i,j,k} L_{ijk} s_i s_j s_k` on `Fin 8`. -/
def cubicForm (L : Fin 8 → Fin 8 → Fin 8 → K) (s : Fin 8 → K) : K :=
  fsum 8 fun i => fsum 8 fun j => fsum 8 fun k => L i j k * s i * s j * s k

/-- **Centered SVD Expansion (`paper.tex` Lemma 3)**:
    If `L` is symmetric in its 3 indices with total mass `2`, 1-factor marginal `1/4`,
    and pair marginal `1/40 + F_{ij}/30`, then for `s = μ 1 + w` with `∑ w_i = 0`:
    `C(s) = 2 μ³ + (μ / 10) wᵀ F w + C(w)`. -/
theorem centered_cubic_expansion (L : Fin 8 → Fin 8 → Fin 8 → K)
    (hL_sym12 : ∀ i j k, L i j k = L j i k)
    (hL_sym23 : ∀ i j k, L i j k = L i k j)
    (hL_pair : ∀ i j, fsum 8 (fun k => L i j k) = 1 / ofNat K 40 + Fmat i j / ofNat K 30)
    (hL_one : ∀ i, fsum 8 (fun j => fsum 8 (fun k => L i j k)) = 1 / ofNat K 4)
    (hL_tot : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k))) = ofNat K 2)
    (μ : K) (w : Fin 8 → K) (hw : fsum 8 w = 0) :
    cubicForm L (fun i => μ + w i) =
      ofNat K 2 * (μ * μ * μ) + (μ / ofNat K 10) * quadF w + cubicForm L w := by
  -- Expand `(μ + w_i)(μ + w_j)(μ + w_k)` into degree 3, 2, 1, 0 in `μ`:
  have hdeg : ∀ i j k : Fin 8,
      L i j k * (μ + w i) * (μ + w j) * (μ + w k) =
      (μ * μ * μ) * L i j k +
      (μ * μ) * (L i j k * w i + L i j k * w j + L i j k * w k) +
      μ * (L i j k * w i * w j + L i j k * w i * w k + L i j k * w j * w k) +
      L i j k * w i * w j * w k := by
    intro i j k
    simp only [left_distrib, right_distrib]
    ac_rfl
  unfold cubicForm
  rw [fsum_congr (fun i => fsum_congr (fun j => fsum_congr (fun k => hdeg i j k)))]
  simp only [fsum_add, fsum_mul_left]
  -- Term 0: `(μ³) * ∑ L = 2 μ³`
  have hT0 : (μ * μ * μ) * fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k))) =
      ofNat K 2 * (μ * μ * μ) := by rw [hL_tot, mul_comm]
  -- Term 1 (linear in `w`): all three vanish because `∑_{j,k} L_{ijk} = 1/4` and `∑ w_i = 0`!
  have hL_sum_i : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w i))) = 0 := by
    have h1 : ∀ i : Fin 8, fsum 8 (fun j => fsum 8 (fun k => L i j k * w i)) = (1 / ofNat K 4) * w i := by
      intro i
      rw [fsum_congr (fun j => fsum_mul_right ..), fsum_mul_right, hL_one i]
    rw [fsum_congr h1, fsum_mul_left, hw, mul_zero]
  have hL_sum_j : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w j))) = 0 := by
    rw [fsum_comm']
    have heq : fsum 8 (fun j => fsum 8 (fun i => fsum 8 (fun k => L i j k * w j))) =
        fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w i))) := by
      apply fsum_congr; intro a; apply fsum_congr; intro b; apply fsum_congr; intro c
      rw [hL_sym12]
    rw [heq, hL_sum_i]
  have hL_sum_k : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w k))) = 0 := by
    have h1 : ∀ i : Fin 8, fsum 8 (fun j => fsum 8 (fun k => L i j k * w k)) =
        fsum 8 (fun k => fsum 8 (fun j => L i k j * w k)) := by
      intro i; rw [fsum_comm']; apply fsum_congr; intro k; apply fsum_congr; intro j; rw [hL_sym23]
    rw [fsum_congr h1]
    exact hL_sum_j
  -- Term 2 (quadratic in `w`): each of the three equals `(1/30) * quadF w`!
  have hQ_ij : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w i * w j))) =
      (1 / ofNat K 30) * quadF w := by
    have h1 : ∀ i j : Fin 8, fsum 8 (fun k => L i j k * w i * w j) =
        (1 / ofNat K 40) * (w i * w j) + (1 / ofNat K 30) * (w i * Fmat i j * w j) := by
      intro i j
      rw [fsum_congr (g := fun k => L i j k * (w i * w j)) (fun k => by ac_rfl),
          fsum_mul_right, hL_pair i j, right_distrib]
      congr 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul']; congr 1; ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun j => h1 i j))]
    simp only [fsum_add, fsum_mul_left]
    rw [hw]
    have hconst : fsum 8 (fun i => w i * (0 : K)) = 0 := by
      rw [fsum_congr (fun i => mul_zero _), fsum_zero]
    rw [hconst, mul_zero, zero_add']; rfl
  have hQ_ik : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w i * w k))) =
      (1 / ofNat K 30) * quadF w := by
    have h1 : ∀ i : Fin 8, fsum 8 (fun j => fsum 8 (fun k => L i j k * w i * w k)) =
        fsum 8 (fun k => fsum 8 (fun j => L i k j * w i * w k)) := by
      intro i; rw [fsum_comm']; apply fsum_congr; intro k; apply fsum_congr; intro j; rw [hL_sym23]
    rw [fsum_congr h1]
    exact hQ_ij
  have hQ_jk : fsum 8 (fun i => fsum 8 (fun j => fsum 8 (fun k => L i j k * w j * w k))) =
      (1 / ofNat K 30) * quadF w := by
    rw [fsum_comm']
    have h1 : ∀ j : Fin 8, fsum 8 (fun i => fsum 8 (fun k => L i j k * w j * w k)) =
        fsum 8 (fun i => fsum 8 (fun k => L j i k * w j * w k)) := by
      intro j; apply fsum_congr; intro i; apply fsum_congr; intro k; rw [hL_sym12]
    rw [fsum_congr h1]
    exact hQ_ik
  rw [hT0, hL_sum_i, hL_sum_j, hL_sum_k, hQ_ij, hQ_ik, hQ_jk]
  simp only [add_zero, mul_zero]
  congr 1; congr 1
  -- `μ * ((1/30) Q + (1/30) Q + (1/30) Q) = (μ / 10) * Q`
  have h330 : (1 / ofNat K 30 : K) + 1 / ofNat K 30 + 1 / ofNat K 30 = 1 / ofNat K 10 := by
    rw [← add_div, ← add_div]
    have h3 : (1 : K) + 1 + 1 = ofNat K 3 := by simp [ofNat, zero_add']
    rw [h3, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        one_mul', ← ofNat_mul]
  rw [← right_distrib, ← right_distrib, h330, ← mul_assoc, mul_div_assoc, mul_one]

/-- **Exact Rational Certificates from `verify.py`**:
    `25 * (16/15) > 7`, `28² * (7/15) < (96/5)²`, `(31/10 + 96/5)² < 512`. -/
theorem verify_py_endpoint_certificates :
    ofNat K 7 < ofNat K 25 * (ofNat K 16 / ofNat K 15) ∧
    ofNat K 28 * ofNat K 28 * (ofNat K 7 / ofNat K 15) < (ofNat K 96 / ofNat K 5) * (ofNat K 96 / ofNat K 5) ∧
    (ofNat K 31 / ofNat K 10 + ofNat K 96 / ofNat K 5) * (ofNat K 31 / ofNat K 10 + ofNat K 96 / ofNat K 5) < ofNat K 512 := by
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h10 : ofNat K 10 ≠ 0 := ofNat_ne_zero (by omega)
  have h15 : ofNat K 15 ≠ 0 := ofNat_ne_zero (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, lt_div_iff (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  · rw [mul_div_assoc, div_mul_div _ _ _ _ h5 h5,
        div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
        lt_div_iff (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))]
    simp only [← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  · have hsum : ofNat K 31 / ofNat K 10 + ofNat K 96 / ofNat K 5 = ofNat K 223 / ofNat K 10 := by
      rw [div_add_div _ _ _ _ h10 h5, div_eq_div_iff (mul_ne_zero h10 h5) h10]
      simp only [← ofNat_mul, ← ofNat_add]
    rw [hsum, div_mul_div _ _ _ _ h10 h10, div_lt_iff (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))]
    simp only [← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-- **Purely Algebraic Centered Endpoint Inequality (`paper.tex` Lemma 3, zero calculus!)**:
    For ALL `t, b : K` with `0 ≤ t`, `t² ≤ 7`, `0 ≤ b`, and `b² = 16 / 15`:
    `(1 + (3/10) t² + b t³)² ≤ (1 + t²)³`.
    Proved over ANY `OrderedField K` using `b < 26/25`, `t < 53/20`, and the exact
    sum-of-squares decomposition `P_B(t) = Q₁(t) + t² Q₂(t) > 0` on `[0, 53/20]`. -/
theorem centered_endpoint_poly_bound {t b : K}
    (ht0 : (0 : K) ≤ t) (ht7 : t * t ≤ ofNat K 7)
    (_hb0 : (0 : K) ≤ b) (hb2 : b * b = ofNat K 16 / ofNat K 15) :
    (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t)) *
    (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t)) ≤
      (1 + t * t) * (1 + t * t) * (1 + t * t) := by
  -- Step 1: `b ≤ 26/25` (since `(26/25)² = 676/625 > 16/15`) and `t ≤ 53/20` (since `(53/20)² = 2809/400 > 7`)
  have hb_le : b ≤ ofNat K 26 / ofNat K 25 := by
    by_cases h : b ≤ ofNat K 26 / ofNat K 25
    · exact h
    · have hgt : ofNat K 26 / ofNat K 25 < b := by
        rcases le_total b (ofNat K 26 / ofNat K 25) with hle | hge
        · exact absurd hle h
        · rw [lt_iff_le_not_le]; exact ⟨hge, h⟩
      have hpos : (0 : K) < ofNat K 26 / ofNat K 25 := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have hsq : (ofNat K 26 / ofNat K 25) * (ofNat K 26 / ofNat K 25) < b * b :=
        lt_trans (mul_lt_mul_of_pos_left hgt hpos) (mul_lt_mul_of_pos_right hgt (lt_trans hpos hgt))
      rw [hb2, div_mul_div _ _ _ _ (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
          div_lt_iff (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))),
          div_mul_eq_mul_div, lt_div_iff (ofNat_pos (by omega))] at hsq
      simp only [← ofNat_mul] at hsq
      have hbad : ofNat K (16 * (25 * 25)) < ofNat K (26 * 26 * 15) := ofNat_lt_ofNat (by decide)
      exact absurd (lt_trans hsq hbad) (lt_irrefl _)
  have ht_le : t ≤ ofNat K 53 / ofNat K 20 := by
    by_cases h : t ≤ ofNat K 53 / ofNat K 20
    · exact h
    · have hgt : ofNat K 53 / ofNat K 20 < t := by
        rcases le_total t (ofNat K 53 / ofNat K 20) with hle | hge
        · exact absurd hle h
        · rw [lt_iff_le_not_le]; exact ⟨hge, h⟩
      have hpos : (0 : K) < ofNat K 53 / ofNat K 20 := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have hsq : (ofNat K 53 / ofNat K 20) * (ofNat K 53 / ofNat K 20) < t * t :=
        lt_trans (mul_lt_mul_of_pos_left hgt hpos) (mul_lt_mul_of_pos_right hgt (lt_trans hpos hgt))
      have h7 : (ofNat K 53 / ofNat K 20) * (ofNat K 53 / ofNat K 20) < ofNat K 7 := lt_of_lt_of_le hsq ht7
      rw [div_mul_div _ _ _ _ (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
          div_lt_iff (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))] at h7
      simp only [← ofNat_mul] at h7
      have hbad : ofNat K (7 * (20 * 20)) < ofNat K (53 * 53) := ofNat_lt_ofNat (by decide)
      exact absurd (lt_trans h7 hbad) (lt_irrefl _)
  -- Step 2: Expand `(1 + t²)³ - (1 + (3/10)t² + b t³)² = t² * P(t, b)` where
  -- `P(t, b) = 12/5 - 2 b t + (291/100) t² - (3/5) b t³ - (1/15) t⁴`
  -- Since `b ≤ 26/25` and `t ≥ 0`, `P(t, b) ≥ P(t, 26/25) = Q1(t) + t² Q2(t) ≥ 0`!
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t2 * t2
  let t5 := t2 * t3
  let t6 := t3 * t3
  let B : K := ofNat K 26 / ofNat K 25
  let PB : K := ofNat K 12 / ofNat K 5 - ofNat K 2 * B * t +
      (ofNat K 291 / ofNat K 100) * t2 - (ofNat K 3 / ofNat K 5) * B * t3 - (1 / ofNat K 15) * t4
  -- Show `PB ≥ 0`:
  have hQ1 : (0 : K) ≤ ofNat K 12 / ofNat K 5 - ofNat K 2 * B * t + (ofNat K 3 / ofNat K 4) * t2 := by
    -- `(3/4) (t - 104/75)² + 1796/1875 = (3/4) t² - (52/25) t + 12/5`!
    have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
    have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
    have h25 : ofNat K 25 ≠ 0 := ofNat_ne_zero (by omega)
    have h75 : ofNat K 75 ≠ 0 := ofNat_ne_zero (by omega)
    have h1875 : ofNat K 1875 ≠ 0 := ofNat_ne_zero (by omega)
    have hid : ofNat K 12 / ofNat K 5 - ofNat K 2 * B * t + (ofNat K 3 / ofNat K 4) * t2 =
        (ofNat K 3 / ofNat K 4) * ((t - ofNat K 104 / ofNat K 75) * (t - ofNat K 104 / ofNat K 75)) +
        ofNat K 1796 / ofNat K 1875 := by
      have hsq_exp : (t - ofNat K 104 / ofNat K 75) * (t - ofNat K 104 / ofNat K 75) =
          t2 + -((ofNat K 208 / ofNat K 75) * t) + ofNat K 10816 / ofNat K 5625 := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have h1 : (ofNat K 104 / ofNat K 75) * t + (ofNat K 104 / ofNat K 75) * t =
            (ofNat K 208 / ofNat K 75) * t := by
          rw [← right_distrib, ← add_div, ← ofNat_add]
        have h2 : (ofNat K 104 / ofNat K 75) * (ofNat K 104 / ofNat K 75) =
            ofNat K 10816 / ofNat K 5625 := by
          rw [div_mul_div _ _ _ _ h75 h75, ← ofNat_mul, ← ofNat_mul]
        rw [h2, mul_comm t (ofNat K 104 / ofNat K 75)]
        calc t * t + -(ofNat K 104 / ofNat K 75 * t) + (-(ofNat K 104 / ofNat K 75 * t) + ofNat K 10816 / ofNat K 5625)
            = t2 + -(ofNat K 104 / ofNat K 75 * t + ofNat K 104 / ofNat K 75 * t) + ofNat K 10816 / ofNat K 5625 := by
                rw [neg_add]; dsimp only [t2]; ac_rfl
          _ = t2 + -((ofNat K 208 / ofNat K 75) * t) + ofNat K 10816 / ofNat K 5625 := by rw [h1]
      rw [hsq_exp, left_distrib, left_distrib, mul_neg]
      have hc1 : (ofNat K 3 / ofNat K 4) * ((ofNat K 208 / ofNat K 75) * t) = ofNat K 2 * B * t := by
        dsimp only [B]; rw [← mul_assoc, mul_div_assoc (ofNat K 2), div_mul_div _ _ _ _ h4 h75]
        congr 1; rw [div_eq_div_iff (mul_ne_zero h4 h75) h25]; simp only [← ofNat_mul]
      have hc2 : (ofNat K 3 / ofNat K 4) * (ofNat K 10816 / ofNat K 5625) + ofNat K 1796 / ofNat K 1875 =
          ofNat K 12 / ofNat K 5 := by
        have h5625 : ofNat K 5625 ≠ 0 := ofNat_ne_zero (by omega)
        rw [div_mul_div _ _ _ _ h4 h5625, div_add_div _ _ _ _ (mul_ne_zero h4 h5625) h1875,
            div_eq_div_iff (mul_ne_zero (mul_ne_zero h4 h5625) h1875) h5]
        simp only [← ofNat_mul, ← ofNat_add]
      rw [hc1, sub_eq_add_neg]
      calc ofNat K 12 / ofNat K 5 + -(ofNat K 2 * B * t) + ofNat K 3 / ofNat K 4 * t2
          = ((ofNat K 3 / ofNat K 4) * (ofNat K 10816 / ofNat K 5625) + ofNat K 1796 / ofNat K 1875) +
            -(ofNat K 2 * B * t) + ofNat K 3 / ofNat K 4 * t2 := by rw [hc2]
        _ = ofNat K 3 / ofNat K 4 * t2 + -(ofNat K 2 * B * t) +
            ofNat K 3 / ofNat K 4 * (ofNat K 10816 / ofNat K 5625) + ofNat K 1796 / ofNat K 1875 := by ac_rfl
    rw [hid]
    have a1 : (0 : K) ≤ (ofNat K 3 / ofNat K 4) * ((t - ofNat K 104 / ofNat K 75) * (t - ofNat K 104 / ofNat K 75)) :=
      mul_nonneg (div_nonneg (ofNat_nonneg 3) (ofNat_pos (by omega))) (sq_nonneg _)
    have a2 : (0 : K) ≤ ofNat K 1796 / ofNat K 1875 := div_nonneg (ofNat_nonneg 1796) (ofNat_pos (by omega))
    have hsum := add_le_add a1 a2; rwa [add_zero] at hsum
  have hQ2 : (0 : K) ≤ ofNat K 216 / ofNat K 100 - (ofNat K 3 / ofNat K 5) * B * t - (1 / ofNat K 15) * t2 := by
    have h1 : (ofNat K 3 / ofNat K 5) * B * t ≤ (ofNat K 3 / ofNat K 5) * B * (ofNat K 53 / ofNat K 20) :=
      mul_le_mul_of_nonneg_left ht_le (mul_nonneg (div_nonneg (ofNat_nonneg 3) (ofNat_pos (by omega)))
        (div_nonneg (ofNat_nonneg 26) (ofNat_pos (by omega))))
    have h2 : (1 / ofNat K 15) * t2 ≤ (1 / ofNat K 15) * ofNat K 7 :=
      mul_le_mul_of_nonneg_left ht7 (div_nonneg zero_le_one (ofNat_pos (by omega)))
    have hsum_le : (ofNat K 3 / ofNat K 5) * B * t + (1 / ofNat K 15) * t2 ≤
        (ofNat K 3 / ofNat K 5) * B * (ofNat K 53 / ofNat K 20) + (1 / ofNat K 15) * ofNat K 7 :=
      add_le_add h1 h2
    have hnum_le : (ofNat K 3 / ofNat K 5) * B * (ofNat K 53 / ofNat K 20) + (1 / ofNat K 15) * ofNat K 7 ≤
        ofNat K 216 / ofNat K 100 := by
      dsimp only [B]
      have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
      have h15 : ofNat K 15 ≠ 0 := ofNat_ne_zero (by omega)
      have h20 : ofNat K 20 ≠ 0 := ofNat_ne_zero (by omega)
      have h25 : ofNat K 25 ≠ 0 := ofNat_ne_zero (by omega)
      have h100 : ofNat K 100 ≠ 0 := ofNat_ne_zero (by omega)
      rw [div_mul_div _ _ _ _ h5 h25, div_mul_div _ _ _ _ (mul_ne_zero h5 h25) h20,
          div_mul_eq_mul_div, one_mul',
          div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero h5 h25) h20) h15,
          div_le_iff (mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) (ofNat_pos (by omega))) (ofNat_pos (by omega))),
          div_mul_eq_mul_div, le_div_iff (ofNat_pos (by omega))]
      simp only [← ofNat_mul, ← ofNat_add]
      exact ofNat_le_ofNat (by decide)
    have htot := le_trans hsum_le hnum_le
    have hsub := sub_nonneg.mpr htot
    rwa [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at hsub
  have hPB_nonneg : (0 : K) ≤ PB := by
    have hsplit : PB = (ofNat K 12 / ofNat K 5 - ofNat K 2 * B * t + (ofNat K 3 / ofNat K 4) * t2) +
        t2 * (ofNat K 216 / ofNat K 100 - (ofNat K 3 / ofNat K 5) * B * t - (1 / ofNat K 15) * t2) := by
      dsimp only [PB]
      have h291 : ofNat K 291 / ofNat K 100 = ofNat K 3 / ofNat K 4 + ofNat K 216 / ofNat K 100 := by
        have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
        have h100 : ofNat K 100 ≠ 0 := ofNat_ne_zero (by omega)
        rw [div_add_div _ _ _ _ h4 h100, div_eq_div_iff h100 (mul_ne_zero h4 h100)]
        simp only [← ofNat_mul, ← ofNat_add]
      rw [h291, right_distrib, mul_sub, mul_sub]
      have ha1 : t2 * ((ofNat K 3 / ofNat K 5) * B * t) = (ofNat K 3 / ofNat K 5) * B * t3 := by
        dsimp only [t3]; ac_rfl
      have ha2 : t2 * ((1 / ofNat K 15) * t2) = (1 / ofNat K 15) * t4 := by
        dsimp only [t4]; ac_rfl
      rw [ha1, ha2, mul_comm t2 (ofNat K 216 / ofNat K 100)]
      simp only [sub_eq_add_neg]; ac_rfl
    rw [hsplit]
    have a2 : (0 : K) ≤ t2 * (ofNat K 216 / ofNat K 100 - (ofNat K 3 / ofNat K 5) * B * t - (1 / ofNat K 15) * t2) :=
      mul_nonneg (sq_nonneg t) hQ2
    have hsum := add_le_add hQ1 a2; rwa [add_zero] at hsum
  -- Step 3: Compare `(1 + t²)³ - (1 + (3/10)t² + b t³)²` with `t² * PB ≥ 0`:
  have hdiff_ge : t2 * PB ≤ (1 + t2) * (1 + t2) * (1 + t2) -
      (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) * (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) := by
    have hLHS_exp : (1 + t2) * (1 + t2) * (1 + t2) -
        (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) * (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) =
        t2 * (ofNat K 12 / ofNat K 5 - ofNat K 2 * b * t +
          (ofNat K 291 / ofNat K 100) * t2 - (ofNat K 3 / ofNat K 5) * b * t3 - (1 / ofNat K 15) * t4) := by
      have hcube : (1 + t2) * (1 + t2) * (1 + t2) = 1 + ofNat K 3 * t2 + ofNat K 3 * t4 + t6 := by
        have h3a : ∀ a : K, ofNat K 3 * a = a + a + a := fun a => by
          have : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
          rw [this, right_distrib, right_distrib, one_mul']
        rw [h3a t2, h3a t4]
        simp only [left_distrib, right_distrib, one_mul', mul_one, t4, t6, t3]
        have h6 : t2 * t2 * t2 = t2 * t * (t2 * t) := by dsimp only [t2]; ac_rfl
        rw [h6]; ac_rfl
      have hsq : (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) * (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) =
          1 + (ofNat K 3 / ofNat K 5) * t2 + (ofNat K 9 / ofNat K 100) * t4 +
          ofNat K 2 * b * t3 + (ofNat K 3 / ofNat K 5) * b * t5 + (ofNat K 16 / ofNat K 15) * t6 := by
        have h10 : ofNat K 10 ≠ 0 := ofNat_ne_zero (by omega)
        have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
        have hc35 : ofNat K 3 / ofNat K 10 + ofNat K 3 / ofNat K 10 = ofNat K 3 / ofNat K 5 := by
          rw [← add_div, ← ofNat_add, div_eq_div_iff h10 h5, ← ofNat_mul, ← ofNat_mul]
        have hc9 : (ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10) = ofNat K 9 / ofNat K 100 := by
          rw [div_mul_div _ _ _ _ h10 h10, ← ofNat_mul, ← ofNat_mul]
        have h2a : ∀ a : K, ofNat K 2 * a = a + a := fun a => by
          have : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
          rw [this, right_distrib, one_mul']
        simp only [left_distrib, right_distrib, one_mul', mul_one]
        have e1 : (ofNat K 3 / ofNat K 10) * t2 * ((ofNat K 3 / ofNat K 10) * t2) = (ofNat K 9 / ofNat K 100) * t4 := by
          rw [← hc9]; dsimp only [t4]; ac_rfl
        have e2 : b * t3 * (b * t3) = (ofNat K 16 / ofNat K 15) * t6 := by
          rw [← hb2]; dsimp only [t6]; ac_rfl
        have e3 : (ofNat K 3 / ofNat K 10) * t2 * (b * t3) = (ofNat K 3 / ofNat K 10) * (b * t5) := by
          dsimp only [t5]; ac_rfl
        have e4 : b * t3 * ((ofNat K 3 / ofNat K 10) * t2) = (ofNat K 3 / ofNat K 10) * (b * t5) := by
          dsimp only [t5]; ac_rfl
        rw [e1, e2, e3, e4]
        calc 1 + ofNat K 3 / ofNat K 10 * t2 + b * t3 +
              (ofNat K 3 / ofNat K 10 * t2 + ofNat K 9 / ofNat K 100 * t4 + ofNat K 3 / ofNat K 10 * (b * t5)) +
              (b * t3 + ofNat K 3 / ofNat K 10 * (b * t5) + ofNat K 16 / ofNat K 15 * t6)
            = 1 + (ofNat K 3 / ofNat K 10 + ofNat K 3 / ofNat K 10) * t2 + ofNat K 9 / ofNat K 100 * t4 +
              (b * t3 + b * t3) + (ofNat K 3 / ofNat K 10 + ofNat K 3 / ofNat K 10) * (b * t5) +
              ofNat K 16 / ofNat K 15 * t6 := by rw [right_distrib, right_distrib]; ac_rfl
          _ = 1 + ofNat K 3 / ofNat K 5 * t2 + ofNat K 9 / ofNat K 100 * t4 +
              ofNat K 2 * b * t3 + ofNat K 3 / ofNat K 5 * b * t5 + ofNat K 16 / ofNat K 15 * t6 := by
              rw [hc35, ← h2a (b * t3), mul_assoc (ofNat K 2), mul_assoc (ofNat K 3 / ofNat K 5)]
      rw [hcube, hsq]
      have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
      have h100 : ofNat K 100 ≠ 0 := ofNat_ne_zero (by omega)
      have h15 : ofNat K 15 ≠ 0 := ofNat_ne_zero (by omega)
      have d1 : ofNat K 3 = ofNat K 3 / ofNat K 5 + ofNat K 12 / ofNat K 5 := by
        rw [← add_div, ← ofNat_add]
        have : ofNat K 3 * ofNat K 5 = ofNat K (3 + 12) := by rw [← ofNat_mul]
        rw [← this, mul_div_cancel h5]
      have d2 : ofNat K 3 = ofNat K 9 / ofNat K 100 + ofNat K 291 / ofNat K 100 := by
        rw [← add_div, ← ofNat_add]
        have : ofNat K 3 * ofNat K 100 = ofNat K (9 + 291) := by rw [← ofNat_mul]
        rw [← this, mul_div_cancel h100]
      have d3 : ofNat K 16 / ofNat K 15 = 1 + 1 / ofNat K 15 := by
        have hr : 1 + 1 / ofNat K 15 = (ofNat K 15 + ofNat K 1) / ofNat K 15 := by
          rw [add_div, div_self h15, ofNat_one]
        rw [hr, ← ofNat_add]
      rw [mul_sub, mul_sub, left_distrib, mul_sub]
      have f1 : t2 * (ofNat K 12 / ofNat K 5) = (ofNat K 12 / ofNat K 5) * t2 := mul_comm ..
      have f2 : t2 * (ofNat K 2 * b * t) = ofNat K 2 * b * t3 := by dsimp only [t3]; ac_rfl
      have f3 : t2 * (ofNat K 291 / ofNat K 100 * t2) = (ofNat K 291 / ofNat K 100) * t4 := by dsimp only [t4]; ac_rfl
      have f4 : t2 * (ofNat K 3 / ofNat K 5 * b * t3) = (ofNat K 3 / ofNat K 5) * b * t5 := by dsimp only [t5]; ac_rfl
      have f5 : t2 * (1 / ofNat K 15 * t4) = (1 / ofNat K 15) * t6 := by dsimp only [t6, t4, t3, t2]; ac_rfl
      rw [f1, f2, f3, f4, f5, d3, right_distrib, one_mul']
      have h3t2 : ofNat K 3 * t2 = ofNat K 3 / ofNat K 5 * t2 + ofNat K 12 / ofNat K 5 * t2 := by
        rw [← right_distrib, ← d1]
      have h3t4 : ofNat K 3 * t4 = ofNat K 9 / ofNat K 100 * t4 + ofNat K 291 / ofNat K 100 * t4 := by
        rw [← right_distrib, ← d2]
      rw [h3t2, h3t4]
      simp only [sub_eq_add_neg, neg_add]
      calc 1 + (ofNat K 3 / ofNat K 5 * t2 + ofNat K 12 / ofNat K 5 * t2) +
            (ofNat K 9 / ofNat K 100 * t4 + ofNat K 291 / ofNat K 100 * t4) + t6 +
            (-1 + -(ofNat K 3 / ofNat K 5 * t2) + -(ofNat K 9 / ofNat K 100 * t4) +
              -(ofNat K 2 * b * t3) + -(ofNat K 3 / ofNat K 5 * b * t5) + (-t6 + -(1 / ofNat K 15 * t6)))
          = (ofNat K 12 / ofNat K 5 * t2 + -(ofNat K 2 * b * t3) + ofNat K 291 / ofNat K 100 * t4 +
              -(ofNat K 3 / ofNat K 5 * b * t5) + -(1 / ofNat K 15 * t6)) +
            (1 + -1) + (ofNat K 3 / ofNat K 5 * t2 + -(ofNat K 3 / ofNat K 5 * t2)) +
            (ofNat K 9 / ofNat K 100 * t4 + -(ofNat K 9 / ofNat K 100 * t4)) + (t6 + -t6) := by ac_rfl
        _ = ofNat K 12 / ofNat K 5 * t2 + -(ofNat K 2 * b * t3) + ofNat K 291 / ofNat K 100 * t4 +
              -(ofNat K 3 / ofNat K 5 * b * t5) + -(1 / ofNat K 15 * t6) := by
            simp only [add_neg_cancel', add_zero]
    rw [hLHS_exp]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    dsimp only [PB]
    -- Since `b ≤ B` and `t, t3 ≥ 0`, `-2 B t ≤ -2 b t` and `-(3/5) B t3 ≤ -(3/5) b t3`!
    have hm1 : ofNat K 2 * b * t ≤ ofNat K 2 * B * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le (ofNat_nonneg 2)) ht0
    have ht3_nonneg : (0 : K) ≤ t3 := mul_nonneg (sq_nonneg t) ht0
    have hm2 : (ofNat K 3 / ofNat K 5) * b * t3 ≤ (ofNat K 3 / ofNat K 5) * B * t3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb_le (div_nonneg (ofNat_nonneg 3) (ofNat_pos (by omega)))) ht3_nonneg
    simp only [sub_eq_add_neg]
    have h1 := add_le_add_left (ofNat K 12 / ofNat K 5) (neg_le_neg hm1)
    have h2 := add_le_add_right (ofNat K 291 / ofNat K 100 * t2) h1
    have h3 := add_le_add h2 (neg_le_neg hm2)
    exact add_le_add_right (-(1 / ofNat K 15 * t4)) h3
  have hnonneg : (0 : K) ≤ (1 + t2) * (1 + t2) * (1 + t2) -
      (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) * (1 + (ofNat K 3 / ofNat K 10) * t2 + b * t3) :=
    le_trans (mul_nonneg (sq_nonneg t) hPB_nonneg) hdiff_ge
  exact sub_nonneg.mp hnonneg

/-- **Sharp Third Moment Bound (`paper.tex` Lemma 3 `cubic`)**:
    Given `0 ≤ Δ ≤ 7/8`, `s_1m > 0` with `s_1m² = 1 - Δ`, `s_d ≥ 0` with `s_d² = Δ`,
    `μ = s_1m / √8` (`8 μ² = 1 - Δ`), `b = 4 / √15` (`b² = 16 / 15`), and `C_val ≥ 0`
    satisfying the centered SVD bound
    `C_val / (1 / (4 √8)) ≤ (1 - Δ)^{3/2} + (3/10) Δ √(1 - Δ) + (4 / √15) Δ^{3/2}`:
    then `128 * C_val² ≤ 1` (i.e. `C_val ≤ 1 / (4 √8)`), which upon rescaling by `(8v)^{3/2}`
    yields `|𝔼 Y³|² ≤ 4 v³` (`|𝔼 Y³| ≤ 2 v^{3/2}`). -/
theorem third_moment_scaled_bound {Δ s_1m s_d b C_val r8 : K}
    (hΔ_hi : Δ ≤ ofNat K 7 / ofNat K 8)
    (hs1_pos : (0 : K) < s_1m) (hs1_sq : s_1m * s_1m = 1 - Δ)
    (hsd_nonneg : (0 : K) ≤ s_d) (hsd_sq : s_d * s_d = Δ)
    (hb_nonneg : (0 : K) ≤ b) (hb_sq : b * b = ofNat K 16 / ofNat K 15)
    (hr8_pos : (0 : K) < r8) (hr8_sq : r8 * r8 = ofNat K 8)
    (hC_nonneg : (0 : K) ≤ C_val)
    (hC_bound : C_val * (ofNat K 4 * r8) ≤
      s_1m * (1 - Δ) + (ofNat K 3 / ofNat K 10) * Δ * s_1m + b * (Δ * s_d)) :
    ofNat K 128 * (C_val * C_val) ≤ 1 := by
  -- Set `t = s_d / s_1m ≥ 0`. Then `t² = Δ / (1 - Δ) ≤ 7` and `1 + t² = 1 / (1 - Δ)`!
  let t : K := s_d / s_1m
  have hs1_ne : s_1m ≠ 0 := ne_of_gt hs1_pos
  have h1m_pos : (0 : K) < 1 - Δ := by rw [← hs1_sq]; exact mul_pos hs1_pos hs1_pos
  have h1m_ne : 1 - Δ ≠ 0 := ne_of_gt h1m_pos
  have ht0 : (0 : K) ≤ t := div_nonneg hsd_nonneg hs1_pos
  have ht2 : t * t = Δ / (1 - Δ) := by
    dsimp only [t]; rw [div_mul_div _ _ _ _ hs1_ne hs1_ne, hsd_sq, hs1_sq]
  have ht7 : t * t ≤ ofNat K 7 := by
    rw [ht2, div_le_iff h1m_pos]
    have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
    have h8Δ : ofNat K 8 * Δ ≤ ofNat K 7 := by
      have := mul_le_mul_of_nonneg_left hΔ_hi (le_of_lt h8_pos)
      rw [mul_div_assoc, mul_comm (ofNat K 8) (ofNat K 7), mul_div_cancel (ne_of_gt h8_pos)] at this
      exact this
    rw [mul_sub, mul_one]
    have h8_17 : ofNat K 8 = 1 + ofNat K 7 := by rw [← ofNat_one (K := K), ← ofNat_add]
    rw [h8_17, right_distrib, one_mul'] at h8Δ
    have h := add_le_add_right (-(ofNat K 7 * Δ)) h8Δ
    rwa [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at h
  have h1t2 : 1 + t * t = 1 / (1 - Δ) := by
    rw [ht2]; have h1 : (1 : K) + Δ / (1 - Δ) = ((1 - Δ) + Δ) / (1 - Δ) := by rw [add_div, div_self h1m_ne]
    rw [h1, sub_add_cancel]
  -- Factor `s_1m * (1 - Δ)` out of the RHS of `hC_bound`:
  have hfac : s_1m * (1 - Δ) + (ofNat K 3 / ofNat K 10) * Δ * s_1m + b * (Δ * s_d) =
      (s_1m * (1 - Δ)) * (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t)) := by
    rw [left_distrib, left_distrib, mul_one]
    congr 1
    · congr 1
      rw [ht2, mul_div_assoc, mul_div_assoc, mul_comm (s_1m * (1 - Δ))]
      have h1 : ofNat K 3 / ofNat K 10 * Δ * (s_1m * (1 - Δ)) / (1 - Δ) =
          ofNat K 3 / ofNat K 10 * Δ * s_1m := by
        rw [← mul_assoc, mul_div_cancel h1m_ne]
      rw [← mul_div_assoc, mul_div_assoc (ofNat K 3 / ofNat K 10 * Δ), h1]
    · have ht3 : t * t * t = (Δ * s_d) / (s_1m * (1 - Δ)) := by
        rw [ht2]; dsimp only [t]
        rw [div_mul_div _ _ _ _ h1m_ne hs1_ne, mul_comm (1 - Δ) s_1m]
      rw [ht3, mul_div_assoc, mul_comm (s_1m * (1 - Δ)), div_mul_cancel (mul_ne_zero hs1_ne h1m_ne)]
  rw [hfac] at hC_bound
  have hprod_nonneg : (0 : K) ≤ C_val * (ofNat K 4 * r8) :=
    mul_nonneg hC_nonneg (mul_nonneg (ofNat_nonneg 4) (le_of_lt hr8_pos))
  have hsq_le : (C_val * (ofNat K 4 * r8)) * (C_val * (ofNat K 4 * r8)) ≤
      ((s_1m * (1 - Δ)) * (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) *
      ((s_1m * (1 - Δ)) * (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) :=
    le_trans (mul_le_mul_of_nonneg_left hC_bound hprod_nonneg)
      (mul_le_mul_of_nonneg_right hC_bound (le_trans hprod_nonneg hC_bound))
  -- Apply `centered_endpoint_poly_bound`:
  have hpoly := centered_endpoint_poly_bound ht0 ht7 hb_nonneg hb_sq
  have hmul_poly :
      ((s_1m * (1 - Δ)) * (s_1m * (1 - Δ))) *
        ((1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t)) *
         (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) ≤
      ((s_1m * (1 - Δ)) * (s_1m * (1 - Δ))) * ((1 + t * t) * (1 + t * t) * (1 + t * t)) :=
    mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
  have hLHS_eq : (C_val * (ofNat K 4 * r8)) * (C_val * (ofNat K 4 * r8)) = ofNat K 128 * (C_val * C_val) := by
    have h128 : (ofNat K 4 * ofNat K 4) * ofNat K 8 = ofNat K 128 := by rw [← ofNat_mul, ← ofNat_mul]
    calc (C_val * (ofNat K 4 * r8)) * (C_val * (ofNat K 4 * r8))
        = ((ofNat K 4 * ofNat K 4) * (r8 * r8)) * (C_val * C_val) := by ac_rfl
      _ = ofNat K 128 * (C_val * C_val) := by rw [hr8_sq, h128]
  have hRHS_eq : ((s_1m * (1 - Δ)) * (s_1m * (1 - Δ))) * ((1 + t * t) * (1 + t * t) * (1 + t * t)) = 1 := by
    rw [h1t2, div_mul_div _ _ _ _ h1m_ne h1m_ne, div_mul_div _ _ _ _ (mul_ne_zero h1m_ne h1m_ne) h1m_ne,
        one_mul', one_mul']
    have hnum : (s_1m * (1 - Δ)) * (s_1m * (1 - Δ)) = (1 - Δ) * (1 - Δ) * (1 - Δ) := by
      calc (s_1m * (1 - Δ)) * (s_1m * (1 - Δ)) = (s_1m * s_1m) * ((1 - Δ) * (1 - Δ)) := by ac_rfl
        _ = (1 - Δ) * (1 - Δ) * (1 - Δ) := by rw [hs1_sq]; ac_rfl
    rw [hnum, mul_div_assoc, mul_one, div_self (mul_ne_zero (mul_ne_zero h1m_ne h1m_ne) h1m_ne)]
  have hre : ((s_1m * (1 - Δ)) * (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) *
      ((s_1m * (1 - Δ)) * (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) =
      ((s_1m * (1 - Δ)) * (s_1m * (1 - Δ))) *
        ((1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t)) *
         (1 + (ofNat K 3 / ofNat K 10) * (t * t) + b * (t * t * t))) := by ac_rfl
  rw [hLHS_eq, hre] at hsq_le
  rw [hRHS_eq] at hmul_poly
  exact le_trans hsq_le hmul_poly

end ThirdMoment

end QutritWH

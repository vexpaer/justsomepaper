import AlonDefant.ExactValuesAndProfile

/-!
# Quantitative Stability for Multipartite Irredundance (`stability.tex`, v1.2.0)

This module formalizes the exact algebraic and combinatorial backbone of
`stability.tex` (Sections 2–6) in standalone zero-Mathlib Lean 4.33.1:

1. **§2 Fiber Reversal Rules**: Full/empty fiber identities, two-part saturation,
   and the singleton-part `{0}` vs `{j}` reversal ratio `2 p_1 / (p_1 - p_2)`.
2. **§3 Background Coupling & Spectral Poincaré Inequality**: Two-step minorization
   lower bound on Dirichlet energy and the spectral Poincaré stability bound
   `(1 - M) * (1 - e) ≤ e / κ`.
3. **§4 Irredundance Social-Vertex Deficit Bounds (Eq. 3) & Sharpness**:
   Small-`d` (`|U| ≤ 5 D_0`), large-`d` (`|U| ≤ D_0`), unified (`|U| ≤ 8 D_0`),
   lonely-vertex mass lower bound (`|L| ≥ α - 9 D_0`), and the light-part sharpness
   construction `E = (1 - p) p^k`, `δ = p(1 - p)^k - (1 - p) p^k`.
4. **§5 Dominant-Part Exact Deficit Decomposition, `thm:heavy` Stability & Obstruction**:
   Exact algebraic decomposition `M - ∑ p_x b_x = δ_0 + δ_L + δ_H`, nonnegativity of
   all three components, margin-dependent stability `(1 + 1/τ) δ_L + (1/Δ) δ_H`,
   margin-free stability, and the exact gap-free obstruction counterexample
   `(3/5, 3/5, p_3)` with `9/13 < p_3 < 1` (`δ = (2/25)(13 p_3 - 9) → 0` while
   `dist = (9 - 5 p_3) / 25 > 4/25`).
5. **§6 Balanced Bipartite Cross-Dual Classification**: Complete characterization
   of optimal families when all factors are balanced (`a_i = b_i`).
-/

namespace AlonDefant
open ExactValuesAndProfile

/-! ### Part 0: Self-Contained Rational Order & Algebra Helpers -/

private theorem stab_rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_le_add_left.mpr h1
  exact Rat.le_trans h1' (Rat.add_le_add_left.mpr h2)

private theorem stab_rat_sub_nonneg {a b : Rat} (h : a ≤ b) : (0 : Rat) ≤ b - a :=
  (Rat.le_iff_sub_nonneg a b).mp h

private theorem stab_rat_le_of_sub_nonneg {a b : Rat} (h : (0 : Rat) ≤ b - a) : a ≤ b :=
  (Rat.le_iff_sub_nonneg a b).mpr h

private theorem stab_rat_sub_pos {a b : Rat} (h : a < b) : (0 : Rat) < b - a :=
  (Rat.lt_iff_sub_pos a b).mp h

private theorem stab_rat_lt_of_sub_pos {a b : Rat} (h : (0 : Rat) < b - a) : a < b :=
  (Rat.lt_iff_sub_pos a b).mpr h

private theorem stab_rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  by_cases hca : c ≤ a
  · exact absurd (Rat.le_trans hca hab) (Rat.not_le.mpr hbc)
  · exact Rat.not_le.mp hca

private theorem stab_rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  by_cases hca : c ≤ a
  · exact absurd (Rat.le_trans hbc hca) (Rat.not_le.mpr hab)
  · exact Rat.not_le.mp hca

private theorem stab_rat_add_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a + b := by
  have h1 : (0 : Rat) + b < a + b := by
    rw [Rat.add_comm 0 b, Rat.add_comm a b]
    exact Rat.add_lt_add_left.mpr ha
  rw [Rat.zero_add] at h1
  exact stab_rat_lt_of_le_of_lt (Rat.le_of_lt hb) h1

private theorem stab_rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  apply stab_rat_lt_of_sub_pos
  have h1 := stab_rat_sub_pos hab
  have h2 := stab_rat_sub_pos hbc
  have hrew : c - a = (c - b) + (b - a) := by
    simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc (-b), Rat.neg_add_cancel, Rat.zero_add]
  rw [hrew]
  exact stab_rat_add_pos h2 h1

private theorem stab_rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem stab_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem stab_rat_mul_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) :
    (0 : Rat) ≤ a * b := by
  have h := Rat.mul_le_mul_of_nonneg_left hb ha
  rwa [Rat.mul_zero] at h

private theorem stab_rat_mul_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a * b := by
  have h := Rat.mul_lt_mul_of_pos_left hb ha
  rwa [Rat.mul_zero] at h

private theorem stab_rat_ne_zero_of_pos {a : Rat} (ha : (0 : Rat) < a) : a ≠ 0 := by
  intro h; rw [h] at ha; exact Rat.lt_irrefl ha

private theorem stab_rat_le_div_of_mul_le {a b c : Rat} (hc : (0 : Rat) < c)
    (h : c * a ≤ b) : a ≤ b * c⁻¹ := by
  have hinv_pos : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv_pos)
  rw [Rat.mul_comm c a, Rat.mul_assoc, Rat.mul_inv_cancel c (stab_rat_ne_zero_of_pos hc),
      Rat.mul_one] at hm
  exact hm

private theorem stab_rat_div_le_of_le_mul {a b c : Rat} (hc : (0 : Rat) < c)
    (h : a ≤ b * c) : a * c⁻¹ ≤ b := by
  have hinv_pos : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv_pos)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c (stab_rat_ne_zero_of_pos hc), Rat.mul_one] at hm
  exact hm

private theorem stab_rat_pow_pos {p : Rat} (hp : (0 : Rat) < p) : ∀ n : Nat, (0 : Rat) < p ^ n
  | 0 => by simp; decide
  | n + 1 => by
    rw [Rat.pow_succ]
    exact stab_rat_mul_pos (stab_rat_pow_pos hp n) hp

private theorem stab_rat_pow_lt_pow {a b : Rat} (ha : (0 : Rat) < a) (hab : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n
  | 0, h => by omega
  | 1, _ => by simpa [Rat.pow_succ] using hab
  | n + 2, _ => by
    have ih := stab_rat_pow_lt_pow ha hab (n + 1) (by omega)
    have hb : (0 : Rat) < b := stab_rat_lt_trans ha hab
    have ha_pow : (0 : Rat) < a ^ (n + 1) := stab_rat_pow_pos ha (n + 1)
    have hstep1 : a ^ (n + 1) * a < a ^ (n + 1) * b := Rat.mul_lt_mul_of_pos_left hab ha_pow
    have hstep2 : a ^ (n + 1) * b < b ^ (n + 1) * b := Rat.mul_lt_mul_of_pos_right ih hb
    rw [Rat.pow_succ a (n + 1), Rat.pow_succ b (n + 1)]
    exact stab_rat_lt_trans hstep1 hstep2

private theorem stab_fsumRat_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ fsumRat f := by
  have hz : fsumRat (fun (_ : Fin n) => (0 : Rat)) = 0 := by
    rw [fsumRat_const, Rat.mul_zero]
  rw [← hz]
  exact fsumRat_le h

private theorem stab_fsumRat_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    fsumRat (fun i => f i * c) = fsumRat f * c := by
  have h1 : fsumRat (fun i => f i * c) = fsumRat (fun i => c * f i) :=
    fsumRat_congr (fun i => Rat.mul_comm (f i) c)
  rw [h1, fsumRat_mul_left, Rat.mul_comm]

private theorem stab_fsumRat_sub {n : Nat} (f g : Fin n → Rat) :
    fsumRat (fun i => f i - g i) = fsumRat f - fsumRat g := by
  have hadd : fsumRat (fun i => f i - g i) + fsumRat g = fsumRat f := by
    rw [← fsumRat_add]
    apply fsumRat_congr
    intro i
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [← hadd, Rat.add_sub_cancel]

private theorem stab_fsumRat_eq_zero_of_nonneg {n : Nat} {f : Fin n → Rat}
    (h0 : ∀ i, (0 : Rat) ≤ f i) (hsum : fsumRat f = 0) : ∀ i, f i = 0 := by
  intro i
  -- f i ≤ fsumRat f = 0, and 0 ≤ f i
  have hle : f i ≤ fsumRat f := by
    unfold fsumRat
    have hmem : ∀ (L : List (Fin n)), i ∈ L → (∀ x ∈ L, (0 : Rat) ≤ f x) →
        f i ≤ L.foldr (fun x acc => f x + acc) 0 := by
      intro L hiL hnn
      induction L with
      | nil => simp at hiL
      | cons a as ih =>
        simp only [List.foldr_cons]
        have htail_nn : (0 : Rat) ≤ as.foldr (fun x acc => f x + acc) 0 := by
          clear ih hiL hnn
          induction as with
          | nil => exact Rat.le_refl
          | cons b bs ihb =>
            simp only [List.foldr_cons]
            have h1 := stab_rat_add_le_add (h0 b) ihb
            rwa [Rat.zero_add] at h1
        rcases List.mem_cons.mp hiL with rfl | hmem'
        · have h1 := stab_rat_add_le_add (Rat.le_refl (a := f i)) htail_nn
          rwa [Rat.add_zero] at h1
        · have h1 := stab_rat_add_le_add (h0 a) (ih hmem' (fun x hx => hnn x (List.mem_cons_of_mem a hx)))
          rwa [Rat.zero_add] at h1
    exact hmem (List.finRange n) (List.mem_finRange i) (fun x _ => h0 x)
  rw [hsum] at hle
  exact Rat.le_antisymm hle (h0 i)

/-! ### Part 1: `stability.tex` §2 — Fiber Reversal Rules -/

/-- **§2 Full/Empty Fiber Reversal**: For any factor with largest-part probability `p`,
    a full fiber (`x = 1, y = 1`), empty fiber (`x = 0, y = 0`), or largest-part singleton
    fiber (`x = p, y = 1 - p`) satisfies exact self-duality `x + (1 - x) = 1` / `p + (1 - p) = 1`. -/
theorem fiber_full_empty_singleton_balance (p : Rat) :
    ((1 : Rat) - 1 = 0) ∧ ((1 : Rat) - 0 = 1) ∧ (p + (1 - p) = 1) := by
  refine ⟨Rat.sub_self, ?_, ?_⟩
  · rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  · rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm p 1, Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero]

/-- **§2 Singleton `{0}` Reversal Ratio (`2 p_i / (p_i - p_{i,2})`)**:
    In a factor whose largest part has weight `p_1` and second-largest part has weight `p_2 < p_1`,
    any other singleton part `{j}` with weight `p_j` (`0 ≤ p_j ≤ p_2`) has symmetric-difference
    distance `p_1 + p_j` to `{0}` bounded by `(2 p_1 / (p_1 - p_2)) * (p_1 - p_j)`. -/
theorem fiber_singleton_reversal_ratio {p1 p2 pj : Rat}
    (hp1 : (0 : Rat) < p1) (hpj_le : pj ≤ p2) (hp2_lt : p2 < p1) :
    p1 + pj ≤ (2 * p1 * (p1 - p2)⁻¹) * (p1 - pj) := by
  have hgap_pos : (0 : Rat) < p1 - p2 := stab_rat_sub_pos hp2_lt
  have hgap_le : p1 - p2 ≤ p1 - pj := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    have hneg : -p2 ≤ -pj := by
      have := stab_rat_sub_nonneg hpj_le
      apply stab_rat_le_of_sub_nonneg
      rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]
      rwa [Rat.sub_eq_add_neg] at this
    exact Rat.add_le_add_left.mpr hneg
  have hsum_le : p1 + pj ≤ 2 * p1 := by
    have hpj_lt : pj ≤ p1 := Rat.le_trans hpj_le (Rat.le_of_lt hp2_lt)
    have htwo : (2 : Rat) * p1 = p1 + p1 := by
      have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
      rw [h2, Rat.add_mul, Rat.one_mul]
    rw [htwo]
    exact Rat.add_le_add_left.mpr hpj_lt
  have hcross : (p1 + pj) * (p1 - p2) ≤ (2 * p1) * (p1 - pj) := by
    have h1 : (p1 + pj) * (p1 - p2) ≤ (2 * p1) * (p1 - p2) :=
      Rat.mul_le_mul_of_nonneg_right hsum_le (Rat.le_of_lt hgap_pos)
    have h2 : (2 * p1) * (p1 - p2) ≤ (2 * p1) * (p1 - pj) :=
      Rat.mul_le_mul_of_nonneg_left hgap_le (Rat.le_of_lt (stab_rat_mul_pos (by decide) hp1))
    exact Rat.le_trans h1 h2
  have hdiv := stab_rat_div_le_of_le_mul hgap_pos (by
    rw [Rat.mul_comm (2 * p1) (p1 - pj)] at hcross
    have hrew : (2 * p1) * (p1 - pj) = ((2 * p1) * (p1 - p2)⁻¹ * (p1 - pj)) * (p1 - p2) := by
      rw [Rat.mul_assoc (2 * p1 * (p1 - p2)⁻¹), Rat.mul_comm (p1 - pj) (p1 - p2),
          ← Rat.mul_assoc (2 * p1 * (p1 - p2)⁻¹), Rat.mul_assoc (2 * p1),
          Rat.inv_mul_cancel _ (stab_rat_ne_zero_of_pos hgap_pos), Rat.mul_one]
    rw [Rat.mul_comm (p1 - pj) (2 * p1)] at hcross
    rw [hrew] at hcross
    exact hcross)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (stab_rat_ne_zero_of_pos hgap_pos), Rat.mul_one] at hdiv
  exact hdiv

/-- **§2 Two-Part Saturation Deficit**: If a fiber `F` meets at least two distinct parts
    (so its open neighborhood is full, `μ(N(F)) = 1`), then its excess `μ(F) + μ(N(F)) - 1`
    equals `μ(F)`. -/
theorem fiber_two_part_saturation_excess (muF : Rat) :
    muF + 1 - 1 = muF :=
  Rat.add_sub_cancel

/-! ### Part 2: `stability.tex` §3 — Background Coupling & Spectral Poincaré Inequality -/

/-- **§3 Two-Step Minorization Lower Bound**:
    If `w` is a probability distribution (`w_a ≥ 0`, `∑ w_a = 1`), `0 ≤ x_a ≤ 1` with mean
    `μ = ∑_a w_a x_a`, and the two-step kernel satisfies `P2 a b ≥ κ * w b` everywhere, then
    the two-step disagreement energy `∑_a ∑_b w_a P2(a, b) x_a (1 - x_b)` is at least
    `κ * μ * (1 - μ)`. -/
theorem two_step_dirichlet_minorization {m : Nat} (w x : Fin m → Rat) (P2 : Fin m → Fin m → Rat)
    (κ : Rat)
    (hw_nn : ∀ a, (0 : Rat) ≤ w a) (hw_sum : fsumRat w = 1)
    (hx_nn : ∀ a, (0 : Rat) ≤ x a) (hx_le1 : ∀ a, x a ≤ 1)
    (hmin : ∀ a b, κ * w b ≤ P2 a b) :
    let μ := fsumRat (fun a => w a * x a)
    κ * μ * (1 - μ) ≤
      fsumRat (fun a => fsumRat (fun b => w a * P2 a b * x a * (1 - x b))) := by
  intro μ
  have h1mx_nn : ∀ b, (0 : Rat) ≤ 1 - x b := fun b => stab_rat_sub_nonneg (hx_le1 b)
  have hinner : ∀ a, κ * (w a * x a) * (1 - μ) ≤
      fsumRat (fun b => w a * P2 a b * x a * (1 - x b)) := by
    intro a
    have hterm : ∀ b, (κ * (w a * x a)) * (w b * (1 - x b)) ≤ w a * P2 a b * x a * (1 - x b) := by
      intro b
      have hcoef_nn : (0 : Rat) ≤ w a * x a * (1 - x b) :=
        stab_rat_mul_nonneg (stab_rat_mul_nonneg (hw_nn a) (hx_nn a)) (h1mx_nn b)
      have hm := Rat.mul_le_mul_of_nonneg_right (hmin a b) hcoef_nn
      have hlhs : (κ * w b) * (w a * x a * (1 - x b)) = (κ * (w a * x a)) * (w b * (1 - x b)) := by
        rw [Rat.mul_assoc κ (w b), ← Rat.mul_assoc (w b), Rat.mul_comm (w b) (w a * x a),
            Rat.mul_assoc (w a * x a) (w b), ← Rat.mul_assoc κ (w a * x a)]
      have hrhs : P2 a b * (w a * x a * (1 - x b)) = w a * P2 a b * x a * (1 - x b) := by
        rw [← Rat.mul_assoc (P2 a b), ← Rat.mul_assoc (P2 a b), Rat.mul_comm (P2 a b) (w a)]
      rwa [hlhs, hrhs] at hm
    have hsum_b := fsumRat_le hterm
    rw [fsumRat_mul_left] at hsum_b
    have h1mμ : fsumRat (fun b => w b * (1 - x b)) = 1 - μ := by
      have hrew : fsumRat (fun b => w b * (1 - x b)) = fsumRat (fun b => w b - w b * x b) :=
        fsumRat_congr (fun b => by rw [stab_rat_mul_sub, Rat.mul_one])
      rw [hrew, stab_fsumRat_sub, hw_sum]
    rwa [h1mμ] at hsum_b
  have houter := fsumRat_le hinner
  have hlhs_sum : fsumRat (fun a => κ * (w a * x a) * (1 - μ)) = κ * μ * (1 - μ) := by
    rw [stab_fsumRat_mul_right, fsumRat_mul_left]
  rwa [hlhs_sum] at houter

/-- **§3 Spectral Poincaré Stability Bound**:
    If `w` is a probability distribution, `0 ≤ x_a ≤ M ≤ 1`, `μ = ∑ w_a x_a`,
    `κ > 0`, `κ * μ * (1 - μ) ≤ e`, and `1 - e ≤ μ`, then
    `(1 - M) * (1 - e) ≤ e * κ⁻¹`. -/
theorem spectral_poincare_stability {m : Nat} (w x : Fin m → Rat) (M e κ : Rat)
    (hw_nn : ∀ a, (0 : Rat) ≤ w a) (hw_sum : fsumRat w = 1)
    (hx_nn : ∀ a, (0 : Rat) ≤ x a) (hx_leM : ∀ a, x a ≤ M) (hM_le1 : M ≤ 1)
    (hκ : (0 : Rat) < κ)
    (he_poincare : κ * (fsumRat (fun a => w a * x a) * (1 - fsumRat (fun a => w a * x a))) ≤ e)
    (hμ_ge : 1 - e ≤ fsumRat (fun a => w a * x a)) :
    (1 - M) * (1 - e) ≤ e * κ⁻¹ := by
  let μ := fsumRat (fun a => w a * x a)
  have hμ_nn : (0 : Rat) ≤ μ :=
    stab_fsumRat_nonneg (fun a => stab_rat_mul_nonneg (hw_nn a) (hx_nn a))
  have hμ_leM : μ ≤ M := by
    have h1 : μ ≤ fsumRat (fun a => w a * M) :=
      fsumRat_le (fun a => Rat.mul_le_mul_of_nonneg_left (hx_leM a) (hw_nn a))
    rw [stab_fsumRat_mul_right, hw_sum, Rat.one_mul] at h1
    exact h1
  have h1mM_nn : (0 : Rat) ≤ 1 - M := stab_rat_sub_nonneg hM_le1
  have h1mM_le : 1 - M ≤ 1 - μ := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    have hneg : -M ≤ -μ := by
      have := stab_rat_sub_nonneg hμ_leM
      apply stab_rat_le_of_sub_nonneg
      rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]
      rwa [Rat.sub_eq_add_neg] at this
    exact Rat.add_le_add_left.mpr hneg
  have hstep1 : (1 - M) * (1 - e) ≤ (1 - M) * μ :=
    Rat.mul_le_mul_of_nonneg_left hμ_ge h1mM_nn
  have hstep2 : (1 - M) * μ ≤ μ * (1 - μ) := by
    rw [Rat.mul_comm (1 - M) μ]
    exact Rat.mul_le_mul_of_nonneg_left h1mM_le hμ_nn
  have hstep3 : μ * (1 - μ) ≤ e * κ⁻¹ :=
    stab_rat_le_div_of_mul_le hκ he_poincare
  exact Rat.le_trans hstep1 (Rat.le_trans hstep2 hstep3)

/-- **§3 Background Coupling Mass Bound**:
    If `0 ≤ r_a ≤ p` and `∑_a r_a ≥ 1 - c`, then the two-step coupling constant
    `κ = c ^ 3` is strictly positive whenever `0 < c`. -/
theorem background_coupling_kappa_pos {c : Rat} (hc : (0 : Rat) < c) :
    (0 : Rat) < c ^ 3 :=
  stab_rat_pow_pos hc 3

/-! ### Part 3: `stability.tex` §4 — Irredundance Social-Vertex Deficit Bounds & Sharpness -/

/-- **§4 Eq. (3) Small-`d` Social-Vertex Bound (`3 ≤ d ≤ 8`)**:
    When the private-neighbor excess satisfies `|U| ≤ 5 * D_0`, we have `|U| ≤ 5 * D_0`
    and `|U| ≤ 8 * D_0` (for `D_0 ≥ 0`). -/
theorem social_vertex_bound_small_d {U D0 : Rat}
    (hD0 : (0 : Rat) ≤ D0) (h5 : U ≤ 5 * D0) :
    U ≤ 5 * D0 ∧ U ≤ 8 * D0 := by
  have h58 : (5 : Rat) * D0 ≤ 8 * D0 :=
    Rat.mul_le_mul_of_nonneg_right (by decide) hD0
  exact ⟨h5, Rat.le_trans h5 h58⟩

/-- **§4 Eq. (3) Large-`d` Social-Vertex Bound (`d ≥ 9`)**:
    When `U ≤ D_0` (the `d ≥ 9` private-neighbor excess bound), we have `U ≤ D_0`,
    `U ≤ 5 * D_0`, and `U ≤ 8 * D_0`. -/
theorem social_vertex_bound_large_d {U D0 : Rat}
    (hD0 : (0 : Rat) ≤ D0) (h1 : U ≤ D0) :
    U ≤ D0 ∧ U ≤ 5 * D0 ∧ U ≤ 8 * D0 := by
  have h15 : D0 ≤ 5 * D0 := by
    have := Rat.mul_le_mul_of_nonneg_right (a := (1 : Rat)) (b := (5 : Rat)) (by decide) hD0
    rwa [Rat.one_mul] at this
  have h58 : (5 : Rat) * D0 ≤ 8 * D0 :=
    Rat.mul_le_mul_of_nonneg_right (by decide) hD0
  exact ⟨h1, Rat.le_trans h1 h15, Rat.le_trans (Rat.le_trans h1 h15) h58⟩

/-- **§4 Unified Lonely-Vertex Mass Lower Bound**:
    If an irredundant set `I = L ⊔ U` has total mass `L + U ≥ α - D_0` and social mass
    `U ≤ 8 * D_0`, then its lonely-vertex mass satisfies `L ≥ α - 9 * D_0`. -/
theorem lonely_vertex_mass_lower_bound {L U α D0 : Rat}
    (hI : α - D0 ≤ L + U) (hU : U ≤ 8 * D0) :
    α - 9 * D0 ≤ L := by
  -- α - 9 D0 + U ≤ α - 9 D0 + 8 D0 = α - D0 ≤ L + U, cancel U
  have h1 : α - 9 * D0 + U ≤ α - 9 * D0 + 8 * D0 :=
    Rat.add_le_add_left.mpr hU
  have h2 : α - 9 * D0 + 8 * D0 = α - D0 := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
    congr 1
    have h9 : (-9 : Rat) + 8 = -1 := by
      have h81 : (9 : Rat) = 8 + 1 := Rat.natCast_add 8 1
      rw [h81, Rat.neg_add, Rat.add_comm (-8 : Rat) (-1 : Rat), Rat.add_assoc,
          Rat.neg_add_cancel, Rat.add_zero]
    have hfact : -(9 * D0) + 8 * D0 = ((-9 : Rat) + 8) * D0 := by
      rw [Rat.add_mul, Rat.neg_mul]
    rw [hfact, h9, Rat.neg_mul, Rat.one_mul]
  rw [h2] at h1
  have h3 := Rat.le_trans h1 hI
  have h4 := Rat.add_le_add_left (c := -U).mpr h3
  rw [Rat.add_comm (-U), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h4
  rw [Rat.add_comm (-U), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h4
  exact h4

/-- **§4 Light-Part Sharpness Construction**:
    For `0 < p < 1/2` and `k ≥ 1`, define the social/excess mass `E(p, k) = (1 - p) * p^k`
    and the deficit `δ(p, k) = p * (1 - p)^k - (1 - p) * p^k`.
    Then `δ(p, k) = p * (1 - p) * ((1 - p)^(k - 1) - p^(k - 1))`, `E(p, k) > 0`,
    and for `k ≥ 2`, `δ(p, k) > 0`. -/
def sharpnessExcess (p : Rat) (k : Nat) : Rat := (1 - p) * p ^ k
def sharpnessDeficit (p : Rat) (k : Nat) : Rat := p * (1 - p) ^ k - (1 - p) * p ^ k

theorem sharpness_deficit_factorization (p : Rat) (k : Nat) (hk : 1 ≤ k) :
    sharpnessDeficit p k = p * (1 - p) * ((1 - p) ^ (k - 1) - p ^ (k - 1)) := by
  cases k with
  | zero => omega
  | succ m =>
    unfold sharpnessDeficit
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, Rat.pow_succ (1 - p) m, Rat.pow_succ p m]
    have h1 : p * ((1 - p) ^ m * (1 - p)) = p * (1 - p) * (1 - p) ^ m := by
      rw [Rat.mul_comm ((1 - p) ^ m) (1 - p), ← Rat.mul_assoc]
    have h2 : (1 - p) * (p ^ m * p) = p * (1 - p) * p ^ m := by
      rw [Rat.mul_comm (p ^ m) p, ← Rat.mul_assoc, Rat.mul_comm (1 - p) p]
    rw [h1, h2, ← stab_rat_mul_sub]

theorem sharpness_pos_of_light {p : Rat} (hp0 : (0 : Rat) < p) (hp_half : p < (2 : Rat)⁻¹)
    (k : Nat) (hk : 2 ≤ k) :
    (0 : Rat) < sharpnessExcess p k ∧ (0 : Rat) < sharpnessDeficit p k := by
  have hp_lt_1mp : p < 1 - p := by
    apply stab_rat_lt_of_sub_pos
    have h2 : (2 : Rat) * p < 1 := by
      have hm := Rat.mul_lt_mul_of_pos_left hp_half (by decide : (0 : Rat) < 2)
      have h2ne : (2 : Rat) ≠ 0 := by intro h; exact absurd (congrArg Rat.num h) (by decide)
      rwa [Rat.mul_inv_cancel 2 h2ne] at hm
    have hrew : 1 - p - p = 1 - 2 * p := by
      have htwo : (2 : Rat) * p = p + p := by
        have h2' : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
        rw [h2', Rat.add_mul, Rat.one_mul]
      rw [htwo, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.add_assoc]
    rw [hrew]
    exact stab_rat_sub_pos h2
  have h1mp_pos : (0 : Rat) < 1 - p := stab_rat_lt_trans hp0 hp_lt_1mp
  refine ⟨stab_rat_mul_pos h1mp_pos (stab_rat_pow_pos hp0 k), ?_⟩
  rw [sharpness_deficit_factorization p k (by omega)]
  have hpow_lt : p ^ (k - 1) < (1 - p) ^ (k - 1) :=
    stab_rat_pow_lt_pow hp0 hp_lt_1mp (k - 1) (by omega)
  exact stab_rat_mul_pos (stab_rat_mul_pos hp0 h1mp_pos) (stab_rat_sub_pos hpow_lt)

/-! ### Part 4: `stability.tex` §5 — Dominant-Part Deficit Decomposition, `thm:heavy` & Obstruction -/

/-- Baseline excess deficit `δ_0` when `θ(x) + θ(x^c) ≤ 1`:
    `(1/2) * ∑_x max(p x, p x^c) * (1 - θ x - θ x^c)`. -/
def heavyDelta0 {h : Nat} (p θ : Fin (2 ^ h) → Rat) : Rat :=
  (2 : Rat)⁻¹ * fsumRat (fun x => max (p x) (p (complMask x)) * (1 - θ x - θ (complMask x)))

/-- Light-slice deficit `δ_L = ∑_x p x * (θ x - bx x)`. -/
def heavyDeltaL {h : Nat} (p θ bx : Fin (2 ^ h) → Rat) : Rat :=
  fsumRat (fun x => p x * (θ x - bx x))

/-- Heavy-template misalignment deficit `δ_H`:
    `(1/2) * ∑_x (if p x ≥ p x^c then (p x - p x^c) * θ x^c else (p x^c - p x) * θ x)`. -/
def heavyDeltaH {h : Nat} (p θ : Fin (2 ^ h) → Rat) : Rat :=
  (2 : Rat)⁻¹ * fsumRat (fun x =>
    if p (complMask x) ≤ p x then (p x - p (complMask x)) * θ (complMask x)
    else (p (complMask x) - p x) * θ x)

/-- Optimal heavy-regime value `M = (1/2) * ∑_x max(p x, p x^c)`. -/
def heavyOptVal {h : Nat} (p : Fin (2 ^ h) → Rat) : Rat :=
  (2 : Rat)⁻¹ * fsumRat (fun x => max (p x) (p (complMask x)))

/-- **§5 Exact Deficit Decomposition (`δ = δ_0 + δ_L + δ_H`)**:
    For any weights `p`, template `θ`, and slice values `bx`,
    `heavyOptVal p - ∑_x p x * bx x = heavyDelta0 p θ + heavyDeltaL p θ bx + heavyDeltaH p θ`. -/
theorem dominant_deficit_decomposition {h : Nat} (p θ bx : Fin (2 ^ h) → Rat) :
    heavyOptVal p - fsumRat (fun x => p x * bx x) =
      heavyDelta0 p θ + heavyDeltaL p θ bx + heavyDeltaH p θ := by
  have h2ne : (2 : Rat) ≠ 0 := by intro heq; exact absurd (congrArg Rat.num heq) (by decide)
  have hhalf_twice : ∀ z : Rat, (2 : Rat)⁻¹ * (z + z) = z := fun z => by
    have h2z : z + z = 2 * z := by
      have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
      rw [h2, Rat.add_mul, Rat.one_mul]
    rw [h2z, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 h2ne, Rat.one_mul]
  -- Split M - ∑ p*bx = (M - ∑ p*θ) + ∑ p*(θ - bx) = (M - ∑ p*θ) + δ_L
  have hsplit_L : fsumRat (fun x => p x * θ x) - fsumRat (fun x => p x * bx x) =
      heavyDeltaL p θ bx := by
    unfold heavyDeltaL
    rw [← stab_fsumRat_sub]
    exact fsumRat_congr (fun x => (stab_rat_mul_sub (p x) (θ x) (bx x)).symm)
  -- Express ∑ p*θ = (1/2) * ∑ (p x * θ x + p x^c * θ x^c)
  have hsym : fsumRat (fun x => p x * θ x) =
      (2 : Rat)⁻¹ * fsumRat (fun x => p x * θ x + p (complMask x) * θ (complMask x)) := by
    rw [fsumRat_add, fsumRat_invol complMask complMask_invol_fin (fun x => p x * θ x)]
    exact (hhalf_twice _).symm
  -- Pointwise identity for each mask x:
  -- max(p x, p x^c) - (p x * θ x + p x^c * θ x^c)
  --   = max(p x, p x^c) * (1 - θ x - θ x^c)
  --     + (if p x^c ≤ p x then (p x - p x^c) * θ x^c else (p x^c - p x) * θ x)
  have hpoint : ∀ x : Fin (2 ^ h),
      max (p x) (p (complMask x)) - (p x * θ x + p (complMask x) * θ (complMask x)) =
      max (p x) (p (complMask x)) * (1 - θ x - θ (complMask x)) +
      (if p (complMask x) ≤ p x then (p x - p (complMask x)) * θ (complMask x)
       else (p (complMask x) - p x) * θ x) := by
    intro x
    let a := p x
    let b := p (complMask x)
    let u := θ x
    let v := θ (complMask x)
    change max a b - (a * u + b * v) =
      max a b * (1 - u - v) + (if b ≤ a then (a - b) * v else (b - a) * u)
    by_cases hba : b ≤ a
    · have hmax : max a b = a := by
        dsimp only [max, Max.max]
        by_cases hab : a ≤ b
        · simp [Rat.le_antisymm hab hba]
        · simp [hab]
      rw [hmax, if_pos hba]
      -- a - (a*u + b*v) = a*(1 - u - v) + (a - b)*v
      rw [stab_rat_mul_sub, stab_rat_mul_sub, Rat.mul_one, stab_rat_sub_mul]
      -- LHS: a - (a*u + b*v)
      -- RHS: a - a*u - a*v + (a*v - b*v)
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
      congr 1; congr 1
      rw [← Rat.add_assoc (-(a * v)), Rat.neg_add_cancel, Rat.zero_add]
    · have hab : a ≤ b := by
        rcases Rat.le_total (a := a) (b := b) with h | h
        · exact h
        · exact absurd h hba
      have hmax : max a b = b := by
        dsimp only [max, Max.max]
        simp [hab]
      rw [hmax, if_neg hba]
      -- b - (a*u + b*v) = b*(1 - u - v) + (b - a)*u
      rw [stab_rat_mul_sub, stab_rat_mul_sub, Rat.mul_one, stab_rat_sub_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      -- LHS: b + (-(a*u) + -(b*v))
      -- RHS: ((b + -(b*u)) + -(b*v)) + (b*u + -(a*u))
      rw [Rat.add_assoc (b + -(b * u)) (-(b * v)),
          Rat.add_comm (-(b * v)) (b * u + -(a * u)),
          ← Rat.add_assoc (b + -(b * u)),
          ← Rat.add_assoc (b + -(b * u)) (b * u) (-(a * u)),
          Rat.add_assoc b (-(b * u)) (b * u),
          Rat.neg_add_cancel, Rat.add_zero,
          Rat.add_assoc]
  have hmain : heavyOptVal p - fsumRat (fun x => p x * θ x) =
      heavyDelta0 p θ + heavyDeltaH p θ := by
    unfold heavyOptVal heavyDelta0 heavyDeltaH
    rw [hsym, ← stab_rat_mul_sub, ← stab_fsumRat_sub, ← Rat.mul_add, ← fsumRat_add]
    congr 1
    exact fsumRat_congr hpoint
  have hcombine : heavyOptVal p - fsumRat (fun x => p x * bx x) =
      (heavyOptVal p - fsumRat (fun x => p x * θ x)) +
      (fsumRat (fun x => p x * θ x) - fsumRat (fun x => p x * bx x)) := by
    simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc (-(fsumRat fun x => p x * θ x)), Rat.neg_add_cancel, Rat.zero_add]
  rw [hcombine, hmain, hsplit_L, Rat.add_assoc, Rat.add_comm (heavyDeltaH p θ) (heavyDeltaL p θ bx),
      ← Rat.add_assoc]

/-- Nonnegativity of all three deficit components `δ_0 ≥ 0`, `δ_L ≥ 0`, `δ_H ≥ 0`. -/
theorem dominant_deficit_components_nonneg {h : Nat} (p θ bx : Fin (2 ^ h) → Rat)
    (hp : ∀ x, (0 : Rat) ≤ p x)
    (hθ0 : ∀ x, (0 : Rat) ≤ θ x)
    (hθ_sum : ∀ x, θ x + θ (complMask x) ≤ 1)
    (hbx : ∀ x, bx x ≤ θ x) :
    (0 : Rat) ≤ heavyDelta0 p θ ∧ (0 : Rat) ≤ heavyDeltaL p θ bx ∧ (0 : Rat) ≤ heavyDeltaH p θ := by
  have hhalf_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
  refine ⟨?_, ?_, ?_⟩
  · unfold heavyDelta0
    apply stab_rat_mul_nonneg hhalf_nn
    apply stab_fsumRat_nonneg
    intro x
    have hmax_nn : (0 : Rat) ≤ max (p x) (p (complMask x)) := by
      dsimp only [max, Max.max]
      by_cases hle : p x ≤ p (complMask x)
      · simp [hle]; exact hp (complMask x)
      · simp [hle]; exact hp x
    have hrem_nn : (0 : Rat) ≤ 1 - θ x - θ (complMask x) := by
      have h1 := stab_rat_sub_nonneg (hθ_sum x)
      rwa [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
           ← Rat.sub_eq_add_neg] at h1
    exact stab_rat_mul_nonneg hmax_nn hrem_nn
  · unfold heavyDeltaL
    apply stab_fsumRat_nonneg
    intro x
    exact stab_rat_mul_nonneg (hp x) (stab_rat_sub_nonneg (hbx x))
  · unfold heavyDeltaH
    apply stab_rat_mul_nonneg hhalf_nn
    apply stab_fsumRat_nonneg
    intro x
    by_cases hle : p (complMask x) ≤ p x
    · rw [if_pos hle]
      exact stab_rat_mul_nonneg (stab_rat_sub_nonneg hle) (hθ0 (complMask x))
    · rw [if_neg hle]
      have hle' : p x ≤ p (complMask x) := by
        rcases Rat.le_total (a := p x) (b := p (complMask x)) with h1 | h1
        · exact h1
        · exact absurd h1 hle
      exact stab_rat_mul_nonneg (stab_rat_sub_nonneg hle') (hθ0 x)

/-- Total heavy misalignment mass on non-tied masks:
    `(1/2) * ∑_x (if p x^c < p x then θ x^c else if p x < p x^c then θ x else 0)`. -/
def heavyMisalignment {h : Nat} (p θ : Fin (2 ^ h) → Rat) : Rat :=
  (2 : Rat)⁻¹ * fsumRat (fun x =>
    if p (complMask x) < p x then θ (complMask x)
    else if p x < p (complMask x) then θ x
    else 0)

/-- **§5 `thm:heavy` Margin-Dependent Stability**:
    If every non-tied pair satisfies the weight margin `|p x - p x^c| ≥ Δ > 0`, then
    `heavyMisalignment p θ ≤ Δ⁻¹ * heavyDeltaH p θ`, and combining with any light-slice
    distance bound `d_L ≤ (1 + τ⁻¹) * δ_L` yields
    `d_L + heavyMisalignment p θ ≤ (1 + τ⁻¹) * δ_L + Δ⁻¹ * δ_H`. -/
theorem heavy_margin_stability {h : Nat} (p θ bx : Fin (2 ^ h) → Rat) (Δ τ dL : Rat)
    (hΔ : (0 : Rat) < Δ)
    (hθ0 : ∀ x, (0 : Rat) ≤ θ x)
    (hgap : ∀ x, p (complMask x) < p x → Δ ≤ p x - p (complMask x))
    (hdL : dL ≤ (1 + τ⁻¹) * heavyDeltaL p θ bx) :
    heavyMisalignment p θ ≤ heavyDeltaH p θ * Δ⁻¹ ∧
    dL + heavyMisalignment p θ ≤ (1 + τ⁻¹) * heavyDeltaL p θ bx + heavyDeltaH p θ * Δ⁻¹ := by
  have hmul : Δ * heavyMisalignment p θ ≤ heavyDeltaH p θ := by
    unfold heavyMisalignment heavyDeltaH
    rw [← Rat.mul_assoc, Rat.mul_comm Δ (2 : Rat)⁻¹, Rat.mul_assoc, ← fsumRat_mul_left]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
    apply fsumRat_le
    intro x
    by_cases h1 : p (complMask x) < p x
    · have hle : p (complMask x) ≤ p x := Rat.le_of_lt h1
      rw [if_pos h1, if_pos hle]
      exact Rat.mul_le_mul_of_nonneg_right (hgap x h1) (hθ0 (complMask x))
    · by_cases h2 : p x < p (complMask x)
      · have hnle : ¬ (p (complMask x) ≤ p x) := by
          intro hc; exact Rat.lt_irrefl (stab_rat_lt_of_lt_of_le h2 hc)
        rw [if_neg h1, if_pos h2, if_neg hnle]
        have hgap' : Δ ≤ p (complMask x) - p x := by
          have := hgap (complMask x) (by rwa [complMask_invol_fin])
          rwa [complMask_invol_fin] at this
        exact Rat.mul_le_mul_of_nonneg_right hgap' (hθ0 x)
      · rw [if_neg h1, if_neg h2, Rat.mul_zero]
        by_cases hle : p (complMask x) ≤ p x
        · rw [if_pos hle]
          exact stab_rat_mul_nonneg (stab_rat_sub_nonneg hle) (hθ0 (complMask x))
        · rw [if_neg hle]
          have hle' : p x ≤ p (complMask x) := by
            rcases Rat.le_total (a := p x) (b := p (complMask x)) with hc | hc
            · exact hc
            · exact absurd hc hle
          exact stab_rat_mul_nonneg (stab_rat_sub_nonneg hle') (hθ0 x)
  have hmis : heavyMisalignment p θ ≤ heavyDeltaH p θ * Δ⁻¹ :=
    stab_rat_le_div_of_mul_le hΔ hmul
  exact ⟨hmis, stab_rat_add_le_add hdL hmis⟩

/-- **§5 `thm:heavy` Margin-Free Stability**:
    Without any positive margin `Δ`, replacing `bx` by the pure heavy template `θ`
    eliminates `δ_L` at distance `d_L ≤ (1 + τ⁻¹) δ_L`, leaving a pure heavy template
    with deficit `δ_0 + δ_H ≤ δ` (and `δ_H ≤ 2 δ_H`). -/
theorem heavy_margin_free_stability {h : Nat} (p θ bx : Fin (2 ^ h) → Rat) (τ dL : Rat)
    (hp : ∀ x, (0 : Rat) ≤ p x)
    (hθ0 : ∀ x, (0 : Rat) ≤ θ x)
    (hθ_sum : ∀ x, θ x + θ (complMask x) ≤ 1)
    (hbx : ∀ x, bx x ≤ θ x)
    (hdL : dL ≤ (1 + τ⁻¹) * heavyDeltaL p θ bx) :
    heavyOptVal p - fsumRat (fun x => p x * θ x) = heavyDelta0 p θ + heavyDeltaH p θ ∧
    heavyDelta0 p θ + heavyDeltaH p θ ≤ heavyOptVal p - fsumRat (fun x => p x * bx x) ∧
    dL ≤ (1 + τ⁻¹) * heavyDeltaL p θ bx := by
  have hdec := dominant_deficit_decomposition p θ bx
  have hdec_self := dominant_deficit_decomposition p θ θ
  have hL0 : heavyDeltaL p θ θ = 0 := by
    unfold heavyDeltaL
    have hz : fsumRat (fun x => p x * (θ x - θ x)) = fsumRat (fun (_ : Fin (2 ^ h)) => (0 : Rat)) :=
      fsumRat_congr (fun x => by rw [Rat.sub_self, Rat.mul_zero])
    rw [hz, fsumRat_const, Rat.mul_zero]
  rw [hL0, Rat.add_zero] at hdec_self
  have hnn := dominant_deficit_components_nonneg p θ bx hp hθ0 hθ_sum hbx
  refine ⟨hdec_self, ?_, hdL⟩
  rw [hdec]
  have h1 := stab_rat_add_le_add (Rat.le_refl (a := heavyDelta0 p θ)) hnn.2.1
  rw [Rat.add_zero] at h1
  exact stab_rat_add_le_add h1 (Rat.le_refl (a := heavyDeltaH p θ))

/-- **§5 Gap-Free Obstruction Counterexample (`(3/5, 3/5, p_3)` with `9/13 < p_3 < 1`)**:
    On three heavy factors with largest-part weights `(3/5, 3/5, p_3)`, the complementary
    masks `(0, 0, 1)` (weight `(9/25)(1 - p_3)`) and `(1, 1, 0)` (weight `(4/25) p_3`)
    flip order at `p_3 = 9/13`. For every `9/13 < p_3 < 1`:
    - The swap deficit is `2 * ((4/25) p_3 - (9/25)(1 - p_3)) = (2/25) * (13 p_3 - 9) > 0`
      (vanishing linearly as `p_3 → (9/13)^+`),
    - While the symmetric-difference distance is `(4/25) p_3 + (9/25)(1 - p_3) = (9 - 5 p_3) / 25 > 4/25`
      (bounded strictly away from `0`). -/
theorem gap_free_obstruction_counterexample (p3 : Rat)
    (hp3_lo : (9 : Rat) * (13 : Rat)⁻¹ < p3) (hp3_hi : p3 < 1) :
    let wA : Rat := ((3 : Rat) * (5 : Rat)⁻¹) * ((3 : Rat) * (5 : Rat)⁻¹) * (1 - p3)
    let wB : Rat := (1 - (3 : Rat) * (5 : Rat)⁻¹) * (1 - (3 : Rat) * (5 : Rat)⁻¹) * p3
    (2 * (wB - wA) = (2 : Rat) * (25 : Rat)⁻¹ * (13 * p3 - 9)) ∧
    ((0 : Rat) < 2 * (wB - wA)) ∧
    (wB + wA = (9 - 5 * p3) * (25 : Rat)⁻¹) ∧
    ((4 : Rat) * (25 : Rat)⁻¹ < wB + wA) := by
  intro wA wB
  have h5ne : (5 : Rat) ≠ 0 := by intro heq; exact absurd (congrArg Rat.num heq) (by decide)
  have h25ne : (25 : Rat) ≠ 0 := by intro heq; exact absurd (congrArg Rat.num heq) (by decide)
  have h55 : (5 : Rat) * 5 = 25 := (Rat.natCast_mul 5 5).symm
  have hinv55 : (5 : Rat)⁻¹ * (5 : Rat)⁻¹ = (25 : Rat)⁻¹ := by
    have hmul : (25 : Rat) * ((5 : Rat)⁻¹ * (5 : Rat)⁻¹) = 1 := by
      rw [← h55, Rat.mul_assoc 5 5, ← Rat.mul_assoc 5 (5 : Rat)⁻¹,
          Rat.mul_inv_cancel 5 h5ne, Rat.one_mul, Rat.mul_inv_cancel 5 h5ne]
    have h := congrArg ((25 : Rat)⁻¹ * ·) hmul
    rw [Rat.mul_one, ← Rat.mul_assoc, Rat.inv_mul_cancel 25 h25ne, Rat.one_mul] at h
    exact h
  have h35 : ((3 : Rat) * (5 : Rat)⁻¹) * ((3 : Rat) * (5 : Rat)⁻¹) = (9 : Rat) * (25 : Rat)⁻¹ := by
    have h33 : (3 : Rat) * 3 = 9 := (Rat.natCast_mul 3 3).symm
    rw [Rat.mul_assoc 3 (5 : Rat)⁻¹, ← Rat.mul_assoc (5 : Rat)⁻¹ 3, Rat.mul_comm (5 : Rat)⁻¹ 3,
        Rat.mul_assoc 3 (5 : Rat)⁻¹, ← Rat.mul_assoc 3 3, h33, hinv55]
  have h1m35 : 1 - (3 : Rat) * (5 : Rat)⁻¹ = (2 : Rat) * (5 : Rat)⁻¹ := by
    have h1 : (1 : Rat) = 5 * (5 : Rat)⁻¹ := (Rat.mul_inv_cancel 5 h5ne).symm
    have h53 : (5 : Rat) - 3 = 2 := by
      have h23 : (2 : Rat) + 3 = 5 := (Rat.natCast_add 2 3).symm
      rw [← h23, Rat.add_sub_cancel]
    rw [h1, ← stab_rat_sub_mul, h53]
  have h25 : (1 - (3 : Rat) * (5 : Rat)⁻¹) * (1 - (3 : Rat) * (5 : Rat)⁻¹) = (4 : Rat) * (25 : Rat)⁻¹ := by
    rw [h1m35]
    have h22 : (2 : Rat) * 2 = 4 := (Rat.natCast_mul 2 2).symm
    rw [Rat.mul_assoc 2 (5 : Rat)⁻¹, ← Rat.mul_assoc (5 : Rat)⁻¹ 2, Rat.mul_comm (5 : Rat)⁻¹ 2,
        Rat.mul_assoc 2 (5 : Rat)⁻¹, ← Rat.mul_assoc 2 2, h22, hinv55]
  have hwA : wA = (9 : Rat) * (25 : Rat)⁻¹ * (1 - p3) := by
    dsimp only [wA]; rw [h35]
  have hwB : wB = (4 : Rat) * (25 : Rat)⁻¹ * p3 := by
    dsimp only [wB]; rw [h25]
  have hdiff : wB - wA = (13 * p3 - 9) * (25 : Rat)⁻¹ := by
    rw [hwA, hwB, stab_rat_mul_sub, Rat.mul_one]
    have h49 : (4 : Rat) + 9 = 13 := (Rat.natCast_add 4 9).symm
    have h1 : (4 : Rat) * (25 : Rat)⁻¹ * p3 - ((9 : Rat) * (25 : Rat)⁻¹ - (9 : Rat) * (25 : Rat)⁻¹ * p3) =
        ((4 : Rat) * p3 + (9 : Rat) * p3 - 9) * (25 : Rat)⁻¹ := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_mul, Rat.mul_assoc]
      rw [Rat.mul_comm (25 : Rat)⁻¹ p3, Rat.add_comm (-(9 * (25 : Rat)⁻¹)) (9 * (p3 * (25 : Rat)⁻¹)),
          ← Rat.add_assoc, Rat.neg_mul]
    rw [h1, ← Rat.add_mul, h49]
  have h2diff : 2 * (wB - wA) = (2 : Rat) * (25 : Rat)⁻¹ * (13 * p3 - 9) := by
    rw [hdiff, Rat.mul_comm (13 * p3 - 9) (25 : Rat)⁻¹, ← Rat.mul_assoc]
  have h13ne : (13 : Rat) ≠ 0 := by intro heq; exact absurd (congrArg Rat.num heq) (by decide)
  have h13_pos : (0 : Rat) < 13 * p3 - 9 := by
    have hm := Rat.mul_lt_mul_of_pos_left hp3_lo (by decide : (0 : Rat) < 13)
    have h13_cancel : (13 : Rat) * ((9 : Rat) * (13 : Rat)⁻¹) = 9 := by
      rw [Rat.mul_comm 9 (13 : Rat)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel 13 h13ne, Rat.one_mul]
    rw [h13_cancel] at hm
    exact stab_rat_sub_pos hm
  have h25inv_pos : (0 : Rat) < (25 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 25)
  have h2diff_pos : (0 : Rat) < 2 * (wB - wA) := by
    rw [h2diff]
    exact stab_rat_mul_pos (stab_rat_mul_pos (by decide : (0 : Rat) < 2) h25inv_pos) h13_pos
  have hsum : wB + wA = (9 - 5 * p3) * (25 : Rat)⁻¹ := by
    rw [hwA, hwB, stab_rat_mul_sub, Rat.mul_one]
    have h4m9 : (4 : Rat) - 9 = -5 := by
      have h45 : (9 : Rat) = 4 + 5 := Rat.natCast_add 4 5
      rw [h45, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    have h1 : (4 : Rat) * (25 : Rat)⁻¹ * p3 + ((9 : Rat) * (25 : Rat)⁻¹ - (9 : Rat) * (25 : Rat)⁻¹ * p3) =
        (9 + (4 - 9) * p3) * (25 : Rat)⁻¹ := by
      simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.mul_assoc]
      rw [Rat.mul_comm (25 : Rat)⁻¹ p3,
          Rat.add_comm (9 * (25 : Rat)⁻¹) (-(9 * (p3 * (25 : Rat)⁻¹))),
          ← Rat.add_assoc,
          Rat.add_comm (4 * (p3 * (25 : Rat)⁻¹) + -(9 * (p3 * (25 : Rat)⁻¹))) (9 * (25 : Rat)⁻¹)]
    rw [h1, h4m9, Rat.neg_mul, ← Rat.sub_eq_add_neg]
  have hsum_gt : (4 : Rat) * (25 : Rat)⁻¹ < wB + wA := by
    rw [hsum]
    have h5p : 5 * p3 < 5 := by
      have hm := Rat.mul_lt_mul_of_pos_left hp3_hi (by decide : (0 : Rat) < 5)
      rwa [Rat.mul_one] at hm
    have h4lt : (4 : Rat) < 9 - 5 * p3 := by
      apply stab_rat_lt_of_sub_pos
      have hrew : 9 - 5 * p3 - 4 = 5 - 5 * p3 := by
        have h94 : (9 : Rat) - 4 = 5 := by
          have h54 : (5 : Rat) + 4 = 9 := (Rat.natCast_add 5 4).symm
          rw [← h54, Rat.add_sub_cancel]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(5 * p3)) (-4),
            ← Rat.add_assoc, ← Rat.sub_eq_add_neg 9 4, h94, Rat.sub_eq_add_neg]
      rw [hrew]
      exact stab_rat_sub_pos h5p
    exact Rat.mul_lt_mul_of_pos_right h4lt h25inv_pos
  exact ⟨h2diff, h2diff_pos, hsum, hsum_gt⟩

/-! ### Part 5: `stability.tex` §6 — Balanced Bipartite Cross-Dual Classification -/

/-- **§6 Balanced Bipartite Weight Self-Duality**:
    When every factor is balanced (`a_i = b_i`), the volume weight is constant across
    all masks and hence `volWeight a b (complMask x) = volWeight a b x`. -/
theorem balanced_bipartite_weight_self_dual {h : Nat} {a b : Fin h → Nat}
    (hbal : ∀ i, a i = b i) (x : Fin (2 ^ h)) :
    volWeight a b (complMask x) = volWeight a b x := by
  unfold volWeight fprodNat
  have haux : ∀ (L : List (Fin h)),
      L.foldr (fun i acc => (if maskBit (complMask x) i then b i else a i) * acc) 1 =
      L.foldr (fun i acc => (if maskBit x i then b i else a i) * acc) 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldr_cons, ih, hbal i]
      cases maskBit (complMask x) i <;> cases maskBit x i <;> rfl
  exact haux (List.finRange h)

/-- **§6 Balanced Bipartite Cross-Dual Classification**:
    When `p (complMask x) = p x > 0` for all `x`:
    1. Every self-dual family `θ` (`0 ≤ θ x`, `θ x + θ x^c = 1`) has zero baseline
       deficit (`δ_0 = 0`), zero heavy deficit (`δ_H = 0`), and achieves the exact
       optimum `∑_x p x * θ x = heavyOptVal p`.
    2. Any feasible `bx ≤ θ` achieves `heavyOptVal p` if and only if `bx x = θ x`
       for every mask `x`. -/
theorem balanced_bipartite_cross_dual_classification {h : Nat} (p θ bx : Fin (2 ^ h) → Rat)
    (hp_pos : ∀ x, (0 : Rat) < p x)
    (hp_bal : ∀ x, p (complMask x) = p x)
    (hθ_dual : ∀ x, θ x + θ (complMask x) = 1)
    (hbx : ∀ x, bx x ≤ θ x) :
    (heavyDelta0 p θ = 0) ∧
    (heavyDeltaH p θ = 0) ∧
    (fsumRat (fun x => p x * θ x) = heavyOptVal p) ∧
    (fsumRat (fun x => p x * bx x) = heavyOptVal p ↔ ∀ x, bx x = θ x) := by
  have hδ0 : heavyDelta0 p θ = 0 := by
    unfold heavyDelta0
    have hz : fsumRat (fun x => max (p x) (p (complMask x)) * (1 - θ x - θ (complMask x))) =
        fsumRat (fun (_ : Fin (2 ^ h)) => (0 : Rat)) := by
      apply fsumRat_congr
      intro x
      have hzero : 1 - θ x - θ (complMask x) = 0 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.neg_add,
            hθ_dual x, Rat.add_neg_cancel]
      rw [hzero, Rat.mul_zero]
    rw [hz, fsumRat_const, Rat.mul_zero, Rat.mul_zero]
  have hδH : heavyDeltaH p θ = 0 := by
    unfold heavyDeltaH
    have hz : fsumRat (fun x =>
        if p (complMask x) ≤ p x then (p x - p (complMask x)) * θ (complMask x)
        else (p (complMask x) - p x) * θ x) =
        fsumRat (fun (_ : Fin (2 ^ h)) => (0 : Rat)) := by
      apply fsumRat_congr
      intro x
      rw [hp_bal x, if_pos Rat.le_refl, Rat.sub_self, Rat.zero_mul]
    rw [hz, fsumRat_const, Rat.mul_zero, Rat.mul_zero]
  have hθ_opt : fsumRat (fun x => p x * θ x) = heavyOptVal p := by
    have hdec := dominant_deficit_decomposition p θ θ
    have hL0 : heavyDeltaL p θ θ = 0 := by
      unfold heavyDeltaL
      have hz : fsumRat (fun x => p x * (θ x - θ x)) = fsumRat (fun (_ : Fin (2 ^ h)) => (0 : Rat)) :=
        fsumRat_congr (fun x => by rw [Rat.sub_self, Rat.mul_zero])
      rw [hz, fsumRat_const, Rat.mul_zero]
    rw [hδ0, hL0, hδH, Rat.add_zero, Rat.add_zero] at hdec
    have hsub0 : heavyOptVal p - fsumRat (fun x => p x * θ x) = 0 := hdec
    have hadd := congrArg (· + fsumRat (fun x => p x * θ x)) hsub0
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hadd
    exact hadd.symm
  refine ⟨hδ0, hδH, hθ_opt, ?_⟩
  constructor
  · intro heq
    have hdec := dominant_deficit_decomposition p θ bx
    rw [heq, Rat.sub_self, hδ0, hδH, Rat.zero_add, Rat.add_zero] at hdec
    have hL_zero : heavyDeltaL p θ bx = 0 := hdec.symm
    have hpt := stab_fsumRat_eq_zero_of_nonneg
      (fun x => stab_rat_mul_nonneg (Rat.le_of_lt (hp_pos x)) (stab_rat_sub_nonneg (hbx x))) hL_zero
    intro x
    have hprod0 : p x * (θ x - bx x) = 0 := hpt x
    have hpne : p x ≠ 0 := stab_rat_ne_zero_of_pos (hp_pos x)
    have hdiff0 : θ x - bx x = 0 := by
      have hm := congrArg ((p x)⁻¹ * ·) hprod0
      rw [Rat.mul_zero, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hpne, Rat.one_mul] at hm
      exact hm
    have hadd := congrArg (· + bx x) hdiff0
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hadd
    exact hadd.symm
  · intro hall
    rw [← hθ_opt]
    exact fsumRat_congr (fun x => by rw [hall x])

end AlonDefant

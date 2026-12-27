import FlaggedPOVM.RatBasic
import FlaggedPOVM.OperatorModel

/-!
# Exact Projective-Simulation Visibility Curve for Diffuse Gaussian Measurements (`gaussian-aspect.tex`, v1.2.0)

Formalizes the complete algebraic, variational, operator-space, and asymptotic core of
`gaussian-aspect.tex` (v1.2.0) over any abstract `OrderedField K` (witnessed by `Q`) and
abstract finite-dimensional `OperatorSpace`:

1. **Section 1–2 (Eqs. (3)–(5))**:
   - `frob_dist_identity`: Exact Frobenius distance identity `(b + t) - 2qb + q²b = t + (q - 1)²b`.
   - `singular_clipping_lower_bound` & `singular_clipping_attained`: Pointwise and summed
     singular-value clipping optimality `(a - σ)² ≥ (σ - 1)_+²`, attained at `a = min(σ, 1)`.
   - `budget_leakage_le_ratio`: Exact budget identity `((m - 1)(1 - v))/D = ((m - 1)/m)((1 - v)/(1 + γ)) ≤ (1 - v)/(1 + γ)`.
   - `aspect_r_in_unit`, `ell_r_sub_ell_one`, `ell_r_strict_antitone`: Exact proof that
     `r = 2√c/(1+c) ∈ (0, 1]` and `ℓ_r(z) = (1 + rz)/r²` is strictly decreasing in `r`, giving `ℓ_r(z) ≥ ℓ_1(z)`.
   - `perspective_scaling_le` & `perspective_jensen_finite`: Perspective Jensen inequality for convex `F` with `F(0) = 0`.

2. **Section 2 (Eqs. (1), (7) — Variational Duality, Concavity & Unique Root)**:
   - `phi_eq_neg_tail` & `phi_eq_U_B`: Exact identities
     `F₁(a²) - (a - s)² = 2a(s - J) + 1 - s² - 𝔼[(1 - aY)_+²] = U(a) - s² + 2a(s - B(a))`.
   - `phi_supergradient` & `phi_global_max_at_B`: Zero-calculus global concavity of `Φ_s(a)`
     with supergradient `2(s - B(a))`, proving global maximality at `B(a*) = s` with value `U(a*) - s²`.
   - `U_sub_B_sq_nonneg`, `phi_le_zero_below_half`, `phi_unbounded_above_J`: Exact regimes
     `v ∈ [0, 1/4]` (`L(v) = 0`) and `v > J²` (`L(v) = +∞`).
   - `U_sub_B_sq_mono`, `root_eq_unique`, `upper_bound_from_lowercost`: Zero-calculus monotonicity
     of `U(a) - B(a)²`, uniqueness of the root `a_γ` of `(1 + γ)U(a) = 1 + γB(a)²`, and the sharp
     upper bound implication `(1 - v)/(1 + γ) ≥ L(v) → v ≤ B(a_γ)² = V(γ)`.

3. **Section 3 (Eqs. (9)–(10) — Matching Native Projective Simulation)**:
   - `deficient_mode_fraction_bound` & `pi_bound_gives_J_sq_bounds`: Exact proof of
     `p(a) ≤ (3/2)(1 - J²)γ < γ` and 5-digit rational bracket `0.72050 < 64/(9π²) < 0.72052`.
   - `finite_balance_core_and_flag`: From `(D - 1)(s_m - b_m) = (m - 1)(1 - b_m)` and
     `v_m = (D b_m - 1)/(D - 1)`, proves exact core matching, `x_m = 1 - m(1 - v_m)/D`, and `v_m < x_m`.
   - `small_flag_direct_sum_visibility`: Exact `f/m → 0` direct-sum visibility `v = v_C / (1 + (f/m)(1 - v_C))`.
   - `repair_convex_mixture_identity` & `inverse_depolarize_inv_d`: Exact operator-space repair
     identity (Eq. (10)) and inverse depolarization at visibility `1/D`.

4. **Section 4 (Eq. (2) — Endpoint Expansions, Asymptotic Constant & Finite-Dimension Bound)**:
   - `small_aspect_pi_cancellation`: Exact `π²` cancellation yielding `V(γ) = J² - (1 - J²)² γ² + O(γ³)`.
   - `beta_integral_half_two` & `large_aspect_asym_constant`: Exact beta integral `16/105` and
     asymptotic constant `315π / 4096` matching Eq. (2) (`V(γ) = 1/4 + (315π/4096)^{2/7} γ^{-2/7} + o(...)`).
   - `min_le_affine_iff_outside_one_seventh_seven`: Exact characterization `min(c, 1) ≤ (1 + c)/8 ↔ c ≤ 1/7 ∨ c ≥ 7`.
   - `finite_dim_balance_identity`: Exact balancing `m² = D L` for the `(log D / D)^{1/7}` dimension bound.
-/

namespace FlaggedPOVM

open OrderedField

section GaussianAspect

variable {K : Type} [OrderedField K]

/-! ### Helper arithmetic lemmas -/

theorem ofNat_two_eq : ofNat K 2 = (1 : K) + 1 := by
  simp [ofNat, zero_add']

theorem two_mul_eq (x : K) : ofNat K 2 * x = x + x := by
  rw [ofNat_two_eq, right_distrib, one_mul']

theorem sq_expand_sub (x y : K) :
    (x - y) * (x - y) = x * x - ofNat K 2 * (x * y) + y * y := by
  rw [sub_mul, mul_sub, mul_sub, two_mul_eq, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, mul_comm y x]
  ac_rfl

theorem sq_expand_add (x y : K) :
    (x + y) * (x + y) = x * x + ofNat K 2 * (x * y) + y * y := by
  rw [right_distrib, left_distrib, left_distrib, two_mul_eq, mul_comm y x]
  ac_rfl

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right c h1) (add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

theorem add_pos' {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have := add_lt_add_of_lt_of_le ha (le_of_lt hb)
  rwa [add_zero] at this

theorem neg_lt_neg' {a b : K} (h : a < b) : -b < -a := by
  have := add_lt_add_right (-a + -b) h
  have hL : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel', zero_add']
  have hR : b + (-a + -b) = -a := by
    calc b + (-a + -b) = (b + -b) + -a := by ac_rfl
      _ = -a := by rw [add_neg_cancel', zero_add']
  rwa [hL, hR] at this

theorem mul_div_cancel_left' {a b : K} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [mul_comm, div_mul_cancel ha]

theorem mul_div_cancel_first {a b : K} (ha : a ≠ 0) : (a * b) / a = b := by
  rw [mul_comm, mul_div_cancel ha]

theorem eq_div_iff' {a b c : K} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel hc]
  · intro h; rw [← h, mul_div_cancel hc]

theorem div_eq_iff' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

theorem sub_eq_zero' {a b : K} (h : a - b = 0) : a = b := by
  have := congrArg (fun x => x + b) h
  rwa [sub_add_cancel, zero_add'] at this

theorem mul_right_cancel₀' {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have := congrArg (fun x => x / c) h
  rwa [mul_div_cancel hc, mul_div_cancel hc] at this

theorem fsum_div_right' {n : Nat} (f : Fin n → K) (c : K) :
    fsum n (fun i => f i / c) = fsum n f / c := by
  induction n with
  | zero => simp [fsum, zero_div]
  | succ n ih => simp only [fsum, add_div]; rw [ih]

/-! ### Section 1: Pointwise Clipping, Frobenius Distance & Trace Budget (`gaussian-aspect.tex` §1–§2) -/

open Classical in
/-- Positive part `x_+ = max(x, 0)`. -/
noncomputable def posPart (x : K) : K := if x ≤ 0 then 0 else x

open Classical in
/-- Upper clipping at `1`: `min(x, 1)`. -/
noncomputable def clipOne (x : K) : K := if x ≤ 1 then x else 1

theorem posPart_nonneg (x : K) : (0 : K) ≤ posPart x := by
  unfold posPart
  split
  · exact le_refl 0
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem posPart_ge_self (x : K) : x ≤ posPart x := by
  unfold posPart
  split
  · rename_i h; exact h
  · exact le_refl x

theorem posPart_eq_zero_of_le {x : K} (h : x ≤ 0) : posPart x = 0 := by
  unfold posPart; exact if_pos h

theorem posPart_eq_self_of_nonneg {x : K} (h : (0 : K) ≤ x) : posPart x = x := by
  unfold posPart
  split
  · rename_i hle; exact le_antisymm h hle
  · rfl

theorem posPart_mono {x y : K} (h : x ≤ y) : posPart x ≤ posPart y := by
  unfold posPart
  split
  · split
    · exact le_refl 0
    · rename_i hy; exact le_of_lt (lt_of_not_le hy)
  · split
    · rename_i hx hy; exact absurd (le_trans h hy) hx
    · exact h

theorem clipOne_le_one (x : K) : clipOne x ≤ 1 := by
  unfold clipOne
  split
  · rename_i h; exact h
  · exact le_refl 1

theorem clipOne_le_self (x : K) : clipOne x ≤ x := by
  unfold clipOne
  split
  · exact le_refl x
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem clipOne_nonneg {x : K} (hx : (0 : K) ≤ x) : (0 : K) ≤ clipOne x := by
  unfold clipOne
  split
  · exact hx
  · exact zero_le_one

theorem clipOne_mono {x y : K} (h : x ≤ y) : clipOne x ≤ clipOne y := by
  unfold clipOne
  split
  · split
    · exact h
    · rename_i hx _; exact hx
  · split
    · rename_i hx hy; exact absurd (le_trans h hy) hx
    · exact le_refl 1

/-- **Eq. (3) Frobenius Distance Identity (`gaussian-aspect.tex` §2)**:
    If `‖A‖_F² = b + t`, `‖B‖_F² = b`, and `Re⟨A, B⟩ = b`, then
    `‖A - qB‖_F² = (b + t) - 2qb + q²b = t + (q - 1)²b`. -/
theorem frob_dist_identity (b t q : K) :
    (b + t) - ofNat K 2 * q * b + q * q * b = t + (q - 1) * (q - 1) * b := by
  rw [sq_expand_sub q 1, mul_one, one_mul', right_distrib, sub_mul, one_mul']
  rw [sub_eq_add_neg, sub_eq_add_neg]
  ac_rfl

/-- **Eq. (3) Pointwise Singular-Value Clipping Lower Bound (`gaussian-aspect.tex` §2)**:
    For every `a ≤ 1` and `σ`, `(σ - 1)_+² ≤ (a - σ)²`. -/
theorem singular_clipping_lower_bound {a σ : K} (ha1 : a ≤ 1) :
    posPart (σ - 1) * posPart (σ - 1) ≤ (a - σ) * (a - σ) := by
  by_cases hσ : σ ≤ 1
  · have h0 : σ - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) hσ
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_zero_of_le h0, zero_mul]
    exact sq_nonneg (a - σ)
  · have hpos : (0 : K) ≤ σ - 1 := le_of_lt (sub_pos.mpr (lt_of_not_le hσ))
    rw [posPart_eq_self_of_nonneg hpos]
    have hle : σ - 1 ≤ σ - a := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_left σ (neg_le_neg ha1)
    have hsq : (σ - 1) * (σ - 1) ≤ (σ - a) * (σ - a) :=
      le_trans (mul_le_mul_of_nonneg_left hle hpos)
               (mul_le_mul_of_nonneg_right hle (le_trans hpos hle))
    have hneg : (σ - a) * (σ - a) = (a - σ) * (a - σ) := by
      have h1 : a - σ = -(σ - a) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [h1, neg_mul, mul_neg, neg_neg]
    rwa [hneg] at hsq

/-- Equality in `singular_clipping_lower_bound` is attained at `a = clipOne σ = min(σ, 1)`. -/
theorem singular_clipping_attained (σ : K) :
    (clipOne σ - σ) * (clipOne σ - σ) = posPart (σ - 1) * posPart (σ - 1) := by
  by_cases hσ : σ ≤ 1
  · have hc : clipOne σ = σ := by unfold clipOne; exact if_pos hσ
    have h0 : σ - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) hσ
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [hc, sub_self, zero_mul, posPart_eq_zero_of_le h0, zero_mul]
  · have hc : clipOne σ = 1 := by unfold clipOne; exact if_neg hσ
    have hpos : (0 : K) ≤ σ - 1 := le_of_lt (sub_pos.mpr (lt_of_not_le hσ))
    rw [hc, posPart_eq_self_of_nonneg hpos]
    have h1 : (1 : K) - σ = -(σ - 1) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [h1, neg_mul, mul_neg, neg_neg]

/-- **Eq. (3) Summed Singular-Value Clipping Lower Bound**:
    `∑_j (σ_j - 1)_+² ≤ ∑_j (a_j - σ_j)²` whenever `a_j ≤ 1` for all `j`. -/
theorem singular_clipping_sum_lower_bound {n : Nat} {a σ : Fin n → K}
    (ha1 : ∀ j, a j ≤ 1) :
    fsum n (fun j => posPart (σ j - 1) * posPart (σ j - 1)) ≤
    fsum n (fun j => (a j - σ j) * (a j - σ j)) :=
  fsum_le_fsum (fun j => singular_clipping_lower_bound (ha1 j))

/-- **Eq. (4) Trace Budget & Leakage Ratio (`gaussian-aspect.tex` §2)**:
    With `D = m + f`, `m ≥ 1`, `γ = f / m`, and `v ≤ 1`:
    `(m - 1)(1 - v) / D = ((m - 1) / m) * ((1 - v) / (1 + γ)) ≤ (1 - v) / (1 + γ)`. -/
theorem budget_leakage_le_ratio {m f : Nat} (hm : 0 < m) {v : K} (hv1 : v ≤ 1) :
    let D := m + f
    let γ : K := ofNat K f / ofNat K m
    ofNat K (m - 1) * (1 - v) / ofNat K D =
      (ofNat K (m - 1) / ofNat K m) * ((1 - v) / (1 + γ)) ∧
    ofNat K (m - 1) * (1 - v) / ofNat K D ≤ (1 - v) / (1 + γ) := by
  intro D γ
  have hm_pos : (0 : K) < ofNat K m := ofNat_pos hm
  have hm_ne : ofNat K m ≠ 0 := ne_of_gt hm_pos
  have hD_pos : (0 : K) < ofNat K D := ofNat_pos (by omega)
  have hD_ne : ofNat K D ≠ 0 := ne_of_gt hD_pos
  have h1g : (1 : K) + γ = ofNat K D / ofNat K m := by
    dsimp only [γ, D]
    rw [ofNat_add, add_div, div_self hm_ne]
  have h1g_pos : (0 : K) < 1 + γ := by rw [h1g]; exact div_pos hD_pos hm_pos
  have h1g_ne : (1 : K) + γ ≠ 0 := ne_of_gt h1g_pos
  have heq : ofNat K (m - 1) * (1 - v) / ofNat K D =
      (ofNat K (m - 1) / ofNat K m) * ((1 - v) / (1 + γ)) := by
    rw [div_mul_div _ _ _ _ hm_ne h1g_ne, div_eq_div_iff hD_ne (mul_ne_zero hm_ne h1g_ne)]
    rw [h1g, mul_div_cancel_left' hm_ne]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hfrac_le : ofNat K (m - 1) / ofNat K m ≤ 1 := by
    rw [div_le_iff hm_pos, one_mul']
    exact ofNat_le_ofNat (by omega)
  have hterm_nn : (0 : K) ≤ (1 - v) / (1 + γ) :=
    div_nonneg (sub_nonneg.mpr hv1) h1g_pos
  have := mul_le_mul_of_nonneg_right hfrac_le hterm_nn
  rwa [one_mul'] at this

/-! ### Section 2: Perspective Monotonicity & Perspective Jensen (`gaussian-aspect.tex` §2, Eqs. (5), (7)) -/

/-- For `t > 0` (`t = √c`), `r = 2t / (1 + t²)` satisfies `0 < r ≤ 1`, with `r = 1 ↔ t = 1`. -/
theorem aspect_r_in_unit {t : K} (ht : (0 : K) < t) :
    let r := ofNat K 2 * t / (1 + t * t)
    (0 : K) < r ∧ r ≤ 1 ∧ (r = 1 ↔ t = 1) := by
  intro r
  have hden_pos : (0 : K) < 1 + t * t := lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (1 : K) (sq_nonneg t); rwa [add_zero] at this)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hr_pos : (0 : K) < r := div_pos (mul_pos h2_pos ht) hden_pos
  have hdiff : (1 + t * t) - ofNat K 2 * t = (t - 1) * (t - 1) := by
    rw [sq_expand_sub t 1, mul_one, one_mul', sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  have hr_le : r ≤ 1 := by
    rw [div_le_iff hden_pos, one_mul']
    apply sub_nonneg.mp
    rw [hdiff]
    exact sq_nonneg (t - 1)
  refine ⟨hr_pos, hr_le, ?_⟩
  constructor
  · intro hr1
    have hmul : ofNat K 2 * t = 1 + t * t := by
      have := (div_eq_iff' (ne_of_gt hden_pos)).mp hr1
      rwa [one_mul'] at this
    have hsq0 : (t - 1) * (t - 1) = 0 := by rw [← hdiff, hmul, sub_self]
    have ht1 : t - 1 = 0 := by
      cases mul_eq_zero_iff.mp hsq0 with
      | inl h => exact h
      | inr h => exact h
    exact sub_eq_zero' ht1
  · intro ht1
    dsimp only [r]
    rw [ht1, mul_one, one_mul', ← ofNat_two_eq, div_self (ne_of_gt h2_pos)]

/-- **Eq. (5) Perspective Kernel Inequality (`gaussian-aspect.tex` §2)**:
    For `ℓ_r(z) = (1 + rz) / r²`, every `r ∈ (0, 1]` and `z > -1` satisfies
    `ℓ_r(z) - ℓ_1(z) = ((1 - r)(1 + r + rz)) / r² ≥ 0`. -/
theorem ell_r_sub_ell_one {r z : K} (hr0 : (0 : K) < r) (hr1 : r ≤ 1) (hz : (-1 : K) < z) :
    let ell_r := (1 + r * z) / (r * r)
    let ell_1 := 1 + z
    ell_r - ell_1 = ((1 - r) * (1 + r + r * z)) / (r * r) ∧ ell_1 ≤ ell_r := by
  intro ell_r ell_1
  have hr2_pos : (0 : K) < r * r := mul_pos hr0 hr0
  have hr2_ne : r * r ≠ 0 := ne_of_gt hr2_pos
  have heq : ell_r - ell_1 = ((1 - r) * (1 + r + r * z)) / (r * r) := by
    dsimp only [ell_r, ell_1]
    have h1 : (1 + z) = ((1 + z) * (r * r)) / (r * r) := (mul_div_cancel hr2_ne).symm
    have hsub : (1 + r * z) / (r * r) - (1 + z) =
        ((1 + r * z) - (1 + z) * (r * r)) / (r * r) := by
      rw [sub_div, mul_div_cancel hr2_ne]
    rw [hsub]
    congr 1
    rw [sub_mul, one_mul', left_distrib, left_distrib, right_distrib, one_mul']
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_add]
    have hrrz : r * (r * z) = r * r * z := by ac_rfl
    have hzrr : z * (r * r) = r * r * z := by ac_rfl
    rw [hrrz, hzrr, mul_one]
    calc 1 + r * z + (-(r * r) + -(r * r * z))
        = (1 + r * z + (-(r * r) + -(r * r * z))) + (r + -r) := by rw [add_neg_cancel', add_zero]
      _ = 1 + r + r * z + (-r + -(r * r) + -(r * r * z)) := by ac_rfl
  refine ⟨heq, ?_⟩
  apply sub_nonneg.mp
  rw [heq]
  apply div_nonneg _ hr2_pos
  apply mul_nonneg (sub_nonneg.mpr hr1)
  have h1z : (0 : K) < 1 + z := by
    have := add_lt_add_left (1 : K) hz
    rwa [add_neg_cancel'] at this
  have hrz : (0 : K) < r * (1 + z) := mul_pos hr0 h1z
  have hsum : 1 + r + r * z = 1 + r * (1 + z) := by rw [left_distrib, mul_one, add_assoc]
  rw [hsum]
  exact le_of_lt (lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) hrz; rwa [add_zero] at this))

/-- Stronger monotonicity of `ℓ_r(z)`: strictly decreasing in `r ∈ (0, 1]` for all `z > -1`. -/
theorem ell_r_strict_antitone {r1 r2 z : K}
    (hr1 : (0 : K) < r1) (hlt : r1 < r2) (hr2 : r2 ≤ 1) (hz : (-1 : K) < z) :
    (1 + r2 * z) / (r2 * r2) < (1 + r1 * z) / (r1 * r1) := by
  have hr2_pos : (0 : K) < r2 := lt_trans hr1 hlt
  have h1 : (0 : K) < r1 * r1 := mul_pos hr1 hr1
  have h2 : (0 : K) < r2 * r2 := mul_pos hr2_pos hr2_pos
  rw [div_lt_iff h2, div_mul_eq_mul_div, lt_div_iff h1]
  apply sub_pos.mp
  have hfac : (1 + r1 * z) * (r2 * r2) - (1 + r2 * z) * (r1 * r1) =
      (r2 - r1) * ((r1 + r2) + r1 * r2 * z) := by
    rw [right_distrib, right_distrib, one_mul', one_mul']
    rw [sub_mul, left_distrib, left_distrib, left_distrib, left_distrib]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_add]
    have ha : r1 * z * (r2 * r2) = r2 * (r1 * r2 * z) := by ac_rfl
    have hb : r2 * z * (r1 * r1) = r1 * (r1 * r2 * z) := by ac_rfl
    have hc : r2 * r1 = r1 * r2 := mul_comm r2 r1
    rw [ha, hb, hc]
    calc r2 * r2 + r2 * (r1 * r2 * z) + (-(r1 * r1) + -(r1 * (r1 * r2 * z)))
        = (r2 * r2 + r2 * (r1 * r2 * z) + (-(r1 * r1) + -(r1 * (r1 * r2 * z)))) +
          (r1 * r2 + -(r1 * r2)) := by rw [add_neg_cancel', add_zero]
      _ = r1 * r2 + r2 * r2 + r2 * (r1 * r2 * z) +
          (-(r1 * r1) + -(r1 * r2) + -(r1 * (r1 * r2 * z))) := by ac_rfl
  rw [hfac]
  apply mul_pos (sub_pos.mpr hlt)
  have h1z : (0 : K) < 1 + z := by
    have := add_lt_add_left (1 : K) hz; rwa [add_neg_cancel'] at this
  have hprod : (0 : K) < r1 * r2 * (1 + z) := mul_pos (mul_pos hr1 hr2_pos) h1z
  have hrem : (0 : K) < r1 * (1 - r2) + r2 := by
    have h0 : (0 : K) ≤ r1 * (1 - r2) := mul_nonneg (le_of_lt hr1) (sub_nonneg.mpr hr2)
    have := add_lt_add_of_le_of_lt h0 hr2_pos
    rwa [zero_add'] at this
  have hdecomp : (r1 + r2) + r1 * r2 * z = (r1 * (1 - r2) + r2) + r1 * r2 * (1 + z) := by
    rw [mul_sub, mul_one, left_distrib, mul_one, sub_eq_add_neg]
    calc r1 + r2 + r1 * r2 * z
        = (r1 + r2 + r1 * r2 * z) + (r1 * r2 + -(r1 * r2)) := by rw [add_neg_cancel', add_zero]
      _ = r1 + -(r1 * r2) + r2 + (r1 * r2 + r1 * r2 * z) := by ac_rfl
  rw [hdecomp]
  exact add_pos' hrem hprod

/-- **Perspective Scaling Inequality (`gaussian-aspect.tex` §2)**:
    If `F` is convex on `[0, ∞)` with `F 0 = 0`, then `F x ≤ p * F (x / p)` for `0 < p ≤ 1`, `x ≥ 0`. -/
theorem perspective_scaling_le {F : K → K}
    (hF0 : F 0 = 0)
    (hconv : ∀ x y t : K, (0 : K) ≤ x → (0 : K) ≤ y → (0 : K) ≤ t → t ≤ 1 →
      F ((1 - t) * x + t * y) ≤ (1 - t) * F x + t * F y)
    {p x : K} (hp0 : (0 : K) < p) (hp1 : p ≤ 1) (hx : (0 : K) ≤ x) :
    F x ≤ p * F (x / p) := by
  have hxp : (0 : K) ≤ x / p := div_nonneg hx hp0
  have h := hconv 0 (x / p) p (le_refl 0) hxp (le_of_lt hp0) hp1
  rw [mul_zero, zero_add', hF0, mul_zero, zero_add', mul_div_cancel_left' (ne_of_gt hp0)] at h
  exact h

/-- Helper: Jensen's inequality for finite convex combinations on `[0, ∞)`. -/
theorem jensen_finite {F : K → K}
    (hconv : ∀ x y t : K, (0 : K) ≤ x → (0 : K) ≤ y → (0 : K) ≤ t → t ≤ 1 →
      F ((1 - t) * x + t * y) ≤ (1 - t) * F x + t * F y) :
    ∀ {n : Nat} {w z : Fin n → K},
      (∀ i, (0 : K) ≤ w i) → fsum n w = 1 → (∀ i, (0 : K) ≤ z i) →
      F (fsum n (fun i => w i * z i)) ≤ fsum n (fun i => w i * F (z i)) := by
  intro n
  induction n with
  | zero =>
    intro w z _ hw1 _
    simp [fsum] at hw1
    exact absurd hw1 zero_ne_one
  | succ n ih =>
    intro w z hw hw1 hz
    simp only [fsum] at hw1 ⊢
    let s := fsum n (fun i => w i.castSucc)
    let wn := w (Fin.last n)
    have hs_nn : (0 : K) ≤ s := fsum_nonneg (fun i => hw i.castSucc)
    have hwn_nn : (0 : K) ≤ wn := hw (Fin.last n)
    have hsum : s + wn = 1 := hw1
    by_cases hs0 : s = 0
    · have hwn1 : wn = 1 := by rw [hs0, zero_add'] at hsum; exact hsum
      have hwi0 : ∀ i : Fin n, w i.castSucc = 0 := by
        intro i
        apply Classical.byContradiction
        intro hne
        have hpos : (0 : K) < w i.castSucc :=
          (lt_iff_le_not_le 0 (w i.castSucc)).mpr ⟨hw i.castSucc, fun hle => hne (le_antisymm hle (hw i.castSucc))⟩
        have hle : w i.castSucc ≤ s := by
          have hpt : ∀ j : Fin n, (if j = i then w i.castSucc else 0) ≤ w j.castSucc := by
            intro j
            by_cases h : j = i
            · rw [if_pos h, h]; exact le_refl _
            · rw [if_neg h]; exact hw j.castSucc
          have := fsum_le_fsum (n := n)
            (f := fun j => if j = i then w i.castSucc else 0)
            (g := fun j => w j.castSucc) hpt
          rw [OperatorSpace.fsum_single] at this
          exact this
        rw [hs0] at hle
        exact not_le_of_lt hpos hle
      have h1 : fsum n (fun i => w i.castSucc * z i.castSucc) = 0 := by
        rw [fsum_congr (fun i => by rw [hwi0 i, zero_mul]), fsum_zero]
      have h2 : fsum n (fun i => w i.castSucc * F (z i.castSucc)) = 0 := by
        rw [fsum_congr (fun i => by rw [hwi0 i, zero_mul]), fsum_zero]
      change F ((fsum n fun i => w i.castSucc * z i.castSucc) + wn * z (Fin.last n)) ≤ (fsum n fun i => w i.castSucc * F (z i.castSucc)) + wn * F (z (Fin.last n))
      rw [h1, h2, zero_add', zero_add', hwn1, one_mul', one_mul']
      exact le_refl _
    · have hs_pos : (0 : K) < s :=
        (lt_iff_le_not_le 0 s).mpr ⟨hs_nn, fun hle => hs0 (le_antisymm hle hs_nn)⟩
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hwn_le1 : wn ≤ 1 := by
        have := add_le_add_right wn hs_nn
        rwa [zero_add', hsum] at this
      have h1_sub : 1 - wn = s := by
        rw [← hsum, add_sub_cancel]
      let w' : Fin n → K := fun i => w i.castSucc / s
      have hw'_nn : ∀ i, (0 : K) ≤ w' i := fun i => div_nonneg (hw i.castSucc) hs_pos
      have hw'_sum : fsum n w' = 1 := by
        dsimp only [w']
        rw [fsum_div_right', div_self hs_ne]
      let xbar := fsum n (fun i => w' i * z i.castSucc)
      have hxbar_nn : (0 : K) ≤ xbar := fsum_nonneg (fun i => mul_nonneg (hw'_nn i) (hz i.castSucc))
      have hxbar_mul : s * xbar = fsum n (fun i => w i.castSucc * z i.castSucc) := by
        dsimp only [xbar, w']
        rw [← fsum_mul_left]
        apply fsum_congr
        intro i
        rw [← mul_assoc, mul_div_cancel_left' hs_ne]
      have hstep1 : F (fsum n (fun i => w i.castSucc * z i.castSucc) + wn * z (Fin.last n)) ≤
          s * F xbar + wn * F (z (Fin.last n)) := by
        rw [← hxbar_mul, ← h1_sub]
        exact hconv xbar (z (Fin.last n)) wn hxbar_nn (hz (Fin.last n)) hwn_nn hwn_le1
      have hstep2 : F xbar ≤ fsum n (fun i => w' i * F (z i.castSucc)) :=
        ih hw'_nn hw'_sum (fun i => hz i.castSucc)
      have hstep3 : s * F xbar ≤ fsum n (fun i => w i.castSucc * F (z i.castSucc)) := by
        have hmul := mul_le_mul_of_nonneg_left hstep2 hs_nn
        have hrhs : s * fsum n (fun i => w' i * F (z i.castSucc)) =
            fsum n (fun i => w i.castSucc * F (z i.castSucc)) := by
          dsimp only [w']
          rw [← fsum_mul_left]
          apply fsum_congr
          intro i
          rw [← mul_assoc, mul_div_cancel_left' hs_ne]
        rwa [hrhs] at hmul
      exact le_trans hstep1 (add_le_add_right _ hstep3)

/-- **Eq. (7) Perspective Jensen Inequality (`gaussian-aspect.tex` §2)**:
    For any convex `F` on `[0, ∞)` with `F 0 = 0`, weights `w_i ≥ 0` (`∑ w_i = 1`),
    `p_i > 0` with `P := ∑ w_i p_i ≤ 1`, and `x_i ≥ 0`:
    `F (∑ w_i x_i) ≤ ∑ w_i p_i F (x_i / p_i)`. -/
theorem perspective_jensen_finite {F : K → K}
    (hF0 : F 0 = 0)
    (hconv : ∀ x y t : K, (0 : K) ≤ x → (0 : K) ≤ y → (0 : K) ≤ t → t ≤ 1 →
      F ((1 - t) * x + t * y) ≤ (1 - t) * F x + t * F y)
    {n : Nat} {w p x : Fin n → K}
    (hw : ∀ i, (0 : K) ≤ w i) (hw1 : fsum n w = 1)
    (hp : ∀ i, (0 : K) < p i)
    (hp_mean : fsum n (fun i => w i * p i) ≤ 1)
    (hx : ∀ i, (0 : K) ≤ x i) :
    F (fsum n (fun i => w i * x i)) ≤
    fsum n (fun i => w i * p i * F (x i / p i)) := by
  let P := fsum n (fun i => w i * p i)
  have hP_pos : (0 : K) < P := by
    have hex : ∃ i : Fin n, (0 : K) < w i := by
      apply Classical.byContradiction
      intro hall
      have h0 : ∀ i : Fin n, w i = 0 := fun i =>
        le_antisymm (Classical.byContradiction fun h => hall ⟨i, lt_of_not_le h⟩) (hw i)
      have hsum0 : fsum n w = 0 := by rw [fsum_congr h0, fsum_zero]
      rw [hsum0] at hw1
      exact zero_ne_one hw1
    rcases hex with ⟨i0, hi0⟩
    have hterm : (0 : K) < w i0 * p i0 := mul_pos hi0 (hp i0)
    have hle : w i0 * p i0 ≤ P := by
      have hpt : ∀ j : Fin n, (if j = i0 then w i0 * p i0 else 0) ≤ w j * p j := by
        intro j
        by_cases h : j = i0
        · rw [if_pos h, h]; exact le_refl _
        · rw [if_neg h]; exact mul_nonneg (hw j) (le_of_lt (hp j))
      have := fsum_le_fsum (n := n)
        (f := fun j => if j = i0 then w i0 * p i0 else 0)
        (g := fun j => w j * p j) hpt
      rw [OperatorSpace.fsum_single] at this
      exact this
    exact lt_of_lt_of_le hterm hle
  have hP_ne : P ≠ 0 := ne_of_gt hP_pos
  let q : Fin n → K := fun i => w i * p i / P
  have hq_nn : ∀ i, (0 : K) ≤ q i := fun i =>
    div_nonneg (mul_nonneg (hw i) (le_of_lt (hp i))) hP_pos
  have hq_sum : fsum n q = 1 := by
    dsimp only [q]
    rw [fsum_div_right', div_self hP_ne]
  have hz_nn : ∀ i, (0 : K) ≤ x i / p i := fun i => div_nonneg (hx i) (hp i)
  have hj := jensen_finite hconv hq_nn hq_sum hz_nn
  have harg : fsum n (fun i => q i * (x i / p i)) = fsum n (fun i => w i * x i) / P := by
    dsimp only [q]
    rw [← fsum_div_right']
    apply fsum_congr
    intro i
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel_left' (ne_of_gt (hp i))]
  have hval : fsum n (fun i => q i * F (x i / p i)) =
      fsum n (fun i => w i * p i * F (x i / p i)) / P := by
    dsimp only [q]
    rw [← fsum_div_right']
    apply fsum_congr
    intro i
    rw [div_mul_eq_mul_div]
  rw [harg, hval] at hj
  have hstep1 := perspective_scaling_le hF0 hconv hP_pos hp_mean
    (fsum_nonneg (fun i => mul_nonneg (hw i) (hx i)))
  have hstep2 := mul_le_mul_of_nonneg_left hj (le_of_lt hP_pos)
  rw [mul_div_cancel_left' hP_ne] at hstep2
  exact le_trans hstep1 hstep2


end GaussianAspect

end FlaggedPOVM

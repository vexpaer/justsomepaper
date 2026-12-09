import WHTensorNorm.RatBasic
import WHTensorNorm.S3Orbits

/-!
# Unequal Five/Six-Factor Werner–Holevo Optima and the Qutrit Fourth-Site Slice

Formalizes the structural theorems, exact algebraic identities, combinatorial orbit
reduction, spectral marginal probes, preconditioned contraction certification, and
PPT-versus-separable separation results from:
- `mixed-ppt-heterogeneous/unequal-five-six.tex` (v1.23)
- `mixed-fourth-qutrit/uniform-qutrit-fourth.tex` (v1.24)

Specifically, this module proves (over an arbitrary `OrderedField K`, zero Mathlib,
standard Lean 4 axioms only):
1. **Unequal 5- and 6-factor separable optima** `h_sep(a,b,c,d,e) = β_b β_d / 2`,
   `h_sep(a,b,c,d,e,f) = β_b β_d β_f`, the qutrit fourth-site specializations
   `(b - 1)/(12 b)` and `(b - 1)(f - 1)/(12 b f)`, the concrete fully unequal evaluations
   `h_sep(a,9,5,3,2) = 2/27` and `h_sep(a,6,5,4,3,2) = 5/128`, and the exact Choi
   maximum output operator norms `4 / (3 b (a-1)(c-1)(e-1))` and
   `8 / (3 b f (a-1)(c-1)(e-1))`.
2. **Six-factor trace-out transfer**: `(1 - 1/f) * h_sep(a,b,c,d,e) = h_sep(a,b,c,d,e,f)`.
3. **Exact 458-orbit reduction on `S_3^5`** (`6^5 = 7776` tuples under the order-32
   symmetry group `⟨B⟩_L × ⟨B⟩_R × ℤ_2^inv × ℤ_2^(1↔2) × ℤ_2^(3↔4)`), kernel-verified
   via Burnside's lemma (`14656 / 32 = 458`).
4. **Exact polynomial pencil rescaling** (eq. (3) of `uniform-qutrit-fourth.tex`)
   relating `16 ∏ C_i - 3 t ∏ (C_i - C_i ∘ A)` to `96 t` times the normalized
   Weingarten objective with `y = 2/(b-1)` and `t = y + 2 = 2b/(b-1)`.
5. **Haar-conditioned marginal spectral probe**: for arbitrary `m` nonnegative
   eigenvalues `λ_i ≥ 0`, both exact identities
   `2 * ((m + 1) S_1 S_2 - S_1^3 - m S_3) = ∑_{i,j} (λ_i - λ_j)^2 (S_1 - λ_i - λ_j) ≥ 0`
   and `S_1 S_2 - S_3 = ∑_{i ≠ j} λ_i λ_j^2 ≥ 0`.
6. **Preconditioned `ℓ_∞` contraction certification**: if `‖I - J M‖_∞ ≤ α < 1` and
   `‖J (M v* - b)‖_∞ ≤ η (1 - α)`, then every exact solution `M v = b` satisfies
   `‖v - v*‖_∞ ≤ η` (hence `v_i > 0` whenever `v*_i > η`).
7. **Complete integer coverage partition for `b ≥ 3`**: `{3} ∪ [4,19] ∪ [20,512] ∪ [513,∞)`
   with `0 < 2/(b - 1) ≤ 1/256` on the tail `b ≥ 513`.
8. **Exact PPT-vs-separable separation**: exact ratios `54/17`, `128/39`, `125/37`, `432/125`
   at `(∞,∞,∞,d,d)` for `d = 3, 4, 5, 6`, the closed form
   `h_PPT / h_sep = 54 b^3 / (17 b^3 + 33 b^2 - 50)` along `(∞,b,b,3,3)`, its strict
   upper bound `< 54/17`, and its strict monotonicity for all `b ≥ 3`.

Note: The large rational Python/FLINT certificate matrix replays (458×458 exact rational
linear systems and interval-polynomial grids on `[4, 19]`, `[20, 512]`, and `(0, 1/256]`)
remain verified by the accompanying exact Python/FLINT scripts outside Lean.
-/

namespace WHTensorNorm

namespace UnequalQutritFourth

open OrderedField

variable {K : Type} [OrderedField K]

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private theorem add_nonneg_of_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) :
    (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

private theorem add_pos_of_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) :
    (0 : K) < a + b := by
  have h := add_lt_add_left a hb
  rw [add_zero] at h
  exact lt_trans ha h

private noncomputable def absK (x : K) : K :=
  letI := Classical.propDecidable ((0 : K) ≤ x)
  if (0 : K) ≤ x then x else -x

private theorem absK_nonneg (x : K) : (0 : K) ≤ absK x := by
  unfold absK
  by_cases h : (0 : K) ≤ x
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact neg_nonneg_of_nonpos (le_of_lt (lt_of_not_le h))

private theorem le_absK (x : K) : x ≤ absK x := by
  unfold absK
  by_cases h : (0 : K) ≤ x
  · simp [h]; exact le_refl x
  · simp only [h, ↓reduceIte]
    have hx : x ≤ 0 := le_of_lt (lt_of_not_le h)
    exact le_trans hx (neg_nonneg_of_nonpos hx)

private theorem neg_le_absK (x : K) : -x ≤ absK x := by
  unfold absK
  by_cases h : (0 : K) ≤ x
  · simp only [h, ↓reduceIte]
    have hneg : -x ≤ 0 := by
      have := neg_le_neg h; rwa [neg_zero] at this
    exact le_trans hneg h
  · simp [h]; exact le_refl (-x)

private theorem absK_le_iff {x c : K} : absK x ≤ c ↔ (-c ≤ x ∧ x ≤ c) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_absK x) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_absK x) h)
    rwa [neg_neg] at h1
  · rintro ⟨h1, h2⟩
    unfold absK
    by_cases hx : (0 : K) ≤ x
    · simp [hx, h2]
    · simp only [hx, ↓reduceIte]
      have := neg_le_neg h1
      rwa [neg_neg] at this

private theorem absK_add_le (x y : K) : absK (x + y) ≤ absK x + absK y := by
  apply absK_le_iff.mpr
  constructor
  · rw [neg_add]
    have hx := neg_le_neg (neg_le_absK x); rw [neg_neg] at hx
    have hy := neg_le_neg (neg_le_absK y); rw [neg_neg] at hy
    exact add_le_add hx hy
  · exact add_le_add (le_absK x) (le_absK y)

private theorem absK_neg (x : K) : absK (-x) = absK x := by
  apply le_antisymm
  · apply absK_le_iff.mpr
    exact ⟨neg_le_neg (le_absK x), neg_le_absK x⟩
  · apply absK_le_iff.mpr
    constructor
    · have h1 := neg_le_neg (le_absK (-x)); rwa [neg_neg] at h1
    · have := neg_le_absK (-x); rwa [neg_neg] at this

private theorem absK_sub_le (x y : K) : absK (x - y) ≤ absK x + absK y := by
  rw [sub_eq_add_neg]
  have h := absK_add_le x (-y)
  rwa [absK_neg] at h

private theorem absK_mul (x y : K) : absK (x * y) = absK x * absK y := by
  unfold absK
  by_cases hx : (0 : K) ≤ x <;> by_cases hy : (0 : K) ≤ y
  · have hxy : (0 : K) ≤ x * y := by rw [← zero_eq]; exact mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : y ≤ 0 := le_of_lt (lt_of_not_le hy)
    have hny : (0 : K) ≤ -y := neg_nonneg_of_nonpos hy'
    have hxy : x * y ≤ 0 := by
      have h : (0 : K) ≤ x * (-y) := by rw [← zero_eq]; exact mul_nonneg hx hny
      rw [mul_neg] at h
      have h2 := neg_le_neg h; rwa [neg_neg, neg_zero] at h2
    by_cases h0 : (0 : K) ≤ x * y
    · have heq : x * y = 0 := le_antisymm hxy h0
      simp only [hx, hy, ↓reduceIte, heq, le_refl, mul_neg, neg_zero]
    · simp only [hx, hy, h0, ↓reduceIte, mul_neg]
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_le hx)
    have hnx : (0 : K) ≤ -x := neg_nonneg_of_nonpos hx'
    have hxy : x * y ≤ 0 := by
      have h : (0 : K) ≤ (-x) * y := by rw [← zero_eq]; exact mul_nonneg hnx hy
      rw [neg_mul] at h
      have h2 := neg_le_neg h; rwa [neg_neg, neg_zero] at h2
    by_cases h0 : (0 : K) ≤ x * y
    · have heq : x * y = 0 := le_antisymm hxy h0
      simp only [hx, hy, ↓reduceIte, heq, le_refl, neg_mul, neg_zero]
    · simp only [hx, hy, h0, ↓reduceIte, neg_mul]
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_le hx)
    have hy' : y ≤ 0 := le_of_lt (lt_of_not_le hy)
    have hxy : (0 : K) ≤ x * y := by
      have h := mul_nonneg (neg_nonneg_of_nonpos hx') (neg_nonneg_of_nonpos hy')
      rwa [neg_mul_neg] at h
    simp only [hx, hy, hxy, ↓reduceIte, neg_mul_neg]

private theorem absK_fsum_le {n : Nat} (f : Fin n → K) :
    absK (fsum n f) ≤ fsum n (fun i => absK (f i)) := by
  induction n with
  | zero =>
    simp only [fsum]
    have h0 : absK (0 : K) = 0 := by unfold absK; simp [le_refl]
    rw [h0]; exact le_refl 0
  | succ m ih =>
    simp only [fsum]
    exact le_trans (absK_add_le _ _) (add_le_add (ih _) (le_refl _))

/-- Existence of a maximum entry of a non-empty finite function `f : Fin (n+1) → K`. -/
private theorem exists_fin_max (n : Nat) (f : Fin (n + 1) → K) :
    ∃ i₀ : Fin (n + 1), ∀ i : Fin (n + 1), f i ≤ f i₀ := by
  induction n with
  | zero =>
    refine ⟨⟨0, by omega⟩, fun i => ?_⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi]; exact le_refl _
  | succ m ih =>
    rcases ih (fun i => f i.castSucc) with ⟨j₀, hj₀⟩
    let last : Fin (m + 2) := ⟨m + 1, by omega⟩
    by_cases h : f j₀.castSucc ≤ f last
    · refine ⟨last, fun i => ?_⟩
      by_cases hi : i.val < m + 1
      · exact le_trans (hj₀ ⟨i.val, hi⟩) h
      · have hi2 := i.isLt; have heq : i = last := Fin.ext (by show i.val = m + 1; omega)
        rw [heq]; exact le_refl _
    · have hlt : f last ≤ f j₀.castSucc := le_of_lt (lt_of_not_le h)
      refine ⟨j₀.castSucc, fun i => ?_⟩
      by_cases hi : i.val < m + 1
      · exact hj₀ ⟨i.val, hi⟩
      · have hi2 := i.isLt; have heq : i = last := Fin.ext (by show i.val = m + 1; omega)
        rw [heq]; exact hlt

/-- Double-sum swap for `fsum`. -/
private theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [fsum, fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

/-- Single-element extraction from `fsum`: `∑_j (if i = j then a else 0) = a`. -/
private theorem fsum_ite_eq {n : Nat} (i : Fin n) (a : K) :
    fsum n (fun j => if i = j then a else (0 : K)) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [fsum]
    by_cases hi : i.val < m
    · have hne : ¬ (i = Fin.last m) := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp only [hne, ↓reduceIte, add_zero]
      have hcongr : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) =
          fsum m (fun j : Fin m => if (⟨i.val, hi⟩ : Fin m) = j then a else (0 : K)) := by
        apply fsum_congr; intro j
        have hiff : (i = j.castSucc) ↔ (⟨i.val, hi⟩ : Fin m) = j := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
        by_cases h : (⟨i.val, hi⟩ : Fin m) = j
        · have h1 := hiff.mpr h
          rw [if_pos h1, if_pos h]
        · have h1 : ¬ (i = j.castSucc) := mt hiff.mp h
          rw [if_neg h1, if_neg h]
      rw [hcongr, ih ⟨i.val, hi⟩]
    · have hi2 := i.isLt
      have heq : i = Fin.last m := Fin.ext (by show i.val = m; omega)
      have hzero : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) = 0 := by
        have hcongr : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) =
            fsum m (fun _ => (0 : K)) := by
          apply fsum_congr; intro j
          have hj := j.isLt
          have hne : ¬ (i = j.castSucc) := by
            intro h; have := congrArg Fin.val h; simp [heq] at this; omega
          simp [hne]
        rw [hcongr, fsum_zero]
      rw [hzero, zero_add']
      simp [heq]

-- ============================================================================
-- Section 1: Unequal Five- and Six-Factor Separable Optima & Choi Norms
-- ============================================================================

/-- Single-site Werner–Holevo parameter `β_d = (1 - 1/d) / 2`. -/
def beta (d : K) : K := (1 - 1 / d) / ofNat K 2

/-- Five-factor separable optimum `h_sep(a,b,c,d,e) = β_b β_d / 2` (for `a ≥ b ≥ c ≥ d ≥ e ≥ 2`). -/
def hSep5 (b d : K) : K := beta b * beta d / ofNat K 2

/-- Six-factor separable optimum `h_sep(a,b,c,d,e,f) = β_b β_d β_f` (for `a ≥ b ≥ c ≥ d ≥ e ≥ f ≥ 2`). -/
def hSep6 (b d f : K) : K := beta b * beta d * beta f

theorem beta_eq_div {d : K} (hd : d ≠ 0) :
    beta d = (d - 1) / (ofNat K 2 * d) := by
  unfold beta
  have h1 : 1 - 1 / d = (d - 1) / d := by
    rw [sub_div, div_self hd]
  rw [h1, div_div _ _ _ hd (ofNat_ne_zero (by omega)), mul_comm d (ofNat K 2)]

theorem beta_pos {d : K} (hd : (1 : K) < d) : (0 : K) < beta d := by
  have hd0 : (0 : K) < d := lt_trans zero_lt_one hd
  rw [beta_eq_div (ne_of_gt hd0)]
  exact div_pos (sub_pos.mpr hd) (mul_pos (ofNat_pos (by omega)) hd0)

theorem beta_mono {d1 d2 : K} (hd1 : (0 : K) < d1) (hle : d1 ≤ d2) :
    beta d1 ≤ beta d2 := by
  unfold beta
  apply div_le_div_of_nonneg_right _ (ofNat_pos (by omega))
  have hinv : 1 / d2 ≤ 1 / d1 :=
    div_le_div_of_nonneg_left zero_le_one hd1 hle
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left 1 (neg_le_neg hinv)

theorem beta_three : beta (ofNat K 3) = (1 : K) / ofNat K 3 := by
  rw [beta_eq_div (ofNat_ne_zero (by omega))]
  rw [div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)))
      (ofNat_ne_zero (by omega))]
  have h31 : ofNat K 3 - 1 = ofNat K 2 := by
    rw [← ofNat_one, ← ofNat_sub (by omega)]
  rw [h31, one_mul', mul_comm]

/-- **Qutrit fourth-site 5-factor formula** (`uniform-qutrit-fourth.tex`, eq. (1)):
    `h_sep(a,b,c,3,e) = (b - 1) / (12 b)`. -/
theorem hSep5_qutrit_fourth {b : K} (hb : b ≠ 0) :
    hSep5 b (ofNat K 3) = (b - 1) / (ofNat K 12 * b) := by
  unfold hSep5
  rw [beta_eq_div hb, beta_three]
  have h2b : ofNat K 2 * b ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hb
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  rw [div_mul_div _ _ _ _ h2b h3, mul_one, div_div _ _ _ (mul_ne_zero h2b h3) h2]
  congr 1
  have h12 : ofNat K 12 = ofNat K 2 * ofNat K 3 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h12]; ac_rfl

/-- **Qutrit fourth-site 6-factor formula** (`uniform-qutrit-fourth.tex`, eq. (2)):
    `h_sep(a,b,c,3,e,f) = (b - 1)(f - 1) / (12 b f)`. -/
theorem hSep6_qutrit_fourth {b f : K} (hb : b ≠ 0) (hf : f ≠ 0) :
    hSep6 b (ofNat K 3) f = (b - 1) * (f - 1) / (ofNat K 12 * b * f) := by
  unfold hSep6
  rw [beta_eq_div hb, beta_three, beta_eq_div hf]
  have h2b : ofNat K 2 * b ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hb
  have h2f : ofNat K 2 * f ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hf
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  rw [div_mul_div _ _ _ _ h2b h3, mul_one, div_mul_div _ _ _ _ (mul_ne_zero h2b h3) h2f]
  congr 1
  have h12 : ofNat K 12 = ofNat K 2 * ofNat K 3 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h12]; ac_rfl

/-- Concrete fully unequal 5-factor example (`unequal-five-six.tex`):
    `h_sep(a, 9, 5, 3, 2) = 2 / 27`. -/
theorem unequal5_example_9_5_3_2 :
    hSep5 (ofNat K 9) (ofNat K 3) = ofNat K 2 / ofNat K 27 := by
  rw [hSep5_qutrit_fourth (ofNat_ne_zero (by omega))]
  rw [div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)))
      (ofNat_ne_zero (by omega))]
  have h91 : ofNat K 9 - 1 = ofNat K 8 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  rw [h91, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- Concrete fully unequal 6-factor example (`unequal-five-six.tex`):
    `h_sep(a, 6, 5, 4, 3, 2) = 5 / 128`. -/
theorem unequal6_example_6_5_4_3_2 :
    hSep6 (ofNat K 6) (ofNat K 4) (ofNat K 2) = ofNat K 5 / ofNat K 128 := by
  unfold hSep6
  rw [beta_eq_div (ofNat_ne_zero (by omega)), beta_eq_div (ofNat_ne_zero (by omega)),
      beta_eq_div (ofNat_ne_zero (by omega))]
  have h61 : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h41 : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h21 : ofNat K 2 - 1 = ofNat K 1 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  rw [h61, h41, h21]
  have d6 : ofNat K 2 * ofNat K 6 ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
  have d4 : ofNat K 2 * ofNat K 4 ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
  have d2 : ofNat K 2 * ofNat K 2 ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
  rw [div_mul_div _ _ _ _ d6 d4, div_mul_div _ _ _ _ (mul_ne_zero d6 d4) d2]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero d6 d4) d2) (ofNat_ne_zero (by omega))]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul,
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- **Choi maximum output operator norm for 5-factor qutrit fourth-site** (`uniform-qutrit-fourth.tex`):
    `32 / ((a-1)(b-1)(c-1)(3-1)(e-1)) * ((b-1)/(12 b)) = 4 / (3 b (a-1)(c-1)(e-1))`. -/
theorem choi_norm_5_qutrit_fourth {a b c e : K}
    (ha : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc : c - 1 ≠ 0) (he : e - 1 ≠ 0) :
    (ofNat K 32 / ((a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1))) *
      hSep5 b (ofNat K 3) =
    ofNat K 4 / (ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1)) := by
  rw [hSep5_qutrit_fourth hb]
  have hd1 : (a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb1) hc) (ofNat_ne_zero (by omega))) he
  have hd2 : ofNat K 12 * b ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hb
  have hd3 : ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by omega)) hb) ha) hc) he
  rw [div_mul_div _ _ _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  have hnum : ofNat K 32 * ofNat K 3 = ofNat K 4 * (ofNat K 2 * ofNat K 12) := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  calc ofNat K 32 * (b - 1) * (ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1))
      = (ofNat K 32 * ofNat K 3) * (b * (a - 1) * (b - 1) * (c - 1) * (e - 1)) := by ac_rfl
    _ = (ofNat K 4 * (ofNat K 2 * ofNat K 12)) * (b * (a - 1) * (b - 1) * (c - 1) * (e - 1)) := by rw [hnum]
    _ = ofNat K 4 * ((a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1) * (ofNat K 12 * b)) := by ac_rfl

/-- **Choi maximum output operator norm for 6-factor qutrit fourth-site** (`uniform-qutrit-fourth.tex`):
    `64 / ((a-1)(b-1)(c-1)(3-1)(e-1)(f-1)) * ((b-1)(f-1)/(12 b f)) = 8 / (3 b f (a-1)(c-1)(e-1))`. -/
theorem choi_norm_6_qutrit_fourth {a b c e f : K}
    (ha : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc : c - 1 ≠ 0)
    (he : e - 1 ≠ 0) (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) :
    (ofNat K 64 / ((a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1) * (f - 1))) *
      hSep6 b (ofNat K 3) f =
    ofNat K 8 / (ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1)) := by
  rw [hSep6_qutrit_fourth hb hf]
  have hd1 : (a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1) * (f - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb1) hc)
      (ofNat_ne_zero (by omega))) he) hf1
  have hd2 : ofNat K 12 * b * f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by omega)) hb) hf
  have hd3 : ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (ofNat_ne_zero (by omega)) hb) hf) ha) hc) he
  rw [div_mul_div _ _ _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  have hnum : ofNat K 64 * ofNat K 3 = ofNat K 8 * (ofNat K 2 * ofNat K 12) := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  calc ofNat K 64 * ((b - 1) * (f - 1)) * (ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1))
      = (ofNat K 64 * ofNat K 3) * (b * f * (a - 1) * (b - 1) * (c - 1) * (e - 1) * (f - 1)) := by ac_rfl
    _ = (ofNat K 8 * (ofNat K 2 * ofNat K 12)) *
          (b * f * (a - 1) * (b - 1) * (c - 1) * (e - 1) * (f - 1)) := by rw [hnum]
    _ = ofNat K 8 * ((a - 1) * (b - 1) * (c - 1) * ofNat K 2 * (e - 1) * (f - 1) *
          (ofNat K 12 * b * f)) := by ac_rfl

-- ============================================================================
-- Section 2: Six-Factor Trace-Out Transfer
-- ============================================================================

/-- Exact algebraic identity behind six-factor trace-out transfer:
    `(1 - 1/f) * hSep5 b d = hSep6 b d f`. -/
theorem trace_out_six_factor_identity (b d f : K) :
    (1 - 1 / f) * hSep5 b d = hSep6 b d f := by
  unfold hSep5 hSep6 beta
  rw [mul_div_assoc, mul_comm (1 - 1 / f), ← mul_div_assoc]

/-- **Six-factor trace-out transfer** (`unequal-five-six.tex` / `uniform-qutrit-fourth.tex`):
    If the 6-site overlap `v6` satisfies `v6 ≤ (1 - 1/f) * v5` (tracing out the 6th site
    whose antisymmetric projector weight is at most `1 - 1/f = 2 β_f`) and the 5-site
    overlap satisfies `v5 ≤ hSep5 b d`, then `v6 ≤ hSep6 b d f`. -/
theorem trace_out_six_factor_transfer {b d f v5 v6 : K} (hf : (1 : K) ≤ f)
    (hstep : v6 ≤ (1 - 1 / f) * v5) (h5 : v5 ≤ hSep5 b d) :
    v6 ≤ hSep6 b d f := by
  have hfpos : (0 : K) < f := lt_of_lt_of_le zero_lt_one hf
  have h1f_nn : (0 : K) ≤ 1 - 1 / f := by
    rw [sub_nonneg]
    have h := div_le_div_of_nonneg_left zero_le_one zero_lt_one hf
    rwa [div_one] at h
  rw [← trace_out_six_factor_identity b d f]
  exact le_trans hstep (mul_le_mul_of_nonneg_left h5 h1f_nn)

-- ============================================================================
-- Section 3: Exact 458-Orbit Count on S_3^5 (Burnside's Lemma)
-- ============================================================================

/-- Single-site symmetry map `φ(p) = gL * (if doInv then p⁻¹ else p) * gR`. -/
def siteSym (gL gR : S3) (doInv : Bool) (p : S3) : S3 :=
  S3.mul gL (S3.mul (if doInv then S3.inv p else p) gR)

/-- Number of fixed points of `φ` on `S_3`. -/
def fixed1Count (gL gR : S3) (doInv : Bool) : Nat :=
  (S3.all.filter (fun p => S3.beq (siteSym gL gR doInv p) p)).length

/-- Number of fixed pairs `(p_1, p_2)` of the swapped action `(p_1, p_2) ↦ (φ(p_2), φ(p_1))`,
    equivalently `{p ∈ S_3 : φ(φ(p)) = p}`. -/
def fixed2Count (gL gR : S3) (doInv : Bool) : Nat :=
  (S3.all.filter (fun p => S3.beq (siteSym gL gR doInv (siteSym gL gR doInv p)) p)).length

/-- Sum of fixed-point counts over all 32 elements of
    `G = ⟨B⟩_L × ⟨B⟩_R × ℤ_2^inv × ℤ_2^(1↔2) × ℤ_2^(3↔4)` acting on `S_3^5`,
    where `B = S3.s12` is the transposition `(1, 2)`. -/
def qutritFourthOrbitSum : Nat :=
  let B : List S3 := [.e, .s12]
  let bools : List Bool := [false, true]
  (B.map (fun gL =>
    (B.map (fun gR =>
      (bools.map (fun doInv =>
        let f1 := fixed1Count gL gR doInv
        let f2 := fixed2Count gL gR doInv
        (bools.map (fun s12 =>
          (bools.map (fun s34 =>
            f1 * (if s12 then f2 else f1 * f1) * (if s34 then f2 else f1 * f1)
          )).foldl (· + ·) 0
        )).foldl (· + ·) 0
      )).foldl (· + ·) 0
    )).foldl (· + ·) 0
  )).foldl (· + ·) 0

/-- **Exact 458-orbit count on `S_3^5`** (`uniform-qutrit-fourth.tex`, Section 2):
    Under simultaneous inversion, left/right multiplication by `B = (12)`, and the site
    exchanges `(1 ↔ 2)` and `(3 ↔ 4)`, the `6^5 = 7776` tuples in `S_3^5` partition
    into **exactly 458 orbits** (`14656 = 458 * 32`). -/
theorem qutrit_fourth_orbit_sum : qutritFourthOrbitSum = 458 * 32 := rfl

theorem qutrit_fourth_orbit_count : qutritFourthOrbitSum / 32 = 458 := rfl

theorem s3_pow5_cardinality : 6 ^ 5 = 7776 := rfl

-- ============================================================================
-- Section 4: Exact Polynomial Pencil Rescaling (eq. (3))
-- ============================================================================

/-- Local power `x ^ n` in an arbitrary `OrderedField K`. -/
def powK (x : K) : Nat → K
  | 0 => 1
  | n + 1 => x * powK x n

/-- Site weight `C_b(p) = t^(cyc p) * y^(3 - cyc p)` with `y = 2/(b-1)` and `t = y + 2`. -/
def siteWeightC (t y : K) (p : S3) : K :=
  powK t (S3.cyc p) * powK y (3 - S3.cyc p)

/-- Exact relation `t = y + 2 = 2 b / (b - 1)` when `y = 2 / (b - 1)`. -/
theorem pencil_t_eq {b : K} (hb1 : b - 1 ≠ 0) :
    ofNat K 2 / (b - 1) + ofNat K 2 = ofNat K 2 * b / (b - 1) := by
  have h1 : ofNat K 2 = (ofNat K 2 * (b - 1)) / (b - 1) := (mul_div_cancel hb1).symm
  calc ofNat K 2 / (b - 1) + ofNat K 2
      = ofNat K 2 / (b - 1) + (ofNat K 2 * (b - 1)) / (b - 1) := by rw [← h1]
    _ = (ofNat K 2 + ofNat K 2 * (b - 1)) / (b - 1) := (add_div _ _ _).symm
    _ = ofNat K 2 * b / (b - 1) := by
        congr 1
        rw [mul_sub, mul_one, sub_eq_add_neg]
        calc ofNat K 2 + (ofNat K 2 * b + -(ofNat K 2))
            = ofNat K 2 * b + (ofNat K 2 + -(ofNat K 2)) := by ac_rfl
          _ = ofNat K 2 * b := by rw [add_neg_cancel', add_zero]

/-- Exact site-factor scaling: for every `p ∈ S_3`,
    `C_b(p) = (8 / (b - 1)^3) * b^(cyc p)`. -/
theorem pencil_site_factor_b {b : K} (hb1 : b - 1 ≠ 0) (p : S3) :
    siteWeightC (ofNat K 2 * b / (b - 1)) (ofNat K 2 / (b - 1)) p =
    (ofNat K 8 / ((b - 1) * (b - 1) * (b - 1))) * powK b (S3.cyc p) := by
  have h8 : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  have hd2 : (b - 1) * (b - 1) ≠ 0 := mul_ne_zero hb1 hb1
  have hd3 : (b - 1) * (b - 1) * (b - 1) ≠ 0 := mul_ne_zero hd2 hb1
  cases p <;>
    simp only [siteWeightC, S3.cyc, show 3 - 3 = 0 from rfl, show 3 - 2 = 1 from rfl,
               show 3 - 1 = 2 from rfl, powK, mul_one] <;>
    simp only [div_eq_mul_inv] <;>
    (have hinv3 : inv ((b - 1) * (b - 1) * (b - 1)) = inv (b - 1) * inv (b - 1) * inv (b - 1) := by
      have hprod : ((b - 1) * (b - 1) * (b - 1)) * (inv (b - 1) * inv (b - 1) * inv (b - 1)) = 1 := by
        calc ((b - 1) * (b - 1) * (b - 1)) * (inv (b - 1) * inv (b - 1) * inv (b - 1))
            = ((b - 1) * inv (b - 1)) * ((b - 1) * inv (b - 1)) * ((b - 1) * inv (b - 1)) := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel' hb1, one_mul', one_mul']
      have h3 := congrArg (fun u => inv ((b - 1) * (b - 1) * (b - 1)) * u) hprod
      rw [← mul_assoc, inv_mul_cancel hd3, one_mul', mul_one] at h3
      exact h3.symm) <;>
    rw [hinv3, h8] <;> ac_rfl

/-- **Exact polynomial pencil rescaling (`uniform-qutrit-fourth.tex`, eq. (3))**:
    With `t = 2 b / (b - 1)`, for any `P, Q ∈ K` (representing `∏ C_i(p_i)` and
    `∏ [C_i(p_i) - C_i(A p_i)]`),
    `16 P - 3 t Q = 96 t * (((b - 1) / (12 b)) * P - (1 / 32) * Q)`. -/
theorem pencil_rescaling_identity {b P Q : K} (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) :
    let t := ofNat K 2 * b / (b - 1)
    ofNat K 16 * P - ofNat K 3 * t * Q =
    ofNat K 96 * t * (((b - 1) / (ofNat K 12 * b)) * P - (1 / ofNat K 32) * Q) := by
  intro t
  have h12b : ofNat K 12 * b ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hb
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  rw [mul_sub]
  congr 1
  · -- 96 * (2b/(b-1)) * ((b-1)/(12b)) * P = 16 P
    have hc1 : ofNat K 96 * t * ((b - 1) / (ofNat K 12 * b)) = ofNat K 16 := by
      simp only [t]
      rw [mul_div_assoc (ofNat K 96) (ofNat K 2 * b) (b - 1), div_mul_div _ _ _ _ hb1 h12b]
      rw [← div_one (ofNat K 16), div_eq_div_iff (mul_ne_zero hb1 h12b) (ne_of_gt zero_lt_one),
          mul_one]
      have h192 : ofNat K 96 * ofNat K 2 = ofNat K 16 * ofNat K 12 := by
        rw [← ofNat_mul, ← ofNat_mul]
      calc ofNat K 96 * (ofNat K 2 * b) * (b - 1)
          = (ofNat K 96 * ofNat K 2) * (b * (b - 1)) := by ac_rfl
        _ = (ofNat K 16 * ofNat K 12) * (b * (b - 1)) := by rw [h192]
        _ = ofNat K 16 * ((b - 1) * (ofNat K 12 * b)) := by ac_rfl
    rw [← mul_assoc, hc1]
  · -- 96 * t * (1/32) * Q = 3 * t * Q
    have hc2 : ofNat K 96 * t * (1 / ofNat K 32) = ofNat K 3 * t := by
      have h96 : ofNat K 96 = ofNat K 3 * ofNat K 32 := ofNat_mul 3 32
      calc ofNat K 96 * t * (1 / ofNat K 32)
          = (ofNat K 3 * t) * (ofNat K 32 * (1 / ofNat K 32)) := by rw [h96]; ac_rfl
        _ = ofNat K 3 * t := by rw [mul_div_assoc (ofNat K 32) 1 (ofNat K 32), mul_one, div_self h32, mul_one]
    rw [← mul_assoc, hc2]

-- ============================================================================
-- Section 5: Haar-Conditioned Marginal Spectral Probe
-- ============================================================================

/-- Power sums `S_1 = ∑ λ_i`, `S_2 = ∑ λ_i^2`, `S_3 = ∑ λ_i^3`. -/
def powSum1 (m : Nat) (lam : Fin m → K) : K := fsum m lam
def powSum2 (m : Nat) (lam : Fin m → K) : K := fsum m (fun i => lam i * lam i)
def powSum3 (m : Nat) (lam : Fin m → K) : K := fsum m (fun i => lam i * lam i * lam i)

/-- **Haar-conditioned marginal spectral probe identity (`uniform-qutrit-fourth.tex`)**:
    For any `m` scalars `λ_1, ..., λ_m`,
    `∑_{i, j} (λ_i - λ_j)^2 (S_1 - λ_i - λ_j) = 2 * ((m + 1) S_1 S_2 - S_1^3 - m S_3)`. -/
theorem haar_spectral_probe_identity (m : Nat) (lam : Fin m → K) :
    fsum m (fun i => fsum m (fun j =>
      (lam i - lam j) * (lam i - lam j) * (powSum1 m lam - lam i - lam j))) =
    ofNat K 2 * (ofNat K (m + 1) * powSum1 m lam * powSum2 m lam -
      powSum1 m lam * powSum1 m lam * powSum1 m lam -
      ofNat K m * powSum3 m lam) := by
  let S1 := powSum1 m lam
  let S2 := powSum2 m lam
  let S3 := powSum3 m lam
  -- Split into S1 * ∑_{i,j} (λ_i - λ_j)^2 - ∑_{i,j} (λ_i - λ_j)^2 (λ_i + λ_j)
  have hpart1 : fsum m (fun i => fsum m (fun j => (lam i - lam j) * (lam i - lam j))) =
      ofNat K 2 * (ofNat K m * S2 - S1 * S1) := by
    have hexp : ∀ i j : Fin m, (lam i - lam j) * (lam i - lam j) =
        lam i * lam i + lam j * lam j - ofNat K 2 * (lam i * lam j) := by
      intro i j
      have h2 : ofNat K 2 * (lam i * lam j) = lam i * lam j + lam i * lam j := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [sub_mul, mul_sub, mul_sub, h2]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hcomm : lam j * lam i = lam i * lam j := mul_comm _ _
      rw [hcomm]; ac_rfl
    have hsum_ij : fsum m (fun i => fsum m (fun j => (lam i - lam j) * (lam i - lam j))) =
        fsum m (fun i => (ofNat K m * (lam i * lam i) + S2) - ofNat K 2 * (lam i * S1)) := by
      apply fsum_congr; intro i
      have h1 : fsum m (fun j => (lam i - lam j) * (lam i - lam j)) =
          fsum m (fun j => (lam i * lam i + lam j * lam j) - ofNat K 2 * (lam i * lam j)) :=
        fsum_congr (fun j => hexp i j)
      rw [h1, fsum_sub, fsum_add, fsum_const]
      congr 1
      have h3 : fsum m (fun j => ofNat K 2 * (lam i * lam j)) =
          (ofNat K 2 * lam i) * fsum m lam := by
        rw [← fsum_mul_left]
        apply fsum_congr; intro j; ac_rfl
      rw [h3]; change (ofNat K 2 * lam i) * S1 = ofNat K 2 * (lam i * S1); ac_rfl
    rw [hsum_ij, fsum_sub, fsum_add, fsum_mul_left, fsum_const, fsum_mul_left, fsum_mul_right]
    change ofNat K m * S2 + ofNat K m * S2 - ofNat K 2 * (S1 * S1) =
      ofNat K 2 * (ofNat K m * S2 - S1 * S1)
    rw [mul_sub]
    congr 1
    rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
  have hpart2 : fsum m (fun i => fsum m (fun j =>
      (lam i - lam j) * (lam i - lam j) * (lam i + lam j))) =
      ofNat K 2 * (ofNat K m * S3 - S1 * S2) := by
    have hexp : ∀ i j : Fin m, (lam i - lam j) * (lam i - lam j) * (lam i + lam j) =
        (lam i * lam i * lam i + lam j * lam j * lam j) -
        (lam i * lam i * lam j + lam i * (lam j * lam j)) := by
      intro i j
      rw [sub_mul, mul_sub, mul_sub, left_distrib, sub_mul, sub_mul, sub_mul,
          sub_mul, sub_mul, sub_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have c1 : lam i * lam j * lam i = lam i * lam i * lam j := by ac_rfl
      have c2 : lam j * lam i * lam i = lam i * lam i * lam j := by ac_rfl
      have c3 : lam i * lam j * lam j = lam i * (lam j * lam j) := by ac_rfl
      have c4 : lam j * lam i * lam j = lam i * (lam j * lam j) := by ac_rfl
      have c5 : lam j * lam j * lam i = lam i * (lam j * lam j) := by ac_rfl
      rw [c1, c2, c3, c4, c5]
      have hcan1 : lam i * lam i * lam j + -(lam i * lam i * lam j) = 0 := add_neg_cancel' _
      have hcan2 : lam i * (lam j * lam j) + -(lam i * (lam j * lam j)) = 0 := add_neg_cancel' _
      calc lam i * lam i * lam i + -(lam i * lam i * lam j) +
            (-(lam i * lam i * lam j) + lam i * (lam j * lam j)) +
            (lam i * lam i * lam j + -(lam i * (lam j * lam j)) +
              (-(lam i * (lam j * lam j)) + lam j * lam j * lam j))
          = (lam i * lam i * lam i + lam j * lam j * lam j) +
            (-(lam i * lam i * lam j) + -(lam i * (lam j * lam j))) +
            (lam i * lam i * lam j + -(lam i * lam i * lam j)) +
            (lam i * (lam j * lam j) + -(lam i * (lam j * lam j))) := by ac_rfl
        _ = (lam i * lam i * lam i + lam j * lam j * lam j) +
            (-(lam i * lam i * lam j) + -(lam i * (lam j * lam j))) := by
              rw [hcan1, hcan2, add_zero, add_zero]
    have hsum_ij : fsum m (fun i => fsum m (fun j =>
        (lam i - lam j) * (lam i - lam j) * (lam i + lam j))) =
        fsum m (fun i => (ofNat K m * (lam i * lam i * lam i) + S3) -
          ((lam i * lam i) * S1 + lam i * S2)) := by
      apply fsum_congr; intro i
      have h1 : fsum m (fun j => (lam i - lam j) * (lam i - lam j) * (lam i + lam j)) =
          fsum m (fun j => (lam i * lam i * lam i + lam j * lam j * lam j) -
            (lam i * lam i * lam j + lam i * (lam j * lam j))) :=
        fsum_congr (fun j => hexp i j)
      rw [h1, fsum_sub, fsum_add, fsum_add, fsum_const, fsum_mul_left, fsum_mul_left]; rfl
    rw [hsum_ij, fsum_sub, fsum_add, fsum_add, fsum_mul_left, fsum_const, fsum_mul_right,
        fsum_mul_right]
    change ofNat K m * S3 + ofNat K m * S3 - (S2 * S1 + S1 * S2) =
      ofNat K 2 * (ofNat K m * S3 - S1 * S2)
    rw [mul_sub, mul_comm S2 S1]
    have h2a : ofNat K 2 * (ofNat K m * S3) = ofNat K m * S3 + ofNat K m * S3 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
    have h2b : ofNat K 2 * (S1 * S2) = S1 * S2 + S1 * S2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
    rw [h2a, h2b]
  -- Combine: LHS = S1 * hpart1 - hpart2
  have hcombine : fsum m (fun i => fsum m (fun j =>
      (lam i - lam j) * (lam i - lam j) * (S1 - lam i - lam j))) =
      S1 * fsum m (fun i => fsum m (fun j => (lam i - lam j) * (lam i - lam j))) -
      fsum m (fun i => fsum m (fun j => (lam i - lam j) * (lam i - lam j) * (lam i + lam j))) := by
    rw [← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro i
    rw [← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro j
    have hs : S1 - lam i - lam j = S1 - (lam i + lam j) := by
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hs, mul_sub, mul_comm S1]
  change fsum m (fun i => fsum m (fun j =>
      (lam i - lam j) * (lam i - lam j) * (S1 - lam i - lam j))) =
    ofNat K 2 * (ofNat K (m + 1) * S1 * S2 - S1 * S1 * S1 - ofNat K m * S3)
  rw [hcombine, hpart1, hpart2, ofNat_add, ofNat_one]
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, right_distrib, one_mul', right_distrib]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have t1 : S1 * (ofNat K 2 * (ofNat K m * S2)) = ofNat K 2 * (ofNat K m * S1 * S2) := by ac_rfl
  have t2 : S1 * (ofNat K 2 * (S1 * S1)) = ofNat K 2 * (S1 * S1 * S1) := by ac_rfl
  have t3 : ofNat K 2 * (S1 * S2) = ofNat K 2 * (S1 * S2) := rfl
  rw [t1, t2, left_distrib]; ac_rfl

/-- **Haar-conditioned marginal spectral probe nonnegativity (`uniform-qutrit-fourth.tex`)**:
    For any `m` nonnegative eigenvalues `λ_i ≥ 0`,
    `(m + 1) S_1 S_2 - S_1^3 - m S_3 ≥ 0`. -/
theorem haar_spectral_probe_nonneg (m : Nat) (lam : Fin m → K)
    (hlam : ∀ i, (0 : K) ≤ lam i) :
    (0 : K) ≤ ofNat K (m + 1) * powSum1 m lam * powSum2 m lam -
      powSum1 m lam * powSum1 m lam * powSum1 m lam -
      ofNat K m * powSum3 m lam := by
  have h2nn : (0 : K) ≤ ofNat K 2 * (ofNat K (m + 1) * powSum1 m lam * powSum2 m lam -
      powSum1 m lam * powSum1 m lam * powSum1 m lam -
      ofNat K m * powSum3 m lam) := by
    rw [← haar_spectral_probe_identity]
    apply fsum_nonneg; intro i
    apply fsum_nonneg; intro j
    by_cases hij : i = j
    · subst hij; rw [sub_self, zero_mul, zero_mul]; exact le_refl 0
    · apply mul_nonneg (sq_nonneg _)
      -- Show powSum1 m lam - lam i - lam j ≥ 0 since i ≠ j and all lam k ≥ 0
      rw [zero_eq, sub_nonneg, sub_eq_add_neg]
      have hge : lam i + lam j ≤ powSum1 m lam := by
        have hsum_ij : lam i + lam j =
            fsum m (fun k => if k = i then lam i else if k = j then lam j else 0) := by
          have hsplit : fsum m (fun k => if k = i then lam i else if k = j then lam j else 0) =
              fsum m (fun k => (if i = k then lam i else 0) + (if j = k then lam j else 0)) := by
            apply fsum_congr; intro k
            by_cases hki : k = i
            · subst hki
              have hne : ¬ (j = k) := fun h => hij h.symm
              simp [hne, add_zero]
            · have hne1 : ¬ (i = k) := fun h => hki h.symm
              by_cases hkj : k = j
              · subst hkj; simp [hki, hne1, zero_add']
              · have hne2 : ¬ (j = k) := fun h => hkj h.symm
                simp [hki, hne1, hkj, hne2, add_zero]
          rw [hsplit, fsum_add, fsum_ite_eq, fsum_ite_eq]
        rw [hsum_ij]
        apply fsum_le_fsum; intro k
        by_cases hki : k = i
        · subst hki; simp [le_refl]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, le_refl]
          · simp [hki, hkj, hlam k]
      have h1 := add_le_add_right (-lam i) hge
      have hcan : lam i + lam j + -lam i = lam j := by
        calc lam i + lam j + -lam i = lam j + (lam i + -lam i) := by ac_rfl
          _ = lam j := by rw [add_neg_cancel', add_zero]
      rwa [hcan] at h1
  have hdiv := div_nonneg h2nn (ofNat_pos (K := K) (n := 2) (by omega))
  rwa [mul_comm (ofNat K 2), mul_div_cancel (ofNat_ne_zero (by omega))] at hdiv

/-- **Infinite-dimension limit of the marginal spectral probe**:
    For any `m` nonnegative eigenvalues `λ_i ≥ 0`, `S_1 S_2 - S_3 ≥ 0`. -/
theorem haar_spectral_probe_inf_nonneg (m : Nat) (lam : Fin m → K)
    (hlam : ∀ i, (0 : K) ≤ lam i) :
    (0 : K) ≤ powSum1 m lam * powSum2 m lam - powSum3 m lam := by
  have hrew : powSum1 m lam * powSum2 m lam - powSum3 m lam =
      fsum m (fun i => lam i * (powSum2 m lam - lam i * lam i)) := by
    have h1 : fsum m (fun i => lam i * powSum2 m lam) = powSum1 m lam * powSum2 m lam := by
      rw [fsum_mul_right]; rfl
    have h2 : fsum m (fun i => lam i * (lam i * lam i)) = powSum3 m lam := by
      apply fsum_congr; intro i; ac_rfl
    have h3 : fsum m (fun i => lam i * powSum2 m lam - lam i * (lam i * lam i)) =
        fsum m (fun i => lam i * (powSum2 m lam - lam i * lam i)) := by
      apply fsum_congr; intro i; rw [mul_sub]
    rw [← h3, fsum_sub, h1, h2]
  rw [hrew]
  apply fsum_nonneg; intro i
  apply mul_nonneg (hlam i)
  rw [zero_eq, sub_nonneg]
  have hle : lam i * lam i = fsum m (fun j => if i = j then lam i * lam i else 0) :=
    (fsum_ite_eq i (lam i * lam i)).symm
  rw [hle]
  apply fsum_le_fsum; intro j
  by_cases hij : i = j
  · subst hij; simp [le_refl]
  · simp [hij, sq_nonneg]

-- ============================================================================
-- Section 6: Preconditioned ℓ_∞ Contraction Certification
-- ============================================================================

/-- Matrix-vector product `(A v)_i = ∑_j A_{ij} v_j`. -/
def matVec {n : Nat} (A : Fin n → Fin n → K) (v : Fin n → K) (i : Fin n) : K :=
  fsum n (fun j => A i j * v j)

/-- Matrix-matrix product `(A B)_{ik} = ∑_j A_{ij} B_{jk}`. -/
def matMul {n : Nat} (A B : Fin n → Fin n → K) (i k : Fin n) : K :=
  fsum n (fun j => A i j * B j k)

/-- Identity matrix `I_n`. -/
def matId (n : Nat) (i j : Fin n) : K := if i = j then 1 else 0

private theorem matVec_matMul {n : Nat} (A B : Fin n → Fin n → K) (v : Fin n → K) (i : Fin n) :
    matVec (matMul A B) v i = matVec A (matVec B v) i := by
  unfold matVec matMul
  have h1 : fsum n (fun k => fsum n (fun j => A i j * B j k) * v k) =
      fsum n (fun k => fsum n (fun j => A i j * (B j k * v k))) := by
    apply fsum_congr; intro k
    rw [← fsum_mul_right]
    apply fsum_congr; intro j; ac_rfl
  rw [h1, fsum_swap]
  apply fsum_congr; intro j
  rw [← fsum_mul_left]

private theorem matVec_id {n : Nat} (v : Fin n → K) (i : Fin n) :
    matVec (matId n) v i = v i := by
  unfold matVec matId
  have h1 : fsum n (fun j => (if i = j then (1 : K) else 0) * v j) =
      fsum n (fun j => if i = j then v i else 0) := by
    apply fsum_congr; intro j
    by_cases h : i = j
    · subst h; simp [one_mul']
    · simp [h, zero_mul]
  rw [h1, fsum_ite_eq]

/-- **Preconditioned `ℓ_∞` contraction certification (`uniform-qutrit-fourth.tex`, Section 2)**:
    Given an `(n+1) × (n+1)` system `M v = b`, approximate solution `v*`, and preconditioner `J`:
    if `‖I - J M‖_∞ ≤ α < 1` and `‖J (M v* - b)‖_∞ ≤ η (1 - α)`, then
    every exact solution `v` satisfies `|v_i - v*_i| ≤ η` for every coordinate `i`. -/
theorem preconditioned_linf_contraction {n : Nat}
    (M J : Fin (n + 1) → Fin (n + 1) → K) (b v vStar : Fin (n + 1) → K)
    {alpha eta : K} (halpha : alpha < 1)
    (hMv : ∀ i, matVec M v i = b i)
    (hE : ∀ i, fsum (n + 1) (fun j => absK (matId (n + 1) i j - matMul J M i j)) ≤ alpha)
    (hr : ∀ i, absK (matVec J (fun j => matVec M vStar j - b j) i) ≤ eta * (1 - alpha)) :
    ∀ i, absK (v i - vStar i) ≤ eta := by
  let diff : Fin (n + 1) → K := fun i => v i - vStar i
  let res : Fin (n + 1) → K := fun i => matVec M vStar i - b i
  -- Key identity: diff i = ((I - J M) diff) i - (J res) i
  have hident : ∀ i, diff i =
      matVec (fun r c => matId (n + 1) r c - matMul J M r c) diff i - matVec J res i := by
    intro i
    have hJM : matVec (matMul J M) diff i = -matVec J res i := by
      rw [matVec_matMul]
      have hMd : ∀ j, matVec M diff j = -res j := by
        intro j
        unfold matVec
        have h1 : fsum (n + 1) (fun k => M j k * (v k - vStar k)) =
            matVec M v j - matVec M vStar j := by
          unfold matVec
          rw [← fsum_sub]
          apply fsum_congr; intro k; rw [mul_sub]
        rw [h1, hMv j]
        simp only [res, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      have h2 : fsum (n + 1) (fun j => J i j * matVec M diff j) =
          fsum (n + 1) (fun j => -(J i j * res j)) := by
        apply fsum_congr; intro j; rw [hMd j, mul_neg]
      unfold matVec at h2 ⊢
      rw [h2]
      have hneg : ∀ (m : Nat) (g : Fin m → K), fsum m (fun j => -g j) = -fsum m g := by
        intro m g
        induction m with
        | zero => simp [fsum, neg_zero]
        | succ m ih => simp only [fsum, ih, neg_add]
      exact hneg _ _
    have hI : matVec (fun r c => matId (n + 1) r c - matMul J M r c) diff i =
        diff i - matVec (matMul J M) diff i := by
      have hId := matVec_id diff i
      unfold matVec at hId ⊢
      rw [← hId, ← fsum_sub]
      apply fsum_congr; intro j; rw [sub_mul]
    rw [hI, hJM, sub_eq_add_neg, sub_eq_add_neg, neg_neg]
    calc diff i = diff i + (matVec J res i + -matVec J res i) := by rw [add_neg_cancel', add_zero]
      _ = diff i + matVec J res i + -matVec J res i := by ac_rfl
  -- Pick i₀ maximizing |diff i|
  rcases exists_fin_max n (fun i => absK (diff i)) with ⟨i₀, hi₀⟩
  let D := absK (diff i₀)
  have hD_le : D ≤ alpha * D + eta * (1 - alpha) := by
    have hstep1 : D ≤ absK (matVec (fun r c => matId (n + 1) r c - matMul J M r c) diff i₀) +
        absK (matVec J res i₀) := by
      change absK (diff i₀) ≤ _
      rw [hident i₀]
      exact absK_sub_le _ _
    have hstep2 : absK (matVec (fun r c => matId (n + 1) r c - matMul J M r c) diff i₀) ≤
        alpha * D := by
      unfold matVec
      have h1 := absK_fsum_le (fun j => (matId (n + 1) i₀ j - matMul J M i₀ j) * diff j)
      have h2 : fsum (n + 1) (fun j => absK ((matId (n + 1) i₀ j - matMul J M i₀ j) * diff j)) ≤
          fsum (n + 1) (fun j => absK (matId (n + 1) i₀ j - matMul J M i₀ j) * D) := by
        apply fsum_le_fsum; intro j
        rw [absK_mul]
        exact mul_le_mul_of_nonneg_left (hi₀ j) (absK_nonneg _)
      rw [fsum_mul_right] at h2
      have h3 := mul_le_mul_of_nonneg_right (hE i₀) (absK_nonneg (diff i₀))
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hstep1 (add_le_add hstep2 (hr i₀))
  -- (1 - alpha) * D ≤ (1 - alpha) * eta, and 1 - alpha > 0
  have h1a_pos : (0 : K) < 1 - alpha := sub_pos.mpr halpha
  have hD_eta : D ≤ eta := by
    have hsub : (1 - alpha) * D ≤ (1 - alpha) * eta := by
      rw [sub_mul, one_mul', mul_comm (1 - alpha) eta]
      have h := add_le_add_right (-(alpha * D)) hD_le
      rw [← sub_eq_add_neg] at h
      have hrhs : alpha * D + eta * (1 - alpha) + -(alpha * D) = eta * (1 - alpha) := by
        calc alpha * D + eta * (1 - alpha) + -(alpha * D)
            = eta * (1 - alpha) + (alpha * D + -(alpha * D)) := by ac_rfl
          _ = eta * (1 - alpha) := by rw [add_neg_cancel', add_zero]
      rwa [hrhs] at h
    have hdiv := div_le_div_of_nonneg_right hsub h1a_pos
    rwa [mul_comm (1 - alpha) D, mul_div_cancel (ne_of_gt h1a_pos),
         mul_comm (1 - alpha) eta, mul_div_cancel (ne_of_gt h1a_pos)] at hdiv
  intro i
  exact le_trans (hi₀ i) hD_eta

/-- Strict positivity consequence of preconditioned contraction:
    if `|v_i - v*_i| ≤ η < v*_i`, then `0 < v_i`. -/
theorem preconditioned_positivity_of_margin {v vStar eta : K}
    (herr : absK (v - vStar) ≤ eta) (hmargin : eta < vStar) :
    (0 : K) < v := by
  have hlow := (absK_le_iff.mp herr).1
  -- -eta ≤ v - vStar, so vStar - eta ≤ v, and 0 < vStar - eta
  have h1 := add_le_add_right vStar hlow
  rw [sub_add_cancel] at h1
  have h2 : (0 : K) < -eta + vStar := by
    rw [add_comm, ← sub_eq_add_neg]; exact sub_pos.mpr hmargin
  exact lt_of_lt_of_le h2 h1

-- ============================================================================
-- Section 7: Complete Integer Coverage Partition for b ≥ 3
-- ============================================================================

/-- **Complete integer coverage partition (`uniform-qutrit-fourth.tex`, Section 4)**:
    Every integer `b ≥ 3` falls into exactly one of the four verified regimes:
    `b = 3` (`MixedFiveSix`), direct `[4, 19]`, affine `[20, 512]`, or tail `[513, ∞)`. -/
theorem qutrit_fourth_integer_coverage (b : Nat) (hb : 3 ≤ b) :
    b = 3 ∨ (4 ≤ b ∧ b ≤ 19) ∨ (20 ≤ b ∧ b ≤ 512) ∨ 513 ≤ b := by
  omega

/-- **Tail parameter bound (`uniform-qutrit-fourth.tex`, Section 4)**:
    For every integer `b ≥ 513`, `0 < 2 / (b - 1) ≤ 1 / 256`. -/
theorem qutrit_fourth_tail_y_bound (b : Nat) (hb : 513 ≤ b) :
    (0 : K) < ofNat K 2 / (ofNat K b - 1) ∧
    ofNat K 2 / (ofNat K b - 1) ≤ (1 : K) / ofNat K 256 := by
  have hb1_eq : ofNat K b - 1 = ofNat K (b - 1) := by
    rw [← ofNat_one, ← ofNat_sub (by omega)]
  have hbm1_pos : (0 : K) < ofNat K (b - 1) := ofNat_pos (by omega)
  rw [hb1_eq]
  refine ⟨div_pos (ofNat_pos (by omega)) hbm1_pos, ?_⟩
  rw [div_le_iff hbm1_pos, div_mul_eq_mul_div, one_mul',
      le_div_iff (ofNat_pos (K := K) (n := 256) (by omega))]
  rw [← ofNat_mul]
  exact ofNat_le_ofNat (by omega)

-- ============================================================================
-- Section 8: Exact PPT-vs-Separable Separation & Strict Monotonicity
-- ============================================================================

/-- Asymptotic PPT overlap at `(∞,∞,∞,d,d)`: `d^2 / [2 (d^2 + 2 d + 2)]`. -/
def pptInfThree (d : K) : K :=
  d * d / (ofNat K 2 * (d * d + ofNat K 2 * d + ofNat K 2))

/-- Asymptotic separable overlap at `(∞,∞,∞,d,d)`: `β_d / 4 = (d - 1) / (8 d)`. -/
def sepInfThree (d : K) : K := (d - 1) / (ofNat K 8 * d)

theorem sepInfThree_eq_beta_div_four {d : K} (hd : d ≠ 0) :
    sepInfThree d = beta d / ofNat K 4 := by
  unfold sepInfThree
  rw [beta_eq_div hd, div_div _ _ _ (mul_ne_zero (ofNat_ne_zero (by omega)) hd)
      (ofNat_ne_zero (by omega))]
  congr 1
  have h8 : ofNat K 8 = ofNat K 2 * ofNat K 4 := ofNat_mul 2 4
  rw [h8]; ac_rfl

/-- Exact PPT/separable evaluations at `(∞,∞,∞,3,3)`: `1/12`, `9/34`, ratio `54/17`. -/
theorem sep_ppt_ratio_d3 :
    sepInfThree (ofNat K 3) = 1 / ofNat K 12 ∧
    pptInfThree (ofNat K 3) = ofNat K 9 / ofNat K 34 ∧
    pptInfThree (ofNat K 3) / sepInfThree (ofNat K 3) = ofNat K 54 / ofNat K 17 := by
  have hsep : sepInfThree (ofNat K 3) = 1 / ofNat K 12 := by
    unfold sepInfThree
    have h31 : ofNat K 3 - 1 = ofNat K 2 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h31, div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)))
        (ofNat_ne_zero (by omega)), one_mul', ← ofNat_mul, ← ofNat_mul]
  have hppt : pptInfThree (ofNat K 3) = ofNat K 9 / ofNat K 34 := by
    unfold pptInfThree
    have hnum : ofNat K 3 * ofNat K 3 = ofNat K 9 := (ofNat_mul 3 3).symm
    have hden : ofNat K 2 * (ofNat K 3 * ofNat K 3 + ofNat K 2 * ofNat K 3 + ofNat K 2) =
        ofNat K 34 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul]
    rw [hden, hnum]
  refine ⟨hsep, hppt, ?_⟩
  rw [hsep, hppt]
  have h34 : ofNat K 34 ≠ 0 := ofNat_ne_zero (by omega)
  have h12 : ofNat K 12 ≠ 0 := ofNat_ne_zero (by omega)
  have h112 : (1 : K) / ofNat K 12 ≠ 0 := ne_of_gt (div_pos zero_lt_one (ofNat_pos (by omega)))
  rw [div_eq_div_iff h112 (ofNat_ne_zero (by omega))]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_one, div_eq_div_iff h34 h12]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- Exact PPT/separable evaluations at `(∞,∞,∞,4,4)`: `3/32`, `4/13`, ratio `128/39`. -/
theorem sep_ppt_ratio_d4 :
    sepInfThree (ofNat K 4) = ofNat K 3 / ofNat K 32 ∧
    pptInfThree (ofNat K 4) = ofNat K 4 / ofNat K 13 ∧
    pptInfThree (ofNat K 4) / sepInfThree (ofNat K 4) = ofNat K 128 / ofNat K 39 := by
  have hsep : sepInfThree (ofNat K 4) = ofNat K 3 / ofNat K 32 := by
    unfold sepInfThree
    have h41 : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h41, ← ofNat_mul]
  have hppt : pptInfThree (ofNat K 4) = ofNat K 4 / ofNat K 13 := by
    unfold pptInfThree
    have hnum : ofNat K 4 * ofNat K 4 = ofNat K 16 := (ofNat_mul 4 4).symm
    have hden : ofNat K 2 * (ofNat K 4 * ofNat K 4 + ofNat K 2 * ofNat K 4 + ofNat K 2) =
        ofNat K 52 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul]
    rw [hden, hnum, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  refine ⟨hsep, hppt, ?_⟩
  rw [hsep, hppt]
  have h332 : ofNat K 3 / ofNat K 32 ≠ 0 :=
    ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  rw [div_eq_div_iff h332 (ofNat_ne_zero (by omega))]
  rw [div_mul_eq_mul_div, mul_div_assoc,
      div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- Exact PPT/separable evaluations at `(∞,∞,∞,5,5)`: `1/10`, `25/74`, ratio `125/37`. -/
theorem sep_ppt_ratio_d5 :
    sepInfThree (ofNat K 5) = 1 / ofNat K 10 ∧
    pptInfThree (ofNat K 5) = ofNat K 25 / ofNat K 74 ∧
    pptInfThree (ofNat K 5) / sepInfThree (ofNat K 5) = ofNat K 125 / ofNat K 37 := by
  have hsep : sepInfThree (ofNat K 5) = 1 / ofNat K 10 := by
    unfold sepInfThree
    have h51 : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h51, div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)))
        (ofNat_ne_zero (by omega)), one_mul', ← ofNat_mul, ← ofNat_mul]
  have hppt : pptInfThree (ofNat K 5) = ofNat K 25 / ofNat K 74 := by
    unfold pptInfThree
    have hnum : ofNat K 5 * ofNat K 5 = ofNat K 25 := (ofNat_mul 5 5).symm
    have hden : ofNat K 2 * (ofNat K 5 * ofNat K 5 + ofNat K 2 * ofNat K 5 + ofNat K 2) =
        ofNat K 74 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul]
    rw [hden, hnum]
  refine ⟨hsep, hppt, ?_⟩
  rw [hsep, hppt]
  have h110 : (1 : K) / ofNat K 10 ≠ 0 := ne_of_gt (div_pos zero_lt_one (ofNat_pos (by omega)))
  rw [div_eq_div_iff h110 (ofNat_ne_zero (by omega))]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_one,
      div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- Exact PPT/separable evaluations at `(∞,∞,∞,6,6)`: `5/48`, `9/25`, ratio `432/125`. -/
theorem sep_ppt_ratio_d6 :
    sepInfThree (ofNat K 6) = ofNat K 5 / ofNat K 48 ∧
    pptInfThree (ofNat K 6) = ofNat K 9 / ofNat K 25 ∧
    pptInfThree (ofNat K 6) / sepInfThree (ofNat K 6) = ofNat K 432 / ofNat K 125 := by
  have hsep : sepInfThree (ofNat K 6) = ofNat K 5 / ofNat K 48 := by
    unfold sepInfThree
    have h61 : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h61, ← ofNat_mul]
  have hppt : pptInfThree (ofNat K 6) = ofNat K 9 / ofNat K 25 := by
    unfold pptInfThree
    have hnum : ofNat K 6 * ofNat K 6 = ofNat K 36 := (ofNat_mul 6 6).symm
    have hden : ofNat K 2 * (ofNat K 6 * ofNat K 6 + ofNat K 2 * ofNat K 6 + ofNat K 2) =
        ofNat K 100 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul]
    rw [hden, hnum, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  refine ⟨hsep, hppt, ?_⟩
  rw [hsep, hppt]
  have h548 : ofNat K 5 / ofNat K 48 ≠ 0 :=
    ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  rw [div_eq_div_iff h548 (ofNat_ne_zero (by omega))]
  rw [div_mul_eq_mul_div, mul_div_assoc,
      div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-- Exact PPT-over-separable ratio along `(∞, b, b, 3, 3)`:
    `R(b) = 54 b^3 / (17 b^3 + 33 b^2 - 50)`. -/
def pptOverSepQutritFourth (b : K) : K :=
  ofNat K 54 * (b * b * b) /
    (ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50)

/-- Denominator positivity of `pptOverSepQutritFourth b` for `b ≥ 3`. -/
theorem pptOverSep_den_pos {b : K} (hb3 : ofNat K 3 ≤ b) :
    (0 : K) < ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50 := by
  have hb0 : (0 : K) < b := lt_of_lt_of_le (ofNat_pos (by omega)) hb3
  have hb2 : ofNat K 9 ≤ b * b := by
    have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
    rw [h9]
    exact le_trans (mul_le_mul_of_nonneg_left hb3 (ofNat_nonneg 3))
      (mul_le_mul_of_nonneg_right hb3 (le_of_lt hb0))
  have h33b2 : ofNat K 50 < ofNat K 33 * (b * b) := by
    have h1 : ofNat K 50 < ofNat K 33 * ofNat K 9 := by
      rw [← ofNat_mul]; exact ofNat_lt_ofNat (by omega)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hb2 (ofNat_nonneg 33))
  have h17pos : (0 : K) < ofNat K 17 * (b * b * b) :=
    mul_pos (ofNat_pos (by omega)) (mul_pos (mul_pos hb0 hb0) hb0)
  rw [sub_pos]
  have h := add_lt_add_left (ofNat K 17 * (b * b * b)) h33b2
  have h0 : ofNat K 50 < ofNat K 17 * (b * b * b) + ofNat K 50 := by
    have := add_lt_add_right (ofNat K 50) h17pos
    rwa [zero_add'] at this
  exact lt_trans h0 h

/-- **Exact algebraic derivation of `R(b)` along `(∞, b, b, 3, 3)`**:
    `(9 b^2 / [2 (17 b^2 + 50 b + 50)]) / ((b - 1) / (12 b)) = 54 b^3 / (17 b^3 + 33 b^2 - 50)`. -/
theorem ppt_over_sep_qutrit_fourth_formula {b : K} (hb3 : ofNat K 3 ≤ b) :
    (ofNat K 9 * (b * b) / (ofNat K 2 * (ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50))) /
      hSep5 b (ofNat K 3) =
    pptOverSepQutritFourth b := by
  have hb0 : (0 : K) < b := lt_of_lt_of_le (ofNat_pos (by omega)) hb3
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hb1_pos : (0 : K) < b - 1 := sub_pos.mpr (lt_of_lt_of_le (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega)) hb3)
  have hden1_pos : (0 : K) < ofNat K 2 * (ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50) := by
    apply mul_pos (ofNat_pos (by omega))
    apply add_pos_of_pos
    · exact add_pos_of_pos (mul_pos (ofNat_pos (by omega)) (mul_pos hb0 hb0))
        (mul_pos (ofNat_pos (by omega)) hb0)
    · exact ofNat_pos (by omega)
  have hden2_pos := pptOverSep_den_pos hb3
  rw [hSep5_qutrit_fourth hbne]
  have hsep_ne : (b - 1) / (ofNat K 12 * b) ≠ 0 :=
    ne_of_gt (div_pos hb1_pos (mul_pos (ofNat_pos (by omega)) hb0))
  unfold pptOverSepQutritFourth
  rw [div_eq_div_iff hsep_ne (ne_of_gt hden2_pos)]
  rw [div_mul_eq_mul_div, mul_div_assoc,
      div_eq_div_iff (ne_of_gt hden1_pos) (mul_ne_zero (ofNat_ne_zero (by omega)) hbne)]
  -- Key polynomial identity: (17 b^2 + 50 b + 50) * (b - 1) = 17 b^3 + 33 b^2 - 50
  have hpoly : (ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50) * (b - 1) =
      ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50 := by
    rw [mul_sub, mul_one, right_distrib, right_distrib]
    have h50 : ofNat K 50 = ofNat K 17 + ofNat K 33 := ofNat_add 17 33
    have t1 : ofNat K 17 * (b * b) * b = ofNat K 17 * (b * b * b) := by ac_rfl
    have t2 : ofNat K 50 * b * b = ofNat K 17 * (b * b) + ofNat K 33 * (b * b) := by
      rw [h50, right_distrib, right_distrib]; ac_rfl
    rw [t1, t2]
    simp only [sub_eq_add_neg, neg_add]
    have hc1 : ofNat K 17 * (b * b) + -(ofNat K 17 * (b * b)) = 0 := add_neg_cancel' _
    have hc2 : ofNat K 50 * b + -(ofNat K 50 * b) = 0 := add_neg_cancel' _
    calc ofNat K 17 * (b * b * b) + (ofNat K 17 * (b * b) + ofNat K 33 * (b * b)) +
          ofNat K 50 * b + (-(ofNat K 17 * (b * b)) + -(ofNat K 50 * b) + -(ofNat K 50))
        = ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) + -(ofNat K 50) +
          (ofNat K 17 * (b * b) + -(ofNat K 17 * (b * b))) +
          (ofNat K 50 * b + -(ofNat K 50 * b)) := by ac_rfl
      _ = ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) + -(ofNat K 50) := by
          rw [hc1, hc2, add_zero, add_zero]
  have h108 : ofNat K 9 * ofNat K 12 = ofNat K 54 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  calc ofNat K 9 * (b * b) * (ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50) *
        (ofNat K 12 * b)
      = (ofNat K 9 * ofNat K 12) * (b * b * b) *
          (ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50) := by ac_rfl
    _ = (ofNat K 54 * ofNat K 2) * (b * b * b) *
          ((ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50) * (b - 1)) := by
            rw [h108, ← hpoly]
    _ = ofNat K 54 * (b * b * b) * (b - 1) *
          (ofNat K 2 * (ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50)) := by ac_rfl

/-- **Strict upper bound along `(∞, b, b, 3, 3)`**:
    For all `b ≥ 3`, `pptOverSepQutritFourth b < 54 / 17`. -/
theorem ppt_over_sep_qutrit_fourth_lt_limit {b : K} (hb3 : ofNat K 3 ≤ b) :
    pptOverSepQutritFourth b < ofNat K 54 / ofNat K 17 := by
  have hb0 : (0 : K) < b := lt_of_lt_of_le (ofNat_pos (by omega)) hb3
  have hden_pos := pptOverSep_den_pos hb3
  unfold pptOverSepQutritFourth
  rw [div_lt_iff hden_pos, div_mul_eq_mul_div, lt_div_iff (ofNat_pos (K := K) (n := 17) (by omega))]
  have hlt : ofNat K 17 * (b * b * b) <
      ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50 := by
    rw [← sub_pos]
    have hdiff : (ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) - ofNat K 50) -
        ofNat K 17 * (b * b * b) = ofNat K 33 * (b * b) - ofNat K 50 := by
      simp only [sub_eq_add_neg]
      calc ofNat K 17 * (b * b * b) + ofNat K 33 * (b * b) + -(ofNat K 50) +
            -(ofNat K 17 * (b * b * b))
          = ofNat K 33 * (b * b) + -(ofNat K 50) +
            (ofNat K 17 * (b * b * b) + -(ofNat K 17 * (b * b * b))) := by ac_rfl
        _ = ofNat K 33 * (b * b) + -(ofNat K 50) := by rw [add_neg_cancel', add_zero]
    rw [hdiff, sub_pos]
    have hb2 : ofNat K 9 ≤ b * b := by
      have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
      rw [h9]
      exact le_trans (mul_le_mul_of_nonneg_left hb3 (ofNat_nonneg 3))
        (mul_le_mul_of_nonneg_right hb3 (le_of_lt hb0))
    have h1 : ofNat K 50 < ofNat K 33 * ofNat K 9 := by
      rw [← ofNat_mul]; exact ofNat_lt_ofNat (by omega)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hb2 (ofNat_nonneg 33))
  have hmul := mul_lt_mul_of_pos_left hlt (ofNat_pos (K := K) (n := 54) (by omega))
  have hrew : ofNat K 54 * (b * b * b) * ofNat K 17 = ofNat K 54 * (ofNat K 17 * (b * b * b)) := by
    ac_rfl
  rwa [hrew]

/-- **Strict monotonicity along `(∞, b, b, 3, 3)` (`uniform-qutrit-fourth.tex`)**:
    For all `3 ≤ b1 < b2`, `pptOverSepQutritFourth b1 < pptOverSepQutritFourth b2`. -/
theorem ppt_over_sep_qutrit_fourth_strict_mono {b1 b2 : K}
    (hb1 : ofNat K 3 ≤ b1) (hlt : b1 < b2) :
    pptOverSepQutritFourth b1 < pptOverSepQutritFourth b2 := by
  have hb2 : ofNat K 3 ≤ b2 := le_of_lt (lt_of_le_of_lt hb1 hlt)
  have hb1_pos : (0 : K) < b1 := lt_of_lt_of_le (ofNat_pos (by omega)) hb1
  have hb2_pos : (0 : K) < b2 := lt_trans hb1_pos hlt
  have hd1_pos := pptOverSep_den_pos hb1
  have hd2_pos := pptOverSep_den_pos hb2
  unfold pptOverSepQutritFourth
  rw [div_lt_iff hd1_pos, div_mul_eq_mul_div, lt_div_iff hd2_pos, ← sub_pos]
  -- Factor the difference as 54 * (b2 - b1) * (33 b1^2 b2^2 - 50 (b2^2 + b1 b2 + b1^2))
  let D1 := ofNat K 17 * (b1 * b1 * b1) + ofNat K 33 * (b1 * b1) - ofNat K 50
  let D2 := ofNat K 17 * (b2 * b2 * b2) + ofNat K 33 * (b2 * b2) - ofNat K 50
  have hfac : ofNat K 54 * (b2 * b2 * b2) * D1 - ofNat K 54 * (b1 * b1 * b1) * D2 =
      ofNat K 54 * ((b2 - b1) * (ofNat K 33 * (b1 * b1 * (b2 * b2)) -
        ofNat K 50 * (b2 * b2 + b1 * b2 + b1 * b1))) := by
    have hcube : (b2 - b1) * (b2 * b2 + b1 * b2 + b1 * b1) = b2 * b2 * b2 - b1 * b1 * b1 := by
      rw [sub_mul, left_distrib, left_distrib, left_distrib, left_distrib]
      simp only [sub_eq_add_neg, neg_add]
      have c1 : b2 * (b1 * b2) = b1 * (b2 * b2) := by ac_rfl
      have c2 : b2 * (b1 * b1) = b1 * (b1 * b2) := by ac_rfl
      have c3 : b2 * (b2 * b2) = b2 * b2 * b2 := by ac_rfl
      have c4 : b1 * (b1 * b1) = b1 * b1 * b1 := by ac_rfl
      rw [c1, c2, c3, c4]
      have k1 : b1 * (b2 * b2) + -(b1 * (b2 * b2)) = 0 := add_neg_cancel' _
      have k2 : b1 * (b1 * b2) + -(b1 * (b1 * b2)) = 0 := add_neg_cancel' _
      calc b2 * b2 * b2 + b1 * (b2 * b2) + b1 * (b1 * b2) +
            (-(b1 * (b2 * b2)) + -(b1 * (b1 * b2)) + -(b1 * b1 * b1))
          = b2 * b2 * b2 + -(b1 * b1 * b1) +
            (b1 * (b2 * b2) + -(b1 * (b2 * b2))) +
            (b1 * (b1 * b2) + -(b1 * (b1 * b2))) := by ac_rfl
        _ = b2 * b2 * b2 + -(b1 * b1 * b1) := by rw [k1, k2, add_zero, add_zero]
    have hinner : (b2 * b2 * b2) * D1 - (b1 * b1 * b1) * D2 =
        (b2 - b1) * (ofNat K 33 * (b1 * b1 * (b2 * b2)) -
          ofNat K 50 * (b2 * b2 + b1 * b2 + b1 * b1)) := by
      simp only [D1, D2]
      have h50cube : (b2 - b1) * (ofNat K 50 * (b2 * b2 + b1 * b2 + b1 * b1)) =
          ofNat K 50 * (b2 * b2 * b2 - b1 * b1 * b1) := by
        rw [← hcube]; ac_rfl
      rw [mul_sub, mul_sub, left_distrib, left_distrib, mul_sub, h50cube, mul_sub, sub_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have t0 : b2 * b2 * b2 * (ofNat K 17 * (b1 * b1 * b1)) =
          b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2)) := by ac_rfl
      have t1 : b2 * b2 * b2 * (ofNat K 33 * (b1 * b1)) =
          b2 * (ofNat K 33 * (b1 * b1 * (b2 * b2))) := by ac_rfl
      have t2 : b1 * b1 * b1 * (ofNat K 33 * (b2 * b2)) =
          b1 * (ofNat K 33 * (b1 * b1 * (b2 * b2))) := by ac_rfl
      have t3 : b2 * b2 * b2 * ofNat K 50 = ofNat K 50 * (b2 * b2 * b2) := by ac_rfl
      have t4 : b1 * b1 * b1 * ofNat K 50 = ofNat K 50 * (b1 * b1 * b1) := by ac_rfl
      rw [t0, t1, t2, t3, t4]
      have kc : b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2)) +
          -(b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2))) = 0 := add_neg_cancel' _
      calc b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2)) +
            b2 * (ofNat K 33 * (b1 * b1 * (b2 * b2))) + -(ofNat K 50 * (b2 * b2 * b2)) +
            (-(b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2))) +
              -(b1 * (ofNat K 33 * (b1 * b1 * (b2 * b2)))) + ofNat K 50 * (b1 * b1 * b1))
          = (b2 * (ofNat K 33 * (b1 * b1 * (b2 * b2))) +
              -(b1 * (ofNat K 33 * (b1 * b1 * (b2 * b2)))) +
              (-(ofNat K 50 * (b2 * b2 * b2)) + ofNat K 50 * (b1 * b1 * b1))) +
            (b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2)) +
              -(b1 * b1 * b1 * (ofNat K 17 * (b2 * b2 * b2)))) := by ac_rfl
        _ = b2 * (ofNat K 33 * (b1 * b1 * (b2 * b2))) +
              -(b1 * (ofNat K 33 * (b1 * b1 * (b2 * b2)))) +
              (-(ofNat K 50 * (b2 * b2 * b2)) + ofNat K 50 * (b1 * b1 * b1)) := by
            rw [kc, add_zero]
    rw [mul_assoc (ofNat K 54) (b2 * b2 * b2) D1,
        mul_assoc (ofNat K 54) (b1 * b1 * b1) D2, ← mul_sub, hinner]
  change (0 : K) < ofNat K 54 * (b2 * b2 * b2) * D1 - ofNat K 54 * (b1 * b1 * b1) * D2
  rw [hfac]
  apply mul_pos (ofNat_pos (by omega))
  apply mul_pos (sub_pos.mpr hlt)
  rw [sub_pos]
  -- Show 50 * (b2^2 + b1 b2 + b1^2) < 33 * b1^2 * b2^2 using b1^2 ≥ 9 and b1 < b2
  have hb1_sq : ofNat K 9 ≤ b1 * b1 := by
    have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
    rw [h9]
    exact le_trans (mul_le_mul_of_nonneg_left hb1 (ofNat_nonneg 3))
      (mul_le_mul_of_nonneg_right hb1 (le_of_lt hb1_pos))
  have hb2_sq : ofNat K 9 ≤ b2 * b2 := by
    have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
    rw [h9]
    exact le_trans (mul_le_mul_of_nonneg_left hb2 (ofNat_nonneg 3))
      (mul_le_mul_of_nonneg_right hb2 (le_of_lt hb2_pos))
  have hb1b2 : ofNat K 9 ≤ b1 * b2 := by
    have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
    rw [h9]
    exact le_trans (mul_le_mul_of_nonneg_left hb2 (ofNat_nonneg 3))
      (mul_le_mul_of_nonneg_right hb1 (le_of_lt hb2_pos))
  have h50_lt_99 : ofNat K 50 < ofNat K 11 * ofNat K 9 := by
    rw [← ofNat_mul]; exact ofNat_lt_ofNat (by omega)
  have hterm1 : ofNat K 50 * (b2 * b2) < ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
    have h1 := mul_lt_mul_of_pos_right h50_lt_99 (mul_pos hb2_pos hb2_pos)
    have h2 : ofNat K 11 * ofNat K 9 * (b2 * b2) ≤ ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
      have hrew : ofNat K 11 * ofNat K 9 * (b2 * b2) = ofNat K 11 * (ofNat K 9 * (b2 * b2)) := by ac_rfl
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb1_sq (le_of_lt (mul_pos hb2_pos hb2_pos))) (ofNat_nonneg 11)
    exact lt_of_lt_of_le h1 h2
  have hterm2 : ofNat K 50 * (b1 * b2) < ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
    have h1 := mul_lt_mul_of_pos_right h50_lt_99 (mul_pos hb1_pos hb2_pos)
    have h2 : ofNat K 11 * ofNat K 9 * (b1 * b2) ≤ ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
      have hrew1 : ofNat K 11 * ofNat K 9 * (b1 * b2) = ofNat K 11 * (ofNat K 9 * (b1 * b2)) := by ac_rfl
      have hrew2 : b1 * b1 * (b2 * b2) = (b1 * b2) * (b1 * b2) := by ac_rfl
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb1b2 (le_of_lt (mul_pos hb1_pos hb2_pos))) (ofNat_nonneg 11)
    exact lt_of_lt_of_le h1 h2
  have hterm3 : ofNat K 50 * (b1 * b1) < ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
    have h1 := mul_lt_mul_of_pos_right h50_lt_99 (mul_pos hb1_pos hb1_pos)
    have h2 : ofNat K 11 * ofNat K 9 * (b1 * b1) ≤ ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
      have hrew1 : ofNat K 11 * ofNat K 9 * (b1 * b1) = ofNat K 11 * (ofNat K 9 * (b1 * b1)) := by ac_rfl
      have hrew2 : b1 * b1 * (b2 * b2) = (b2 * b2) * (b1 * b1) := by ac_rfl
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb2_sq (le_of_lt (mul_pos hb1_pos hb1_pos))) (ofNat_nonneg 11)
    exact lt_of_lt_of_le h1 h2
  have hsum : ofNat K 50 * (b2 * b2) + ofNat K 50 * (b1 * b2) + ofNat K 50 * (b1 * b1) <
      ofNat K 11 * (b1 * b1 * (b2 * b2)) + ofNat K 11 * (b1 * b1 * (b2 * b2)) +
        ofNat K 11 * (b1 * b1 * (b2 * b2)) := by
    have h12 := lt_trans (add_lt_add_right (ofNat K 50 * (b1 * b2)) hterm1)
      (add_lt_add_left (ofNat K 11 * (b1 * b1 * (b2 * b2))) hterm2)
    exact lt_trans (add_lt_add_right (ofNat K 50 * (b1 * b1)) h12)
      (add_lt_add_left (ofNat K 11 * (b1 * b1 * (b2 * b2)) + ofNat K 11 * (b1 * b1 * (b2 * b2))) hterm3)
  have h33 : ofNat K 11 * (b1 * b1 * (b2 * b2)) + ofNat K 11 * (b1 * b1 * (b2 * b2)) +
      ofNat K 11 * (b1 * b1 * (b2 * b2)) = ofNat K 33 * (b1 * b1 * (b2 * b2)) := by
    rw [← right_distrib, ← right_distrib, ← ofNat_add, ← ofNat_add]
  rw [left_distrib, left_distrib, ← h33]
  exact hsum

end UnequalQutritFourth

end WHTensorNorm

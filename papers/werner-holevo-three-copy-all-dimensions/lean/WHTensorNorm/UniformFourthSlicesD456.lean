import WHTensorNorm.RatBasic
import WHTensorNorm.S3Orbits
import WHTensorNorm.UnequalFiveSixAndQutritFourth

/-!
# Uniform Fourth-Site Werner–Holevo Slices for Dimensions Four, Five, and Six

Formalizes the structural theorems, exact algebraic identities, general-`d` polynomial
pencil rescalings, strict contraction slack & complementary-minor elimination, integer
coverage partitions, and PPT-versus-separable separation from:
- `mixed-fourth-ququart/uniform-four-dimensional-fourth.tex` (v1.25.0, `d = 4`)
- `mixed-fourth-dimension-five/uniform-five-dimensional-fourth.tex` (v1.27.0, `d = 5`)
- `mixed-fourth-dimension-six/uniform-six-dimensional-fourth.tex` (v1.28.0, `d = 6`)

All results are proved over an arbitrary `OrderedField K` (zero Mathlib, standard
Lean 4 axioms only). Note that the large rational Python/FLINT certificate matrix
replays remain verified by the accompanying exact Python/FLINT scripts outside Lean.
-/

namespace WHTensorNorm

namespace UniformFourthSlicesD456

open OrderedField
open UnequalQutritFourth

variable {K : Type} [OrderedField K]

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private theorem add_pos_of_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) :
    (0 : K) < a + b := by
  have h := add_lt_add_left a hb
  rw [add_zero] at h
  exact lt_trans ha h

private theorem add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) :
    (0 : K) < a + b := by
  have h := add_le_add (le_refl a) hb
  rw [add_zero] at h
  exact lt_of_lt_of_le ha h

private theorem neg_sub' (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

private theorem fsum_neg' {n : Nat} (f : Fin n → K) :
    fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => simp only [fsum, neg_zero]
  | succ m ih => simp only [fsum, ih, neg_add]

private theorem div_lt_div_iff' {a b c d : K} (hb : (0 : K) < b) (hd : (0 : K) < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [div_lt_iff hb]
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hd
    have h2 : c / d * b * d = c * b := by
      calc c / d * b * d = b * (c / d * d) := by ac_rfl
        _ = b * c := by rw [div_mul_cancel (ne_of_gt hd)]
        _ = c * b := by ac_rfl
    rwa [h2] at h1
  · intro h
    by_cases hlt : a < c / d * b
    · exact hlt
    · exfalso
      have hle : c / d * b ≤ a := by
        by_cases h1 : c / d * b ≤ a
        · exact h1
        · exact False.elim (hlt (lt_of_not_le h1))
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hd)
      have h2 : c / d * b * d = c * b := by
        calc c / d * b * d = b * (c / d * d) := by ac_rfl
          _ = b * c := by rw [div_mul_cancel (ne_of_gt hd)]
          _ = c * b := by ac_rfl
      rw [h2] at hm
      exact lt_irrefl _ (lt_of_lt_of_le h hm)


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

private theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [fsum, fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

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
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (mt hiff.mp h), if_neg h]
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
-- Section 1: General-d Fourth-Site Formulas & Specializations (d = 4, 5, 6)
-- ============================================================================

/-- General five-factor separable optimum `h_sep(a,b,c,d,e) = (b - 1)(d - 1)/(8 b d)`. -/
theorem hSep5_general_fourth {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    hSep5 b d = (b - 1) * (d - 1) / (ofNat K 8 * b * d) := by
  unfold hSep5
  rw [beta_eq_div hb, beta_eq_div hd]
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h2b : ofNat K 2 * b ≠ 0 := mul_ne_zero h2 hb
  have h2d : ofNat K 2 * d ≠ 0 := mul_ne_zero h2 hd
  rw [div_mul_div _ _ _ _ h2b h2d, div_div _ _ _ (mul_ne_zero h2b h2d) h2]
  congr 1
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h8eq]; ac_rfl

/-- General six-factor separable optimum `h_sep(a,b,c,d,e,f) = (b - 1)(d - 1)(f - 1)/(8 b d f)`. -/
theorem hSep6_general_fourth {b d f : K} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    hSep6 b d f = (b - 1) * (d - 1) * (f - 1) / (ofNat K 8 * b * d * f) := by
  unfold hSep6
  rw [beta_eq_div hb, beta_eq_div hd, beta_eq_div hf]
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h2b : ofNat K 2 * b ≠ 0 := mul_ne_zero h2 hb
  have h2d : ofNat K 2 * d ≠ 0 := mul_ne_zero h2 hd
  have h2f : ofNat K 2 * f ≠ 0 := mul_ne_zero h2 hf
  rw [div_mul_div _ _ _ _ h2b h2d, div_mul_div _ _ _ _ (mul_ne_zero h2b h2d) h2f]
  congr 1
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h8eq]; ac_rfl

/-- General five-factor Choi norm `4 / (b d (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_5_general_fourth {a b c d e : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0)
    (hd : d ≠ 0) (hd1 : d - 1 ≠ 0) (he1 : e - 1 ≠ 0) :
    ofNat K 32 / ((a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1)) * hSep5 b d =
    ofNat K 4 / (b * d * (a - 1) * (c - 1) * (e - 1)) := by
  rw [hSep5_general_fourth hb hd]
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h1 : (a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hb1) hc1) hd1) he1
  have h2 : ofNat K 8 * b * d ≠ 0 := mul_ne_zero (mul_ne_zero h8 hb) hd
  have hR : b * d * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hd) ha1) hc1) he1
  rw [div_mul_div _ _ _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) hR]
  have h32 : ofNat K 32 = ofNat K 4 * ofNat K 8 := by rw [← ofNat_mul]
  rw [h32]; ac_rfl

/-- General six-factor Choi norm `8 / (b d f (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_6_general_fourth {a b c d e f : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0)
    (hd : d ≠ 0) (hd1 : d - 1 ≠ 0) (he1 : e - 1 ≠ 0) (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) :
    ofNat K 64 / ((a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) * (f - 1)) * hSep6 b d f =
    ofNat K 8 / (b * d * f * (a - 1) * (c - 1) * (e - 1)) := by
  rw [hSep6_general_fourth hb hd hf]
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h1 : (a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) * (f - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hb1) hc1) hd1) he1) hf1
  have h2 : ofNat K 8 * b * d * f ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h8 hb) hd) hf
  have hR : b * d * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hd) hf) ha1) hc1) he1
  rw [div_mul_div _ _ _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) hR]
  have h64 : ofNat K 64 = ofNat K 8 * ofNat K 8 := by rw [← ofNat_mul]
  rw [h64]; ac_rfl

-- --- v1.25.0 (d = 4, ququart fourth site): equations (1) and (2) ---

/-- v1.25.0 Theorem eq. (1), 5-factor: `h_sep(a,b,c,4,e) = 3(b - 1)/(32 b)`. -/
theorem hSep5_ququart_fourth {b : K} (hb : b ≠ 0) :
    hSep5 b (ofNat K 4) = ofNat K 3 * (b - 1) / (ofNat K 32 * b) := by
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep5_general_fourth hb h4,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h8 hb) h4) (mul_ne_zero h32 hb)]
  have h41 : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h32eq : ofNat K 32 = ofNat K 8 * ofNat K 4 := by rw [← ofNat_mul]
  rw [h41, h32eq]; ac_rfl

/-- v1.25.0 Theorem eq. (1), 6-factor: `h_sep(a,b,c,4,e,f) = 3(b - 1)(f - 1)/(32 b f)`. -/
theorem hSep6_ququart_fourth {b f : K} (hb : b ≠ 0) (hf : f ≠ 0) :
    hSep6 b (ofNat K 4) f = ofNat K 3 * (b - 1) * (f - 1) / (ofNat K 32 * b * f) := by
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep6_general_fourth hb h4 hf,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 hb) h4) hf)
                     (mul_ne_zero (mul_ne_zero h32 hb) hf)]
  have h41 : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h32eq : ofNat K 32 = ofNat K 8 * ofNat K 4 := by rw [← ofNat_mul]
  rw [h41, h32eq]; ac_rfl

/-- v1.25.0 Theorem eq. (2), 5-factor Choi norm: `1 / (b (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_5_ququart_fourth {a b c e : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0) (he1 : e - 1 ≠ 0) :
    ofNat K 32 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 4 - 1) * (e - 1)) * hSep5 b (ofNat K 4) =
    1 / (b * (a - 1) * (c - 1) * (e - 1)) := by
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h41 : ofNat K 4 - 1 ≠ 0 := by
    have h : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_5_general_fourth ha1 hb hb1 hc1 h4 h41 he1]
  have hL : b * ofNat K 4 * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb h4) ha1) hc1) he1
  have hR : b * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb ha1) hc1) he1
  rw [div_eq_div_iff hL hR, one_mul']; ac_rfl

/-- v1.25.0 Theorem eq. (2), 6-factor Choi norm: `2 / (b f (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_6_ququart_fourth {a b c e f : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0)
    (he1 : e - 1 ≠ 0) (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) :
    ofNat K 64 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 4 - 1) * (e - 1) * (f - 1)) *
      hSep6 b (ofNat K 4) f =
    ofNat K 2 / (b * f * (a - 1) * (c - 1) * (e - 1)) := by
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h41 : ofNat K 4 - 1 ≠ 0 := by
    have h : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_6_general_fourth ha1 hb hb1 hc1 h4 h41 he1 hf hf1]
  have hL : b * ofNat K 4 * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb h4) hf) ha1) hc1) he1
  have hR : b * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) ha1) hc1) he1
  rw [div_eq_div_iff hL hR]
  have h8 : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
  rw [h8]; ac_rfl

-- --- v1.27.0 (d = 5, five-dimensional fourth site): equations (1) and (2) ---

/-- v1.27.0 Theorem eq. (1), 5-factor: `h_sep(a,b,c,5,e) = (b - 1)/(10 b)`. -/
theorem hSep5_dim5_fourth {b : K} (hb : b ≠ 0) :
    hSep5 b (ofNat K 5) = (b - 1) / (ofNat K 10 * b) := by
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h10 : ofNat K 10 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep5_general_fourth hb h5,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h8 hb) h5) (mul_ne_zero h10 hb)]
  have h51 : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h40 : ofNat K 4 * ofNat K 10 = ofNat K 8 * ofNat K 5 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h51]
  calc (b - 1) * ofNat K 4 * (ofNat K 10 * b)
      = (ofNat K 4 * ofNat K 10) * (b - 1) * b := by ac_rfl
    _ = (ofNat K 8 * ofNat K 5) * (b - 1) * b := by rw [h40]
    _ = (b - 1) * (ofNat K 8 * b * ofNat K 5) := by ac_rfl

/-- v1.27.0 Theorem eq. (1), 6-factor: `h_sep(a,b,c,5,e,f) = (b - 1)(f - 1)/(10 b f)`. -/
theorem hSep6_dim5_fourth {b f : K} (hb : b ≠ 0) (hf : f ≠ 0) :
    hSep6 b (ofNat K 5) f = (b - 1) * (f - 1) / (ofNat K 10 * b * f) := by
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h10 : ofNat K 10 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep6_general_fourth hb h5 hf,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 hb) h5) hf)
                     (mul_ne_zero (mul_ne_zero h10 hb) hf)]
  have h51 : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h40 : ofNat K 4 * ofNat K 10 = ofNat K 8 * ofNat K 5 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h51]
  calc (b - 1) * ofNat K 4 * (f - 1) * (ofNat K 10 * b * f)
      = (ofNat K 4 * ofNat K 10) * (b - 1) * (f - 1) * b * f := by ac_rfl
    _ = (ofNat K 8 * ofNat K 5) * (b - 1) * (f - 1) * b * f := by rw [h40]
    _ = (b - 1) * (f - 1) * (ofNat K 8 * b * ofNat K 5 * f) := by ac_rfl

/-- v1.27.0 Theorem eq. (2), 5-factor Choi norm: `4 / (5 b (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_5_dim5_fourth {a b c e : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0) (he1 : e - 1 ≠ 0) :
    ofNat K 32 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 5 - 1) * (e - 1)) * hSep5 b (ofNat K 5) =
    ofNat K 4 / (ofNat K 5 * b * (a - 1) * (c - 1) * (e - 1)) := by
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h51 : ofNat K 5 - 1 ≠ 0 := by
    have h : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_5_general_fourth ha1 hb hb1 hc1 h5 h51 he1]
  congr 1; ac_rfl

/-- v1.27.0 Theorem eq. (2), 6-factor Choi norm: `8 / (5 b f (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_6_dim5_fourth {a b c e f : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0)
    (he1 : e - 1 ≠ 0) (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) :
    ofNat K 64 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 5 - 1) * (e - 1) * (f - 1)) *
      hSep6 b (ofNat K 5) f =
    ofNat K 8 / (ofNat K 5 * b * f * (a - 1) * (c - 1) * (e - 1)) := by
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h51 : ofNat K 5 - 1 ≠ 0 := by
    have h : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_6_general_fourth ha1 hb hb1 hc1 h5 h51 he1 hf hf1]
  congr 1; ac_rfl

-- --- v1.28.0 (d = 6, six-dimensional fourth site): equations (1) and (2) ---

/-- v1.28.0 Theorem eq. (1), 5-factor: `h_sep(a,b,c,6,e) = 5(b - 1)/(48 b)`. -/
theorem hSep5_dim6_fourth {b : K} (hb : b ≠ 0) :
    hSep5 b (ofNat K 6) = ofNat K 5 * (b - 1) / (ofNat K 48 * b) := by
  have h6 : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h48 : ofNat K 48 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep5_general_fourth hb h6,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h8 hb) h6) (mul_ne_zero h48 hb)]
  have h61 : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h48eq : ofNat K 48 = ofNat K 8 * ofNat K 6 := by rw [← ofNat_mul]
  rw [h61, h48eq]; ac_rfl

/-- v1.28.0 Theorem eq. (1), 6-factor: `h_sep(a,b,c,6,e,f) = 5(b - 1)(f - 1)/(48 b f)`. -/
theorem hSep6_dim6_fourth {b f : K} (hb : b ≠ 0) (hf : f ≠ 0) :
    hSep6 b (ofNat K 6) f = ofNat K 5 * (b - 1) * (f - 1) / (ofNat K 48 * b * f) := by
  have h6 : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h48 : ofNat K 48 ≠ 0 := ofNat_ne_zero (by omega)
  rw [hSep6_general_fourth hb h6 hf,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 hb) h6) hf)
                     (mul_ne_zero (mul_ne_zero h48 hb) hf)]
  have h61 : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h48eq : ofNat K 48 = ofNat K 8 * ofNat K 6 := by rw [← ofNat_mul]
  rw [h61, h48eq]; ac_rfl

/-- v1.28.0 Theorem eq. (2), 5-factor Choi norm: `2 / (3 b (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_5_dim6_fourth {a b c e : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0) (he1 : e - 1 ≠ 0) :
    ofNat K 32 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 6 - 1) * (e - 1)) * hSep5 b (ofNat K 6) =
    ofNat K 2 / (ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1)) := by
  have h6 : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h61 : ofNat K 6 - 1 ≠ 0 := by
    have h : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_5_general_fourth ha1 hb hb1 hc1 h6 h61 he1]
  have hL : b * ofNat K 6 * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb h6) ha1) hc1) he1
  have hR : ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hb) ha1) hc1) he1
  rw [div_eq_div_iff hL hR]
  have h12 : ofNat K 4 * ofNat K 3 = ofNat K 2 * ofNat K 6 := by
    rw [← ofNat_mul, ← ofNat_mul]
  calc ofNat K 4 * (ofNat K 3 * b * (a - 1) * (c - 1) * (e - 1))
      = (ofNat K 4 * ofNat K 3) * (b * (a - 1) * (c - 1) * (e - 1)) := by ac_rfl
    _ = (ofNat K 2 * ofNat K 6) * (b * (a - 1) * (c - 1) * (e - 1)) := by rw [h12]
    _ = ofNat K 2 * (b * ofNat K 6 * (a - 1) * (c - 1) * (e - 1)) := by ac_rfl

/-- v1.28.0 Theorem eq. (2), 6-factor Choi norm: `4 / (3 b f (a - 1)(c - 1)(e - 1))`. -/
theorem choi_norm_6_dim6_fourth {a b c e f : K}
    (ha1 : a - 1 ≠ 0) (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hc1 : c - 1 ≠ 0)
    (he1 : e - 1 ≠ 0) (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) :
    ofNat K 64 / ((a - 1) * (b - 1) * (c - 1) * (ofNat K 6 - 1) * (e - 1) * (f - 1)) *
      hSep6 b (ofNat K 6) f =
    ofNat K 4 / (ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1)) := by
  have h6 : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h61 : ofNat K 6 - 1 ≠ 0 := by
    have h : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
    rw [h]; exact ofNat_ne_zero (by omega)
  rw [choi_norm_6_general_fourth ha1 hb hb1 hc1 h6 h61 he1 hf hf1]
  have hL : b * ofNat K 6 * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb h6) hf) ha1) hc1) he1
  have hR : ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hb) hf) ha1) hc1) he1
  rw [div_eq_div_iff hL hR]
  have h24 : ofNat K 8 * ofNat K 3 = ofNat K 4 * ofNat K 6 := by
    rw [← ofNat_mul, ← ofNat_mul]
  calc ofNat K 8 * (ofNat K 3 * b * f * (a - 1) * (c - 1) * (e - 1))
      = (ofNat K 8 * ofNat K 3) * (b * f * (a - 1) * (c - 1) * (e - 1)) := by ac_rfl
    _ = (ofNat K 4 * ofNat K 6) * (b * f * (a - 1) * (c - 1) * (e - 1)) := by rw [h24]
    _ = ofNat K 4 * (b * ofNat K 6 * f * (a - 1) * (c - 1) * (e - 1)) := by ac_rfl

-- ============================================================================
-- Section 2: General-d Polynomial Pencil Rescaling & eq. (3) for d = 4, 5, 6
-- ============================================================================

/-- General fourth-site local weight `C_3(p) = C_4(p) = d^{#cyc(p) - 1}`. -/
def siteWeightD (d : K) (p : S3) : K :=
  powK d (S3.cyc p - 1)

/-- At the identity permutation `S3.e`, `C_3(e) = d^2`. -/
theorem siteWeightD_e (d : K) : siteWeightD d S3.e = d * d := by
  unfold siteWeightD
  simp only [S3.cyc, show 3 - 1 = 2 from rfl, powK, mul_one]

/-- General polynomial pencil rescaling identity for arbitrary fourth-site dimension `d`:
    with `t = 2 b / (b - 1)`,
    `8(d - 1) P - d t Q = (32 d t) * (h_sep(b, d) * P - (1 / 32) * Q)`. -/
theorem pencil_rescaling_general {b d P Q : K}
    (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) (hd : d ≠ 0) :
    let t : K := ofNat K 2 * b / (b - 1)
    ofNat K 8 * (d - 1) * P - d * t * Q =
      ofNat K 32 * d * t * (hSep5 b d * P - (1 / ofNat K 32) * Q) := by
  intro t
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  have h8bd : ofNat K 8 * b * d ≠ 0 := mul_ne_zero (mul_ne_zero h8 hb) hd
  rw [mul_sub (ofNat K 32 * d * t)]
  congr 1
  · rw [hSep5_general_fourth hb hd]
    have hc1 : ofNat K 32 * d * t * ((b - 1) * (d - 1) / (ofNat K 8 * b * d)) =
        ofNat K 8 * (d - 1) := by
      simp only [t]
      rw [mul_div_assoc (ofNat K 32 * d) (ofNat K 2 * b) (b - 1),
          div_mul_div _ _ _ _ hb1 h8bd]
      rw [← div_one (ofNat K 8 * (d - 1)),
          div_eq_div_iff (mul_ne_zero hb1 h8bd) (ne_of_gt zero_lt_one), mul_one]
      have h64 : ofNat K 32 * ofNat K 2 = ofNat K 8 * ofNat K 8 := by
        rw [← ofNat_mul, ← ofNat_mul]
      calc ofNat K 32 * d * (ofNat K 2 * b) * ((b - 1) * (d - 1))
          = (ofNat K 32 * ofNat K 2) * (d * b * (b - 1) * (d - 1)) := by ac_rfl
        _ = (ofNat K 8 * ofNat K 8) * (d * b * (b - 1) * (d - 1)) := by rw [h64]
        _ = ofNat K 8 * (d - 1) * ((b - 1) * (ofNat K 8 * b * d)) := by ac_rfl
    rw [← mul_assoc, hc1]
  · have hc2 : ofNat K 32 * d * t * (1 / ofNat K 32) = d * t := by
      calc ofNat K 32 * d * t * (1 / ofNat K 32)
          = (d * t) * (ofNat K 32 * (1 / ofNat K 32)) := by ac_rfl
        _ = d * t := by rw [mul_div_assoc (ofNat K 32) 1 (ofNat K 32), mul_one, div_self h32, mul_one]
    rw [← mul_assoc, hc2]

/-- v1.25.0 eq. (3) (`d = 4`): `24 P - 4 t Q = 128 t * (h_sep(b,4) P - (1/32) Q)`. -/
theorem pencil_rescaling_d4 {b P Q : K} (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) :
    let t : K := ofNat K 2 * b / (b - 1)
    ofNat K 24 * P - ofNat K 4 * t * Q =
      ofNat K 128 * t * (hSep5 b (ofNat K 4) * P - (1 / ofNat K 32) * Q) := by
  intro t
  have hgen := pencil_rescaling_general (P := P) (Q := Q) hb hb1 (ofNat_ne_zero (n := 4) (by omega))
  dsimp only at hgen
  have h41 : ofNat K 4 - 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h24 : ofNat K 8 * ofNat K 3 = ofNat K 24 := by rw [← ofNat_mul]
  have h128 : ofNat K 32 * ofNat K 4 = ofNat K 128 := by rw [← ofNat_mul]
  rw [h41, h24, h128] at hgen
  exact hgen

/-- v1.27.0 eq. (3) (`d = 5`): `32 P - 5 t Q = 160 t * (h_sep(b,5) P - (1/32) Q)`. -/
theorem pencil_rescaling_d5 {b P Q : K} (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) :
    let t : K := ofNat K 2 * b / (b - 1)
    ofNat K 32 * P - ofNat K 5 * t * Q =
      ofNat K 160 * t * (hSep5 b (ofNat K 5) * P - (1 / ofNat K 32) * Q) := by
  intro t
  have hgen := pencil_rescaling_general (P := P) (Q := Q) hb hb1 (ofNat_ne_zero (n := 5) (by omega))
  dsimp only at hgen
  have h51 : ofNat K 5 - 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h32 : ofNat K 8 * ofNat K 4 = ofNat K 32 := by rw [← ofNat_mul]
  have h160 : ofNat K 32 * ofNat K 5 = ofNat K 160 := by rw [← ofNat_mul]
  rw [h51, h32, h160] at hgen
  exact hgen

/-- v1.28.0 eq. (3) (`d = 6`): `40 P - 6 t Q = 192 t * (h_sep(b,6) P - (1/32) Q)`. -/
theorem pencil_rescaling_d6 {b P Q : K} (hb : b ≠ 0) (hb1 : b - 1 ≠ 0) :
    let t : K := ofNat K 2 * b / (b - 1)
    ofNat K 40 * P - ofNat K 6 * t * Q =
      ofNat K 192 * t * (hSep5 b (ofNat K 6) * P - (1 / ofNat K 32) * Q) := by
  intro t
  have hgen := pencil_rescaling_general (P := P) (Q := Q) hb hb1 (ofNat_ne_zero (n := 6) (by omega))
  dsimp only at hgen
  have h61 : ofNat K 6 - 1 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_sub (by omega)]
  have h40 : ofNat K 8 * ofNat K 5 = ofNat K 40 := by rw [← ofNat_mul]
  have h192 : ofNat K 32 * ofNat K 6 = ofNat K 192 := by rw [← ofNat_mul]
  rw [h61, h40, h192] at hgen
  exact hgen

-- ============================================================================
-- Section 3: Strict Contraction Margin & 4-Row Annihilator Elimination
-- ============================================================================

/-- Strict preconditioned `ℓ_∞` contraction margin (used in v1.26–v1.28 rigidity):
    if `‖I - J M‖_∞ ≤ α < 1` and `‖J (M vStar - b)‖_∞ < η (1 - α)`, then every
    exact solution `M v = b` stays strictly within `η` of `vStar`, leaving a uniform
    strict positive slack `δ > 0` across all coordinates. -/
theorem strict_linf_contraction_margin {n : Nat}
    (J M : Fin (n + 1) → Fin (n + 1) → K) (v vStar b : Fin (n + 1) → K)
    (alpha eta : K)
    (halpha_lt : alpha < 1)
    (hMv : ∀ i, matVec M v i = b i)
    (hC : ∀ i, fsum (n + 1) (fun j => absK (matId (n + 1) i j - matMul J M i j)) ≤ alpha)
    (hRes : ∀ i, absK (matVec J (fun k => matVec M vStar k - b k) i) < eta * (1 - alpha)) :
    ∃ delta : K, (0 : K) < delta ∧ ∀ i, absK (v i - vStar i) + delta ≤ eta := by
  let d : Fin (n + 1) → K := fun i => v i - vStar i
  rcases exists_fin_max n (fun i => absK (d i)) with ⟨i0, hi0⟩
  have h1ma_pos : (0 : K) < 1 - alpha := sub_pos.mpr halpha_lt
  have hJM_assoc : ∀ i, matVec (matMul J M) d i = matVec J (fun k => matVec M d k) i := by
    intro i
    unfold matVec matMul
    have h1 : fsum (n + 1) (fun j => fsum (n + 1) (fun k => J i k * M k j) * d j) =
        fsum (n + 1) (fun j => fsum (n + 1) (fun k => J i k * (M k j * d j))) := by
      apply fsum_congr; intro j
      rw [← fsum_mul_right]
      apply fsum_congr; intro k; rw [mul_assoc]
    rw [h1, fsum_swap]
    apply fsum_congr; intro k
    rw [← fsum_mul_left]
  have hMd : ∀ k, matVec M d k = -(matVec M vStar k - b k) := by
    intro k
    unfold matVec
    have hsub : fsum (n + 1) (fun j => M k j * (v j - vStar j)) =
        fsum (n + 1) (fun j => M k j * v j) - fsum (n + 1) (fun j => M k j * vStar j) := by
      rw [← fsum_sub]
      apply fsum_congr; intro j; exact mul_sub _ _ _
    change fsum (n + 1) (fun j => M k j * (v j - vStar j)) = _
    rw [hsub]
    have hkv : fsum (n + 1) (fun j => M k j * v j) = b k := hMv k
    rw [hkv, neg_sub']
  have hdecomp : d i0 =
      fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j) -
      matVec J (fun k => matVec M vStar k - b k) i0 := by
    have hId : fsum (n + 1) (fun j => matId (n + 1) i0 j * d j) = d i0 := by
      have hcongr : fsum (n + 1) (fun j => matId (n + 1) i0 j * d j) =
          fsum (n + 1) (fun j => if i0 = j then d i0 else (0 : K)) := by
        apply fsum_congr; intro j
        unfold matId
        by_cases hij : i0 = j
        · rw [if_pos hij, if_pos hij, hij, one_mul']
        · rw [if_neg hij, if_neg hij, zero_mul]
      rw [hcongr, fsum_ite_eq]
    have hsplit : fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j) =
        fsum (n + 1) (fun j => matId (n + 1) i0 j * d j) -
        matVec (matMul J M) d i0 := by
      unfold matVec
      rw [← fsum_sub]
      apply fsum_congr; intro j; exact sub_mul _ _ _
    rw [hsplit, hId, hJM_assoc]
    have hJneg : matVec J (fun k => matVec M d k) i0 =
        -matVec J (fun k => matVec M vStar k - b k) i0 := by
      change fsum (n + 1) (fun k => J i0 k * matVec M d k) =
          -fsum (n + 1) (fun k => J i0 k * (matVec M vStar k - b k))
      have hcongr : fsum (n + 1) (fun k => J i0 k * matVec M d k) =
          fsum (n + 1) (fun k => -(J i0 k * (matVec M vStar k - b k))) := by
        apply fsum_congr; intro k; rw [hMd k, mul_neg]
      rw [hcongr, fsum_neg']
    rw [hJneg]
    simp only [sub_eq_add_neg, neg_neg]
    rw [add_assoc, add_neg_cancel', add_zero]
  have habs_le : absK (d i0) ≤
      alpha * absK (d i0) + absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
    have h1 : absK (d i0) ≤
        absK (fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j)) +
        absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
      calc absK (d i0)
          = absK (fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j) +
                  -(matVec J (fun k => matVec M vStar k - b k) i0)) := by
              rw [hdecomp, sub_eq_add_neg]
        _ ≤ absK (fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j)) +
            absK (-(matVec J (fun k => matVec M vStar k - b k) i0)) := absK_add_le _ _
        _ = absK (fsum (n + 1) (fun j => (matId (n + 1) i0 j - matMul J M i0 j) * d j)) +
            absK (matVec J (fun k => matVec M vStar k - b k) i0) := by rw [absK_neg]
    refine le_trans h1 (add_le_add ?_ (le_refl _))
    refine le_trans (absK_fsum_le _) ?_
    have hbound : fsum (n + 1) (fun j => absK ((matId (n + 1) i0 j - matMul J M i0 j) * d j)) ≤
        fsum (n + 1) (fun j => absK (matId (n + 1) i0 j - matMul J M i0 j) * absK (d i0)) := by
      apply fsum_le_fsum; intro j
      rw [absK_mul]
      exact mul_le_mul_of_nonneg_left (hi0 j) (absK_nonneg _)
    refine le_trans hbound ?_
    rw [fsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hC i0) (absK_nonneg _)
  have hstrict : (1 - alpha) * absK (d i0) < eta * (1 - alpha) := by
    have h1 : (1 - alpha) * absK (d i0) ≤
        absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
      have hsub : absK (d i0) - alpha * absK (d i0) ≤
          absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
        have hstep := add_le_add habs_le (le_refl (-(alpha * absK (d i0))))
        rw [← sub_eq_add_neg] at hstep
        have hR : alpha * absK (d i0) +
            absK (matVec J (fun k => matVec M vStar k - b k) i0) +
            -(alpha * absK (d i0)) =
            absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
          calc alpha * absK (d i0) +
                absK (matVec J (fun k => matVec M vStar k - b k) i0) +
                -(alpha * absK (d i0))
              = absK (matVec J (fun k => matVec M vStar k - b k) i0) +
                (alpha * absK (d i0) + -(alpha * absK (d i0))) := by ac_rfl
            _ = absK (matVec J (fun k => matVec M vStar k - b k) i0) := by
                rw [add_neg_cancel', add_zero]
        rw [hR] at hstep; exact hstep
      rw [sub_mul, one_mul']; exact hsub
    exact lt_of_le_of_lt h1 (hRes i0)
  have hlt : absK (d i0) < eta := by
    by_cases h : absK (d i0) < eta
    · exact h
    · exfalso
      have hle : eta ≤ absK (d i0) := by
        by_cases h1 : eta ≤ absK (d i0)
        · exact h1
        · exact False.elim (h (lt_of_not_le h1))
      have hm : eta * (1 - alpha) ≤ absK (d i0) * (1 - alpha) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt h1ma_pos)
      rw [mul_comm (absK (d i0)) (1 - alpha)] at hm
      exact lt_irrefl _ (lt_of_lt_of_le hstrict hm)
  refine ⟨eta - absK (d i0), sub_pos.mpr hlt, fun i => ?_⟩
  have hstep := add_le_add (hi0 i) (le_refl (eta - absK (d i0)))
  have hR : absK (d i0) + (eta - absK (d i0)) = eta := by
    rw [sub_eq_add_neg]
    calc absK (d i0) + (eta + -(absK (d i0)))
        = eta + (absK (d i0) + -(absK (d i0))) := by ac_rfl
      _ = eta := by rw [add_neg_cancel', add_zero]
  rw [hR] at hstep
  exact hstep

/-- Split a finite sum over `Fin (n + k)` into its `Fin n` prefix and `Fin k` suffix. -/
theorem fsum_add_split (n k : Nat) (f : Fin (n + k) → K) :
    fsum (n + k) f =
    fsum n (fun i => f (Fin.castAdd k i)) + fsum k (fun j => f (Fin.natAdd n j)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, fsum, add_zero]
    apply fsum_congr; intro i
    congr 1
  | succ k ih =>
    have hstep : fsum (n + (k + 1)) f =
        fsum (n + k) (fun idx => f idx.castSucc) + f (Fin.last (n + k)) := rfl
    rw [hstep, ih (fun idx => f idx.castSucc)]
    have hlast : fsum (k + 1) (fun j => f (Fin.natAdd n j)) =
        fsum k (fun j => f (Fin.natAdd n j.castSucc)) + f (Fin.natAdd n (Fin.last k)) := rfl
    rw [hlast]
    have h1 : fsum n (fun i => f (Fin.castAdd k i).castSucc) =
        fsum n (fun i => f (Fin.castAdd (k + 1) i)) := by
      apply fsum_congr; intro i
      congr 1
    have h2 : fsum k (fun j => f (Fin.natAdd n j).castSucc) =
        fsum k (fun j => f (Fin.natAdd n j.castSucc)) := by
      apply fsum_congr; intro j
      congr 1
    have h3 : f (Fin.last (n + k)) = f (Fin.natAdd n (Fin.last k)) := by
      congr 1
    rw [h1, h2, h3, add_assoc]

/-- Complementary `k × k` minor elimination (used for `n = 454, k = 4` in v1.24–v1.28):
    if a residual `R` vanishes on the `n` corrected coordinates, annihilates `k` benchmark
    rows `B`, and the complementary `k × k` minor of `B` on the remaining `k` coordinates
    is injective, then `R` vanishes identically on all `n + k` coordinates. -/
theorem four_row_annihilator_elimination {n k : Nat}
    (B : Fin k → Fin (n + k) → K) (R : Fin (n + k) → K)
    (hZeroPrefix : ∀ i : Fin n, R (Fin.castAdd k i) = 0)
    (hAnnih : ∀ j : Fin k, fsum (n + k) (fun idx => B j idx * R idx) = 0)
    (hMinorInj : ∀ u : Fin k → K,
      (∀ j : Fin k, fsum k (fun l => B j (Fin.natAdd n l) * u l) = 0) →
      ∀ l : Fin k, u l = 0) :
    ∀ idx : Fin (n + k), R idx = 0 := by
  have hSuffix : ∀ l : Fin k, R (Fin.natAdd n l) = 0 := by
    apply hMinorInj (fun l => R (Fin.natAdd n l))
    intro j
    have hsplit := fsum_add_split n k (fun idx => B j idx * R idx)
    have hpref : fsum n (fun i => B j (Fin.castAdd k i) * R (Fin.castAdd k i)) = 0 := by
      have hcongr : fsum n (fun i => B j (Fin.castAdd k i) * R (Fin.castAdd k i)) =
          fsum n (fun _ => (0 : K)) := by
        apply fsum_congr; intro i; rw [hZeroPrefix i, mul_zero]
      rw [hcongr, fsum_zero]
    rw [hpref, zero_add'] at hsplit
    rw [← hsplit]
    exact hAnnih j
  intro idx
  by_cases hlt : idx.val < n
  · have heq : idx = Fin.castAdd k ⟨idx.val, hlt⟩ := Fin.ext (by simp [Fin.castAdd])
    rw [heq]; exact hZeroPrefix ⟨idx.val, hlt⟩
  · have hge : n ≤ idx.val := Nat.le_of_not_lt hlt
    have hsub : idx.val - n < k := by omega
    have heq : idx = Fin.natAdd n ⟨idx.val - n, hsub⟩ :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [heq]; exact hSuffix ⟨idx.val - n, hsub⟩

-- ============================================================================
-- Section 4: Exact Integer Coverage & Tail Subdivisions (d = 4, 5, 6)
-- ============================================================================

/-- v1.25.0 (`d = 4`): complete coverage `{4} ∪ [5, 19] ∪ [20, 512] ∪ [513, ∞)`. -/
theorem ququart_fourth_integer_coverage (b : Nat) (hb : 4 ≤ b) :
    b = 4 ∨ (5 ≤ b ∧ b ≤ 19) ∨ (20 ≤ b ∧ b ≤ 512) ∨ 513 ≤ b := by
  omega

/-- v1.25.0 (`d = 4`): tail interval `0 < y ≤ 1/256` split into two halves at `y = 1/512`. -/
theorem ququart_tail_half_split {y : K}
    (hy_pos : (0 : K) < y) (hy_le : y ≤ 1 / ofNat K 256) :
    ((0 : K) < y ∧ y ≤ 1 / ofNat K 512) ∨
    (1 / ofNat K 512 ≤ y ∧ y ≤ 1 / ofNat K 256) := by
  by_cases h : y ≤ 1 / ofNat K 512
  · exact Or.inl ⟨hy_pos, h⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_le h), hy_le⟩

/-- v1.27.0 (`d = 5`): complete coverage `{5} ∪ ([6,19] ∪ [23,27]) ∪ ([20,22] ∪ [28,512]) ∪ [513,∞)`. -/
theorem dim5_fourth_integer_coverage (b : Nat) (hb : 5 ≤ b) :
    b = 5 ∨
    ((6 ≤ b ∧ b ≤ 19) ∨ (23 ≤ b ∧ b ≤ 27)) ∨
    ((20 ≤ b ∧ b ≤ 22) ∨ (28 ≤ b ∧ b ≤ 512)) ∨
    513 ≤ b := by
  omega

/-- v1.28.0 (`d = 6`): complete coverage `{6} ∪ ([7,19] ∪ {24}) ∪ ([20,23] ∪ [25,512]) ∪ [513,∞)`. -/
theorem dim6_fourth_integer_coverage (b : Nat) (hb : 6 ≤ b) :
    b = 6 ∨
    ((7 ≤ b ∧ b ≤ 19) ∨ b = 24) ∨
    ((20 ≤ b ∧ b ≤ 23) ∨ (25 ≤ b ∧ b ≤ 512)) ∨
    513 ≤ b := by
  omega

/-- v1.28.0 (`d = 6`): tail interval `[0, 1/256]` partitioned at `1/1024` and `1/512`
    into three segments `[0, 1/1024] ∪ [1/1024, 1/512] ∪ [1/512, 1/256]`. -/
theorem dim6_tail_three_segments {y : K}
    (hy0 : (0 : K) ≤ y) (hy_le : y ≤ 1 / ofNat K 256) :
    ((0 : K) ≤ y ∧ y ≤ 1 / ofNat K 1024) ∨
    (1 / ofNat K 1024 ≤ y ∧ y ≤ 1 / ofNat K 512) ∨
    (1 / ofNat K 512 ≤ y ∧ y ≤ 1 / ofNat K 256) := by
  by_cases h1 : y ≤ 1 / ofNat K 1024
  · exact Or.inl ⟨hy0, h1⟩
  · by_cases h2 : y ≤ 1 / ofNat K 512
    · exact Or.inr (Or.inl ⟨le_of_lt (lt_of_not_le h1), h2⟩)
    · exact Or.inr (Or.inr ⟨le_of_lt (lt_of_not_le h2), hy_le⟩)

-- ============================================================================
-- Section 5: Exact PPT-vs-Separable Separation Along (∞, b, b, 4, 4) (v1.25.0)
-- ============================================================================

/-- Closed-form PPT-to-separable ratio along `(∞, b, b, 4, 4)`:
    `128 b^3 / (3 (13 b^3 + 23 b^2 - 36))`. -/
def pptOverSepQuquart (b : K) : K :=
  ofNat K 128 * (b * b * b) /
    (ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36))

/-- Denominator positivity `13 b^3 + 23 b^2 - 36 > 0` for all `b ≥ 4`. -/
theorem pptOverSepQuquart_den_pos {b : K} (hb4 : ofNat K 4 ≤ b) :
    (0 : K) < ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36 := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hb_pos : (0 : K) < b := lt_of_lt_of_le h4pos hb4
  have hb2 : ofNat K 16 ≤ b * b := by
    have h := mul_le_mul_of_nonneg_left hb4 (le_of_lt h4pos)
    have h2 := mul_le_mul_of_nonneg_right hb4 (le_of_lt hb_pos)
    have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
    rw [h16] at h
    exact le_trans h h2
  have hb3_pos : (0 : K) < ofNat K 13 * (b * b * b) :=
    mul_pos (ofNat_pos (by omega)) (mul_pos (mul_pos hb_pos hb_pos) hb_pos)
  have h23 : ofNat K 36 ≤ ofNat K 23 * (b * b) := by
    have h := mul_le_mul_of_nonneg_left hb2 (le_of_lt (ofNat_pos (n := 23) (by omega)))
    have h368 : ofNat K 23 * ofNat K 16 = ofNat K 368 := by rw [← ofNat_mul]
    rw [h368] at h
    have h36_le : ofNat K 36 ≤ ofNat K 368 := by
      have hdiff : ofNat K 368 = ofNat K 36 + ofNat K 332 := by rw [← ofNat_add]
      rw [hdiff]
      have h0 := add_le_add (le_refl (ofNat K 36)) (le_of_lt (ofNat_pos (n := 332) (by omega)))
      rwa [add_zero] at h0
    exact le_trans h36_le h
  have h23_sub : (0 : K) ≤ ofNat K 23 * (b * b) - ofNat K 36 := sub_nonneg.mpr h23
  have heq : ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36 =
      ofNat K 13 * (b * b * b) + (ofNat K 23 * (b * b) - ofNat K 36) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  rw [heq]
  exact add_pos_of_pos_of_nonneg hb3_pos h23_sub

/-- v1.25.0 exact PPT-to-separable ratio formula along `(∞, b, b, 4, 4)`:
    `(4 b^2 / (13 b^2 + 36 b + 36)) / h_sep(b, 4) = 128 b^3 / (3 (13 b^3 + 23 b^2 - 36))`. -/
theorem ppt_over_sep_ququart_formula {b : K} (hb4 : ofNat K 4 ≤ b) :
    (ofNat K 4 * (b * b) / (ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36)) /
      hSep5 b (ofNat K 4) = pptOverSepQuquart b := by
  have hb_pos : (0 : K) < b := lt_of_lt_of_le (ofNat_pos (by omega)) hb4
  have hb : b ≠ 0 := ne_of_gt hb_pos
  have hb1_pos : (0 : K) < b - 1 := by
    have h14 : (1 : K) < ofNat K 4 := by
      have h : ofNat K 4 = 1 + ofNat K 3 := by rw [← ofNat_one, ← ofNat_add]
      rw [h]
      have h0 := add_lt_add_left (1 : K) (ofNat_pos (n := 3) (by omega))
      rwa [add_zero] at h0
    exact sub_pos.mpr (lt_of_lt_of_le h14 hb4)
  have hb1 : b - 1 ≠ 0 := ne_of_gt hb1_pos
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  have hpoly_pos : (0 : K) < ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36 :=
    add_pos_of_pos
      (add_pos_of_pos (mul_pos (ofNat_pos (by omega)) (mul_pos hb_pos hb_pos))
                      (mul_pos (ofNat_pos (by omega)) hb_pos))
      (ofNat_pos (by omega))
  have hpoly_ne : ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36 ≠ 0 := ne_of_gt hpoly_pos
  have hden_ne : ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36) ≠ 0 :=
    mul_ne_zero h3 (ne_of_gt (pptOverSepQuquart_den_pos hb4))
  rw [hSep5_ququart_fourth hb]
  unfold pptOverSepQuquart
  have hnum_ne : ofNat K 3 * (b - 1) ≠ 0 := mul_ne_zero h3 hb1
  have h32b : ofNat K 32 * b ≠ 0 := mul_ne_zero h32 hb
  have hdiv : (ofNat K 4 * (b * b) / (ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36)) /
      (ofNat K 3 * (b - 1) / (ofNat K 32 * b)) =
      (ofNat K 4 * (b * b) * (ofNat K 32 * b)) /
        ((ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36) * (ofNat K 3 * (b - 1))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv (ofNat K 4 * (b * b)),
        div_eq_mul_inv (ofNat K 3 * (b - 1)),
        div_eq_mul_inv (ofNat K 4 * (b * b) * (ofNat K 32 * b))]
    have hinv_inv : inv (inv (ofNat K 32 * b)) = ofNat K 32 * b := by
      have h1 : inv (ofNat K 32 * b) * (ofNat K 32 * b) = 1 := inv_mul_cancel h32b
      have h2 := congrArg (fun u => inv (inv (ofNat K 32 * b)) * u) h1
      have hinv_ne : inv (ofNat K 32 * b) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at h1; exact ne_of_lt zero_lt_one h1
      rw [← mul_assoc, inv_mul_cancel hinv_ne, one_mul', mul_one] at h2
      exact h2.symm
    have hinv_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → inv (x * y) = inv x * inv y := by
      intro x y hx hy
      have hp : (x * y) * (inv x * inv y) = 1 := by
        calc (x * y) * (inv x * inv y) = (x * inv x) * (y * inv y) := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel' hx, mul_inv_cancel' hy, mul_one]
      have h2 := congrArg (fun u => inv (x * y) * u) hp
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero hx hy), one_mul', mul_one] at h2
      exact h2.symm
    have hinv_ne : inv (ofNat K 32 * b) ≠ 0 := by
      intro hz
      have h1 : inv (ofNat K 32 * b) * (ofNat K 32 * b) = 1 := inv_mul_cancel h32b
      rw [hz, zero_mul] at h1; exact ne_of_lt zero_lt_one h1
    rw [hinv_mul hnum_ne hinv_ne, hinv_inv, hinv_mul hpoly_ne hnum_ne]
    ac_rfl
  rw [hdiv, div_eq_div_iff (mul_ne_zero hpoly_ne hnum_ne) hden_ne]
  have h128 : ofNat K 4 * ofNat K 32 = ofNat K 128 := by rw [← ofNat_mul]
  have h36eq : ofNat K 36 = ofNat K 13 + ofNat K 23 := by rw [← ofNat_add]
  have hfac : (ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36) * (b - 1) =
      ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36 := by
    rw [mul_sub, mul_one, right_distrib, right_distrib]
    have h1 : ofNat K 13 * (b * b) * b = ofNat K 13 * (b * b * b) := by ac_rfl
    have h2 : ofNat K 36 * b * b = ofNat K 13 * (b * b) + ofNat K 23 * (b * b) := by
      rw [h36eq, right_distrib, right_distrib, mul_assoc, mul_assoc]
    rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
    calc ofNat K 13 * (b * b * b) + (ofNat K 13 * (b * b) + ofNat K 23 * (b * b)) +
          ofNat K 36 * b + (-(ofNat K 13 * (b * b)) + -(ofNat K 36 * b) + -(ofNat K 36))
        = (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) + -(ofNat K 36)) +
          ((ofNat K 13 * (b * b) + -(ofNat K 13 * (b * b))) +
           (ofNat K 36 * b + -(ofNat K 36 * b))) := by ac_rfl
      _ = ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) + -(ofNat K 36) := by
          rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  calc ofNat K 4 * (b * b) * (ofNat K 32 * b) *
        (ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36))
      = (ofNat K 4 * ofNat K 32) * (b * b * b) *
        (ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36)) := by ac_rfl
    _ = ofNat K 128 * (b * b * b) *
        (ofNat K 3 * ((ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36) * (b - 1))) := by
          rw [h128, hfac]
    _ = ofNat K 128 * (b * b * b) *
        ((ofNat K 13 * (b * b) + ofNat K 36 * b + ofNat K 36) * (ofNat K 3 * (b - 1))) := by ac_rfl

/-- v1.25.0 strict upper bound: `pptOverSepQuquart b < 128 / 39` for all `b ≥ 4`. -/
theorem ppt_over_sep_ququart_lt_limit {b : K} (hb4 : ofNat K 4 ≤ b) :
    pptOverSepQuquart b < ofNat K 128 / ofNat K 39 := by
  unfold pptOverSepQuquart
  have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h39 : (0 : K) < ofNat K 39 := ofNat_pos (by omega)
  have hden_pos : (0 : K) < ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36) :=
    mul_pos h3 (pptOverSepQuquart_den_pos hb4)
  rw [div_lt_div_iff' hden_pos h39]
  have h39eq : ofNat K 39 = ofNat K 3 * ofNat K 13 := by rw [← ofNat_mul]
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hb_pos : (0 : K) < b := lt_of_lt_of_le h4pos hb4
  have hb2 : ofNat K 16 ≤ b * b := by
    have h := mul_le_mul_of_nonneg_left hb4 (le_of_lt h4pos)
    have h2 := mul_le_mul_of_nonneg_right hb4 (le_of_lt hb_pos)
    have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
    rw [h16] at h
    exact le_trans h h2
  have hgap : (0 : K) < ofNat K 23 * (b * b) - ofNat K 36 := by
    have h := mul_le_mul_of_nonneg_left hb2 (le_of_lt (ofNat_pos (n := 23) (by omega)))
    have h368 : ofNat K 23 * ofNat K 16 = ofNat K 368 := by rw [← ofNat_mul]
    rw [h368] at h
    have h36_lt : ofNat K 36 < ofNat K 368 := by
      have hdiff : ofNat K 368 = ofNat K 36 + ofNat K 332 := by rw [← ofNat_add]
      rw [hdiff]
      have h0 := add_lt_add_left (ofNat K 36) (ofNat_pos (n := 332) (by omega))
      rwa [add_zero] at h0
    exact sub_pos.mpr (lt_of_lt_of_le h36_lt h)
  have hdiff :
      ofNat K 128 * (ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36)) -
      ofNat K 128 * (b * b * b) * ofNat K 39 =
      ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) := by
    rw [h39eq]
    have hA : ofNat K 128 * (ofNat K 3 * (ofNat K 13 * (b * b * b) + ofNat K 23 * (b * b) - ofNat K 36)) =
        ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)) +
        ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) := by
      rw [← mul_assoc, sub_eq_add_neg, add_assoc, left_distrib, ← sub_eq_add_neg]
    have hB : ofNat K 128 * (b * b * b) * (ofNat K 3 * ofNat K 13) =
        ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)) := by ac_rfl
    rw [hA, hB, sub_eq_add_neg]
    calc ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)) +
          ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) +
          -(ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)))
        = ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) +
          (ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)) +
           -(ofNat K 128 * ofNat K 3 * (ofNat K 13 * (b * b * b)))) := by ac_rfl
      _ = ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) := by
          rw [add_neg_cancel', add_zero]
  have hpos : (0 : K) < ofNat K 128 * ofNat K 3 * (ofNat K 23 * (b * b) - ofNat K 36) :=
    mul_pos (mul_pos (ofNat_pos (by omega)) h3) hgap
  rw [← hdiff] at hpos
  exact sub_pos.mp hpos

/-- v1.25.0 strict monotonicity: `pptOverSepQuquart b` is strictly increasing for `b ≥ 4`
    (reflecting the positive derivative factor `23 b^2 - 108 > 0`). -/
theorem ppt_over_sep_ququart_strict_mono {b1 b2 : K}
    (hb1 : ofNat K 4 ≤ b1) (hlt : b1 < b2) :
    pptOverSepQuquart b1 < pptOverSepQuquart b2 := by
  unfold pptOverSepQuquart
  have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have hb2 : ofNat K 4 ≤ b2 := le_trans hb1 (le_of_lt hlt)
  have hd1 : (0 : K) < ofNat K 3 * (ofNat K 13 * (b1 * b1 * b1) + ofNat K 23 * (b1 * b1) - ofNat K 36) :=
    mul_pos h3 (pptOverSepQuquart_den_pos hb1)
  have hd2 : (0 : K) < ofNat K 3 * (ofNat K 13 * (b2 * b2 * b2) + ofNat K 23 * (b2 * b2) - ofNat K 36) :=
    mul_pos h3 (pptOverSepQuquart_den_pos hb2)
  rw [div_lt_div_iff' hd1 hd2]
  have hcube_diff : (b2 - b1) * (b2 * b2 + b1 * b2 + b1 * b1) = b2 * b2 * b2 - b1 * b1 * b1 := by
    rw [sub_mul, left_distrib, left_distrib, left_distrib, left_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
    have e1 : b2 * (b1 * b2) = b1 * (b2 * b2) := by ac_rfl
    have e2 : b2 * (b1 * b1) = b1 * (b1 * b2) := by ac_rfl
    have e3 : b2 * (b2 * b2) = b2 * b2 * b2 := by ac_rfl
    have e4 : b1 * (b1 * b1) = b1 * b1 * b1 := by ac_rfl
    rw [e1, e2, e3, e4]
    calc b2 * b2 * b2 + b1 * (b2 * b2) + b1 * (b1 * b2) +
          (-(b1 * (b2 * b2)) + -(b1 * (b1 * b2)) + -(b1 * b1 * b1))
        = (b2 * b2 * b2 + -(b1 * b1 * b1)) +
          ((b1 * (b2 * b2) + -(b1 * (b2 * b2))) +
           (b1 * (b1 * b2) + -(b1 * (b1 * b2)))) := by ac_rfl
      _ = b2 * b2 * b2 + -(b1 * b1 * b1) := by
          rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  have hcore_id :
      (b2 * b2 * b2) * (ofNat K 13 * (b1 * b1 * b1) + ofNat K 23 * (b1 * b1) - ofNat K 36) -
      (b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2) + ofNat K 23 * (b2 * b2) - ofNat K 36) =
      (b2 - b1) *
        (ofNat K 23 * (b1 * b1) * (b2 * b2) - ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1)) := by
    rw [mul_sub, left_distrib, mul_sub, left_distrib, mul_sub,
        show (b2 - b1) * (ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1)) =
             ofNat K 36 * ((b2 - b1) * (b2 * b2 + b1 * b2 + b1 * b1)) by ac_rfl,
        hcube_diff, mul_sub (ofNat K 36)]
    have h23_eq : (b2 - b1) * (ofNat K 23 * (b1 * b1) * (b2 * b2)) =
        (b2 * b2 * b2) * (ofNat K 23 * (b1 * b1)) - (b1 * b1 * b1) * (ofNat K 23 * (b2 * b2)) := by
      rw [sub_mul]
      congr 1 <;> ac_rfl
    have h13_eq : (b2 * b2 * b2) * (ofNat K 13 * (b1 * b1 * b1)) =
        (b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2)) := by ac_rfl
    have h36a : (b2 * b2 * b2) * ofNat K 36 = ofNat K 36 * (b2 * b2 * b2) := by ac_rfl
    have h36b : (b1 * b1 * b1) * ofNat K 36 = ofNat K 36 * (b1 * b1 * b1) := by ac_rfl
    rw [h23_eq, h13_eq, h36a, h36b]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc (b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2)) +
          (b2 * b2 * b2) * (ofNat K 23 * (b1 * b1)) + -(ofNat K 36 * (b2 * b2 * b2)) +
          (-((b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2))) +
           -((b1 * b1 * b1) * (ofNat K 23 * (b2 * b2))) + ofNat K 36 * (b1 * b1 * b1))
        = ((b2 * b2 * b2) * (ofNat K 23 * (b1 * b1)) +
           -((b1 * b1 * b1) * (ofNat K 23 * (b2 * b2))) +
           (-(ofNat K 36 * (b2 * b2 * b2)) + ofNat K 36 * (b1 * b1 * b1))) +
          ((b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2)) +
           -((b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2)))) := by ac_rfl
      _ = (b2 * b2 * b2) * (ofNat K 23 * (b1 * b1)) +
          -((b1 * b1 * b1) * (ofNat K 23 * (b2 * b2))) +
          (-(ofNat K 36 * (b2 * b2 * b2)) + ofNat K 36 * (b1 * b1 * b1)) := by
          rw [add_neg_cancel', add_zero]
  have hdiff_id :
      ofNat K 128 * (b2 * b2 * b2) *
        (ofNat K 3 * (ofNat K 13 * (b1 * b1 * b1) + ofNat K 23 * (b1 * b1) - ofNat K 36)) -
      ofNat K 128 * (b1 * b1 * b1) *
        (ofNat K 3 * (ofNat K 13 * (b2 * b2 * b2) + ofNat K 23 * (b2 * b2) - ofNat K 36)) =
      ofNat K 128 * ofNat K 3 * (b2 - b1) *
        (ofNat K 23 * (b1 * b1) * (b2 * b2) - ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1)) := by
    have hL1 : ofNat K 128 * (b2 * b2 * b2) *
        (ofNat K 3 * (ofNat K 13 * (b1 * b1 * b1) + ofNat K 23 * (b1 * b1) - ofNat K 36)) =
        (ofNat K 128 * ofNat K 3) *
          ((b2 * b2 * b2) * (ofNat K 13 * (b1 * b1 * b1) + ofNat K 23 * (b1 * b1) - ofNat K 36)) := by
      ac_rfl
    have hL2 : ofNat K 128 * (b1 * b1 * b1) *
        (ofNat K 3 * (ofNat K 13 * (b2 * b2 * b2) + ofNat K 23 * (b2 * b2) - ofNat K 36)) =
        (ofNat K 128 * ofNat K 3) *
          ((b1 * b1 * b1) * (ofNat K 13 * (b2 * b2 * b2) + ofNat K 23 * (b2 * b2) - ofNat K 36)) := by
      ac_rfl
    rw [hL1, hL2, ← mul_sub, hcore_id]; ac_rfl
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hb1_pos : (0 : K) < b1 := lt_of_lt_of_le h4pos hb1
  have hb2_pos : (0 : K) < b2 := lt_trans hb1_pos hlt
  have hb1_sq : ofNat K 16 ≤ b1 * b1 := by
    have h := mul_le_mul_of_nonneg_left hb1 (le_of_lt h4pos)
    have h2 := mul_le_mul_of_nonneg_right hb1 (le_of_lt hb1_pos)
    have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
    rw [h16] at h
    exact le_trans h h2
  have hle_b2_sq1 : b1 * b1 ≤ b2 * b2 :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hb1_pos))
             (mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hb2_pos))
  have hle_b2_sq2 : b1 * b2 ≤ b2 * b2 :=
    mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hb2_pos)
  have hsum_le : b2 * b2 + b1 * b2 + b1 * b1 ≤ ofNat K 3 * (b2 * b2) := by
    have h1 := add_le_add (add_le_add (le_refl (b2 * b2)) hle_b2_sq2) hle_b2_sq1
    have h3eq : b2 * b2 + b2 * b2 + b2 * b2 = ofNat K 3 * (b2 * b2) := by
      have h3def : ofNat K 3 = 1 + 1 + 1 := by
        rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
      rw [h3def, right_distrib, right_distrib, one_mul']
    rwa [h3eq] at h1
  have h36_le : ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1) ≤ ofNat K 108 * (b2 * b2) := by
    have h := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (ofNat_pos (n := 36) (by omega)))
    have h108 : ofNat K 36 * ofNat K 3 = ofNat K 108 := by rw [← ofNat_mul]
    have hrearr : ofNat K 36 * (ofNat K 3 * (b2 * b2)) = ofNat K 108 * (b2 * b2) := by
      rw [← mul_assoc, h108]
    rwa [hrearr] at h
  have h108_lt : ofNat K 108 < ofNat K 23 * (b1 * b1) := by
    have h := mul_le_mul_of_nonneg_left hb1_sq (le_of_lt (ofNat_pos (n := 23) (by omega)))
    have h368 : ofNat K 23 * ofNat K 16 = ofNat K 368 := by rw [← ofNat_mul]
    rw [h368] at h
    have hlt368 : ofNat K 108 < ofNat K 368 := by
      have hdiff : ofNat K 368 = ofNat K 108 + ofNat K 260 := by rw [← ofNat_add]
      rw [hdiff]
      have h0 := add_lt_add_left (ofNat K 108) (ofNat_pos (n := 260) (by omega))
      rwa [add_zero] at h0
    exact lt_of_lt_of_le hlt368 h
  have hfactor_pos :
      (0 : K) < ofNat K 23 * (b1 * b1) * (b2 * b2) - ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1) := by
    have h1 : ofNat K 108 * (b2 * b2) < ofNat K 23 * (b1 * b1) * (b2 * b2) :=
      mul_lt_mul_of_pos_right h108_lt (mul_pos hb2_pos hb2_pos)
    exact sub_pos.mpr (lt_of_le_of_lt h36_le h1)
  have hpos :
      (0 : K) < ofNat K 128 * ofNat K 3 * (b2 - b1) *
        (ofNat K 23 * (b1 * b1) * (b2 * b2) - ofNat K 36 * (b2 * b2 + b1 * b2 + b1 * b1)) :=
    mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) h3) (sub_pos.mpr hlt))
            hfactor_pos
  rw [← hdiff_id] at hpos
  exact sub_pos.mp hpos

end UniformFourthSlicesD456

end WHTensorNorm

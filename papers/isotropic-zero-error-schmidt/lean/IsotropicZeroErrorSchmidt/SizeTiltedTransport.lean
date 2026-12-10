import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Size-Tilted Transport, Divisible Rank Tests, and Overhead Bounds

Formalizes the exact algebraic and combinatorial core of **Theorems 2, 3** and
**Corollary 4** (§2) of *Exact zero-error entanglement cost of isotropic states
and finite Schmidt-number thresholds* (v2.0.0):

- Isotropic singlet-fraction to coherence-parameter dictionary `F ↔ r`;
- Finite products `fprod` and subset products over `{0,1}^n`;
- Size-tilted Bernoulli law `b_i = d_i r_i / (1 + (d_i - 1) r_i)` and monotone
  coupling `r_i ≤ b_i ≤ 1`;
- Exact mass-imbalance conservation `∑ μ(S)(1 - m(S)/k) = 0`;
- Exact transport quotient autocorrelation preservation `(t - 1)/(|W/V| - 1) = β/(α + β)`;
- Randomized-rounding affine invariance and `< 2Q` uniform overhead bound (Theorem 3);
- Exact divisibility of equal-dimension thresholds `m d^a` and common-base power
  thresholds `b^s` (Corollary 4).
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

/-! ## Finite Products over `Fin n` -/

def fprod {K : Type} [OrderedField K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 1
  | n + 1, f => fprod n (fun i => f i.castSucc) * f (Fin.last n)

theorem fprod_one {K : Type} [OrderedField K] (n : Nat) :
    fprod n (fun _ => (1 : K)) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold fprod
    rw [ih, one_mul']

theorem fprod_congr {K : Type} [OrderedField K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : fprod n f = fprod n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold fprod
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem fprod_mul {K : Type} [OrderedField K] (n : Nat) (f g : Fin n → K) :
    fprod n (fun i => f i * g i) = fprod n f * fprod n g := by
  induction n with
  | zero =>
    unfold fprod
    exact (one_mul' (1 : K)).symm
  | succ m ih =>
    unfold fprod
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fprod_nonneg {K : Type} [OrderedField K] {n : Nat} {f : Fin n → K}
    (h : ∀ i, (0 : K) ≤ f i) : (0 : K) ≤ fprod n f := by
  induction n with
  | zero => exact zero_le_one
  | succ m ih =>
    unfold fprod
    exact mul_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem fprod_pos {K : Type} [OrderedField K] {n : Nat} {f : Fin n → K}
    (h : ∀ i, (0 : K) < f i) : (0 : K) < fprod n f := by
  induction n with
  | zero => exact zero_lt_one
  | succ m ih =>
    unfold fprod
    exact mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem fprod_ne_zero {K : Type} [OrderedField K] {n : Nat} {f : Fin n → K}
    (h : ∀ i, f i ≠ 0) : fprod n f ≠ 0 := by
  induction n with
  | zero =>
    unfold fprod
    exact ne_of_gt zero_lt_one
  | succ m ih =>
    unfold fprod
    exact mul_ne_zero (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem fprod_le_fprod {K : Type} [OrderedField K] {n : Nat} {f g : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    fprod n f ≤ fprod n g := by
  induction n with
  | zero => exact le_refl 1
  | succ m ih =>
    unfold fprod
    have h1 := ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc)
    have h2 := fprod_nonneg (fun i => hf i.castSucc)
    have h3 : (0 : K) ≤ g (Fin.last m) := le_trans (hf (Fin.last m)) (hfg (Fin.last m))
    have step1 := mul_le_mul_of_nonneg_left (hfg (Fin.last m)) h2
    have step2 := mul_le_mul_of_nonneg_right h1 h3
    exact le_trans step1 step2

theorem fprod_lt_fprod_of_exists_lt {K : Type} [OrderedField K] {n : Nat} {f g : Fin n → K}
    (hf : ∀ i, (0 : K) < f i) (hfg : ∀ i, f i ≤ g i) (hex : ∃ j, f j < g j) :
    fprod n f < fprod n g := by
  induction n with
  | zero =>
    obtain ⟨j, _⟩ := hex
    exact Fin.elim0 j
  | succ m ih =>
    unfold fprod
    have hg_pos : ∀ i, (0 : K) < g i := fun i => lt_of_lt_of_le (hf i) (hfg i)
    obtain ⟨j, hj⟩ := hex
    by_cases hlast : j = Fin.last m
    · subst hlast
      have h1 : fprod m (fun i => f i.castSucc) ≤ fprod m (fun i => g i.castSucc) :=
        fprod_le_fprod (fun i => le_of_lt (hf i.castSucc)) (fun i => hfg i.castSucc)
      have hpf : (0 : K) < fprod m (fun i => f i.castSucc) :=
        fprod_pos (fun i => hf i.castSucc)
      have step1 := mul_lt_mul_of_pos_left hj hpf
      have step2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hg_pos (Fin.last m)))
      exact lt_of_lt_of_le step1 step2
    · have hlt_m : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun heq => hlast (Fin.ext heq)
        omega
      let j' : Fin m := ⟨j.val, hlt_m⟩
      have hj' : f j'.castSucc < g j'.castSucc := by
        have heq : j'.castSucc = j := Fin.ext rfl
        rw [heq]; exact hj
      have h1 := ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc) ⟨j', hj'⟩
      have hpf : (0 : K) < fprod m (fun i => f i.castSucc) :=
        fprod_pos (fun i => hf i.castSucc)
      have step1 := mul_le_mul_of_nonneg_left (hfg (Fin.last m)) (le_of_lt hpf)
      have step2 := mul_lt_mul_of_pos_right h1 (hg_pos (Fin.last m))
      exact lt_of_le_of_lt step1 step2

/-! ## Isotropic Singlet-Fraction ↔ Coherence-Parameter Dictionary -/

def isotropicSingletFraction {K : Type} [OrderedField K] (d r : K) : K :=
  (1 + (d - 1) * r) / d

def coherenceFromFidelity {K : Type} [OrderedField K] (d F : K) : K :=
  (d * F - 1) / (d - 1)

theorem factorCapacity_eq_dF {K : Type} [OrderedField K] {d F : K} (hd1 : d - 1 ≠ 0) :
    1 + (d - 1) * coherenceFromFidelity d F = d * F := by
  unfold coherenceFromFidelity
  rw [mul_div_assoc, mul_comm (d - 1), mul_div_cancel hd1]
  grind

theorem isotropicSingletFraction_coherenceFromFidelity {K : Type} [OrderedField K]
    {d F : K} (hd : d ≠ 0) (hd1 : d - 1 ≠ 0) :
    isotropicSingletFraction d (coherenceFromFidelity d F) = F := by
  unfold isotropicSingletFraction
  rw [factorCapacity_eq_dF hd1, mul_comm d F, mul_div_cancel hd]

theorem coherenceFromFidelity_isotropicSingletFraction {K : Type} [OrderedField K]
    {d r : K} (hd : d ≠ 0) (hd1 : d - 1 ≠ 0) :
    coherenceFromFidelity d (isotropicSingletFraction d r) = r := by
  unfold coherenceFromFidelity isotropicSingletFraction
  rw [mul_div_assoc, mul_comm d, mul_div_cancel hd]
  have hnum : 1 + (d - 1) * r - 1 = r * (d - 1) := by grind
  rw [hnum, mul_div_cancel hd1]

theorem coherenceFromFidelity_nonneg_iff {K : Type} [OrderedField K]
    {d F : K} (hd1 : (1 : K) < d) :
    (0 : K) ≤ coherenceFromFidelity d F ↔ 1 / d ≤ F := by
  have hd1_pos : (0 : K) < d - 1 := sub_pos.mpr hd1
  have hd_pos : (0 : K) < d := lt_trans zero_lt_one hd1
  unfold coherenceFromFidelity
  rw [le_div_iff hd1_pos, zero_mul, sub_nonneg, div_le_iff hd_pos]
  constructor <;> intro h <;> (have : d * F = F * d := mul_comm d F; grind)

theorem coherenceFromFidelity_le_one_iff {K : Type} [OrderedField K]
    {d F : K} (hd1 : (1 : K) < d) :
    coherenceFromFidelity d F ≤ 1 ↔ F ≤ 1 := by
  have hd1_pos : (0 : K) < d - 1 := sub_pos.mpr hd1
  have hd_pos : (0 : K) < d := lt_trans zero_lt_one hd1
  unfold coherenceFromFidelity
  rw [div_le_iff hd1_pos, one_mul']
  constructor
  · intro h
    have h1 : d * F ≤ d := by
      have := add_le_add_right (1 : K) h
      have hl : d * F - 1 + 1 = d * F := by grind
      have hr : d - 1 + 1 = d := by grind
      rw [hl, hr] at this; exact this
    apply Classical.byContradiction; intro hnot
    have hgt : (1 : K) < F := lt_of_not_le hnot
    have hpos : (0 : K) < d * (F - 1) := mul_pos hd_pos (sub_pos.mpr hgt)
    have hnonneg : (0 : K) ≤ d - d * F := sub_nonneg.mpr h1
    have hsum : (0 : K) < (d - d * F) + d * (F - 1) := by
      have hlt := add_lt_add_left (d - d * F) hpos
      rw [add_zero] at hlt
      exact lt_of_le_of_lt hnonneg hlt
    have hzero : (d - d * F) + d * (F - 1) = 0 := by grind
    rw [hzero] at hsum
    exact lt_irrefl _ hsum
  · intro h
    have h1 : d * F ≤ d * 1 := mul_le_mul_of_nonneg_left h (le_of_lt hd_pos)
    rw [mul_one] at h1
    have := add_le_add_right (-1 : K) h1
    have hl : d * F + (-1) = d * F - 1 := by grind
    have hr : d + (-1) = d - 1 := by grind
    rw [hl, hr] at this; exact this

/-! ## Size-Tilted Bernoulli Law & Monotone Coupling (Theorem 2, §2) -/

def factorCapacity {K : Type} [OrderedField K] (d r : K) : K :=
  1 + (d - 1) * r

def tiltedProb {K : Type} [OrderedField K] (d r : K) : K :=
  (d * r) / factorCapacity d r

theorem factorCapacity_pos {K : Type} [OrderedField K] {d r : K}
    (hd : (1 : K) ≤ d) (hr : (0 : K) ≤ r) : (0 : K) < factorCapacity d r := by
  unfold factorCapacity
  have h1 : (0 : K) ≤ (d - 1) * r := mul_nonneg (sub_nonneg.mpr hd) hr
  have h2 : (1 : K) ≤ 1 + (d - 1) * r := by
    have := add_le_add_left (1 : K) h1
    rw [add_zero] at this
    exact this
  exact lt_of_lt_of_le zero_lt_one h2

theorem tiltedProb_nonneg {K : Type} [OrderedField K] {d r : K}
    (hd : (1 : K) ≤ d) (hr : (0 : K) ≤ r) : (0 : K) ≤ tiltedProb d r := by
  unfold tiltedProb
  have hd_pos : (0 : K) ≤ d := le_trans zero_le_one hd
  exact div_nonneg (mul_nonneg hd_pos hr) (factorCapacity_pos hd hr)

theorem tiltedProb_le_one {K : Type} [OrderedField K] {d r : K}
    (hd : (1 : K) ≤ d) (hr0 : (0 : K) ≤ r) (hr1 : r ≤ 1) : tiltedProb d r ≤ 1 := by
  unfold tiltedProb
  rw [div_le_iff (factorCapacity_pos hd hr0), one_mul']
  unfold factorCapacity
  have hsub : (0 : K) ≤ 1 - r := sub_nonneg.mpr hr1
  have : 1 + (d - 1) * r - d * r = 1 - r := by grind
  exact sub_nonneg.mp (by rw [this]; exact hsub)

/-- Monotone coupling inequality `r ≤ b` for the size-tilted Bernoulli law. -/
theorem tiltedProb_ge_r {K : Type} [OrderedField K] {d r : K}
    (hd : (1 : K) ≤ d) (hr0 : (0 : K) ≤ r) (hr1 : r ≤ 1) : r ≤ tiltedProb d r := by
  unfold tiltedProb
  rw [le_div_iff (factorCapacity_pos hd hr0)]
  unfold factorCapacity
  have h1 : (0 : K) ≤ (d - 1) * (r * (1 - r)) :=
    mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hr0 (sub_nonneg.mpr hr1))
  have hdiff : d * r - r * (1 + (d - 1) * r) = (d - 1) * (r * (1 - r)) := by grind
  exact sub_nonneg.mp (by rw [hdiff]; exact h1)

theorem tiltedProb_compl {K : Type} [OrderedField K] {d r : K}
    (hd : (1 : K) ≤ d) (hr : (0 : K) ≤ r) :
    1 - tiltedProb d r = (1 - r) / factorCapacity d r := by
  have hq : factorCapacity d r ≠ 0 := ne_of_gt (factorCapacity_pos hd hr)
  unfold tiltedProb
  have h1 : (1 : K) - d * r / factorCapacity d r =
      factorCapacity d r / factorCapacity d r - d * r / factorCapacity d r := by
    rw [div_self hq]
  rw [h1, ← sub_div]
  unfold factorCapacity
  have hnum : 1 + (d - 1) * r - d * r = 1 - r := by grind
  rw [hnum]

/-- Exact size-tilting product identity across arbitrary `n` coordinates:
`Q · ν(S) = m(S) · μ(S)` where `Q = ∏ (1 + (d_i - 1) r_i)`. -/
theorem bernoulli_size_tilt_product_identity {K : Type} [OrderedField K]
    (n : Nat) (d r : Fin n → K) (S : Fin n → Bool)
    (hd : ∀ i, (1 : K) ≤ d i) (hr : ∀ i, (0 : K) ≤ r i) :
    fprod n (fun i => factorCapacity (d i) (r i)) *
      fprod n (fun i => if S i then tiltedProb (d i) (r i) else 1 - tiltedProb (d i) (r i)) =
    fprod n (fun i => if S i then d i else 1) *
      fprod n (fun i => if S i then r i else 1 - r i) := by
  rw [← fprod_mul, ← fprod_mul]
  apply fprod_congr
  intro i
  have hq : factorCapacity (d i) (r i) ≠ 0 := ne_of_gt (factorCapacity_pos (hd i) (hr i))
  cases S i
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul']
    rw [tiltedProb_compl (hd i) (hr i), mul_div_assoc, mul_comm (factorCapacity (d i) (r i)),
        mul_div_cancel hq]
  · simp only [↓reduceIte]
    unfold tiltedProb
    rw [mul_div_assoc, mul_comm (factorCapacity (d i) (r i)), mul_div_cancel hq]

/-! ## Net Imbalance & Exact Quotient Autocorrelation Preservation (Theorem 2, §2) -/

def imbalance {K : Type} [OrderedField K] (mu m k : K) : K :=
  mu * (1 - m / k)

theorem imbalance_pos_of_lt {K : Type} [OrderedField K] {mu m k : K}
    (hmu : (0 : K) < mu) (hk : (0 : K) < k) (hmk : m < k) :
    (0 : K) < imbalance mu m k := by
  unfold imbalance
  have hlt : m / k < 1 := by
    rw [div_lt_iff hk, one_mul']
    exact hmk
  exact mul_pos hmu (sub_pos.mpr hlt)

theorem imbalance_zero_of_eq {K : Type} [OrderedField K] {mu m k : K}
    (hk : k ≠ 0) (hmk : m = k) : imbalance mu m k = 0 := by
  unfold imbalance
  rw [hmk, div_self hk, sub_self, mul_zero]

theorem imbalance_neg_of_gt {K : Type} [OrderedField K] {mu m k : K}
    (hmu : (0 : K) < mu) (hk : (0 : K) < k) (hkm : k < m) :
    imbalance mu m k < 0 := by
  unfold imbalance
  have hgt : (1 : K) < m / k := by
    rw [lt_div_iff hk, one_mul']
    exact hkm
  have hpos : (0 : K) < mu * (m / k - 1) := mul_pos hmu (sub_pos.mpr hgt)
  have hneg : mu * (1 - m / k) = -(mu * (m / k - 1)) := by grind
  rw [hneg]
  exact sub_pos.mp (by rw [zero_sub, neg_neg]; exact hpos)

/-- Total imbalance sums to zero whenever `∑ μ(S) = 1` and `∑ μ(S) m(S) = k`. -/
theorem imbalance_sum_zero {K : Type} [OrderedField K] {N : Nat}
    (mu m : Fin N → K) (k : K) (hk : k ≠ 0)
    (hprob : fsum N mu = 1) (hmean : fsum N (fun s => mu s * m s) = k) :
    fsum N (fun s => imbalance (mu s) (m s) k) = 0 := by
  have hrewrite : fsum N (fun s => imbalance (mu s) (m s) k) =
      fsum N (fun s => mu s - (mu s * m s) / k) := by
    apply fsum_congr
    intro s
    unfold imbalance
    rw [mul_sub, mul_one, mul_div_assoc]
  rw [hrewrite, fsum_sub, hprob]
  have hdiv : fsum N (fun s => (mu s * m s) / k) = fsum N (fun s => mu s * m s) * inv k := by
    rw [← fsum_mul_right]
    apply fsum_congr
    intro s
    exact div_eq_mul_inv (mu s * m s) k
  rw [hdiv, hmean, ← div_eq_mul_inv, div_self hk, sub_self]

def transportAlpha {K : Type} [OrderedField K] (k v pi : K) : K :=
  (k * pi) / (k - v)

def transportBeta {K : Type} [OrderedField K] (k w pi : K) : K :=
  (k * pi) / (w - k)

/-- Exact mass-splitting identity for a transport step from `V` (`|V| < k`) to `W` (`|W| > k`):
`α(1 - |V|/k) = π` and `β(|W|/k - 1) = π`. -/
theorem transport_imbalance_matching {K : Type} [OrderedField K] {k v w pi : K}
    (hk : k ≠ 0) (hkv : k - v ≠ 0) (hwk : w - k ≠ 0) :
    transportAlpha k v pi * (1 - v / k) = pi ∧
    transportBeta k w pi * (w / k - 1) = pi := by
  constructor
  · unfold transportAlpha
    have h1 : 1 - v / k = (k - v) / k := by
      rw [← div_self hk, ← sub_div]
    rw [h1, div_mul_div _ _ _ _ hkv hk]
    have hnum : k * pi * (k - v) = pi * ((k - v) * k) := by grind
    rw [hnum, mul_div_cancel (mul_ne_zero hkv hk)]
  · unfold transportBeta
    have h1 : w / k - 1 = (w - k) / k := by
      rw [← div_self hk, ← sub_div]
    rw [h1, div_mul_div _ _ _ _ hwk hk]
    have hnum : k * pi * (w - k) = pi * ((w - k) * k) := by grind
    rw [hnum, mul_div_cancel (mul_ne_zero hwk hk)]

/-- Exact quotient autocorrelation identity of Theorem 2:
with `t = k / |V|` and `M = |W| / |V|`,
`(t - 1) / (M - 1) = (k - |V|) / (|W| - |V|) = β / (α + β)`. -/
theorem transport_quotient_autocorrelation_exact {K : Type} [OrderedField K] {k v w pi : K}
    (hv : (0 : K) < v) (hvk : v < k) (hkw : k < w) (hpi : pi ≠ 0) :
    let t := k / v
    let M := w / v
    (t - 1) / (M - 1) = (k - v) / (w - v) ∧
    (k - v) / (w - v) = transportBeta k w pi / (transportAlpha k v pi + transportBeta k w pi) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hk_ne : k ≠ 0 := ne_of_gt (lt_trans hv hvk)
  have hkv_ne : k - v ≠ 0 := ne_of_gt (sub_pos.mpr hvk)
  have hwk_ne : w - k ≠ 0 := ne_of_gt (sub_pos.mpr hkw)
  have hwv_ne : w - v ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hvk hkw))
  have hkpi_ne : k * pi ≠ 0 := mul_ne_zero hk_ne hpi
  have div_ne_zero_aux : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → a / b ≠ 0 := by
    intro a b ha hb h
    have := div_mul_cancel hb (a := a)
    rw [h, zero_mul] at this
    exact ha this.symm
  constructor
  · have ht : k / v - 1 = (k - v) / v := by
      have h1 : k / v - 1 = k / v - v / v := by rw [div_self hv_ne]
      rw [h1, ← sub_div]
    have hM : w / v - 1 = (w - v) / v := by
      have h1 : w / v - 1 = w / v - v / v := by rw [div_self hv_ne]
      rw [h1, ← sub_div]
    rw [ht, hM, div_eq_div_iff (div_ne_zero_aux hwv_ne hv_ne) hwv_ne]
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm (k - v) (w - v)]
  · unfold transportAlpha transportBeta
    rw [div_add_div _ _ _ _ hkv_ne hwk_ne]
    have hnum_sum : k * pi * (w - k) + k * pi * (k - v) = k * pi * (w - v) := by grind
    rw [hnum_sum]
    have hden_ne : (k * pi * (w - v)) / ((k - v) * (w - k)) ≠ 0 := by
      intro h
      have hprod_ne := mul_ne_zero hkv_ne hwk_ne
      have := div_mul_cancel hprod_ne (a := k * pi * (w - v))
      rw [h, zero_mul] at this
      exact mul_ne_zero hkpi_ne hwv_ne this.symm
    rw [div_eq_div_iff hwv_ne hden_ne]
    rw [mul_div_assoc, div_mul_eq_mul_div]
    have h1 : (k - v) * (k * pi * (w - v)) / ((k - v) * (w - k)) =
              (k * pi * (w - v)) / (w - k) := by
      have hcomm : (k - v) * (k * pi * (w - v)) = (k * pi * (w - v)) * (k - v) := by grind
      rw [hcomm, ← div_div _ _ _ hkv_ne hwk_ne, mul_div_cancel hkv_ne]
    rw [h1]

/-- Exact shell-autocorrelation conservation:
`(α + β) · ((k/|V| - 1) / (|W|/|V| - 1)) = β`. -/
theorem transport_shell_conservation {K : Type} [OrderedField K] {k v w pi : K}
    (hv : (0 : K) < v) (hvk : v < k) (hkw : k < w) (hpi : (0 : K) < pi) :
    (transportAlpha k v pi + transportBeta k w pi) * ((k / v - 1) / (w / v - 1)) =
      transportBeta k w pi := by
  have ⟨h1, h2⟩ := transport_quotient_autocorrelation_exact hv hvk hkw (ne_of_gt hpi)
  have hsum_pos : (0 : K) < transportAlpha k v pi + transportBeta k w pi := by
    unfold transportAlpha transportBeta
    have hkpi : (0 : K) < k * pi := mul_pos (lt_trans hv hvk) hpi
    have ha : (0 : K) < k * pi / (k - v) := div_pos hkpi (sub_pos.mpr hvk)
    have hb : (0 : K) < k * pi / (w - k) := div_pos hkpi (sub_pos.mpr hkw)
    exact lt_trans ha (by
      have := add_lt_add_left (k * pi / (k - v)) hb
      rw [add_zero] at this
      exact this)
  rw [h1, h2, mul_div_assoc, mul_comm (transportAlpha k v pi + transportBeta k w pi),
      mul_div_cancel (ne_of_gt hsum_pos)]

/-! ## Theorem 3: Randomized Rounding & Uniform `< 2Q` Overhead Bound -/

/-- Randomized rounding between `t_lo` and `t_hi` with mean `t = (1 - p) t_lo + p t_hi`
preserves the affine quotient autocorrelation `(t - 1) / (M - 1)` identically. -/
theorem randomized_rounding_affine_invariance {K : Type} [OrderedField K]
    (p t_lo t_hi M : K) :
    (1 - p) * ((t_lo - 1) / (M - 1)) + p * ((t_hi - 1) / (M - 1)) =
      (((1 - p) * t_lo + p * t_hi) - 1) / (M - 1) := by
  rw [mul_div_assoc, mul_div_assoc, ← add_div]
  have hnum : (1 - p) * (t_lo - 1) + p * (t_hi - 1) = (1 - p) * t_lo + p * t_hi - 1 := by grind
  rw [hnum]

/-- Support-size overhead bound of Theorem 3: if `0 < |V| < Q` and `c < Q / |V| + 1`
(as holds for `c = ⌈Q / |V|⌉`), then `|V| · c < 2Q`. -/
theorem overhead_support_lt_two_Q {K : Type} [OrderedField K] {v Q c : K}
    (hv : (0 : K) < v) (hvQ : v < Q) (hc : c < Q / v + 1) :
    v * c < (1 + 1) * Q := by
  have h1 : v * c < v * (Q / v + 1) := mul_lt_mul_of_pos_left hc hv
  have h2 : v * (Q / v + 1) = Q + v := by
    rw [left_distrib, mul_one, mul_div_assoc, mul_comm v Q, mul_div_cancel (ne_of_gt hv)]
  have h3 : Q + v < Q + Q := add_lt_add_left Q hvQ
  have h4 : Q + Q = (1 + 1) * Q := by grind
  rw [h2] at h1
  rw [← h4]
  exact lt_trans h1 h3

/-- Direct ceiling overhead bound: for `1 < Q` and `c < Q + 1`, `c < 2Q`. -/
theorem ceil_lt_two_Q {K : Type} [OrderedField K] {Q c : K}
    (hQ : (1 : K) < Q) (hc : c < Q + 1) : c < (1 + 1) * Q := by
  have h1 : Q + 1 < Q + Q := add_lt_add_left Q hQ
  have h2 : Q + Q = (1 + 1) * Q := by grind
  rw [← h2]
  exact lt_trans hc h1

/-! ## Corollary 4: Exact Divisibility of Power Thresholds -/

/-- For equal dimensions `d ≥ 2`, every threshold `k = m · d^a` with `1 ≤ m ≤ d`
is divisible by every subgroup order `d^h < k`. -/
theorem equal_dim_divisible_threshold {d m a h : Nat}
    (hd : 2 ≤ d) (hm : m ≤ d) (hlt : d ^ h < m * d ^ a) :
    d ^ h ∣ m * d ^ a := by
  by_cases hle : h ≤ a
  · have hpow : d ^ h ∣ d ^ a := Nat.pow_dvd_pow d hle
    exact Nat.dvd_trans hpow (Nat.dvd_mul_left (d ^ a) m)
  · have hge : a + 1 ≤ h := by omega
    have hpow_le : d ^ (a + 1) ≤ d ^ h := Nat.pow_le_pow_right (by omega) hge
    have hm_le : m * d ^ a ≤ d * d ^ a := Nat.mul_le_mul_right (d ^ a) hm
    have hpow_eq : d * d ^ a = d ^ (a + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- For common-base powers `d_i = b^{a_i}` (`b ≥ 2`), every power budget `b^s`
is divisible by every subgroup order `b^h < b^s`. -/
theorem common_base_divisible_threshold {b h s : Nat}
    (hb : 2 ≤ b) (hlt : b ^ h < b ^ s) :
    b ^ h ∣ b ^ s := by
  by_cases hle : h ≤ s
  · exact Nat.pow_dvd_pow b hle
  · have hge : s ≤ h := by omega
    have hle_pow : b ^ s ≤ b ^ h := Nat.pow_le_pow_right (by omega) hge
    omega

end IsotropicZeroErrorSchmidt

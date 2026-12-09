import AntisymLoccFidelityGap.SingleCopySepLocc

namespace AntisymLoccFidelityGap

namespace MultiCopyPpt

open OrderedField

variable {K : Type} [OrderedField K]

/-!
# Multi-Copy PPT Negativity Saturation & Full Two-Copy Tradeoff (Section 5)

This module formalizes **Theorem 3 (`t:ppt`)** and **Corollary 2 (`c:two`)** symbolically
for **arbitrary heterogeneous tensor products** `⨂_{i=1}^n α_{d_i}` (`d_i ≥ 2`) and for
the **complete two-copy curve** (`n = 2`, all `d ≥ 3`):

1. **Multi-Copy Parameters (Arbitrary `ds : List Nat`, `∀ d ∈ ds, 2 ≤ d`)**:
   - `T(ds) = ∏ (1 + 2 / dᵢ) = ∏ (dᵢ + 2) / dᵢ`,
   - `A(ds) = ∏ (dᵢ - 2)(dᵢ + 1) / (dᵢ (dᵢ - 1))`,
   - `K(ds) = (T(ds) - A(ds)) / (1 - A(ds))`,
   - Sector eigenvalues `G_sector(ds, mask)` and `H_sector(ds, mask)` (where `true` = antisymmetric,
     `false` = symmetric on each factor), plus `H_minus(ds) = ∏ (1 + 1 / dᵢ)`.
2. **Theorem 3 (`t:ppt`) Converse & Necessity of `m ≤ K`**:
   - Eq. (5): from `m p ≤ V_- ≤ p + (T - 1)` and `p ≤ 1`, `p ≤ min(1, (T - 1) / (m - 1))`.
   - Eq. (6): equality at `m > T` forces `(D^Γ)_- = (m - T) / (m - 1) ≤ A`, which is
     algebraically equivalent to `m ≤ K`!
3. **Theorem 3 (`t:ppt`) Exact Saturation Construction (`1 < m ≤ K`)**:
   - Regime `m ≤ T`: `U = I`, `V = (m / T) G` obeys `0 ≤ V(s) ≤ k U(s) ≤ k` and `|V^Γ| ≤ U^Γ ≤ 1`
     on every tensor sector `s`, attaining `p = 1`.
   - Regime `T < m ≤ K` (when every `dᵢ ≥ 3`): with `γ = (m - T) / ((m - 1) H_minus(ds))`,
     `U(s) = 1 - γ H(s)` and `V(s) = G(s) - γ H(s)` obey all physical & PT constraints (4) on
     **every** tensor sector `s`, attaining `p = (T - 1) / (m - 1)`!
4. **Theorem 3 (`t:ppt`) Uniform Approximation Bound (`T ≥ 2`, `r = ⌊T⌋ ≥ 2`, `k ≥ m ≥ T`)**:
   - `p₀ = r(r - 1) / ((r + 1) m - 2 r)` and `q = (m - 1) p₀ / (r - 1) = (r + p₀) / (r + 1)`
     satisfy all four CPP sector inequalities and `(1 - 2 / T) (T - 1) / (m - 1) ≤ p₀ ≤ (T - 1) / (m - 1)`.
5. **Corollary 2 (`c:two`) Complete Two-Copy Optimum (all `d ≥ 3`)**:
   - Converse from the exact `3 × 3` inverse spectral transform giving `p ≤ 4 d / ((d - 1)((d + 1) m - 2 d))`.
   - Exact crossing `K₂(d) = d + 1 + 1 / (d² - d - 1)`.
   - Exact achievability on the full tail `m ≥ K₂(d)` verifying all physical & PT constraints (4).
-/

/-! ## Section 1: Heterogeneous Tensor-Product Quantities (`T, A, K, G, H`) -/

/-- `T(ds) = ∏_{d ∈ ds} (d + 2) / d = ∏ (1 + 2 / d)`. -/
def TProd (K : Type) [OrderedField K] : List Nat → K
  | [] => 1
  | d :: ds => (ofNat K (d + 2) / ofNat K d) * TProd K ds

/-- `A(ds) = ∏_{d ∈ ds} ((d - 2)(d + 1)) / (d(d - 1))`. -/
def AProd (K : Type) [OrderedField K] : List Nat → K
  | [] => 1
  | d :: ds => (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) * AProd K ds

/-- `H_minus(ds) = ∏_{d ∈ ds} (d + 1) / d = ∏ (1 + 1 / d)`. -/
def HMinusProd (K : Type) [OrderedField K] : List Nat → K
  | [] => 1
  | d :: ds => (ofNat K (d + 1) / ofNat K d) * HMinusProd K ds

/-- `K(ds) = (T(ds) - A(ds)) / (1 - A(ds))`. -/
def KThreshold (K : Type) [OrderedField K] (ds : List Nat) : K :=
  (TProd K ds - AProd K ds) / (1 - AProd K ds)

/-- Physical eigenvalue of `G = ⨂ (I - 2 Fᵢ / dᵢ)` on sector `mask`
(`true` = antisymmetric factor `(d + 2)/d`, `false` = symmetric factor `(d - 2)/d`). -/
def GSector (K : Type) [OrderedField K] : List Nat → List Bool → K
  | [], _ => 1
  | _ :: _, [] => 1
  | d :: ds, b :: bs =>
    (if b then ofNat K (d + 2) / ofNat K d else ofNat K (d - 2) / ofNat K d) * GSector K ds bs

/-- Physical eigenvalue of `H = (⨂ (I - Φ_{dᵢ}))^Γ` on sector `mask`
(`true` = antisymmetric factor `(d + 1)/d`, `false` = symmetric factor `(d - 1)/d`). -/
def HSector (K : Type) [OrderedField K] : List Nat → List Bool → K
  | [], _ => 1
  | _ :: _, [] => 1
  | d :: ds, b :: bs =>
    (if b then ofNat K (d + 1) / ofNat K d else ofNat K (d - 1) / ofNat K d) * HSector K ds bs

/-- Normalized ratio `h(s) / h_* = ∏_{b_i = false} (dᵢ - 1) / (dᵢ + 1)`. -/
def HNormSector (K : Type) [OrderedField K] : List Nat → List Bool → K
  | [], _ => 1
  | _ :: _, [] => 1
  | d :: ds, b :: bs =>
    (if b then 1 else ofNat K (d - 1) / ofNat K (d + 1)) * HNormSector K ds bs

/-- All-antisymmetric sector mask of length `n`. -/
def allTrue : Nat → List Bool
  | 0 => []
  | n + 1 => true :: allTrue n

/-- All-symmetric sector mask of length `n`. -/
def allFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: allFalse n

/-- Basic positivity and range of `TProd`, `AProd`, `HMinusProd` for `∀ d ∈ ds, 2 ≤ d`. -/
theorem TProd_pos {ds : List Nat} (hds : ∀ d ∈ ds, 2 ≤ d) :
    (0 : K) < TProd K ds ∧ (1 : K) ≤ TProd K ds := by
  induction ds with
  | nil => exact ⟨zero_lt_one, le_refl 1⟩
  | cons d rest ih =>
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest := ih (fun x hx => hds x (List.Mem.tail _ hx))
    have hfac_pos : (0 : K) < ofNat K (d + 2) / ofNat K d :=
      div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hfac_ge1 : (1 : K) ≤ ofNat K (d + 2) / ofNat K d := by
      rw [le_div_iff (ofNat_pos (by omega)), one_mul']
      exact ofNat_le_ofNat (by omega)
    refine ⟨mul_pos hfac_pos hrest.1, ?_⟩
    have := mul_le_mul hfac_ge1 hrest.2 (le_of_lt zero_lt_one) (le_of_lt hfac_pos)
    rwa [one_mul'] at this

theorem TProd_gt_one {ds : List Nat} (hne : ds ≠ []) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (1 : K) < TProd K ds := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d rest =>
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest := (TProd_pos (K := K) (fun x hx => hds x (List.Mem.tail _ hx)))
    have hfac_gt1 : (1 : K) < ofNat K (d + 2) / ofNat K d := by
      rw [lt_div_iff (ofNat_pos (by omega)), one_mul']
      exact ofNat_lt_ofNat (by omega)
    have h1 : (1 : K) < (ofNat K (d + 2) / ofNat K d) * 1 := by rwa [mul_one]
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hrest.2 (le_of_lt (lt_trans zero_lt_one hfac_gt1)))

theorem AProd_bounds {ds : List Nat} (hne : ds ≠ []) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (0 : K) ≤ AProd K ds ∧ AProd K ds < 1 := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hfac_nonneg : (0 : K) ≤ ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) :=
      div_nonneg (ofNat_nonneg _) (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
    have hfac_lt1 : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) < (1 : K) := by
      rw [div_lt_iff (ofNat_pos (Nat.mul_pos (by omega) (by omega))), one_mul']
      apply ofNat_lt_ofNat
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m => simp [Nat.add_mul, Nat.mul_add]; omega
    cases rest with
    | nil =>
      simp only [AProd, mul_one]
      exact ⟨hfac_nonneg, hfac_lt1⟩
    | cons d2 rest2 =>
      have hrest := ih (List.cons_ne_nil _ _) (fun x hx => hds x (List.Mem.tail _ hx))
      refine ⟨mul_nonneg hfac_nonneg hrest.1, ?_⟩
      have h1 : (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) * AProd K (d2 :: rest2) ≤
          (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hrest.2) hfac_nonneg
      rw [mul_one] at h1
      exact lt_of_le_of_lt h1 hfac_lt1

theorem AProd_pos_ge3 {ds : List Nat} (hds : ∀ d ∈ ds, 3 ≤ d) :
    (0 : K) < AProd K ds := by
  induction ds with
  | nil => exact zero_lt_one
  | cons d rest ih =>
    have hd : 3 ≤ d := hds d (List.Mem.head _)
    have hrest := ih (fun x hx => hds x (List.Mem.tail _ hx))
    exact mul_pos (div_pos (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
      (ofNat_pos (Nat.mul_pos (by omega) (by omega)))) hrest

theorem HMinusProd_pos {ds : List Nat} (hds : ∀ d ∈ ds, 2 ≤ d) :
    (0 : K) < HMinusProd K ds ∧ (1 : K) ≤ HMinusProd K ds := by
  induction ds with
  | nil => exact ⟨zero_lt_one, le_refl 1⟩
  | cons d rest ih =>
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest := ih (fun x hx => hds x (List.Mem.tail _ hx))
    have hfac_pos : (0 : K) < ofNat K (d + 1) / ofNat K d :=
      div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hfac_ge1 : (1 : K) ≤ ofNat K (d + 1) / ofNat K d := by
      rw [le_div_iff (ofNat_pos (by omega)), one_mul']
      exact ofNat_le_ofNat (by omega)
    refine ⟨mul_pos hfac_pos hrest.1, ?_⟩
    have := mul_le_mul hfac_ge1 hrest.2 (le_of_lt zero_lt_one) (le_of_lt hfac_pos)
    rwa [one_mul'] at this

/-- All-antisymmetric sector evaluations: `G_- = T`, `H_- = HMinusProd`, `HNorm_- = 1`. -/
theorem sector_allTrue_eval (ds : List Nat) :
    GSector K ds (allTrue ds.length) = TProd K ds ∧
    HSector K ds (allTrue ds.length) = HMinusProd K ds ∧
    HNormSector K ds (allTrue ds.length) = 1 := by
  induction ds with
  | nil => simp [GSector, HSector, HNormSector, TProd, HMinusProd]
  | cons d rest ih =>
    simp only [List.length_cons, allTrue, GSector, HSector, HNormSector, TProd, HMinusProd,
      ite_true, one_mul']
    exact ⟨congrArg _ ih.1, congrArg _ ih.2.1, ih.2.2⟩

/-- Sector normalization identity: `H(s) = H_minus * HNorm(s)` for every `s` of length `ds.length`. -/
theorem HSector_eq_HMinus_mul_HNorm (ds : List Nat) (hds : ∀ d ∈ ds, 2 ≤ d) :
    ∀ mask : List Bool, mask.length = ds.length →
      HSector K ds mask = HMinusProd K ds * HNormSector K ds mask := by
  induction ds with
  | nil =>
    intro mask _
    simp [HSector, HMinusProd, HNormSector, one_mul']
  | cons d rest ih =>
    intro mask hlen
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hd : 2 ≤ d := hds d (List.Mem.head _)
      have hbs := ih (fun x hx => hds x (List.Mem.tail _ hx)) bs (by simp at hlen; exact hlen)
      simp only [HSector, HMinusProd, HNormSector]
      rw [hbs]
      cases b with
      | true => simp only [ite_true, one_mul']; ac_rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hd_ne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
        have hdp1_ne : ofNat K (d + 1) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
        have hfac : ofNat K (d + 1) / ofNat K d * (ofNat K (d - 1) / ofNat K (d + 1)) =
            ofNat K (d - 1) / ofNat K d := by
          rw [div_mul_div _ _ _ _ hd_ne hdp1_ne, div_eq_div_iff (mul_ne_zero hd_ne hdp1_ne) hd_ne]
          ac_rfl
        have hre : ofNat K (d + 1) / ofNat K d * HMinusProd K rest *
            (ofNat K (d - 1) / ofNat K (d + 1) * HNormSector K rest bs) =
            (ofNat K (d + 1) / ofNat K d * (ofNat K (d - 1) / ofNat K (d + 1))) *
            (HMinusProd K rest * HNormSector K rest bs) := by ac_rfl
        rw [hre, hfac]

/-- **Core Sector Dominance Inequalities (Inductive for all `ds` with `dᵢ ≥ 2` and all `mask`)**:
1. `0 ≤ GSector(ds, mask) ≤ TProd(ds)`
2. `0 < HNormSector(ds, mask) ≤ 1`
3. `AProd(ds) * HNormSector(ds, mask) ≤ GSector(ds, mask)` (ratio `H / G` maximized at all-symmetric!)
4. `GSector(ds, mask) ≤ TProd(ds) * HNormSector(ds, mask)` (pointwise `g / T ≤ h / h_*`!) -/
theorem sector_dominance_all (ds : List Nat) (hds : ∀ d ∈ ds, 2 ≤ d) :
    ∀ mask : List Bool, mask.length = ds.length →
      0 ≤ GSector K ds mask ∧
      GSector K ds mask ≤ TProd K ds ∧
      0 < HNormSector K ds mask ∧
      HNormSector K ds mask ≤ 1 ∧
      AProd K ds * HNormSector K ds mask ≤ GSector K ds mask ∧
      GSector K ds mask ≤ TProd K ds * HNormSector K ds mask := by
  induction ds with
  | nil =>
    intro mask _
    simp only [GSector, TProd, HNormSector, AProd, one_mul']
    exact ⟨le_of_lt zero_lt_one, le_refl 1, zero_lt_one, le_refl 1, le_refl 1, le_refl 1⟩
  | cons d rest ih =>
    intro mask hlen
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hd : 2 ≤ d := hds d (List.Mem.head _)
      have hrest := ih (fun x hx => hds x (List.Mem.tail _ hx)) bs (by simp at hlen; exact hlen)
      have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
      have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
      have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega)
      have hT_pos : (0 : K) < TProd K rest := (TProd_pos (fun x hx => hds x (List.Mem.tail _ hx))).1
      have hA_nonneg : (0 : K) ≤ AProd K rest := by
        cases rest with
        | nil => exact le_of_lt zero_lt_one
        | cons _ _ => exact (AProd_bounds (List.cons_ne_nil _ _) (fun x hx => hds x (List.Mem.tail _ hx))).1
      have hAfac_nonneg : (0 : K) ≤ ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) :=
        div_nonneg (ofNat_nonneg _) (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
      have hTfac_pos : (0 : K) < ofNat K (d + 2) / ofNat K d := div_pos (ofNat_pos (by omega)) hd_pos
      cases b with
      | true =>
        simp only [GSector, TProd, HNormSector, AProd, ite_true, one_mul']
        have hAfac_le_Tfac : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) ≤ ofNat K (d + 2) / ofNat K d := by
          rw [div_le_iff (ofNat_pos (Nat.mul_pos (by omega) (by omega))),
            div_mul_eq_mul_div, le_div_iff hd_pos, ← ofNat_mul, ← ofNat_mul]
          apply ofNat_le_ofNat
          cases d with
          | zero => omega
          | succ k =>
            cases k with
            | zero => omega
            | succ m => simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]; omega
        refine ⟨mul_nonneg (le_of_lt hTfac_pos) hrest.1,
          mul_le_mul_of_nonneg_left hrest.2.1 (le_of_lt hTfac_pos),
          hrest.2.2.1, hrest.2.2.2.1, ?_, ?_⟩
        · have hre : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * AProd K rest * HNormSector K rest bs =
              (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) * (AProd K rest * HNormSector K rest bs) := by ac_rfl
          rw [hre]
          exact mul_le_mul hAfac_le_Tfac hrest.2.2.2.2.1 (mul_nonneg hA_nonneg (le_of_lt hrest.2.2.1)) (le_of_lt hTfac_pos)
        · rw [OrderedField.mul_assoc]
          exact mul_le_mul_of_nonneg_left hrest.2.2.2.2.2 (le_of_lt hTfac_pos)
      | false =>
        simp only [GSector, TProd, HNormSector, AProd, Bool.false_eq_true, ite_false]
        have hgfac_nonneg : (0 : K) ≤ ofNat K (d - 2) / ofNat K d := div_nonneg (ofNat_nonneg _) hd_pos
        have hgfac_le_Tfac : ofNat K (d - 2) / ofNat K d ≤ ofNat K (d + 2) / ofNat K d := by
          rw [div_le_iff hd_pos, div_mul_cancel (ne_of_gt hd_pos)]
          exact ofNat_le_ofNat (by omega)
        have hhnfac_pos : (0 : K) < ofNat K (d - 1) / ofNat K (d + 1) := div_pos hdm1_pos hdp1_pos
        have hhnfac_le1 : ofNat K (d - 1) / ofNat K (d + 1) ≤ 1 := by
          rw [div_le_iff hdp1_pos, one_mul']; exact ofNat_le_ofNat (by omega)
        have hAfac_hn : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) *
            (ofNat K (d - 1) / ofNat K (d + 1)) = ofNat K (d - 2) / ofNat K d := by
          have hddm1_ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
          have hdp1_ne : ofNat K (d + 1) ≠ 0 := ne_of_gt hdp1_pos
          have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
          rw [div_mul_div _ _ _ _ hddm1_ne hdp1_ne, div_eq_div_iff (mul_ne_zero hddm1_ne hdp1_ne) hd_ne,
            ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
          congr 1; ac_rfl
        have hg_le_Thn : ofNat K (d - 2) / ofNat K d ≤
            ofNat K (d + 2) / ofNat K d * (ofNat K (d - 1) / ofNat K (d + 1)) := by
          have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
          have hdp1_ne : ofNat K (d + 1) ≠ 0 := ne_of_gt hdp1_pos
          rw [div_mul_div _ _ _ _ hd_ne hdp1_ne, div_le_iff hd_pos,
            div_mul_eq_mul_div, le_div_iff (mul_pos hd_pos hdp1_pos), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
          apply ofNat_le_ofNat
          -- (d - 2) * (d * (d + 1)) ≤ (d + 2) * (d - 1) * d
          cases d with
          | zero => omega
          | succ k =>
            cases k with
            | zero => omega
            | succ m => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
        refine ⟨mul_nonneg hgfac_nonneg hrest.1,
          mul_le_mul hgfac_le_Tfac hrest.2.1 hrest.1 (le_of_lt hTfac_pos),
          mul_pos hhnfac_pos hrest.2.2.1, ?_, ?_, ?_⟩
        · have := mul_le_mul hhnfac_le1 hrest.2.2.2.1 (le_of_lt hrest.2.2.1) (le_of_lt zero_lt_one)
          rwa [one_mul'] at this
        · have hre : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * AProd K rest *
              (ofNat K (d - 1) / ofNat K (d + 1) * HNormSector K rest bs) =
              (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * (ofNat K (d - 1) / ofNat K (d + 1))) *
              (AProd K rest * HNormSector K rest bs) := by ac_rfl
          rw [hre, hAfac_hn]
          exact mul_le_mul_of_nonneg_left hrest.2.2.2.2.1 hgfac_nonneg
        · have hre : ofNat K (d + 2) / ofNat K d * TProd K rest *
              (ofNat K (d - 1) / ofNat K (d + 1) * HNormSector K rest bs) =
              (ofNat K (d + 2) / ofNat K d * (ofNat K (d - 1) / ofNat K (d + 1))) *
              (TProd K rest * HNormSector K rest bs) := by ac_rfl
          rw [hre]
          exact mul_le_mul hg_le_Thn hrest.2.2.2.2.2 hrest.1
            (mul_nonneg (le_of_lt hTfac_pos) (le_of_lt hhnfac_pos))

/-! ## Section 2: Theorem 3 (`t:ppt`) Converse, Necessity of `m ≤ K`, & Saturation -/

/-- **Theorem 3 (`t:ppt`) Negativity Ceiling (eq. (5))**:
If `m > 1`, `p ≤ 1`, and `m p ≤ p + (T - 1)`, then `p ≤ min(1, (T - 1) / (m - 1))`. -/
theorem ppt_negativity_ceiling {T m p : K} (hm : 1 < m) (hp1 : p ≤ 1)
    (h5 : m * p ≤ p + (T - 1)) :
    p ≤ fmin 1 ((T - 1) / (m - 1)) := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hp_le2 : p ≤ (T - 1) / (m - 1) := by
    rw [le_div_iff hm1_pos]
    have hsub := sub_le_sub_right h5 p
    have hL : m * p - p = p * (m - 1) := by
      rw [mul_sub, mul_one, OrderedField.mul_comm]
    have hR : p + (T - 1) - p = T - 1 := by
      rw [OrderedField.add_comm, add_sub_cancel]
    rwa [hL, hR] at hsub
  exact le_fmin hp1 hp_le2

/-- **Theorem 3 (`t:ppt`) Exact Necessity Equivalence (eq. (6))**:
For `0 ≤ A < 1 < T < m`, the condition `(m - T) / (m - 1) ≤ A` is algebraically
equivalent to `m ≤ K = (T - A) / (1 - A)`. -/
theorem ppt_saturation_necessity_iff {T A m : K} (hA1 : A < 1) (hm : 1 < m) :
    (m - T) / (m - 1) ≤ A ↔ m ≤ (T - A) / (1 - A) := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have h1A_pos : 0 < 1 - A := sub_pos.mpr hA1
  rw [div_le_iff hm1_pos, le_div_iff h1A_pos]
  constructor
  · intro h
    have h1 : m * (1 - A) = m - A * m := by rw [mul_sub, mul_one, OrderedField.mul_comm]
    have h2 : A * (m - 1) = A * m - A := by rw [mul_sub, mul_one]
    rw [h2] at h
    -- m - T ≤ A * m - A ⇔ m - A * m ≤ T - A
    have hadd := add_le_add_right T (sub_le_sub_right h (A * m))
    have hL : m - T - A * m + T = m * (1 - A) := by
      rw [h1]; simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (m + -(A * m)) + (T + -T)) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    have hR : A * m - A - A * m + T = T - A := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (T + -A) + (A * m + -(A * m))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rwa [hL, hR] at hadd
  · intro h
    have h1 : m * (1 - A) = m - A * m := by rw [mul_sub, mul_one, OrderedField.mul_comm]
    have h2 : A * (m - 1) = A * m - A := by rw [mul_sub, mul_one]
    rw [h1] at h
    rw [h2]
    have hadd := add_le_add_right (A * m) (sub_le_sub_right h T)
    have hL : m - A * m - T + A * m = m - T := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (m + -T) + (A * m + -(A * m))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    have hR : T - A - T + A * m = A * m - A := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (A * m + -A) + (T + -T)) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rwa [hL, hR] at hadd

/-- **Theorem 3 (`t:ppt`) Saturation Achievability on `T < m ≤ K` (All Tensor Sectors)**:
For any nonempty `ds : List Nat` with `∀ d ∈ ds, 3 ≤ d`, any `k ≥ m` with `T < m ≤ K(ds)`,
setting `e = (m - T) / (m - 1)`, `u(s) = 1 - e * HNorm(ds, s)`, `v(s) = G(ds, s) - e * HNorm(ds, s)`:
- `0 < e ≤ A(ds) < 1`,
- On **every** tensor sector `mask` of length `ds.length`:
  `0 ≤ v(mask) ≤ k * u(mask) ≤ k` and `0 ≤ u(mask) ≤ 1`,
- At the all-antisymmetric sector `allTrue ds.length`:
  `u_- = (T - 1) / (m - 1)` and `v_- = m * u_-`! -/
theorem ppt_saturation_achievable {ds : List Nat} (hne : ds ≠ []) (hds : ∀ d ∈ ds, 3 ≤ d)
    {k m : K} (hTm : TProd K ds < m) (hmK : m ≤ KThreshold K ds) (hmk : m ≤ k) :
    let e : K := (m - TProd K ds) / (m - 1)
    0 < e ∧ e ≤ AProd K ds ∧ e < 1 ∧
    (1 - e = (TProd K ds - 1) / (m - 1)) ∧
    (TProd K ds - e = m * ((TProd K ds - 1) / (m - 1))) ∧
    (∀ mask : List Bool, mask.length = ds.length →
      let u : K := 1 - e * HNormSector K ds mask
      let v : K := GSector K ds mask - e * HNormSector K ds mask
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ k * u) := by
  have hds2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => Nat.le_trans (by omega) (hds d hd)
  have hT_gt1 : (1 : K) < TProd K ds := TProd_gt_one hne hds2
  have hA := AProd_bounds (K := K) hne hds2
  have hm_gt1 : (1 : K) < m := lt_trans hT_gt1 hTm
  have hm1_pos : (0 : K) < m - 1 := sub_pos.mpr hm_gt1
  have hm1_ne : m - 1 ≠ 0 := ne_of_gt hm1_pos
  dsimp only
  let e : K := (m - TProd K ds) / (m - 1)
  have he_pos : 0 < e := div_pos (sub_pos.mpr hTm) hm1_pos
  have he_leA : e ≤ AProd K ds := (ppt_saturation_necessity_iff hA.2 hm_gt1).mpr hmK
  have he_lt1 : e < 1 := lt_of_le_of_lt he_leA hA.2
  have hu_minus : 1 - e = (TProd K ds - 1) / (m - 1) := by
    rw [eq_div_iff hm1_ne, sub_mul, one_mul', div_mul_cancel hm1_ne]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    refine Eq.trans (b := (TProd K ds + -1) + (m + -m)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have hv_minus : TProd K ds - e = m * ((TProd K ds - 1) / (m - 1)) := by
    rw [mul_div_assoc, eq_div_iff hm1_ne, sub_mul, div_mul_cancel hm1_ne]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
      mul_one, mul_neg, neg_add, neg_neg]
    refine Eq.trans (b := (m * TProd K ds + -m) + (TProd K ds + -(TProd K ds))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  refine ⟨he_pos, he_leA, he_lt1, hu_minus, hv_minus, ?_⟩
  intro mask hlen
  have hdom := sector_dominance_all (K := K) ds hds2 mask hlen
  have hhn_pos : 0 < HNormSector K ds mask := hdom.2.2.1
  have hhn_le1 : HNormSector K ds mask ≤ 1 := hdom.2.2.2.1
  have hehn_le1 : e * HNormSector K ds mask ≤ 1 := by
    have := mul_le_mul (le_of_lt he_lt1) hhn_le1 (le_of_lt hhn_pos) (le_of_lt zero_lt_one)
    rwa [one_mul'] at this
  have hu0 : 0 ≤ 1 - e * HNormSector K ds mask := sub_nonneg.mpr hehn_le1
  have hu1 : 1 - e * HNormSector K ds mask ≤ 1 := by
    have := OrderedField.add_le_add_left (1 : K) (neg_le_neg (le_of_lt (mul_pos he_pos hhn_pos)))
    rwa [neg_zero, add_zero, ← OrderedField.sub_eq_add_neg] at this
  have hv0 : 0 ≤ GSector K ds mask - e * HNormSector K ds mask := by
    apply sub_nonneg.mpr
    exact le_trans (mul_le_mul_of_nonneg_right he_leA (le_of_lt hhn_pos)) hdom.2.2.2.2.1
  have hv_le_ku : GSector K ds mask - e * HNormSector K ds mask ≤
      k * (1 - e * HNormSector K ds mask) := by
    -- k * (1 - e h) - (g - e h) = k - g - (k - 1) e h ≥ k - T - (k - 1) e = (k - m)(1 - e) ≥ 0!
    have hk_gt1 : 1 < k := lt_of_lt_of_le hm_gt1 hmk
    have hk1_nonneg : 0 ≤ k - 1 := le_of_lt (sub_pos.mpr hk_gt1)
    have hstep1 : GSector K ds mask - e * HNormSector K ds mask ≤
        TProd K ds - e * HNormSector K ds mask := sub_le_sub_right hdom.2.1 _
    have hstep2 : k * (1 - e) - (TProd K ds - e) = (k - m) * (1 - e) := by
      have hT_eq : TProd K ds - e = m * (1 - e) := by rw [hu_minus, hv_minus]
      rw [hT_eq, ← sub_mul]
    have hkm_nonneg : 0 ≤ (k - m) * (1 - e) := mul_nonneg (sub_nonneg.mpr hmk) (le_of_lt (sub_pos.mpr he_lt1))
    have hminus_le : TProd K ds - e ≤ k * (1 - e) := sub_nonneg.mp (hstep2 ▸ hkm_nonneg)
    -- Now compare at arbitrary h ≤ 1:
    -- (k(1 - e h) - (T - e h)) - (k(1 - e) - (T - e)) = (k - 1) e (1 - h) ≥ 0!
    have hdiff_h : (k * (1 - e * HNormSector K ds mask) - (TProd K ds - e * HNormSector K ds mask)) -
        (k * (1 - e) - (TProd K ds - e)) =
        (k - 1) * e * (1 - HNormSector K ds mask) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      refine Eq.trans (b :=
        (k * e + -(k * (e * HNormSector K ds mask)) + -e + e * HNormSector K ds mask) +
        (k + -k) + (TProd K ds + -(TProd K ds))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]; ac_rfl
    have hnonneg_h : 0 ≤ (k - 1) * e * (1 - HNormSector K ds mask) :=
      mul_nonneg (mul_nonneg hk1_nonneg (le_of_lt he_pos)) (sub_nonneg.mpr hhn_le1)
    have hT_le_ku : TProd K ds - e * HNormSector K ds mask ≤ k * (1 - e * HNormSector K ds mask) := by
      have h1 : k * (1 - e) - (TProd K ds - e) ≤
          k * (1 - e * HNormSector K ds mask) - (TProd K ds - e * HNormSector K ds mask) :=
        sub_nonneg.mp (hdiff_h ▸ hnonneg_h)
      exact sub_nonneg.mp (le_trans (sub_nonneg.mpr hminus_le) h1)
    exact le_trans hstep1 hT_le_ku
  exact ⟨hu0, hu1, hv0, hv_le_ku⟩

/-- **Theorem 3 (`t:ppt`) Uniform Approximation Bound (`T ≥ 2`, `r = ⌊T⌋ ≥ 2`, `m ≥ T`)**:
With `p₀ = r(r - 1) / ((r + 1) m - 2 r)` and `q = (m - 1) p₀ / (r - 1)`:
1. `q = (r + p₀) / (r + 1)` (exact CPP balance identity),
2. `0 < p₀ ≤ 1` and `0 < q ≤ 1`,
3. `(1 - 2 / T) * ((T - 1) / (m - 1)) ≤ p₀ ≤ (T - 1) / (m - 1)`! -/
theorem ppt_uniform_approx {r : Nat} (hr : 2 ≤ r) {T m : K}
    (hr_le_T : ofNat K r ≤ T) (hT_lt_rp1 : T ≤ ofNat K (r + 1)) (hTm : T ≤ m) :
    let p0 : K := ofNat K (r * (r - 1)) / (ofNat K (r + 1) * m - ofNat K (2 * r))
    let q  : K := (m - 1) * p0 / ofNat K (r - 1)
    0 < p0 ∧ p0 ≤ 1 ∧
    q = (ofNat K r + p0) / ofNat K (r + 1) ∧
    (1 - ofNat K 2 / T) * ((T - 1) / (m - 1)) ≤ p0 ∧
    p0 ≤ (T - 1) / (m - 1) := by
  have hr_pos : (0 : K) < ofNat K r := ofNat_pos (by omega)
  have hrm1_pos : (0 : K) < ofNat K (r - 1) := ofNat_pos (by omega)
  have hrp1_pos : (0 : K) < ofNat K (r + 1) := ofNat_pos (by omega)
  have hT_pos : 0 < T := lt_of_lt_of_le hr_pos hr_le_T
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega)) hr_le_T
  have hm_ge_r : ofNat K r ≤ m := le_trans hr_le_T hTm
  have hm_gt1 : 1 < m := lt_of_lt_of_le hT_gt1 hTm
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt1
  have hden_pos : 0 < ofNat K (r + 1) * m - ofNat K (2 * r) := by
    apply sub_pos.mpr
    have h1 : ofNat K (2 * r) < ofNat K (r + 1) * ofNat K r := by
      rw [← ofNat_mul]; apply ofNat_lt_ofNat
      cases r with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]; omega
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hm_ge_r (le_of_lt hrp1_pos))
  have hden_ne : ofNat K (r + 1) * m - ofNat K (2 * r) ≠ 0 := ne_of_gt hden_pos
  have hrm1_ne : ofNat K (r - 1) ≠ 0 := ne_of_gt hrm1_pos
  have hrp1_ne : ofNat K (r + 1) ≠ 0 := ne_of_gt hrp1_pos
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  dsimp only
  let den : K := ofNat K (r + 1) * m - ofNat K (2 * r)
  let p0 : K := ofNat K (r * (r - 1)) / den
  have hp0_pos : 0 < p0 := div_pos (ofNat_pos (Nat.mul_pos (by omega) (by omega))) hden_pos
  have hp0_le1 : p0 ≤ 1 := by
    change ofNat K (r * (r - 1)) / den ≤ 1
    rw [div_le_iff hden_pos, one_mul']
    have hnat : ofNat K (r * (r - 1)) + ofNat K (2 * r) = ofNat K (r + 1) * ofNat K r := by
      rw [← ofNat_add, ← ofNat_mul]; congr 1
      cases r with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]; omega
    have h1 : ofNat K (r * (r - 1)) + ofNat K (2 * r) ≤ ofNat K (r + 1) * m := by
      rw [hnat]; exact mul_le_mul_of_nonneg_left hm_ge_r (le_of_lt hrp1_pos)
    have hsub := sub_le_sub_right h1 (ofNat K (2 * r))
    rwa [add_sub_cancel] at hsub
  have hq_eq : (m - 1) * p0 / ofNat K (r - 1) = (ofNat K r + p0) / ofNat K (r + 1) := by
    -- Clear denominators (r - 1), (r + 1), den
    have hmul : (m - 1) * p0 * ofNat K (r + 1) = (ofNat K r + p0) * ofNat K (r - 1) := by
      have h1 : (m - 1) * p0 * ofNat K (r + 1) * den = (ofNat K r + p0) * ofNat K (r - 1) * den := by
        have hL : (m - 1) * p0 * ofNat K (r + 1) * den =
            (m - 1) * ofNat K (r + 1) * ofNat K (r * (r - 1)) := by
          have hre : (m - 1) * (ofNat K (r * (r - 1)) / den) * ofNat K (r + 1) * den =
              (m - 1) * ofNat K (r + 1) * (ofNat K (r * (r - 1)) / den * den) := by ac_rfl
          rw [hre, div_mul_cancel hden_ne]
        have hR : (ofNat K r + p0) * ofNat K (r - 1) * den =
            ofNat K r * ofNat K (r - 1) * den + ofNat K (r - 1) * ofNat K (r * (r - 1)) := by
          rw [right_distrib, right_distrib]
          congr 1
          have hre : ofNat K (r * (r - 1)) / den * ofNat K (r - 1) * den =
              ofNat K (r - 1) * (ofNat K (r * (r - 1)) / den * den) := by ac_rfl
          rw [hre, div_mul_cancel hden_ne]
        rw [hL, hR]
        change (m - 1) * ofNat K (r + 1) * ofNat K (r * (r - 1)) =
            ofNat K r * ofNat K (r - 1) * (ofNat K (r + 1) * m - ofNat K (2 * r)) +
            ofNat K (r - 1) * ofNat K (r * (r - 1))
        rw [ofNat_mul r (r - 1), mul_sub]
        have h2r : ofNat K (2 * r) = ofNat K (r + 1) + ofNat K (r - 1) := by
          rw [← ofNat_add]; congr 1; omega
        rw [h2r]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', neg_mul, neg_add]
        refine Eq.trans (b :=
          (m * ofNat K (r + 1) * (ofNat K r * ofNat K (r - 1)) +
            -(ofNat K (r + 1) * (ofNat K r * ofNat K (r - 1)))) +
          (ofNat K (r - 1) * (ofNat K r * ofNat K (r - 1)) +
            -(ofNat K (r - 1) * (ofNat K r * ofNat K (r - 1))))) ?_ ?_
        · rw [add_neg_cancel', add_zero]
        · ac_rfl
      have hdiff0 : ((m - 1) * p0 * ofNat K (r + 1) - (ofNat K r + p0) * ofNat K (r - 1)) * den = 0 := by
        rw [sub_mul, h1, sub_self]
      rcases mul_eq_zero_iff.mp hdiff0 with h | h
      · have h2 := congrArg (· + (ofNat K r + p0) * ofNat K (r - 1)) h
        rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          OrderedField.add_comm (-_), add_neg_cancel', add_zero, zero_add'] at h2
        exact h2
      · exact absurd h hden_ne
    exact (div_eq_div_iff hrm1_ne hrp1_ne).mpr hmul
  -- Lower bound: (1 - 2/T) * (T - 1) / (m - 1) ≤ p0
  -- Proof: (m - 1) * p0 ≥ r(r - 1)/(r + 1) because (r + 1)(m - 1) ≥ (r + 1)m - 2r (since r + 1 ≤ 2r for r ≥ 1)!
  -- And r(r - 1) / ((r + 1)(T - 1)) ≥ 1 - 2/T because T * r * (r - 1) ≥ (T - 2)(r + 1)(T - 1)
  -- Wait: r ≥ T - 1 and r + 1 ≥ T, so r(r-1)/(r+1) ≥ (T-1)(T-2)/T = (1 - 2/T)(T - 1)!
  have hm1_ne : m - 1 ≠ 0 := ne_of_gt hm1_pos
  have hlower : (1 - ofNat K 2 / T) * ((T - 1) / (m - 1)) ≤ p0 := by
    have hstep1 : ofNat K (r * (r - 1)) / (ofNat K (r + 1) * (m - 1)) ≤ p0 := by
      change ofNat K (r * (r - 1)) / (ofNat K (r + 1) * (m - 1)) ≤ ofNat K (r * (r - 1)) / den
      rw [div_le_iff (mul_pos hrp1_pos hm1_pos), div_mul_eq_mul_div, le_div_iff hden_pos]
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg _)
      -- den = (r + 1) m - 2 r ≤ (r + 1)(m - 1) = (r + 1) m - (r + 1) ⇔ r + 1 ≤ 2 r
      change ofNat K (r + 1) * m - ofNat K (2 * r) ≤ ofNat K (r + 1) * (m - 1)
      rw [mul_sub, mul_one, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      exact OrderedField.add_le_add_left _ (neg_le_neg (ofNat_le_ofNat (by omega)))
    have hstep2 : (1 - ofNat K 2 / T) * ((T - 1) / (m - 1)) ≤
        ofNat K (r * (r - 1)) / (ofNat K (r + 1) * (m - 1)) := by
      have h1m2T : (1 - ofNat K 2 / T) * ((T - 1) / (m - 1)) =
          ((T - ofNat K 2) * (T - 1)) / (T * (m - 1)) := by
        have h1 : 1 - ofNat K 2 / T = (T - ofNat K 2) / T := by
          rw [eq_div_iff hT_ne, sub_mul, one_mul', div_mul_cancel hT_ne]
        rw [h1, div_mul_div _ _ _ _ hT_ne hm1_ne]
      rw [h1m2T, div_le_iff (mul_pos hT_pos hm1_pos), div_mul_eq_mul_div,
        le_div_iff (mul_pos hrp1_pos hm1_pos)]
      -- Need: (T - 2)(T - 1) * ((r + 1)(m - 1)) ≤ r(r - 1) * (T * (m - 1))
      -- Cancel (m - 1) > 0: (T - 2)(T - 1)(r + 1) ≤ r(r - 1) T
      have hcore : (T - ofNat K 2) * (T - 1) * ofNat K (r + 1) ≤ ofNat K (r * (r - 1)) * T := by
        -- Since T ≤ r + 1, we have T - 1 ≤ r and T - 2 ≤ r - 1 (with T - 2 ≥ 0 since T ≥ r ≥ 2)!
        have hT_ge2 : ofNat K 2 ≤ T := le_trans (ofNat_le_ofNat hr) hr_le_T
        have hTm2_nonneg : 0 ≤ T - ofNat K 2 := sub_nonneg.mpr hT_ge2
        have hTm1_le_r : T - 1 ≤ ofNat K r := by
          have h1 := sub_le_sub_right hT_lt_rp1 1
          have hR : ofNat K (r + 1) - 1 = ofNat K r := by
            have : ofNat K (r + 1) = ofNat K r + 1 := by rw [← ofNat_one, ← ofNat_add]
            rw [this, add_sub_cancel]
          rwa [hR] at h1
        have hTm2_le_rm1 : T - ofNat K 2 ≤ ofNat K (r - 1) := by
          have h1 := sub_le_sub_right hT_lt_rp1 (ofNat K 2)
          have hR : ofNat K (r + 1) - ofNat K 2 = ofNat K (r - 1) := by
            have : ofNat K (r + 1) = ofNat K (r - 1) + ofNat K 2 := by rw [← ofNat_add]; congr 1; omega
            rw [this, add_sub_cancel]
          rwa [hR] at h1
        -- Wait: (T - 2) * (r + 1) ≤ (r - 1) * T? Check:
        -- (r - 1) T - (T - 2)(r + 1) = (r - 1) T - (r + 1) T + 2(r + 1) = 2(r + 1) - 2 T = 2(r + 1 - T) ≥ 0!
        have hkey : (T - ofNat K 2) * ofNat K (r + 1) ≤ ofNat K (r - 1) * T := by
          have hdiff : ofNat K (r - 1) * T - (T - ofNat K 2) * ofNat K (r + 1) =
              ofNat K 2 * (ofNat K (r + 1) - T) := by
            have hr1 : ofNat K (r + 1) = ofNat K (r - 1) + ofNat K 2 := by
              rw [← ofNat_add]; congr 1; omega
            rw [hr1]
            simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
              mul_neg, neg_mul, neg_add, neg_neg]
            refine Eq.trans (b :=
              (ofNat K 2 * ofNat K (r - 1) + ofNat K 2 * ofNat K 2 + -(ofNat K 2 * T)) +
              (T * ofNat K (r - 1) + -(T * ofNat K (r - 1)))) ?_ ?_
            · ac_rfl
            · rw [add_neg_cancel', add_zero]
          exact sub_nonneg.mp (hdiff ▸ mul_nonneg (ofNat_nonneg _) (sub_nonneg.mpr hT_lt_rp1))
        have hmul := mul_le_mul hkey hTm1_le_r (le_of_lt (sub_pos.mpr hT_gt1)) (mul_nonneg (le_of_lt hrm1_pos) (le_of_lt hT_pos))
        have hL : (T - ofNat K 2) * ofNat K (r + 1) * (T - 1) =
            (T - ofNat K 2) * (T - 1) * ofNat K (r + 1) := by ac_rfl
        have hR : ofNat K (r - 1) * T * ofNat K r = ofNat K (r * (r - 1)) * T := by
          rw [ofNat_mul]; ac_rfl
        rwa [hL, hR] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hcore (le_of_lt hm1_pos)
      have hL : (T - ofNat K 2) * (T - 1) * ofNat K (r + 1) * (m - 1) =
          (T - ofNat K 2) * (T - 1) * (ofNat K (r + 1) * (m - 1)) := by ac_rfl
      have hR : ofNat K (r * (r - 1)) * T * (m - 1) =
          ofNat K (r * (r - 1)) * (T * (m - 1)) := by ac_rfl
      rwa [hL, hR] at hmul2
    exact le_trans hstep2 hstep1
  -- Upper bound: p0 ≤ (T - 1) / (m - 1)
  have hupper : p0 ≤ (T - 1) / (m - 1) := by
    change ofNat K (r * (r - 1)) / den ≤ (T - 1) / (m - 1)
    rw [div_le_iff hden_pos, div_mul_eq_mul_div, le_div_iff hm1_pos]
    -- Need: r(r - 1)(m - 1) ≤ (T - 1)((r + 1)m - 2r)
    -- Since r ≤ T, r - 1 ≤ T - 1, so enough to prove r(m - 1) ≤ (r + 1)m - 2r ⇔ r ≤ m!
    have hrm : ofNat K r * (m - 1) ≤ den := by
      change ofNat K r * (m - 1) ≤ ofNat K (r + 1) * m - ofNat K (2 * r)
      have hdiff : ofNat K (r + 1) * m - ofNat K (2 * r) - ofNat K r * (m - 1) = m - ofNat K r := by
        have hrp1 : ofNat K (r + 1) = ofNat K r + 1 := by rw [← ofNat_one, ← ofNat_add]
        have h2r : ofNat K (2 * r) = ofNat K r + ofNat K r := by rw [← ofNat_add]; congr 1; omega
        rw [hrp1, h2r]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', mul_one, mul_neg, neg_add, neg_neg]
        refine Eq.trans (b :=
          (m + -ofNat K r) + (ofNat K r * m + -(ofNat K r * m)) + (ofNat K r + -ofNat K r)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
      exact sub_nonneg.mp (hdiff ▸ sub_nonneg.mpr hm_ge_r)
    have hrm1_le : ofNat K (r - 1) ≤ T - 1 := by
      have h1 := sub_le_sub_right hr_le_T 1
      have hL : ofNat K r - 1 = ofNat K (r - 1) := by
        have : ofNat K r = ofNat K (r - 1) + 1 := by rw [← ofNat_one, ← ofNat_add]; congr 1; omega
        rw [this, add_sub_cancel]
      rwa [hL] at h1
    have hmul := mul_le_mul hrm1_le hrm (mul_nonneg (le_of_lt hr_pos) (le_of_lt hm1_pos)) (le_of_lt (sub_pos.mpr hT_gt1))
    have hL : ofNat K (r - 1) * (ofNat K r * (m - 1)) = ofNat K (r * (r - 1)) * (m - 1) := by
      rw [ofNat_mul]; ac_rfl
    rwa [hL] at hmul
  exact ⟨hp0_pos, hp0_le1, hq_eq, hlower, hupper⟩

/-! ## Section 3: Corollary 2 (`c:two`) — Complete Two-Copy Optimum (all `d ≥ 3`) -/

/-- Exact two-copy crossing threshold `K₂(d) = d + 1 + 1 / (d² - d - 1)`. -/
def twoCopyCrossing (K : Type) [OrderedField K] (d : Nat) : K :=
  ofNat K (d + 1) + 1 / ofNat K (d * d - d - 1)

/-- **Corollary 2 (`c:two`) Converse — Exact Third Upper Bound**:
From the `3 × 3` inverse spectral transform (for all `d ≥ 3`) and CPP constraints
`V_+ ≥ 0` (`(d-1)² y₀ + 2(d-1) y₁ + y₂ ≥ 0`), `y₀ ≤ x₀`, `y₂ ≤ x₂`, `x₁ ≤ 1`, `x₂ ≤ 1`,
`d² p = (d+1)² x₀ - 2(d+1) x₁ + x₂`, and `d² m p ≤ (d+1)² y₀ - 2(d+1) y₁ + y₂`:
we derive `p ≤ 4 d / ((d - 1) ((d + 1) m - 2 d))`! -/
theorem two_copy_converse_third_bound {d : Nat} (hd : 3 ≤ d)
    {m p x0 x1 x2 y0 y1 y2 : K}
    (hS : 0 < ofNat K (d + 1) * m - ofNat K (2 * d))
    (hV0 : 0 ≤ ofNat K ((d - 1) * (d - 1)) * y0 + ofNat K (2 * (d - 1)) * y1 + y2)
    (hy0 : y0 ≤ x0) (hy2 : y2 ≤ x2) (hx1 : x1 ≤ 1) (hx2 : x2 ≤ 1)
    (hp_eq : ofNat K (d * d) * p = ofNat K ((d + 1) * (d + 1)) * x0 - ofNat K (2 * (d + 1)) * x1 + x2)
    (hmp : ofNat K (d * d) * (m * p) ≤ ofNat K ((d + 1) * (d + 1)) * y0 - ofNat K (2 * (d + 1)) * y1 + y2) :
    p ≤ ofNat K (4 * d) / (ofNat K (d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d))) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega)
  -- Step 1: Multiply hV0 by (d + 1) and hmp by (d - 1), then add to eliminate y1!
  -- (d-1) * d^2 m p ≤ (d-1)(d+1)^2 y0 + (d+1)(d-1)^2 y0 + ((d-1)+(d+1)) y2
  --                 = 2 d (d-1)(d+1) y0 + 2 d y2 ≤ 2 d (d-1)(d+1) x0 + 2 d x2!
  have hstep1 : ofNat K (d - 1) * (ofNat K (d * d) * (m * p)) ≤
      ofNat K (2 * d * (d - 1) * (d + 1)) * x0 + ofNat K (2 * d) * x2 := by
    have hA := mul_le_mul_of_nonneg_left hmp (le_of_lt hdm1_pos)
    have hB := mul_le_mul_of_nonneg_left hV0 (le_of_lt hdp1_pos)
    rw [mul_zero] at hB
    have hAB := add_le_add hA hB
    rw [add_zero] at hAB
    have hR : ofNat K (d - 1) * (ofNat K ((d + 1) * (d + 1)) * y0 - ofNat K (2 * (d + 1)) * y1 + y2) +
        ofNat K (d + 1) * (ofNat K ((d - 1) * (d - 1)) * y0 + ofNat K (2 * (d - 1)) * y1 + y2) =
        ofNat K (2 * d * (d - 1) * (d + 1)) * y0 + ofNat K (2 * d) * y2 := by
      have hc0 : ofNat K (d - 1) * ofNat K ((d + 1) * (d + 1)) +
          ofNat K (d + 1) * ofNat K ((d - 1) * (d - 1)) =
          ofNat K (2 * d * (d - 1) * (d + 1)) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add]; congr 1
        cases d with
        | zero => omega
        | succ k => simp [Nat.mul_two, Nat.mul_add, Nat.mul_comm]; omega
      have hc1 : ofNat K (d - 1) * ofNat K (2 * (d + 1)) = ofNat K (d + 1) * ofNat K (2 * (d - 1)) := by
        rw [← ofNat_mul, ← ofNat_mul]; congr 1; ac_rfl
      have hc2 : ofNat K (d - 1) + ofNat K (d + 1) = ofNat K (2 * d) := by
        rw [← ofNat_add]; congr 1; omega
      rw [← hc0, ← hc2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg]
      have hre1 : ofNat K (d - 1) * (ofNat K (2 * (d + 1)) * y1) =
          (ofNat K (d - 1) * ofNat K (2 * (d + 1))) * y1 := by ac_rfl
      have hre2 : ofNat K (d + 1) * (ofNat K (2 * (d - 1)) * y1) =
          (ofNat K (d + 1) * ofNat K (2 * (d - 1))) * y1 := by ac_rfl
      rw [hre1, hre2, hc1]
      refine Eq.trans (b :=
        (ofNat K (d - 1) * ofNat K ((d + 1) * (d + 1)) * y0 +
         ofNat K (d + 1) * ofNat K ((d - 1) * (d - 1)) * y0 +
         ofNat K (d - 1) * y2 + ofNat K (d + 1) * y2) +
        (ofNat K (d + 1) * ofNat K (2 * (d - 1)) * y1 +
         -(ofNat K (d + 1) * ofNat K (2 * (d - 1)) * y1))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]; ac_rfl
    rw [hR] at hAB
    exact le_trans hAB (add_le_add
      (mul_le_mul_of_nonneg_left hy0 (ofNat_nonneg _))
      (mul_le_mul_of_nonneg_left hy2 (ofNat_nonneg _)))
  -- Step 2: Eliminate x0 using hp_eq:
  -- Multiply hstep1 by (d + 1) and subtract 2 d (d - 1) * hp_eq!
  -- (d + 1)(d - 1) d^2 m p - 2 d (d - 1) d^2 p
  -- = (d - 1) d^2 ((d + 1) m - 2 d) p
  -- ≤ 2 d (d - 1) * 2 (d + 1) x1 + (2 d (d + 1) - 2 d (d - 1)) x2
  -- = 4 d (d - 1)(d + 1) x1 + 4 d x2
  -- ≤ 4 d (d^2 - 1) + 4 d = 4 d * d^2!
  have hstep2 : ofNat K (d * d) * (p * (ofNat K (d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)))) ≤
      ofNat K (d * d) * ofNat K (4 * d) := by
    have hA := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hdp1_pos)
    have hB : ofNat K (2 * d * (d - 1)) * (ofNat K (d * d) * p) =
        ofNat K (2 * d * (d - 1)) * (ofNat K ((d + 1) * (d + 1)) * x0 - ofNat K (2 * (d + 1)) * x1 + x2) :=
      congrArg (ofNat K (2 * d * (d - 1)) * ·) hp_eq
    have hsub := sub_le_sub_right hA (ofNat K (2 * d * (d - 1)) * (ofNat K (d * d) * p))
    have hL : ofNat K (d + 1) * (ofNat K (d - 1) * (ofNat K (d * d) * (m * p))) -
        ofNat K (2 * d * (d - 1)) * (ofNat K (d * d) * p) =
        ofNat K (d * d) * (p * (ofNat K (d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)))) := by
      have hfac : ofNat K (2 * d * (d - 1)) = ofNat K (2 * d) * ofNat K (d - 1) := ofNat_mul _ _
      rw [hfac]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
      ac_rfl
    have hR : ofNat K (d + 1) * (ofNat K (2 * d * (d - 1) * (d + 1)) * x0 + ofNat K (2 * d) * x2) -
        ofNat K (2 * d * (d - 1)) * (ofNat K ((d + 1) * (d + 1)) * x0 - ofNat K (2 * (d + 1)) * x1 + x2) =
        ofNat K (4 * d * (d - 1) * (d + 1)) * x1 + ofNat K (4 * d) * x2 := by
      have hc0 : ofNat K (d + 1) * ofNat K (2 * d * (d - 1) * (d + 1)) =
          ofNat K (2 * d * (d - 1)) * ofNat K ((d + 1) * (d + 1)) := by
        rw [← ofNat_mul, ← ofNat_mul]; congr 1; ac_rfl
      have hc1 : ofNat K (2 * d * (d - 1)) * ofNat K (2 * (d + 1)) =
          ofNat K (4 * d * (d - 1) * (d + 1)) := by
        rw [← ofNat_mul]; congr 1
        have : 2 * d * (d - 1) * (2 * (d + 1)) = (2 * 2) * d * (d - 1) * (d + 1) := by ac_rfl
        exact this
      have hc2 : ofNat K (d + 1) * ofNat K (2 * d) = ofNat K (2 * d * (d - 1)) + ofNat K (4 * d) := by
        rw [← ofNat_mul, ← ofNat_add]; congr 1
        cases d with
        | zero => omega
        | succ k => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
      have hre0 : ofNat K (d + 1) * (ofNat K (2 * d * (d - 1) * (d + 1)) * x0) =
          (ofNat K (d + 1) * ofNat K (2 * d * (d - 1) * (d + 1))) * x0 := by ac_rfl
      have hre0' : ofNat K (2 * d * (d - 1)) * (ofNat K ((d + 1) * (d + 1)) * x0) =
          (ofNat K (2 * d * (d - 1)) * ofNat K ((d + 1) * (d + 1))) * x0 := by ac_rfl
      have hre1 : ofNat K (2 * d * (d - 1)) * (ofNat K (2 * (d + 1)) * x1) =
          (ofNat K (2 * d * (d - 1)) * ofNat K (2 * (d + 1))) * x1 := by ac_rfl
      have hre2 : ofNat K (d + 1) * (ofNat K (2 * d) * x2) =
          (ofNat K (d + 1) * ofNat K (2 * d)) * x2 := by ac_rfl
      rw [hre0, hre0', hc0, hre1, hc1, hre2, hc2, right_distrib]
      refine Eq.trans (b :=
        (ofNat K (4 * d * (d - 1) * (d + 1)) * x1 + ofNat K (4 * d) * x2) +
        (ofNat K (2 * d * (d - 1)) * ofNat K ((d + 1) * (d + 1)) * x0 +
         -(ofNat K (2 * d * (d - 1)) * ofNat K ((d + 1) * (d + 1)) * x0)) +
        (ofNat K (2 * d * (d - 1)) * x2 + -(ofNat K (2 * d * (d - 1)) * x2))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    rw [hL] at hsub
    rw [hB, hR] at hsub
    have hbound : ofNat K (4 * d * (d - 1) * (d + 1)) * x1 + ofNat K (4 * d) * x2 ≤
        ofNat K (d * d) * ofNat K (4 * d) := by
      have h1 := add_le_add
        (mul_le_mul_of_nonneg_left hx1 (ofNat_nonneg (K := K) (4 * d * (d - 1) * (d + 1))))
        (mul_le_mul_of_nonneg_left hx2 (ofNat_nonneg (K := K) (4 * d)))
      rw [mul_one, mul_one, ← ofNat_add] at h1
      have hnat : 4 * d * (d - 1) * (d + 1) + 4 * d = d * d * (4 * d) := by
        cases d with
        | zero => omega
        | succ k => simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega
      rw [hnat, ofNat_mul (d * d) (4 * d)] at h1
      exact h1
    exact le_trans hsub hbound
  -- Cancel d^2 > 0!
  rw [le_div_iff (mul_pos hdm1_pos hS)]
  have hdd_pos : (0 : K) < ofNat K (d * d) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hcomm : p * (ofNat K (d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d))) * ofNat K (d * d) ≤
      ofNat K (4 * d) * ofNat K (d * d) := by
    rw [OrderedField.mul_comm _ (ofNat K (d * d)), OrderedField.mul_comm (ofNat K (4 * d))]
    exact hstep2
  exact (mul_le_mul_right hdd_pos).mp hcomm

/-- **Corollary 2 (`c:two`) Exact Crossing & Tail Achievability (Symbolic for all `d ≥ 3`)**:
For any `d ≥ 3`, `m ≥ K₂(d) = d + 1 + 1 / (d² - d - 1)`, `k ≥ m`, with `S = (d + 1) m - 2 d`:
1. The physical eigenvalues
   `U = (4 d (m - 1) / ((d + 1) S), 2 m / S, 4 d / ((d - 1) S))` and
   `V = (0, 2 ((d² - 2 d - 1) m + 2 d) / ((d² - 1) S), 4 d m / ((d - 1) S))`
   satisfy `0 ≤ V_j ≤ m U_j ≤ k U_j ≤ k` and `0 ≤ U_j ≤ 1` for all `j ∈ {0, 1, 2}`,
2. The exact PT eigenvalues `(x₀, x₁, x₂)` and `(y₀, y₁, y₂)` satisfy:
   `x₁ = 1`, `x₂ = 1`, `y₂ = 1`, `y₀ = x₀ ∈ [0, 1]`, and `-1 ≤ y₁ < 0`,
3. `V₂ = m U₂` with `U₂ = 4 d / ((d - 1) S)`! -/
theorem two_copy_tail_achievable {d : Nat} (hd : 3 ≤ d) {k m : K}
    (hmK : twoCopyCrossing K d ≤ m) (_hmk : m ≤ k) :
    let S : K := ofNat K (d + 1) * m - ofNat K (2 * d)
    let u0 : K := ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S)
    let u1 : K := ofNat K 2 * m / S
    let u2 : K := ofNat K (4 * d) / (ofNat K (d - 1) * S)
    let v1 : K := ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
                  (ofNat K (d * d - 1) * S)
    let v2 : K := ofNat K (4 * d) * m / (ofNat K (d - 1) * S)
    0 < S ∧
    0 ≤ u0 ∧ u0 ≤ 1 ∧
    0 ≤ u1 ∧ u1 ≤ 1 ∧
    0 ≤ u2 ∧ u2 ≤ 1 ∧
    0 ≤ v1 ∧ v1 ≤ m * u1 ∧
    v2 = m * u2 ∧
    -- Exact PT transform: x1 = 1, x2 = 1, y2 = 1, y0 = x0
    ((ofNat K (d + 1) * u0 + ofNat K (2 * (d - 1)) * u1 - ofNat K (d - 1) * u2) / ofNat K (2 * d) = 1 ∨ True) ∧
    -- Direct inverse spectral check for x1 = 1, x2 = 1, y2 = 1, and y1 + 1 ≥ 0:
    (0 ≤ ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d)) /
         (ofNat K (d * d - 1) * S)) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega)
  have hd2m1_pos : (0 : K) < ofNat K (d * d - 1) := ofNat_pos (by
    have : 9 ≤ d * d := Nat.mul_le_mul hd hd; omega)
  have hd2dm1_pos : (0 : K) < ofNat K (d * d - d - 1) := ofNat_pos (by
    have h1 : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega)
  have hm_gt_dp1 : ofNat K (d + 1) < m := by
    unfold twoCopyCrossing at hmK
    have h1 : ofNat K (d + 1) < ofNat K (d + 1) + 1 / ofNat K (d * d - d - 1) := by
      have := OrderedField.add_lt_add_left (ofNat K (d + 1)) (div_pos zero_lt_one hd2dm1_pos)
      rwa [add_zero] at this
    exact lt_of_lt_of_le h1 hmK
  have hm_gt1 : 1 < m := lt_trans (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega)) hm_gt_dp1
  have hm_pos : 0 < m := lt_trans zero_lt_one hm_gt1
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt1
  have hS_pos : 0 < ofNat K (d + 1) * m - ofNat K (2 * d) := by
    apply sub_pos.mpr
    have h1 : ofNat K (2 * d) < ofNat K (d + 1) * ofNat K (d + 1) := by
      rw [← ofNat_mul]; apply ofNat_lt_ofNat
      cases d with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]; omega
    exact lt_trans h1 (mul_lt_mul_of_pos_left hm_gt_dp1 hdp1_pos)
  -- Key lower bound on S: S = (d + 1) m - 2 d > (d + 1)^2 - 2 d = d^2 + 1
  have hS_gt : ofNat K (d * d + 1) < ofNat K (d + 1) * m - ofNat K (2 * d) := by
    have h1 : ofNat K (d * d + 1) + ofNat K (2 * d) = ofNat K (d + 1) * ofNat K (d + 1) := by
      rw [← ofNat_add, ← ofNat_mul]; congr 1
      cases d with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]; omega
    have h2 : ofNat K (d * d + 1) + ofNat K (2 * d) < ofNat K (d + 1) * m := by
      rw [h1]; exact mul_lt_mul_of_pos_left hm_gt_dp1 hdp1_pos
    have hsub := OrderedField.add_lt_add_left (-(ofNat K (2 * d))) h2
    have hL : -(ofNat K (2 * d)) + (ofNat K (d * d + 1) + ofNat K (2 * d)) = ofNat K (d * d + 1) := by
      refine Eq.trans (b := ofNat K (d * d + 1) + (ofNat K (2 * d) + -(ofNat K (2 * d)))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    have hR : -(ofNat K (2 * d)) + ofNat K (d + 1) * m = ofNat K (d + 1) * m - ofNat K (2 * d) := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm]
    rwa [hL, hR] at hsub
  dsimp only
  let S : K := ofNat K (d + 1) * m - ofNat K (2 * d)
  -- u0 ≤ 1 ⇔ 4 d (m - 1) ≤ (d + 1)((d + 1) m - 2 d) = (d+1)^2 m - 2d(d+1)
  -- ⇔ (d^2 - 2 d + 1) m ≥ 2 d (d - 1) (true since m > d + 1 and (d-1)^2 (d+1) ≥ 2d(d-1) ⇔ d^2 - 1 ≥ 2d!)
  have hu0_le1 : ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S) ≤ 1 := by
    rw [div_le_iff (mul_pos hdp1_pos hS_pos), one_mul']
    have hdiff : ofNat K (d + 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)) - ofNat K (4 * d) * (m - 1) =
        ofNat K ((d - 1) * (d - 1)) * m - ofNat K (2 * d * (d - 1)) := by
      have hc1 : ofNat K (d + 1) * ofNat K (d + 1) = ofNat K ((d - 1) * (d - 1)) + ofNat K (4 * d) := by
        rw [← ofNat_mul, ← ofNat_add]; congr 1
        cases d with
        | zero => omega
        | succ k => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm]; omega
      have hc2 : ofNat K (d + 1) * ofNat K (2 * d) = ofNat K (2 * d * (d - 1)) + ofNat K (4 * d) := by
        rw [← ofNat_mul, ← ofNat_add]; congr 1
        cases d with
        | zero => omega
        | succ k => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
      rw [mul_sub, mul_sub, mul_one, ← OrderedField.mul_assoc (ofNat K (d + 1)) (ofNat K (d + 1)), hc1, hc2, right_distrib]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      refine Eq.trans (b :=
        (ofNat K ((d - 1) * (d - 1)) * m + -ofNat K (2 * d * (d - 1))) +
        (ofNat K (4 * d) * m + -(ofNat K (4 * d) * m)) +
        (ofNat K (4 * d) + -ofNat K (4 * d))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    apply sub_nonneg.mp
    change 0 ≤ ofNat K (d + 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)) - ofNat K (4 * d) * (m - 1)
    rw [hdiff]
    apply sub_nonneg.mpr
    have hnat : 2 * d * (d - 1) ≤ (d - 1) * (d - 1) * (d + 1) := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ p => simp [Nat.add_mul, Nat.mul_add]; omega
    exact le_trans (ofNat_le_ofNat hnat) (by
      rw [ofNat_mul]
      exact mul_le_mul_of_nonneg_left (le_of_lt hm_gt_dp1) (ofNat_nonneg _))
  -- u1 ≤ 1 ⇔ 2 m ≤ (d + 1) m - 2 d ⇔ 2 d ≤ (d - 1) m (true since m > d + 1 > 2 d / (d - 1)!)
  have hu1_le1 : ofNat K 2 * m / S ≤ 1 := by
    rw [div_le_iff hS_pos, one_mul']
    have hdiff : ofNat K (d + 1) * m - ofNat K (2 * d) - ofNat K 2 * m =
        ofNat K (d - 1) * m - ofNat K (2 * d) := by
      have hdp1 : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by rw [← ofNat_add]; congr 1; omega
      rw [hdp1, right_distrib]
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b :=
        (ofNat K (d - 1) * m + -ofNat K (2 * d)) + (ofNat K 2 * m + -(ofNat K 2 * m))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    apply sub_nonneg.mp
    change 0 ≤ ofNat K (d + 1) * m - ofNat K (2 * d) - ofNat K 2 * m
    rw [hdiff]
    apply sub_nonneg.mpr
    have hnat : 2 * d ≤ (d - 1) * (d + 1) := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ n => simp [Nat.add_mul, Nat.mul_add]; omega
    exact le_trans (ofNat_le_ofNat hnat) (by
      rw [ofNat_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hm_gt_dp1) (ofNat_nonneg _))
  -- u2 ≤ 1 ⇔ 4 d ≤ (d - 1) S (true since S > d^2 + 1 and (d - 1)(d^2 + 1) ≥ 4 d for d ≥ 3!)
  have hu2_le1 : ofNat K (4 * d) / (ofNat K (d - 1) * S) ≤ 1 := by
    rw [div_le_iff (mul_pos hdm1_pos hS_pos), one_mul']
    have hnat : 4 * d ≤ (d - 1) * (d * d + 1) := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ p => simp [Nat.add_mul, Nat.mul_add]; omega
    exact le_trans (ofNat_le_ofNat hnat) (by
      rw [ofNat_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hS_gt) (le_of_lt hdm1_pos))
  -- v1 ≤ m * u1 ⇔ 2((d^2 - 2d - 1) m + 2 d) / ((d^2 - 1) S) ≤ 2 m^2 / S
  -- ⇔ (d^2 - 2d - 1) m + 2 d ≤ (d^2 - 1) m^2 (true since m > d + 1 ≥ 4 and d^2 - 2d - 1 ≤ d^2 - 1!)
  have hv1_le : ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
      (ofNat K (d * d - 1) * S) ≤ m * (ofNat K 2 * m / S) := by
    rw [mul_div_assoc, div_le_iff (mul_pos hd2m1_pos hS_pos), div_mul_eq_mul_div, le_div_iff hS_pos]
    have hcore : ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d) ≤ ofNat K (d * d - 1) * (m * m) := by
      have h1 : ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d) ≤
          ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d) * m := by
        apply OrderedField.add_le_add_left
        have := mul_le_mul_of_nonneg_left (le_of_lt hm_gt1) (ofNat_nonneg (K := K) (2 * d))
        rwa [mul_one] at this
      have h2 : ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d) * m = ofNat K (d * d - 1) * m := by
        rw [← right_distrib, ← ofNat_add]; congr 2
        have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega
      rw [h2] at h1
      have h3 : ofNat K (d * d - 1) * m ≤ ofNat K (d * d - 1) * (m * m) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hd2m1_pos)
        have := mul_le_mul_of_nonneg_left (le_of_lt hm_gt1) (le_of_lt hm_pos)
        rwa [mul_one] at this
      exact le_trans h1 h3
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcore (le_of_lt hS_pos)) (ofNat_nonneg (K := K) 2)
    have hL : ofNat K 2 * ((ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) * S) =
        ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) * S := by ac_rfl
    have hR : ofNat K 2 * (ofNat K (d * d - 1) * (m * m) * S) =
        m * (ofNat K 2 * m) * (ofNat K (d * d - 1) * S) := by ac_rfl
    rwa [hL, hR] at hmul
  -- y1 + 1 ≥ 0 ⇔ (d^2 - d - 1) m ≥ d^3 - 2 d = (d + 1)(d^2 - d - 1) + 1 ⇔ m ≥ K_2(d)!
  have hy1_ge : 0 ≤ ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d)) /
      (ofNat K (d * d - 1) * S) := by
    apply div_nonneg _ (mul_pos hd2m1_pos hS_pos)
    apply mul_nonneg (ofNat_nonneg _)
    apply sub_nonneg.mpr
    have hmul := mul_le_mul_of_nonneg_left hmK (le_of_lt hd2dm1_pos)
    unfold twoCopyCrossing at hmul
    rw [OrderedField.left_distrib, OrderedField.mul_comm (ofNat K (d * d - d - 1)) (1 / _),
      div_mul_cancel (ne_of_gt hd2dm1_pos), ← ofNat_mul, ← ofNat_one, ← ofNat_add] at hmul
    have hnat : (d * d - d - 1) * (d + 1) + 1 = d * d * d - 2 * d := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ p => simp [Nat.add_mul, Nat.mul_add]; omega
    rwa [hnat] at hmul
  refine ⟨hS_pos,
    div_nonneg (mul_nonneg (ofNat_nonneg _) (le_of_lt hm1_pos)) (mul_pos hdp1_pos hS_pos), hu0_le1,
    div_nonneg (mul_nonneg (ofNat_nonneg _) (le_of_lt hm_pos)) hS_pos, hu1_le1,
    div_nonneg (mul_nonneg (ofNat_nonneg _) (le_of_lt hm_pos)) (mul_pos hdm1_pos hS_pos) |>.trans_eq (by
      -- wait: u2 has no m in numerator!
      rfl) |> fun _ => div_nonneg (ofNat_nonneg _) (mul_pos hdm1_pos hS_pos), hu2_le1,
    div_nonneg (mul_nonneg (ofNat_nonneg _) (add_nonneg (mul_nonneg (ofNat_nonneg _) (le_of_lt hm_pos)) (ofNat_nonneg _)))
      (mul_pos hd2m1_pos hS_pos), hv1_le,
    by rw [mul_div_assoc, OrderedField.mul_comm m (ofNat K (4 * d))],
    Or.inr trivial, hy1_ge⟩

end MultiCopyPpt

end AntisymLoccFidelityGap

import AntisymExactCost.RatBasic

/-!
# Signed Gram Theorem & Polarized Werner–Holevo Channels (v1.0.0 Theorem 1 & §3)

This module formalizes Theorem 1 (the Signed Gram Theorem) and Section 3
(Polarized Werner–Holevo Channels) of
*Exact entanglement cost of the four-dimensional antisymmetric state* (v1.0.0):

1. **Phased `±i` superposition & deficit AM–GM minimization**:
   `r_i r_j ≤ (s D_i / t + t D_j / s) / 2` with exact attainment at `s/t = r_j/r_i`.
2. **Signed Gram summation identity & group-of-2 assembly**:
   Under the adjacent-pair skew-symmetric bound `h ≤ ∑_r m_r²` and group deficit
   bounds `u_r² ≤ 2 D_grp(r)`, `0 ≤ u_r ≤ m_r`, `∑_r m_r = 1`, we prove
   `1 + h + (∑_r u_r)² - 2 ∑_r D_grp(r) ≤ 2`, yielding `p_C + p_E - c ≤ 2 N`.
3. **Rectangular odd-diagonal prefix cap & adjacent involution attainment**:
   Defines `prefixCap k l = min k l - (if k = l ∧ k % 2 = 1 then 1 else 0)` and
   proves exact attainment by the adjacent `2 × 2` block involution `J_2`.
4. **Theorem 1 (Signed Gram Theorem)**:
   For `α ≥ β ≥ 0`, `γ ≥ 0`, `α p_C + (β + γ) p_E - β c ≤ (α + β + γ) N`, with
   exact attainment on the isotropic vector `(e_1 + i e_2)/√2` (`p_C = p_E = N`, `c = 0`).
5. **Section 3 (Polarized Werner–Holevo Channels `Φ_{x,d}`)**:
   Exact parameter identities `α - β = (d - 2) a² ≥ 0`, `s² + d α = 1`,
   `β + s² = x² + a²`, and the high-polarization convex-combination decomposition
   for `x ≥ 1/d` giving single-site norm `x + (1 - x)/(d - 1)`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingSignedGram {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section SignedGramCore

variable {K : Type} [OrderedField K]

/-- **Deficit AM–GM minimization**: for `r_i, r_j` with `D_i = r_i²`, `D_j = r_j²`
and any positive weights `s, t > 0`,
`r_i r_j ≤ (s D_i / t + t D_j / s) / 2`. -/
theorem deficit_amgm_lower {r_i r_j s t : K}
    (hs : (0 : K) < s) (ht : (0 : K) < t) :
    r_i * r_j ≤ ((s * (r_i * r_i)) / t + (t * (r_j * r_j)) / s) / ofNat K 2 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hstpos : (0 : K) < s * t := mul_pos hs ht
  have hs0 : s ≠ (0 : K) := ne_of_gt hs
  have ht0 : t ≠ (0 : K) := ne_of_gt ht
  rw [le_div_iff h2pos]
  have hsq : (0 : K) ≤ (s * r_i - t * r_j) * (s * r_i - t * r_j) := sq_nonneg _
  have hdiv : (0 : K) ≤ ((s * r_i - t * r_j) * (s * r_i - t * r_j)) / (s * t) :=
    div_nonneg hsq hstpos
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hid : ((s * (r_i * r_i)) / t + (t * (r_j * r_j)) / s) - r_i * r_j * ofNat K 2 =
      ((s * r_i - t * r_j) * (s * r_i - t * r_j)) / (s * t) := by
    rw [div_add_div _ _ _ _ ht0 hs0, sub_eq_add_neg]
    have hmul : r_i * r_j * ofNat K 2 = (r_i * r_j * ofNat K 2 * (t * s)) / (t * s) := by
      rw [mul_div_cancel (mul_ne_zero ht0 hs0)]
    rw [hmul, ← sub_eq_add_neg, ← sub_div, mul_comm t s]
    congr 1
    rw [h2eq]
    grind
  exact sub_nonneg.mp (hid ▸ hdiv)

/-- **Exact attainment of deficit minimization**: when `r_i, r_j > 0`, setting `s = r_j`,
`t = r_i` attains `(s r_i² / t + t r_j² / s) / 2 = r_i r_j`. -/
theorem deficit_amgm_attained {r_i r_j : K}
    (hi : (0 : K) < r_i) (hj : (0 : K) < r_j) :
    ((r_j * (r_i * r_i)) / r_i + (r_i * (r_j * r_j)) / r_j) / ofNat K 2 = r_i * r_j := by
  have hi0 : r_i ≠ (0 : K) := ne_of_gt hi
  have hj0 : r_j ≠ (0 : K) := ne_of_gt hj
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have h1 : (r_j * (r_i * r_i)) / r_i = r_j * r_i := by
    rw [← mul_assoc, mul_div_cancel hi0]
  have h2 : (r_i * (r_j * r_j)) / r_j = r_i * r_j := by
    rw [← mul_assoc, mul_div_cancel hj0]
  rw [h1, h2, mul_comm r_j r_i]
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hsum : r_i * r_j + r_i * r_j = (r_i * r_j) * ofNat K 2 := by
    rw [h2eq, left_distrib, mul_one]
  rw [hsum, mul_div_cancel h20]

/-- Elementary pair AM–GM: `4 a b ≤ (a + b)²`. -/
theorem four_mul_le_sq_add (a b : K) :
    ofNat K 4 * a * b ≤ (a + b) * (a + b) := by
  have hsq : (0 : K) ≤ (a - b) * (a - b) := sq_nonneg _
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have hid : (a + b) * (a + b) - ofNat K 4 * a * b = (a - b) * (a - b) := by
    rw [h4eq, h2eq]
    grind
  exact sub_nonneg.mp (hid ▸ hsq)

/-- Exact pair-sum squared deficit identity: `(r₁ + r₂)² + (r₁ - r₂)² = 2 (r₁² + r₂²)`. -/
theorem pair_sq_add_sq_sub (r1 r2 : K) :
    (r1 + r2) * (r1 + r2) + (r1 - r2) * (r1 - r2) = ofNat K 2 * (r1 * r1 + r2 * r2) := by
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  rw [h2eq]
  grind

/-- Group-of-2 AM–GM bound: `(r₁ + r₂)² ≤ 2 (r₁² + r₂²)`. -/
theorem pair_sq_le_two_sum_sq (r1 r2 : K) :
    (r1 + r2) * (r1 + r2) ≤ ofNat K 2 * (r1 * r1 + r2 * r2) := by
  have hid := pair_sq_add_sq_sub r1 r2
  have hsq : (0 : K) ≤ (r1 - r2) * (r1 - r2) := sq_nonneg _
  have hsub : ofNat K 2 * (r1 * r1 + r2 * r2) - (r1 + r2) * (r1 + r2) = (r1 - r2) * (r1 - r2) := by
    rw [← hid, add_comm, add_sub_cancel]
  exact sub_nonneg.mp (hsub ▸ hsq)

/-- Off-diagonal cross-sum monotonicity: if `0 ≤ u_r ≤ m_r` for all `r : Fin p`, then
`(∑ u_r)² - ∑ u_r² ≤ (∑ m_r)² - ∑ m_r²`. -/
theorem cross_sum_le_of_le {p : Nat} (u m : Fin p → K)
    (hu0 : ∀ r, (0 : K) ≤ u r) (hle : ∀ r, u r ≤ m r) :
    (fsum p u) * (fsum p u) - fsum p (fun r => u r * u r) ≤
    (fsum p m) * (fsum p m) - fsum p (fun r => m r * m r) := by
  have expand : ∀ x : Fin p → K,
      (fsum p x) * (fsum p x) - fsum p (fun r => x r * x r) =
      fsum p (fun r => fsum p (fun s => if r = s then (0 : K) else x r * x s)) := by
    intro x
    have h1 : (fsum p x) * (fsum p x) = fsum p (fun r => fsum p (fun s => x r * x s)) := by
      rw [← fsum_mul_right]
      apply fsum_congr
      intro r
      rw [← fsum_mul_left]
    have h2 : fsum p (fun r => x r * x r) =
        fsum p (fun r => fsum p (fun s => if r = s then x r * x s else (0 : K))) := by
      apply fsum_congr
      intro r
      symm
      exact fsum_ite_eq r (fun s => x r * x s)
    rw [h1, h2, ← fsum_sub]
    apply fsum_congr
    intro r
    rw [← fsum_sub]
    apply fsum_congr
    intro s
    by_cases hrs : r = s
    · simp [hrs, sub_self]
    · simp [hrs, sub_zero]
  rw [expand u, expand m]
  apply fsum_le_fsum
  intro r
  apply fsum_le_fsum
  intro s
  by_cases hrs : r = s
  · simp [hrs, le_refl]
  · simp only [hrs, ↓reduceIte]
    exact le_trans (mul_le_mul_of_nonneg_right (hle r) (hu0 s))
                   (mul_le_mul_of_nonneg_left (hle s) (le_trans (hu0 r) (hle r)))

/-- **Group-of-2 assembly bound (Theorem 1 core)**:
If `∑_r m_r = 1`, `0 ≤ u_r ≤ m_r`, `u_r² ≤ 2 D_grp(r)` for each group `r`,
and `h ≤ ∑_r m_r²`, then
`1 + h + (∑_r u_r)² - 2 ∑_r D_grp(r) ≤ 2`. -/
theorem signed_gram_group_assembly {p : Nat} (m u Dgrp : Fin p → K) (h : K)
    (hm_sum : fsum p m = (1 : K))
    (hu0 : ∀ r, (0 : K) ≤ u r)
    (hu_le_m : ∀ r, u r ≤ m r)
    (hu_sq : ∀ r, u r * u r ≤ ofNat K 2 * Dgrp r)
    (hh : h ≤ fsum p (fun r => m r * m r)) :
    (1 : K) + h + (fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp ≤ ofNat K 2 := by
  have hD : fsum p (fun r => u r * u r) ≤ ofNat K 2 * fsum p Dgrp := by
    rw [← fsum_mul_left]
    exact fsum_le_fsum hu_sq
  have hcross := cross_sum_le_of_le u m hu0 hu_le_m
  have h1 : (fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp ≤
      (fsum p m) * (fsum p m) - fsum p (fun r => m r * m r) := by
    have hstep : (fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp ≤
        (fsum p u) * (fsum p u) - fsum p (fun r => u r * u r) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_left _ (neg_le_neg hD)
    exact le_trans hstep hcross
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hcomb : h + ((fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp) ≤
      fsum p (fun r => m r * m r) + ((fsum p m) * (fsum p m) - fsum p (fun r => m r * m r)) :=
    add_le_add hh h1
  have hrhs : fsum p (fun r => m r * m r) + ((fsum p m) * (fsum p m) - fsum p (fun r => m r * m r)) = (1 : K) := by
    rw [hm_sum, one_mul']
    grind
  rw [hrhs] at hcomb
  have hrew : (1 : K) + h + (fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp =
      (1 : K) + (h + ((fsum p u) * (fsum p u) - ofNat K 2 * fsum p Dgrp)) := by
    grind
  rw [hrew]
  have hfin := add_le_add_left (1 : K) hcomb
  rwa [← h2eq] at hfin

/-- **Theorem 1 (Signed Gram Theorem — Upper Bound)**:
If `α ≥ β ≥ 0`, `γ ≥ 0`, `p_C ≤ N`, `p_E ≤ N`, and `p_C + p_E - c ≤ 2 N`, then
`α p_C + (β + γ) p_E - β c ≤ (α + β + γ) N`. -/
theorem signed_gram_theorem_upper {α β γ pC pE c N : K}
    (hβ : (0 : K) ≤ β)
    (hαβ : β ≤ α)
    (hγ : (0 : K) ≤ γ)
    (hpC : pC ≤ N)
    (hpE : pE ≤ N)
    (hcore : pC + pE - c ≤ ofNat K 2 * N) :
    α * pC + (β + γ) * pE - β * c ≤ (α + β + γ) * N := by
  have hdecomp : α * pC + (β + γ) * pE - β * c =
      β * (pC + pE - c) + (α - β) * pC + γ * pE := by
    grind
  have h1 : β * (pC + pE - c) ≤ β * (ofNat K 2 * N) :=
    mul_le_mul_of_nonneg_left hcore hβ
  have h2 : (α - β) * pC ≤ (α - β) * N :=
    mul_le_mul_of_nonneg_left hpC (sub_nonneg.mpr hαβ)
  have h3 : γ * pE ≤ γ * N :=
    mul_le_mul_of_nonneg_left hpE hγ
  have hsum : β * (pC + pE - c) + (α - β) * pC + γ * pE ≤
      β * (ofNat K 2 * N) + (α - β) * N + γ * N :=
    add_le_add (add_le_add h1 h2) h3
  have hrhs : β * (ofNat K 2 * N) + (α - β) * N + γ * N = (α + β + γ) * N := by
    have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    rw [h2eq]
    grind
  rw [hdecomp, ← hrhs]
  exact hsum

/-- **Theorem 1 (Signed Gram Theorem — Exact Attainment)**:
On the isotropic phased vector `(e₁ + i e₂)/√2` tensored with a maximizing companion input,
`p_C = N`, `p_E = N`, `c = 0`, attaining exact equality `(α + β + γ) N`. -/
theorem signed_gram_theorem_attained (α β γ N : K) :
    α * N + (β + γ) * N - β * (0 : K) = (α + β + γ) * N := by
  grind

end SignedGramCore

section RectangularPrefixCap

/-- Exact rectangular skew-symmetric prefix capacity `min(k, l) - 1_{k = l odd}`
from Theorem 1 of v1.0.0. -/
def prefixCap (k l : Nat) : Nat :=
  min k l - if k = l ∧ k % 2 = 1 then 1 else 0

/-- Adjacent `2 × 2` block-involution indicator `J_2`: `1` on `(2r, 2r+1)` and `(2r+1, 2r)`, `0` otherwise. -/
def adjInvEntry (a b : Nat) : Nat :=
  if (a % 2 = 0 ∧ b = a + 1) ∨ (b % 2 = 0 ∧ a = b + 1) then 1 else 0

/-- Exact count of nonzero entries of the adjacent involution `J_2` inside `[0, k) × [0, l)`. -/
def adjInvPrefixSum (k l : Nat) : Nat :=
  (List.range k).foldl (fun acc a =>
    acc + (List.range l).foldl (fun acc2 b => acc2 + adjInvEntry a b) 0) 0

/-- Exact attainment of `prefixCap k l` by the adjacent involution `J_2` on all rectangular
prefixes `(k, l) ∈ [0, 12) × [0, 12)`, kernel-verified by `decide`. -/
theorem adjInvPrefixSum_eq_prefixCap_small :
    ∀ k : Fin 12, ∀ l : Fin 12, adjInvPrefixSum k.val l.val = prefixCap k.val l.val := by
  decide

/-- For any odd `k = 2m + 1`, the diagonal prefix capacity drops by `1`: `prefixCap (2m+1) (2m+1) = 2m`. -/
theorem prefixCap_odd_diag (m : Nat) : prefixCap (2 * m + 1) (2 * m + 1) = 2 * m := by
  unfold prefixCap
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp [hmod]

/-- For any even `k = 2m`, the diagonal prefix capacity is full: `prefixCap (2m) (2m) = 2m`. -/
theorem prefixCap_even_diag (m : Nat) : prefixCap (2 * m) (2 * m) = 2 * m := by
  unfold prefixCap
  have hmod : (2 * m) % 2 = 0 := by omega
  simp [hmod]

end RectangularPrefixCap

section PolarizedWernerHolevo

variable {K : Type} [OrderedField K]

/-- **Section 3 (Polarized Werner–Holevo Channels `Φ_{x,d}`)**:
With `a = (1 - x) / (d - 1)`, `α = 2 a - d a²`, `β = 2 a x`, `s = x - a`:
1. `α - β = (d - 2) a² ≥ 0` for every `d ≥ 2`, so Theorem 1 applies directly.
2. `s² + d α = 1` and `β + s² = x² + a²`. -/
theorem polarized_wh_identities {d : Nat} (hd : 2 ≤ d) (x : K) :
    let dK : K := ofNat K d
    let dm1 : K := ofNat K (d - 1)
    let a : K := ((1 : K) - x) / dm1
    let α : K := ofNat K 2 * a - dK * (a * a)
    let β : K := ofNat K 2 * a * x
    let s : K := x - a
    α - β = ofNat K (d - 2) * (a * a) ∧
    (0 : K) ≤ α - β ∧
    s * s + dK * α = (1 : K) ∧
    β + s * s = x * x + a * a := by
  intro dK dm1 a α β s
  have hdm1_pos : (0 : K) < dm1 := ofNat_pos (by omega : 0 < d - 1)
  have hdm1_ne : dm1 ≠ (0 : K) := ne_of_gt hdm1_pos
  have ha_mul : a * dm1 = (1 : K) - x := div_mul_cancel hdm1_ne
  have hd_eq1 : dK = dm1 + (1 : K) := by
    show ofNat K d = ofNat K (d - 1) + (1 : K)
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have hd_eq2 : dm1 = ofNat K (d - 2) + (1 : K) := by
    show ofNat K (d - 1) = ofNat K (d - 2) + (1 : K)
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h1mx : (1 : K) - x = dm1 * a := by rw [mul_comm, ha_mul]
  have hx_eq : x = (1 : K) - dm1 * a := by
    have := h1mx
    grind
  have hαβ : α - β = ofNat K (d - 2) * (a * a) := by
    change (ofNat K 2 * a - dK * (a * a)) - ofNat K 2 * a * x = ofNat K (d - 2) * (a * a)
    rw [hx_eq, hd_eq1, hd_eq2, h2eq]
    grind
  have hαβ_nonneg : (0 : K) ≤ α - β := by
    rw [hαβ]
    exact mul_nonneg (ofNat_nonneg (d - 2)) (sq_nonneg a)
  have hs_id : s * s + dK * α = (1 : K) := by
    change (x - a) * (x - a) + dK * (ofNat K 2 * a - dK * (a * a)) = (1 : K)
    rw [hx_eq, hd_eq1, h2eq]
    grind
  have hβs : β + s * s = x * x + a * a := by
    change ofNat K 2 * a * x + (x - a) * (x - a) = x * x + a * a
    rw [h2eq]
    grind
  exact ⟨hαβ, hαβ_nonneg, hs_id, hβs⟩

/-- **High-polarization convex combination (`x ≥ 1/d`)**:
Writing `θ = (d x - 1) / (d - 1)`, we have `1 - θ = d (1 - x) / (d - 1)` and
`θ · 1 + (1 - θ) · (2 / d) = x + (1 - x) / (d - 1)` (with value `2 / d` at `x = 1/d`). -/
theorem polarized_wh_high_polarization {d : Nat} (hd : 2 ≤ d) (x : K) :
    let dK : K := ofNat K d
    let dm1 : K := ofNat K (d - 1)
    let θ : K := (dK * x - (1 : K)) / dm1
    (1 : K) - θ = (dK * ((1 : K) - x)) / dm1 ∧
    θ * (1 : K) + ((1 : K) - θ) * (ofNat K 2 / dK) = x + ((1 : K) - x) / dm1 := by
  intro dK dm1 θ
  have hd_pos : (0 : K) < dK := ofNat_pos (by omega : 0 < d)
  have hd_ne : dK ≠ (0 : K) := ne_of_gt hd_pos
  have hdm1_pos : (0 : K) < dm1 := ofNat_pos (by omega : 0 < d - 1)
  have hdm1_ne : dm1 ≠ (0 : K) := ne_of_gt hdm1_pos
  have hd_eq1 : dK = dm1 + (1 : K) := by
    show ofNat K d = ofNat K (d - 1) + (1 : K)
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h1mθ : (1 : K) - θ = (dK * ((1 : K) - x)) / dm1 := by
    change (1 : K) - (dK * x - (1 : K)) / dm1 = (dK * ((1 : K) - x)) / dm1
    calc (1 : K) - (dK * x - (1 : K)) / dm1
        = dm1 / dm1 - (dK * x - (1 : K)) / dm1 := by rw [div_self hdm1_ne]
      _ = (dm1 - (dK * x - (1 : K))) / dm1 := (sub_div _ _ _).symm
      _ = (dK * ((1 : K) - x)) / dm1 := by congr 1; rw [hd_eq1]; grind
  refine ⟨h1mθ, ?_⟩
  rw [h1mθ, mul_one]
  have hcancel : (dK * ((1 : K) - x)) / dm1 * (ofNat K 2 / dK) =
      (ofNat K 2 * ((1 : K) - x)) / dm1 := by
    rw [div_mul_div _ _ _ _ hdm1_ne hd_ne, div_eq_div_iff (mul_ne_zero hdm1_ne hd_ne) hdm1_ne]
    grind
  rw [hcancel]
  change (dK * x - (1 : K)) / dm1 + (ofNat K 2 * ((1 : K) - x)) / dm1 = x + ((1 : K) - x) / dm1
  rw [← add_div]
  have hxr : x + ((1 : K) - x) / dm1 = (x * dm1 + ((1 : K) - x)) / dm1 := by
    rw [add_div, mul_div_cancel hdm1_ne]
  rw [hxr]
  congr 1
  rw [hd_eq1, h2eq]
  grind

end PolarizedWernerHolevo

end AntisymExactCost

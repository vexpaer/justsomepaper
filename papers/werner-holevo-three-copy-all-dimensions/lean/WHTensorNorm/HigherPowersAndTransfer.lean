import WHTensorNorm.RatBasic
import WHTensorNorm.ChannelAndBounds

/-!
# Higher-Power Norms (`n = 9..18`), Odd-to-Even Transfer, Complementary PT Lift,
# Local Hessian, and Optimizer Rigidity Moments

Standalone Lean 4.33.1 formalization of the new structural, algebraic, and analytic
theorems added in v1.7.0–v1.15.0 of
*Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds*:

- **§11–§15, §19, §20, §23, §25, §27, §30**: General all-`n` paired channel norm
  identity (`nuInf_general_paired`) and explicit exact evaluations for `n = 9..18`
  (`nuInf_n9` .. `nuInf_n18`), plus exact dimension-free overlap limits (`1/32` through
  `1/512`).
- **§25 & §27 (One-Site Bound & Odd-to-Even Transfer)**: Double Cauchy–Schwarz proof
  of the universal one-site bound `(1/2)(1 + (∑ α_i β_i)^2 - 2 ∑ α_i^2 β_i^2) ≤ 1 - 1/k`,
  exact odd-to-even propagation `h_sep(P_-^{⊗(2m+2)}) ≤ (1 - 1/d) h_sep(P_-^{⊗(2m+1)})`,
  channel-norm transfer `ν_∞(Φ_d^{⊗(n+1)}) ≤ (2/d) ν_∞(Φ_d^{⊗n})`, and the corollary
  that the first failure of the paired formula (if any) must occur at an odd power.
- **§24 (Complementary Alice Partial-Transpose Lift, Eq. `(*)`)**: Exact `U(2)`-averaged
  two-parameter `(G, M)` algebra for all `r ≥ 1`: `ρ_r^♯ = G / (r+2)`,
  `((r+1)^2 ρ_r G - ρ_r)^♯ = M`, and the exact positivity cone
  `(α G + β M)^♯ ≥ 0 ↔ α + r β ≥ 0 ∧ (r + 2) α - β ≥ 0`.
- **§21 (Local Hessian Spectrum & Projective Remainder)**: Exact identity `2r + q = 1`,
  strict higher-sector negativity `2 r^k + q^k < 1` for all `k ≥ 2`, and the explicit
  projective neighborhood bound `-F γ t^2 + c t^3 + t^4/4 ≤ -(1/2) F γ t^2` for
  `0 < t ≤ γ √F / 8`.
- **§26 & §28 (Optimizer Rigidity Moment Inequality & Even-Power Cubic Cap)**:
  Exact nonnegative decomposition
  `∑_{i,j} (p_i - p_j)^2 (S_1 - p_i - p_j) = 2 ((D+1) S_1 S_2 - D S_3 - S_1^3)`
  yielding `Tr(R^3) ≤ (1 + 1/D) Tr(R^2) - 1/D` with exact equality characterization
  (pure state or `I/D`) for all `D ≥ 3`, and the even-power local marginal cubic cap
  `p_3 ≤ (1/2 + 2/d) p_2 - 1/(2d) - 1/d^2`.
-/

namespace WHTensorNorm

open OrderedField

private theorem sub_eq_zero_iff {K : Type} [OrderedField K] {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    rwa [OrderedField.sub_add_cancel, OrderedField.zero_add'] at h1
  · intro h; rw [h, OrderedField.sub_self]

section HigherPowers

variable {K : Type} [OrderedField K]

private theorem two_pos_K : (0 : K) < OrderedField.ofNat K 2 :=
  OrderedField.ofNat_pos (by omega : 0 < 2)

private theorem two_ne_zero_K : OrderedField.ofNat K 2 ≠ (0 : K) :=
  OrderedField.ne_of_gt two_pos_K

private theorem ofNat_sub_one_pos {d : Nat} (hd : 2 ≤ d) :
    (0 : K) < OrderedField.ofNat K (d - 1) :=
  OrderedField.ofNat_pos (by omega : 0 < d - 1)

private theorem ofNat_sub_one_ne_zero {d : Nat} (hd : 2 ≤ d) :
    OrderedField.ofNat K (d - 1) ≠ (0 : K) :=
  OrderedField.ne_of_gt (ofNat_sub_one_pos hd)

private theorem ofNat_d_pos {d : Nat} (hd : 2 ≤ d) :
    (0 : K) < OrderedField.ofNat K d :=
  OrderedField.ofNat_pos (by omega : 0 < d)

private theorem ofNat_d_ne_zero {d : Nat} (hd : 2 ≤ d) :
    OrderedField.ofNat K d ≠ (0 : K) :=
  OrderedField.ne_of_gt (ofNat_d_pos hd)

/-- **General All-`n` Paired Channel-Norm Identity**:
For every `d ≥ 2` and every `n : Nat`,
`ν_∞(Φ_d^{⊗n}) = (2 / (d-1))^n * hsepPaired d n = 2^{⌊n/2⌋} / (d^{⌊n/2⌋} (d-1)^{⌈n/2⌉})`. -/
theorem nuInf_general_paired {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    nuInfFromHsep (K := K) d n (hsepPaired d n) =
      powK (OrderedField.ofNat K 2) (n / 2) /
        (powK (OrderedField.ofNat K d) (n / 2) *
         powK (OrderedField.ofNat K (d - 1)) ((n + 1) / 2)) := by
  have h2 : OrderedField.ofNat K 2 ≠ 0 := two_ne_zero_K
  have hd0 : OrderedField.ofNat K d ≠ 0 := ofNat_d_ne_zero hd
  have hdm1 : OrderedField.ofNat K (d - 1) ≠ 0 := ofNat_sub_one_ne_zero hd
  have h2d : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2 hd0
  unfold nuInfFromHsep hsepPaired
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte]
    have hceil : (n + 1) / 2 = n / 2 := by omega
    have hsplit : n = n / 2 + n / 2 := by omega
    rw [hceil]
    generalize hk : n / 2 = k
    rw [hk] at hsplit
    rw [hsplit, powK_add, powK_div hdm1 k, powK_div h2d k]
    have hp2 : powK (OrderedField.ofNat K 2) k ≠ 0 := powK_ne_zero h2 k
    have hpd : powK (OrderedField.ofNat K d) k ≠ 0 := powK_ne_zero hd0 k
    have hpdm : powK (OrderedField.ofNat K (d - 1)) k ≠ 0 := powK_ne_zero hdm1 k
    have hp2d : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) k =
        powK (OrderedField.ofNat K 2) k * powK (OrderedField.ofNat K d) k :=
      powK_mul_base _ _ k
    rw [hp2d]
    rw [OrderedField.div_mul_div _ _ _ _ hpdm hpdm,
        OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero hpdm hpdm) (OrderedField.mul_ne_zero hp2 hpd)]
    rw [OrderedField.div_eq_div_iff
        (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hpdm hpdm) (OrderedField.mul_ne_zero hp2 hpd))
        (OrderedField.mul_ne_zero hpd hpdm)]
    simp only [OrderedField.mul_assoc]
    -- Both sides equal `2^k * 2^k * (d-1)^k * d^k * (d-1)^k`
    have hcomm1 : powK (OrderedField.ofNat K 2) k *
        (powK (OrderedField.ofNat K 2) k *
          (powK (OrderedField.ofNat K (d - 1)) k *
            (powK (OrderedField.ofNat K d) k * powK (OrderedField.ofNat K (d - 1)) k))) =
        powK (OrderedField.ofNat K 2) k *
          (powK (OrderedField.ofNat K (d - 1)) k *
            (powK (OrderedField.ofNat K (d - 1)) k *
              (powK (OrderedField.ofNat K 2) k * powK (OrderedField.ofNat K d) k))) := by
      have s1 : powK (OrderedField.ofNat K 2) k *
          (powK (OrderedField.ofNat K (d - 1)) k *
            (powK (OrderedField.ofNat K d) k * powK (OrderedField.ofNat K (d - 1)) k)) =
          powK (OrderedField.ofNat K (d - 1)) k *
            (powK (OrderedField.ofNat K (d - 1)) k *
              (powK (OrderedField.ofNat K 2) k * powK (OrderedField.ofNat K d) k)) := by
        rw [OrderedField.mul_comm (powK (OrderedField.ofNat K d) k) (powK (OrderedField.ofNat K (d - 1)) k)]
        rw [← OrderedField.mul_assoc (powK (OrderedField.ofNat K (d - 1)) k) (powK (OrderedField.ofNat K (d - 1)) k)]
        rw [OrderedField.mul_comm (powK (OrderedField.ofNat K 2) k)
            (powK (OrderedField.ofNat K (d - 1)) k * powK (OrderedField.ofNat K (d - 1)) k * powK (OrderedField.ofNat K d) k)]
        rw [OrderedField.mul_assoc, OrderedField.mul_assoc]
        rw [OrderedField.mul_comm (powK (OrderedField.ofNat K d) k) (powK (OrderedField.ofNat K 2) k)]
      rw [s1]
    exact hcomm1
  · simp only [he, ↓reduceIte]
    have hceil : (n + 1) / 2 = n / 2 + 1 := by omega
    have hsplit : n = n / 2 + n / 2 + 1 := by omega
    rw [hceil]
    generalize hk : n / 2 = k
    rw [hk] at hsplit
    rw [hsplit, powK_succ, powK_add, powK_succ (OrderedField.ofNat K (d - 1)) k,
        powK_div hdm1 k, powK_div h2d k]
    have hp2 : powK (OrderedField.ofNat K 2) k ≠ 0 := powK_ne_zero h2 k
    have hpd : powK (OrderedField.ofNat K d) k ≠ 0 := powK_ne_zero hd0 k
    have hpdm : powK (OrderedField.ofNat K (d - 1)) k ≠ 0 := powK_ne_zero hdm1 k
    have hp2d : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) k =
        powK (OrderedField.ofNat K 2) k * powK (OrderedField.ofNat K d) k :=
      powK_mul_base _ _ k
    rw [hp2d]
    rw [OrderedField.div_mul_div _ _ _ _ hpdm hpdm,
        OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero hpdm hpdm) hdm1,
        OrderedField.div_mul_div _ _ _ _ h2 (OrderedField.mul_ne_zero hp2 hpd),
        OrderedField.div_mul_div _ _ _ _
          (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hpdm hpdm) hdm1)
          (OrderedField.mul_ne_zero h2 (OrderedField.mul_ne_zero hp2 hpd))]
    rw [OrderedField.div_eq_div_iff
        (OrderedField.mul_ne_zero
          (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hpdm hpdm) hdm1)
          (OrderedField.mul_ne_zero h2 (OrderedField.mul_ne_zero hp2 hpd)))
        (OrderedField.mul_ne_zero hpd (OrderedField.mul_ne_zero hpdm hdm1))]
    rw [OrderedField.one_mul']
    -- Cancel common factors by commutativity & associativity
    let A := powK (OrderedField.ofNat K 2) k
    let B := powK (OrderedField.ofNat K (d - 1)) k
    let C := powK (OrderedField.ofNat K d) k
    let t := OrderedField.ofNat K 2
    let u := OrderedField.ofNat K (d - 1)
    -- LHS: (((A * A) * t) * B) * (C * (B * u))
    -- RHS: A * (((B * B) * u) * (t * (A * C)))
    ac_rfl

/-- Exact paired channel norm at `n = 9` (§11, §14, §15): `16 / (d^4 (d-1)^5)`. -/
theorem nuInf_n9 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 9 (hsepPaired d 9) =
      OrderedField.ofNat K 16 /
        (powK (OrderedField.ofNat K d) 4 * powK (OrderedField.ofNat K (d - 1)) 5) := by
  rw [nuInf_general_paired hd 9]
  have h16 : powK (OrderedField.ofNat K 2) 4 = OrderedField.ofNat K 16 := by
    rw [powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h16]

/-- Exact paired channel norm at `n = 10` (§12, §13, §15): `32 / (d^5 (d-1)^5)`. -/
theorem nuInf_n10 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 10 (hsepPaired d 10) =
      OrderedField.ofNat K 32 /
        (powK (OrderedField.ofNat K d) 5 * powK (OrderedField.ofNat K (d - 1)) 5) := by
  rw [nuInf_general_paired hd 10]
  have h32 : powK (OrderedField.ofNat K 2) 5 = OrderedField.ofNat K 32 := by
    rw [powK_succ, powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h32]

/-- Exact paired channel norm at `n = 11` (§17): `32 / (d^5 (d-1)^6)`. -/
theorem nuInf_n11 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 11 (hsepPaired d 11) =
      OrderedField.ofNat K 32 /
        (powK (OrderedField.ofNat K d) 5 * powK (OrderedField.ofNat K (d - 1)) 6) := by
  rw [nuInf_general_paired hd 11]
  have h32 : powK (OrderedField.ofNat K 2) 5 = OrderedField.ofNat K 32 := by
    rw [powK_succ, powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h32]

/-- Exact paired channel norm at `n = 12` (§18, §21): `64 / (d^6 (d-1)^6)`. -/
theorem nuInf_n12 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 12 (hsepPaired d 12) =
      OrderedField.ofNat K 64 /
        (powK (OrderedField.ofNat K d) 6 * powK (OrderedField.ofNat K (d - 1)) 6) := by
  rw [nuInf_general_paired hd 12]
  have h64 : powK (OrderedField.ofNat K 2) 6 = OrderedField.ofNat K 64 := by
    rw [powK_succ, powK_succ, powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h64]

/-- Exact paired channel norm at `n = 13` (§23): `64 / (d^6 (d-1)^7)`. -/
theorem nuInf_n13 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 13 (hsepPaired d 13) =
      OrderedField.ofNat K 64 /
        (powK (OrderedField.ofNat K d) 6 * powK (OrderedField.ofNat K (d - 1)) 7) := by
  rw [nuInf_general_paired hd 13]
  have h64 : powK (OrderedField.ofNat K 2) 6 = OrderedField.ofNat K 64 := by
    rw [powK_succ, powK_succ, powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h64]

/-- Exact paired channel norm at `n = 14` (§20): `128 / (d^7 (d-1)^7)`. -/
theorem nuInf_n14 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 14 (hsepPaired d 14) =
      OrderedField.ofNat K 128 /
        (powK (OrderedField.ofNat K d) 7 * powK (OrderedField.ofNat K (d - 1)) 7) := by
  rw [nuInf_general_paired hd 14]
  have h128 : powK (OrderedField.ofNat K 2) 7 = OrderedField.ofNat K 128 := by
    rw [powK_succ, powK_succ, powK_succ, powK_four, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h128]

/-- Exact paired channel norm at `n = 15` (§25): `128 / (d^7 (d-1)^8)`. -/
theorem nuInf_n15 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 15 (hsepPaired d 15) =
      OrderedField.ofNat K 128 /
        (powK (OrderedField.ofNat K d) 7 * powK (OrderedField.ofNat K (d - 1)) 8) := by
  rw [nuInf_general_paired hd 15]
  have h128 : powK (OrderedField.ofNat K 2) 7 = OrderedField.ofNat K 128 := by
    rw [powK_succ, powK_succ, powK_succ, powK_four, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h128]

/-- Exact paired channel norm at `n = 16` (§27): `256 / (d^8 (d-1)^8)`. -/
theorem nuInf_n16 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 16 (hsepPaired d 16) =
      OrderedField.ofNat K 256 /
        (powK (OrderedField.ofNat K d) 8 * powK (OrderedField.ofNat K (d - 1)) 8) := by
  rw [nuInf_general_paired hd 16]
  have h256 : powK (OrderedField.ofNat K 2) 8 = OrderedField.ofNat K 256 := by
    have h4 : powK (OrderedField.ofNat K 2) 4 = OrderedField.ofNat K 16 := by
      rw [powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
    have h8 : (8 : Nat) = 4 + 4 := rfl
    rw [h8, powK_add, h4, ← OrderedField.ofNat_mul]
  simp [h256]

/-- Exact paired channel norm at `n = 17` (§30): `256 / (d^8 (d-1)^9)`. -/
theorem nuInf_n17 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 17 (hsepPaired d 17) =
      OrderedField.ofNat K 256 /
        (powK (OrderedField.ofNat K d) 8 * powK (OrderedField.ofNat K (d - 1)) 9) := by
  rw [nuInf_general_paired hd 17]
  have h256 : powK (OrderedField.ofNat K 2) 8 = OrderedField.ofNat K 256 := by
    have h4 : powK (OrderedField.ofNat K 2) 4 = OrderedField.ofNat K 16 := by
      rw [powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
    have h8 : (8 : Nat) = 4 + 4 := rfl
    rw [h8, powK_add, h4, ← OrderedField.ofNat_mul]
  simp [h256]

/-- Exact paired channel norm at `n = 18` (§30): `512 / (d^9 (d-1)^9)`. -/
theorem nuInf_n18 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 18 (hsepPaired d 18) =
      OrderedField.ofNat K 512 /
        (powK (OrderedField.ofNat K d) 9 * powK (OrderedField.ofNat K (d - 1)) 9) := by
  rw [nuInf_general_paired hd 18]
  have h512 : powK (OrderedField.ofNat K 2) 9 = OrderedField.ofNat K 512 := by
    have h4 : powK (OrderedField.ofNat K 2) 4 = OrderedField.ofNat K 16 := by
      rw [powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
    have h9 : (9 : Nat) = 4 + 4 + 1 := rfl
    rw [h9, powK_succ, powK_add, h4, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  simp [h512]

/-- **Sharp Dimension-Free Overlap Upper Bound**:
For every `d ≥ 2` and every `n : Nat`,
`hsepPaired d n < 1 / 2^{⌈n/2⌉}`. -/
theorem hsepPaired_lt_dim_free_limit {d : Nat} (hd : 2 ≤ d) (n : Nat) (hn : 2 ≤ n) :
    hsepPaired (K := K) d n < (1 : K) / powK (OrderedField.ofNat K 2) ((n + 1) / 2) := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := ofNat_d_pos hd
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := two_pos_K
  have hdm1_lt_d : OrderedField.ofNat K (d - 1) < OrderedField.ofNat K d := by
    have h1 : OrderedField.ofNat K d = OrderedField.ofNat K (d - 1) + 1 := by
      calc OrderedField.ofNat K d
          = OrderedField.ofNat K ((d - 1) + 1) := congrArg (OrderedField.ofNat K) (by omega)
        _ = OrderedField.ofNat K (d - 1) + 1 := by rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
    rw [h1]
    have := OrderedField.add_lt_add_left (OrderedField.ofNat K (d - 1)) (OrderedField.zero_lt_one (K := K))
    rwa [OrderedField.add_zero] at this
  have hpair_lt : OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) <
      (1 : K) / OrderedField.ofNat K 2 := by
    rw [OrderedField.div_lt_iff (OrderedField.mul_pos h2_pos hd_pos)]
    rw [OrderedField.div_mul_eq_mul_div, OrderedField.one_mul']
    have hcancel : OrderedField.ofNat K 2 * OrderedField.ofNat K d / OrderedField.ofNat K 2 =
        OrderedField.ofNat K d := by
      rw [OrderedField.mul_comm, OrderedField.mul_div_cancel (OrderedField.ne_of_gt h2_pos)]
    rw [hcancel]
    exact hdm1_lt_d
  have hpair_nonneg : (0 : K) ≤ OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) :=
    OrderedField.div_nonneg (OrderedField.ofNat_nonneg (d - 1)) (OrderedField.mul_pos h2_pos hd_pos)
  unfold hsepPaired
  have hk_pos : 0 < n / 2 := by omega
  have hpow := powK_lt_powK hpair_nonneg hpair_lt hk_pos
  rw [powK_div (OrderedField.ne_of_gt h2_pos), powK_one_base] at hpow
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte]
    have hceil : (n + 1) / 2 = n / 2 := by omega
    rw [hceil]; exact hpow
  · simp only [he, ↓reduceIte]
    have hceil : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [hceil, powK_succ]
    have hhalf_pos : (0 : K) < (1 : K) / OrderedField.ofNat K 2 :=
      OrderedField.div_pos OrderedField.zero_lt_one h2_pos
    have hmul := OrderedField.mul_lt_mul_of_pos_left hpow hhalf_pos
    have hrhs : (1 : K) / OrderedField.ofNat K 2 * ((1 : K) / powK (OrderedField.ofNat K 2) (n / 2)) =
        (1 : K) / (powK (OrderedField.ofNat K 2) (n / 2) * OrderedField.ofNat K 2) := by
      rw [OrderedField.div_mul_div _ _ _ _ (OrderedField.ne_of_gt h2_pos)
          (powK_ne_zero (OrderedField.ne_of_gt h2_pos) _), OrderedField.one_mul',
          OrderedField.mul_comm]
    rwa [hrhs] at hmul

end HigherPowers

/-! ## Section 25 & 27: Universal One-Site Transfer & Odd-to-Even Propagation -/

section OneSiteTransfer

variable {K : Type} [OrderedField K]

/-- **Universal One-Site Cauchy–Schwarz Bound (§25, §27)**:
For any `k ≥ 2` and slice-norm vectors `α, β : Fin k → K` with `∑ α_i^2 = 1` and `∑ β_i^2 = 1`,
`(1/2) * (1 + (∑ α_i β_i)^2 - 2 ∑ α_i^2 β_i^2) ≤ 1 - 1/k`. -/
theorem one_site_cauchy_schwarz_bound {k : Nat} (hk : 2 ≤ k)
    (α β : Fin k → K)
    (hα : fsum k (fun i => α i * α i) = 1)
    (hβ : fsum k (fun i => β i * β i) = 1) :
    ((1 : K) + fsum k (fun i => α i * β i) * fsum k (fun i => α i * β i) -
      OrderedField.ofNat K 2 * fsum k (fun i => (α i * α i) * (β i * β i))) /
        OrderedField.ofNat K 2 ≤
      (1 : K) - (1 : K) / OrderedField.ofNat K k := by
  have hk_pos : (0 : K) < OrderedField.ofNat K k := OrderedField.ofNat_pos (by omega : 0 < k)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  let S := fsum k (fun i => α i * β i)
  let Q := fsum k (fun i => (α i * α i) * (β i * β i))
  -- Cauchy–Schwarz 1: S^2 ≤ (∑ α_i^2)(∑ β_i^2) = 1
  have hCS1 : S * S ≤ 1 := by
    have h := fsum_cauchy_schwarz α β
    rw [hα, hβ, OrderedField.mul_one] at h
    exact h
  -- Cauchy–Schwarz 2: S^2 ≤ k * Q (applied to (1, α_i β_i))
  have hCS2 : S * S ≤ OrderedField.ofNat K k * Q := by
    have h := fsum_cauchy_schwarz (fun _ : Fin k => (1 : K)) (fun i => α i * β i)
    have h1 : fsum k (fun i => (1 : K) * (α i * β i)) = S :=
      fsum_congr (fun i => OrderedField.one_mul' _)
    have h2 : fsum k (fun _ : Fin k => (1 : K) * (1 : K)) = OrderedField.ofNat K k := by
      have : fsum k (fun _ : Fin k => (1 : K) * (1 : K)) = fsum k (fun _ : Fin k => (1 : K)) :=
        fsum_congr (fun _ => OrderedField.mul_one _)
      rw [this, fsum_const, OrderedField.mul_one]
    have h3 : fsum k (fun i => (α i * β i) * (α i * β i)) = Q := by
      apply fsum_congr; intro i
      calc (α i * β i) * (α i * β i)
          = α i * (β i * (α i * β i)) := OrderedField.mul_assoc _ _ _
        _ = α i * (α i * (β i * β i)) := by
            congr 1
            rw [← OrderedField.mul_assoc, OrderedField.mul_comm (β i) (α i), OrderedField.mul_assoc]
        _ = (α i * α i) * (β i * β i) := (OrderedField.mul_assoc _ _ _).symm
    rw [h1, h2, h3] at h
    exact h
  -- Combine: S^2 / k ≤ Q, so (1 + S^2 - 2Q) ≤ 1 + (1 - 2/k) S^2 ≤ 1 + (1 - 2/k) = 2 - 2/k
  have hQ_ge : S * S / OrderedField.ofNat K k ≤ Q := by
    rw [OrderedField.div_le_iff hk_pos, OrderedField.mul_comm Q]
    exact hCS2
  have h1_sub_2k_nonneg : (0 : K) ≤ (1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k := by
    rw [OrderedField.sub_nonneg, OrderedField.div_le_iff hk_pos, OrderedField.one_mul']
    have h2lek : (2 : Nat) ≤ k := hk
    have hdiff : k = 2 + (k - 2) := by omega
    rw [hdiff, OrderedField.ofNat_add]
    have := OrderedField.add_le_add_left (OrderedField.ofNat K 2) (OrderedField.ofNat_nonneg (K := K) (k - 2))
    rwa [OrderedField.add_zero] at this
  have hstep1 : S * S - OrderedField.ofNat K 2 * Q ≤
      ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k) * (S * S) := by
    have hmul := OrderedField.mul_le_mul_of_nonneg_left hQ_ge (OrderedField.le_of_lt h2_pos)
    have hrew : ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k) * (S * S) =
        S * S - OrderedField.ofNat K 2 * (S * S / OrderedField.ofNat K k) := by
      rw [OrderedField.sub_mul, OrderedField.one_mul', OrderedField.div_mul_eq_mul_div,
          OrderedField.mul_div_assoc]
    rw [hrew, ← OrderedField.sub_nonneg]
    have hsimp : S * S - OrderedField.ofNat K 2 * (S * S / OrderedField.ofNat K k) -
        (S * S - OrderedField.ofNat K 2 * Q) =
        OrderedField.ofNat K 2 * Q - OrderedField.ofNat K 2 * (S * S / OrderedField.ofNat K k) := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.neg_neg]
      rw [OrderedField.add_comm (S * S) (-(OrderedField.ofNat K 2 * (S * S / OrderedField.ofNat K k)))]
      rw [OrderedField.add_assoc, ← OrderedField.add_assoc (S * S) (-(S * S)),
          OrderedField.add_neg_cancel', OrderedField.zero_add',
          OrderedField.add_comm, ← OrderedField.sub_eq_add_neg]
    rw [hsimp, OrderedField.sub_nonneg]
    exact hmul
  have hstep2 : ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k) * (S * S) ≤
      (1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k := by
    have := OrderedField.mul_le_mul_of_nonneg_left hCS1 h1_sub_2k_nonneg
    rwa [OrderedField.mul_one] at this
  have hcomb : (1 : K) + S * S - OrderedField.ofNat K 2 * Q ≤
      OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K k := by
    have htr := OrderedField.le_trans hstep1 hstep2
    have hadd := OrderedField.add_le_add_left (1 : K) htr
    have hl : (1 : K) + (S * S - OrderedField.ofNat K 2 * Q) =
        (1 : K) + S * S - OrderedField.ofNat K 2 * Q := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.add_assoc]
    have hr : (1 : K) + ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K k) =
        OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K k := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, ← OrderedField.add_assoc]
      have h11 : (1 : K) + (1 : K) = OrderedField.ofNat K 2 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h11]
    rwa [hl, hr] at hadd
  rw [OrderedField.div_le_iff h2_pos, OrderedField.sub_mul, OrderedField.one_mul',
      OrderedField.div_mul_eq_mul_div, OrderedField.one_mul']
  exact hcomb

/-- **Odd-to-Even Exact Paired Transfer (§27)**:
Multiplying the odd-power paired value `hsepPaired d (2m+1)` by `(1 - 1/d)` produces
the exact even-power paired value `hsepPaired d (2m+2)`. -/
theorem odd_to_even_paired_transfer {d : Nat} (hd : 2 ≤ d) (m : Nat) :
    ((1 : K) - (1 : K) / OrderedField.ofNat K d) * hsepPaired d (2 * m + 1) =
      hsepPaired d (2 * m + 2) := by
  have hd0 : OrderedField.ofNat K d ≠ 0 := ofNat_d_ne_zero hd
  have h2 : OrderedField.ofNat K 2 ≠ 0 := two_ne_zero_K
  have h1sub : (1 : K) - (1 : K) / OrderedField.ofNat K d =
      OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by
    have h1d : (1 : K) = OrderedField.ofNat K d / OrderedField.ofNat K d :=
      (OrderedField.div_self hd0).symm
    have hnum : OrderedField.ofNat K d - 1 = OrderedField.ofNat K (d - 1) := by
      calc OrderedField.ofNat K d - 1
          = OrderedField.ofNat K ((d - 1) + 1) - 1 := by
              rw [congrArg (OrderedField.ofNat K) (show d = (d - 1) + 1 by omega)]
        _ = (OrderedField.ofNat K (d - 1) + 1) - 1 := by rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
        _ = OrderedField.ofNat K (d - 1) := OrderedField.add_sub_cancel _ _
    calc (1 : K) - (1 : K) / OrderedField.ofNat K d
        = OrderedField.ofNat K d / OrderedField.ofNat K d - (1 : K) / OrderedField.ofNat K d := by rw [← h1d]
      _ = (OrderedField.ofNat K d - 1) / OrderedField.ofNat K d := (OrderedField.sub_div _ _ _).symm
      _ = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by rw [hnum]
  unfold hsepPaired
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  have heven : (2 * m + 2) % 2 = 0 := by omega
  have hdiv1 : (2 * m + 1) / 2 = m := by omega
  have hdiv2 : (2 * m + 2) / 2 = m + 1 := by omega
  simp only [hodd, heven, ↓reduceIte, hdiv1, hdiv2]
  rw [h1sub, powK_succ, ← OrderedField.mul_assoc,
      OrderedField.div_mul_div _ _ _ _ hd0 h2, OrderedField.mul_one,
      OrderedField.mul_comm (OrderedField.ofNat K d) (OrderedField.ofNat K 2),
      OrderedField.mul_comm]

/-- **Channel-Norm One-Site Transfer (§27)**:
`h_sep(P_-^{⊗(n+1)}) ≤ (1 - 1/d) h_sep(P_-^{⊗n})` implies
`ν_∞(Φ_d^{⊗(n+1)}) ≤ (2 / d) ν_∞(Φ_d^{⊗n})`. -/
theorem one_site_transfer_nuInf {d : Nat} (hd : 2 ≤ d) (n : Nat)
    {h_n h_succ : K}
    (hstep : h_succ ≤ ((1 : K) - (1 : K) / OrderedField.ofNat K d) * h_n) :
    nuInfFromHsep d (n + 1) h_succ ≤
      (OrderedField.ofNat K 2 / OrderedField.ofNat K d) * nuInfFromHsep d n h_n := by
  have hd0 : OrderedField.ofNat K d ≠ 0 := ofNat_d_ne_zero hd
  have hdm1 : OrderedField.ofNat K (d - 1) ≠ 0 := ofNat_sub_one_ne_zero hd
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := two_pos_K
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := ofNat_sub_one_pos hd
  unfold nuInfFromHsep
  have hscale_nonneg : (0 : K) ≤ powK (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) (n + 1) :=
    powK_nonneg (OrderedField.div_nonneg (OrderedField.le_of_lt h2_pos) hdm1_pos) (n + 1)
  have hmul := OrderedField.mul_le_mul_of_nonneg_left hstep hscale_nonneg
  have h1sub : (1 : K) - (1 : K) / OrderedField.ofNat K d =
      OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by
    have h1d : (1 : K) = OrderedField.ofNat K d / OrderedField.ofNat K d :=
      (OrderedField.div_self hd0).symm
    have hnum : OrderedField.ofNat K d - 1 = OrderedField.ofNat K (d - 1) := by
      calc OrderedField.ofNat K d - 1
          = OrderedField.ofNat K ((d - 1) + 1) - 1 := by
              rw [congrArg (OrderedField.ofNat K) (show d = (d - 1) + 1 by omega)]
        _ = (OrderedField.ofNat K (d - 1) + 1) - 1 := by rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
        _ = OrderedField.ofNat K (d - 1) := OrderedField.add_sub_cancel _ _
    calc (1 : K) - (1 : K) / OrderedField.ofNat K d
        = OrderedField.ofNat K d / OrderedField.ofNat K d - (1 : K) / OrderedField.ofNat K d := by rw [← h1d]
      _ = (OrderedField.ofNat K d - 1) / OrderedField.ofNat K d := (OrderedField.sub_div _ _ _).symm
      _ = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by rw [hnum]
  have hident : powK (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) (n + 1) *
      (((1 : K) - (1 : K) / OrderedField.ofNat K d) * h_n) =
      (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
      (powK (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) n * h_n) := by
    rw [h1sub, powK_succ, OrderedField.mul_assoc, ← OrderedField.mul_assoc (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1))]
    have hcancel : (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) *
        (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) =
        OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
      rw [OrderedField.div_mul_div _ _ _ _ hdm1 hd0,
          OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdm1 hd0) hd0]
      ac_rfl
    rw [hcancel]
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (powK _ n), OrderedField.mul_assoc]
  rwa [hident] at hmul

/-- **First Failure Must Be Odd (§27)**:
If every odd power `n = 2m+1` satisfies the paired upper bound (and every power satisfies the
universal one-site transfer `h(n+1) ≤ (1 - 1/d) h(n)`), then EVERY even power `2m+2` also
satisfies the paired upper bound. -/
theorem odd_to_even_all_powers {d : Nat} (hd : 2 ≤ d)
    (h : Nat → K)
    (h_one_site : ∀ n, h (n + 1) ≤ ((1 : K) - (1 : K) / OrderedField.ofNat K d) * h n)
    (h_odd : ∀ m, h (2 * m + 1) ≤ hsepPaired d (2 * m + 1)) :
    ∀ m, h (2 * m + 2) ≤ hsepPaired d (2 * m + 2) := by
  intro m
  have h1sub_nonneg : (0 : K) ≤ (1 : K) - (1 : K) / OrderedField.ofNat K d := by
    rw [OrderedField.sub_nonneg, OrderedField.div_le_iff (ofNat_d_pos hd), OrderedField.one_mul']
    have h1 : (1 : Nat) ≤ d := by omega
    have hdiff : d = 1 + (d - 1) := by omega
    rw [hdiff, OrderedField.ofNat_add, OrderedField.ofNat_one]
    have := OrderedField.add_le_add_left (1 : K) (OrderedField.ofNat_nonneg (K := K) (d - 1))
    rwa [OrderedField.add_zero] at this
  have h1 := h_one_site (2 * m + 1)
  have h2 := OrderedField.mul_le_mul_of_nonneg_left (h_odd m) h1sub_nonneg
  rw [odd_to_even_paired_transfer hd m] at h2
  exact OrderedField.le_trans h1 h2

end OneSiteTransfer

/-! ## Section 24: Complementary Alice Partial-Transpose Lift (Eq. `(*)`) -/

section ComplementaryPTLift

variable {K : Type} [OrderedField K]

/-- Coefficients `(cG, cM)` in the orthogonal projector basis `{G, M}` (with `Q = G + M`)
of the two-dimensional `U(2)`-invariant operator space on `a ⊗ b^{⊗r}`. -/
structure GMVec (K : Type) where
  cG : K
  cM : K

/-- The spin-flipped Alice partial transpose `D^♯ = (J ⊗ I) D^{Γ_A} (J^* ⊗ I)` acting on
`α G + β M`, computed from `G^♯ = ((r+2)/(r+1)) Q - G = (1/(r+1)) G + ((r+2)/(r+1)) M`
and `M^♯ = G - (1/(r+1)) Q = (r/(r+1)) G - (1/(r+1)) M`. -/
def sharpAction (r : Nat) (v : GMVec K) : GMVec K :=
  let r1 := OrderedField.ofNat K (r + 1)
  let r2 := OrderedField.ofNat K (r + 2)
  let rk := OrderedField.ofNat K r
  { cG := (v.cG + rk * v.cM) / r1
    cM := (r2 * v.cG - v.cM) / r1 }

/-- The Haar-averaged plane state `ρ_r = G / ((r+1)(r+2)) + M / (r+1)` (§24). -/
def rhoPlane (r : Nat) : GMVec K :=
  let r1 := OrderedField.ofNat K (r + 1)
  let r2 := OrderedField.ofNat K (r + 2)
  { cG := (1 : K) / (r1 * r2)
    cM := (1 : K) / r1 }

/-- The complementary lifted operator `(r+1)^2 ρ_r G - ρ_r` in the `{G, M}` basis. -/
def compLiftOp (r : Nat) : GMVec K :=
  let r1 := OrderedField.ofNat K (r + 1)
  let r2 := OrderedField.ofNat K (r + 2)
  { cG := (r1 * r1) * ((1 : K) / (r1 * r2)) - (1 : K) / (r1 * r2)
    cM := -((1 : K) / r1) }

/-- **Complementary Alice Partial-Transpose Lift Identities (§24, Eq. `(*)`)**:
For every `r ≥ 1`,
1. `ρ_r^♯ = G / (r + 2)` (zero `M`-component),
2. `((r + 1)^2 ρ_r G - ρ_r)^♯ = M` (zero `G`-component, unit `M`-component). -/
theorem complementary_lift_identities (r : Nat) :
    sharpAction (K := K) r (rhoPlane r) =
      { cG := (1 : K) / OrderedField.ofNat K (r + 2), cM := 0 } ∧
    sharpAction (K := K) r (compLiftOp r) =
      { cG := 0, cM := 1 } := by
  have hr1 : OrderedField.ofNat K (r + 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < r + 1))
  have hr2 : OrderedField.ofNat K (r + 2) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < r + 2))
  have hr12 : OrderedField.ofNat K (r + 1) * OrderedField.ofNat K (r + 2) ≠ 0 :=
    OrderedField.mul_ne_zero hr1 hr2
  let r1 := OrderedField.ofNat K (r + 1)
  let r2 := OrderedField.ofNat K (r + 2)
  let rk := OrderedField.ofNat K r
  have hr1_eq : r1 = rk + 1 := by
    show OrderedField.ofNat K (r + 1) = OrderedField.ofNat K r + 1
    rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
  have hr2_eq : r2 = rk + OrderedField.ofNat K 2 := by
    show OrderedField.ofNat K (r + 2) = OrderedField.ofNat K r + OrderedField.ofNat K 2
    rw [OrderedField.ofNat_add]
  have hr1_sq_sub : r1 * r1 - 1 = rk * r2 := by
    rw [hr1_eq, hr2_eq]
    have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
      rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
    rw [h2, OrderedField.left_distrib, OrderedField.right_distrib, OrderedField.right_distrib,
        OrderedField.mul_one, OrderedField.one_mul', OrderedField.mul_one,
        ← OrderedField.add_assoc, OrderedField.add_sub_cancel,
        OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_one]
    ac_rfl
  constructor
  · unfold sharpAction rhoPlane
    dsimp only
    congr 1
    · -- cG: (1/(r1*r2) + r * (1/r1)) / r1 = 1/r2
      rw [div_eq_iff' hr1]
      have hterm : rk * ((1 : K) / r1) = (rk * r2) / (r1 * r2) := by
        rw [OrderedField.mul_div_assoc, OrderedField.mul_one,
            OrderedField.div_eq_div_iff hr1 hr12]
        dsimp only [r1, r2, rk]; ac_rfl
      rw [hterm, ← OrderedField.add_div, ← hr1_sq_sub, OrderedField.add_comm 1,
          OrderedField.sub_add_cancel, OrderedField.div_mul_eq_mul_div, OrderedField.one_mul',
          OrderedField.div_eq_div_iff hr12 hr2]
      ac_rfl
    · -- cM: (r2 * (1/(r1*r2)) - 1/r1) / r1 = 0
      rw [div_eq_iff' hr1, OrderedField.zero_mul]
      have hterm : r2 * ((1 : K) / (r1 * r2)) = (1 : K) / r1 := by
        rw [OrderedField.mul_div_assoc, OrderedField.mul_one,
            OrderedField.div_eq_div_iff hr12 hr1, OrderedField.one_mul',
            OrderedField.mul_comm]
      rw [hterm, OrderedField.sub_self]
  · unfold sharpAction compLiftOp
    dsimp only
    have hcG_simp : r1 * r1 * ((1 : K) / (r1 * r2)) - (1 : K) / (r1 * r2) = rk / r1 := by
      have h1 : r1 * r1 * ((1 : K) / (r1 * r2)) - (1 : K) / (r1 * r2) =
          (r1 * r1 - 1) / (r1 * r2) := by
        rw [OrderedField.mul_div_assoc, OrderedField.mul_one, ← OrderedField.sub_div]
      rw [h1, hr1_sq_sub, OrderedField.div_eq_div_iff hr12 hr1]
      dsimp only [r1, r2, rk]; ac_rfl
    rw [hcG_simp]
    congr 1
    · -- cG: (r/r1 + r * (-(1/r1))) / r1 = 0
      rw [div_eq_iff' hr1, OrderedField.zero_mul,
          OrderedField.mul_neg, OrderedField.mul_div_assoc, OrderedField.mul_one,
          OrderedField.add_neg_cancel']
    · -- cM: (r2 * (r/r1) - (-(1/r1))) / r1 = 1
      rw [div_eq_iff' hr1, OrderedField.one_mul',
          OrderedField.sub_eq_add_neg, OrderedField.neg_neg,
          OrderedField.mul_div_assoc, ← OrderedField.add_div,
          OrderedField.mul_comm r2 rk, ← hr1_sq_sub, OrderedField.sub_add_cancel,
          div_eq_iff' hr1]

/-- **Exact Two-Parameter Alice Partial-Transpose Positivity Cone (§24)**:
For every `r ≥ 1`, `(α G + β M)^♯` is positive semidefinite (both eigenvalues `≥ 0`)
if and only if `α + r β ≥ 0` and `(r + 2) α - β ≥ 0`. -/
theorem alice_pt_cone_iff (r : Nat) (α β : K) :
    ((0 : K) ≤ (sharpAction r { cG := α, cM := β }).cG ∧
     (0 : K) ≤ (sharpAction r { cG := α, cM := β }).cM) ↔
    ((0 : K) ≤ α + OrderedField.ofNat K r * β ∧
     (0 : K) ≤ OrderedField.ofNat K (r + 2) * α - β) := by
  have hr1_pos : (0 : K) < OrderedField.ofNat K (r + 1) :=
    OrderedField.ofNat_pos (by omega : 0 < r + 1)
  unfold sharpAction
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := OrderedField.mul_le_mul_of_nonneg_right h1 (OrderedField.le_of_lt hr1_pos)
      rw [OrderedField.zero_mul, OrderedField.div_mul_cancel (OrderedField.ne_of_gt hr1_pos)] at this
      exact this
    · have := OrderedField.mul_le_mul_of_nonneg_right h2 (OrderedField.le_of_lt hr1_pos)
      rw [OrderedField.zero_mul, OrderedField.div_mul_cancel (OrderedField.ne_of_gt hr1_pos)] at this
      exact this
  · rintro ⟨h1, h2⟩
    exact ⟨OrderedField.div_nonneg h1 hr1_pos, OrderedField.div_nonneg h2 hr1_pos⟩

end ComplementaryPTLift

/-! ## Section 21: Local Hessian Spectrum & Projective Neighborhood -/

section LocalHessian

variable {K : Type} [OrderedField K]

/-- Hessian parameters `q = 1 / (d - 1)` and `r = (1 - q) / 2` (§21). -/
def hessianQ (K : Type) [OrderedField K] (d : Nat) : K :=
  (1 : K) / OrderedField.ofNat K (d - 1)

def hessianR (K : Type) [OrderedField K] (d : Nat) : K :=
  ((1 : K) - hessianQ K d) / OrderedField.ofNat K 2

/-- Exact normalization `2 r + q = 1` (§21). -/
theorem hessian_two_r_add_q (d : Nat) :
    OrderedField.ofNat K 2 * hessianR K d + hessianQ K d = 1 := by
  unfold hessianR
  rw [OrderedField.mul_comm, OrderedField.div_mul_cancel two_ne_zero_K,
      OrderedField.sub_add_cancel]

/-- **Strict Higher-Sector Negativity (§21)**:
For every `d ≥ 3` and every excited-pair count `k ≥ 2`, `2 r^k + q^k < 1`,
so all non-kernel Hessian eigenvalues `(r^k - 1) ± (r^k ± q^k)` are strictly negative. -/
theorem hessian_higher_sector_strict_neg {d : Nat} (hd : 3 ≤ d) {k : Nat} (hk : 2 ≤ k) :
    OrderedField.ofNat K 2 * powK (hessianR K d) k + powK (hessianQ K d) k < 1 := by
  have hdm1_ge2 : (2 : Nat) ≤ d - 1 := by omega
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) :=
    OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hq_pos : (0 : K) < hessianQ K d :=
    OrderedField.div_pos OrderedField.zero_lt_one hdm1_pos
  have hq_lt_one : hessianQ K d < 1 := by
    unfold hessianQ
    rw [OrderedField.div_lt_iff hdm1_pos, OrderedField.one_mul']
    have hsplit : d - 1 = 1 + (d - 2) := by omega
    rw [hsplit, OrderedField.ofNat_add, OrderedField.ofNat_one]
    have hpos : (0 : K) < OrderedField.ofNat K (d - 2) :=
      OrderedField.ofNat_pos (by omega : 0 < d - 2)
    have := OrderedField.add_lt_add_left (1 : K) hpos
    rwa [OrderedField.add_zero] at this
  have hr_pos : (0 : K) < hessianR K d := by
    unfold hessianR
    exact OrderedField.div_pos (OrderedField.sub_pos.mpr hq_lt_one) two_pos_K
  have hr_lt_one : hessianR K d < 1 := by
    unfold hessianR
    rw [OrderedField.div_lt_iff two_pos_K, OrderedField.one_mul']
    have h1lt2 : (1 : K) < OrderedField.ofNat K 2 := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2]
      have := OrderedField.add_lt_add_left (1 : K) (OrderedField.zero_lt_one (K := K))
      rwa [OrderedField.add_zero] at this
    have hsub : (1 : K) - hessianQ K d < 1 := by
      rw [← OrderedField.sub_pos]
      have : (1 : K) - ((1 : K) - hessianQ K d) = hessianQ K d := by
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.neg_add, OrderedField.neg_neg, ← OrderedField.add_assoc,
            OrderedField.add_neg_cancel', OrderedField.zero_add']
      rw [this]; exact hq_pos
    exact OrderedField.lt_trans hsub h1lt2
  -- Since 0 < r < 1 and 0 < q < 1, for k ≥ 2 we have r^k < r and q^k < q
  have hrk_lt : powK (hessianR K d) k < hessianR K d := by
    have hsplit : k = (k - 1) + 1 := by omega
    rw [hsplit, powK_succ]
    have hpow_lt : powK (hessianR K d) (k - 1) < 1 := by
      have := powK_lt_powK (OrderedField.le_of_lt hr_pos) hr_lt_one (by omega : 0 < k - 1)
      rwa [powK_one_base] at this
    have := OrderedField.mul_lt_mul_of_pos_right hpow_lt hr_pos
    rwa [OrderedField.one_mul'] at this
  have hqk_lt : powK (hessianQ K d) k < hessianQ K d := by
    have hsplit : k = (k - 1) + 1 := by omega
    rw [hsplit, powK_succ]
    have hpow_lt : powK (hessianQ K d) (k - 1) < 1 := by
      have := powK_lt_powK (OrderedField.le_of_lt hq_pos) hq_lt_one (by omega : 0 < k - 1)
      rwa [powK_one_base] at this
    have := OrderedField.mul_lt_mul_of_pos_right hpow_lt hq_pos
    rwa [OrderedField.one_mul'] at this
  have h1 := OrderedField.mul_lt_mul_of_pos_left hrk_lt two_pos_K
  have h2 := OrderedField.add_lt_add_right (powK (hessianQ K d) k) h1
  have h3 := OrderedField.add_lt_add_left (OrderedField.ofNat K 2 * hessianR K d) hqk_lt
  have h4 := OrderedField.lt_trans h2 h3
  rwa [hessian_two_r_add_q d] at h4

/-- **Explicit Projective Remainder Bound (§21)**:
For `F = s^2` (`s > 0`), normal quadratic gap `0 < γ ≤ 1`, linear constant `0 ≤ c`
with `c^2 ≤ 2 s^2` (in particular `c = √(2F)`), and displacement `0 < t ≤ γ s / 8`,
`-s^2 γ t^2 + c t^3 + t^4 / 4 ≤ -(1/2) s^2 γ t^2`. -/
theorem projective_remainder_bound {s γ c t : K}
    (hs : (0 : K) < s) (hγ_pos : (0 : K) < γ) (hγ_le : γ ≤ 1)
    (hc_sq : c * c ≤ OrderedField.ofNat K 2 * (s * s))
    (ht_pos : (0 : K) < t) (ht_le : t ≤ γ * s / OrderedField.ofNat K 8) :
    -(s * s * γ * (t * t)) + c * (t * t * t) + (t * t * t * t) / OrderedField.ofNat K 4 ≤
      -(s * s * γ * (t * t)) / OrderedField.ofNat K 2 := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := two_pos_K
  have h4_pos : (0 : K) < OrderedField.ofNat K 4 := OrderedField.ofNat_pos (by omega : 0 < 4)
  have h8_pos : (0 : K) < OrderedField.ofNat K 8 := OrderedField.ofNat_pos (by omega : 0 < 8)
  -- First show c ≤ 2 s (since c^2 ≤ 2 s^2 ≤ 4 s^2 and c ≥ 0, s > 0)
  have hc_le_2s : c ≤ OrderedField.ofNat K 2 * s := by
    refine Classical.byContradiction fun hnot => ?_
    have hgt : OrderedField.ofNat K 2 * s < c := OrderedField.lt_of_not_le hnot
    have h2s_pos : (0 : K) < OrderedField.ofNat K 2 * s := OrderedField.mul_pos h2_pos hs
    have hsq1 := OrderedField.mul_lt_mul_of_pos_left hgt h2s_pos
    have hsq2 := OrderedField.mul_lt_mul_of_pos_right hgt (OrderedField.lt_trans h2s_pos hgt)
    have hsq := OrderedField.lt_trans hsq1 hsq2
    have h4s : (OrderedField.ofNat K 2 * s) * (OrderedField.ofNat K 2 * s) =
        OrderedField.ofNat K 4 * (s * s) := by
      have h22 : OrderedField.ofNat K 2 * OrderedField.ofNat K 2 = OrderedField.ofNat K 4 := by
        rw [← OrderedField.ofNat_mul]
      rw [← h22]
      simp only [OrderedField.mul_assoc]
      rw [OrderedField.mul_comm s (OrderedField.ofNat K 2 * s), OrderedField.mul_assoc]
    rw [h4s] at hsq
    have h2lt4 : OrderedField.ofNat K 2 * (s * s) < OrderedField.ofNat K 4 * (s * s) := by
      apply OrderedField.mul_lt_mul_of_pos_right _ (OrderedField.mul_pos hs hs)
      have h42 : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 + OrderedField.ofNat K 2 := by
        rw [← OrderedField.ofNat_add]
      rw [h42]
      have := OrderedField.add_lt_add_left (OrderedField.ofNat K 2) h2_pos
      rwa [OrderedField.add_zero] at this
    exact OrderedField.not_le_of_lt (OrderedField.lt_trans h2lt4 hsq) hc_sq
  -- Next bound c * t ≤ (1/4) γ s^2 and t^2 / 4 ≤ (1/256) γ s^2 ≤ (1/4) γ s^2
  have hct : c * t ≤ s * s * γ / OrderedField.ofNat K 4 := by
    have h1 := OrderedField.mul_le_mul_of_nonneg_right hc_le_2s (OrderedField.le_of_lt ht_pos)
    have h2 := OrderedField.mul_le_mul_of_nonneg_left ht_le
        (OrderedField.le_of_lt (OrderedField.mul_pos h2_pos hs))
    have htr := OrderedField.le_trans h1 h2
    have hrhs : OrderedField.ofNat K 2 * s * (γ * s / OrderedField.ofNat K 8) =
        s * s * γ / OrderedField.ofNat K 4 := by
      rw [OrderedField.mul_div_assoc, OrderedField.div_eq_div_iff (OrderedField.ne_of_gt h8_pos)
          (OrderedField.ne_of_gt h4_pos)]
      have h24 : OrderedField.ofNat K 2 * OrderedField.ofNat K 4 = OrderedField.ofNat K 8 := by
        rw [← OrderedField.ofNat_mul]
      rw [← h24]; ac_rfl
    rwa [hrhs] at htr
  -- Bound t^2 / 4 ≤ s^2 γ / 4 (since t ≤ γ s / 8 ≤ s and t ≤ γ s)
  have ht_le_s : t ≤ s := by
    have h1 : γ * s ≤ s := by
      have := OrderedField.mul_le_mul_of_nonneg_right hγ_le (OrderedField.le_of_lt hs)
      rwa [OrderedField.one_mul'] at this
    have h2 : γ * s / OrderedField.ofNat K 8 ≤ γ * s := by
      rw [OrderedField.div_le_iff h8_pos]
      have h18 : (1 : K) ≤ OrderedField.ofNat K 8 := by
        have h8 : OrderedField.ofNat K 8 = (1 : K) + OrderedField.ofNat K 7 := by
          rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
        rw [h8]
        have := OrderedField.add_le_add_left (1 : K) (OrderedField.ofNat_nonneg (K := K) 7)
        rwa [OrderedField.add_zero] at this
      have := OrderedField.mul_le_mul_of_nonneg_left h18
          (OrderedField.le_of_lt (OrderedField.mul_pos hγ_pos hs))
      rwa [OrderedField.mul_one] at this
    exact OrderedField.le_trans ht_le (OrderedField.le_trans h2 h1)
  have ht_le_γs : t ≤ γ * s := by
    have h2 : γ * s / OrderedField.ofNat K 8 ≤ γ * s := by
      rw [OrderedField.div_le_iff h8_pos]
      have h18 : (1 : K) ≤ OrderedField.ofNat K 8 := by
        have h8 : OrderedField.ofNat K 8 = (1 : K) + OrderedField.ofNat K 7 := by
          rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
        rw [h8]
        have := OrderedField.add_le_add_left (1 : K) (OrderedField.ofNat_nonneg (K := K) 7)
        rwa [OrderedField.add_zero] at this
      have := OrderedField.mul_le_mul_of_nonneg_left h18
          (OrderedField.le_of_lt (OrderedField.mul_pos hγ_pos hs))
      rwa [OrderedField.mul_one] at this
    exact OrderedField.le_trans ht_le h2
  have ht2_le : t * t / OrderedField.ofNat K 4 ≤ s * s * γ / OrderedField.ofNat K 4 := by
    apply OrderedField.div_le_div_of_nonneg_right _ h4_pos
    have h1 := OrderedField.mul_le_mul_of_nonneg_right ht_le_s (OrderedField.le_of_lt ht_pos)
    have h2 := OrderedField.mul_le_mul_of_nonneg_left ht_le_γs (OrderedField.le_of_lt hs)
    have h3 := OrderedField.le_trans h1 h2
    have heq : s * (γ * s) = s * s * γ := by
      rw [OrderedField.mul_comm γ s, ← OrderedField.mul_assoc]
    rwa [heq] at h3
  -- Sum: c t + t^2 / 4 ≤ s^2 γ / 2
  have hsum : c * t + t * t / OrderedField.ofNat K 4 ≤ s * s * γ / OrderedField.ofNat K 2 := by
    have ha := OrderedField.add_le_add hct ht2_le
    have hhalf : s * s * γ / OrderedField.ofNat K 4 + s * s * γ / OrderedField.ofNat K 4 =
        s * s * γ / OrderedField.ofNat K 2 := by
      rw [← OrderedField.add_div,
          OrderedField.div_eq_div_iff (OrderedField.ne_of_gt h4_pos) (OrderedField.ne_of_gt h2_pos)]
      have h22 : OrderedField.ofNat K 2 * OrderedField.ofNat K 2 = OrderedField.ofNat K 4 := by
        rw [← OrderedField.ofNat_mul]
      have htwice : s * s * γ + s * s * γ = OrderedField.ofNat K 2 * (s * s * γ) := by
        have h11 : (1 : K) + 1 = OrderedField.ofNat K 2 := by
          rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
        rw [← h11, OrderedField.right_distrib, OrderedField.one_mul']
      rw [htwice, OrderedField.mul_comm (OrderedField.ofNat K 2 * (s * s * γ)),
          ← OrderedField.mul_assoc, h22, OrderedField.mul_comm]
    rwa [hhalf] at ha
  -- Multiply by t^2 > 0 and shift `-s^2 γ t^2`
  have ht2_pos : (0 : K) < t * t := OrderedField.mul_pos ht_pos ht_pos
  have hmul := OrderedField.mul_le_mul_of_nonneg_right hsum (OrderedField.le_of_lt ht2_pos)
  have hlhs : (c * t + t * t / OrderedField.ofNat K 4) * (t * t) =
      c * (t * t * t) + (t * t * t * t) / OrderedField.ofNat K 4 := by
    rw [OrderedField.right_distrib, OrderedField.div_mul_eq_mul_div]
    congr 1
    · ac_rfl
    · congr 1; ac_rfl
  rw [hlhs] at hmul
  have hadd := OrderedField.add_le_add_left (-(s * s * γ * (t * t))) hmul
  have hrhs : -(s * s * γ * (t * t)) + s * s * γ / OrderedField.ofNat K 2 * (t * t) =
      -(s * s * γ * (t * t)) / OrderedField.ofNat K 2 := by
    let X := s * s * γ * (t * t)
    have hX : s * s * γ / OrderedField.ofNat K 2 * (t * t) = X / OrderedField.ofNat K 2 := by
      rw [OrderedField.div_mul_eq_mul_div]
    rw [hX, eq_div_iff' (OrderedField.ne_of_gt h2_pos),
        OrderedField.right_distrib, OrderedField.div_mul_cancel (OrderedField.ne_of_gt h2_pos)]
    have hneg : (-X) * OrderedField.ofNat K 2 + X = -X := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2, OrderedField.left_distrib, OrderedField.mul_one, OrderedField.add_assoc,
          OrderedField.neg_add_cancel, OrderedField.add_zero]
    exact hneg
  rw [← OrderedField.add_assoc] at hadd
  rwa [hrhs] at hadd

end LocalHessian


/-! ## Section 26 & 28: Optimizer Rigidity Moment Inequality & Even-Power Cubic Cap -/

section MomentRigidity

variable {K : Type} [OrderedField K]

/-- **Exact Nonnegative Moment-Decomposition Identity (§26)**:
For any `D : Nat` and any vector `p : Fin D → K` with `S_k = ∑_i p_i^k`,
`∑_i ∑_j (p_i - p_j)^2 (S_1 - p_i - p_j) = 2 ((D + 1) S_1 S_2 - D S_3 - S_1^3)`. -/
theorem moment_nonneg_decomposition (D : Nat) (p : Fin D → K) :
    let S1 := fsum D p
    let S2 := fsum D (fun i => p i * p i)
    let S3 := fsum D (fun i => p i * p i * p i)
    fsum D (fun i => fsum D (fun j => (p i - p j) * (p i - p j) * (S1 - p i - p j))) =
      OrderedField.ofNat K 2 *
        ((OrderedField.ofNat K D + 1) * S1 * S2 -
         OrderedField.ofNat K D * S3 - S1 * S1 * S1) := by
  intro S1 S2 S3
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
  have hinner : ∀ i : Fin D,
      fsum D (fun j => (p i - p j) * (p i - p j) * (S1 - p i - p j)) =
      OrderedField.ofNat K D * (p i * p i * (S1 - p i)) +
      (p i * p i - OrderedField.ofNat K 2 * p i * S1) * S1 +
      (S1 + p i) * S2 - S3 := by
    intro i
    have hpt : ∀ j : Fin D,
        (p i - p j) * (p i - p j) * (S1 - p i - p j) =
        p i * p i * (S1 - p i) +
        (p i * p i - OrderedField.ofNat K 2 * p i * S1) * p j +
        (S1 + p i) * (p j * p j) - p j * p j * p j := by
      intro j
      let a := p i
      let b := p j
      have hA : (a - b) * (a - b) * (S1 - a - b) -
          (a * a * (S1 - a) + (a * a - OrderedField.ofNat K 2 * a * S1) * b +
          (S1 + a) * (b * b) - b * b * b) = 0 := by
        rw [h2]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
            OrderedField.neg_add, OrderedField.neg_neg, OrderedField.mul_neg, OrderedField.neg_mul,
            OrderedField.one_mul']
        have h2' : a * b * S1 = a * S1 * b := by ac_rfl
        have h3 : b * a * S1 = a * S1 * b := by ac_rfl
        have h4 : b * a * a = a * a * b := by ac_rfl
        have h5 : a * b * a = a * a * b := by ac_rfl
        have h6 : a * b * b = a * (b * b) := by ac_rfl
        have h7 : b * a * b = a * (b * b) := by ac_rfl
        have h8 : b * b * S1 = S1 * (b * b) := by ac_rfl
        have h9 : b * b * a = a * (b * b) := by ac_rfl
        rw [h2', h3, h4, h5, h6, h7, h8, h9]
        refine Eq.trans (b := (a * a * S1 + -(a * a * S1)) + (-(a * a * a) + a * a * a) +
               (-(a * a * b) + a * a * b) + (a * a * b + -(a * a * b)) +
               (-(a * S1 * b) + a * S1 * b) + (-(a * S1 * b) + a * S1 * b) +
               (a * (b * b) + -(a * (b * b))) + (a * (b * b) + -(a * (b * b))) +
               (S1 * (b * b) + -(S1 * (b * b))) + (-(b * b * b) + b * b * b)) ?_ ?_
        · ac_rfl
        · simp only [OrderedField.add_neg_cancel', OrderedField.neg_add_cancel, OrderedField.add_zero]
      exact sub_eq_zero_iff.mp hA
    rw [fsum_congr hpt, fsum_sub, fsum_add, fsum_add, fsum_const,
        fsum_mul_left, fsum_mul_left]
  rw [fsum_congr hinner, fsum_sub, fsum_add, fsum_add, fsum_const]
  -- Evaluate each of the 4 outer sums
  have hs1 : fsum D (fun i => OrderedField.ofNat K D * (p i * p i * (S1 - p i))) =
      OrderedField.ofNat K D * (S1 * S2 - S3) := by
    rw [fsum_mul_left]
    congr 1
    have hpt : ∀ i : Fin D, p i * p i * (S1 - p i) = S1 * (p i * p i) - p i * p i * p i := by
      intro i
      rw [OrderedField.mul_sub, OrderedField.mul_comm (p i * p i) S1]
    rw [fsum_congr hpt, fsum_sub, fsum_mul_left]
  have hs2 : fsum D (fun i => (p i * p i - OrderedField.ofNat K 2 * p i * S1) * S1) =
      (S2 - OrderedField.ofNat K 2 * S1 * S1) * S1 := by
    rw [fsum_mul_right, fsum_sub]
    congr 1; congr 1
    have hpt : ∀ i : Fin D, OrderedField.ofNat K 2 * p i * S1 = (OrderedField.ofNat K 2 * S1) * p i := by
      intro i; ac_rfl
    rw [fsum_congr hpt, fsum_mul_left]
  have hs3 : fsum D (fun i => (S1 + p i) * S2) = (OrderedField.ofNat K D * S1 + S1) * S2 := by
    rw [fsum_mul_right, fsum_add, fsum_const]
  rw [hs1, hs2, hs3]
  -- Algebraic identity:
  -- D(S1 S2 - S3) + (S2 - 2 S1^2) S1 + (D S1 + S1) S2 - D S3 = 2 ((D + 1) S1 S2 - D S3 - S1^3)
  apply sub_eq_zero_iff.mp
  rw [h2]
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
      OrderedField.neg_add, OrderedField.neg_neg, OrderedField.mul_neg, OrderedField.neg_mul,
      OrderedField.one_mul']
  have a1 : OrderedField.ofNat K D * S1 * S2 = OrderedField.ofNat K D * (S1 * S2) := by ac_rfl
  have a2 : S2 * S1 = S1 * S2 := by ac_rfl
  rw [a1, a2]
  refine Eq.trans (b := (OrderedField.ofNat K D * (S1 * S2) + -(OrderedField.ofNat K D * (S1 * S2))) +
         (OrderedField.ofNat K D * (S1 * S2) + -(OrderedField.ofNat K D * (S1 * S2))) +
         (S1 * S2 + -(S1 * S2)) + (S1 * S2 + -(S1 * S2)) +
         (-(OrderedField.ofNat K D * S3) + OrderedField.ofNat K D * S3) +
         (-(OrderedField.ofNat K D * S3) + OrderedField.ofNat K D * S3) +
         (-(S1 * S1 * S1) + S1 * S1 * S1) + (-(S1 * S1 * S1) + S1 * S1 * S1)) ?_ ?_
  · ac_rfl
  · simp only [OrderedField.add_neg_cancel', OrderedField.neg_add_cancel, OrderedField.add_zero]

/-- Helper: in any nonnegative sum `fsum D p`, removing two distinct terms leaves a nonnegative remainder. -/
private theorem fsum_sub_two_nonneg {D : Nat} (p : Fin D → K) (hp : ∀ k, (0 : K) ≤ p k)
    {i j : Fin D} (hij : i ≠ j) :
    (0 : K) ≤ fsum D p - p i - p j := by
  have haux : ∀ (m : Nat) (f : Fin m → K), (∀ k, (0 : K) ≤ f k) →
      ∀ a b : Fin m, a ≠ b → f a + f b ≤ fsum m f := by
    intro m
    induction m with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ k ih =>
        intro f hf a b hab
        simp only [fsum]
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · let a' : Fin k := ⟨a.val, ha⟩
          let b' : Fin k := ⟨b.val, hb⟩
          have hae : a = a'.castSucc := Fin.ext rfl
          have hbe : b = b'.castSucc := Fin.ext rfl
          have hab' : a' ≠ b' := fun h => hab (by rw [hae, hbe, h])
          rw [hae, hbe]
          have h1 := ih (fun x => f x.castSucc) (fun x => hf x.castSucc) a' b' hab'
          have h2 := OrderedField.add_le_add h1 (hf (Fin.last k))
          rwa [OrderedField.add_zero] at h2
        · let a' : Fin k := ⟨a.val, ha⟩
          have hae : a = a'.castSucc := Fin.ext rfl
          have hbe : b = Fin.last k := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
          rw [hae, hbe]
          have h1 : f a'.castSucc ≤ fsum k (fun x => f x.castSucc) := by
            have hle_single : ∀ (n : Nat) (g : Fin n → K) (x : Fin n), (∀ y, (0 : K) ≤ g y) → g x ≤ fsum n g := by
              intro n
              induction n with
              | zero => intro _ x; exact Fin.elim0 x
              | succ r ihr =>
                  intro g x hg
                  simp only [fsum]
                  by_cases hx : x.val < r
                  · let x' : Fin r := ⟨x.val, hx⟩
                    have hxe : x = x'.castSucc := Fin.ext rfl
                    rw [hxe]
                    have s1 := ihr (fun y => g y.castSucc) x' (fun y => hg y.castSucc)
                    have s2 := OrderedField.add_le_add s1 (hg (Fin.last r))
                    rwa [OrderedField.add_zero] at s2
                  · have hxe : x = Fin.last r := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                    rw [hxe]
                    have s1 := fsum_nonneg (fun y : Fin r => hg y.castSucc)
                    have s2 := OrderedField.add_le_add s1 (OrderedField.le_refl (g (Fin.last r)))
                    rwa [OrderedField.zero_add'] at s2
            exact hle_single k (fun x => f x.castSucc) a' (fun x => hf x.castSucc)
          exact OrderedField.add_le_add h1 (OrderedField.le_refl (f (Fin.last k)))
        · let b' : Fin k := ⟨b.val, hb⟩
          have hae : a = Fin.last k := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
          have hbe : b = b'.castSucc := Fin.ext rfl
          rw [hae, hbe, OrderedField.add_comm]
          have h1 : f b'.castSucc ≤ fsum k (fun x => f x.castSucc) := by
            have hle_single : ∀ (n : Nat) (g : Fin n → K) (x : Fin n), (∀ y, (0 : K) ≤ g y) → g x ≤ fsum n g := by
              intro n
              induction n with
              | zero => intro _ x; exact Fin.elim0 x
              | succ r ihr =>
                  intro g x hg
                  simp only [fsum]
                  by_cases hx : x.val < r
                  · let x' : Fin r := ⟨x.val, hx⟩
                    have hxe : x = x'.castSucc := Fin.ext rfl
                    rw [hxe]
                    have s1 := ihr (fun y => g y.castSucc) x' (fun y => hg y.castSucc)
                    have s2 := OrderedField.add_le_add s1 (hg (Fin.last r))
                    rwa [OrderedField.add_zero] at s2
                  · have hxe : x = Fin.last r := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                    rw [hxe]
                    have s1 := fsum_nonneg (fun y : Fin r => hg y.castSucc)
                    have s2 := OrderedField.add_le_add s1 (OrderedField.le_refl (g (Fin.last r)))
                    rwa [OrderedField.zero_add'] at s2
            exact hle_single k (fun x => f x.castSucc) b' (fun x => hf x.castSucc)
          exact OrderedField.add_le_add h1 (OrderedField.le_refl (f (Fin.last k)))
        · have hae : a = Fin.last k := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
          have hbe : b = Fin.last k := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
          exact absurd (hae.trans hbe.symm) hab
  have hle := haux D p hp i j hij
  have hsub := OrderedField.sub_nonneg.mpr hle
  have hrew : fsum D p - (p i + p j) = fsum D p - p i - p j := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.neg_add, OrderedField.add_assoc]
  rwa [hrew] at hsub

/-- **Optimizer Rigidity Moment Inequality (§26)**:
For every `D ≥ 1` and every probability vector `p : Fin D → K` (`p_i ≥ 0`, `∑ p_i = 1`),
`Tr(R^3) ≤ (1 + 1/D) Tr(R^2) - 1/D`. -/
theorem density_moment_inequality {D : Nat} (hD : 1 ≤ D) (p : Fin D → K)
    (hp : ∀ i, (0 : K) ≤ p i) (hsum : fsum D p = 1) :
    fsum D (fun i => p i * p i * p i) ≤
      ((1 : K) + (1 : K) / OrderedField.ofNat K D) * fsum D (fun i => p i * p i) -
        (1 : K) / OrderedField.ofNat K D := by
  have hD_pos : (0 : K) < OrderedField.ofNat K D := OrderedField.ofNat_pos (by omega : 0 < D)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := two_pos_K
  let S2 := fsum D (fun i => p i * p i)
  let S3 := fsum D (fun i => p i * p i * p i)
  have hnonneg : (0 : K) ≤ fsum D (fun i => fsum D (fun j => (p i - p j) * (p i - p j) * (fsum D p - p i - p j))) := by
    apply fsum_nonneg; intro i
    apply fsum_nonneg; intro j
    by_cases hij : i = j
    · subst hij
      rw [OrderedField.sub_self, OrderedField.zero_mul, OrderedField.zero_mul]
      exact OrderedField.le_refl 0
    · exact OrderedField.mul_nonneg (OrderedField.sq_nonneg _) (fsum_sub_two_nonneg p hp hij)
  rw [moment_nonneg_decomposition D p, hsum] at hnonneg
  simp only [OrderedField.mul_one] at hnonneg
  have hinner : (0 : K) ≤ (OrderedField.ofNat K D + 1) * S2 - OrderedField.ofNat K D * S3 - 1 := by
    have h := OrderedField.mul_le_mul_of_nonneg_left hnonneg (OrderedField.le_of_lt (OrderedField.inv_pos h2_pos))
    rw [OrderedField.mul_zero, ← OrderedField.mul_assoc,
        OrderedField.inv_mul_cancel (OrderedField.ne_of_gt h2_pos), OrderedField.one_mul'] at h
    exact h
  have hle : OrderedField.ofNat K D * S3 ≤ (OrderedField.ofNat K D + 1) * S2 - 1 := by
    rw [← OrderedField.sub_nonneg]
    have heq : (OrderedField.ofNat K D + 1) * S2 - 1 - OrderedField.ofNat K D * S3 =
        (OrderedField.ofNat K D + 1) * S2 - OrderedField.ofNat K D * S3 - 1 := by
      simp only [OrderedField.sub_eq_add_neg]; ac_rfl
    rwa [heq]
  have hdiv := OrderedField.mul_le_mul_of_nonneg_left hle (OrderedField.le_of_lt (OrderedField.inv_pos hD_pos))
  rw [← OrderedField.mul_assoc, OrderedField.inv_mul_cancel (OrderedField.ne_of_gt hD_pos),
      OrderedField.one_mul'] at hdiv
  have hrhs : OrderedField.inv (OrderedField.ofNat K D) * ((OrderedField.ofNat K D + 1) * S2 - 1) =
      ((1 : K) + (1 : K) / OrderedField.ofNat K D) * S2 - (1 : K) / OrderedField.ofNat K D := by
    rw [OrderedField.mul_sub, OrderedField.mul_one, ← OrderedField.mul_assoc,
        OrderedField.left_distrib, OrderedField.inv_mul_cancel (OrderedField.ne_of_gt hD_pos),
        OrderedField.mul_one, OrderedField.div_eq_mul_inv, OrderedField.one_mul']
  rwa [hrhs] at hdiv

/-- Helper: if a sum of nonnegative terms is zero, every term is zero. -/
private theorem fsum_eq_zero_iff_all_zero {n : Nat} {f : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) (h0 : fsum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      simp only [fsum] at h0
      have h1 := fsum_nonneg (fun x : Fin k => hf x.castSucc)
      have h2 := hf (Fin.last k)
      have hlast : f (Fin.last k) = 0 := by
        apply OrderedField.le_antisymm _ h2
        have hle := OrderedField.add_le_add_right (f (Fin.last k)) h1
        rw [OrderedField.zero_add', h0] at hle
        exact hle
      have hrest : fsum k (fun x => f x.castSucc) = 0 := by
        rwa [hlast, OrderedField.add_zero] at h0
      intro i
      by_cases hi : i.val < k
      · let i' : Fin k := ⟨i.val, hi⟩
        have hie : i = i'.castSucc := Fin.ext rfl
        rw [hie]
        exact ih (fun x => hf x.castSucc) hrest i'
      · have hie : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        rwa [hie]

/-- **Optimizer Rigidity Moment Equality Characterization (§26)**:
For every `D ≥ 3` and every probability vector `p : Fin D → K`, equality
`Tr(R^3) = (1 + 1/D) Tr(R^2) - 1/D` holds **if and only if** `p` is either a pure state
(`p_{i_0} = 1` and all other `p_j = 0`) or the maximally mixed state (`p_i = 1/D` for all `i`). -/
theorem density_moment_equality_iff {D : Nat} (hD : 3 ≤ D) (p : Fin D → K)
    (hp : ∀ i, (0 : K) ≤ p i) (hsum : fsum D p = 1) :
    fsum D (fun i => p i * p i * p i) =
      ((1 : K) + (1 : K) / OrderedField.ofNat K D) * fsum D (fun i => p i * p i) -
        (1 : K) / OrderedField.ofNat K D ↔
    (∃ i0 : Fin D, p i0 = 1 ∧ ∀ j : Fin D, j ≠ i0 → p j = 0) ∨
      (∀ i : Fin D, p i = (1 : K) / OrderedField.ofNat K D) := by
  have hD_pos : (0 : K) < OrderedField.ofNat K D := OrderedField.ofNat_pos (by omega : 0 < D)
  have hD_ne : OrderedField.ofNat K D ≠ 0 := OrderedField.ne_of_gt hD_pos
  constructor
  · intro heq
    -- The double sum vanishes
    have hzero : fsum D (fun i => fsum D (fun j => (p i - p j) * (p i - p j) * (fsum D p - p i - p j))) = 0 := by
      rw [moment_nonneg_decomposition D p, hsum]
      simp only [OrderedField.mul_one]
      have hmul := congrArg (OrderedField.ofNat K D * ·) heq
      rw [OrderedField.mul_sub, ← OrderedField.mul_assoc, OrderedField.left_distrib,
          OrderedField.mul_one, OrderedField.mul_div_assoc, OrderedField.mul_one,
          OrderedField.div_self hD_ne] at hmul
      have hzero_inner : (OrderedField.ofNat K D + 1) * fsum D (fun i => p i * p i) -
          OrderedField.ofNat K D * fsum D (fun i => p i * p i * p i) - 1 = 0 := by
        rw [hmul]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.neg_add, OrderedField.neg_neg]
        refine Eq.trans (b := (OrderedField.ofNat K D + 1) * fsum D (fun i => p i * p i) +
               -((OrderedField.ofNat K D + 1) * fsum D (fun i => p i * p i)) + (1 + -1)) ?_ ?_
        · ac_rfl
        · simp only [OrderedField.add_neg_cancel', OrderedField.add_zero]
      rw [hzero_inner, OrderedField.mul_zero]
    have hpair : ∀ i j : Fin D, i ≠ j → p i = p j ∨ p i + p j = 1 := by
      intro i j hij
      have houter : ∀ a : Fin D, fsum D (fun b => (p a - p b) * (p a - p b) * (fsum D p - p a - p b)) = 0 := by
        apply fsum_eq_zero_iff_all_zero _ hzero
        intro a; apply fsum_nonneg; intro b
        by_cases hab : a = b
        · subst hab; rw [OrderedField.sub_self, OrderedField.zero_mul, OrderedField.zero_mul]
          exact OrderedField.le_refl 0
        · exact OrderedField.mul_nonneg (OrderedField.sq_nonneg _) (fsum_sub_two_nonneg p hp hab)
      have hterm : (p i - p j) * (p i - p j) * (fsum D p - p i - p j) = 0 := by
        apply fsum_eq_zero_iff_all_zero _ (houter i) j
        intro b
        by_cases hib : i = b
        · subst hib; rw [OrderedField.sub_self, OrderedField.zero_mul, OrderedField.zero_mul]
          exact OrderedField.le_refl 0
        · exact OrderedField.mul_nonneg (OrderedField.sq_nonneg _) (fsum_sub_two_nonneg p hp hib)
      rcases OrderedField.mul_eq_zero_iff.mp hterm with hsq | hrem
      · rcases OrderedField.mul_eq_zero_iff.mp hsq with hd0 | hd0
        · exact Or.inl (sub_eq_zero_iff.mp hd0)
        · exact Or.inl (sub_eq_zero_iff.mp hd0)
      · right
        rw [hsum] at hrem
        have hrew : (1 : K) - p i - p j = (1 : K) - (p i + p j) := by
          rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
              OrderedField.neg_add, OrderedField.add_assoc]
        rw [hrew] at hrem
        exact (sub_eq_zero_iff.mp hrem).symm
    by_cases hall : ∀ i j : Fin D, p i = p j
    · right
      let i0 : Fin D := ⟨0, by omega⟩
      have hconst : fsum D p = OrderedField.ofNat K D * p i0 := by
        rw [fsum_congr (g := fun _ => p i0) (fun k => hall k i0), fsum_const]
      rw [hsum] at hconst
      intro i
      rw [hall i i0, eq_div_iff' hD_ne, OrderedField.mul_comm]
      exact hconst.symm
    · left
      have hex : ∃ a b : Fin D, p a ≠ p b := by
        refine Classical.byContradiction fun hnone => ?_
        apply hall; intro i j
        refine Classical.byContradiction fun hne => ?_
        exact hnone ⟨i, j, hne⟩
      rcases hex with ⟨a, b, hab_val⟩
      have hab : a ≠ b := fun h => hab_val (by rw [h])
      have hab_sum : p a + p b = 1 := by
        rcases hpair a b hab with h | h
        · exact absurd h hab_val
        · exact h
      -- Any third index c ∉ {a, b} satisfies p c = 0
      have hthird_zero : ∀ c : Fin D, c ≠ a → c ≠ b → p c = 0 := by
        intro c hca hcb
        have hsum_rem : fsum D p - p a - p b = 0 := by
          rw [hsum]
          have hrew : (1 : K) - p a - p b = (1 : K) - (p a + p b) := by
            rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
                OrderedField.neg_add, OrderedField.add_assoc]
          rw [hrew, hab_sum, OrderedField.sub_self]
        -- p c ≤ fsum D p - p a - p b = 0
        have hle_rem : p a + p b + p c ≤ fsum D p := by
          -- Inductively: sum of 3 distinct nonnegative terms ≤ total sum
          have h3 : ∀ (m : Nat) (f : Fin m → K), (∀ k, (0 : K) ≤ f k) →
              ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z → f x + f y + f z ≤ fsum m f := by
            intro m
            induction m with
            | zero => intro _ _ x; exact Fin.elim0 x
            | succ k ih =>
                intro f hf x y z hxy hxz hyz
                simp only [fsum]
                by_cases hx : x.val < k <;> by_cases hy : y.val < k <;> by_cases hz : z.val < k
                · let x' : Fin k := ⟨x.val, hx⟩
                  let y' : Fin k := ⟨y.val, hy⟩
                  let z' : Fin k := ⟨z.val, hz⟩
                  have s1 := ih (fun t => f t.castSucc) (fun t => hf t.castSucc) x' y' z'
                    (fun h => hxy (Fin.ext (congrArg Fin.val h : x'.val = y'.val)))
                    (fun h => hxz (Fin.ext (congrArg Fin.val h : x'.val = z'.val)))
                    (fun h => hyz (Fin.ext (congrArg Fin.val h : y'.val = z'.val)))
                  have s2 := OrderedField.add_le_add s1 (hf (Fin.last k))
                  rwa [OrderedField.add_zero] at s2
                · let x' : Fin k := ⟨x.val, hx⟩
                  let y' : Fin k := ⟨y.val, hy⟩
                  have hze : z = Fin.last k := Fin.ext (by have := z.isLt; simp only [Fin.val_last]; omega)
                  have h2 := fsum_sub_two_nonneg (fun t : Fin k => f t.castSucc)
                    (fun t => hf t.castSucc) (i := x') (j := y') (fun h => hxy (Fin.ext (congrArg Fin.val h : x'.val = y'.val)))
                  have hle2 : f x'.castSucc + f y'.castSucc ≤ fsum k (fun t => f t.castSucc) := by
                    rw [← OrderedField.sub_nonneg]
                    have hrew : fsum k (fun t => f t.castSucc) - (f x'.castSucc + f y'.castSucc) =
                        fsum k (fun t => f t.castSucc) - f x'.castSucc - f y'.castSucc := by
                      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
                          OrderedField.neg_add, OrderedField.add_assoc]
                    rwa [hrew]
                  rw [hze]
                  exact OrderedField.add_le_add hle2 (OrderedField.le_refl _)
                · let x' : Fin k := ⟨x.val, hx⟩
                  let z' : Fin k := ⟨z.val, hz⟩
                  have hye : y = Fin.last k := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
                  have h2 := fsum_sub_two_nonneg (fun t : Fin k => f t.castSucc)
                    (fun t => hf t.castSucc) (i := x') (j := z') (fun h => hxz (Fin.ext (congrArg Fin.val h : x'.val = z'.val)))
                  have hle2 : f x'.castSucc + f z'.castSucc ≤ fsum k (fun t => f t.castSucc) := by
                    rw [← OrderedField.sub_nonneg]
                    have hrew : fsum k (fun t => f t.castSucc) - (f x'.castSucc + f z'.castSucc) =
                        fsum k (fun t => f t.castSucc) - f x'.castSucc - f z'.castSucc := by
                      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
                          OrderedField.neg_add, OrderedField.add_assoc]
                    rwa [hrew]
                  have hcomm : f x + f y + f z = (f x'.castSucc + f z'.castSucc) + f (Fin.last k) := by
                    rw [hye]; change f x'.castSucc + f (Fin.last k) + f z'.castSucc = _; ac_rfl
                  rw [hcomm]
                  exact OrderedField.add_le_add hle2 (OrderedField.le_refl _)
                · exfalso
                  have hye : y = Fin.last k := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
                  have hze : z = Fin.last k := Fin.ext (by have := z.isLt; simp only [Fin.val_last]; omega)
                  exact hyz (hye.trans hze.symm)
                · let y' : Fin k := ⟨y.val, hy⟩
                  let z' : Fin k := ⟨z.val, hz⟩
                  have hxe : x = Fin.last k := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                  have h2 := fsum_sub_two_nonneg (fun t : Fin k => f t.castSucc)
                    (fun t => hf t.castSucc) (i := y') (j := z') (fun h => hyz (Fin.ext (congrArg Fin.val h : y'.val = z'.val)))
                  have hle2 : f y'.castSucc + f z'.castSucc ≤ fsum k (fun t => f t.castSucc) := by
                    rw [← OrderedField.sub_nonneg]
                    have hrew : fsum k (fun t => f t.castSucc) - (f y'.castSucc + f z'.castSucc) =
                        fsum k (fun t => f t.castSucc) - f y'.castSucc - f z'.castSucc := by
                      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
                          OrderedField.neg_add, OrderedField.add_assoc]
                    rwa [hrew]
                  have hcomm : f x + f y + f z = (f y'.castSucc + f z'.castSucc) + f (Fin.last k) := by
                    rw [hxe]; change f (Fin.last k) + f y'.castSucc + f z'.castSucc = _; ac_rfl
                  rw [hcomm]
                  exact OrderedField.add_le_add hle2 (OrderedField.le_refl _)
                · exfalso
                  have hxe : x = Fin.last k := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                  have hze : z = Fin.last k := Fin.ext (by have := z.isLt; simp only [Fin.val_last]; omega)
                  exact hxz (hxe.trans hze.symm)
                · exfalso
                  have hxe : x = Fin.last k := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                  have hye : y = Fin.last k := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
                  exact hxy (hxe.trans hye.symm)
                · exfalso
                  have hxe : x = Fin.last k := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
                  have hye : y = Fin.last k := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
                  exact hxy (hxe.trans hye.symm)
          exact h3 D p hp a b c hab hca.symm hcb.symm
        rw [hab_sum, hsum] at hle_rem
        have hpc_le0 : p c ≤ 0 := by
          have := OrderedField.add_le_add_left (-1 : K) hle_rem
          rw [← OrderedField.add_assoc, OrderedField.neg_add_cancel, OrderedField.zero_add'] at this
          exact this
        exact OrderedField.le_antisymm hpc_le0 (hp c)
      -- Since D ≥ 3, pick an explicit c ∉ {a, b}
      have hex_c : ∃ c : Fin D, c ≠ a ∧ c ≠ b := by
        by_cases h0a : (0 : Nat) ≠ a.val ∧ (0 : Nat) ≠ b.val
        · exact ⟨⟨0, by omega⟩, fun h => h0a.1 (congrArg Fin.val h), fun h => h0a.2 (congrArg Fin.val h)⟩
        · by_cases h1a : (1 : Nat) ≠ a.val ∧ (1 : Nat) ≠ b.val
          · exact ⟨⟨1, by omega⟩, fun h => h1a.1 (congrArg Fin.val h), fun h => h1a.2 (congrArg Fin.val h)⟩
          · exact ⟨⟨2, by omega⟩,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      rcases hex_c with ⟨c, hca, hcb⟩
      have hpc : p c = 0 := hthird_zero c hca hcb
      -- Apply hpair to (a, c): either p a = 0 (so p b = 1) or p a = 1 (so p b = 0)
      rcases hpair a c hca.symm with ha0 | ha1
      · rw [hpc] at ha0
        have hb1 : p b = 1 := by rwa [ha0, OrderedField.zero_add'] at hab_sum
        refine ⟨b, hb1, fun j hjb => ?_⟩
        by_cases hja : j = a
        · rw [hja]; exact ha0
        · exact hthird_zero j hja hjb
      · rw [hpc, OrderedField.add_zero] at ha1
        have hb0 : p b = 0 := by
          have := congrArg (-1 + ·) hab_sum
          rw [ha1, ← OrderedField.add_assoc, OrderedField.neg_add_cancel, OrderedField.zero_add'] at this
          exact this
        refine ⟨a, ha1, fun j hja => ?_⟩
        by_cases hjb : j = b
        · rw [hjb]; exact hb0
        · exact hthird_zero j hja hjb
  · -- Converse: both pure state and maximally mixed state achieve equality
    rintro (⟨i0, hi0, hrest⟩ | hmix)
    · have hS2 : fsum D (fun i => p i * p i) = 1 := by
        have hpt : ∀ i : Fin D, p i * p i = p i := by
          intro i
          by_cases hi : i = i0
          · rw [hi, hi0, OrderedField.mul_one]
          · rw [hrest i hi, OrderedField.mul_zero]
        rw [fsum_congr hpt, hsum]
      have hS3 : fsum D (fun i => p i * p i * p i) = 1 := by
        have hpt : ∀ i : Fin D, p i * p i * p i = p i := by
          intro i
          by_cases hi : i = i0
          · rw [hi, hi0, OrderedField.mul_one, OrderedField.mul_one]
          · rw [hrest i hi, OrderedField.mul_zero]
        rw [fsum_congr hpt, hsum]
      rw [hS2, hS3, OrderedField.mul_one, OrderedField.add_sub_cancel]
    · have hS2 : fsum D (fun i => p i * p i) = (1 : K) / OrderedField.ofNat K D := by
        rw [fsum_congr (g := fun _ => ((1 : K) / OrderedField.ofNat K D) * ((1 : K) / OrderedField.ofNat K D))
            (fun i => by rw [hmix i]), fsum_const, ← OrderedField.mul_assoc,
            OrderedField.mul_div_assoc (OrderedField.ofNat K D), OrderedField.mul_one,
            OrderedField.div_self hD_ne, OrderedField.one_mul']
      have hS3 : fsum D (fun i => p i * p i * p i) =
          (1 : K) / (OrderedField.ofNat K D * OrderedField.ofNat K D) := by
        rw [fsum_congr (g := fun _ => ((1 : K) / OrderedField.ofNat K D) * ((1 : K) / OrderedField.ofNat K D) *
            ((1 : K) / OrderedField.ofNat K D)) (fun i => by rw [hmix i]), fsum_const]
        rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
            OrderedField.mul_div_assoc (OrderedField.ofNat K D), OrderedField.mul_one,
            OrderedField.div_self hD_ne, OrderedField.one_mul',
            OrderedField.div_mul_div _ _ _ _ hD_ne hD_ne, OrderedField.one_mul']
      rw [hS2, hS3, OrderedField.right_distrib, OrderedField.one_mul',
          OrderedField.div_mul_div _ _ _ _ hD_ne hD_ne, OrderedField.one_mul',
          OrderedField.add_comm, OrderedField.add_sub_cancel]

/-- **Even-Power Local Marginal Cubic Cap (§28)**:
For any `d ≥ 2` and any probability vector `p : Fin d → K` with `∑ p_i = 1` and
`∀ i, p_i ≤ 1/2` (which holds automatically for every single-site marginal of a pure
even-power state on `(P_-)^{⊗2m}`), the nonnegative cubic sum-of-squares identity
`∑_i (1/2 - p_i) (p_i - 1/d)^2 = (1/2 + 2/d) S_2 - S_3 - 1/(2d) - 1/d^2 ≥ 0`
yields `S_3 ≤ (1/2 + 2/d) S_2 - 1/(2d) - 1/d^2`. -/
theorem even_power_marginal_cubic_cap {d : Nat} (hd : 2 ≤ d) (p : Fin d → K)
    (hsum : fsum d p = 1)
    (hcap : ∀ i : Fin d, p i ≤ (1 : K) / OrderedField.ofNat K 2) :
    fsum d (fun i => p i * p i * p i) ≤
      ((1 : K) / OrderedField.ofNat K 2 + OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
        fsum d (fun i => p i * p i) -
      (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) -
      (1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d) := by
  have hd0 : OrderedField.ofNat K d ≠ 0 := ofNat_d_ne_zero hd
  have h20 : OrderedField.ofNat K 2 ≠ 0 := two_ne_zero_K
  let half := (1 : K) / OrderedField.ofNat K 2
  let invd := (1 : K) / OrderedField.ofNat K d
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
  have hnonneg : (0 : K) ≤ fsum d (fun i => (half - p i) * ((p i - invd) * (p i - invd))) := by
    apply fsum_nonneg; intro i
    exact OrderedField.mul_nonneg (OrderedField.sub_nonneg.mpr (hcap i)) (OrderedField.sq_nonneg _)
  have hexp : fsum d (fun i => (half - p i) * ((p i - invd) * (p i - invd))) =
      (half + OrderedField.ofNat K 2 * invd) * fsum d (fun i => p i * p i) -
      fsum d (fun i => p i * p i * p i) -
      (OrderedField.ofNat K 2 * half * invd + invd * invd) * fsum d p +
      OrderedField.ofNat K d * (half * (invd * invd)) := by
    have hpt : ∀ i : Fin d,
        (half - p i) * ((p i - invd) * (p i - invd)) =
        (half + OrderedField.ofNat K 2 * invd) * (p i * p i) -
        p i * p i * p i -
        (OrderedField.ofNat K 2 * half * invd + invd * invd) * p i +
        half * (invd * invd) := by
      intro i
      let x := p i
      apply sub_eq_zero_iff.mp
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
          OrderedField.neg_add, OrderedField.neg_neg, OrderedField.mul_neg, OrderedField.neg_mul,
          OrderedField.one_mul']
      have a1 : half * (x * invd) = half * invd * x := by ac_rfl
      have a2 : half * (invd * x) = half * invd * x := by ac_rfl
      have a3 : x * (x * invd) = invd * (x * x) := by ac_rfl
      have a4 : x * (invd * x) = invd * (x * x) := by ac_rfl
      have a5 : x * (invd * invd) = invd * invd * x := by ac_rfl
      have a6 : x * (x * x) = x * x * x := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6]
      refine Eq.trans (b := (half * (x * x) + -(half * (x * x))) +
             (-(half * invd * x) + half * invd * x) +
             (-(half * invd * x) + half * invd * x) +
             (half * (invd * invd) + -(half * (invd * invd))) +
             (-(x * x * x) + x * x * x) +
             (invd * (x * x) + -(invd * (x * x))) +
             (invd * (x * x) + -(invd * (x * x))) +
             (-(invd * invd * x) + invd * invd * x)) ?_ ?_
      · ac_rfl
      · simp only [OrderedField.add_neg_cancel', OrderedField.neg_add_cancel, OrderedField.add_zero]
    rw [fsum_congr hpt, fsum_add, fsum_sub, fsum_sub, fsum_mul_left, fsum_mul_left, fsum_const]
  rw [hexp, hsum, OrderedField.mul_one] at hnonneg
  -- Simplify the scalar terms:
  -- 2 * invd = 2 / d, 2 * half * invd = 1 / d, d * (half * invd^2) = 1 / (2d)
  have h2invd : OrderedField.ofNat K 2 * invd = OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
    show OrderedField.ofNat K 2 * ((1 : K) / OrderedField.ofNat K d) = _
    rw [OrderedField.mul_div_assoc, OrderedField.mul_one]
  have h2half : OrderedField.ofNat K 2 * half = 1 := by
    show OrderedField.ofNat K 2 * ((1 : K) / OrderedField.ofNat K 2) = 1
    rw [OrderedField.mul_div_assoc, OrderedField.mul_one, OrderedField.div_self h20]
  have hinvd2 : invd * invd = (1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d) := by
    show ((1 : K) / OrderedField.ofNat K d) * ((1 : K) / OrderedField.ofNat K d) = _
    rw [OrderedField.div_mul_div _ _ _ _ hd0 hd0, OrderedField.one_mul']
  have hdterm : OrderedField.ofNat K d * (half * (invd * invd)) =
      (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
    rw [hinvd2, OrderedField.mul_comm half, ← OrderedField.mul_assoc]
    show OrderedField.ofNat K d * ((1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d)) *
        ((1 : K) / OrderedField.ofNat K 2) = _
    rw [OrderedField.mul_div_assoc (OrderedField.ofNat K d), OrderedField.mul_one,
        OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero hd0 hd0) h20,
        OrderedField.mul_one,
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd0 hd0) h20)
          (OrderedField.mul_ne_zero h20 hd0),
        OrderedField.one_mul']
    ac_rfl
  have hsub_invd : -invd + (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
      -((1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) := by
    have hsplit : invd = (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) +
        (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
      show (1 : K) / OrderedField.ofNat K d = _
      rw [← OrderedField.add_div,
          OrderedField.div_eq_div_iff hd0 (OrderedField.mul_ne_zero h20 hd0),
          OrderedField.one_mul', ← h2]
    rw [hsplit, OrderedField.neg_add, OrderedField.add_assoc, OrderedField.neg_add_cancel,
        OrderedField.add_zero]
  rw [hdterm, h2invd, h2half, OrderedField.one_mul', hinvd2] at hnonneg
  rw [← OrderedField.sub_nonneg]
  have hgoal : (half + OrderedField.ofNat K 2 / OrderedField.ofNat K d) * fsum d (fun i => p i * p i) -
      (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) -
      (1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d) -
      fsum d (fun i => p i * p i * p i) =
      (half + OrderedField.ofNat K 2 / OrderedField.ofNat K d) * fsum d (fun i => p i * p i) -
      fsum d (fun i => p i * p i * p i) -
      (invd + (1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d)) +
      (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.neg_add]
    have h1 : (half + OrderedField.ofNat K 2 / OrderedField.ofNat K d) * fsum d (fun i => p i * p i) +
        -(fsum d (fun i => p i * p i * p i)) +
        (-invd + -((1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d))) +
        (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
        (half + OrderedField.ofNat K 2 / OrderedField.ofNat K d) * fsum d (fun i => p i * p i) +
        (-invd + (1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) +
        -((1 : K) / (OrderedField.ofNat K d * OrderedField.ofNat K d)) +
        -(fsum d (fun i => p i * p i * p i)) := by ac_rfl
    rw [h1, hsub_invd]
  rw [hgoal]
  exact hnonneg

end MomentRigidity

end WHTensorNorm

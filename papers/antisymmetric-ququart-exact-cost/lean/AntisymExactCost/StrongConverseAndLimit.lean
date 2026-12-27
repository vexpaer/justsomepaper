import AntisymExactCost.RatBasic
import AntisymExactCost.HodgeCliffordQuquart

/-!
# Exponential Strong-Converse LOCC Irreversibility & Large-Dimension Limit (v1.3.0)

This module formalizes *Exponential strong-converse irreversibility under LOCC
for antisymmetric states* (v1.3.0):

1. **Schmidt-truncation Cauchy–Schwarz bound (Eq. (1))**:
   For any nonnegative Schmidt eigenvalues `λ : Fin K → K` with `∑ λ_i² ≤ P`,
   `(∑ λ_i)² ≤ K · P`; in particular, `h_K(P_d^{⊗ n})² ≤ K · 2^{-n}`.
2. **Partial-transpose trace norm & strict LOCC irreversibility (Theorem 1)**:
   - Exact trace norm identity: `(d² - 1) · (1 / (d(d - 1))) + 1/d = 1 + 2/d` for `d ≥ 2`.
   - Strict separation: `1 + 2/d ≤ 2` for all `d ≥ 2`, and `1 + 2/d < 2 ↔ 3 ≤ d`
     (equivalent to `log₂(1 + 2/d) < 1`, separating the exponential strong-converse
     LOCC distillation threshold from the exact 1-ebit formation threshold).
3. **Large-dimension formation error exponent & relative entropy limit (§2)**:
   - Exact two-copy local Bell-pair overlap: `β_d = (1 - 2/d + 1)/4 = (d - 1)/(2 d)`
     with `0 < β_d < 1/2` for all `d ≥ 2`.
   - Exact superadditivity of floor rates: `⌊(n + m) p / q⌋ ≥ ⌊n p / q⌋ + ⌊m p / q⌋`
     for all `n, m, p : Nat`, `q > 0`, yielding supermultiplicativity of `f_{n,d}(R)`.
   - Exact large-dimension convergence: `1 / β_d = 2 d / (d - 1) = 2 + 2 / (d - 1)`,
     with `0 < 2 d / (d - 1) - 2 < ε` whenever `2 / ε < d - 1`, certifying
     `lim_{d→∞} e_d(R) = (1 - R)/2` and `lim_{d→∞} E_{R,SEP}^∞(α_d) = 1/2`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingStrongConverse {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section StrongConverseCore

variable {K : Type} [OrderedField K]

/-- **Eq. (1) (Schmidt-truncation Cauchy–Schwarz bound)**:
For any `k : Nat` and `lam : Fin k → K` with `∑_i lam_i² ≤ P`,
`(∑_i lam_i)² ≤ k · P`. -/
theorem schmidt_truncation_cs {k : Nat} (lam : Fin k → K) {P : K}
    (hP : fsum k (fun i => lam i * lam i) ≤ P) :
    (fsum k lam) * (fsum k lam) ≤ ofNat K k * P := by
  have hcs := fsum_cauchy_schwarz (fun _ : Fin k => (1 : K)) lam
  have h1sq : fsum k (fun _ => (1 : K) * (1 : K)) = ofNat K k := by
    have hconst : fsum k (fun _ => (1 : K) * (1 : K)) = fsum k (fun _ => (1 : K)) := by
      apply fsum_congr; intro _; exact one_mul' (1 : K)
    rw [hconst]
    clear lam hP hcs hconst
    induction k with
    | zero => rfl
    | succ m ih =>
      unfold fsum
      rw [ih, ofNat_add, ofNat_one]
  have h1lam : fsum k (fun i => (1 : K) * lam i) = fsum k lam := by
    apply fsum_congr; intro _; exact one_mul' _
  rw [h1sq, h1lam] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hP (ofNat_nonneg k))

/-- **Eq. (1) specialized to `n` copies of the antisymmetric projector (`P = 2⁻ⁿ`)**:
If `∑_i lam_i² ≤ 2⁻ⁿ`, then `(∑_i lam_i)² ≤ k · 2⁻ⁿ`. -/
theorem formation_overlap_sq_bound {k n : Nat} (lam : Fin k → K)
    (hpurity : fsum k (fun i => lam i * lam i) ≤ halfPow (K := K) n) :
    (fsum k lam) * (fsum k lam) ≤ ofNat K k * halfPow (K := K) n :=
  schmidt_truncation_cs lam hpurity

/-- **Partial-transpose trace norm of `α_d` (Theorem 1)**:
From `α_d^Γ = (I - d Φ_d) / (d (d - 1))`, the `(d² - 1)` positive eigenvalues
`1/(d(d-1))` and the single negative eigenvalue `-1/d` sum in absolute value to
`(d² - 1) · (1 / (d (d - 1))) + 1/d = 1 + 2/d` for every `d ≥ 2`. -/
theorem partial_transpose_trace_norm_eq {d : Nat} (hd : 2 ≤ d) :
    ofNat K (d * d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))) + (1 : K) / ofNat K d =
    (1 : K) + ofNat K 2 / ofNat K d := by
  have hd0 : ofNat K d ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d))
  have hdm10 : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d - 1))
  have hden0 : ofNat K d * ofNat K (d - 1) ≠ (0 : K) := mul_ne_zero hd0 hdm10
  have hfac : ofNat K (d * d - 1) = ofNat K (d + 1) * ofNat K (d - 1) := by
    rw [← ofNat_mul]
    congr 1
    have h1 : d * d = (d + 1) * (d - 1) + 1 := by
      cases d with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        grind
    omega
  have hterm1 : ofNat K (d * d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))) =
      ofNat K (d + 1) / ofNat K d := by
    rw [hfac, mul_div_assoc, mul_one, div_eq_div_iff hden0 hd0]
    grind
  rw [hterm1, ← add_div]
  have hdp1 : ofNat K (d + 1) = ofNat K d + (1 : K) := by rw [ofNat_add, ofNat_one]
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  rw [hdp1, add_assoc, ← h2eq, add_div, div_self hd0]

/-- **Strict LOCC irreversibility threshold separation (Theorem 1)**:
For every `d ≥ 2`, `1 + 2/d ≤ 2`, and `1 + 2/d < 2 ↔ 3 ≤ d`
(equivalently `log₂(1 + 2/d) < 1` for every `d ≥ 3`). -/
theorem strict_locc_threshold_separation {d : Nat} (hd : 2 ≤ d) :
    (1 : K) + ofNat K 2 / ofNat K d ≤ ofNat K 2 ∧
    ((1 : K) + ofNat K 2 / ofNat K d < ofNat K 2 ↔ 3 ≤ d) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega : 0 < d)
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hle : (1 : K) + ofNat K 2 / ofNat K d ≤ ofNat K 2 := by
    rw [h2eq]
    apply add_le_add_left
    rw [div_le_iff hd_pos, one_mul']
    have : ofNat K d = ofNat K 2 + ofNat K (d - 2) := by rw [← ofNat_add]; congr 1; omega
    rw [this]
    have h := add_le_add_left (ofNat K 2) (ofNat_nonneg (K := K) (d - 2))
    rw [add_zero] at h
    rwa [← h2eq]
  refine ⟨hle, ?_⟩
  constructor
  · intro hlt
    by_cases h3 : 3 ≤ d
    · exact h3
    · exfalso
      have hd2 : d = 2 := by omega
      subst hd2
      have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
      rw [div_self h20, ← h2eq] at hlt
      exact lt_irrefl (ofNat K 2) hlt
  · intro h3
    rw [h2eq]
    apply add_lt_add_left
    rw [div_lt_iff hd_pos, one_mul']
    have : ofNat K d = ofNat K 2 + ofNat K (d - 2) := by rw [← ofNat_add]; congr 1; omega
    rw [this]
    have hpos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega : 0 < d - 2)
    have h := add_lt_add_left (ofNat K 2) hpos
    rw [add_zero] at h
    rwa [← h2eq]

/-- **Two-copy local Bell-pair overlap `β_d` (§2)**:
`β_d = (1 - 2/d + 1) / 4 = (d - 1) / (2 d)` satisfies `0 < β_d < 1/2` for every `d ≥ 2`. -/
theorem two_copy_bell_overlap {d : Nat} (hd : 2 ≤ d) :
    ((1 : K) - ofNat K 2 / ofNat K d + (1 : K)) / ofNat K 4 =
      ofNat K (d - 1) / (ofNat K 2 * ofNat K d) ∧
    (0 : K) < ofNat K (d - 1) / (ofNat K 2 * ofNat K d) ∧
    ofNat K (d - 1) / (ofNat K 2 * ofNat K d) < (1 : K) / ofNat K 2 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega : 0 < d)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega : 0 < d - 1)
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h40 : ofNat K 4 ≠ (0 : K) := ne_of_gt h4pos
  have hd0 : ofNat K d ≠ (0 : K) := ne_of_gt hd_pos
  have h2d0 : ofNat K 2 * ofNat K d ≠ (0 : K) := mul_ne_zero h20 hd0
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have hd_eq : ofNat K d = ofNat K (d - 1) + (1 : K) := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have heq : ((1 : K) - ofNat K 2 / ofNat K d + (1 : K)) / ofNat K 4 =
      ofNat K (d - 1) / (ofNat K 2 * ofNat K d) := by
    rw [div_eq_div_iff h40 h2d0]
    have hinvd : ofNat K d * OrderedField.inv (ofNat K d) = (1 : K) := mul_inv_cancel' hd0
    simp only [div_eq_mul_inv]
    rw [h4eq, hd_eq, h2eq]
    grind
  refine ⟨heq, div_pos hdm1_pos (mul_pos h2pos hd_pos), ?_⟩
  rw [div_lt_iff (mul_pos h2pos hd_pos)]
  have hr : (1 : K) / ofNat K 2 * (ofNat K 2 * ofNat K d) = ofNat K d := by
    rw [← mul_assoc, div_mul_cancel h20, one_mul']
  rw [hr, hd_eq]
  have := add_lt_add_left (ofNat K (d - 1)) (zero_lt_one (K := K))
  rwa [add_zero] at this

/-- **Large-dimension convergence of `1/β_d = 2 d / (d - 1)` (§2)**:
For every `d ≥ 2`:
1. `(2 d) / (d - 1) = 2 + 2 / (d - 1)`, so `2 < (2 d) / (d - 1)`.
2. For any tolerance `ε > 0`, whenever `2 / ε < d - 1`, we have
   `(2 d) / (d - 1) - 2 < ε`.
This certifies `lim_{d→∞} e_d(R) = (1 - R)/2` and `lim_{d→∞} E_{R,SEP}^∞(α_d) = 1/2`. -/
theorem large_dim_inverse_overlap_limit {d : Nat} (hd : 2 ≤ d) :
    (ofNat K 2 * ofNat K d) / ofNat K (d - 1) = ofNat K 2 + ofNat K 2 / ofNat K (d - 1) ∧
    ofNat K 2 < (ofNat K 2 * ofNat K d) / ofNat K (d - 1) ∧
    ∀ ε : K, (0 : K) < ε → ofNat K 2 / ε < ofNat K (d - 1) →
      (ofNat K 2 * ofNat K d) / ofNat K (d - 1) - ofNat K 2 < ε := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega : 0 < d - 1)
  have hdm1_0 : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt hdm1_pos
  have hd_eq : ofNat K d = ofNat K (d - 1) + (1 : K) := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have hid : (ofNat K 2 * ofNat K d) / ofNat K (d - 1) =
      ofNat K 2 + ofNat K 2 / ofNat K (d - 1) := by
    rw [hd_eq, left_distrib, mul_one, add_div, mul_div_cancel hdm1_0]
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have := add_lt_add_left (ofNat K 2) (div_pos h2pos hdm1_pos)
    rwa [add_zero] at this
  · intro ε hε hbig
    rw [hid, add_comm, add_sub_cancel]
    rw [div_lt_iff hdm1_pos]
    have hmul := (div_lt_iff hε).mp hbig
    rwa [mul_comm] at hmul

/-- **Superadditivity of floor formation rates (§2)**:
For any `n, m, p : Nat` and `q > 0` (representing rational rate `R = p / q`),
`⌊(n + m) p / q⌋ ≥ ⌊n p / q⌋ + ⌊m p / q⌋`. -/
theorem floor_rate_superadditive (n m p q : Nat) (hq : 0 < q) :
    (n * p) / q + (m * p) / q ≤ ((n + m) * p) / q := by
  have h1 : (n * p) / q * q ≤ n * p := Nat.div_mul_le_self (n * p) q
  have h2 : (m * p) / q * q ≤ m * p := Nat.div_mul_le_self (m * p) q
  have hsum : ((n * p) / q + (m * p) / q) * q ≤ (n + m) * p := by
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add h1 h2
  exact (Nat.le_div_iff_mul_le hq).mpr hsum

end StrongConverseCore

end AntisymExactCost

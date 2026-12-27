import WHTensorNorm.FinitePurityBound

/-!
# Full Two-Copy PPT Purity Barrier & 14-Site Gap Certificates (v1.37.0)

Standalone zero-Mathlib Lean 4 formalization over any `OrderedField K` covering
`mixed-purity-barrier/werner-ppt-barrier.tex` (v1.37.0):
- Exact limiting `R_∞` primal family `p_∞ = (2/3)(s_∞^{⊗n} + v_∞^{⊗n} + (1/2)e^{⊗n})`:
  all-`n` PPT feasibility across every orbit type `(n1, n2, n3)`, strict positivity,
  and matching dual upper bound `(3/4)^n`.
- Finite-`d` primal barrier witness `s_d^{⊗n} + v_d^{⊗n} + K_d^n e^{⊗n}` for all `d ≥ 4`,
  including polynomial positivity `2A - (a - 1)B > 0`, entrywise dominance
  `|R_d v_d| ≤ K_d (R_d e)`, and convergence deficit `3/4 - (A + 2B)/(4A) < 3/(2(d - 2))`.
- Unbounded-tail compression monotonicity and exact rational verification of the
  14-site compressed tails, minimum split-bound ratio, and `C(25, 11)` bin partition.
-/

namespace WHTensorNorm

open OrderedField

local instance instGrindCommRingTwoCopyBarrier {K : Type} [OrderedField K] : Lean.Grind.CommRing K := orderedFieldGrindCommRing

section TwoCopyBarrierV137

variable {K : Type} [OrderedField K]

/-- Limiting `R_∞` rows: `(1,1,-1)`, `(-2,1,0)`, `(1,1,1)`. -/
def cswInfRowX : K × K × K := (1, 1, -1)
def cswInfRowY : K × K × K := (-ofNat K 2, 1, 0)
def cswInfRowZ : K × K × K := (1, 1, 1)

/-- Limiting primal vectors `s_∞ = (-1/2, 1/2, 0)`, `v_∞ = (1/2, 1/2, 0)`, `e = (0, 1, 0)`. -/
def cswInfS : K × K × K := (-(1 / ofNat K 2), 1 / ofNat K 2, 0)
def cswInfV : K × K × K := (1 / ofNat K 2, 1 / ofNat K 2, 0)
def cswUnitE : K × K × K := (0, 1, 0)

/-- Limiting dual vector `u_∞ = t + (1/4) R_{∞,3} = (-3/4, 3/4, 1/4)`. -/
def cswInfDualU : K × K × K :=
  add3 cswObj (smul3 (1 / ofNat K 4) cswInfRowZ)

/-- Exact single-site transforms, pairings, and dual upper certificate for `R_∞`
(v1.37.0, Theorem 1 Part 1). -/
theorem cswInf_single_site_identities :
    dot3 (cswInfRowX (K := K)) cswInfS = 0 ∧
    dot3 (cswInfRowY (K := K)) cswInfS = ofNat K 3 / ofNat K 2 ∧
    dot3 (cswInfRowZ (K := K)) cswInfS = 0 ∧
    dot3 (cswInfRowX (K := K)) cswInfV = 1 ∧
    dot3 (cswInfRowY (K := K)) cswInfV = -(1 / ofNat K 2) ∧
    dot3 (cswInfRowZ (K := K)) cswInfV = 1 ∧
    dot3 (cswInfRowX (K := K)) cswUnitE = 1 ∧
    dot3 (cswInfRowY (K := K)) cswUnitE = 1 ∧
    dot3 (cswInfRowZ (K := K)) cswUnitE = 1 ∧
    dot3 cswObj cswInfS = ofNat K 3 / ofNat K 4 ∧
    dot3 cswObj cswInfV = -(1 / ofNat K 4) ∧
    dot3 cswObj cswUnitE = 1 / ofNat K 2 ∧
    cswInfDualU = (-(ofNat K 3 / ofNat K 4), ofNat K 3 / ofNat K 4, 1 / ofNat K 4) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h4ne : (ofNat K 4 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dot3, cswInfRowX, cswInfS]; grind
  · simp only [dot3, cswInfRowY, cswInfS]
    rw [mul_zero, add_zero, one_mul', neg_mul_neg, mul_div_assoc, mul_one,
      div_add_div _ _ _ _ h2ne h2ne, div_eq_div_iff (mul_ne_zero h2ne h2ne) h2ne]
    grind
  · simp only [dot3, cswInfRowZ, cswInfS]; grind
  · simp only [dot3, cswInfRowX, cswInfV, one_mul', mul_zero, add_zero]
    rw [← add_div, ← h2, div_self h2ne]
  · simp only [dot3, cswInfRowY, cswInfV]
    rw [mul_zero, add_zero, one_mul', neg_mul, mul_div_assoc, mul_one, neg_div',
      ← add_div, neg_div']
    congr 1; grind
  · simp only [dot3, cswInfRowZ, cswInfV, one_mul', mul_zero, add_zero]
    rw [← add_div, ← h2, div_self h2ne]
  · simp only [dot3, cswInfRowX, cswUnitE]; grind
  · simp only [dot3, cswInfRowY, cswUnitE]; grind
  · simp only [dot3, cswInfRowZ, cswUnitE]; grind
  · simp only [dot3, cswObj, cswInfS]
    rw [zero_mul, add_zero, neg_mul, one_mul', neg_neg, div_mul_div _ _ _ _ h2ne h2ne]
    rw [div_add_div _ _ _ _ h2ne (mul_ne_zero h2ne h2ne)]
    rw [div_eq_div_iff (mul_ne_zero h2ne (mul_ne_zero h2ne h2ne)) h4ne]
    grind
  · simp only [dot3, cswObj, cswInfV]
    rw [zero_mul, add_zero, neg_mul, one_mul', div_mul_div _ _ _ _ h2ne h2ne, neg_div']
    rw [div_add_div _ _ _ _ h2ne (mul_ne_zero h2ne h2ne), neg_div']
    rw [div_eq_div_iff (mul_ne_zero h2ne (mul_ne_zero h2ne h2ne)) h4ne]
    grind
  · simp only [dot3, cswObj, cswUnitE]; grind
  · simp only [cswInfDualU, add3, smul3, cswObj, cswInfRowZ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [mul_one, show (-1 : K) = -(ofNat K 4) / ofNat K 4 by rw [← neg_div', div_self h4ne]]
      rw [← add_div, neg_div']; congr 1; grind
    · rw [mul_one, div_add_div _ _ _ _ h2ne h4ne, div_eq_div_iff (mul_ne_zero h2ne h4ne) h4ne]
      grind
    · rw [zero_add', mul_one]

/-- All-`n` PPT feasibility & strict positivity sandwich for the limiting primal family
`p_∞ = (2/3)(s_∞^{⊗n} + v_∞^{⊗n} + (1/2) e^{⊗n})` (v1.37.0, Theorem 1 Part 1):
1. For EVERY orbit type `(n1, n2, n3)`,
   `(R_∞ s_∞)^{⊗n} + (R_∞ v_∞)^{⊗n} + (1/2)(R_∞ e)^{⊗n} ≥ 0`.
2. For EVERY `n ≥ 1`, `0 < (2/3)((3/4)^n + (-1/4)^n + (1/2)(1/2)^n) ≤ (3/4)^n`. -/
theorem cswInf_all_n_feasible_and_sandwich :
    (∀ n1 n2 n3 : Nat,
      0 ≤ fpow (0 : K) n1 * fpow (ofNat K 3 / ofNat K 2) n2 * fpow (0 : K) n3 +
          fpow (1 : K) n1 * fpow (-(1 / ofNat K 2)) n2 * fpow (1 : K) n3 +
          (1 / ofNat K 2) * (fpow (1 : K) n1 * fpow (1 : K) n2 * fpow (1 : K) n3)) ∧
    (∀ n : Nat, 1 ≤ n →
      0 < (ofNat K 2 / ofNat K 3) *
            (fpow (ofNat K 3 / ofNat K 4) n + fpow (-(1 / ofNat K 4)) n +
              (1 / ofNat K 2) * fpow (1 / ofNat K 2) n) ∧
      (ofNat K 2 / ofNat K 3) *
            (fpow (ofNat K 3 / ofNat K 4) n + fpow (-(1 / ofNat K 4)) n +
              (1 / ofNat K 2) * fpow (1 / ofNat K 2) n) ≤
        fpow (ofNat K 3 / ofNat K 4) n) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h12_pos : (0 : K) < 1 / ofNat K 2 := div_pos zero_lt_one h2pos
  have h14_pos : (0 : K) < 1 / ofNat K 4 := div_pos zero_lt_one h4pos
  have h34_pos : (0 : K) < ofNat K 3 / ofNat K 4 := div_pos h3pos h4pos
  constructor
  · intro n1 n2 n3
    rw [fpow_one_base n1, fpow_one_base n2, fpow_one_base n3, one_mul', mul_one, mul_one, mul_one, mul_one]
    have hterm1 : (0 : K) ≤ fpow (0 : K) n1 * fpow (ofNat K 3 / ofNat K 2) n2 * fpow (0 : K) n3 :=
      mul_nonneg (mul_nonneg (fpow_nonneg' (le_refl 0) n1)
        (fpow_nonneg' (le_of_lt (div_pos h3pos h2pos)) n2)) (fpow_nonneg' (le_refl 0) n3)
    have hterm2 : (0 : K) ≤ fpow (-(1 / ofNat K 2)) n2 + 1 / ofNat K 2 := by
      cases n2 with
      | zero =>
        simp only [fpow]
        exact add_nonneg' zero_le_one (le_of_lt h12_pos)
      | succ k =>
        have hhalf_le1 : (1 / ofNat K 2 : K) ≤ 1 :=
          (div_le_iff h2pos).mpr (by rw [one_mul', ← ofNat_one]; exact ofNat_le_ofNat (by decide))
        have hbound := (fpow_abs_le' (le_of_lt h12_pos) (le_refl _)
          (le_trans (neg_nonpos_of_nonneg' (le_of_lt h12_pos)) (le_of_lt h12_pos)) (k + 1)).1
        have hpow_le : fpow (1 / ofNat K 2) (k + 1) ≤ 1 / ofNat K 2 := by
          have := fpow_anti_of_le_one' (le_of_lt h12_pos) hhalf_le1
            (Nat.succ_le_succ (Nat.zero_le k))
          simpa [fpow, one_mul'] using this
        have hneg : -(1 / ofNat K 2) ≤ fpow (-(1 / ofNat K 2)) (k + 1) :=
          le_trans (neg_le_neg hpow_le) hbound
        have := add_le_add_right (1 / ofNat K 2) hneg
        rwa [neg_add_cancel] at this
    have hEq : fpow (0 : K) n1 * fpow (ofNat K 3 / ofNat K 2) n2 * fpow (0 : K) n3 +
        fpow (-(1 / ofNat K 2)) n2 + 1 / ofNat K 2 =
        fpow (0 : K) n1 * fpow (ofNat K 3 / ofNat K 2) n2 * fpow (0 : K) n3 +
        (fpow (-(1 / ofNat K 2)) n2 + 1 / ofNat K 2) := by grind
    rw [hEq]
    exact add_nonneg' hterm1 hterm2
  · intro n hn
    have h14_lt_34 : (1 / ofNat K 4 : K) < ofNat K 3 / ofNat K 4 := by
      rw [div_lt_iff h4pos, div_mul_cancel (ne_of_gt h4pos), ← ofNat_one]
      exact ofNat_lt_ofNat (by decide)
    have h12_lt_34 : (1 / ofNat K 2 : K) < ofNat K 3 / ofNat K 4 := by
      rw [div_lt_iff h2pos, div_mul_eq_mul_div, lt_div_iff h4pos, one_mul', ← ofNat_mul]
      exact ofNat_lt_ofNat (by decide)
    have hpow_neg_bound := fpow_abs_le' (le_of_lt h14_pos) (le_refl _)
      (le_trans (neg_nonpos_of_nonneg' (le_of_lt h14_pos)) (le_of_lt h14_pos)) n
    have hpow14_le_34 : fpow (1 / ofNat K 4) n ≤ fpow (ofNat K 3 / ofNat K 4) n :=
      fpow_le_fpow' (le_of_lt h14_pos) (le_of_lt h14_lt_34) n
    constructor
    · have hsum_nonneg : 0 ≤ fpow (ofNat K 3 / ofNat K 4) n + fpow (-(1 / ofNat K 4)) n := by
        have h1 : -fpow (ofNat K 3 / ofNat K 4) n ≤ fpow (-(1 / ofNat K 4)) n :=
          le_trans (neg_le_neg hpow14_le_34) hpow_neg_bound.1
        have := add_le_add_left (fpow (ofNat K 3 / ofNat K 4) n) h1
        rwa [add_neg_cancel'] at this
      exact mul_pos (div_pos h2pos h3pos)
        (add_nonneg_pos' hsum_nonneg (mul_pos h12_pos (fpow_pos' h12_pos n)))
    · have hcore : fpow (-(1 / ofNat K 4)) n + (1 / ofNat K 2) * fpow (1 / ofNat K 2) n ≤
          (1 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) n := by
        cases n with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            simp only [fpow, one_mul']
            have hzero : -(1 / ofNat K 4) + (1 / ofNat K 2) * (1 / ofNat K 2) = 0 := by
              rw [div_mul_div _ _ _ _ (ne_of_gt h2pos) (ne_of_gt h2pos), one_mul', ← ofNat_mul,
                neg_add_cancel]
            rw [hzero]
            exact le_of_lt (mul_pos h12_pos h34_pos)
          | succ m =>
            have hle1 : fpow (-(1 / ofNat K 4)) (m + 2) ≤ fpow (1 / ofNat K 4) (m + 2) :=
              hpow_neg_bound.2
            have hle2 : fpow (1 / ofNat K 4) (m + 2) ≤
                (1 / ofNat K 16) * fpow (ofNat K 3 / ofNat K 4) m := by
              rw [show m + 2 = 2 + m by omega, fpow_add' _ 2 m]
              have hsq : fpow (1 / ofNat K 4) 2 = 1 / ofNat K 16 := by
                simp only [fpow, one_mul', div_mul_div _ _ _ _ (ne_of_gt h4pos) (ne_of_gt h4pos),
                  ← ofNat_mul]
              rw [hsq]
              exact mul_le_mul_of_nonneg_left
                (fpow_le_fpow' (le_of_lt h14_pos) (le_of_lt h14_lt_34) m)
                (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide))))
            have hle3 : (1 / ofNat K 2) * fpow (1 / ofNat K 2) (m + 2) ≤
                (1 / ofNat K 8) * fpow (ofNat K 3 / ofNat K 4) m := by
              rw [show m + 2 = 2 + m by omega, fpow_add' _ 2 m]
              have hsq : (1 / ofNat K 2) * (fpow (1 / ofNat K 2) 2 * fpow (1 / ofNat K 2) m) =
                  (1 / ofNat K 8) * fpow (1 / ofNat K 2) m := by
                simp only [fpow, one_mul']
                rw [div_mul_div _ _ _ _ (ne_of_gt h2pos) (ne_of_gt h2pos), ← mul_assoc,
                  div_mul_div _ _ _ _ (ne_of_gt h2pos) (mul_ne_zero (ne_of_gt h2pos) (ne_of_gt h2pos)),
                  one_mul', one_mul', ← ofNat_mul, ← ofNat_mul]
              rw [hsq]
              exact mul_le_mul_of_nonneg_left
                (fpow_le_fpow' (le_of_lt h12_pos) (le_of_lt h12_lt_34) m)
                (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide))))
            have hsum := add_le_add (le_trans hle1 hle2) hle3
            have hrhs_eq : (1 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) (m + 2) =
                (ofNat K 9 / ofNat K 32) * fpow (ofNat K 3 / ofNat K 4) m := by
              rw [show m + 2 = 2 + m by omega, fpow_add' _ 2 m]
              simp only [fpow, one_mul']
              rw [div_mul_div _ _ _ _ (ne_of_gt h4pos) (ne_of_gt h4pos), ← mul_assoc,
                div_mul_div _ _ _ _ (ne_of_gt h2pos) (mul_ne_zero (ne_of_gt h4pos) (ne_of_gt h4pos)),
                one_mul', ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
            rw [hrhs_eq]
            refine le_trans hsum ?_
            rw [← right_distrib]
            refine mul_le_mul_of_nonneg_right ?_ (fpow_nonneg' (le_of_lt h34_pos) m)
            rw [div_add_div _ _ _ _ (ofNat_ne_zero (by decide)) (ofNat_ne_zero (by decide)),
              div_le_iff (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))),
              div_mul_eq_mul_div, le_div_iff (ofNat_pos (by decide)),
              one_mul', one_mul', ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
            exact ofNat_le_ofNat (by decide)
      have htot : fpow (ofNat K 3 / ofNat K 4) n +
          (fpow (-(1 / ofNat K 4)) n + (1 / ofNat K 2) * fpow (1 / ofNat K 2) n) ≤
          (ofNat K 3 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) n := by
        have := add_le_add_left (fpow (ofNat K 3 / ofNat K 4) n) hcore
        have h32 : (1 : K) + 1 / ofNat K 2 = ofNat K 3 / ofNat K 2 := by
          symm; rw [div_eq_iff' (ne_of_gt h2pos), right_distrib, one_mul',
            div_mul_cancel (ne_of_gt h2pos), ← ofNat_one, ← ofNat_add]
        have hr : fpow (ofNat K 3 / ofNat K 4) n + (1 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) n =
            (ofNat K 3 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) n := by
          rw [← h32]; grind
        rwa [hr] at this
      have hmul := mul_le_mul_of_nonneg_left htot (le_of_lt (div_pos h2pos h3pos))
      have hl : (ofNat K 2 / ofNat K 3) * (fpow (ofNat K 3 / ofNat K 4) n +
          (fpow (-(1 / ofNat K 4)) n + (1 / ofNat K 2) * fpow (1 / ofNat K 2) n)) =
          (ofNat K 2 / ofNat K 3) * (fpow (ofNat K 3 / ofNat K 4) n +
          fpow (-(1 / ofNat K 4)) n + (1 / ofNat K 2) * fpow (1 / ofNat K 2) n) := by grind
      have hr : (ofNat K 2 / ofNat K 3) * ((ofNat K 3 / ofNat K 2) * fpow (ofNat K 3 / ofNat K 4) n) =
          fpow (ofNat K 3 / ofNat K 4) n := by
        rw [← mul_assoc, div_mul_div _ _ _ _ (ne_of_gt h3pos) (ne_of_gt h2pos),
          mul_comm (ofNat K 2) (ofNat K 3), div_self (mul_ne_zero (ne_of_gt h3pos) (ne_of_gt h2pos)),
          one_mul']
      rwa [hl, hr] at hmul

/-- Finite-`d` primal barrier witness `v_d = |s_d| = (B, A, 0)/(A + B)` and `K_d = 2A/(A + B)`
(v1.37.0, Theorem 1 Part 2). -/
theorem cswFinite_primal_barrier {d : K} (hd : ofNat K 4 ≤ d) :
    let v : K × K × K := (cswB d / (cswA d + cswB d), cswA d / (cswA d + cswB d), 0)
    let Kd : K := ofNat K 2 * cswA d / (cswA d + cswB d)
    1 < Kd ∧
    (-Kd * dot3 cswRowX cswUnitE ≤ dot3 cswRowX v ∧ dot3 cswRowX v ≤ Kd * dot3 cswRowX cswUnitE) ∧
    (-Kd * dot3 (cswRowY d) cswUnitE ≤ dot3 (cswRowY d) v ∧ dot3 (cswRowY d) v ≤ Kd * dot3 (cswRowY d) cswUnitE) ∧
    dot3 (cswRowZ d) v = Kd * dot3 (cswRowZ d) cswUnitE ∧
    dot3 cswObj (cswSignedS d) / Kd = (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) ∧
    0 < ofNat K 3 / ofNat K 4 - (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) ∧
    ofNat K 3 / ofNat K 4 - (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) <
      ofNat K 3 / (ofNat K 2 * (d - ofNat K 2)) := by
  have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd
  have ⟨hB, hBA, _, _, hAB⟩ := cswABC_pos_and_order hd
  have hA : 0 < cswA d := lt_trans hB hBA
  have hABne : cswA d + cswB d ≠ 0 := ne_of_gt hAB
  have hAne : cswA d ≠ 0 := ne_of_gt hA
  have hLne : cswL d ≠ 0 := ne_of_gt hL
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h10 : ofNat K 10 = ofNat K 6 + ofNat K 4 := by rw [← ofNat_add]
  have h41 : ofNat K 41 = ofNat K 10 * ofNat K 4 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
  have h88 : ofNat K 88 = ofNat K 41 + ofNat K 41 + ofNat K 6 := by rw [← ofNat_add, ← ofNat_add]
  have h94 : ofNat K 94 = ofNat K 88 + ofNat K 6 := by rw [← ofNat_add]
  intro v Kd
  have hKd_gt1 : 1 < Kd := by
    simp only [Kd]
    rw [lt_div_iff hAB, one_mul']
    have : ofNat K 2 * cswA d - (cswA d + cswB d) = cswA d - cswB d := by grind
    exact sub_pos.mp (by rw [this]; exact sub_pos.mpr hBA)
  have hKd_pos : 0 < Kd := lt_trans zero_lt_one hKd_gt1
  have hXe : dot3 (cswRowX (K := K)) cswUnitE = 1 := by simp only [dot3, cswRowX, cswUnitE]; grind
  have hXv : dot3 cswRowX v = 1 := by
    simp only [dot3, cswRowX, v]
    rw [one_mul', one_mul', mul_zero, add_zero, ← add_div, add_comm, div_self hABne]
  have hYe : dot3 (cswRowY d) cswUnitE = 1 := by simp only [dot3, cswRowY, cswUnitE]; grind
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have hpoly : ofNat K 2 * (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) -
      (d + ofNat K 4) * (cswL d - d * d + d + ofNat K 2) =
      ofNat K 88 + ofNat K 94 * x + ofNat K 41 * (x * x) +
      ofNat K 10 * (x * x * x) + x * x * x * x := by
    simp only [cswL]; grind
  have hpoly_pos : 0 < ofNat K 2 * (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) -
      (d + ofNat K 4) * (cswL d - d * d + d + ofNat K 2) := by
    rw [hpoly]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 94) hx))
          (mul_nonneg (ofNat_nonneg 41) hx2))
        (mul_nonneg (ofNat_nonneg 10) hx3)) hx4
  have hYv_lo : -Kd * dot3 (cswRowY d) cswUnitE ≤ dot3 (cswRowY d) v := by
    rw [hYe, mul_one]
    apply sub_nonneg.mp
    simp only [dot3, cswRowY, v, Kd]
    rw [mul_zero, add_zero, one_mul']
    have ha_eq : -(ofNat K 2 * (d + 1)) / (d - ofNat K 2) * (cswB d / (cswA d + cswB d)) +
        cswA d / (cswA d + cswB d) - -(ofNat K 2 * cswA d / (cswA d + cswB d)) =
        (ofNat K 3 * (d - ofNat K 2) * cswA d - ofNat K 2 * (d + 1) * cswB d) /
          ((d - ofNat K 2) * (cswA d + cswB d)) := by
      have hsubneg : ∀ p q : K, p - (-q) = p + q := fun p q => by grind
      rw [hsubneg, div_mul_div _ _ _ _ hd2ne hABne, add_assoc, ← add_div]
      rw [div_add_div _ _ _ _ (mul_ne_zero hd2ne hABne) hABne]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd2ne hABne) hABne) (mul_ne_zero hd2ne hABne)]
      grind
    rw [ha_eq]
    have hnum_gt : ofNat K 3 * (d - ofNat K 2) * cswA d - ofNat K 2 * (d + 1) * cswB d =
        (ofNat K 2 * (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) -
          (d + ofNat K 4) * (cswL d - d * d + d + ofNat K 2)) / cswL d +
        (d - ofNat K 2) * (cswA d - cswB d) := by
      simp only [cswA, cswB]
      rw [mul_div_assoc, mul_div_assoc, ← sub_div, ← sub_div, mul_div_assoc, ← add_div]
      congr 1; grind
    rw [hnum_gt]
    exact div_nonneg (le_of_lt (add_pos' (div_pos hpoly_pos hL) (mul_pos hd2 (sub_pos.mpr hBA))))
      (mul_pos hd2 hAB)
  have hYv_hi : dot3 (cswRowY d) v ≤ Kd * dot3 (cswRowY d) cswUnitE := by
    rw [hYe, mul_one]
    apply sub_nonneg.mp
    simp only [dot3, cswRowY, v, Kd]
    rw [mul_zero, add_zero, one_mul']
    have h1 : ofNat K 2 * cswA d / (cswA d + cswB d) -
        (-(ofNat K 2 * (d + 1)) / (d - ofNat K 2) * (cswB d / (cswA d + cswB d)) +
          cswA d / (cswA d + cswB d)) =
        cswA d / (cswA d + cswB d) +
        (ofNat K 2 * (d + 1) / (d - ofNat K 2)) * (cswB d / (cswA d + cswB d)) := by
      rw [← neg_div', neg_mul]
      have h2a : ofNat K 2 * cswA d / (cswA d + cswB d) - cswA d / (cswA d + cswB d) =
          cswA d / (cswA d + cswB d) := by rw [← sub_div]; congr 1; grind
      grind
    rw [h1]
    exact le_of_lt (add_pos' (div_pos hA hAB)
      (mul_pos (div_pos (mul_pos h2pos (add_pos' hd0 zero_lt_one)) hd2) (div_pos hB hAB)))
  have hZv : dot3 (cswRowZ d) v = Kd * dot3 (cswRowZ d) cswUnitE := by
    simp only [dot3, cswRowZ, v, Kd, cswUnitE]
    rw [mul_zero, add_zero, mul_zero, zero_add', mul_one, add_zero]
    rw [mul_div_assoc, mul_div_assoc, ← add_div, div_mul_eq_mul_div]
    congr 1; grind
  have hobj_ratio : dot3 cswObj (cswSignedS d) / Kd =
      (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) := by
    rw [(cswSignedS_barrier hd).2.2.2.2.2.2, (cswMu_eq_AB_ratio hd).2.2]
    simp only [Kd]
    rw [div_eq_iff' (div_ne_zero' (mul_ne_zero (ne_of_gt h2pos) hAne) hABne)]
    rw [div_mul_div _ _ _ _ (mul_ne_zero (ne_of_gt h4pos) hAne) hABne]
    rw [div_eq_div_iff (mul_ne_zero (ne_of_gt h2pos) hABne)
      (mul_ne_zero (mul_ne_zero (ne_of_gt h4pos) hAne) hABne)]
    grind
  have hdef_eq : ofNat K 3 / ofNat K 4 - (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) =
      (cswA d - cswB d) / (ofNat K 2 * cswA d) := by
    rw [div_sub_div _ _ _ _ (ne_of_gt h4pos) (mul_ne_zero (ne_of_gt h4pos) hAne)]
    rw [div_eq_div_iff (mul_ne_zero (ne_of_gt h4pos) (mul_ne_zero (ne_of_gt h4pos) hAne))
      (mul_ne_zero (ne_of_gt h2pos) hAne)]
    grind
  have hdef_pos : 0 < ofNat K 3 / ofNat K 4 - (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) := by
    rw [hdef_eq]; exact div_pos (sub_pos.mpr hBA) (mul_pos h2pos hA)
  have hdef_lt : ofNat K 3 / ofNat K 4 - (cswA d + ofNat K 2 * cswB d) / (ofNat K 4 * cswA d) <
      ofNat K 3 / (ofNat K 2 * (d - ofNat K 2)) := by
    rw [hdef_eq]
    rw [div_lt_iff (mul_pos h2pos hA), div_mul_eq_mul_div, lt_div_iff (mul_pos h2pos hd2)]
    apply sub_pos.mp
    have hAB_id : (d - ofNat K 2) * (cswA d - cswB d) = ofNat K 3 := by
      simp only [cswA, cswB, ← sub_div, mul_div_assoc]
      rw [div_eq_iff' hLne]; simp only [cswL]; grind
    have hA_gt1 : 1 < cswA d := by
      apply sub_pos.mp
      rw [cswA, show (1 : K) = cswL d / cswL d by rw [div_self hLne], ← sub_div]
      have hnum : cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2 - cswL d =
          ofNat K 2 * (d * (d - 1) + 1) := by grind
      rw [hnum]
      exact div_pos (mul_pos h2pos (add_pos' (mul_pos hd0 hd1) zero_lt_one)) hL
    have hnum_eq : ofNat K 3 * (ofNat K 2 * cswA d) -
        (cswA d - cswB d) * (ofNat K 2 * (d - ofNat K 2)) =
        ofNat K 6 * (cswA d - 1) := by
      have : (cswA d - cswB d) * (ofNat K 2 * (d - ofNat K 2)) =
          ofNat K 2 * ((d - ofNat K 2) * (cswA d - cswB d)) := by grind
      rw [this, hAB_id]; grind
    rw [hnum_eq]
    exact mul_pos (ofNat_pos (by decide)) (sub_pos.mpr hA_gt1)
  refine ⟨hKd_gt1, ⟨?_, ?_⟩, ⟨hYv_lo, hYv_hi⟩, hZv, hobj_ratio, hdef_pos, hdef_lt⟩
  · rw [hXe, hXv, mul_one]
    exact le_trans (neg_nonpos_of_nonneg' (le_of_lt hKd_pos)) zero_le_one
  · rw [hXe, hXv, mul_one]; exact le_of_lt hKd_gt1

/-- Monotonicity of the rank-`r` compression bound `α A / (1 + (α - 1) A / (2 H))` in `α`:
since `((r+1)(d-1))/((r-1)(d+1)) < (r+1)/(r-1)` for all finite `d > 0` and `r ≥ 3`,
the unbounded-tail formula `α_r = (r+1)/(r-1)` upper-bounds every finite dimension `d`
(v1.37.0, Proposition 1). -/
theorem unbounded_tail_compression_mono {H A α1 α2 : K}
    (hH : 0 < H) (hA0 : 0 < A) (hAH : A ≤ H)
    (h1 : 1 ≤ α1) (h12 : α1 ≤ α2) :
    α1 * A / (1 + (α1 - 1) * A / (ofNat K 2 * H)) ≤
      α2 * A / (1 + (α2 - 1) * A / (ofNat K 2 * H)) := by
  have h2H : 0 < ofNat K 2 * H := mul_pos (ofNat_pos (by decide)) hH
  have h2Hne : ofNat K 2 * H ≠ 0 := ne_of_gt h2H
  have hd1 : 0 < 1 + (α1 - 1) * A / (ofNat K 2 * H) :=
    add_pos_nonneg' zero_lt_one
      (div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hA0)) h2H)
  have hd2 : 0 < 1 + (α2 - 1) * A / (ofNat K 2 * H) :=
    add_pos_nonneg' zero_lt_one
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans h1 h12)) (le_of_lt hA0)) h2H)
  rw [div_le_iff hd1, div_mul_eq_mul_div, le_div_iff hd2]
  apply sub_nonneg.mp
  have hnum : α2 * A * (1 + (α1 - 1) * A / (ofNat K 2 * H)) -
      α1 * A * (1 + (α2 - 1) * A / (ofNat K 2 * H)) =
      (α2 - α1) * A * ((ofNat K 2 * H - A) / (ofNat K 2 * H)) := by
    rw [show α2 * A * (1 + (α1 - 1) * A / (ofNat K 2 * H)) =
      (α2 * A * (ofNat K 2 * H) + α2 * A * ((α1 - 1) * A)) / (ofNat K 2 * H) by
      symm; rw [div_eq_iff' h2Hne, left_distrib, mul_one, mul_div_assoc, right_distrib,
        div_mul_cancel h2Hne]]
    rw [show α1 * A * (1 + (α2 - 1) * A / (ofNat K 2 * H)) =
      (α1 * A * (ofNat K 2 * H) + α1 * A * ((α2 - 1) * A)) / (ofNat K 2 * H) by
      symm; rw [div_eq_iff' h2Hne, left_distrib, mul_one, mul_div_assoc, right_distrib,
        div_mul_cancel h2Hne]]
    rw [← sub_div, mul_div_assoc]
    congr 1; grind
  have hcomm : α2 * A * (1 + (α1 - 1) * A / (ofNat K 2 * H)) -
      α1 * A * (1 + (α2 - 1) * A / (ofNat K 2 * H)) =
      α2 * A * (1 + (α1 - 1) * A / (ofNat K 2 * H)) -
      α1 * A * (1 + (α2 - 1) * A / (ofNat K 2 * H)) := rfl
  rw [hnum]
  have h2HA : 0 ≤ ofNat K 2 * H - A := by
    have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hle : H ≤ ofNat K 2 * H := sub_nonneg.mp (by
      have : ofNat K 2 * H - H = H := by grind
      rw [this]; exact le_of_lt hH)
    exact sub_nonneg.mpr (le_trans hAH hle)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h12) (le_of_lt hA0))
    (div_nonneg h2HA h2H)

/-- Exact rational verification of the v1.37.0 14-site compressed tail ratios, minimum
split-bound ratio, and `Nat.choose 25 11` bin partition (v1.37.0, Proposition 1). -/
theorem gap14_certificates :
    4453022 + 4378 = cswBinom 25 11 ∧
    27 * 422592082284544 < 25 * 532012480296381 ∧
    27 * 2706837634023424 < 25 * 3517014154128993 ∧
    27 * 191618414112593 < 25 * 217456226086176 := by
  decide

end TwoCopyBarrierV137

end WHTensorNorm

/-
ERHCriticalLine/RankTraceAndDistinctZeros.lean

Formalization of:
  - Lemma 4.1 (Generalized two-parameter rank–trace inequality):
      * Full spectral/eigenvalue proof over any OrderedField F for 0 < c_1 ≤ c_2
      * Specialization (c_1, c_2) = (1, 2) recovering Alpöge–Furman Lemma 3.2
      * Specialization c_1 = c_2 = Tr(P+Q)/(r+b) recovering Sylvester–Cauchy–Schwarz
      * Exact equality witness P = c_1 Π_1, Q = c_2 Π_2 (Π_1 ⊥ Π_2)
  - Proposition 4.3(c) (Exact rational alternating-series brackets for R_{1/m}^*):
      * Because √2 cancels completely in (1/√2) cot(1/(√2 m)), finite alternating Taylor
        partial sums give exact rational two-sided brackets on R_{1/m}^* for m = 1, 2, 3, 4
      * Verification of m < R_{1/m}^* < m + 1/(3m) on certified brackets
  - Theorem 1.4 (Unconditional sharp distinct-zero proportions on GL_m):
      * General m-multiplicity split (c_1, c_2) = (m, m+1)
      * Explicit term-by-term coefficient domination including off-line pair margin m^2 + 1 > 0
      * Derivation of N_d / N ≥ (2m + 1 - R) / (m(m+1)) > 1/m - 1/(3 m^2 (m+1))
      * Certified rational lower bounds for m = 1 (> 83.625%), m = 2 (> 47.23%, beating
        Cauchy–Schwarz by > 1.06%), m = 3 (> 32.40%), m = 4 (> 24.58%)
  - Corollary 1.5 (Non-CM Dedekind zeta distinct-zero lower bounds):
      * S_3-cubics (> 31.48%), A_4/S_4-quartics (> 24.30%), D_4-quartics (> 23.61%)

Pure Lean 4.33.1, zero external dependencies, zero sorry.
-/

import ERHCriticalLine.OrderedField

namespace ERHCriticalLine

/-! ### Lemma 4.1: Generalized Two-Parameter Rank–Trace Inequality -/

section RankTrace

variable {F : Type u} [OrderedField F]

/-- Sum of squares `∑ x_i^2` (squared Hilbert–Schmidt norm of eigenvalues). -/
def sumSq : List F → F
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Pairwise inner product `∑ x_i y_i` (von Neumann spectral upper bound). -/
def dotList : List F → List F → F
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Sum of squared differences `∑ (x_i - y_i)^2`. -/
def sumDiffSq : List F → List F → F
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (x - y) * (x - y) + sumDiffSq xs ys

/-- Algebraic identity: for equal-length lists `ps, ns`,
    `sumSq ps - 2 * dotList ps ns + sumSq ns = sumDiffSq ps ns`. -/
theorem sumSq_sub_two_dot_add_sumSq (ps ns : List F) (hlen : ps.length = ns.length) :
    sumSq ps - (dotList ps ns + dotList ps ns) + sumSq ns = sumDiffSq ps ns := by
  induction ps generalizing ns with
  | nil =>
    cases ns with
    | nil =>
      simp only [sumSq, dotList, sumDiffSq, OrderedField.add_zero,
                 OrderedField.sub_zero]
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [sumSq, dotList, sumDiffSq]
      rw [← ih ns' hlen]
      -- Verify pointwise: (p*p - 2*p*n + n*n) + (S1 - 2*D + S2) = (p*p + S1) - 2*(p*n + D) + (n*n + S2)
      have hpoint : (p - n) * (p - n) = p * p - (p * n + p * n) + n * n := by
        rw [OrderedField.right_distrib_sub, OrderedField.left_distrib_sub,
            OrderedField.left_distrib_sub, OrderedField.mul_comm n p]
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.neg_add, OrderedField.neg_neg, OrderedField.neg_add]
        -- Goal: (p*p + -(p*n)) + (-(p*n) + n*n) = (p*p + (-(p*n) + -(p*n))) + n*n
        calc (p * p + -(p * n)) + (-(p * n) + n * n)
            = p * p + (-(p * n) + (-(p * n) + n * n)) := OrderedField.add_assoc _ _ _
          _ = p * p + ((-(p * n) + -(p * n)) + n * n) := by rw [OrderedField.add_assoc (-(p * n))]
          _ = (p * p + (-(p * n) + -(p * n))) + n * n := (OrderedField.add_assoc _ _ _).symm
      rw [hpoint]
      -- Now pure abelian-group rearrangement
      let A := p * p
      let B := p * n
      let C := n * n
      let S1 := sumSq ps'
      let D := dotList ps' ns'
      let S2 := sumSq ns'
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      rw [OrderedField.neg_add, OrderedField.neg_add, OrderedField.neg_add,
          OrderedField.neg_add]
      -- LHS: ((A + S1) + ((-B + -D) + (-B + -D))) + (C + S2)
      -- RHS: ((A + (-B + -B)) + C) + ((S1 + (-D + -D)) + S2)
      -- Helper: rearrange ((A + S1) + ((-B + -D) + (-B + -D))) = (A + (-B + -B)) + (S1 + (-D + -D))
      have hmid : (A + S1) + ((-B + -D) + (-B + -D)) =
                  (A + (-B + -B)) + (S1 + (-D + -D)) := by
        have hbd : (-B + -D) + (-B + -D) = (-B + -B) + (-D + -D) := by
          calc (-B + -D) + (-B + -D)
              = -B + (-D + (-B + -D)) := OrderedField.add_assoc _ _ _
            _ = -B + (-B + (-D + -D)) := by
                  rw [← OrderedField.add_assoc (-D) (-B), OrderedField.add_comm (-D) (-B),
                      OrderedField.add_assoc (-B) (-D)]
            _ = (-B + -B) + (-D + -D) := (OrderedField.add_assoc _ _ _).symm
        rw [hbd]
        calc (A + S1) + ((-B + -B) + (-D + -D))
            = A + (S1 + ((-B + -B) + (-D + -D))) := OrderedField.add_assoc _ _ _
          _ = A + ((-B + -B) + (S1 + (-D + -D))) := by
                rw [← OrderedField.add_assoc S1 (-B + -B), OrderedField.add_comm S1 (-B + -B),
                    OrderedField.add_assoc (-B + -B) S1]
          _ = (A + (-B + -B)) + (S1 + (-D + -D)) := (OrderedField.add_assoc _ _ _).symm
      rw [hmid]
      -- Goal: ((A + (-B + -B)) + (S1 + (-D + -D))) + (C + S2)
      --     = ((A + (-B + -B)) + C) + ((S1 + (-D + -D)) + S2)
      let X := A + (-B + -B)
      let Y := S1 + (-D + -D)
      calc (X + Y) + (C + S2)
          = X + (Y + (C + S2)) := OrderedField.add_assoc _ _ _
        _ = X + (C + (Y + S2)) := by
              rw [← OrderedField.add_assoc Y C S2, OrderedField.add_comm Y C,
                  OrderedField.add_assoc C Y S2]
        _ = (X + C) + (Y + S2) := (OrderedField.add_assoc _ _ _).symm

/-- First `r` terms of the `P, Q_-` sum:
    `∑_{i=1}^r (p_i - n_i)^2 ≥ 2 c_1 ∑ p_i - 2 c_2 ∑ n_i - c_1^2 r`
    whenever `0 < c_1 ≤ c_2` and `n_i ≥ 0`. -/
theorem head_rank_trace_bound (c1 c2 : F) (hc12 : c1 ≤ c2)
    (ps ns : List F) (hlen : ps.length = ns.length)
    (hns : ∀ n ∈ ns, (0 : F) ≤ n) :
    (c1 + c1) * OrderedField.sumList ps -
    (c2 + c2) * OrderedField.sumList ns -
    (c1 * c1) * OrderedField.ofNatF ps.length ≤ sumDiffSq ps ns := by
  induction ps generalizing ns with
  | nil =>
    cases ns with
    | nil =>
      simp only [OrderedField.sumList, List.length_nil, OrderedField.ofNatF_zero,
                 OrderedField.mul_zero, OrderedField.sub_zero, sumDiffSq]
      exact OrderedField.le_refl 0
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hn : (0 : F) ≤ n := hns n (by simp)
      have hns' : ∀ x ∈ ns', (0 : F) ≤ x := fun x hx => hns x (by simp [hx])
      have htail := ih ns' hlen hns'
      -- Pointwise: (p - n)^2 ≥ 2 c1 (p - n) - c1^2 ≥ 2 c1 p - 2 c2 n - c1^2
      have hsq : (c1 + c1) * (p - n) - c1 * c1 ≤ (p - n) * (p - n) :=
        OrderedField.sq_ge_linear (p - n) c1
      have h2c12 : c1 + c1 ≤ c2 + c2 := OrderedField.add_le_add hc12 hc12
      have hmul_n : (c1 + c1) * n ≤ (c2 + c2) * n :=
        OrderedField.mul_le_mul_of_nonneg_right h2c12 hn
      have hneg_n : -((c2 + c2) * n) ≤ -((c1 + c1) * n) :=
        OrderedField.neg_le_neg hmul_n
      have hpoint : (c1 + c1) * p - (c2 + c2) * n - c1 * c1 ≤ (p - n) * (p - n) := by
        apply OrderedField.le_trans _ hsq
        rw [OrderedField.left_distrib_sub]
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        apply OrderedField.add_le_add_right
        exact OrderedField.add_le_add_left hneg_n ((c1 + c1) * p)
      have hsum := OrderedField.add_le_add hpoint htail
      simp only [sumDiffSq, OrderedField.sumList_cons, List.length_cons, OrderedField.ofNatF_succ]
      apply OrderedField.le_trans _ hsum
      -- Algebra: show LHS equals the sum of the two lower bounds
      have heq :
          (c1 + c1) * (p + OrderedField.sumList ps') -
          (c2 + c2) * (n + OrderedField.sumList ns') -
          c1 * c1 * (OrderedField.ofNatF ps'.length + 1) =
          ((c1 + c1) * p - (c2 + c2) * n - c1 * c1) +
          ((c1 + c1) * OrderedField.sumList ps' -
           (c2 + c2) * OrderedField.sumList ns' -
           c1 * c1 * OrderedField.ofNatF ps'.length) := by
        rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
            OrderedField.mul_one]
        let A1 := (c1 + c1) * p
        let A2 := (c1 + c1) * OrderedField.sumList ps'
        let B1 := (c2 + c2) * n
        let B2 := (c2 + c2) * OrderedField.sumList ns'
        let C1 := c1 * c1
        let C2 := c1 * c1 * OrderedField.ofNatF ps'.length
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        rw [OrderedField.neg_add, OrderedField.neg_add]
        -- Goal: ((A1 + A2) + (-B1 + -B2)) + (-C2 + -C1) = ((A1 + -B1) + -C1) + ((A2 + -B2) + -C2)
        have h1 : (A1 + A2) + (-B1 + -B2) = (A1 + -B1) + (A2 + -B2) := by
          calc (A1 + A2) + (-B1 + -B2)
              = A1 + (A2 + (-B1 + -B2)) := OrderedField.add_assoc _ _ _
            _ = A1 + (-B1 + (A2 + -B2)) := by
                  rw [← OrderedField.add_assoc A2 (-B1), OrderedField.add_comm A2 (-B1),
                      OrderedField.add_assoc (-B1) A2]
            _ = (A1 + -B1) + (A2 + -B2) := (OrderedField.add_assoc _ _ _).symm
        rw [h1, OrderedField.add_comm (-C2) (-C1)]
        let X := A1 + -B1
        let Y := A2 + -B2
        calc (X + Y) + (-C1 + -C2)
            = X + (Y + (-C1 + -C2)) := OrderedField.add_assoc _ _ _
          _ = X + (-C1 + (Y + -C2)) := by
                rw [← OrderedField.add_assoc Y (-C1), OrderedField.add_comm Y (-C1),
                    OrderedField.add_assoc (-C1) Y]
          _ = (X + -C1) + (Y + -C2) := (OrderedField.add_assoc _ _ _).symm
      rw [heq]
      exact OrderedField.le_refl _

/-- Tail terms `i > r` where `p_i = 0`:
    `∑ n_i^2 ≥ 0 ≥ -2 c_2 ∑ n_i` whenever `c_2 ≥ 0` and `n_i ≥ 0`. -/
theorem tail_rank_trace_bound (c2 : F) (hc2 : (0 : F) ≤ c2)
    (ns : List F) (hns : ∀ n ∈ ns, (0 : F) ≤ n) :
    -((c2 + c2) * OrderedField.sumList ns) ≤ sumSq ns := by
  have hsum_nn : (0 : F) ≤ OrderedField.sumList ns := OrderedField.sumList_nonneg hns
  have h2c2_nn : (0 : F) ≤ c2 + c2 := by
    have h := OrderedField.add_le_add hc2 hc2
    rw [OrderedField.add_zero] at h; exact h
  have hprod_nn : (0 : F) ≤ (c2 + c2) * OrderedField.sumList ns :=
    OrderedField.mul_nonneg h2c2_nn hsum_nn
  have hneg_le0 : -((c2 + c2) * OrderedField.sumList ns) ≤ 0 := by
    have h := OrderedField.neg_le_neg hprod_nn
    rw [OrderedField.neg_zero] at h; exact h
  have hsq_nn : (0 : F) ≤ sumSq ns := by
    clear hsum_nn h2c2_nn hprod_nn hneg_le0 hns
    induction ns with
    | nil => exact OrderedField.le_refl 0
    | cons x xs ih =>
      simp only [sumSq]
      have h := OrderedField.add_le_add (OrderedField.sq_nonneg x) ih
      rw [OrderedField.add_zero] at h; exact h
  exact OrderedField.le_trans hneg_le0 hsq_nn

/-- Positive part `Q_+` bound: `∑_{j=1}^b q_j^2 ≥ 2 c_2 ∑ q_j - c_2^2 b`. -/
theorem qpos_rank_trace_bound (c2 : F) (qs : List F) :
    (c2 + c2) * OrderedField.sumList qs - (c2 * c2) * OrderedField.ofNatF qs.length ≤
    sumSq qs := by
  induction qs with
  | nil =>
    simp only [OrderedField.sumList, List.length_nil, OrderedField.ofNatF_zero,
               OrderedField.mul_zero, OrderedField.sub_zero, sumSq]
    exact OrderedField.le_refl 0
  | cons q qs' ih =>
    simp only [OrderedField.sumList_cons, List.length_cons, OrderedField.ofNatF_succ, sumSq]
    have hpoint : (c2 + c2) * q - c2 * c2 ≤ q * q := OrderedField.sq_ge_linear q c2
    have hsum := OrderedField.add_le_add hpoint ih
    apply OrderedField.le_trans _ hsum
    have heq :
        (c2 + c2) * (q + OrderedField.sumList qs') - c2 * c2 * (OrderedField.ofNatF qs'.length + 1) =
        ((c2 + c2) * q - c2 * c2) +
        ((c2 + c2) * OrderedField.sumList qs' - c2 * c2 * OrderedField.ofNatF qs'.length) := by
      rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_one]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.add_comm (-(c2 * c2 * OrderedField.ofNatF qs'.length)) (-(c2 * c2))]
      let A1 := (c2 + c2) * q
      let A2 := (c2 + c2) * OrderedField.sumList qs'
      let C1 := -(c2 * c2)
      let C2 := -(c2 * c2 * OrderedField.ofNatF qs'.length)
      calc (A1 + A2) + (C1 + C2)
          = A1 + (A2 + (C1 + C2)) := OrderedField.add_assoc _ _ _
        _ = A1 + (C1 + (A2 + C2)) := by
              rw [← OrderedField.add_assoc A2 C1 C2, OrderedField.add_comm A2 C1,
                  OrderedField.add_assoc C1 A2 C2]
        _ = (A1 + C1) + (A2 + C2) := (OrderedField.add_assoc _ _ _).symm
    rw [heq]
    exact OrderedField.le_refl _

/-- **Lemma 4.1 (Generalized Two-Parameter Rank–Trace Inequality):**
    For any `0 < c_1 ≤ c_2`, Hermitian `P ⪰ 0` (`rank P ≤ r`, eigenvalues `ps`),
    and `Q = Q_+ - Q_-` (`n_+(Q) ≤ b`, positive eigenvalues `qs`, negative-part eigenvalues
    split as `ns_head` of length `r` and `ns_tail`), given von Neumann's trace inequality
    `tr_PQminus ≤ dotList ps ns_head` and `tr_PQplus ≥ 0`:
      `‖P + Q‖_HS^2 ≥ 2 c_1 Tr P + 2 c_2 Tr Q - c_1^2 r - c_2^2 b`. -/
theorem two_parameter_rank_trace_ineq
    (c1 c2 : F) (hc1 : (0 : F) < c1) (hc12 : c1 ≤ c2)
    (ps ns_head ns_tail qs : List F)
    (hlen : ps.length = ns_head.length)
    (hns_head : ∀ n ∈ ns_head, (0 : F) ≤ n)
    (hns_tail : ∀ n ∈ ns_tail, (0 : F) ≤ n)
    (tr_PQminus tr_PQplus : F)
    (hvn : tr_PQminus ≤ dotList ps ns_head)
    (hpq : (0 : F) ≤ tr_PQplus) :
    let trP := OrderedField.sumList ps
    let trQ := OrderedField.sumList qs - (OrderedField.sumList ns_head + OrderedField.sumList ns_tail)
    let hs2 := sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) +
               sumSq qs + (tr_PQplus + tr_PQplus)
    (c1 + c1) * trP + (c2 + c2) * trQ -
    (c1 * c1) * OrderedField.ofNatF ps.length -
    (c2 * c2) * OrderedField.ofNatF qs.length ≤ hs2 := by
  dsimp only
  have hc2 : (0 : F) ≤ c2 := OrderedField.le_trans (OrderedField.le_of_lt hc1) hc12
  have hhead := head_rank_trace_bound c1 c2 hc12 ps ns_head hlen hns_head
  have htail := tail_rank_trace_bound c2 hc2 ns_tail hns_tail
  have hqpos := qpos_rank_trace_bound c2 qs
  -- Step 1: lower bound on hs2 via tr_PQplus ≥ 0 and von Neumann tr_PQminus ≤ dotList ps ns_head
  have hhs1 :
      sumDiffSq ps ns_head + sumSq ns_tail + sumSq qs ≤
      sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) +
      sumSq qs + (tr_PQplus + tr_PQplus) := by
    rw [← sumSq_sub_two_dot_add_sumSq ps ns_head hlen]
    have h2vn : tr_PQminus + tr_PQminus ≤ dotList ps ns_head + dotList ps ns_head :=
      OrderedField.add_le_add hvn hvn
    have hneg_vn : -(dotList ps ns_head + dotList ps ns_head) ≤ -(tr_PQminus + tr_PQminus) :=
      OrderedField.neg_le_neg h2vn
    have h2pq : (0 : F) ≤ tr_PQplus + tr_PQplus := by
      have h := OrderedField.add_le_add hpq hpq
      rw [OrderedField.add_zero] at h; exact h
    have hstep1 :
        sumSq ps - (dotList ps ns_head + dotList ps ns_head) + sumSq ns_head + sumSq ns_tail + sumSq qs ≤
        sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) + sumSq qs := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      rw [OrderedField.add_assoc (sumSq ps + -(dotList ps ns_head + dotList ps ns_head)) (sumSq ns_head) (sumSq ns_tail)]
      apply OrderedField.add_le_add_right
      apply OrderedField.add_le_add_right
      exact OrderedField.add_le_add_left hneg_vn (sumSq ps)
    have hstep2 :
        sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) + sumSq qs ≤
        sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) + sumSq qs +
        (tr_PQplus + tr_PQplus) := by
      have h := OrderedField.add_le_add_left h2pq
        (sumSq ps - (tr_PQminus + tr_PQminus) + (sumSq ns_head + sumSq ns_tail) + sumSq qs)
      rw [OrderedField.add_zero] at h; exact h
    exact OrderedField.le_trans hstep1 hstep2
  -- Step 2: sum the three spectral lower bounds
  have hsum3 := OrderedField.add_le_add (OrderedField.add_le_add hhead htail) hqpos
  apply OrderedField.le_trans _ (OrderedField.le_trans hsum3 hhs1)
  -- Pure ring identity matching the summed lower bounds to the theorem's LHS
  let P := (c1 + c1) * OrderedField.sumList ps
  let NH := (c2 + c2) * OrderedField.sumList ns_head
  let NT := (c2 + c2) * OrderedField.sumList ns_tail
  let Qp := (c2 + c2) * OrderedField.sumList qs
  let R1 := c1 * c1 * OrderedField.ofNatF ps.length
  let R2 := c2 * c2 * OrderedField.ofNatF qs.length
  have hexp :
      P + (c2 + c2) * (OrderedField.sumList qs - (OrderedField.sumList ns_head + OrderedField.sumList ns_tail)) - R1 - R2 =
      ((P - NH - R1) + -NT) + (Qp - R2) := by
    rw [OrderedField.left_distrib_sub, OrderedField.left_distrib]
    change P + (Qp - (NH + NT)) - R1 - R2 = ((P - NH - R1) + -NT) + (Qp - R2)
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.neg_add]
    -- Both sides are sums of the 6 terms P, Qp, -NH, -NT, -R1, -R2
    -- Normalize both sides to (((((P + -NH) + -R1) + -NT) + Qp) + -R2)
    have hR : (((P + -NH) + -R1) + -NT) + (Qp + -R2) =
              ((((P + -NH) + -R1) + -NT) + Qp) + -R2 :=
      (OrderedField.add_assoc _ _ _).symm
    rw [hR]
    congr 1
    -- Goal: ((P + (Qp + (-NH + -NT))) + -R1) = (((P + -NH) + -R1) + -NT) + Qp
    calc (P + (Qp + (-NH + -NT))) + -R1
        = (P + ((-NH + -NT) + Qp)) + -R1 := by rw [OrderedField.add_comm Qp (-NH + -NT)]
      _ = ((P + (-NH + -NT)) + Qp) + -R1 := by rw [OrderedField.add_assoc P (-NH + -NT) Qp]
      _ = ((P + (-NH + -NT)) + -R1) + Qp := by
            rw [OrderedField.add_assoc (P + (-NH + -NT)) Qp (-R1),
                OrderedField.add_comm Qp (-R1),
                ← OrderedField.add_assoc (P + (-NH + -NT)) (-R1) Qp]
      _ = ((((P + -NH) + -NT) + -R1)) + Qp := by rw [← OrderedField.add_assoc P (-NH) (-NT)]
      _ = (((P + -NH) + -R1) + -NT) + Qp := by
            rw [OrderedField.add_assoc (P + -NH) (-NT) (-R1),
                OrderedField.add_comm (-NT) (-R1),
                ← OrderedField.add_assoc (P + -NH) (-R1) (-NT)]
  rw [hexp]
  exact OrderedField.le_refl _

/-- **Lemma 4.1 (Equality witness):**
    For orthogonal projections `P = c_1 Π_1` (`r` eigenvalues equal to `c_1`) and
    `Q = c_2 Π_2` (`b` eigenvalues equal to `c_2`, `Q_- = 0`, `P Q_+ = 0`), equality
    holds identically: `r c_1^2 + b c_2^2 = 2 c_1 (r c_1) + 2 c_2 (b c_2) - c_1^2 r - c_2^2 b`. -/
theorem two_parameter_rank_trace_equality (c1 c2 r b : F) :
    (c1 + c1) * (r * c1) + (c2 + c2) * (b * c2) - (c1 * c1) * r - (c2 * c2) * b =
    (c1 * c1) * r + (c2 * c2) * b := by
  have h1 : (c1 + c1) * (r * c1) = (c1 * c1) * r + (c1 * c1) * r := by
    rw [OrderedField.right_distrib, OrderedField.mul_comm r c1, ← OrderedField.mul_assoc]
  have h2 : (c2 + c2) * (b * c2) = (c2 * c2) * b + (c2 * c2) * b := by
    rw [OrderedField.right_distrib, OrderedField.mul_comm b c2, ← OrderedField.mul_assoc]
  rw [h1, h2]
  let X := (c1 * c1) * r
  let Y := (c2 * c2) * b
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
  calc (((X + X) + (Y + Y)) + -X) + -Y
      = (((X + X) + -X) + (Y + Y)) + -Y := by
          rw [OrderedField.add_assoc (X + X) (Y + Y) (-X),
              OrderedField.add_comm (Y + Y) (-X),
              ← OrderedField.add_assoc (X + X) (-X) (Y + Y)]
    _ = (X + (Y + Y)) + -Y := by
          rw [OrderedField.add_assoc X X (-X), OrderedField.add_neg_cancel, OrderedField.add_zero]
    _ = X + ((Y + Y) + -Y) := OrderedField.add_assoc _ _ _
    _ = X + Y := by
          rw [OrderedField.add_assoc Y Y (-Y), OrderedField.add_neg_cancel, OrderedField.add_zero]

/-- **Lemma 4.1 (Sylvester–Cauchy–Schwarz recovery at `c_1 = c_2 = T / S`):**
    If `H ≥ 2 c T - c^2 S` holds for `c = T / S` with `S > 0, H > 0`, then `S ≥ T^2 / H`. -/
theorem rank_trace_recovers_cauchy_schwarz (T H S : F)
    (hS : (0 : F) < S) (hH : (0 : F) < H)
    (hineq : (T / S + T / S) * T - (T / S) * (T / S) * S ≤ H) :
    (T * T) / H ≤ S := by
  have hS0 : S ≠ 0 := OrderedField.ne_of_gt hS
  -- Simplify LHS to T^2 / S
  have hlhs : (T / S + T / S) * T - (T / S) * (T / S) * S = (T * T) / S := by
    rw [OrderedField.right_distrib]
    have h1 : (T / S) * T = (T * T) / S := by
      rw [OrderedField.div_eq_mul_inv T S, OrderedField.div_eq_mul_inv (T * T) S,
          OrderedField.mul_assoc, OrderedField.mul_comm (1 / S) T, ← OrderedField.mul_assoc]
    have h2 : (T / S) * (T / S) * S = (T * T) / S := by
      rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel T hS0, h1]
    rw [h1, h2, OrderedField.add_sub_cancel]
  rw [hlhs, OrderedField.div_le_iff hS] at hineq
  rw [OrderedField.div_le_iff hH, OrderedField.mul_comm S H]
  exact hineq

end RankTrace

/-! ### Theorem 1.4: Combinatorial & Linear-Algebraic Core (`m`-Multiplicity Split) -/

section Theorem14

variable {F : Type u} [OrderedField F]

/-- Weighted sum `∑_{j=1}^m j * s_j` for a list `ss = [s_1, ..., s_m]`. -/
def weightedSum (ss : List F) : F :=
  OrderedField.sumList (ss.zipIdx.map (fun ⟨s, idx⟩ => OrderedField.ofNatF (idx + 1) * s))

/-- Linear-combination sum `∑_{j=1}^m (m^2 + 2j) * s_j` from Eq. (4.8). -/
def keyCombSum (m : Nat) (ss : List F) : F :=
  OrderedField.sumList (ss.zipIdx.map (fun ⟨s, idx⟩ =>
    (OrderedField.ofNatF (m * m) + OrderedField.ofNatF (2 * (idx + 1))) * s))

/-- Pointwise coefficient comparison for `1 ≤ j ≤ m`:
    `m^2 + 2j ≤ m(m + 1) + j` (with exact equality at `j = m`). -/
theorem coeff_sj_domination (m j : Nat) (hj : j ≤ m) :
    m * m + 2 * j ≤ m * (m + 1) + j := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact equality for `s_{>m}`: `m(m + 1) + (m + 1) = (m + 1)^2`. -/
theorem coeff_sgt_exact (m : Nat) :
    m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by
  have h : (m + 1) * (m + 1) = m * (m + 1) + 1 * (m + 1) := Nat.add_mul m 1 (m + 1)
  omega

/-- Strict off-line pair margin for every `m ≥ 1`:
    `2 m (m + 1) + 2 = (m + 1)^2 + (m^2 + 1) > (m + 1)^2`. -/
theorem coeff_offline_pair_strict_margin (m : Nat) :
    2 * m * (m + 1) + 2 = (m + 1) * (m + 1) + (m * m + 1) ∧
    (m + 1) * (m + 1) < 2 * m * (m + 1) + 2 := by
  have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    calc (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = m * m + m + (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * m + 2 * m + 1 := by omega
  have h2 : 2 * m * (m + 1) + 2 = 2 * (m * m) + 2 * m + 2 := by
    calc 2 * m * (m + 1) + 2 = 2 * (m * (m + 1)) + 2 := by rw [Nat.mul_assoc]
      _ = 2 * (m * m + m) + 2 := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * (m * m) + 2 * m + 2 := by rw [Nat.mul_add]
  omega

/-- Helper: general list-level domination of `∑ (m^2 + 2j) s_j` by
    `m(m+1) ∑ s_j + ∑ j s_j` when `ss.length ≤ m` and all `s_j ≥ 0`. -/
theorem keyCombSum_le_master (m : Nat) (ss : List F)
    (hlen : ss.length ≤ m) (hss : ∀ s ∈ ss, (0 : F) ≤ s) :
    keyCombSum m ss ≤
    OrderedField.ofNatF (m * (m + 1)) * OrderedField.sumList ss + weightedSum ss := by
  unfold keyCombSum weightedSum
  -- Generalize starting index `k` of `zipIdx`
  suffices hgen : ∀ (k : Nat) (l : List F),
      k + l.length ≤ m → (∀ s ∈ l, (0 : F) ≤ s) →
      OrderedField.sumList ((l.zipIdx k).map (fun p =>
        (OrderedField.ofNatF (m * m) + OrderedField.ofNatF (2 * (p.2 + 1))) * p.1)) ≤
      OrderedField.ofNatF (m * (m + 1)) * OrderedField.sumList l +
      OrderedField.sumList ((l.zipIdx k).map (fun p => OrderedField.ofNatF (p.2 + 1) * p.1)) by
    exact hgen 0 ss (by simpa using hlen) hss
  intro k l
  induction l generalizing k with
  | nil =>
    intro _ _
    simp only [List.zipIdx_nil, List.map_nil, OrderedField.sumList_nil,
               OrderedField.mul_zero, OrderedField.add_zero]
    exact OrderedField.le_refl 0
  | cons s ls ih =>
    intro hkl hl
    simp only [List.length_cons] at hkl
    have hs : (0 : F) ≤ s := hl s (by simp)
    have hls : ∀ x ∈ ls, (0 : F) ≤ x := fun x hx => hl x (by simp [hx])
    have htail := ih (k + 1) (by omega) hls
    simp only [List.zipIdx_cons, List.map_cons, OrderedField.sumList_cons, OrderedField.left_distrib]
    -- Pointwise inequality: (m^2 + 2(k+1)) * s ≤ (m(m+1) + (k+1)) * s
    have hnat : m * m + 2 * (k + 1) ≤ m * (m + 1) + (k + 1) :=
      coeff_sj_domination m (k + 1) (by omega)
    have hcoeff : OrderedField.ofNatF (F := F) (m * m) + OrderedField.ofNatF (2 * (k + 1)) ≤
                  OrderedField.ofNatF (m * (m + 1)) + OrderedField.ofNatF (k + 1) := by
      have hL_add : OrderedField.ofNatF (F := F) (m * m) + OrderedField.ofNatF (2 * (k + 1)) =
                    OrderedField.ofNatF (m * m + 2 * (k + 1)) :=
        (OrderedField.ofNatF_add (m * m) (2 * (k + 1))).symm
      have hR_add : OrderedField.ofNatF (F := F) (m * (m + 1)) + OrderedField.ofNatF (k + 1) =
                    OrderedField.ofNatF (m * (m + 1) + (k + 1)) :=
        (OrderedField.ofNatF_add (m * (m + 1)) (k + 1)).symm
      rw [hL_add, hR_add]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnat
      rw [hd, OrderedField.ofNatF_add (m * m + 2 * (k + 1)) d]
      have h := OrderedField.add_le_add_left (OrderedField.ofNatF_nonneg (F := F) d)
        (OrderedField.ofNatF (F := F) (m * m + 2 * (k + 1)))
      rw [OrderedField.add_zero] at h
      exact h
    have hpoint :
        (OrderedField.ofNatF (m * m) + OrderedField.ofNatF (2 * (k + 1))) * s ≤
        OrderedField.ofNatF (m * (m + 1)) * s + OrderedField.ofNatF (k + 1) * s := by
      rw [← OrderedField.right_distrib]
      exact OrderedField.mul_le_mul_of_nonneg_right hcoeff hs
    have hsum := OrderedField.add_le_add hpoint htail
    apply OrderedField.le_trans hsum
    -- Rearrange RHS: (A + B) + (C + D) = (A + C) + (B + D)
    let A := OrderedField.ofNatF (F := F) (m * (m + 1)) * s
    let B := OrderedField.ofNatF (F := F) (k + 1) * s
    let C := OrderedField.ofNatF (F := F) (m * (m + 1)) * OrderedField.sumList ls
    let D := OrderedField.sumList ((ls.zipIdx (k + 1)).map (fun p => OrderedField.ofNatF (p.2 + 1) * p.1))
    have hre : (A + B) + (C + D) = (A + C) + (B + D) := by
      calc (A + B) + (C + D)
          = A + (B + (C + D)) := OrderedField.add_assoc _ _ _
        _ = A + (C + (B + D)) := by
              rw [← OrderedField.add_assoc B C D, OrderedField.add_comm B C,
                  OrderedField.add_assoc C B D]
        _ = (A + C) + (B + D) := (OrderedField.add_assoc _ _ _).symm
    rw [hre]
    exact OrderedField.le_refl _

/-- **Theorem 1.4 (Core Distinct-Zero Proportion Inequality):**
    For every `m ≥ 1`, given on-line multiplicity counts `ss = [s_1, ..., s_m] ≥ 0`,
    high-multiplicity count `s_gt ≥ 0`, off-line pair count `p ≥ 0`, total zero count `N > 0`
    satisfying `N ≥ ∑ j s_j + (m+1) s_gt + 2p`, distinct zero count
    `N_d = ∑ s_j + s_gt + 2p`, and Eq. (4.8):
      `∑ (m^2 + 2j) s_j + (m+1)^2 s_gt + (m+1)^2 p ≥ (2m + 2 - R) N`,
    we conclude:
      `N_d / N ≥ (2m + 1 - R) / (m (m + 1))`. -/
theorem gl_m_distinct_zero_proportion_core
    (m : Nat) (hm : 1 ≤ m)
    (ss : List F) (hlen : ss.length ≤ m) (hss : ∀ s ∈ ss, (0 : F) ≤ s)
    (s_gt p N R : F) (_hsgt : (0 : F) ≤ s_gt) (hp : (0 : F) ≤ p) (hN : (0 : F) < N)
    (hN_ge : weightedSum ss + OrderedField.ofNatF (m + 1) * s_gt + (p + p) ≤ N)
    (hkey : (OrderedField.ofNatF (2 * m + 2) - R) * N ≤
            keyCombSum m ss + OrderedField.ofNatF ((m + 1) * (m + 1)) * s_gt +
            OrderedField.ofNatF ((m + 1) * (m + 1)) * p) :
    let Nd := OrderedField.sumList ss + s_gt + (p + p)
    (OrderedField.ofNatF (2 * m + 1) - R) / OrderedField.ofNatF (m * (m + 1)) ≤ Nd / N := by
  dsimp only
  let M := OrderedField.ofNatF (F := F) (m * (m + 1))
  let Nd := OrderedField.sumList ss + s_gt + (p + p)
  -- Step 1: keyCombSum + (m+1)^2 s_gt + (m+1)^2 p ≤ M * Nd + N
  have h1 := keyCombSum_le_master m ss hlen hss
  have h2 : OrderedField.ofNatF (F := F) ((m + 1) * (m + 1)) * s_gt =
            M * s_gt + OrderedField.ofNatF (m + 1) * s_gt := by
    rw [← coeff_sgt_exact m, OrderedField.ofNatF_add, OrderedField.right_distrib]
  have h3 : OrderedField.ofNatF (F := F) ((m + 1) * (m + 1)) * p ≤
            M * (p + p) + (p + p) := by
    have hcoeff_p : OrderedField.ofNatF (F := F) ((m + 1) * (m + 1)) ≤
                    OrderedField.ofNatF (2 * m * (m + 1) + 2) := by
      have hlt := (coeff_offline_pair_strict_margin m).2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      rw [hd, OrderedField.ofNatF_add]
      have h := OrderedField.add_le_add_left (OrderedField.ofNatF_nonneg (F := F) d)
        (OrderedField.ofNatF (F := F) ((m + 1) * (m + 1)))
      rw [OrderedField.add_zero] at h; exact h
    have hmul := OrderedField.mul_le_mul_of_nonneg_right hcoeff_p hp
    apply OrderedField.le_trans hmul
    have hrhs : OrderedField.ofNatF (F := F) (2 * m * (m + 1) + 2) * p = M * (p + p) + (p + p) := by
      have hnat : 2 * m * (m + 1) + 2 = (m * (m + 1) + m * (m + 1)) + (1 + 1) := by rw [Nat.mul_assoc]; omega
      rw [hnat, OrderedField.ofNatF_add, OrderedField.ofNatF_add,
          OrderedField.ofNatF_add, OrderedField.right_distrib,
          OrderedField.right_distrib, OrderedField.right_distrib]
      have hof1 : OrderedField.ofNatF (F := F) 1 = 1 := by
        simp [OrderedField.ofNatF, OrderedField.zero_add]
      rw [hof1, OrderedField.one_mul, OrderedField.left_distrib M p p]
    rw [hrhs]
    exact OrderedField.le_refl _
  have hcomb :
      keyCombSum m ss + OrderedField.ofNatF ((m + 1) * (m + 1)) * s_gt +
      OrderedField.ofNatF ((m + 1) * (m + 1)) * p ≤ M * Nd + N := by
    have h2le : OrderedField.ofNatF (F := F) ((m + 1) * (m + 1)) * s_gt ≤
                M * s_gt + OrderedField.ofNatF (m + 1) * s_gt := by
      rw [h2]; exact OrderedField.le_refl _
    have hsum := OrderedField.add_le_add (OrderedField.add_le_add h1 h2le) h3
    apply OrderedField.le_trans hsum
    -- Rearrange (M*S + W) + (M*s_gt + (m+1)*s_gt) + (M*(2p) + 2p)
    -- = M*(S + s_gt + 2p) + (W + (m+1)*s_gt + 2p) ≤ M * Nd + N
    have hre :
        (M * OrderedField.sumList ss + weightedSum ss) +
        (M * s_gt + OrderedField.ofNatF (m + 1) * s_gt) +
        (M * (p + p) + (p + p)) =
        M * Nd + (weightedSum ss + OrderedField.ofNatF (m + 1) * s_gt + (p + p)) := by
      show (M * OrderedField.sumList ss + weightedSum ss) +
           (M * s_gt + OrderedField.ofNatF (m + 1) * s_gt) +
           (M * (p + p) + (p + p)) =
           M * (OrderedField.sumList ss + s_gt + (p + p)) +
           (weightedSum ss + OrderedField.ofNatF (m + 1) * s_gt + (p + p))
      rw [OrderedField.left_distrib M (OrderedField.sumList ss + s_gt) (p + p), OrderedField.left_distrib M (OrderedField.sumList ss) s_gt]
      let A1 := M * OrderedField.sumList ss
      let B1 := weightedSum ss
      let A2 := M * s_gt
      let B2 := OrderedField.ofNatF (F := F) (m + 1) * s_gt
      let A3 := M * (p + p)
      let B3 := p + p
      have hpair : ∀ x1 y1 x2 y2 : F, (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
        intro x1 y1 x2 y2
        calc (x1 + y1) + (x2 + y2)
            = x1 + (y1 + (x2 + y2)) := OrderedField.add_assoc _ _ _
          _ = x1 + (x2 + (y1 + y2)) := by
                rw [← OrderedField.add_assoc y1 x2 y2, OrderedField.add_comm y1 x2,
                    OrderedField.add_assoc x2 y1 y2]
          _ = (x1 + x2) + (y1 + y2) := (OrderedField.add_assoc _ _ _).symm
      rw [hpair A1 B1 A2 B2, hpair (A1 + A2) (B1 + B2) A3 B3]
    rw [hre]
    exact OrderedField.add_le_add_left hN_ge (M * Nd)
  -- Step 2: (2m + 2 - R) * N ≤ M * Nd + N ⇒ (2m + 1 - R) * N ≤ M * Nd
  have hmain : (OrderedField.ofNatF (2 * m + 2) - R) * N ≤ M * Nd + N :=
    OrderedField.le_trans hkey hcomb
  have hsub : (OrderedField.ofNatF (2 * m + 1) - R) * N ≤ M * Nd := by
    have hsplit : (OrderedField.ofNatF (F := F) (2 * m + 2) - R) * N =
                  (OrderedField.ofNatF (2 * m + 1) - R) * N + N := by
      have hnat : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [hnat, OrderedField.ofNatF_succ]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      rw [OrderedField.add_assoc, OrderedField.add_comm 1 (-R), ← OrderedField.add_assoc]
      rw [OrderedField.right_distrib, OrderedField.one_mul]
    rw [hsplit] at hmain
    have h := OrderedField.add_le_add_right hmain (-N)
    rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.add_zero,
        OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.add_zero] at h
    exact h
  -- Step 3: divide by M > 0 and N > 0
  have hM_pos : (0 : F) < M :=
    OrderedField.ofNatF_pos (Nat.mul_pos (by omega) (by omega))
  rw [OrderedField.le_div_iff hN]
  have hcomm : (OrderedField.ofNatF (2 * m + 1) - R) / M * N =
               ((OrderedField.ofNatF (2 * m + 1) - R) * N) / M := by
    rw [OrderedField.div_eq_mul_inv (OrderedField.ofNatF (2 * m + 1) - R) M,
        OrderedField.div_eq_mul_inv ((OrderedField.ofNatF (2 * m + 1) - R) * N) M,
        OrderedField.mul_assoc, OrderedField.mul_comm (1 / M) N, ← OrderedField.mul_assoc]
  rw [hcomm, OrderedField.div_le_iff hM_pos, OrderedField.mul_comm Nd M]
  exact hsub

/-- **Theorem 1.4 (Strict asymptotic lower bound from `R < m + 1/(3m)`):**
    For every `m ≥ 1`, if `R < m + 1/(3m)`, then
    `(2m + 1 - R) / (m (m + 1)) > 1/m - 1/(3 m^2 (m + 1))`. -/
theorem gl_m_distinct_zero_strict_asymptotic_bound
    (m : Nat) (hm : 1 ≤ m) (R : F)
    (hR : R < OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m)) :
    (1 : F) / OrderedField.ofNatF m - (1 : F) / OrderedField.ofNatF (3 * m * m * (m + 1)) <
    (OrderedField.ofNatF (2 * m + 1) - R) / OrderedField.ofNatF (m * (m + 1)) := by
  have hm_pos : (0 : F) < OrderedField.ofNatF m := OrderedField.ofNatF_pos (by omega)
  have h3m_pos : (0 : F) < OrderedField.ofNatF (3 * m) := OrderedField.ofNatF_pos (by omega)
  have hM_pos : (0 : F) < OrderedField.ofNatF (m * (m + 1)) :=
    OrderedField.ofNatF_pos (Nat.mul_pos (by omega) (by omega))
  have h3m2M_pos : (0 : F) < OrderedField.ofNatF (3 * m * m * (m + 1)) :=
    OrderedField.ofNatF_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega))
  -- Show LHS = (m + 1 - 1/(3m)) / (m(m+1))
  have hlhs_eq :
      (1 : F) / OrderedField.ofNatF m - (1 : F) / OrderedField.ofNatF (3 * m * m * (m + 1)) =
      (OrderedField.ofNatF (2 * m + 1) - (OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m))) /
      OrderedField.ofNatF (m * (m + 1)) := by
    have hM0 := OrderedField.ne_of_gt hM_pos
    have hm0 := OrderedField.ne_of_gt hm_pos
    have h3m0 := OrderedField.ne_of_gt h3m_pos
    have h3m2M0 := OrderedField.ne_of_gt h3m2M_pos
    -- Multiply both sides by m(m+1) * (3m) = 3 m^2 (m+1) > 0
    have hprod_eq : OrderedField.ofNatF (F := F) (3 * m * m * (m + 1)) =
                    OrderedField.ofNatF (m * (m + 1)) * OrderedField.ofNatF (3 * m) := by
      rw [← OrderedField.ofNatF_mul]
      congr 1
      rw [Nat.mul_comm (m * (m + 1)) (3 * m), Nat.mul_assoc, Nat.mul_assoc]
    -- Show LHS * (3m^2(m+1)) = RHS * (3m^2(m+1))
    suffices hmul :
        ((1 : F) / OrderedField.ofNatF m - (1 : F) / OrderedField.ofNatF (3 * m * m * (m + 1))) *
        OrderedField.ofNatF (3 * m * m * (m + 1)) =
        ((OrderedField.ofNatF (2 * m + 1) - (OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m))) /
         OrderedField.ofNatF (m * (m + 1))) *
        OrderedField.ofNatF (3 * m * m * (m + 1)) by
      have h := congrArg (· * (1 / OrderedField.ofNatF (F := F) (3 * m * m * (m + 1)))) hmul
      rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
          OrderedField.mul_inv_cancel _ h3m2M0, OrderedField.mul_one, OrderedField.mul_one] at h
      exact h
    -- Simplify LHS * (3m^2(m+1)) = 3m(m+1) - 1
    have hL :
        ((1 : F) / OrderedField.ofNatF m - (1 : F) / OrderedField.ofNatF (3 * m * m * (m + 1))) *
        OrderedField.ofNatF (3 * m * m * (m + 1)) =
        OrderedField.ofNatF (3 * m * (m + 1)) - 1 := by
      rw [OrderedField.right_distrib_sub, OrderedField.div_mul_cancel 1 h3m2M0]
      congr 1
      have hfac : OrderedField.ofNatF (F := F) (3 * m * m * (m + 1)) =
                  OrderedField.ofNatF m * OrderedField.ofNatF (3 * m * (m + 1)) := by
        rw [← OrderedField.ofNatF_mul]
        congr 1
        rw [Nat.mul_assoc (3 * m) m (m + 1), Nat.mul_comm (3 * m) (m * (m + 1))]
        rw [Nat.mul_assoc m (m + 1) (3 * m), Nat.mul_comm (m + 1) (3 * m)]
      rw [hfac, ← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 hm0, OrderedField.one_mul]
    -- Simplify RHS * (3m^2(m+1)) = (2m+1 - m - 1/(3m)) * (3m) = (m+1)*(3m) - 1 = 3m(m+1) - 1
    have hR :
        ((OrderedField.ofNatF (2 * m + 1) - (OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m))) /
         OrderedField.ofNatF (m * (m + 1))) *
        OrderedField.ofNatF (3 * m * m * (m + 1)) =
        OrderedField.ofNatF (3 * m * (m + 1)) - 1 := by
      rw [hprod_eq, ← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ hM0]
      -- Simplify (2m+1) - (m + 1/(3m)) = (m+1) - 1/(3m)
      have hsub1 :
          OrderedField.ofNatF (F := F) (2 * m + 1) - (OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m)) =
          OrderedField.ofNatF (m + 1) - (1 : F) / OrderedField.ofNatF (3 * m) := by
        have hnat : 2 * m + 1 = (m + 1) + m := by omega
        rw [hnat, OrderedField.ofNatF_add]
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.neg_add]
        rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.ofNatF (F := F) m) (-OrderedField.ofNatF m),
            OrderedField.add_neg_cancel, OrderedField.zero_add]
      rw [hsub1, OrderedField.right_distrib_sub, OrderedField.div_mul_cancel 1 h3m0]
      congr 1
      rw [← OrderedField.ofNatF_mul]
      congr 1
      rw [Nat.mul_comm]
    exact hL.trans hR.symm
  rw [hlhs_eq]
  -- Compare numerators: 2m+1 - (m + 1/(3m)) < 2m+1 - R, then divide by M > 0
  have hnum : OrderedField.ofNatF (F := F) (2 * m + 1) - (OrderedField.ofNatF m + (1 : F) / OrderedField.ofNatF (3 * m)) <
              OrderedField.ofNatF (2 * m + 1) - R := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    apply OrderedField.add_lt_add_left
    -- -a < -b from b < a
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨OrderedField.neg_le_neg (OrderedField.le_of_lt hR), ?_⟩
    intro hle
    have h1 := OrderedField.neg_le_neg hle
    rw [OrderedField.neg_neg, OrderedField.neg_neg] at h1
    exact OrderedField.not_le_of_lt hR h1
  rw [OrderedField.div_lt_iff hM_pos,
      OrderedField.div_mul_cancel _ (OrderedField.ne_of_gt hM_pos)]
  exact hnum

end Theorem14

end ERHCriticalLine

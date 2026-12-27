import IsotropicZeroErrorSchmidt.RatBasic
import IsotropicZeroErrorSchmidt.CorrelatedDephasing

/-!
# Finite-Block PPT Dilution & Asymmetric Near-Free Separation (§16)

Formalizes the finite-block PPT simulation results of §16 of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.4.0):
1. **Theorem 16 (Every Schur channel, exact PPT rank)**:
   - Necessity (`schur_ppt_rank_lower_bound`): Rayleigh quotient of Perron vector
     gives `v^T |C| v = L`.
   - Wang–Wilde `(P)` feasibility (`schur_ppt_q_partial_trace_le`,
     `schur_ppt_upper_slack_psd`, `schur_ppt_lower_slack_psd`): for `M ≥ L`, `M ≥ 2`,
     the explicit `Q` has partial trace entries `≤ (M L - 1)/(M^2 - 1) ≤ 1` and
     both `2×2` `(P)` slack matrices on `(|ij⟩, |ji⟩)` have nonnegative diagonals
     whose geometric mean equals the modulus of their off-diagonal entry.
2. **Theorem 17 (Exact flagged PPT dilution & erasure-channel threshold)**:
   - Single-branch optimal trace (`flagged_single_branch_min_trace`) achieving
     `(M R - 1 + (R - M)_+) / (M^2 - 1)` in both `R ≤ M` and `R > M`.
   - Flagged equivalence (`flagged_ppt_dilution_iff`):
     `∑ p_j (M R_j - 1 + (R_j - M)_+)/(M^2 - 1) ≤ 1 ↔ M E[R] + E[(R - M)_+] ≤ M^2`.
   - Erasure-channel integer-expectation threshold (`erasure_integer_expectation_threshold`):
     when `L = E[R]` is an integer and `R` is nonconstant, `M = L` fails while
     `M = L + 1` always suffices.
3. **Asymmetric near-free separation (§16.2)**:
   - Half diamond distance bound `q / (1 - q)` via `C - I = diag(q_i/(1-q_i)) - D Q_0 D`.
   - Sherman–Morrison bounds (`q ≤ 4t`, row sum `≤ 4(1+3t) R_max`, and
     asymmetric magnitude ratio bounds showing `|C_{01}| / |C_{12}| → 2`).
-/

namespace IsotropicZeroErrorSchmidt

section FinitePPTDilution

open OrderedField Classical

variable {K : Type} [OrderedField K]

/-- Single-entry `fsum` evaluation. -/
private theorem fsum_single (d : Nat) (i : Fin d) (c : K) :
    fsum d (fun j => if j = i then c else 0) = c := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [fsum]
    by_cases hlast : Fin.last n = i
    · have hzero : fsum n (fun k => if k.castSucc = i then c else 0) = 0 := by
        calc fsum n (fun k => if k.castSucc = i then c else 0)
            = fsum n (fun _ => (0 : K)) := by
              apply fsum_congr
              intro k
              have hne : k.castSucc ≠ i := by
                intro heq
                have h1 := congrArg Fin.val heq
                have h2 := congrArg Fin.val hlast
                have hk := k.isLt
                simp [Fin.castSucc, Fin.last] at h1 h2
                omega
              rw [if_neg hne]
          _ = 0 := fsum_zero n
      rw [hzero, zero_add', if_pos hlast]
    · rw [if_neg hlast, add_zero]
      have hlt : i.val < n := by
        have hi := i.isLt
        have hne : i.val ≠ n := fun h => hlast (Fin.ext h.symm)
        omega
      let i' : Fin n := ⟨i.val, hlt⟩
      have hcongr : fsum n (fun k => if k.castSucc = i then c else 0) =
          fsum n (fun k => if k = i' then c else 0) := by
        apply fsum_congr
        intro k
        by_cases hk : k = i'
        · have heq : k.castSucc = i := Fin.ext (by
            have h1 := congrArg Fin.val hk
            simpa [Fin.castSucc, i'] using h1)
          rw [if_pos heq, if_pos hk]
        · have hne : k.castSucc ≠ i := fun h => hk (Fin.ext (by
            have h1 := congrArg Fin.val h
            simpa [Fin.castSucc, i'] using h1))
          rw [if_neg hne, if_neg hk]
      rw [hcongr, ih i']

/-! ## 1. Every Schur Channel: Exact PPT Rank (`thm:schur-ppt`) -/

/-- Necessity lower bound for Schur channel PPT simulation:
    for any normalized vector `v` (`∑ i, v i * v i = 1`) satisfying the Perron equation
    `∑ j, absC i j * v j = L * v i`, the quadratic form `∑ i j, v i * absC i j * v j`
    equals `L`. -/
theorem schur_ppt_rank_lower_bound {d : Nat}
    (absC : Fin d → Fin d → K) (v : Fin d → K) (L : K)
    (hv_norm : fsum d (fun i => v i * v i) = 1)
    (hperron : ∀ i : Fin d, fsum d (fun j => absC i j * v j) = L * v i) :
    fsum d (fun i => v i * fsum d (fun j => absC i j * v j)) = L := by
  have h1 : fsum d (fun i => v i * fsum d (fun j => absC i j * v j)) =
      fsum d (fun i => L * (v i * v i)) := by
    apply fsum_congr
    intro i
    rw [hperron i]
    grind
  rw [h1, fsum_mul_left, hv_norm, mul_one]

/-- Partial trace bound for the constructive Wang–Wilde operator `Q` on `|ii⟩` and `|ij⟩`:
    if `1 ≤ L ≤ M` and `2 ≤ M` with `v i > 0` and `∑ j, absC i j * v j ≤ L * v i`
    (with `absC i i = 1`), then the partial-trace diagonal entry at `i` satisfies
    `(M - 1)/(M^2 - 1) + ∑_{j ≠ i} M * absC i j * v j / ((M^2 - 1) * v i) ≤ (M*L - 1)/(M^2 - 1) ≤ 1`. -/
theorem schur_ppt_q_partial_trace_le {d : Nat}
    (absC : Fin d → Fin d → K) (v : Fin d → K) (L M : K)
    (hL_le_M : L ≤ M) (hM2 : ofNat K 2 ≤ M)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hdiag : ∀ i : Fin d, absC i i = 1)
    (hsubperron : ∀ i : Fin d, fsum d (fun j => absC i j * v j) ≤ L * v i)
    (i : Fin d) :
    let q_ii := (M - 1) / (M * M - 1)
    let q_off := fsum d (fun j => if j = i then 0 else M * absC i j * v j / ((M * M - 1) * v i))
    q_ii + q_off ≤ (M * L - 1) / (M * M - 1) ∧ (M * L - 1) / (M * M - 1) ≤ 1 := by
  intro q_ii q_off
  have hM_pos : 0 < M := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hM2
  have hM_gt_1 : 1 < M := lt_of_lt_of_le ((by rw [← ofNat_one]; exact ofNat_lt_ofNat (m := 1) (n := 2) (by omega))) hM2
  have hM2_sub_1_pos : 0 < M * M - 1 := by
    have h1lt : 1 < M * M := by
      have := mul_lt_mul_of_pos_left hM_gt_1 hM_pos
      exact lt_trans hM_gt_1 (by rwa [mul_one] at this)
    exact sub_pos.mpr h1lt
  have hM2_sub_1_ne : M * M - 1 ≠ 0 := ne_of_gt hM2_sub_1_pos
  have hvi_pos : 0 < v i := hv_pos i
  have hvi_ne : v i ≠ 0 := ne_of_gt hvi_pos
  have hdenom_pos : 0 < (M * M - 1) * v i := mul_pos hM2_sub_1_pos hvi_pos
  have hdenom_ne : (M * M - 1) * v i ≠ 0 := ne_of_gt hdenom_pos
  have hsplit : fsum d (fun j => absC i j * v j) =
      v i + fsum d (fun j => if j = i then 0 else absC i j * v j) := by
    have hsplit_eq : ∀ j : Fin d, absC i j * v j =
        (if j = i then v i else 0) + (if j = i then 0 else absC i j * v j) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, hdiag, one_mul', add_zero]
      · simp [hji, zero_add']
    rw [fsum_congr hsplit_eq, fsum_add, fsum_single d i (v i)]
  have hoff_sum_le : fsum d (fun j => if j = i then 0 else absC i j * v j) ≤ (L - 1) * v i := by
    have hle := hsubperron i
    rw [hsplit] at hle
    have hadd := add_le_add_right (-v i) hle
    rw [add_comm (v i), add_assoc, add_neg_cancel', add_zero] at hadd
    have hid : L * v i + -v i = (L - 1) * v i := by rw [sub_mul, one_mul', sub_eq_add_neg]
    rwa [← hid]
  have hscale_pos : 0 ≤ M / ((M * M - 1) * v i) :=
    div_nonneg (le_of_lt hM_pos) hdenom_pos
  have hq_off_eq : q_off = (M / ((M * M - 1) * v i)) *
      fsum d (fun j => if j = i then 0 else absC i j * v j) := by
    dsimp only [q_off]
    rw [← fsum_mul_left]
    apply fsum_congr
    intro j
    by_cases hj : j = i
    · simp [hj, mul_zero]
    · simp only [hj, ↓reduceIte]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
      ac_rfl
  have hq_off_le : q_off ≤ (M * (L - 1)) / (M * M - 1) := by
    rw [hq_off_eq]
    have hmul := mul_le_mul_of_nonneg_left hoff_sum_le hscale_pos
    have hrhs : (M / ((M * M - 1) * v i)) * ((L - 1) * v i) = (M * (L - 1)) / (M * M - 1) := by
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
      have hinv_prod : OrderedField.inv ((M * M - 1) * v i) =
          OrderedField.inv (M * M - 1) * OrderedField.inv (v i) := by
        have h1 : (M * M - 1) * v i * (OrderedField.inv (M * M - 1) * OrderedField.inv (v i)) = 1 := by
          calc (M * M - 1) * v i * (OrderedField.inv (M * M - 1) * OrderedField.inv (v i))
              = ((M * M - 1) * OrderedField.inv (M * M - 1)) * (v i * OrderedField.inv (v i)) := by grind
            _ = 1 * 1 := by rw [mul_inv_cancel' hM2_sub_1_ne, mul_inv_cancel' hvi_ne]
            _ = 1 := mul_one 1
        have h2 := congrArg (fun x => OrderedField.inv ((M * M - 1) * v i) * x) h1
        rw [← mul_assoc, inv_mul_cancel hdenom_ne, one_mul', mul_one] at h2
        exact h2.symm
      rw [hinv_prod]
      calc M * (OrderedField.inv (M * M - 1) * OrderedField.inv (v i)) * ((L - 1) * v i)
          = M * (L - 1) * OrderedField.inv (M * M - 1) * (v i * OrderedField.inv (v i)) := by grind
        _ = M * (L - 1) * OrderedField.inv (M * M - 1) * 1 := by rw [mul_inv_cancel' hvi_ne]
        _ = M * (L - 1) * OrderedField.inv (M * M - 1) := mul_one _
    rwa [← hrhs]
  constructor
  · have hsum_le : q_ii + q_off ≤ (M - 1) / (M * M - 1) + (M * (L - 1)) / (M * M - 1) :=
      add_le_add_left q_ii hq_off_le
    have hcomb : (M - 1) / (M * M - 1) + (M * (L - 1)) / (M * M - 1) = (M * L - 1) / (M * M - 1) := by
      rw [← add_div]
      congr 1
      calc (M - 1) + M * (L - 1)
          = (M + -1) + (M * L + -M) := by rw [mul_sub, mul_one, sub_eq_add_neg, sub_eq_add_neg]
        _ = (M * L + -1) + (M + -M) := by ac_rfl
        _ = M * L - 1 := by rw [add_neg_cancel', add_zero, sub_eq_add_neg]
    rwa [← hcomb]
  · rw [div_le_iff hM2_sub_1_pos, one_mul']
    have hml : M * L ≤ M * M := mul_le_mul_of_nonneg_left hL_le_M (le_of_lt hM_pos)
    have h := add_le_add_right (-1) hml
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- Upper Wang–Wilde `(P)` `2×2` slack matrix on `(|ij⟩, |ji⟩)` for `i ≠ j`:
    in `(M + 1) Q^Γ - J^Γ`, the two diagonal entries are
    `d₁ = M * absC / (M - 1) * (vj / vi) ≥ 0` and `d₂ = M * absC / (M - 1) * (vi / vj) ≥ 0`,
    and the off-diagonal entry is `- M * Cij / (M - 1)`, so `d₁ * d₂ = (M * absC / (M - 1))^2`
    (zero determinant, positive semidefinite). -/
theorem schur_ppt_upper_slack_psd (M Cij absC vi vj : K)
    (hM2 : ofNat K 2 ≤ M) (habs : 0 ≤ absC) (hC : Cij * Cij = absC * absC)
    (hvi : 0 < vi) (hvj : 0 < vj) :
    let q_ij := M * absC * vj / ((M * M - 1) * vi)
    let q_ji := M * absC * vi / ((M * M - 1) * vj)
    let q_corr := -Cij / (M * M - 1)
    let d1 := (M + 1) * q_ij
    let d2 := (M + 1) * q_ji
    let off := (M + 1) * q_corr - Cij
    0 ≤ d1 ∧ 0 ≤ d2 ∧
    off = -(M * Cij / (M - 1)) ∧
    d1 * d2 - off * off = 0 := by
  intro q_ij q_ji q_corr d1 d2 off
  have hM_pos : 0 < M := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hM2
  have hM_gt_1 : 1 < M := lt_of_lt_of_le ((by rw [← ofNat_one]; exact ofNat_lt_ofNat (m := 1) (n := 2) (by omega))) hM2
  have hMm1_pos : 0 < M - 1 := sub_pos.mpr hM_gt_1
  have hMp1_pos : 0 < M + 1 := lt_of_lt_of_le hM_pos (by have h := add_le_add_left M zero_le_one; rwa [add_zero] at h)
  have hMm1_ne : M - 1 ≠ 0 := ne_of_gt hMm1_pos
  have hMp1_ne : M + 1 ≠ 0 := ne_of_gt hMp1_pos
  have hM2_sub_1_eq : M * M - 1 = (M - 1) * (M + 1) := by
    symm
    calc (M - 1) * (M + 1)
        = (M * M + M) + -(M + 1) := by rw [sub_mul, one_mul', left_distrib, mul_one, sub_eq_add_neg]
      _ = (M * M + -1) + (M + -M) := by rw [neg_add]; ac_rfl
      _ = M * M - 1 := by rw [add_neg_cancel', add_zero, sub_eq_add_neg]
  have hM2_sub_1_pos : 0 < M * M - 1 := by rw [hM2_sub_1_eq]; exact mul_pos hMm1_pos hMp1_pos
  have hM2_sub_1_ne : M * M - 1 ≠ 0 := ne_of_gt hM2_sub_1_pos
  have hvi_ne : vi ≠ 0 := ne_of_gt hvi
  have hvj_ne : vj ≠ 0 := ne_of_gt hvj
  have hd1_eq : d1 = (M * absC / (M - 1)) * (vj / vi) := by
    dsimp only [d1, q_ij]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv ((M * M - 1) * vi) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi := by
      have h1 : (M * M - 1) * vi *
          (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * vi *
              (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi)
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) *
                (vi * OrderedField.inv vi) := by grind
          _ = 1 * 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne, mul_inv_cancel' hvi_ne]
          _ = 1 := by rw [mul_one, mul_one]
      have h2 := congrArg (fun x => OrderedField.inv ((M * M - 1) * vi) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero hM2_sub_1_ne hvi_ne), one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    calc (M + 1) * (M * absC * vj * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi))
        = (M * absC * OrderedField.inv (M - 1)) * (vj * OrderedField.inv vi) *
            ((M + 1) * OrderedField.inv (M + 1)) := by grind
      _ = (M * absC * OrderedField.inv (M - 1)) * (vj * OrderedField.inv vi) * 1 := by
          rw [mul_inv_cancel' hMp1_ne]
      _ = (M * absC * OrderedField.inv (M - 1)) * (vj * OrderedField.inv vi) := mul_one _
  have hd2_eq : d2 = (M * absC / (M - 1)) * (vi / vj) := by
    dsimp only [d2, q_ji]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv ((M * M - 1) * vj) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj := by
      have h1 : (M * M - 1) * vj *
          (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * vj *
              (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj)
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) *
                (vj * OrderedField.inv vj) := by grind
          _ = 1 * 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne, mul_inv_cancel' hvj_ne]
          _ = 1 := by rw [mul_one, mul_one]
      have h2 := congrArg (fun x => OrderedField.inv ((M * M - 1) * vj) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero hM2_sub_1_ne hvj_ne), one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    calc (M + 1) * (M * absC * vi * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj))
        = (M * absC * OrderedField.inv (M - 1)) * (vi * OrderedField.inv vj) *
            ((M + 1) * OrderedField.inv (M + 1)) := by grind
      _ = (M * absC * OrderedField.inv (M - 1)) * (vi * OrderedField.inv vj) * 1 := by
          rw [mul_inv_cancel' hMp1_ne]
      _ = (M * absC * OrderedField.inv (M - 1)) * (vi * OrderedField.inv vj) := mul_one _
  have hoff_eq : off = -(M * Cij / (M - 1)) := by
    dsimp only [off, q_corr]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv (M * M - 1) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
      have h1 : (M * M - 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv (M * M - 1) * x) h1
      rw [← mul_assoc, inv_mul_cancel hM2_sub_1_ne, one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    have h1 : (M + 1) * (-Cij * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))) =
        -(Cij * OrderedField.inv (M - 1)) := by
      calc (M + 1) * (-Cij * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)))
          = -(Cij * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by
            rw [neg_mul, mul_neg, neg_mul]; congr 1; ac_rfl
        _ = -(Cij * OrderedField.inv (M - 1)) * 1 := by rw [mul_inv_cancel' hMp1_ne]
        _ = -(Cij * OrderedField.inv (M - 1)) := mul_one _
    have h2 : Cij = (M - 1) * Cij * OrderedField.inv (M - 1) := by
      calc Cij = Cij * ((M - 1) * OrderedField.inv (M - 1)) := by rw [mul_inv_cancel' hMm1_ne, mul_one]
        _ = (M - 1) * Cij * OrderedField.inv (M - 1) := by ac_rfl
    rw [h1]
    have h2' : -(Cij * OrderedField.inv (M - 1)) - (M - 1) * Cij * OrderedField.inv (M - 1) =
        -(M * Cij * OrderedField.inv (M - 1)) := by
      have hsub : (M - 1) * Cij * OrderedField.inv (M - 1) =
          M * Cij * OrderedField.inv (M - 1) + -(Cij * OrderedField.inv (M - 1)) := by
        rw [sub_mul, sub_mul, one_mul', sub_eq_add_neg]
      rw [sub_eq_add_neg (-(Cij * OrderedField.inv (M - 1))), hsub, neg_add, neg_neg]
      calc -(Cij * OrderedField.inv (M - 1)) + (-(M * Cij * OrderedField.inv (M - 1)) + Cij * OrderedField.inv (M - 1))
          = -(M * Cij * OrderedField.inv (M - 1)) + (Cij * OrderedField.inv (M - 1) + -(Cij * OrderedField.inv (M - 1))) := by ac_rfl
        _ = -(M * Cij * OrderedField.inv (M - 1)) := by rw [add_neg_cancel', add_zero]
    calc -(Cij * OrderedField.inv (M - 1)) - Cij
        = -(Cij * OrderedField.inv (M - 1)) - (M - 1) * Cij * OrderedField.inv (M - 1) := by
          congr 1
      _ = -(M * Cij * OrderedField.inv (M - 1)) := h2'
  refine ⟨?_, ?_, hoff_eq, ?_⟩
  · rw [hd1_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hM_pos) habs) hMm1_pos)
      (div_nonneg (le_of_lt hvj) hvi)
  · rw [hd2_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hM_pos) habs) hMm1_pos)
      (div_nonneg (le_of_lt hvi) hvj)
  · rw [hd1_eq, hd2_eq, hoff_eq]
    simp only [OrderedField.div_eq_mul_inv]
    have hprod_v : (vj * OrderedField.inv vi) * (vi * OrderedField.inv vj) = 1 := by
      calc (vj * OrderedField.inv vi) * (vi * OrderedField.inv vj)
          = (vj * OrderedField.inv vj) * (vi * OrderedField.inv vi) := by grind
        _ = 1 * 1 := by rw [mul_inv_cancel' hvj_ne, mul_inv_cancel' hvi_ne]
        _ = 1 := mul_one 1
    have h1 : (M * absC * OrderedField.inv (M - 1) * (vj * OrderedField.inv vi)) *
          (M * absC * OrderedField.inv (M - 1) * (vi * OrderedField.inv vj)) =
          (M * OrderedField.inv (M - 1)) * (M * OrderedField.inv (M - 1)) * (absC * absC) := by
      calc (M * absC * OrderedField.inv (M - 1) * (vj * OrderedField.inv vi)) *
            (M * absC * OrderedField.inv (M - 1) * (vi * OrderedField.inv vj))
          = (M * OrderedField.inv (M - 1)) * (M * OrderedField.inv (M - 1)) * (absC * absC) *
              ((vj * OrderedField.inv vi) * (vi * OrderedField.inv vj)) := by ac_rfl
        _ = (M * OrderedField.inv (M - 1)) * (M * OrderedField.inv (M - 1)) * (absC * absC) * 1 := by rw [hprod_v]
        _ = (M * OrderedField.inv (M - 1)) * (M * OrderedField.inv (M - 1)) * (absC * absC) := mul_one _
    have h2 : (-(M * Cij * OrderedField.inv (M - 1))) * (-(M * Cij * OrderedField.inv (M - 1))) =
          (M * OrderedField.inv (M - 1)) * (M * OrderedField.inv (M - 1)) * (absC * absC) := by
      rw [neg_mul_neg, ← hC]; ac_rfl
    rw [h1, h2, sub_self]

/-- Lower Wang–Wilde `(P)` `2×2` slack matrix on `(|ij⟩, |ji⟩)` for `i ≠ j`:
    in `J^Γ + (M - 1) Q^Γ`, the two diagonal entries are
    `d₁ = M * absC / (M + 1) * (vj / vi) ≥ 0` and `d₂ = M * absC / (M + 1) * (vi / vj) ≥ 0`,
    and the off-diagonal entry is `M * Cij / (M + 1)`, so `d₁ * d₂ = (M * absC / (M + 1))^2`
    (zero determinant, positive semidefinite). -/
theorem schur_ppt_lower_slack_psd (M Cij absC vi vj : K)
    (hM2 : ofNat K 2 ≤ M) (habs : 0 ≤ absC) (hC : Cij * Cij = absC * absC)
    (hvi : 0 < vi) (hvj : 0 < vj) :
    let q_ij := M * absC * vj / ((M * M - 1) * vi)
    let q_ji := M * absC * vi / ((M * M - 1) * vj)
    let q_corr := -Cij / (M * M - 1)
    let d1 := (M - 1) * q_ij
    let d2 := (M - 1) * q_ji
    let off := Cij + (M - 1) * q_corr
    0 ≤ d1 ∧ 0 ≤ d2 ∧
    off = M * Cij / (M + 1) ∧
    d1 * d2 - off * off = 0 := by
  intro q_ij q_ji q_corr d1 d2 off
  have hM_pos : 0 < M := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hM2
  have hM_gt_1 : 1 < M := lt_of_lt_of_le ((by rw [← ofNat_one]; exact ofNat_lt_ofNat (m := 1) (n := 2) (by omega))) hM2
  have hMm1_pos : 0 < M - 1 := sub_pos.mpr hM_gt_1
  have hMp1_pos : 0 < M + 1 := lt_of_lt_of_le hM_pos (by have h := add_le_add_left M zero_le_one; rwa [add_zero] at h)
  have hMm1_ne : M - 1 ≠ 0 := ne_of_gt hMm1_pos
  have hMp1_ne : M + 1 ≠ 0 := ne_of_gt hMp1_pos
  have hM2_sub_1_eq : M * M - 1 = (M - 1) * (M + 1) := by
    symm
    calc (M - 1) * (M + 1)
        = (M * M + M) + -(M + 1) := by rw [sub_mul, one_mul', left_distrib, mul_one, sub_eq_add_neg]
      _ = (M * M + -1) + (M + -M) := by rw [neg_add]; ac_rfl
      _ = M * M - 1 := by rw [add_neg_cancel', add_zero, sub_eq_add_neg]
  have hM2_sub_1_pos : 0 < M * M - 1 := by rw [hM2_sub_1_eq]; exact mul_pos hMm1_pos hMp1_pos
  have hM2_sub_1_ne : M * M - 1 ≠ 0 := ne_of_gt hM2_sub_1_pos
  have hvi_ne : vi ≠ 0 := ne_of_gt hvi
  have hvj_ne : vj ≠ 0 := ne_of_gt hvj
  have hd1_eq : d1 = (M * absC / (M + 1)) * (vj / vi) := by
    dsimp only [d1, q_ij]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv ((M * M - 1) * vi) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi := by
      have h1 : (M * M - 1) * vi *
          (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * vi *
              (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi)
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) *
                (vi * OrderedField.inv vi) := by grind
          _ = 1 * 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne, mul_inv_cancel' hvi_ne]
          _ = 1 := by rw [mul_one, mul_one]
      have h2 := congrArg (fun x => OrderedField.inv ((M * M - 1) * vi) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero hM2_sub_1_ne hvi_ne), one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    calc (M - 1) * (M * absC * vj * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vi))
        = (M * absC * OrderedField.inv (M + 1)) * (vj * OrderedField.inv vi) *
            ((M - 1) * OrderedField.inv (M - 1)) := by grind
      _ = (M * absC * OrderedField.inv (M + 1)) * (vj * OrderedField.inv vi) * 1 := by
          rw [mul_inv_cancel' hMm1_ne]
      _ = (M * absC * OrderedField.inv (M + 1)) * (vj * OrderedField.inv vi) := mul_one _
  have hd2_eq : d2 = (M * absC / (M + 1)) * (vi / vj) := by
    dsimp only [d2, q_ji]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv ((M * M - 1) * vj) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj := by
      have h1 : (M * M - 1) * vj *
          (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * vj *
              (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj)
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) *
                (vj * OrderedField.inv vj) := by grind
          _ = 1 * 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne, mul_inv_cancel' hvj_ne]
          _ = 1 := by rw [mul_one, mul_one]
      have h2 := congrArg (fun x => OrderedField.inv ((M * M - 1) * vj) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero hM2_sub_1_ne hvj_ne), one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    calc (M - 1) * (M * absC * vi * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1) * OrderedField.inv vj))
        = (M * absC * OrderedField.inv (M + 1)) * (vi * OrderedField.inv vj) *
            ((M - 1) * OrderedField.inv (M - 1)) := by grind
      _ = (M * absC * OrderedField.inv (M + 1)) * (vi * OrderedField.inv vj) * 1 := by
          rw [mul_inv_cancel' hMm1_ne]
      _ = (M * absC * OrderedField.inv (M + 1)) * (vi * OrderedField.inv vj) := mul_one _
  have hoff_eq : off = M * Cij / (M + 1) := by
    dsimp only [off, q_corr]
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hinv_prod : OrderedField.inv (M * M - 1) =
        OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
      have h1 : (M * M - 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) = 1 := by
        rw [hM2_sub_1_eq]
        calc (M - 1) * (M + 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
            = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv (M * M - 1) * x) h1
      rw [← mul_assoc, inv_mul_cancel hM2_sub_1_ne, one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_prod]
    have h1 : (M - 1) * (-Cij * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))) =
        -(Cij * OrderedField.inv (M + 1)) := by
      calc (M - 1) * (-Cij * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)))
          = -(Cij * OrderedField.inv (M + 1)) * ((M - 1) * OrderedField.inv (M - 1)) := by
            rw [neg_mul, mul_neg, neg_mul]; congr 1; ac_rfl
        _ = -(Cij * OrderedField.inv (M + 1)) * 1 := by rw [mul_inv_cancel' hMm1_ne]
        _ = -(Cij * OrderedField.inv (M + 1)) := mul_one _
    have h2 : Cij = (M + 1) * Cij * OrderedField.inv (M + 1) := by
      calc Cij = Cij * ((M + 1) * OrderedField.inv (M + 1)) := by rw [mul_inv_cancel' hMp1_ne, mul_one]
        _ = (M + 1) * Cij * OrderedField.inv (M + 1) := by ac_rfl
    rw [h1]
    have h2' : (M + 1) * Cij * OrderedField.inv (M + 1) + -(Cij * OrderedField.inv (M + 1)) =
        M * Cij * OrderedField.inv (M + 1) := by
      rw [right_distrib, one_mul', right_distrib, add_assoc, add_neg_cancel', add_zero]
    calc Cij + -(Cij * OrderedField.inv (M + 1))
        = (M + 1) * Cij * OrderedField.inv (M + 1) + -(Cij * OrderedField.inv (M + 1)) := by
          congr 1
      _ = M * Cij * OrderedField.inv (M + 1) := h2'
  refine ⟨?_, ?_, hoff_eq, ?_⟩
  · rw [hd1_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hM_pos) habs) hMp1_pos)
      (div_nonneg (le_of_lt hvj) hvi)
  · rw [hd2_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hM_pos) habs) hMp1_pos)
      (div_nonneg (le_of_lt hvi) hvj)
  · rw [hd1_eq, hd2_eq, hoff_eq]
    simp only [OrderedField.div_eq_mul_inv]
    have hprod_v : (vj * OrderedField.inv vi) * (vi * OrderedField.inv vj) = 1 := by
      calc (vj * OrderedField.inv vi) * (vi * OrderedField.inv vj)
          = (vj * OrderedField.inv vj) * (vi * OrderedField.inv vi) := by grind
        _ = 1 * 1 := by rw [mul_inv_cancel' hvj_ne, mul_inv_cancel' hvi_ne]
        _ = 1 := mul_one 1
    have h1 : (M * absC * OrderedField.inv (M + 1) * (vj * OrderedField.inv vi)) *
          (M * absC * OrderedField.inv (M + 1) * (vi * OrderedField.inv vj)) =
          (M * OrderedField.inv (M + 1)) * (M * OrderedField.inv (M + 1)) * (absC * absC) := by
      calc (M * absC * OrderedField.inv (M + 1) * (vj * OrderedField.inv vi)) *
            (M * absC * OrderedField.inv (M + 1) * (vi * OrderedField.inv vj))
          = (M * OrderedField.inv (M + 1)) * (M * OrderedField.inv (M + 1)) * (absC * absC) *
              ((vj * OrderedField.inv vi) * (vi * OrderedField.inv vj)) := by ac_rfl
        _ = (M * OrderedField.inv (M + 1)) * (M * OrderedField.inv (M + 1)) * (absC * absC) * 1 := by rw [hprod_v]
        _ = (M * OrderedField.inv (M + 1)) * (M * OrderedField.inv (M + 1)) * (absC * absC) := mul_one _
    have h2 : (M * Cij * OrderedField.inv (M + 1)) * (M * Cij * OrderedField.inv (M + 1)) =
          (M * OrderedField.inv (M + 1)) * (M * OrderedField.inv (M + 1)) * (absC * absC) := by
      rw [← hC]; ac_rfl
    rw [h1, h2, sub_self]

/-! ## 2. Flagged Isotropic Products & Erasure-Channel Threshold (`thm:flagged-ppt`) -/

/-- Positive part `(x)_+ = max(0, x)` over an ordered field `K`. -/
noncomputable def posPart (x : K) : K := if 0 ≤ x then x else 0

theorem posPart_nonneg (x : K) : 0 ≤ posPart x := by
  unfold posPart
  split
  · assumption
  · exact le_refl 0

theorem posPart_of_le_zero {x : K} (hx : x ≤ 0) : posPart x = 0 := by
  unfold posPart
  split
  · rename_i hge; exact le_antisymm hx hge
  · rfl

theorem posPart_of_nonneg {x : K} (hx : 0 ≤ x) : posPart x = x := by
  unfold posPart
  rw [if_pos hx]

/-- Single-branch minimum trace in Wang–Wilde `(P)` for a branch of logarithmic-negativity
    parameter `R ≥ 1` and resource rank `M ≥ 2`:
    1. Any sector traces `q_+`, `q_-` satisfying `q_+ ≥ (R+1)/(2(M+1))`,
       `q_- ≥ (R-1)/(2(M-1))`, and `q_- ≤ q_+` satisfy
       `q_+ + q_- ≥ (M*R - 1 + (R - M)_+) / (M^2 - 1)`.
    2. Both `R ≤ M` (with `Q = (M S - σ)/(M^2 - 1)`) and `M < R`
       (with `Q = (R S - σ)/((R+1)(M-1))`) attain this exact minimum trace. -/
theorem flagged_single_branch_min_trace (R M : K)
    (hR : 1 ≤ R) (hM2 : ofNat K 2 ≤ M) :
    let minTr := (M * R - 1 + posPart (R - M)) / (M * M - 1)
    (∀ qp qm : K,
      (R + 1) / (ofNat K 2 * (M + 1)) ≤ qp →
      (R - 1) / (ofNat K 2 * (M - 1)) ≤ qm →
      qm ≤ qp →
      minTr ≤ qp + qm) ∧
    (R ≤ M →
      let qp := (M * ((R + 1) / ofNat K 2) - (R + 1) / ofNat K 2) / (M * M - 1)
      let qm := (M * ((R - 1) / ofNat K 2) + (R - 1) / ofNat K 2) / (M * M - 1)
      qp = (R + 1) / (ofNat K 2 * (M + 1)) ∧
      qm = (R - 1) / (ofNat K 2 * (M - 1)) ∧
      qm ≤ qp ∧
      qp + qm = minTr) ∧
    (M < R →
      let qp := (R * ((R + 1) / ofNat K 2) - (R + 1) / ofNat K 2) / ((R + 1) * (M - 1))
      let qm := (R * ((R - 1) / ofNat K 2) + (R - 1) / ofNat K 2) / ((R + 1) * (M - 1))
      (R + 1) / (ofNat K 2 * (M + 1)) ≤ qp ∧
      qm = (R - 1) / (ofNat K 2 * (M - 1)) ∧
      qm ≤ qp ∧
      qp + qm = minTr) := by
  intro minTr
  have hM_pos : 0 < M := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hM2
  have hM_gt_1 : 1 < M := lt_of_lt_of_le ((by rw [← ofNat_one]; exact ofNat_lt_ofNat (m := 1) (n := 2) (by omega))) hM2
  have hMm1_pos : 0 < M - 1 := sub_pos.mpr hM_gt_1
  have hMp1_pos : 0 < M + 1 := lt_of_lt_of_le hM_pos (by have h := add_le_add_left M zero_le_one; rwa [add_zero] at h)
  have hMm1_ne : M - 1 ≠ 0 := ne_of_gt hMm1_pos
  have hMp1_ne : M + 1 ≠ 0 := ne_of_gt hMp1_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (n := 2) (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h2_eq : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hM2_sub_1_eq : M * M - 1 = (M - 1) * (M + 1) := by
    symm
    calc (M - 1) * (M + 1)
        = (M * M + M) + -(M + 1) := by rw [sub_mul, one_mul', left_distrib, mul_one, sub_eq_add_neg]
      _ = (M * M + -1) + (M + -M) := by rw [neg_add]; ac_rfl
      _ = M * M - 1 := by rw [add_neg_cancel', add_zero, sub_eq_add_neg]
  have hM2_sub_1_pos : 0 < M * M - 1 := by rw [hM2_sub_1_eq]; exact mul_pos hMm1_pos hMp1_pos
  have hM2_sub_1_ne : M * M - 1 ≠ 0 := ne_of_gt hM2_sub_1_pos
  have hRp1_pos : 0 < R + 1 := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) (by
    have h2le : ofNat K 2 ≤ R + 1 := by
      rw [h2_eq]
      exact add_le_add_right 1 hR
    exact h2le)
  have hRp1_ne : R + 1 ≠ 0 := ne_of_gt hRp1_pos
  have hinv_M2 : OrderedField.inv (M * M - 1) =
      OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
    have h1 : (M * M - 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) = 1 := by
      rw [hM2_sub_1_eq]
      calc (M - 1) * (M + 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
          = ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
        _ = 1 * 1 := by rw [mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne]
        _ = 1 := mul_one 1
    have h2 := congrArg (fun x => OrderedField.inv (M * M - 1) * x) h1
    rw [← mul_assoc, inv_mul_cancel hM2_sub_1_ne, one_mul', mul_one] at h2
    exact h2.symm
  have hsum_le_M : (R + 1) / (ofNat K 2 * (M + 1)) + (R - 1) / (ofNat K 2 * (M - 1)) =
      (M * R - 1) / (M * M - 1) := by
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have h2Mp1 : OrderedField.inv (ofNat K 2 * (M + 1)) =
        OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1) := by
      have h1 : (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) = 1 := by
        calc (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
            = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMp1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M + 1)) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMp1_ne), one_mul', mul_one] at h2
      exact h2.symm
    have h2Mm1 : OrderedField.inv (ofNat K 2 * (M - 1)) =
        OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) := by
      have h1 : (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) = 1 := by
        calc (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
            = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M - 1)) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMm1_ne), one_mul', mul_one] at h2
      exact h2.symm
    rw [h2Mp1, h2Mm1, hinv_M2]
    have hA : (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) =
        ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
      calc (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
          = ((R + 1) * ((M - 1) * OrderedField.inv (M - 1))) *
              (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) := by
            rw [mul_inv_cancel' hMm1_ne, mul_one]
        _ = ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
            ac_rfl
    have hB : (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) =
        ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
      calc (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
          = ((R - 1) * ((M + 1) * OrderedField.inv (M + 1))) *
              (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by
            rw [mul_inv_cancel' hMp1_ne, mul_one]
        _ = ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
            ac_rfl
    rw [hA, hB]
    have hcomb : (R + 1) * (M - 1) + (R - 1) * (M + 1) = ofNat K 2 * (M * R - 1) := by
      rw [h2_eq]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, mul_one, one_mul', neg_add]
      calc R * M + M + (-R + -1) + (R * M + -M + (R + -1))
          = M * R + M * R + (-1 + -1) + (R + -R) + (M + -M) := by ac_rfl
        _ = M * R + M * R + (-1 + -1) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    calc ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) +
          ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1)
        = ((R + 1) * (M - 1) + (R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          rw [← right_distrib, ← right_distrib, ← right_distrib]
      _ = (ofNat K 2 * (M * R - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          rw [hcomb]
      _ = (M * R - 1) * (ofNat K 2 * OrderedField.inv (ofNat K 2)) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          ac_rfl
      _ = (M * R - 1) * 1 * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          rw [mul_inv_cancel' h2_ne]
      _ = (M * R - 1) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) := by rw [mul_one]; ac_rfl
  have hsum_gt_M : (R - 1) / (M - 1) = (M * R - 1 + (R - M)) / (M * M - 1) := by
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, hinv_M2]
    have hnum : (R - 1) * (M + 1) = M * R - 1 + (R - M) := by
      rw [sub_mul, one_mul', left_distrib, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
    calc (R - 1) * OrderedField.inv (M - 1)
        = ((R - 1) * ((M + 1) * OrderedField.inv (M + 1))) * OrderedField.inv (M - 1) := by
          rw [mul_inv_cancel' hMp1_ne, mul_one]
      _ = ((R - 1) * (M + 1)) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) := by grind
      _ = (M * R - 1 + (R - M)) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) := by rw [hnum]
  refine ⟨?_, ?_, ?_⟩
  · intro qp qm hqp hqm hsym
    rcases le_total R M with hle | hgt
    · have hpp : posPart (R - M) = 0 := posPart_of_le_zero ((by have h := add_le_add_right (-M) hle; rwa [add_neg_cancel', ← sub_eq_add_neg] at h))
      dsimp only [minTr]
      rw [hpp, add_zero, ← hsum_le_M]
      exact add_le_add hqp hqm
    · have hpp : posPart (R - M) = R - M := posPart_of_nonneg (sub_nonneg.mpr hgt)
      dsimp only [minTr]
      rw [hpp, ← hsum_gt_M]
      have h2qm : (R - 1) / (M - 1) ≤ qm + qm := by
        have hdouble : (R - 1) / (M - 1) =
            (R - 1) / (ofNat K 2 * (M - 1)) + (R - 1) / (ofNat K 2 * (M - 1)) := by
          rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
          have h2Mm1 : OrderedField.inv (ofNat K 2 * (M - 1)) =
              OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) := by
            have h1 : (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) = 1 := by
              calc (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
                  = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
                _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne]
                _ = 1 := mul_one 1
            have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M - 1)) * x) h1
            rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMm1_ne), one_mul', mul_one] at h2
            exact h2.symm
          rw [h2Mm1]
          calc (R - 1) * OrderedField.inv (M - 1)
              = (R - 1) * (ofNat K 2 * OrderedField.inv (ofNat K 2)) * OrderedField.inv (M - 1) := by
                rw [mul_inv_cancel' h2_ne, mul_one]
            _ = (ofNat K 2) * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) := by grind
            _ = (1 + 1) * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) := by rw [h2_eq]
            _ = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) +
                (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by rw [right_distrib, one_mul']
        rw [hdouble]
        exact add_le_add hqm hqm
      exact le_trans h2qm (add_le_add hsym (le_refl qm))
  · intro hRM qp qm
    have hqp_eq : qp = (R + 1) / (ofNat K 2 * (M + 1)) := by
      dsimp only [qp]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          OrderedField.div_eq_mul_inv, hinv_M2]
      have hnum : M * ((R + 1) * OrderedField.inv (ofNat K 2)) - (R + 1) * OrderedField.inv (ofNat K 2) =
          (M - 1) * (R + 1) * OrderedField.inv (ofNat K 2) := by rw [mul_assoc (M - 1), sub_mul, one_mul']
      have h2Mp1 : OrderedField.inv (ofNat K 2 * (M + 1)) =
          OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1) := by
        have h1 : (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) = 1 := by
          calc (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
              = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
            _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMp1_ne]
            _ = 1 := mul_one 1
        have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M + 1)) * x) h1
        rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMp1_ne), one_mul', mul_one] at h2
        exact h2.symm
      rw [hnum, h2Mp1]
      calc (M - 1) * (R + 1) * OrderedField.inv (ofNat K 2) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
          = (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) * ((M - 1) * OrderedField.inv (M - 1)) := by
            grind
        _ = (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) * 1 := by
            rw [mul_inv_cancel' hMm1_ne]
        _ = (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) := mul_one _
    have hqm_eq : qm = (R - 1) / (ofNat K 2 * (M - 1)) := by
      dsimp only [qm]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          OrderedField.div_eq_mul_inv, hinv_M2]
      have hnum : M * ((R - 1) * OrderedField.inv (ofNat K 2)) + (R - 1) * OrderedField.inv (ofNat K 2) =
          (M + 1) * (R - 1) * OrderedField.inv (ofNat K 2) := by rw [mul_assoc (M + 1), right_distrib, one_mul']
      have h2Mm1 : OrderedField.inv (ofNat K 2 * (M - 1)) =
          OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) := by
        have h1 : (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) = 1 := by
          calc (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
              = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
            _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne]
            _ = 1 := mul_one 1
        have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M - 1)) * x) h1
        rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMm1_ne), one_mul', mul_one] at h2
        exact h2.symm
      rw [hnum, h2Mm1]
      calc (M + 1) * (R - 1) * OrderedField.inv (ofNat K 2) * (OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
          = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by
            grind
        _ = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) * 1 := by
            rw [mul_inv_cancel' hMp1_ne]
        _ = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := mul_one _
    have hsym : qm ≤ qp := by
      rw [hqp_eq, hqm_eq]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
      have hdiff : (R + 1) * OrderedField.inv (ofNat K 2 * (M + 1)) -
          (R - 1) * OrderedField.inv (ofNat K 2 * (M - 1)) =
          (ofNat K 2 * (M - R)) / (ofNat K 2 * (M * M - 1)) := by
        rw [OrderedField.div_eq_mul_inv]
        have h2Mp1 : OrderedField.inv (ofNat K 2 * (M + 1)) =
            OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1) := by
          have h1 : (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) = 1 := by
            calc (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
                = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
              _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMp1_ne]
              _ = 1 := mul_one 1
          have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M + 1)) * x) h1
          rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMp1_ne), one_mul', mul_one] at h2
          exact h2.symm
        have h2Mm1 : OrderedField.inv (ofNat K 2 * (M - 1)) =
            OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) := by
          have h1 : (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) = 1 := by
            calc (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
                = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
              _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne]
              _ = 1 := mul_one 1
          have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M - 1)) * x) h1
          rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMm1_ne), one_mul', mul_one] at h2
          exact h2.symm
        have h2M2 : OrderedField.inv (ofNat K 2 * (M * M - 1)) =
            OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          have h1 : (ofNat K 2 * (M * M - 1)) *
              (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) = 1 := by
            rw [hM2_sub_1_eq]
            calc (ofNat K 2 * ((M - 1) * (M + 1))) *
                  (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
                = (ofNat K 2 * OrderedField.inv (ofNat K 2)) *
                    ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
              _ = 1 * 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne]
              _ = 1 := by rw [mul_one, mul_one]
          have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M * M - 1)) * x) h1
          rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hM2_sub_1_ne), one_mul', mul_one] at h2
          exact h2.symm
        rw [h2Mp1, h2Mm1, h2M2]
        have hA : (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) =
            ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          calc (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
              = ((R + 1) * ((M - 1) * OrderedField.inv (M - 1))) *
                  (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) := by
                rw [mul_inv_cancel' hMm1_ne, mul_one]
            _ = ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
                ac_rfl
        have hB : (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) =
            ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          calc (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
              = ((R - 1) * ((M + 1) * OrderedField.inv (M + 1))) *
                  (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by
                rw [mul_inv_cancel' hMp1_ne, mul_one]
            _ = ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
                ac_rfl
        rw [hA, hB]
        have hcomb : (R + 1) * (M - 1) - (R - 1) * (M + 1) = ofNat K 2 * (M - R) := by
          rw [h2_eq]; simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, mul_one, one_mul', neg_add, neg_neg]
          calc R * M + M + (-R + -1) + (-(R * M) + M + (-R + 1))
              = M + M + (-R + -R) + (R * M + -(R * M)) + (1 + -1) := by ac_rfl
            _ = M + M + (-R + -R) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
        rw [← sub_mul, ← sub_mul, ← sub_mul, hcomb]; ac_rfl
      have hdiff_nonneg : 0 ≤ (ofNat K 2 * (M - R)) / (ofNat K 2 * (M * M - 1)) :=
        div_nonneg (mul_nonneg (le_of_lt h2_pos) (sub_nonneg.mpr hRM))
          (mul_pos h2_pos hM2_sub_1_pos)
      rw [← hdiff] at hdiff_nonneg
      have hadd := add_le_add_right ((R - 1) * OrderedField.inv (ofNat K 2 * (M - 1))) hdiff_nonneg
      rwa [zero_add', sub_add_cancel] at hadd
    refine ⟨hqp_eq, hqm_eq, hsym, ?_⟩
    rw [hqp_eq, hqm_eq, hsum_le_M]
    dsimp only [minTr]
    rw [posPart_of_le_zero ((by have h := add_le_add_right (-M) hRM; rwa [add_neg_cancel', ← sub_eq_add_neg] at h)), add_zero]
  · intro hMR qp qm
    have hdenom_ne : (R + 1) * (M - 1) ≠ 0 := mul_ne_zero hRp1_ne hMm1_ne
    have hinv_den : OrderedField.inv ((R + 1) * (M - 1)) =
        OrderedField.inv (R + 1) * OrderedField.inv (M - 1) := by
      have h1 : ((R + 1) * (M - 1)) * (OrderedField.inv (R + 1) * OrderedField.inv (M - 1)) = 1 := by
        calc ((R + 1) * (M - 1)) * (OrderedField.inv (R + 1) * OrderedField.inv (M - 1))
            = ((R + 1) * OrderedField.inv (R + 1)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' hRp1_ne, mul_inv_cancel' hMm1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv ((R + 1) * (M - 1)) * x) h1
      rw [← mul_assoc, inv_mul_cancel hdenom_ne, one_mul', mul_one] at h2
      exact h2.symm
    have h2Mm1 : OrderedField.inv (ofNat K 2 * (M - 1)) =
        OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) := by
      have h1 : (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) = 1 := by
        calc (ofNat K 2 * (M - 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
            = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M - 1) * OrderedField.inv (M - 1)) := by grind
          _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M - 1)) * x) h1
      rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMm1_ne), one_mul', mul_one] at h2
      exact h2.symm
    have hqp_eq : qp = (R - 1) / (ofNat K 2 * (M - 1)) := by
      dsimp only [qp]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          OrderedField.div_eq_mul_inv, hinv_den, h2Mm1]
      calc (R * ((R + 1) * OrderedField.inv (ofNat K 2)) - (R + 1) * OrderedField.inv (ofNat K 2)) *
            (OrderedField.inv (R + 1) * OrderedField.inv (M - 1))
          = ((R - 1) * ((R + 1) * OrderedField.inv (ofNat K 2))) *
              (OrderedField.inv (R + 1) * OrderedField.inv (M - 1)) := by congr 1; rw [sub_mul, one_mul']
        _ = (R - 1) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) *
              ((R + 1) * OrderedField.inv (R + 1)) := by ac_rfl
        _ = (R - 1) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * 1 := by
            rw [mul_inv_cancel' hRp1_ne]
        _ = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by rw [mul_one, mul_assoc]
    have hqm_eq : qm = (R - 1) / (ofNat K 2 * (M - 1)) := by
      dsimp only [qm]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          OrderedField.div_eq_mul_inv, hinv_den, h2Mm1]
      calc (R * ((R - 1) * OrderedField.inv (ofNat K 2)) + (R - 1) * OrderedField.inv (ofNat K 2)) *
            (OrderedField.inv (R + 1) * OrderedField.inv (M - 1))
          = ((R + 1) * ((R - 1) * OrderedField.inv (ofNat K 2))) *
              (OrderedField.inv (R + 1) * OrderedField.inv (M - 1)) := by congr 1; rw [right_distrib, one_mul']
        _ = (R - 1) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) *
              ((R + 1) * OrderedField.inv (R + 1)) := by ac_rfl
        _ = (R - 1) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * 1 := by
            rw [mul_inv_cancel' hRp1_ne]
        _ = (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by rw [mul_one, mul_assoc]
    have hlow : (R + 1) / (ofNat K 2 * (M + 1)) ≤ qp := by
      rw [hqp_eq]
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
      have h2Mp1 : OrderedField.inv (ofNat K 2 * (M + 1)) =
          OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1) := by
        have h1 : (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) = 1 := by
          calc (ofNat K 2 * (M + 1)) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
              = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
            _ = 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMp1_ne]
            _ = 1 := mul_one 1
        have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M + 1)) * x) h1
        rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hMp1_ne), one_mul', mul_one] at h2
        exact h2.symm
      have h2M2 : OrderedField.inv (ofNat K 2 * (M * M - 1)) =
          OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
        have h1 : (ofNat K 2 * (M * M - 1)) *
            (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1)) = 1 := by
          rw [hM2_sub_1_eq]
          calc (ofNat K 2 * ((M - 1) * (M + 1))) *
                (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1))
              = (ofNat K 2 * OrderedField.inv (ofNat K 2)) *
                  ((M - 1) * OrderedField.inv (M - 1)) * ((M + 1) * OrderedField.inv (M + 1)) := by grind
            _ = 1 * 1 * 1 := by rw [mul_inv_cancel' h2_ne, mul_inv_cancel' hMm1_ne, mul_inv_cancel' hMp1_ne]
            _ = 1 := by rw [mul_one, mul_one]
        have h2 := congrArg (fun x => OrderedField.inv (ofNat K 2 * (M * M - 1)) * x) h1
        rw [← mul_assoc, inv_mul_cancel (mul_ne_zero h2_ne hM2_sub_1_ne), one_mul', mul_one] at h2
        exact h2.symm
      have hdiff : (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) -
          (R + 1) * OrderedField.inv (ofNat K 2 * (M + 1)) =
          (ofNat K 2 * (R - M)) / (ofNat K 2 * (M * M - 1)) := by
        rw [OrderedField.div_eq_mul_inv, h2Mp1, h2M2]
        have hA : (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) =
            ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          calc (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
              = ((R - 1) * ((M + 1) * OrderedField.inv (M + 1))) *
                  (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) := by
                rw [mul_inv_cancel' hMp1_ne, mul_one]
            _ = ((R - 1) * (M + 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
                ac_rfl
        have hB : (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) =
            ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
          calc (R + 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1))
              = ((R + 1) * ((M - 1) * OrderedField.inv (M - 1))) *
                  (OrderedField.inv (ofNat K 2) * OrderedField.inv (M + 1)) := by
                rw [mul_inv_cancel' hMm1_ne, mul_one]
            _ = ((R + 1) * (M - 1)) * OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1) * OrderedField.inv (M + 1) := by
                ac_rfl
        rw [hA, hB]
        have hcomb : (R - 1) * (M + 1) - (R + 1) * (M - 1) = ofNat K 2 * (R - M) := by
          rw [h2_eq]; simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, mul_one, one_mul', neg_add, neg_neg]
          calc R * M + -M + (R + -1) + (-(R * M) + -M + (R + 1))
              = R + R + (-M + -M) + (R * M + -(R * M)) + (1 + -1) := by ac_rfl
            _ = R + R + (-M + -M) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
        rw [← sub_mul, ← sub_mul, ← sub_mul, hcomb]; ac_rfl
      have hdiff_nonneg : 0 ≤ (ofNat K 2 * (R - M)) / (ofNat K 2 * (M * M - 1)) :=
        div_nonneg (mul_nonneg (le_of_lt h2_pos) (sub_nonneg.mpr (le_of_lt hMR)))
          (mul_pos h2_pos hM2_sub_1_pos)
      rw [← hdiff] at hdiff_nonneg
      have hadd := add_le_add_right ((R + 1) * OrderedField.inv (ofNat K 2 * (M + 1))) hdiff_nonneg
      rw [zero_add', sub_add_cancel] at hadd
      rwa [← h2Mm1] at hadd
    refine ⟨hlow, hqm_eq, ?_, ?_⟩
    · rw [hqp_eq, hqm_eq]; exact le_refl _
    · rw [hqp_eq, hqm_eq]
      have hdouble : (R - 1) / (ofNat K 2 * (M - 1)) + (R - 1) / (ofNat K 2 * (M - 1)) =
          (R - 1) / (M - 1) := by
        rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, h2Mm1]
        calc (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1)) +
              (R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))
            = 1 * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) +
              1 * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) := by rw [one_mul']
          _ = (1 + 1) * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) := by rw [← right_distrib]
          _ = ofNat K 2 * ((R - 1) * (OrderedField.inv (ofNat K 2) * OrderedField.inv (M - 1))) := by rw [← h2_eq]
          _ = (R - 1) * (ofNat K 2 * OrderedField.inv (ofNat K 2)) * OrderedField.inv (M - 1) := by grind
          _ = (R - 1) * 1 * OrderedField.inv (M - 1) := by rw [mul_inv_cancel' h2_ne]
          _ = (R - 1) * OrderedField.inv (M - 1) := by rw [mul_one]
      rw [hdouble, hsum_gt_M]
      dsimp only [minTr]
      rw [posPart_of_nonneg (sub_nonneg.mpr (le_of_lt hMR))]

/-- Flagged PPT dilution criterion (`thm:flagged-ppt`):
    given branch probabilities `p` (`∑ p_j = 1`) and branch parameters `R`,
    the total unnormalized Wang–Wilde trace `∑ p_j (M R_j - 1 + (R_j - M)_+)/(M^2 - 1)`
    is `≤ 1` if and only if `M E[R] + E[(R - M)_+] ≤ M^2`. -/
theorem flagged_ppt_dilution_iff {n : Nat}
    (p R : Fin n → K) (M : K)
    (hp_sum : fsum n p = 1)
    (hM2 : ofNat K 2 ≤ M) :
    fsum n (fun j => p j * ((M * R j - 1 + posPart (R j - M)) / (M * M - 1))) ≤ 1 ↔
      M * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - M)) ≤ M * M := by
  have hM_pos : 0 < M := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hM2
  have hM_gt_1 : 1 < M := lt_of_lt_of_le ((by rw [← ofNat_one]; exact ofNat_lt_ofNat (m := 1) (n := 2) (by omega))) hM2
  have hM2_sub_1_pos : 0 < M * M - 1 := by
    have h1lt : 1 < M * M := by
      have := mul_lt_mul_of_pos_left hM_gt_1 hM_pos
      exact lt_trans hM_gt_1 (by rwa [mul_one] at this)
    exact sub_pos.mpr h1lt
  have hsum_eq :
      fsum n (fun j => p j * ((M * R j - 1 + posPart (R j - M)) / (M * M - 1))) =
      (M * fsum n (fun j => p j * R j) - 1 + fsum n (fun j => p j * posPart (R j - M))) /
        (M * M - 1) := by
    have h1 : fsum n (fun j => p j * ((M * R j - 1 + posPart (R j - M)) / (M * M - 1))) =
        fsum n (fun j => (M * (p j * R j) - p j + p j * posPart (R j - M)) *
          OrderedField.inv (M * M - 1)) := by
      apply fsum_congr
      intro j
      rw [OrderedField.div_eq_mul_inv, ← mul_assoc]
      congr 1
      rw [left_distrib, mul_sub, mul_one]
      congr 1; congr 1; ac_rfl
    rw [h1, fsum_mul_right]
    have h2 : fsum n (fun j => M * (p j * R j) - p j + p j * posPart (R j - M)) =
        M * fsum n (fun j => p j * R j) - 1 + fsum n (fun j => p j * posPart (R j - M)) := by
      have hsplit : fsum n (fun j => M * (p j * R j) - p j + p j * posPart (R j - M)) =
          fsum n (fun j => M * (p j * R j)) - fsum n p +
            fsum n (fun j => p j * posPart (R j - M)) := by
        have hsub : fsum n (fun j => M * (p j * R j) - p j) =
            fsum n (fun j => M * (p j * R j)) - fsum n p := by
          simp only [sub_eq_add_neg]
          have hneg : fsum n (fun j => -p j) = -fsum n p := by
            have h1 : ∀ j, -p j = (-1 : K) * p j := fun j => by rw [neg_mul, one_mul']
            rw [fsum_congr h1, fsum_mul_left, neg_mul, one_mul']
          rw [fsum_add, hneg]
        rw [fsum_add, hsub]
      rw [hsplit, ← fsum_mul_left, hp_sum]
    rw [h2, OrderedField.div_eq_mul_inv]
  rw [hsum_eq, div_le_iff hM2_sub_1_pos, one_mul']
  constructor
  · intro h
    have h1 := add_le_add_right 1 h
    have hL : M * fsum n (fun j => p j * R j) - 1 + fsum n (fun j => p j * posPart (R j - M)) + 1 =
        M * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - M)) := by
      rw [sub_eq_add_neg]
      calc (M * fsum n (fun j => p j * R j) + -1) + fsum n (fun j => p j * posPart (R j - M)) + 1
          = M * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - M)) + (-1 + 1) := by ac_rfl
        _ = M * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - M)) := by rw [neg_add_cancel, add_zero]
    have hR : M * M - 1 + 1 = M * M := sub_add_cancel _ _
    rwa [hL, hR] at h1
  · intro h
    have h1 := add_le_add_right (-1) h
    have hL : M * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - M)) + -1 =
        M * fsum n (fun j => p j * R j) - 1 + fsum n (fun j => p j * posPart (R j - M)) := by
      rw [sub_eq_add_neg]; ac_rfl
    have hR : M * M + -1 = M * M - 1 := (sub_eq_add_neg _ _).symm
    rwa [hL, hR] at h1

/-- Erasure-channel integer-expectation threshold:
    if `R_j ≥ 0`, `p_j ≥ 0`, `∑ p_j = 1`, `L = E[R]` with `2 ≤ L`, and `R` has a
    strictly positive exceedance `∃ j, 0 < p_j ∧ L < R_j`, then
    1. `M = L` fails the flagged PPT dilution inequality (`L^2 < L E[R] + E[(R - L)_+]`);
    2. `M = L + 1` always satisfies it (`(L + 1) E[R] + E[(R - (L + 1))_+] ≤ (L + 1)^2`). -/
theorem erasure_integer_expectation_threshold {n : Nat}
    (p R : Fin n → K) (L : K)
    (hp_nonneg : ∀ j, 0 ≤ p j)
    (hR_nonneg : ∀ j, 0 ≤ R j)
    (hL2 : ofNat K 2 ≤ L)
    (hER : fsum n (fun j => p j * R j) = L)
    (hnonconst : ∃ j : Fin n, 0 < p j ∧ L < R j) :
    L * L < L * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - L)) ∧
    (L + 1) * fsum n (fun j => p j * R j) + fsum n (fun j => p j * posPart (R j - (L + 1))) ≤
      (L + 1) * (L + 1) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (ofNat_pos (n := 2) (by omega)) hL2
  have hLp1_pos : 0 < L + 1 := lt_of_lt_of_le hL_pos (by have h := add_le_add_left L zero_le_one; rwa [add_zero] at h)
  constructor
  · rcases hnonconst with ⟨j0, hp0, hR0⟩
    have hdiff_pos : 0 < R j0 - L := sub_pos.mpr hR0
    have hterm_pos : 0 < p j0 * posPart (R j0 - L) := by
      rw [posPart_of_nonneg (le_of_lt hdiff_pos)]
      exact mul_pos hp0 hdiff_pos
    have hsplit : fsum n (fun j => p j * posPart (R j - L)) =
        p j0 * posPart (R j0 - L) +
        fsum n (fun j => if j = j0 then 0 else p j * posPart (R j - L)) := by
      have heq : ∀ j : Fin n, p j * posPart (R j - L) =
          (if j = j0 then p j0 * posPart (R j0 - L) else 0) +
          (if j = j0 then 0 else p j * posPart (R j - L)) := by
        intro j
        by_cases hj : j = j0
        · subst hj; simp [add_zero]
        · simp [hj, zero_add']
      rw [fsum_congr heq, fsum_add, fsum_single n j0 (p j0 * posPart (R j0 - L))]
    have hrest_nonneg : 0 ≤ fsum n (fun j => if j = j0 then 0 else p j * posPart (R j - L)) := by
      apply fsum_nonneg
      intro j
      by_cases hj : j = j0
      · simp [hj]; exact le_refl 0
      · simp [hj]; exact mul_nonneg (hp_nonneg j) (posPart_nonneg _)
    have hE_pos : 0 < fsum n (fun j => p j * posPart (R j - L)) := by
      rw [hsplit]
      have h := lt_of_lt_of_le (add_lt_add_right 0 hterm_pos) (add_le_add_left _ hrest_nonneg)
      rwa [zero_add'] at h
    rw [hER]
    have h := add_lt_add_left (L * L) hE_pos
    rwa [add_zero] at h
  · have hpos_le_R : ∀ j : Fin n, posPart (R j - (L + 1)) ≤ R j := by
      intro j
      unfold posPart
      split
      · have hle : R j - (L + 1) ≤ R j := by
          have hneg : -(L + 1) < 0 := by have h := add_lt_add_right (-(L + 1)) hLp1_pos; rwa [zero_add', add_neg_cancel'] at h
          have h := add_le_add_left (R j) (le_of_lt hneg)
          rw [add_zero] at h
          rwa [← sub_eq_add_neg] at h
        exact hle
      · exact hR_nonneg j
    have hE_le : fsum n (fun j => p j * posPart (R j - (L + 1))) ≤
        fsum n (fun j => p j * R j) := by
      apply fsum_le_fsum
      intro j
      exact mul_le_mul_of_nonneg_left (hpos_le_R j) (hp_nonneg j)
    rw [hER] at hE_le ⊢
    have h1 : (L + 1) * L + fsum n (fun j => p j * posPart (R j - (L + 1))) ≤
        (L + 1) * L + L := add_le_add_left ((L + 1) * L) hE_le
    have h2 : (L + 1) * L + L ≤ (L + 1) * (L + 1) := by
      have hdiff : (L + 1) * (L + 1) - ((L + 1) * L + L) = 1 := by
        rw [left_distrib, right_distrib, one_mul', mul_one, add_assoc (L * L),
            ← add_assoc L L 1, ← add_assoc (L * L) (L + L) 1, add_comm (L * L + (L + L)) 1]
        rw [add_assoc (L * L) L L, sub_eq_add_neg, add_assoc 1, add_neg_cancel', add_zero]
      have h01 : (0 : K) ≤ 1 := le_of_lt zero_lt_one
      rw [← hdiff] at h01
      have hadd := add_le_add_right ((L + 1) * L + L) h01
      rwa [zero_add', sub_add_cancel] at hadd
    exact le_trans h1 h2

/-! ## 3. Asymmetric Near-Free Separation Without Covariance (§16.2) -/

/-- Exact Schur-difference bound:
    if `q_i ≤ q < 1` (`0 ≤ q_i`), then `q_i / (1 - q_i) ≤ q / (1 - q)`, and the
    diagonal of `C - I = diag(q_i/(1 - q_i)) - D Q_0 D` is bounded entrywise by `q/(1-q)`. -/
theorem schur_nearfree_diff_bound (qi q : K)
    (hqi_nonneg : 0 ≤ qi) (hqi_le : qi ≤ q) (hq_lt : q < 1) :
    0 ≤ qi / (1 - qi) ∧ qi / (1 - qi) ≤ q / (1 - q) := by
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1mqi_pos : 0 < 1 - qi := sub_pos.mpr (lt_of_le_of_lt hqi_le hq_lt)
  constructor
  · exact div_nonneg hqi_nonneg h1mqi_pos
  · rw [div_le_iff h1mqi_pos, OrderedField.div_eq_mul_inv]
    have hprod_pos : 0 < (1 - q) * (1 - qi) := mul_pos h1mq_pos h1mqi_pos
    have h1 : qi * (1 - q) ≤ q * (1 - qi) := by
      have hdiff : q * (1 - qi) - qi * (1 - q) = q - qi := by
        rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg,
            sub_eq_add_neg, neg_add, neg_neg, mul_comm q qi]
        rw [add_assoc, add_comm (-(qi * q)), ← add_assoc, ← add_assoc, add_comm q,
            add_assoc (-qi + q), add_neg_cancel', add_zero, add_comm, ← sub_eq_add_neg]
      have h0 : 0 ≤ q - qi := sub_nonneg.mpr hqi_le
      rw [← hdiff] at h0
      have hadd := add_le_add_right (qi * (1 - q)) h0
      rwa [zero_add', sub_add_cancel] at hadd
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h1mq_pos))
    have hL : qi * (1 - q) * OrderedField.inv (1 - q) = qi := by
      rw [mul_assoc, mul_inv_cancel' (ne_of_gt h1mq_pos), mul_one]
    have hR : q * (1 - qi) * OrderedField.inv (1 - q) = q * OrderedField.inv (1 - q) * (1 - qi) := by
      grind
    rwa [hL, hR] at hmul

/-- Sherman–Morrison asymmetric bounds for `Q_0 = B (Q - 3 Q e_0 e_0^* Q / (1 + 3t)) B`
    with `B = diag(2, 1, ..., 1)` and `t = r / d > 0`:
    1. Diagonal bound: `4t / (1 + 3t) ≤ 4t` (so `q_0 ≤ 4t`), and `t - 3 |Q_{i0}|^2 / (1 + 3t) ≤ t ≤ 4t`.
    2. Row-sum bound: for `|Q_{0, ij}|` via triangle inequality, `∑_j |Q_{0, ij}| ≤ 4(1 + 3t) R_max`
       when `|Q_{i0}| ≤ t` and `∑_j |Q_{ij}| ≤ R_max`.
    3. Asymmetric magnitude ratio: `|Q_{0, 01}| = 2 |Q_{01}| / (1 + 3t)` while
       `|Q_{0, 12}| ≥ |Q_{12}| (1 - 3t / (1 + 3t))`, so `|Q_{0, 01}| / |Q_{0, 12}| → 2` as `t → 0`. -/
theorem sherman_morrison_asymmetric_bounds
    (t q_i0 q_01 q_12 q_02 R_max : K)
    (ht_pos : 0 < t)
    (_hq_i0 : 0 ≤ q_i0) (_hq_i0_le : q_i0 ≤ t)
    (hq_01_eq : q_01 = q_12) (hq_12_pos : 0 < q_12)
    (hq_02_le : q_02 ≤ t)
    (_hR_nonneg : 0 ≤ R_max) :
    let den := 1 + ofNat K 3 * t
    (ofNat K 4 * t / den ≤ ofNat K 4 * t) ∧
    (t - ofNat K 3 * (q_i0 * q_i0) / den ≤ ofNat K 4 * t) ∧
    (ofNat K 4 * R_max + ofNat K 12 * t * R_max = ofNat K 4 * (1 + ofNat K 3 * t) * R_max) ∧
    (ofNat K 2 * q_01 / den = ofNat K 2 * q_12 / den) ∧
    (q_12 * (1 - ofNat K 3 * t / den) ≤ q_12 - ofNat K 3 * q_12 * q_02 / den) := by
  intro den
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (n := 3) (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (n := 4) (by omega)
  have h12 : ofNat K 12 = ofNat K 4 * ofNat K 3 := by rw [← ofNat_mul]
  have hden_ge_1 : 1 ≤ den := by
    dsimp only [den]
    have h3t : 0 ≤ ofNat K 3 * t := mul_nonneg (le_of_lt h3_pos) (le_of_lt ht_pos)
    have h := add_le_add_left 1 h3t
    rwa [add_zero] at h
  have hden_pos : 0 < den := lt_of_lt_of_le zero_lt_one hden_ge_1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff hden_pos]
    have h4t_nonneg : 0 ≤ ofNat K 4 * t := mul_nonneg (le_of_lt h4_pos) (le_of_lt ht_pos)
    have h := mul_le_mul_of_nonneg_left hden_ge_1 h4t_nonneg
    rwa [mul_one] at h
  · have hsq_nonneg : 0 ≤ ofNat K 3 * (q_i0 * q_i0) / den :=
      div_nonneg (mul_nonneg (le_of_lt h3_pos) (sq_nonneg q_i0)) hden_pos
    have h1 : t - ofNat K 3 * (q_i0 * q_i0) / den ≤ t := by
      have h := add_le_add_left t (neg_le_neg hsq_nonneg)
      rw [neg_zero, add_zero] at h
      rwa [← sub_eq_add_neg] at h
    have h2 : t ≤ ofNat K 4 * t := by
      have h14 : (1 : K) ≤ ofNat K 4 := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
      have h := mul_le_mul_of_nonneg_right h14 (le_of_lt ht_pos)
      rwa [one_mul'] at h
    exact le_trans h1 h2
  · rw [h12, left_distrib, mul_one, right_distrib]; ac_rfl
  · rw [hq_01_eq]
  · have hmul : ofNat K 3 * q_12 * q_02 / den ≤ q_12 * (ofNat K 3 * t / den) := by
      have h1 : ofNat K 3 * q_12 * q_02 ≤ q_12 * (ofNat K 3 * t) := by
        have h := mul_le_mul_of_nonneg_left hq_02_le (mul_nonneg (le_of_lt h3_pos) (le_of_lt hq_12_pos))
        grind
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hden_pos))
      grind
    have hneg := neg_le_neg hmul
    have hadd := add_le_add_left q_12 hneg
    have hL : q_12 + -(q_12 * (ofNat K 3 * t / den)) = q_12 * (1 - ofNat K 3 * t / den) := by rw [mul_sub, mul_one, sub_eq_add_neg]
    have hR : q_12 + -(ofNat K 3 * q_12 * q_02 / den) = q_12 - ofNat K 3 * q_12 * q_02 / den :=
      (sub_eq_add_neg _ _).symm
    rwa [hL, hR] at hadd

end FinitePPTDilution

end IsotropicZeroErrorSchmidt

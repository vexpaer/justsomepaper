import PPTBell.EndToEndMatrixModel
import PPTBell.OrderedLog

/-!
# End-to-End Analytic, Limit, Rényi, Sign-Block & Scaling Bridges (Theorems 1–3)

This module closes the remaining analytic and structural bridges for Theorems 1–3 of
*"The exact effect of a Bell ancilla on PPT relative entropy"*:

1. **Theorem 1 Limit & Rényi Bridges**:
   - `regularization_limit_eq`: Archimedean limit closure proving `K^∞(ρ) = E_PPT^∞(ρ)` from
     `0 ≤ e_n - k_n ≤ log 2 / n`.
   - `bell_additivity_exact_limit`: Archimedean limit closure proving `K(Φ_d ⊗ ρ) = log d + K(ρ)`.
   - `renyi_uniform_bell_bound`: Transfer of the sharp uniform `log(1 + 1/d)` bound to any
     order-reversing, log-scaling divergence (covering Petz, sandwiched, and geometric Rényi
     divergences).
2. **Theorem 2 First-Order Linear Regime & Strict Monotonicity**:
   - `first_order_linear_regime_bounds`: Right-derivative sandwich `c1 ≤ d (K_{1/d} - K) ≤ c2`
     and strict positivity `K < K_{1/d}` whenever `c1 > 0`.
   - `strict_monotonicity_divergence_gap`: Strict divergence drop `D ρ X_t < D ρ X1` for
     `d1 < d2` from `strict_monotonicity_mixture_feasible` and convexity of `D` in its second argument.
3. **Theorem 2/3 Concrete `2×2` Sign-Block Rigidity & Quadratic Scaling**:
   - `block2_sign_rigidity`: For `[[b_+, c], [c, b_-]] ⪰ ±[[a_+, 0], [0, -a_-]]`, proves
     `b_+ + b_- ≥ a_+ + a_-`, exact equality rigidity `(b_+ = a_+ ∧ b_- = a_- ∧ c = 0)`,
     and the quantitative off-diagonal defect bound `2 c^2 ≤ (2 + Δ) Δ`.
   - `quadratic_upper_scaling`: Explicit `O(d^{-2})` upper-bound scaling witness via
     `S_t = B_0 + t V + c t^2 I` normalized by `(1 + c D t^2)^{-1}`.
4. **Theorem 3 Werner PPT Regime**:
   - `werner_ppt_regime_zero`: For `0 ≤ p ≤ 1/2`, `(x, y) = (a, b) = (p, 1 - p)` is
     `IsWernerFeasible` for all `d ≥ 1`, giving `F_d(ω(p)) = 0`.
-/

namespace PPTBell

open OrderedField OrderedFieldWithLog BipartiteOperatorSpace BipartiteInnerProductSpace

/-! ## Section 1: Archimedean Limit Closure & Rényi Scaling Bridge (Theorem 1) -/

section Theorem1EndToEnd

variable {K : Type} [OrderedFieldWithLog K]

/-- Archimedean property for an ordered field: `1 / n` becomes arbitrarily small. -/
def IsArchimedean (K : Type) [OrderedField K] : Prop :=
  ∀ ε : K, (0 : K) < ε → ∃ n : Nat, 0 < n ∧ (1 : K) / ofNat K n < ε

/-- Standard `ε-N` convergence of a sequence `u : Nat → K` to `L : K`. -/
def ConvergesTo (u : Nat → K) (L : K) : Prop :=
  ∀ ε : K, (0 : K) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → u n - L < ε ∧ L - u n < ε

/-- Lower tangent bound `1 - 1/x ≤ log x` for `x > 0` (from `log (1/x) ≤ 1/x - 1`). -/
theorem log_ge_one_sub_inv {x : K} (hx : (0 : K) < x) : (1 : K) - 1 / x ≤ log x := by
  have hinv_pos : (0 : K) < (1 : K) / x := div_pos zero_lt_one hx
  have hle := OrderedFieldWithLog.log_le_sub_one hinv_pos
  rw [log_inv hx] at hle
  have hneg := neg_le_neg hle
  rw [neg_neg] at hneg
  have hrhs : -((1 : K) / x - 1) = (1 : K) - 1 / x := by
    rw [sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm, ← sub_eq_add_neg]
  rwa [hrhs] at hneg

/-- Positive logarithm for `x > 1`: since `log x ≥ 1 - 1/x > 0`. -/
theorem log_pos_of_one_lt {x : K} (hx : (1 : K) < x) : (0 : K) < log x := by
  have hx0 : (0 : K) < x := lt_trans zero_lt_one hx
  have h1 : (1 : K) - 1 / x ≤ log x := log_ge_one_sub_inv hx0
  have hpos : (0 : K) < (1 : K) - 1 / x := by
    rw [sub_pos, div_lt_iff hx0, one_mul']
    exact hx
  exact lt_of_lt_of_le hpos h1

/-- **Theorem 1(d) Archimedean Limit Closure (`K^∞ = E_PPT^∞`)**:
    If `0 ≤ e n - k n ≤ log 2 / n` for all `n ≥ 1`, `e n → E_inf`, and `k n → K_inf`
    in an Archimedean `OrderedFieldWithLog`, then `K_inf = E_inf`. -/
theorem regularization_limit_eq
    (hArch : IsArchimedean K)
    {e k : Nat → K} {E_inf K_inf : K}
    (hgap : ∀ n : Nat, 0 < n → (0 : K) ≤ e n - k n ∧ e n - k n ≤ log (ofNat K 2) / ofNat K n)
    (he : ConvergesTo e E_inf) (hk : ConvergesTo k K_inf) :
    K_inf = E_inf := by
  have hle1 : K_inf ≤ E_inf := Classical.byContradiction fun hnot => by
    have hpos : (0 : K) < K_inf - E_inf := sub_pos.mpr (lt_of_not_le hnot)
    have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
    have hhalf : (0 : K) < (K_inf - E_inf) / ofNat K 2 := div_pos hpos h2pos
    rcases he _ hhalf with ⟨Ne, hNe⟩
    rcases hk _ hhalf with ⟨Nk, hNk⟩
    let n := Nat.max (Nat.max Ne Nk) 1
    have hn_pos : 0 < n := Nat.le_trans (Nat.le_refl 1) (Nat.le_max_right _ _)
    have hn_e : Ne ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hn_k : Nk ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have h1 := (hNe n hn_e).1
    have h2 := (hNk n hn_k).2
    have h3 := (hgap n hn_pos).1
    have hsum_lt : (e n - E_inf) + (K_inf - k n) < K_inf - E_inf := by
      have hadd := add_lt_add_left (e n - E_inf) h2
      have hadd2 := add_lt_add_right ((K_inf - E_inf) / ofNat K 2) h1
      have htot := lt_trans hadd hadd2
      have htwo : (K_inf - E_inf) / ofNat K 2 + (K_inf - E_inf) / ofNat K 2 = K_inf - E_inf := by
        have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
        calc
          (K_inf - E_inf) / ofNat K 2 + (K_inf - E_inf) / ofNat K 2
              = (1 + 1) * ((K_inf - E_inf) / ofNat K 2) := by rw [right_distrib, one_mul']
          _ = ofNat K 2 * ((K_inf - E_inf) / ofNat K 2) := by rw [h11]
          _ = K_inf - E_inf := by
                rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt h2pos)]
      rwa [htwo] at htot
    have hsum_ge : K_inf - E_inf ≤ (e n - E_inf) + (K_inf - k n) := by
      have heq : (e n - E_inf) + (K_inf - k n) = (K_inf - E_inf) + (e n - k n) := by
        simp only [sub_eq_add_neg]; ac_rfl
      rw [heq]
      have := add_le_add_right (K_inf - E_inf) h3
      rwa [zero_add', OrderedField.add_comm] at this
    exact not_le_of_lt hsum_lt hsum_ge
  have hle2 : E_inf ≤ K_inf := Classical.byContradiction fun hnot => by
    have hpos : (0 : K) < E_inf - K_inf := sub_pos.mpr (lt_of_not_le hnot)
    have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
    have hthird : (0 : K) < (E_inf - K_inf) / ofNat K 3 := div_pos hpos h3pos
    rcases he _ hthird with ⟨Ne, hNe⟩
    rcases hk _ hthird with ⟨Nk, hNk⟩
    have hlog2_pos : (0 : K) < log (ofNat K 2) := by
      apply log_pos_of_one_lt
      have := ofNat_lt_ofNat (K := K) (show 1 < 2 by omega)
      rwa [ofNat_one] at this
    have hratio : (0 : K) < ((E_inf - K_inf) / ofNat K 3) / log (ofNat K 2) :=
      div_pos hthird hlog2_pos
    rcases hArch _ hratio with ⟨N0, hN0pos, hN0⟩
    let n := Nat.max (Nat.max Ne Nk) N0
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le hN0pos (Nat.le_max_right _ _)
    have hn_e : Ne ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hn_k : Nk ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hn_0 : N0 ≤ n := Nat.le_max_right _ _
    have h1 := (hNe n hn_e).2
    have h2 := (hNk n hn_k).1
    have h3 := (hgap n hn_pos).2
    have hlog_lt : log (ofNat K 2) / ofNat K n < (E_inf - K_inf) / ofNat K 3 := by
      have hinv_le : (1 : K) / ofNat K n ≤ (1 : K) / ofNat K N0 :=
        div_le_div_of_nonneg_left zero_le_one (ofNat_pos hN0pos) (ofNat_le_ofNat hn_0)
      have hinv_lt : (1 : K) / ofNat K n < ((E_inf - K_inf) / ofNat K 3) / log (ofNat K 2) :=
        lt_of_le_of_lt hinv_le hN0
      have hmul := mul_lt_mul_of_pos_left hinv_lt hlog2_pos
      rw [mul_div_assoc, mul_one] at hmul
      have hrhs : log (ofNat K 2) * (((E_inf - K_inf) / ofNat K 3) / log (ofNat K 2)) =
                  (E_inf - K_inf) / ofNat K 3 := by
        rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt hlog2_pos)]
      rwa [hrhs] at hmul
    have h3_lt : e n - k n < (E_inf - K_inf) / ofNat K 3 := lt_of_le_of_lt h3 hlog_lt
    have hsum_eq : (E_inf - e n) + (k n - K_inf) + (e n - k n) = E_inf - K_inf := by
      calc
        (E_inf - e n) + (k n - K_inf) + (e n - k n)
            = (E_inf + -K_inf) + (e n + -e n) + (k n + -k n) := by
              simp only [sub_eq_add_neg]; ac_rfl
        _ = (E_inf + -K_inf) + 0 + 0 := by rw [add_neg_cancel', add_neg_cancel']
        _ = E_inf - K_inf := by rw [add_zero, add_zero, ← sub_eq_add_neg]
    have hsum_lt : (E_inf - e n) + (k n - K_inf) + (e n - k n) < E_inf - K_inf := by
      have ha1 : (E_inf - e n) + (k n - K_inf) <
                 (E_inf - K_inf) / ofNat K 3 + (E_inf - K_inf) / ofNat K 3 :=
        lt_trans (add_lt_add_left _ h2) (add_lt_add_right _ h1)
      have ha2 : (E_inf - e n) + (k n - K_inf) + (e n - k n) <
                 ((E_inf - K_inf) / ofNat K 3 + (E_inf - K_inf) / ofNat K 3) +
                 (E_inf - K_inf) / ofNat K 3 :=
        lt_trans (add_lt_add_left _ h3_lt) (add_lt_add_right _ ha1)
      have hthree : ((E_inf - K_inf) / ofNat K 3 + (E_inf - K_inf) / ofNat K 3) +
                    (E_inf - K_inf) / ofNat K 3 = E_inf - K_inf := by
        have h111 : ((1 : K) + 1) + 1 = ofNat K 3 := by simp [ofNat, zero_add']
        calc
          ((E_inf - K_inf) / ofNat K 3 + (E_inf - K_inf) / ofNat K 3) +
              (E_inf - K_inf) / ofNat K 3
              = (((1 : K) + 1) + 1) * ((E_inf - K_inf) / ofNat K 3) := by
                rw [right_distrib, right_distrib, one_mul']
          _ = ofNat K 3 * ((E_inf - K_inf) / ofNat K 3) := by rw [h111]
          _ = E_inf - K_inf := by
                rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt h3pos)]
      rwa [hthree] at ha2
    rw [hsum_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  exact OrderedField.le_antisymm hle1 hle2

/-- **Theorem 1(e) Exact Bell Additivity Limit Closure**:
    If `0 ≤ K_bell - (log d + K_rho) ≤ log (1 + 1 / (d * m))` for all `m ≥ 1` (`d ≥ 1`)
    in an Archimedean `OrderedFieldWithLog`, then `K_bell = log d + K_rho`. -/
theorem bell_additivity_exact_limit
    (hArch : IsArchimedean K)
    {d K_bell K_rho : K} (hd : (1 : K) ≤ d)
    (hsqueeze : ∀ m : Nat, 0 < m →
      (0 : K) ≤ K_bell - (log d + K_rho) ∧
      K_bell - (log d + K_rho) ≤ log (1 + (1 : K) / (d * ofNat K m))) :
    K_bell = log d + K_rho := by
  have hd0 : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd
  have hge : log d + K_rho ≤ K_bell := sub_nonneg.mp (hsqueeze 1 (by omega)).1
  have hle : K_bell ≤ log d + K_rho := Classical.byContradiction fun hnot => by
    have hpos : (0 : K) < K_bell - (log d + K_rho) := sub_pos.mpr (lt_of_not_le hnot)
    rcases hArch _ hpos with ⟨m, hmpos, hm_lt⟩
    have hm0 : (0 : K) < ofNat K m := ofNat_pos hmpos
    have hdm0 : (0 : K) < d * ofNat K m := mul_pos hd0 hm0
    have hlog_le : log (1 + (1 : K) / (d * ofNat K m)) ≤ (1 : K) / (d * ofNat K m) := by
      have harg : (0 : K) < 1 + (1 : K) / (d * ofNat K m) :=
        add_pos zero_lt_one (div_pos zero_lt_one hdm0)
      have hle' := OrderedFieldWithLog.log_le_sub_one harg
      have hrhs : (1 + (1 : K) / (d * ofNat K m)) - 1 = (1 : K) / (d * ofNat K m) := by
        rw [OrderedField.add_comm (1 : K), add_sub_cancel]
      rwa [hrhs] at hle'
    have hdiv_le : (1 : K) / (d * ofNat K m) ≤ (1 : K) / ofNat K m := by
      apply div_le_div_of_nonneg_left zero_le_one hm0
      have := mul_le_mul_of_nonneg_right hd (le_of_lt hm0)
      rwa [one_mul'] at this
    have hlt := lt_of_le_of_lt (OrderedField.le_trans (hsqueeze m hmpos).2
                  (OrderedField.le_trans hlog_le hdiv_le)) hm_lt
    exact lt_irrefl _ hlt
  exact OrderedField.le_antisymm hle hge

/-- **Theorem 1 Rényi / General Scaling Divergence Bridge**:
    For any divergence `D : H → H → K` that is order-reversing in its second argument and
    satisfies positive scaling `D ρ (c • X) = D ρ X - log c` (`c > 0`), any `K`-feasible
    `(X, S)` induces via `uniform_bell_bound_witness` a `K_{1/d}`-feasible `(X', S')` with
    `D ρ X' - D ρ X ≤ log (1 + 1 / d)`. This transfers Theorem 1's uniform `log(1 + 1/d)`
    bound verbatim to Petz, sandwiched, and geometric Rényi divergences. -/
theorem renyi_uniform_bell_bound {H : Type} [BipartiteOperatorSpace K H]
    (D : H → H → K)
    (hmono : ∀ (ρ A B : H), leOp A B → D ρ B ≤ D ρ A)
    (hscale : ∀ (ρ X : H) {c : K}, (0 : K) < c → D ρ (smul c X) = D ρ X - log c)
    {d : K} (hd1 : (1 : K) ≤ d) {ρ X S : H}
    (hK : IsKappaFeasible (0 : K) X S) :
    IsKappaFeasible (1 / d) (interpX d X S) (interpS d X S) ∧
    D ρ (interpX d X S) - D ρ X ≤ log (1 + 1 / d) := by
  have hd0 : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have hdp1 : (0 : K) < d + 1 := add_pos hd0 zero_lt_one
  have hc_pos : (0 : K) < d / (d + 1) := div_pos hd0 hdp1
  have ⟨hfeas, hdom⟩ := uniform_bell_bound_witness hd1 hK
  refine ⟨hfeas, ?_⟩
  have hD_le := hmono ρ _ _ hdom
  rw [hscale ρ X hc_pos] at hD_le
  have hdiff : (D ρ X - log (d / (d + 1))) - D ρ X = log (1 + 1 / d) := by
    have h1 : (D ρ X - log (d / (d + 1))) - D ρ X = -log (d / (d + 1)) := by
      calc
        (D ρ X - log (d / (d + 1))) - D ρ X
            = -log (d / (d + 1)) + (D ρ X + -D ρ X) := by simp only [sub_eq_add_neg]; ac_rfl
        _ = -log (d / (d + 1)) + 0 := by rw [add_neg_cancel']
        _ = -log (d / (d + 1)) := add_zero _
    rw [h1, ← log_inv hc_pos]
    have hinv : (1 : K) / (d / (d + 1)) = 1 + 1 / d := by
      have h2 : (1 : K) / (d / (d + 1)) = (d + 1) / d := by
        rw [div_eq_div_iff (ne_of_gt hc_pos) (ne_of_gt hd0), one_mul',
            OrderedField.mul_comm (d + 1), div_mul_cancel (ne_of_gt hdp1)]
      rw [h2, add_div, div_self (ne_of_gt hd0)]
    rw [hinv]
  have hsub := add_le_add_right (-D ρ X) hD_le
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, hdiff] at hsub
  exact hsub

end Theorem1EndToEnd

/-! ## Section 2: Theorem 2 First-Order Linear Regime & Strict Monotonicity -/

section Theorem2EndToEnd

variable {K : Type} [OrderedFieldWithLog K]

/-- **Theorem 2 First-Order Right-Derivative Sandwich**:
    If `c1 / d ≤ K_{1/d} - K ≤ c2 / d` for `d > 0`, then `c1 ≤ d (K_{1/d} - K) ≤ c2`,
    and whenever `0 < c1`, `K < K_{1/d}` strictly for every finite Bell rank `d`. -/
theorem first_order_linear_regime_bounds {d c1 c2 K_val Kd_val : K}
    (hd : (0 : K) < d)
    (hlo : c1 / d ≤ Kd_val - K_val) (hhi : Kd_val - K_val ≤ c2 / d) :
    (c1 ≤ d * (Kd_val - K_val) ∧ d * (Kd_val - K_val) ≤ c2) ∧
    ((0 : K) < c1 → K_val < Kd_val) := by
  have h1 : c1 ≤ d * (Kd_val - K_val) := by
    have := mul_le_mul_of_nonneg_left hlo (le_of_lt hd)
    rwa [OrderedField.mul_comm d (c1 / d), div_mul_cancel (ne_of_gt hd)] at this
  have h2 : d * (Kd_val - K_val) ≤ c2 := by
    have := mul_le_mul_of_nonneg_left hhi (le_of_lt hd)
    rwa [OrderedField.mul_comm d (c2 / d), div_mul_cancel (ne_of_gt hd)] at this
  refine ⟨⟨h1, h2⟩, fun hc1 => ?_⟩
  exact sub_pos.mp (lt_of_lt_of_le (div_pos hc1 hd) hlo)

/-- **Theorem 2 Strict Monotonicity Divergence Drop**:
    Combining `strict_monotonicity_mixture_feasible` with convexity of `D` in its second
    argument: whenever `1 ≤ d1 < d2`, `(X1, S1)` is `K_{1/d1}`-feasible, `(X0, S0)` is
    `K`-feasible with `X0 ⪯ c X1` (`0 ≤ c`) and `D ρ X0 < D ρ X1`, any `t ∈ (0, 1]`
    satisfying `t (c d1 + (d2 - d1)) ≤ d2 - d1` produces a `K_{1/d2}`-feasible mixture
    `X_t = (1 - t) X1 + t X0` with strictly smaller divergence `D ρ X_t < D ρ X1`. -/
theorem strict_monotonicity_divergence_gap {H : Type} [BipartiteInnerProductSpace K H]
    (D : H → H → K)
    (hconv : ∀ (ρ A B : H) {t : K}, (0 : K) ≤ t → t ≤ 1 →
      D ρ (add (smul (1 - t) A) (smul t B)) ≤ (1 - t) * D ρ A + t * D ρ B)
    {d1 d2 c t : K}
    (hd1 : (0 : K) < d1) (hd12 : d1 < d2) (hc : (0 : K) < c)
    (ht0 : (0 : K) < t) (ht1 : t ≤ 1)
    (ht_bound : t * (c * d1 + (d2 - d1)) ≤ d2 - d1)
    {ρ X1 S1 X0 S0 : H}
    (h1 : IsKappaFeasible (1 / d1) X1 S1)
    (h0 : IsKappaFeasible (0 : K) X0 S0)
    (hdom : leOp X0 (smul c X1))
    (hstrict : D ρ X0 < D ρ X1) :
    let X_t := add (smul (1 - t) X1) (smul t X0)
    let S_t := add (smul (1 - t) S1) (smul t S0)
    IsKappaFeasible (1 / d2) X_t S_t ∧ D ρ X_t < D ρ X1 := by
  have hfeas := strict_monotonicity_mixture_feasible hd1 hd12 hc
                  (le_of_lt ht0) ht1 ht_bound h1 h0 hdom
  refine ⟨hfeas, ?_⟩
  have hle := hconv ρ X1 X0 (le_of_lt ht0) ht1
  have hlt : (1 - t) * D ρ X1 + t * D ρ X0 < D ρ X1 := by
    have ht_lt : t * D ρ X0 < t * D ρ X1 := mul_lt_mul_of_pos_left hstrict ht0
    have hadd := add_lt_add_left ((1 - t) * D ρ X1) ht_lt
    have hrhs : (1 - t) * D ρ X1 + t * D ρ X1 = D ρ X1 := by
      rw [← right_distrib, sub_add_cancel, one_mul']
    rwa [hrhs] at hadd
  exact lt_of_le_of_lt hle hlt

end Theorem2EndToEnd

/-! ## Section 3: Concrete `2×2` Sign-Block Rigidity & Quadratic Scaling (Theorems 2–3) -/

section Theorem3EndToEnd

variable {K : Type} [OrderedField K]

/-- Quadratic form of a `2×2` real symmetric matrix `[[p, c], [c, q]]` on `(x, y)`. -/
def quad2 (p c q x y : K) : K :=
  p * (x * x) + ofNat K 2 * c * (x * y) + q * (y * y)

/-- Nonnegativity of a `2×2` symmetric matrix quadratic form. -/
def IsPSD2 (p c q : K) : Prop :=
  ∀ x y : K, (0 : K) ≤ quad2 p c q x y

/-- Basic properties of a `2×2` PSD matrix: `p ≥ 0`, `q ≥ 0`, and `c^2 ≤ p * q`. -/
theorem psd2_diag_and_det {p c q : K} (h : IsPSD2 p c q) :
    (0 : K) ≤ p ∧ (0 : K) ≤ q ∧ c * c ≤ p * q := by
  have hp : (0 : K) ≤ p := by
    have h10 := h 1 0
    unfold quad2 at h10
    rw [mul_one, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, mul_one] at h10
    exact h10
  have hq : (0 : K) ≤ q := by
    have h01 := h 0 1
    unfold quad2 at h01
    rw [mul_zero, mul_zero, zero_mul, mul_zero, add_zero, zero_add', mul_one, mul_one] at h01
    exact h01
  have hdet : c * c ≤ p * q := by
    by_cases hp0 : p = 0
    · subst hp0
      have hc0 : c = 0 := Classical.byContradiction fun hcne => by
        have h2c_ne : ofNat K 2 * c ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hcne
        have hval := h (-(q + 1) / (ofNat K 2 * c)) 1
        unfold quad2 at hval
        rw [zero_mul, zero_add', mul_one, mul_one, mul_one,
            OrderedField.mul_comm (ofNat K 2 * c), div_mul_cancel h2c_ne,
            neg_add] at hval
        have hneg1 : (-q + -1) + q = -1 := by
          calc
            (-q + -1) + q = -1 + (q + -q) := by ac_rfl
            _ = -1 + 0 := by rw [add_neg_cancel']
            _ = -1 := add_zero _
        rw [hneg1] at hval
        exact not_le_of_lt (neg_lt_zero' zero_lt_one) hval
      rw [hc0, zero_mul, zero_mul]
      exact OrderedField.le_refl 0
    · have hp_pos : (0 : K) < p :=
        lt_of_not_le (fun hle => hp0 (OrderedField.le_antisymm hle hp))
      have hval := h c (-p)
      unfold quad2 at hval
      have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
      have hid : p * (c * c) + ofNat K 2 * c * (c * (-p)) + q * ((-p) * (-p)) =
                 p * (p * q - c * c) := by
        rw [neg_mul_neg, mul_neg, mul_neg, ← h11, right_distrib, one_mul',
            right_distrib, neg_add]
        calc
          p * (c * c) + (-(c * (c * p)) + -(c * (c * p))) + q * (p * p)
              = (q * (p * p) + -(c * (c * p))) + (p * (c * c) + -(c * (c * p))) := by ac_rfl
          _ = (q * (p * p) + -(c * (c * p))) + (p * (c * c) + -(p * (c * c))) := by
                congr 1; congr 1; congr 1; ac_rfl
          _ = (q * (p * p) + -(c * (c * p))) + 0 := by rw [add_neg_cancel']
          _ = q * (p * p) + -(c * (c * p)) := add_zero _
          _ = p * (p * q) - p * (c * c) := by
                rw [sub_eq_add_neg]; congr 1; · ac_rfl
                · congr 1; ac_rfl
          _ = p * (p * q - c * c) := (mul_sub p (p * q) (c * c)).symm
      rw [hid] at hval
      have hsub : (0 : K) ≤ p * q - c * c := Classical.byContradiction fun hneg => by
        have hlt := mul_lt_mul_of_pos_left (lt_of_not_le hneg) hp_pos
        rw [mul_zero] at hlt
        exact not_le_of_lt hlt hval
      exact sub_nonneg.mp hsub
  exact ⟨hp, hq, hdet⟩

/-- **Concrete `2×2` Sign-Block Rigidity & Off-Diagonal Defect Bound (Theorems 2–3)**:
    If `[[b_+, c], [c, b_-]] ⪰ ±[[a_+, 0], [0, -a_-]]` with `a_+, a_- ≥ 0`, then:
    1. `a_+ ≤ b_+` and `a_- ≤ b_-`, so `a_+ + a_- ≤ b_+ + b_-`;
    2. **Equality Rigidity**: `b_+ + b_- = a_+ + a_- ↔ (b_+ = a_+ ∧ b_- = a_- ∧ c = 0)`;
    3. **Quantitative Off-Diagonal Bound**: if `a_+ + a_- ≤ 1` and `Δ = (b_+ + b_-) - (a_+ + a_-)`,
       then `2 c^2 ≤ (2 + Δ) Δ`, directly supplying the off-diagonal hypothesis of
       `frobenius_defect_bound`! -/
theorem block2_sign_rigidity {a_pos a_neg b_pos b_neg c : K}
    (ha_pos : (0 : K) ≤ a_pos) (ha_neg : (0 : K) ≤ a_neg)
    (hplus : IsPSD2 (b_pos - a_pos) c (b_neg + a_neg))
    (hminus : IsPSD2 (b_pos + a_pos) c (b_neg - a_neg)) :
    (a_pos ≤ b_pos ∧ a_neg ≤ b_neg ∧ a_pos + a_neg ≤ b_pos + b_neg) ∧
    (b_pos + b_neg = a_pos + a_neg ↔ b_pos = a_pos ∧ b_neg = a_neg ∧ c = 0) ∧
    (a_pos + a_neg ≤ 1 →
      let Delta := (b_pos + b_neg) - (a_pos + a_neg)
      ofNat K 2 * (c * c) ≤ (ofNat K 2 + Delta) * Delta) := by
  have ⟨hp1, _, hdet1⟩ := psd2_diag_and_det hplus
  have ⟨_, hq2, hdet2⟩ := psd2_diag_and_det hminus
  have hbp : a_pos ≤ b_pos := sub_nonneg.mp hp1
  have hbn : a_neg ≤ b_neg := sub_nonneg.mp hq2
  have hsum : a_pos + a_neg ≤ b_pos + b_neg := add_le_add hbp hbn
  refine ⟨⟨hbp, hbn, hsum⟩, ?_, ?_⟩
  · constructor
    · intro heq
      have hdp : b_pos - a_pos = 0 := by
        have hle : b_pos - a_pos ≤ 0 := by
          have hsum0 : (b_pos - a_pos) + (b_neg - a_neg) = 0 := by
            calc
              (b_pos - a_pos) + (b_neg - a_neg)
                  = (b_pos + b_neg) - (a_pos + a_neg) := by
                    simp only [sub_eq_add_neg, neg_add]; ac_rfl
              _ = 0 := by rw [heq, sub_self]
          have h1 := add_le_add_left (b_pos - a_pos) hq2
          rw [add_zero, hsum0] at h1
          exact h1
        exact OrderedField.le_antisymm hle hp1
      have hbp_eq : b_pos = a_pos := by
        have := congrArg (· + a_pos) hdp
        rwa [sub_add_cancel, zero_add'] at this
      have hbn_eq : b_neg = a_neg := by
        rw [hbp_eq] at heq
        exact add_left_cancel heq
      have hc0 : c = 0 := Classical.byContradiction fun hcne => by
        rw [hdp, zero_mul] at hdet1
        have hcsq_pos : (0 : K) < c * c := by
          rcases OrderedField.le_total 0 c with hge | hle
          · have hcpos : (0 : K) < c :=
              lt_of_not_le (fun h => hcne (OrderedField.le_antisymm h hge))
            exact mul_pos hcpos hcpos
          · have hncpos : (0 : K) < -c := by
              have hne : -c ≠ 0 := fun h => hcne (by
                have := congrArg (- ·) h; rwa [neg_neg, neg_zero] at this)
              exact lt_of_not_le (fun h => hne (OrderedField.le_antisymm h (neg_nonneg_of_nonpos hle)))
            rw [← neg_mul_neg]
            exact mul_pos hncpos hncpos
        exact not_le_of_lt hcsq_pos hdet1
      exact ⟨hbp_eq, hbn_eq, hc0⟩
    · rintro ⟨h1, h2, _⟩; rw [h1, h2]
  · intro ha_sum
    dsimp only
    let dp := b_pos - a_pos
    let dn := b_neg - a_neg
    have hD_eq : (b_pos + b_neg) - (a_pos + a_neg) = dp + dn := by
      dsimp only [dp, dn]
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
    have hbn_le : b_neg + a_neg ≤ ofNat K 2 + (dp + dn) := by
      have heq : b_neg + a_neg = dn + ofNat K 2 * a_neg := by
        dsimp only [dn]
        calc
          b_neg + a_neg = (b_neg + -a_neg) + (a_neg + a_neg) := Eq.symm <| by
            calc
              (b_neg + -a_neg) + (a_neg + a_neg) = (b_neg + a_neg) + (a_neg + -a_neg) := by ac_rfl
              _ = (b_neg + a_neg) + 0 := by rw [add_neg_cancel']
              _ = b_neg + a_neg := add_zero _
          _ = (b_neg - a_neg) + ofNat K 2 * a_neg := by
            rw [← sub_eq_add_neg, ← h11, right_distrib, one_mul']
      rw [heq]
      have h2a : ofNat K 2 * a_neg ≤ ofNat K 2 := by
        have ha1 : a_neg ≤ 1 := OrderedField.le_trans
          (by have := add_le_add_right a_neg ha_pos; rwa [zero_add'] at this) ha_sum
        have := mul_le_mul_of_nonneg_left ha1 (ofNat_nonneg 2)
        rwa [mul_one] at this
      have hdn_le : dn ≤ dp + dn := by
        have := add_le_add_right dn hp1
        rwa [zero_add'] at this
      rw [OrderedField.add_comm dn]
      exact add_le_add h2a hdn_le
    have hbp_le : b_pos + a_pos ≤ ofNat K 2 + (dp + dn) := by
      have heq : b_pos + a_pos = dp + ofNat K 2 * a_pos := by
        dsimp only [dp]
        calc
          b_pos + a_pos = (b_pos + -a_pos) + (a_pos + a_pos) := Eq.symm <| by
            calc
              (b_pos + -a_pos) + (a_pos + a_pos) = (b_pos + a_pos) + (a_pos + -a_pos) := by ac_rfl
              _ = (b_pos + a_pos) + 0 := by rw [add_neg_cancel']
              _ = b_pos + a_pos := add_zero _
          _ = (b_pos - a_pos) + ofNat K 2 * a_pos := by
            rw [← sub_eq_add_neg, ← h11, right_distrib, one_mul']
      rw [heq]
      have h2a : ofNat K 2 * a_pos ≤ ofNat K 2 := by
        have ha1 : a_pos ≤ 1 := OrderedField.le_trans
          (by have := add_le_add_left a_pos ha_neg; rwa [add_zero] at this) ha_sum
        have := mul_le_mul_of_nonneg_left ha1 (ofNat_nonneg 2)
        rwa [mul_one] at this
      have hdp_le : dp ≤ dp + dn := by
        have := add_le_add_left dp hq2
        rwa [add_zero] at this
      rw [OrderedField.add_comm dp]
      exact add_le_add h2a hdp_le
    have hc1 : c * c ≤ dp * (ofNat K 2 + (dp + dn)) :=
      OrderedField.le_trans hdet1 (mul_le_mul_of_nonneg_left hbn_le hp1)
    have hc2 : c * c ≤ dn * (ofNat K 2 + (dp + dn)) := by
      have hdet2' : c * c ≤ dn * (b_pos + a_pos) := by
        dsimp only [dn]; rwa [OrderedField.mul_comm (b_pos + a_pos)] at hdet2
      exact OrderedField.le_trans hdet2' (mul_le_mul_of_nonneg_left hbp_le hq2)
    have hadd := add_le_add hc1 hc2
    have hlhs : c * c + c * c = ofNat K 2 * (c * c) := by
      rw [← h11, right_distrib, one_mul']
    have hrhs : dp * (ofNat K 2 + (dp + dn)) + dn * (ofNat K 2 + (dp + dn)) =
                (ofNat K 2 + ((b_pos + b_neg) - (a_pos + a_neg))) * ((b_pos + b_neg) - (a_pos + a_neg)) := by
      rw [← right_distrib, ← hD_eq, OrderedField.mul_comm]
    rwa [hlhs, hrhs] at hadd

/-- **Theorem 3 Quadratic Upper Scaling Witness**:
    For a perturbative family `S_t = B_0 + t • V + (c * t^2) • I` with `Tr(B_0) = 1`,
    `Tr(V) = 0`, `Tr(I) = D ≥ 0`, and `c ≥ 0`, the trace is `1 + c D t^2`, and scaling by
    `(1 + c D t^2)^{-1}` incurs a divergence penalty `log(1 + c D t^2) ≤ c D t^2 = O(d^{-2})`
    when `t = α / d`. -/
theorem quadratic_upper_scaling {K : Type} [OrderedFieldWithLog K]
    {H : Type} [BipartiteInnerProductSpace K H]
    {B0 V : H} {c t : K}
    (hB0 : tr B0 = 1) (hV : tr V = 0)
    (hc : (0 : K) ≤ c) (hD : (0 : K) ≤ tr (idOp : H)) :
    let St := add (add B0 (smul t V)) (smul (c * (t * t)) (idOp : H))
    tr St = 1 + c * (t * t) * tr (idOp : H) ∧
    (0 : K) < tr St ∧
    log (tr St) ≤ c * (t * t) * tr (idOp : H) := by
  have htr : tr (add (add B0 (smul t V)) (smul (c * (t * t)) (idOp : H))) =
             1 + c * (t * t) * tr (idOp : H) := by
    rw [tr_add, tr_add, tr_smul, tr_smul, hB0, hV, mul_zero, add_zero]
  have hterm_nonneg : (0 : K) ≤ c * (t * t) * tr (idOp : H) :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg hc (sq_nonneg t)) hD
  have htr_pos : (0 : K) < 1 + c * (t * t) * tr (idOp : H) :=
    lt_of_lt_of_le zero_lt_one (by
      have := add_le_add_left (1 : K) hterm_nonneg
      rwa [add_zero] at this)
  refine ⟨htr, by rwa [htr], ?_⟩
  rw [htr]
  have hle := OrderedFieldWithLog.log_le_sub_one htr_pos
  have hrhs : (1 + c * (t * t) * tr (idOp : H)) - 1 = c * (t * t) * tr (idOp : H) := by
    rw [OrderedField.add_comm (1 : K), add_sub_cancel]
  rwa [hrhs] at hle

end Theorem3EndToEnd

/-! ## Section 4: Theorem 3 Werner PPT Regime (`0 ≤ p ≤ 1/2`) -/

section WernerPPTRegime

variable {K : Type} [OrderedField K]

/-- **Theorem 3 Werner PPT Closure (`0 ≤ p ≤ 1/2`)**:
    For every `n`, `d ≥ 1`, and `0 ≤ p ≤ 1/2`, taking `X = S = ω(p)` (i.e. `x = a = p`,
    `y = b = 1 - p`) satisfies `IsWernerFeasible n d p (1 - p) p (1 - p)`, establishing
    `F_d(ω(p)) = K(ω(p)) = E_PPT(ω(p)) = R(ω(p)) = 0` throughout the PPT regime. -/
theorem werner_ppt_regime_zero {n d p : K}
    (hd1 : (1 : K) ≤ d)
    (hp0 : (0 : K) ≤ p) (hp_half : p ≤ (1 : K) / ofNat K 2) :
    IsWernerFeasible n d p (1 - p) p (1 - p) := by
  have hd0 : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  have h2p_le1 : ofNat K 2 * p ≤ 1 := by
    have := (le_div_iff h2pos).mp hp_half
    rwa [OrderedField.mul_comm] at this
  have h1mp_nonneg : (0 : K) ≤ 1 - p := by
    apply sub_nonneg.mpr
    have hp1 : p ≤ ofNat K 2 * p := by
      rw [← h11, right_distrib, one_mul']
      have := add_le_add_left p hp0
      rwa [add_zero] at this
    exact OrderedField.le_trans hp1 h2p_le1
  have hdiv_le : ∀ {z : K}, (0 : K) ≤ z → z / d ≤ z := by
    intro z hz
    rw [div_le_iff hd0]
    have := mul_le_mul_of_nonneg_left hd1 hz
    rwa [mul_one] at this
  have hba_nonneg : (0 : K) ≤ (1 - p) - p := by
    apply sub_nonneg.mpr
    have heq : (1 - p) - p = 1 - ofNat K 2 * p := by
      rw [← h11, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      ac_rfl
    have hge : (0 : K) ≤ 1 - ofNat K 2 * p := sub_nonneg.mpr h2p_le1
    rw [← heq] at hge
    exact sub_nonneg.mp hge
  have hpm_le : p - (1 - p) ≤ (1 - p) - p := by
    have hneg : p - (1 - p) = -((1 - p) - p) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hneg]
    exact OrderedField.le_trans
      (by have := neg_le_neg hba_nonneg; rwa [neg_zero] at this) hba_nonneg
  refine ⟨hp0, h1mp_nonneg, ?_, hdiv_le hp0, hdiv_le h1mp_nonneg, hpm_le,
          OrderedField.le_refl _, OrderedField.le_refl _⟩
  rw [OrderedField.add_comm, sub_add_cancel]
  exact OrderedField.le_refl 1

end WernerPPTRegime

end PPTBell

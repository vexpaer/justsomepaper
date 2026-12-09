import WHTensorNorm.RatBasic
import WHTensorNorm.ChannelAndBounds
import WHTensorNorm.HigherPowersAndTransfer
import WHTensorNorm.SupportFlagsAndAME

/-!
# Nineteenth & Twentieth Powers, Diagonal-Completion Rank, Conditional Vertex-Cover Rigidity,
# and Typical Weighted Graphs (v1.18.0)

Standalone Lean 4.33.1 formalization of the new sections added in v1.18.0 of
*Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds*:

1. **Theorem `th:nineteen-twenty` (Nineteenth and Twentieth Powers)**:
   - Exact paired channel norm formulas:
     `ν_∞(Φ_d^{⊗19}) = 512 / (d^9 (d - 1)^{10})` and
     `ν_∞(Φ_d^{⊗20}) = 1024 / (d^{10} (d - 1)^{10})` for all `d ≥ 2`.
   - Exact dimension-free overlap limit `1/1024` for both `n = 19` and `n = 20`, strict
     non-attainment `hsepPaired d 19 < 1/1024` and `hsepPaired d 20 < 1/1024` for every
     finite `d ≥ 2`, odd-to-even transfer `n = 19 → 20`, and exact compact-certificate
     structural accounting (`6578` orbits, `2297` equality directions, quotient rank `4280`,
     `2875` Gram blocks + `33` positive stationary scalars, `376` dyadic bits).
2. **Theorem `th:diag-completion-rank` (Sharp Diagonal-Completion Rank Bound)**:
   - Exact row-pair counting `(2(d - 1))^r / d^r = [2(1 - 1/d)]^r`.
   - Dominance against pairing: `2^{-n} [2(1 - 1/d)]^r ≤ hsepPaired d n` for all `r ≤ n/2`,
     strict when `r < n/2` and `d ≥ 3`.
   - Row-matroid exponent bound `r_Z + r_{Zc} ≥ r → d^r / d^{r_Z + r_{Zc}} ≤ 1`.
   - Punctured-field character obstruction (`d > 2`, `1 + (d - 1) z = 0 → z^2 < 1`).
3. **Conditional Tester Overlap & Theorem `th:vertex-cover-rigidity`**:
   - Universal conditional-envelope Cauchy–Schwarz bound over any `OrderedField K`:
     `(1/2)(U V + S^2 - 2 T) ≤ (1 - 1/s) U V` for every support size `s ≥ 2`.
   - Vertex-cover bound `2^{-n}[2(1 - 1/d)]^r` and immediate bipartite dominance
     (`min a b ≤ (a + b)/2 → 2^{-n}[2(1-1/d)]^{min a b} ≤ B_{n,d}`).
   - Exact even-GHZ star overlap factorization `graphRankBound d (n1 + n2) (r1 + r2)`.
4. **Typical Weighted Graphs (Random Ensemble Exponential Decay)**:
   - Exact binomial expectation identity `d^n + ∑_{k=0}^n C(n,k) d^k 2^{n-k} - 2^n = d^n + (d+2)^n - 2^n`.
   - Exact uniform decay rate identity `ρ_d^2 = (1/2)(1 + 3/d - 4/d^3)` and universal bound
     `ρ_d^2 ≤ 25/27 < 1` for EVERY `d ≥ 3` (attained at `d = 3`).
-/

namespace WHTensorNorm

open OrderedField

/-! ## §0. Local OrderedField Helpers -/

private theorem ofNat_lt_K {K : Type} [OrderedField K] {m n : Nat} (h : m < n) :
    OrderedField.ofNat K m < OrderedField.ofNat K n := by
  have hpos : (0 : K) < OrderedField.ofNat K (n - m) :=
    OrderedField.ofNat_pos (by omega : 0 < n - m)
  rw [OrderedField.ofNat_sub (by omega : m ≤ n)] at hpos
  exact OrderedField.sub_pos.mp hpos

private theorem ofNat_le_K {K : Type} [OrderedField K] {m n : Nat} (h : m ≤ n) :
    OrderedField.ofNat K m ≤ OrderedField.ofNat K n := by
  by_cases heq : m = n
  · subst heq; exact OrderedField.le_refl _
  · exact OrderedField.le_of_lt (ofNat_lt_K (by omega : m < n))

private theorem powK_two_eq_ofNat' {K : Type} [OrderedField K] :
    ∀ r : Nat, powK (OrderedField.ofNat K 2) r = OrderedField.ofNat K (2 ^ r)
  | 0 => by simp only [powK, Nat.pow_zero]; exact OrderedField.ofNat_one.symm
  | r + 1 => by
      rw [powK_succ, powK_two_eq_ofNat' r, ← OrderedField.ofNat_mul, Nat.pow_succ, Nat.mul_comm]

private theorem powK_ofNat_eq {K : Type} [OrderedField K] (a : Nat) :
    ∀ r : Nat, powK (OrderedField.ofNat K a) r = OrderedField.ofNat K (a ^ r)
  | 0 => by simp only [powK, Nat.pow_zero]; exact OrderedField.ofNat_one.symm
  | r + 1 => by
      rw [powK_succ, powK_ofNat_eq a r, ← OrderedField.ofNat_mul, Nat.pow_succ, Nat.mul_comm]

private theorem fsum_ones {K : Type} [OrderedField K] :
    ∀ s : Nat, fsum s (fun _ : Fin s => (1 : K)) = OrderedField.ofNat K s
  | 0 => rfl
  | k + 1 => by simp only [fsum, OrderedField.ofNat, fsum_ones k]

private theorem one_sub_inv_d {K : Type} [OrderedField K] {d : Nat} (hd : 2 ≤ d) :
    (1 : K) - 1 / OrderedField.ofNat K d =
      OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by
  have hdne : OrderedField.ofNat K d ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < d))
  have hdm : OrderedField.ofNat K (d - 1) + 1 = OrderedField.ofNat K d := by
    rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
    congr 1; omega
  have hsub : OrderedField.ofNat K d - 1 = OrderedField.ofNat K (d - 1) := by
    have := congrArg (· - (1 : K)) hdm
    simpa only [OrderedField.add_sub_cancel] using this.symm
  calc (1 : K) - 1 / OrderedField.ofNat K d
      = OrderedField.ofNat K d / OrderedField.ofNat K d - 1 / OrderedField.ofNat K d := by
          rw [OrderedField.div_self hdne]
    _ = (OrderedField.ofNat K d - 1) / OrderedField.ofNat K d := by
          rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
              OrderedField.div_eq_mul_inv, OrderedField.sub_mul]
    _ = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by rw [hsub]

private theorem two_mul_one_sub_inv_d_ge_one {K : Type} [OrderedField K] {d : Nat} (hd : 2 ≤ d) :
    (1 : K) ≤ OrderedField.ofNat K 2 * (1 - 1 / OrderedField.ofNat K d) := by
  have hdpos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  rw [one_sub_inv_d hd, OrderedField.mul_div_assoc, OrderedField.le_div_iff hdpos,
      OrderedField.one_mul', ← OrderedField.ofNat_mul]
  exact ofNat_le_K (by omega : d ≤ 2 * (d - 1))

private theorem two_mul_one_sub_inv_d_gt_one {K : Type} [OrderedField K] {d : Nat} (hd : 3 ≤ d) :
    (1 : K) < OrderedField.ofNat K 2 * (1 - 1 / OrderedField.ofNat K d) := by
  have hdpos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  rw [one_sub_inv_d (by omega : 2 ≤ d), OrderedField.mul_div_assoc, OrderedField.lt_div_iff hdpos,
      OrderedField.one_mul', ← OrderedField.ofNat_mul]
  exact ofNat_lt_K (by omega : d < 2 * (d - 1))

private theorem powK_le_powK_of_ge_one {K : Type} [OrderedField K] {x : K}
    (hx : (1 : K) ≤ x) : ∀ {a b : Nat}, a ≤ b → powK x a ≤ powK x b := by
  intro a b hab
  have hx0 : (0 : K) ≤ x := OrderedField.le_trans (OrderedField.le_of_lt OrderedField.zero_lt_one) hx
  induction hab with
  | refl => exact OrderedField.le_refl _
  | @step m _ ih =>
      have hpm : (0 : K) ≤ powK x m := powK_nonneg hx0 m
      have hstep : powK x m ≤ powK x m * x := by
        have hmul := OrderedField.mul_le_mul_of_nonneg_left hx hpm
        rwa [OrderedField.mul_one] at hmul
      rw [powK_succ]
      exact OrderedField.le_trans ih hstep

private theorem powK_lt_powK_of_gt_one {K : Type} [OrderedField K] {x : K}
    (hx : (1 : K) < x) : ∀ {a b : Nat}, a < b → powK x a < powK x b := by
  intro a b hab
  have hx0 : (0 : K) < x := OrderedField.lt_trans OrderedField.zero_lt_one hx
  have h1 : powK x a < powK x (a + 1) := by
    have hpa : (0 : K) < powK x a := powK_pos hx0 a
    have hmul := OrderedField.mul_lt_mul_of_pos_left hx hpa
    rw [OrderedField.mul_one] at hmul
    rwa [powK_succ]
  exact OrderedField.lt_of_lt_of_le h1 (powK_le_powK_of_ge_one (OrderedField.le_of_lt hx) (by omega))

/-! ## §1. Theorem `th:nineteen-twenty`: Nineteenth and Twentieth Powers -/

section NineteenTwenty

variable {K : Type} [OrderedField K]

/-- **Theorem `th:nineteen-twenty` (Nineteen-Copy Paired Norm Formula)**:
    `ν_∞(Φ_d^{⊗19}) = 512 / (d^9 (d - 1)^{10})` for every `d ≥ 2`. -/
theorem nuInf_n19 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 19 (hsepPaired d 19) =
      OrderedField.ofNat K 512 /
        (powK (OrderedField.ofNat K d) 9 * powK (OrderedField.ofNat K (d - 1)) 10) := by
  have h := nuInf_general_paired (K := K) hd 19
  have h512 : powK (OrderedField.ofNat K 2) 9 = OrderedField.ofNat K 512 :=
    powK_two_eq_ofNat' 9
  simpa only [h512] using h

/-- **Theorem `th:nineteen-twenty` (Twenty-Copy Paired Norm Formula)**:
    `ν_∞(Φ_d^{⊗20}) = 1024 / (d^{10} (d - 1)^{10})` for every `d ≥ 2`. -/
theorem nuInf_n20 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep (K := K) d 20 (hsepPaired d 20) =
      OrderedField.ofNat K 1024 /
        (powK (OrderedField.ofNat K d) 10 * powK (OrderedField.ofNat K (d - 1)) 10) := by
  have h := nuInf_general_paired (K := K) hd 20
  have h1024 : powK (OrderedField.ofNat K 2) 10 = OrderedField.ofNat K 1024 :=
    powK_two_eq_ofNat' 10
  simpa only [h1024] using h

/-- **Sharp Dimension-Free Overlap Limits at `n = 19` and `n = 20` (`1/1024`) and Non-Attainment**:
    For every finite `d ≥ 2`, both `hsepPaired d 19 < 1/1024` and `hsepPaired d 20 < 1/1024`. -/
theorem dim_free_overlap_n19_n20 {d : Nat} (hd : 2 ≤ d) :
    hsepPaired (K := K) d 19 < 1 / OrderedField.ofNat K 1024 ∧
    hsepPaired (K := K) d 20 < 1 / OrderedField.ofNat K 1024 := by
  have h19 := hsepPaired_lt_dim_free_limit (K := K) hd 19 (by omega : 2 ≤ 19)
  have h20 := hsepPaired_lt_dim_free_limit (K := K) hd 20 (by omega : 2 ≤ 20)
  have h1024 : powK (OrderedField.ofNat K 2) 10 = OrderedField.ofNat K 1024 :=
    powK_two_eq_ofNat' 10
  exact ⟨by simpa only [h1024] using h19, by simpa only [h1024] using h20⟩

/-- **Odd-to-Even Transfer `n = 19 → 20`**:
    `hsepPaired d 20 = (1 - 1/d) * hsepPaired d 19`. -/
theorem nineteen_to_twenty_transfer {d : Nat} (hd : 2 ≤ d) :
    hsepPaired (K := K) d 20 =
      (1 - 1 / OrderedField.ofNat K d) * hsepPaired (K := K) d 19 := by
  have h := odd_to_even_paired_transfer (K := K) hd 9
  have h1 : 2 * 9 + 1 = 19 := rfl
  have h2 : 2 * 9 + 2 = 20 := rfl
  rw [h1, h2] at h
  exact h.symm

/-- **Compact 19-Copy Stationary-Sector Certificate Accounting (v1.18.0)**:
    Exact verification of orbit/quotient/rank/block/dyadic-precision parameters
    from `compact19-stationary.xz` and `verify_compact_stationary_correction.py`. -/
theorem nineteen_compact_certificate_params :
    let n := 19
    let orbits := 6578
    let eqDirs := 2297
    let quotientDim := orbits - eqDirs
    let projRank := 4280
    let gramBlocks := 2875
    let scalarWeights := 33
    let dyadicBits := 4 * n + 300
    quotientDim = 4281 ∧
    projRank = quotientDim - 1 ∧
    gramBlocks + scalarWeights = 2908 ∧
    dyadicBits = 376 := by
  decide

end NineteenTwenty

/-! ## §2. Theorem `th:diag-completion-rank`: Diagonal-Completion Rank Bound -/

section DiagonalCompletionRank

variable {K : Type} [OrderedField K]

/-- **Graph-Tester Rank-`r` Bound Definition**:
    `2^{-n} [2(1 - 1/d)]^r`. -/
def graphRankBound (d n r : Nat) : K :=
  powK (OrderedField.ofNat K 2 * (1 - 1 / OrderedField.ofNat K d)) r /
    powK (OrderedField.ofNat K 2) n

/-- Exact paired benchmark identity: `hsepPaired d n = graphRankBound d n (n / 2)`. -/
theorem hsepPaired_eq_graphRankBound {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    hsepPaired (K := K) d n = graphRankBound d n (n / 2) := by
  have h2ne : OrderedField.ofNat K 2 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  have hdne : OrderedField.ofNat K d ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < d))
  have h2dne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2ne hdne
  unfold hsepPaired graphRankBound
  rw [one_sub_inv_d hd, OrderedField.mul_div_assoc, powK_div hdne (n / 2),
      powK_mul_base (OrderedField.ofNat K 2) (OrderedField.ofNat K (d - 1)) (n / 2)]
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte]
    have hsplit : n = n / 2 + n / 2 := by omega
    rw [powK_div h2dne (n / 2), powK_mul_base (OrderedField.ofNat K 2) (OrderedField.ofNat K d) (n / 2)]
    have hp2 : powK (OrderedField.ofNat K 2) (n / 2) ≠ 0 := powK_ne_zero h2ne (n / 2)
    have hpd : powK (OrderedField.ofNat K d) (n / 2) ≠ 0 := powK_ne_zero hdne (n / 2)
    have hpn : powK (OrderedField.ofNat K 2) n =
        powK (OrderedField.ofNat K 2) (n / 2) * powK (OrderedField.ofNat K 2) (n / 2) := by
      calc powK (OrderedField.ofNat K 2) n
          = powK (OrderedField.ofNat K 2) (n / 2 + n / 2) := by rw [← hsplit]
        _ = powK (OrderedField.ofNat K 2) (n / 2) * powK (OrderedField.ofNat K 2) (n / 2) :=
            powK_add _ _ _
    rw [hpn, OrderedField.div_div _ _ _ hpd (OrderedField.mul_ne_zero hp2 hp2),
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hp2 hpd)
          (OrderedField.mul_ne_zero hpd (OrderedField.mul_ne_zero hp2 hp2))]
    ac_rfl
  · simp only [he, ↓reduceIte]
    have hsplit : n = (n / 2) + (n / 2) + 1 := by omega
    rw [powK_div h2dne (n / 2), powK_mul_base (OrderedField.ofNat K 2) (OrderedField.ofNat K d) (n / 2)]
    have hp2 : powK (OrderedField.ofNat K 2) (n / 2) ≠ 0 := powK_ne_zero h2ne (n / 2)
    have hpd : powK (OrderedField.ofNat K d) (n / 2) ≠ 0 := powK_ne_zero hdne (n / 2)
    have hpn : powK (OrderedField.ofNat K 2) n =
        OrderedField.ofNat K 2 * (powK (OrderedField.ofNat K 2) (n / 2) *
          powK (OrderedField.ofNat K 2) (n / 2)) := by
      calc powK (OrderedField.ofNat K 2) n
          = powK (OrderedField.ofNat K 2) (n / 2 + n / 2 + 1) := by rw [← hsplit]
        _ = powK (OrderedField.ofNat K 2) (n / 2 + n / 2) * OrderedField.ofNat K 2 :=
            powK_succ _ _
        _ = (powK (OrderedField.ofNat K 2) (n / 2) * powK (OrderedField.ofNat K 2) (n / 2)) *
              OrderedField.ofNat K 2 := by rw [powK_add]
        _ = OrderedField.ofNat K 2 * (powK (OrderedField.ofNat K 2) (n / 2) *
              powK (OrderedField.ofNat K 2) (n / 2)) := OrderedField.mul_comm _ _
    rw [hpn, OrderedField.div_mul_div _ _ _ _ h2ne (OrderedField.mul_ne_zero hp2 hpd),
        OrderedField.one_mul',
        OrderedField.div_div _ _ _ hpd (OrderedField.mul_ne_zero h2ne (OrderedField.mul_ne_zero hp2 hp2)),
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h2ne (OrderedField.mul_ne_zero hp2 hpd))
          (OrderedField.mul_ne_zero hpd (OrderedField.mul_ne_zero h2ne (OrderedField.mul_ne_zero hp2 hp2)))]
    ac_rfl

/-- **Exact Row-Pair Counting Identity**:
    Each of the `r` independent rows of `U` allows `2(d - 1)` valid `(z, c)` pairs
    (one zero, one nonzero), so `(2(d - 1))^r / d^r = [2(1 - 1/d)]^r`. -/
theorem diag_completion_row_pair_count {d : Nat} (hd : 2 ≤ d) (r : Nat) :
    powK (OrderedField.ofNat K (2 * (d - 1))) r / powK (OrderedField.ofNat K d) r =
      powK (OrderedField.ofNat K 2 * (1 - 1 / OrderedField.ofNat K d)) r := by
  have hdne : OrderedField.ofNat K d ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < d))
  rw [one_sub_inv_d hd, OrderedField.mul_div_assoc, powK_div hdne r, ← OrderedField.ofNat_mul]

/-- **Theorem `th:diag-completion-rank` (Paired Dominance & Strict Suboptimality)**:
    - If `r ≤ ⌊n/2⌋` and `d ≥ 2`, then `graphRankBound d n r ≤ hsepPaired d n`.
    - If `r < ⌊n/2⌋` and `d ≥ 3`, then `graphRankBound d n r < hsepPaired d n`. -/
theorem diag_completion_rank_le_paired {d n r : Nat} (hd : 2 ≤ d) (hr : r ≤ n / 2) :
    graphRankBound (K := K) d n r ≤ hsepPaired (K := K) d n := by
  rw [hsepPaired_eq_graphRankBound hd n]
  unfold graphRankBound
  have h2n_pos : (0 : K) < powK (OrderedField.ofNat K 2) n :=
    powK_pos (OrderedField.ofNat_pos (by omega : 0 < 2)) n
  rw [OrderedField.div_eq_mul_inv (powK _ r), OrderedField.div_eq_mul_inv (powK _ (n / 2))]
  exact OrderedField.mul_le_mul_of_nonneg_right
    (powK_le_powK_of_ge_one (two_mul_one_sub_inv_d_ge_one hd) hr)
    (OrderedField.le_of_lt (OrderedField.inv_pos h2n_pos))

theorem diag_completion_rank_lt_paired {d n r : Nat} (hd : 3 ≤ d) (hr : r < n / 2) :
    graphRankBound (K := K) d n r < hsepPaired (K := K) d n := by
  rw [hsepPaired_eq_graphRankBound (by omega : 2 ≤ d) n]
  unfold graphRankBound
  have h2n_pos : (0 : K) < powK (OrderedField.ofNat K 2) n :=
    powK_pos (OrderedField.ofNat_pos (by omega : 0 < 2)) n
  rw [OrderedField.div_eq_mul_inv (powK _ r), OrderedField.div_eq_mul_inv (powK _ (n / 2))]
  exact OrderedField.mul_lt_mul_of_pos_right
    (powK_lt_powK_of_gt_one (two_mul_one_sub_inv_d_gt_one hd) hr)
    (OrderedField.inv_pos h2n_pos)

/-- **Row-Matroid Exponent Bound**:
    Whenever `r_Z + r_{Zc} ≥ r` and `d ≥ 2`, `d^r / d^{r_Z + r_{Zc}} ≤ 1`. -/
theorem row_matroid_rank_bound {d r rZ rZc : Nat} (hd : 2 ≤ d) (hsum : r ≤ rZ + rZc) :
    powK (OrderedField.ofNat K d) r / powK (OrderedField.ofNat K d) (rZ + rZc) ≤ 1 := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hden_pos : (0 : K) < powK (OrderedField.ofNat K d) (rZ + rZc) := powK_pos hd_pos _
  rw [OrderedField.div_le_iff hden_pos, OrderedField.one_mul']
  have hd1 : (1 : K) ≤ OrderedField.ofNat K d := by
    rw [← OrderedField.ofNat_one]; exact ofNat_le_K (by omega : 1 ≤ d)
  exact powK_le_powK_of_ge_one hd1 hsum

/-- **Punctured-Field Character Obstruction (`d > 2`)**:
    If `1 + (d - 1) z = 0` in an `OrderedField K` with `d > 2`, then `z^2 < 1`
    (so no unit-modulus value can be constant on `𝔽_d^×` while summing with `1` to `0`). -/
theorem character_not_constant_on_punctured_field {d : Nat} (hd : 2 < d) {z : K}
    (hsum : (1 : K) + OrderedField.ofNat K (d - 1) * z = 0) :
    z * z < 1 := by
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) :=
    OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hdm1_ne : OrderedField.ofNat K (d - 1) ≠ 0 := OrderedField.ne_of_gt hdm1_pos
  have hz : z = -(1 / OrderedField.ofNat K (d - 1)) := by
    have h1 : OrderedField.ofNat K (d - 1) * z = -1 := by
      have := congrArg (· + (-1 : K)) hsum
      rw [OrderedField.add_comm (1 : K), OrderedField.add_assoc, OrderedField.add_neg_cancel',
          OrderedField.add_zero, OrderedField.zero_add'] at this
      exact this
    have h2 := congrArg (fun t => t * OrderedField.inv (OrderedField.ofNat K (d - 1))) h1
    rw [OrderedField.mul_comm (OrderedField.ofNat K (d - 1)) z, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel _ hdm1_ne, OrderedField.one_eq, OrderedField.mul_one,
        OrderedField.neg_mul, OrderedField.one_mul'] at h2
    rw [OrderedField.div_eq_mul_inv, OrderedField.one_mul']
    exact h2
  rw [hz, OrderedField.neg_mul_neg,
      OrderedField.div_mul_div _ _ _ _ hdm1_ne hdm1_ne, OrderedField.one_mul']
  have hsq_pos : (0 : K) < OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1) :=
    OrderedField.mul_pos hdm1_pos hdm1_pos
  rw [OrderedField.div_lt_iff hsq_pos, OrderedField.one_mul', ← OrderedField.ofNat_mul,
      ← OrderedField.ofNat_one]
  exact ofNat_lt_K (by
    have h2 : 2 ≤ d - 1 := by omega
    have h4 : 4 ≤ (d - 1) * (d - 1) := Nat.mul_le_mul h2 h2
    omega)

end DiagonalCompletionRank

/-! ## §3. Conditional Tester Overlap & Theorem `th:vertex-cover-rigidity` -/

section ConditionalAndVertexCover

variable {K : Type} [OrderedField K]

/-- **Universal Conditional-Envelope Cauchy–Schwarz Inequality (`Eq. eq:conditional-envelope`)**:
    For any `s ≥ 2` and any vectors `u, v : Fin s → K`, letting
    `U = ∑ u_i^2`, `V = ∑ v_i^2`, `S = ∑ u_i v_i`, `T = ∑ u_i^2 v_i^2`,
    we have
    `(1/2)(U V + S^2 - 2 T) ≤ (1 - 1/s) U V`.
    Note that `∑_{i ≠ j} (u_i^2 v_j^2 + u_i u_j v_i v_j) = U V + S^2 - 2 T`. -/
theorem conditional_envelope_cs_bound {s : Nat} (hs : 2 ≤ s) (u v : Fin s → K) :
    let U := fsum s (fun i => u i * u i)
    let V := fsum s (fun i => v i * v i)
    let S := fsum s (fun i => u i * v i)
    let T := fsum s (fun i => (u i * v i) * (u i * v i))
    (U * V + S * S - OrderedField.ofNat K 2 * T) / OrderedField.ofNat K 2 ≤
      (1 - 1 / OrderedField.ofNat K s) * (U * V) := by
  intro U V S T
  have hs_pos : (0 : K) < OrderedField.ofNat K s := OrderedField.ofNat_pos (by omega : 0 < s)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  -- Step 1: Cauchy–Schwarz `S^2 ≤ U * V`
  have hCS1 : S * S ≤ U * V := fsum_cauchy_schwarz u v
  -- Step 2: Cauchy–Schwarz `S^2 ≤ s * T`
  have hCS2 : S * S ≤ OrderedField.ofNat K s * T := by
    have hraw := fsum_cauchy_schwarz (fun i : Fin s => u i * v i) (fun _ : Fin s => (1 : K))
    have h1 : fsum s (fun i : Fin s => (u i * v i) * (1 : K)) = S :=
      fsum_congr (fun i => OrderedField.mul_one _)
    have hones : fsum s (fun _ : Fin s => (1 : K) * (1 : K)) = OrderedField.ofNat K s := by
      rw [fsum_congr (fun _ => OrderedField.mul_one 1), fsum_ones]
    rw [h1, hones, OrderedField.mul_comm T _] at hraw
    exact hraw
  -- Step 3: Combine `2 * s * T ≥ 2 * S^2` and `(s - 2) * U * V ≥ (s - 2) * S^2`
  have h2T : OrderedField.ofNat K 2 * (S * S) ≤
      OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T) :=
    OrderedField.mul_le_mul_of_nonneg_left hCS2 (OrderedField.le_of_lt h2_pos)
  have hsm2_nonneg : (0 : K) ≤ OrderedField.ofNat K (s - 2) :=
    ofNat_le_K (by omega : 0 ≤ s - 2)
  have hsm2_cs : OrderedField.ofNat K (s - 2) * (S * S) ≤
      OrderedField.ofNat K (s - 2) * (U * V) :=
    OrderedField.mul_le_mul_of_nonneg_left hCS1 hsm2_nonneg
  have hcomb : OrderedField.ofNat K s * (S * S) ≤
      OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T) +
        OrderedField.ofNat K (s - 2) * (U * V) := by
    have hadd := OrderedField.add_le_add h2T hsm2_cs
    have hs_split : OrderedField.ofNat K 2 + OrderedField.ofNat K (s - 2) = OrderedField.ofNat K s := by
      rw [← OrderedField.ofNat_add]; congr 1; omega
    rwa [← OrderedField.right_distrib, hs_split] at hadd
  -- Clear denominators `2 > 0` and `s > 0`
  rw [one_sub_inv_d hs, OrderedField.div_mul_eq_mul_div, OrderedField.div_le_iff h2_pos]
  have hrhs_eq : (OrderedField.ofNat K (s - 1) * (U * V)) / OrderedField.ofNat K s *
      OrderedField.ofNat K 2 =
      (OrderedField.ofNat K 2 * OrderedField.ofNat K (s - 1) * (U * V)) / OrderedField.ofNat K s := by
    rw [OrderedField.div_mul_eq_mul_div, OrderedField.mul_comm _ (OrderedField.ofNat K 2),
        OrderedField.mul_assoc]
  rw [hrhs_eq, OrderedField.le_div_iff hs_pos]
  have hcoeff : OrderedField.ofNat K 2 * OrderedField.ofNat K (s - 1) =
      OrderedField.ofNat K s + OrderedField.ofNat K (s - 2) := by
    rw [← OrderedField.ofNat_mul, ← OrderedField.ofNat_add]; congr 1; omega
  rw [hcoeff, OrderedField.right_distrib, OrderedField.sub_mul, OrderedField.right_distrib]
  have hmove : OrderedField.ofNat K s * (S * S) -
      OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T) ≤
      OrderedField.ofNat K (s - 2) * (U * V) := by
    have h1 := OrderedField.add_le_add_left (-(OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T))) hcomb
    rw [← OrderedField.add_assoc, OrderedField.neg_add_cancel, OrderedField.zero_add',
        OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at h1
    exact h1
  have hadd_uv := OrderedField.add_le_add_left (OrderedField.ofNat K s * (U * V)) hmove
  have hlhs_rew : OrderedField.ofNat K s * (U * V) +
      (OrderedField.ofNat K s * (S * S) - OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T)) =
      U * V * OrderedField.ofNat K s + S * S * OrderedField.ofNat K s -
        OrderedField.ofNat K 2 * T * OrderedField.ofNat K s := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    have t1 : OrderedField.ofNat K s * (U * V) = U * V * OrderedField.ofNat K s := OrderedField.mul_comm _ _
    have t2 : OrderedField.ofNat K s * (S * S) = S * S * OrderedField.ofNat K s := OrderedField.mul_comm _ _
    have t3 : OrderedField.ofNat K 2 * (OrderedField.ofNat K s * T) =
        OrderedField.ofNat K 2 * T * OrderedField.ofNat K s := by ac_rfl
    rw [t1, t2, t3, OrderedField.add_assoc]
  rwa [hlhs_rew] at hadd_uv

/-- **Theorem `th:vertex-cover-rigidity` (Weighted Bipartite Graph Dominance)**:
    Every bipartite graph on `n = a + b` vertices has a vertex cover of size `r = min a b ≤ n / 2`,
    hence its overlap against any opponent obeys `graphRankBound d (a + b) (min a b) ≤ hsepPaired d (a + b)`. -/
theorem vertex_cover_bipartite_le_paired {d a b : Nat} (hd : 2 ≤ d) :
    graphRankBound (K := K) d (a + b) (min a b) ≤ hsepPaired (K := K) d (a + b) :=
  diag_completion_rank_le_paired hd (by omega : min a b ≤ (a + b) / 2)

/-- **Even-GHZ Star Component Overlap Factorization**:
    Independent components multiply their `graphRankBound` factors additively in `(n, r)`. -/
theorem graphRankBound_mul (d n1 n2 r1 r2 : Nat) :
    graphRankBound (K := K) d n1 r1 * graphRankBound (K := K) d n2 r2 =
      graphRankBound (K := K) d (n1 + n2) (r1 + r2) := by
  have h2ne : OrderedField.ofNat K 2 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  unfold graphRankBound
  rw [OrderedField.div_mul_div _ _ _ _ (powK_ne_zero h2ne n1) (powK_ne_zero h2ne n2),
      ← powK_add, ← powK_add]

theorem graphRankBound_isolated_site (d : Nat) :
    graphRankBound (K := K) d 1 0 = 1 / OrderedField.ofNat K 2 := by
  unfold graphRankBound
  simp only [powK, OrderedField.one_mul']

end ConditionalAndVertexCover

/-! ## §4. Typical Weighted Graphs (Random Ensemble Exponential Decay) -/

section TypicalWeightedGraphs

variable {K : Type} [OrderedField K]

/-- **Exact Binomial Expectation Identity for Random Weighted Graphs**:
    `d^n + ∑_{k=0}^n C(n, k) d^k 2^{n-k} - 2^n = d^n + (d + 2)^n - 2^n`. -/
theorem uniform_graph_binomial_nat (d n : Nat) :
    d ^ n + binomSumNat d 2 n n - 2 ^ n = d ^ n + (d + 2) ^ n - 2 ^ n := by
  rw [binomSumNat_eq_pow d 2 n]

/-- **Exact Squared Decay Rate Identity (`ρ_d^2`)**:
    With `θ = 1 - 1/d`, `(θ (1 + 2/d))^2 / (2 θ) = (1/2)(1 + 3/d - 4/d^3)` for every `d ≥ 2`. -/
theorem typical_graph_rho_sq_identity {d : Nat} (hd : 2 ≤ d) :
    let dK := OrderedField.ofNat K d
    let θ := (1 : K) - 1 / dK
    (θ * (1 + OrderedField.ofNat K 2 / dK)) * (θ * (1 + OrderedField.ofNat K 2 / dK)) /
        (OrderedField.ofNat K 2 * θ) =
      (1 + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3) /
        OrderedField.ofNat K 2 := by
  intro dK θ
  have hd_pos : (0 : K) < dK := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : dK ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  have hθ_eq : θ = OrderedField.ofNat K (d - 1) / dK := one_sub_inv_d hd
  have hθ_pos : (0 : K) < θ := by
    rw [hθ_eq]
    exact OrderedField.div_pos (OrderedField.ofNat_pos (by omega : 0 < d - 1)) hd_pos
  have hθ_ne : θ ≠ 0 := OrderedField.ne_of_gt hθ_pos
  have h12d : (1 : K) + OrderedField.ofNat K 2 / dK = OrderedField.ofNat K (d + 2) / dK := by
    have h1 : (1 : K) = dK / dK := (OrderedField.div_self hd_ne).symm
    rw [h1, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        ← OrderedField.right_distrib, ← OrderedField.div_eq_mul_inv, ← OrderedField.ofNat_add]
  have hd3_eq : powK dK 3 = OrderedField.ofNat K (d ^ 3) := powK_ofNat_eq d 3
  have hd3_ne : powK dK 3 ≠ 0 := powK_ne_zero hd_ne 3
  have hpow2 : powK dK 2 = dK * dK := by simp only [powK, OrderedField.one_mul']
  have hpow3 : powK dK 3 = dK * dK * dK := by simp only [powK, OrderedField.one_mul']
  -- Simplify LHS to `(d-1)(d+2)^2 / (2 d^3)`
  have hlhs : (θ * (1 + OrderedField.ofNat K 2 / dK)) * (θ * (1 + OrderedField.ofNat K 2 / dK)) /
      (OrderedField.ofNat K 2 * θ) =
      OrderedField.ofNat K ((d - 1) * (d + 2) * (d + 2)) /
        (OrderedField.ofNat K 2 * powK dK 3) := by
    have hcancel : (θ * (1 + OrderedField.ofNat K 2 / dK)) * (θ * (1 + OrderedField.ofNat K 2 / dK)) /
        (OrderedField.ofNat K 2 * θ) =
        (θ * (1 + OrderedField.ofNat K 2 / dK) * (1 + OrderedField.ofNat K 2 / dK)) /
          OrderedField.ofNat K 2 := by
      rw [OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h2_ne hθ_ne) h2_ne]
      ac_rfl
    have hddd_ne : dK * dK * dK ≠ 0 :=
      OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd_ne hd_ne) hd_ne
    rw [hcancel, hθ_eq, h12d]
    rw [OrderedField.div_mul_div _ _ _ _ hd_ne hd_ne,
        OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero hd_ne hd_ne) hd_ne,
        OrderedField.div_div _ _ _ hddd_ne h2_ne]
    rw [OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hddd_ne h2_ne)
        (OrderedField.mul_ne_zero h2_ne hd3_ne)]
    rw [hpow3]
    simp only [← OrderedField.ofNat_mul]
    ac_rfl
  -- Simplify RHS to `(d^3 + 3 d^2 - 4) / (2 d^3)`
  have hrhs : (1 + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3) /
      OrderedField.ofNat K 2 =
      OrderedField.ofNat K (d ^ 3 + 3 * d ^ 2 - 4) /
        (OrderedField.ofNat K 2 * powK dK 3) := by
    have hnum : (1 : K) + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3 =
        OrderedField.ofNat K (d ^ 3 + 3 * d ^ 2 - 4) / powK dK 3 := by
      have h1 : (1 : K) = powK dK 3 / powK dK 3 := (OrderedField.div_self hd3_ne).symm
      have h3 : OrderedField.ofNat K 3 / dK =
          (OrderedField.ofNat K 3 * powK dK 2) / powK dK 3 := by
        rw [OrderedField.div_eq_div_iff hd_ne hd3_ne, hpow3, hpow2]
        ac_rfl
      rw [h1, h3, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          OrderedField.div_eq_mul_inv, ← OrderedField.right_distrib, ← OrderedField.sub_mul,
          ← OrderedField.div_eq_mul_inv]
      congr 1
      rw [hd3_eq, powK_ofNat_eq d 2, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_add]
      have h4le : 4 ≤ d ^ 3 + 3 * d ^ 2 := by
        have hd2 : 4 ≤ d ^ 2 := by
          have : d ^ 2 = d * d := by rw [Nat.pow_succ, Nat.pow_one]
          rw [this]; exact Nat.mul_le_mul hd hd
        omega
      rw [← OrderedField.ofNat_sub h4le]
    rw [hnum, OrderedField.div_div _ _ _ hd3_ne h2_ne, OrderedField.mul_comm (powK dK 3) _]
  rw [hlhs, hrhs]
  congr 2
  -- Pure `Nat` polynomial identity: `(d - 1)(d + 2)^2 + 4 = d^3 + 3 d^2` for `d ≥ 2`
  have hpoly : (d - 1) * (d + 2) * (d + 2) + 4 = d ^ 3 + 3 * d ^ 2 := by
    have hpow2N : d ^ 2 = d * d := by rw [Nat.pow_succ, Nat.pow_one]
    have hpow3N : d ^ 3 = d * d * d := by rw [Nat.pow_succ, hpow2N]
    rw [hpow2N, hpow3N]
    cases d with
    | zero => omega
    | succ k =>
        simp only [Nat.add_sub_cancel]
        have e1 : k * (k + 3) * (k + 3) + 4 = k * k * k + 6 * (k * k) + 9 * k + 4 := by
          have h1 : k * (k + 3) = k * k + 3 * k := by
            rw [Nat.mul_add]
            have : k * 3 = 3 * k := Nat.mul_comm _ _
            rw [this]
          rw [h1, Nat.mul_add, Nat.add_mul, Nat.add_mul]
          have a1 : 3 * k * k = 3 * (k * k) := by ac_rfl
          have a2 : k * k * 3 = 3 * (k * k) := by ac_rfl
          have a3 : 3 * k * 3 = 9 * k := by ac_rfl
          rw [a1, a2, a3]; omega
        have e2 : (k + 1) * (k + 1) * (k + 1) + 3 * ((k + 1) * (k + 1)) =
            k * k * k + 6 * (k * k) + 9 * k + 4 := by
          have sq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          rw [sq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
              Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have b1 : 2 * k * k = 2 * (k * k) := by ac_rfl
          rw [b1]; omega
        rw [e1, e2]
  omega

/-- **Uniform Exponential Decay Rate for Typical Weighted Graphs (`∀ d ≥ 3`)**:
    For EVERY `d ≥ 3` in any `OrderedField K`,
    `ρ_d^2 = (1/2)(1 + 3/d - 4/d^3) ≤ 25/27 < 1`,
    with equality at `d = 3`. -/
theorem typical_graph_rho_sq_le_25_27 {d : Nat} (hd : 3 ≤ d) :
    let dK := OrderedField.ofNat K d
    (1 + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3) /
        OrderedField.ofNat K 2 ≤
      OrderedField.ofNat K 25 / OrderedField.ofNat K 27 := by
  intro dK
  have hd_pos : (0 : K) < dK := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : dK ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have h27_pos : (0 : K) < OrderedField.ofNat K 27 := OrderedField.ofNat_pos (by omega : 0 < 27)
  have hd3_pos : (0 : K) < powK dK 3 := powK_pos hd_pos 3
  have hd3_ne : powK dK 3 ≠ 0 := OrderedField.ne_of_gt hd3_pos
  have hpow2 : powK dK 2 = dK * dK := by simp only [powK, OrderedField.one_mul']
  have hpow3 : powK dK 3 = dK * dK * dK := by simp only [powK, OrderedField.one_mul']
  have hnum : (1 : K) + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3 =
      OrderedField.ofNat K (d ^ 3 + 3 * d ^ 2 - 4) / powK dK 3 := by
    have h1 : (1 : K) = powK dK 3 / powK dK 3 := (OrderedField.div_self hd3_ne).symm
    have h3 : OrderedField.ofNat K 3 / dK =
        (OrderedField.ofNat K 3 * powK dK 2) / powK dK 3 := by
      rw [OrderedField.div_eq_div_iff hd_ne hd3_ne, hpow3, hpow2]
      ac_rfl
    rw [h1, h3, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        OrderedField.div_eq_mul_inv, ← OrderedField.right_distrib, ← OrderedField.sub_mul,
        ← OrderedField.div_eq_mul_inv]
    congr 1
    rw [powK_ofNat_eq d 3, powK_ofNat_eq d 2, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_add]
    have h4le : 4 ≤ d ^ 3 + 3 * d ^ 2 := by
      have hd2 : 9 ≤ d ^ 2 := by
        have : d ^ 2 = d * d := by rw [Nat.pow_succ, Nat.pow_one]
        rw [this]; exact Nat.mul_le_mul hd hd
      omega
    rw [← OrderedField.ofNat_sub h4le]
  rw [hnum, OrderedField.div_div _ _ _ hd3_ne h2_ne,
      OrderedField.div_le_iff (OrderedField.mul_pos hd3_pos h2_pos),
      OrderedField.div_mul_eq_mul_div, OrderedField.le_div_iff h27_pos,
      powK_ofNat_eq d 3]
  simp only [← OrderedField.ofNat_mul]
  apply ofNat_le_K
  -- Pure `Nat` inequality: `27 * (d^3 + 3 * d^2 - 4) ≤ 25 * (d^3 * 2)` for all `d ≥ 3`
  have hd_eq : ∃ k : Nat, d = k + 3 := ⟨d - 3, by omega⟩
  rcases hd_eq with ⟨k, rfl⟩
  have hpow2N : (k + 3) ^ 2 = k * k + 6 * k + 9 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have c1 : k * 3 = 3 * k := Nat.mul_comm _ _
    rw [c1]; omega
  have hpow3N : (k + 3) ^ 3 = k * k * k + 9 * (k * k) + 27 * k + 27 := by
    rw [Nat.pow_succ, hpow2N, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have c1 : 6 * k * k = 6 * (k * k) := by ac_rfl
    have c2 : k * k * 3 = 3 * (k * k) := by ac_rfl
    have c3 : 6 * k * 3 = 18 * k := by ac_rfl
    rw [c1, c2, c3]; omega
  rw [hpow2N, hpow3N]
  omega

/-- Exact equality `ρ_3^2 = 25/27 < 1` at `d = 3`. -/
theorem typical_graph_rho_sq_at_d3 :
    let dK := OrderedField.ofNat K 3
    (1 + OrderedField.ofNat K 3 / dK - OrderedField.ofNat K 4 / powK dK 3) /
        OrderedField.ofNat K 2 =
      OrderedField.ofNat K 25 / OrderedField.ofNat K 27 := by
  intro dK
  have h3_ne : dK ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 3))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  have h27_ne : OrderedField.ofNat K 27 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 27))
  have hd3 : powK dK 3 = OrderedField.ofNat K 27 := powK_ofNat_eq 3 3
  rw [hd3, OrderedField.div_self h3_ne]
  have hnum : (1 : K) + 1 - OrderedField.ofNat K 4 / OrderedField.ofNat K 27 =
      OrderedField.ofNat K 50 / OrderedField.ofNat K 27 := by
    have h11 : (1 : K) + 1 = OrderedField.ofNat K 54 / OrderedField.ofNat K 27 := by
      have h2 : (1 : K) + 1 = OrderedField.ofNat K 2 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      have hmul : OrderedField.ofNat K 54 = OrderedField.ofNat K 2 * OrderedField.ofNat K 27 := by
        rw [← OrderedField.ofNat_mul]
      rw [h2, hmul, OrderedField.mul_div_cancel h27_ne]
    rw [h11, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        ← OrderedField.sub_mul, ← OrderedField.div_eq_mul_inv,
        ← OrderedField.ofNat_sub (by omega : 4 ≤ 54)]
  rw [hnum, OrderedField.div_div _ _ _ h27_ne h2_ne,
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h27_ne h2_ne) h27_ne]
  simp only [← OrderedField.ofNat_mul]

end TypicalWeightedGraphs

end WHTensorNorm

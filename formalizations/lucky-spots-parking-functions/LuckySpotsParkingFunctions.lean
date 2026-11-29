import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Lucky Spots in Parking Functions: Complete Resolution of Conjecture 13 and Question 15
# of Butler–Hadaway–Lenius–Martens–Moats (*J. Integer Sequences* 29, 2026)

This module formalizes our complete resolution of Conjecture 13 and Question 15 of
Butler, Hadaway, Lenius, Martens, and Moats (*J. Integer Sequences* 29 (2026), Article 26.1.1).
-/

namespace LuckySpotsParkingFunctions

open Finset BigOperators

/-! ## Section 1: Forward Differences and Abel's Binomial Theorem -/

/-- The `n`-th alternating binomial sum of `(a + k)^d` vanishes whenever `d < n`. -/
lemma alternating_binomial_pow_eq_zero (n : ℕ) :
    ∀ (d : ℕ), d < n → ∀ (a : ℚ),
      ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose k : ℚ) * (a + k) ^ d = 0 := by
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd a
    -- Use `C(n+1, k) = C(n, k) + C(n, k-1)` to rewrite as a difference of two `n`-th differences:
    -- `∑_{k=0}^n (-1)^(n-k) C(n,k) ((a+k+1)^d - (a+k)^d)`!
    have hsplit : ∑ k ∈ range (n + 2), ((-1 : ℚ) ^ (n + 1 - k)) * ((n + 1).choose k : ℚ) * (a + k) ^ d =
        ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose k : ℚ) * ((a + (k + 1 : ℕ)) ^ d - (a + k) ^ d) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.cast_zero, add_zero, mul_one]
      have h1 : ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n + 1 - (k + 1))) * ((n + 1).choose (k + 1) : ℚ) * (a + (k + 1 : ℕ)) ^ d =
          ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose k : ℚ) * (a + (k + 1 : ℕ)) ^ d +
          ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose (k + 1) : ℚ) * (a + (k + 1 : ℕ)) ^ d := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [h1]
      -- Reindex the second sum `∑_{k=0}^n (-1)^(n-k) C(n, k+1) (a + k + 1)^d`:
      -- its `k = n` term is `0` since `C(n, n+1) = 0`, and shifting `k + 1 ↦ k'` gives
      -- `- ∑_{k'=1}^n (-1)^(n-k') C(n, k') (a + k')^d`!
      have h2 : ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose (k + 1) : ℚ) * (a + (k + 1 : ℕ)) ^ d +
          (-1 : ℚ) ^ (n + 1) * a ^ d =
          - ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (n - k)) * (n.choose k : ℚ) * (a + k) ^ d := by
        rw [sum_range_succ]
        have hzero : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [hzero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.cast_zero, add_zero, mul_one, neg_add]
        have hneg : (-1 : ℚ) ^ (n + 1) * a ^ d = -((-1 : ℚ) ^ n * a ^ d) := by rw [pow_succ]; ring
        rw [hneg]
        congr 1
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun k hk => ?_
        have hkn : k < n := mem_range.mp hk
        have hpow : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ (n - (k + 1))) := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hpow]; ring
      calc (∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose k) * (a + ↑(k + 1)) ^ d +
            ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose (k + 1)) * (a + ↑(k + 1)) ^ d) +
            (-1 : ℚ) ^ (n + 1) * a ^ d
          = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose k) * (a + ↑(k + 1)) ^ d +
            (∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose (k + 1)) * (a + ↑(k + 1)) ^ d +
              (-1 : ℚ) ^ (n + 1) * a ^ d) := by ring
        _ = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose k) * (a + ↑(k + 1)) ^ d -
            ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose k) * (a + ↑k) ^ d := by rw [h2]; ring
        _ = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ↑(n.choose k) * ((a + ↑(k + 1)) ^ d - (a + ↑k) ^ d) := by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun k _ => by ring
    rw [hsplit]
    -- Expand `(a + k + 1)^d - (a + k)^d = ∑_{j=0}^{d-1} C(d, j) * (a + k)^j`
    have hexp : ∀ k : ℕ, (a + (k + 1 : ℕ)) ^ d - (a + k) ^ d =
        ∑ j ∈ range d, (d.choose j : ℚ) * (a + k) ^ j := by
      intro k
      have h1 : a + (k + 1 : ℕ) = (a + k) + 1 := by push_cast; ring
      rw [h1, add_pow, sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    have hjd : j < d := mem_range.mp hj
    have hmul : ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * ((d.choose j : ℚ) * (a + k) ^ j) =
        (d.choose j : ℚ) * ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (a + k) ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    rw [hmul, ih j (by omega) a, mul_zero]

/-- Abel's Binomial Theorem, Form I (polynomial version in `Polynomial ℚ`):
for all `m : ℕ` and `a : ℚ` with `a ≠ 0` and `∀ k ≤ m, a + k ≠ 0`,
`∑_{k=0}^m C(m, k) * a * (a + k)^(k - 1) * (X + (m - k))^(m - k) = (X + a + m)^m`. -/
theorem abel_poly_I (m : ℕ) :
    ∀ (a : ℚ), a ≠ 0 → (∀ k ≤ m, a + k ≠ 0) →
      ∑ k ∈ range (m + 1), Polynomial.C ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
        (Polynomial.X + Polynomial.C ((m - k : ℕ) : ℚ)) ^ (m - k) =
      (Polynomial.X + Polynomial.C (a + m)) ^ m := by
  induction m with
  | zero =>
    intro a ha _
    simp; rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  | succ m ih =>
    intro a ha hak
    set P : Polynomial ℚ :=
      ∑ k ∈ range (m + 2), Polynomial.C (((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
        (Polynomial.X + Polynomial.C ((m + 1 - k : ℕ) : ℚ)) ^ (m + 1 - k)
    set Q : Polynomial ℚ := (Polynomial.X + Polynomial.C (a + (m + 1 : ℕ))) ^ (m + 1)
    -- Step 1: `derivative P = derivative Q`!
    have hderiv : Polynomial.derivative P = Polynomial.derivative Q := by
      have hQ : Polynomial.derivative Q =
          Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.X + Polynomial.C (a + (m + 1 : ℕ))) ^ m := by
        dsimp [Q]
        rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
          Polynomial.derivative_C, add_zero, mul_one, Polynomial.C_eq_natCast, Nat.add_sub_cancel]
      have hP : Polynomial.derivative P =
          Polynomial.C ((m + 1 : ℕ) : ℚ) *
          (∑ k ∈ range (m + 1), Polynomial.C ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
            (Polynomial.X + Polynomial.C ((m - k : ℕ) : ℚ)) ^ (m - k)).comp (Polynomial.X + 1) := by
        dsimp [P]
        rw [map_sum, sum_range_succ]
        have hlast : Polynomial.derivative (Polynomial.C (((m + 1).choose (m + 1) : ℚ) * a *
            (a + (m + 1 : ℕ)) ^ (((m + 1 : ℕ) : ℤ) - 1)) *
            (Polynomial.X + Polynomial.C ((m + 1 - (m + 1) : ℕ) : ℚ)) ^ (m + 1 - (m + 1))) = 0 := by
          rw [Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C]
        rw [hlast, add_zero, Polynomial.sum_comp, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := by have := mem_range.mp hk; omega
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        have hchoose : ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by
          have hnat : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
            have := Nat.choose_mul_succ_eq m k
            -- Actually `Nat.succ_mul_choose_eq` or `Nat.choose_succ_right_eq`
            have h1 := Nat.choose_symm_add (a := k) (b := m + 1 - k)
            have h2 : (m + 1) * m.choose k = (m + 1 - k) * (m + 1).choose k := by
              have h3 := Nat.add_one_mul_choose_eq m (m - k)
              have h4 : m.choose (m - k) = m.choose k := Nat.choose_symm hkm
              have h5 : (m + 1).choose (m - k + 1) = (m + 1).choose k := by
                have hsym := Nat.choose_symm (n := m + 1) (k := m - k + 1) (by omega)
                rw [show m + 1 - (m - k + 1) = k by omega] at hsym; exact hsym.symm
              rw [h4, h5, show m - k + 1 = m + 1 - k by omega] at h3
              linarith
            linarith
          exact_mod_cast hnat
        rw [hsub, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
        have hX : Polynomial.X + 1 + Polynomial.C ((m - k : ℕ) : ℚ) =
            Polynomial.X + Polynomial.C (((m - k + 1 : ℕ) : ℚ)) := by
          rw [← Polynomial.C_1, add_assoc, ← map_add]; congr 2; push_cast; ring
        rw [hX]
        have hC : Polynomial.C (((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
            (((m - k + 1 : ℕ) : Polynomial ℚ)) =
            Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.C ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) := by
          rw [← Polynomial.C_eq_natCast, ← map_mul, ← map_mul]
          congr 1
          rw [← hsub]
          calc ((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) * ((m + 1 - k : ℕ) : ℚ)
              = (((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ)) * (a * (a + k) ^ ((k : ℤ) - 1)) := by ring
            _ = (((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ)) * (a * (a + k) ^ ((k : ℤ) - 1)) := by rw [hchoose]
            _ = ((m + 1 : ℕ) : ℚ) * ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) := by ring
        calc Polynomial.C (((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
              (((m - k + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X + Polynomial.C ((m - k + 1 : ℕ) : ℚ)) ^ (m - k))
            = (Polynomial.C (((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
                ((m - k + 1 : ℕ) : Polynomial ℚ)) * (Polynomial.X + Polynomial.C ((m - k + 1 : ℕ) : ℚ)) ^ (m - k) := by ring
          _ = (Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.C ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1))) *
                (Polynomial.X + Polynomial.C ((m - k + 1 : ℕ) : ℚ)) ^ (m - k) := by rw [hC]
          _ = Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.C ((m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
                (Polynomial.X + Polynomial.C ((m - k + 1 : ℕ) : ℚ)) ^ (m - k)) := by ring
      rw [hP, ih a ha (fun k hk => hak k (by omega)), hQ]
      rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      congr 2
      rw [← Polynomial.C_1, add_assoc, ← map_add]
      congr 2; push_cast; ring
    -- Step 2: `P.eval (-(a + m + 1)) = Q.eval (-(a + m + 1)) = 0`!
    have heval : P.eval (-(a + (m + 1 : ℕ))) = Q.eval (-(a + (m + 1 : ℕ))) := by
      have hQ0 : Q.eval (-(a + (m + 1 : ℕ))) = 0 := by
        dsimp [Q]; simp [Polynomial.eval_pow, Polynomial.eval_add]
      rw [hQ0]
      dsimp [P]
      rw [Polynomial.eval_finsetSum]
      have hterm : ∀ k ∈ range (m + 2),
          (Polynomial.C (((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1)) *
            (Polynomial.X + Polynomial.C ((m + 1 - k : ℕ) : ℚ)) ^ (m + 1 - k)).eval (-(a + (m + 1 : ℕ))) =
          a * (((-1 : ℚ) ^ (m + 1 - k)) * ((m + 1).choose k : ℚ) * (a + k) ^ m) := by
        intro k hk
        have hkm : k ≤ m + 1 := by have := mem_range.mp hk; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]
        have hbase : -(a + (m + 1 : ℕ)) + ((m + 1 - k : ℕ) : ℚ) = -(a + k) := by
          have : ((m + 1 - k : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) - (k : ℚ) := by
            rw [Nat.cast_sub hkm]
          rw [this]; ring
        rw [hbase, neg_eq_neg_one_mul, mul_pow]
        have hpow : (a + k) ^ ((k : ℤ) - 1) * (a + k) ^ (m + 1 - k) = (a + k) ^ m := by
          have hne : a + k ≠ 0 := hak k hkm
          rw [← zpow_natCast (a + k) (m + 1 - k), ← zpow_add₀ hne]
          have hexp : ((k : ℤ) - 1) + ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) := by omega
          rw [hexp, zpow_natCast]
        calc ((m + 1).choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) * ((-1 : ℚ) ^ (m + 1 - k) * (a + k) ^ (m + 1 - k))
            = a * ((-1 : ℚ) ^ (m + 1 - k) * ((m + 1).choose k : ℚ) * ((a + k) ^ ((k : ℤ) - 1) * (a + k) ^ (m + 1 - k))) := by ring
          _ = a * ((-1 : ℚ) ^ (m + 1 - k) * ((m + 1).choose k : ℚ) * (a + k) ^ m) := by rw [hpow]
      rw [sum_congr rfl hterm, ← mul_sum, alternating_binomial_pow_eq_zero (m + 1) m (by omega) a, mul_zero]
    -- Step 3: `P - Q` has derivative `0` in `Polynomial ℚ`, hence is constant, and vanishes at `-(a + m + 1)`!
    have hdiff_deriv : Polynomial.derivative (P - Q) = 0 := by
      rw [map_sub, hderiv, sub_self]
    have hconst := Polynomial.eq_C_of_derivative_eq_zero hdiff_deriv
    have hc0 : (P - Q).coeff 0 = 0 := by
      have h1 := congrArg (Polynomial.eval (-(a + (m + 1 : ℕ)))) hconst
      rw [Polynomial.eval_sub, heval, sub_self, Polynomial.eval_C] at h1
      exact h1.symm
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst

/-- Abel's Binomial Theorem, Form I (evaluated in `ℚ`). -/
theorem abel_I (m : ℕ) (a b : ℚ) (ha : a ≠ 0) (hak : ∀ k ≤ m, a + k ≠ 0) :
    ∑ k ∈ range (m + 1), (m.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) *
      (b + (m - k : ℕ)) ^ (m - k) = (a + b + m) ^ m := by
  have h := congrArg (Polynomial.eval b) (abel_poly_I m a ha hak)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X] at h
  convert h using 2
  ring

/-- Abel's Binomial Theorem, Form II (symmetric form in `ℚ`). -/
theorem abel_II (n : ℕ) (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hak : ∀ k ≤ n, a + k ≠ 0) (hbk : ∀ k ≤ n, b + k ≠ 0) (habn : a + b + n ≠ 0) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) *
      (b * (b + (n - k : ℕ)) ^ (((n - k : ℕ) : ℤ) - 1)) =
    (a + b) * (a + b + n) ^ ((n : ℤ) - 1) := by
  apply mul_left_cancel₀ habn
  have h1 := abel_I n a b ha hak
  have h2 := abel_I n b a hb hbk
  have hsplit : (a + b + n) * ∑ k ∈ range (n + 1), (n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) *
      (b * (b + (n - k : ℕ)) ^ (((n - k : ℕ) : ℤ) - 1)) =
      a * ∑ k ∈ range (n + 1), (n.choose k : ℚ) * b * (b + (n - k : ℕ)) ^ (((n - k : ℕ) : ℤ) - 1) * (a + k) ^ k +
      b * ∑ k ∈ range (n + 1), (n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) * (b + (n - k : ℕ)) ^ (n - k) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hsum : a + b + (n : ℚ) = (a + k) + (b + (n - k : ℕ)) := by
      rw [Nat.cast_sub hkn]; ring
    have ha_pow : (a + k) * (a + k) ^ ((k : ℤ) - 1) = (a + k) ^ k := by
      have hne := hak k hkn
      rw [← zpow_one_add₀ hne, add_sub_cancel, zpow_natCast]
    have hb_pow : (b + (n - k : ℕ)) * (b + (n - k : ℕ)) ^ (((n - k : ℕ) : ℤ) - 1) = (b + (n - k : ℕ)) ^ (n - k) := by
      have hne := hbk (n - k) (by omega)
      rw [← zpow_one_add₀ hne, add_sub_cancel, zpow_natCast]
    rw [hsum]
    calc ((a + k) + (b + ↑(n - k))) * ((n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) *
            (b * (b + ↑(n - k)) ^ ((↑(n - k) : ℤ) - 1)))
        = a * ((n.choose k : ℚ) * b * (b + ↑(n - k)) ^ ((↑(n - k) : ℤ) - 1) * ((a + k) * (a + k) ^ ((k : ℤ) - 1))) +
          b * ((n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) * ((b + ↑(n - k)) * (b + ↑(n - k)) ^ ((↑(n - k) : ℤ) - 1))) := by ring
      _ = a * ((n.choose k : ℚ) * b * (b + ↑(n - k)) ^ ((↑(n - k) : ℤ) - 1) * (a + k) ^ k) +
          b * ((n.choose k : ℚ) * a * (a + k) ^ ((k : ℤ) - 1) * (b + ↑(n - k)) ^ (n - k)) := by rw [ha_pow, hb_pow]
  have hrev : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * b * (b + (n - k : ℕ)) ^ (((n - k : ℕ) : ℤ) - 1) * (a + k) ^ k =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * b * (b + k) ^ ((k : ℤ) - 1) * (a + (n - k : ℕ)) ^ (n - k) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hsub : n + 1 - 1 - k = n - k := by omega
    rw [hsub, Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  rw [hsplit, hrev, h1, h2]
  have hrhs : (a + b + n) * ((a + b) * (a + b + n) ^ ((n : ℤ) - 1)) = (a + b) * (a + b + n) ^ n := by
    have hpow : (a + b + n) * (a + b + n) ^ ((n : ℤ) - 1) = (a + b + n) ^ n := by
      rw [← zpow_one_add₀ habn, add_sub_cancel, zpow_natCast]
    calc (a + b + n) * ((a + b) * (a + b + n) ^ ((n : ℤ) - 1))
        = (a + b) * ((a + b + n) * (a + b + n) ^ ((n : ℤ) - 1)) := by ring
      _ = (a + b) * (a + b + n) ^ n := by rw [hpow]
  rw [hrhs]
  have hcomm : b + a + (n : ℚ) = a + b + (n : ℚ) := by ring
  rw [hcomm]; ring

/-- Shifted Abel companion identity (`abel_B_identity`):
for all `l : ℕ` and positive `y : ℚ` (`y > 0`),
`∑_{k=0}^l C(l, k) * (k + 1)^(k - 1) * (y + l - k)^(l - k - 2) = (y + 2)/y * (y + l + 1)^(l - 2) + 1/(y^2 * (y + 1)) * (y + l + 1)^(l - 1)`. -/
theorem abel_B_identity (l : ℕ) (y : ℚ) (hy : 0 < y) :
    ∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
      (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2) =
    (y + 2) / y * (y + l + 1) ^ ((l : ℤ) - 2) +
    1 / (y ^ 2 * (y + 1)) * (y + l + 1) ^ ((l : ℤ) - 1) := by
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hy1 : y + 1 ≠ 0 := by linarith
  have hyl1 : y + l + 1 ≠ 0 := by positivity
  -- Split `(y + m)^(m - 2) = (1/y) * (y + m)^(m - 1) - (m/y) * (y + m)^(m - 2)`!
  have hsplit : ∀ k ∈ range (l + 1),
      (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) * (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2) =
      (1 / y) * ((l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) * (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1)) -
      (1 / y) * ((l.choose k : ℚ) * ((l - k : ℕ) : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) * (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2)) := by
    intro k _
    have hne : y + ((l - k : ℕ) : ℚ) ≠ 0 := by positivity
    have hpow : (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1) =
        (y + (l - k : ℕ)) * (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2) := by
      rw [← zpow_one_add₀ hne]; congr 1; ring
    rw [hpow]; field_simp [hy0]; ring
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum, ← mul_sum]
  -- First sum: directly Abel II at `(l, 1, y)` divided by `y`!
  have hsum1 : ∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
      (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1) =
      (y + 1) / y * (y + l + 1) ^ ((l : ℤ) - 1) := by
    have hab := abel_II l 1 y one_ne_zero hy0
      (fun k _ => by positivity) (fun k _ => by positivity) (by positivity)
    have hmul : y * ∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
        (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1) =
        (1 + y) * (1 + y + l) ^ ((l : ℤ) - 1) := by
      rw [mul_sum, ← hab]
      refine sum_congr rfl fun k _ => by
        have hk1 : (k : ℚ) + 1 = 1 + (k : ℚ) := by ring
        rw [hk1]; ring
    rw [div_mul_eq_mul_div, eq_div_iff hy0]
    calc (∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
            (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1)) * y
        = y * ∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
            (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1) := by ring
      _ = (1 + y) * (1 + y + l) ^ ((l : ℤ) - 1) := hmul
      _ = (y + 1) * (y + l + 1) ^ ((l : ℤ) - 1) := by
          have h1 : 1 + y = y + 1 := by ring
          have h2 : 1 + y + (l : ℚ) = y + (l : ℚ) + 1 := by ring
          rw [h2, h1]
  -- Second sum: vanishes for `l = 0`; for `l = m + 1`, drop `k = l` and apply Abel II at `(m, 1, y + 1)`!
  have hsum2 : ∑ k ∈ range (l + 1), (l.choose k : ℚ) * ((l - k : ℕ) : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
      (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2) =
      (l : ℚ) * (y + 2) / (y + 1) * (y + l + 1) ^ ((l : ℤ) - 2) := by
    cases l with
    | zero => simp
    | succ m =>
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hab := abel_II m 1 (y + 1) one_ne_zero hy1
        (fun k _ => by positivity) (fun k _ => by positivity) (by positivity)
      have hterm : ∀ k ∈ range (m + 1),
          ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) *
            (y + (m + 1 - k : ℕ)) ^ (((m + 1 - k : ℕ) : ℤ) - 2) =
          ((m + 1 : ℕ) : ℚ) / (y + 1) *
            ((m.choose k : ℚ) * 1 * (1 + k) ^ ((k : ℤ) - 1) *
              ((y + 1) * ((y + 1) + (m - k : ℕ)) ^ (((m - k : ℕ) : ℤ) - 1))) := by
        intro k hk
        have hkm : k ≤ m := by have := mem_range.mp hk; omega
        have hchoose : ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by
          have hnat : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
            have h3 := Nat.add_one_mul_choose_eq m (m - k)
            have h4 : m.choose (m - k) = m.choose k := Nat.choose_symm hkm
            have h5 : (m + 1).choose (m - k + 1) = (m + 1).choose k := by
              have hsym := Nat.choose_symm (n := m + 1) (k := m - k + 1) (by omega)
              rw [show m + 1 - (m - k + 1) = k by omega] at hsym; exact hsym.symm
            rw [h4, h5, show m - k + 1 = m + 1 - k by omega] at h3
            linarith
          exact_mod_cast hnat
        have hbase : y + ((m + 1 - k : ℕ) : ℚ) = (y + 1) + ((m - k : ℕ) : ℚ) := by
          rw [show m + 1 - k = (m - k) + 1 by omega]; push_cast; ring
        have hexp : (((m + 1 - k : ℕ) : ℤ) - 2) = (((m - k : ℕ) : ℤ) - 1) := by omega
        have hk1 : (k : ℚ) + 1 = 1 + (k : ℚ) := by ring
        rw [hchoose, hbase, hexp, hk1]
        field_simp [hy1]
      rw [sum_congr rfl hterm, ← mul_sum, hab]
      have hbase2 : 1 + (y + 1) + (m : ℚ) = y + ((m + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
      have hexp2 : ((m : ℤ) - 1) = (((m + 1 : ℕ) : ℤ) - 2) := by omega
      rw [hbase2, hexp2]; field_simp [hy1]; ring
  rw [hsum1, hsum2]
  -- Algebra: `(1/y) * ((y+1)/y) * Z^(l-1) - (1/y) * (l*(y+2)/(y+1)) * Z^(l-2)`
  -- where `Z = y + l + 1`, using `l = Z - (y + 1)`!
  have hpow : (y + l + 1) ^ ((l : ℤ) - 1) = (y + l + 1) * (y + l + 1) ^ ((l : ℤ) - 2) := by
    rw [← zpow_one_add₀ hyl1]; congr 1; ring
  rw [hpow]
  field_simp [hy0, hy1]
  ring

/-! ## Section 2: Exact Closed-Form Operator, Annihilation Lemma & Algebraic Master Theorem -/

/-- The Pollak binomial operator `L_op n j c = ∑_{l=0}^n C(n, l) * c l * (l - j + 1) * (n - j + 1)^(n - l - 1)`
evaluated in `ℚ` (for `1 ≤ j ≤ n`). -/
def L_op (n j : ℕ) (c : ℕ → ℚ) : ℚ :=
  ∑ l ∈ range (n + 1), (n.choose l : ℚ) * c l * ((l : ℚ) - (j : ℚ) + 1) *
    ((n : ℚ) - (j : ℚ) + 1) ^ (((n - l : ℕ) : ℤ) - 1)

/-- `L_op n j (fun l => j^l) = (n + 1)^(n - 1)` for all `1 ≤ j ≤ n`. -/
lemma L_op_exp_j (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    L_op n j (fun l => (j : ℚ) ^ l) = ((n : ℚ) + 1) ^ (n - 1) := by
  unfold L_op
  set y : ℚ := (n : ℚ) - (j : ℚ) + 1
  have hy : y ≠ 0 := by
    have : (j : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hjn
    dsimp [y]; linarith
  have hxy : (j : ℚ) + y = (n : ℚ) + 1 := by dsimp [y]; ring
  apply mul_left_cancel₀ hy
  rw [mul_sum]
  have hterm : ∀ l ∈ range (n + 1),
      y * ((n.choose l : ℚ) * (j : ℚ) ^ l * ((l : ℚ) - (j : ℚ) + 1) * y ^ (((n - l : ℕ) : ℤ) - 1)) =
      (n.choose l : ℚ) * (l : ℚ) * (j : ℚ) ^ l * y ^ (n - l) +
      (1 - (j : ℚ)) * ((n.choose l : ℚ) * (j : ℚ) ^ l * y ^ (n - l)) := by
    intro l _
    have hpow : y * y ^ (((n - l : ℕ) : ℤ) - 1) = y ^ (n - l) := by
      rw [← zpow_one_add₀ hy, add_sub_cancel, zpow_natCast]
    calc y * ((n.choose l : ℚ) * (j : ℚ) ^ l * ((l : ℚ) - (j : ℚ) + 1) * y ^ (((n - l : ℕ) : ℤ) - 1))
        = (n.choose l : ℚ) * (j : ℚ) ^ l * ((l : ℚ) - (j : ℚ) + 1) * (y * y ^ (((n - l : ℕ) : ℤ) - 1)) := by ring
      _ = (n.choose l : ℚ) * (j : ℚ) ^ l * ((l : ℚ) - (j : ℚ) + 1) * y ^ (n - l) := by rw [hpow]
      _ = (n.choose l : ℚ) * (l : ℚ) * (j : ℚ) ^ l * y ^ (n - l) +
          (1 - (j : ℚ)) * ((n.choose l : ℚ) * (j : ℚ) ^ l * y ^ (n - l)) := by ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  -- Sum 2: `(j + y)^n = (n + 1)^n`
  have hS2 : ∑ l ∈ range (n + 1), (n.choose l : ℚ) * (j : ℚ) ^ l * y ^ (n - l) = ((n : ℚ) + 1) ^ n := by
    rw [← hxy, add_pow]
    refine sum_congr rfl fun l _ => by ring
  -- Sum 1: `n * j * (j + y)^(n - 1) = n * j * (n + 1)^(n - 1)`
  have hS1 : ∑ l ∈ range (n + 1), (n.choose l : ℚ) * (l : ℚ) * (j : ℚ) ^ l * y ^ (n - l) =
      (n : ℚ) * (j : ℚ) * ((n : ℚ) + 1) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      have hrew : ∑ l ∈ range (m + 1), ((m + 1).choose (l + 1) : ℚ) * ((l + 1 : ℕ) : ℚ) *
          (j : ℚ) ^ (l + 1) * y ^ (m + 1 - (l + 1)) =
          ((m + 1 : ℕ) : ℚ) * (j : ℚ) * ∑ l ∈ range (m + 1), (m.choose l : ℚ) * (j : ℚ) ^ l * y ^ (m - l) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        have hch : ((m + 1).choose (l + 1) : ℚ) * ((l + 1 : ℕ) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose l : ℚ) := by
          have := Nat.add_one_mul_choose_eq m l
          have hnat : (m + 1).choose (l + 1) * (l + 1) = (m + 1) * m.choose l := by linarith
          exact_mod_cast hnat
        rw [Nat.succ_sub_succ, pow_succ, hch]; ring
      rw [hrew, ← hxy, add_pow]
      congr 1; refine sum_congr rfl fun l _ => by ring
  rw [hS1, hS2]
  have hpow : ((n : ℚ) + 1) ^ n = ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [hpow]; dsimp [y]; ring

/-- Key Annihilation Lemma: for ALL `1 ≤ r < j ≤ n`,
`L_op n j (fun l => C(l, r - 1) * (j - r)^(l - r + 1)) = 0`! -/
lemma L_op_annihilates_shifted_exp (n j r : ℕ) (hr1 : 1 ≤ r) (hrj : r < j) (hjn : j ≤ n) :
    L_op n j (fun l => if l < r - 1 then 0 else
      (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1))) = 0 := by
  unfold L_op
  set k : ℕ := j - r
  set y : ℚ := (n : ℚ) - (j : ℚ) + 1
  have hy : y ≠ 0 := by
    have : (j : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hjn
    dsimp [y]; linarith
  apply mul_left_cancel₀ hy
  rw [mul_zero, mul_sum]
  -- Drop `l < r - 1` and reindex `l = m + (r - 1)` for `m ∈ range (N + 1)` where `N = n - (r - 1)`!
  set N : ℕ := n - (r - 1)
  have hN1 : 1 ≤ N := by omega
  have hreidx : ∑ l ∈ range (n + 1),
      y * ((n.choose l : ℚ) * (if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * (k : ℚ) ^ (l - (r - 1))) *
        ((l : ℚ) - (j : ℚ) + 1) * y ^ (((n - l : ℕ) : ℤ) - 1)) =
      (n.choose (r - 1) : ℚ) *
      ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (k : ℚ) ^ m * ((m : ℚ) - (k : ℚ)) * y ^ (N - m) := by
    have hsplit : n + 1 = (r - 1) + (N + 1) := by omega
    rw [hsplit, sum_range_add]
    have hlow : ∑ x ∈ range (r - 1),
        y * ((n.choose x : ℚ) * (if x < r - 1 then 0 else (x.choose (r - 1) : ℚ) * (k : ℚ) ^ (x - (r - 1))) *
          ((x : ℚ) - (j : ℚ) + 1) * y ^ (((n - x : ℕ) : ℤ) - 1)) = 0 :=
      sum_eq_zero fun x hx => by simp [mem_range.mp hx]
    rw [hlow, zero_add, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := by have := mem_range.mp hm; omega
    have hnotlt : ¬ ((r - 1) + m < r - 1) := by omega
    simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
    have hpow : y * y ^ (((n - (r - 1 + m) : ℕ) : ℤ) - 1) = y ^ (N - m) := by
      have hsub : n - (r - 1 + m) = N - m := by omega
      rw [hsub, ← zpow_one_add₀ hy, add_sub_cancel, zpow_natCast]
    have hchoose : (n.choose (r - 1 + m) : ℚ) * ((r - 1 + m).choose (r - 1) : ℚ) =
        (n.choose (r - 1) : ℚ) * (N.choose m : ℚ) := by
      have hnat : n.choose (r - 1 + m) * (r - 1 + m).choose (r - 1) = n.choose (r - 1) * N.choose m := by
        have h1 := Nat.choose_mul (n := n) (k := r - 1 + m) (s := r - 1) (by omega)
        have h2 : n - (r - 1) = N := rfl
        have h3 : r - 1 + m - (r - 1) = m := by omega
        rw [h2, h3] at h1
        exact h1
      exact_mod_cast hnat
    have hlin : ((r - 1 + m : ℕ) : ℚ) - (j : ℚ) + 1 = (m : ℚ) - (k : ℚ) := by
      have : (k : ℚ) = (j : ℚ) - (r : ℚ) := by rw [Nat.cast_sub (le_of_lt hrj)]
      rw [this]; push_cast [Nat.cast_sub hr1]; ring
    calc y * ((n.choose (r - 1 + m) : ℚ) * (((r - 1 + m).choose (r - 1) : ℚ) * (k : ℚ) ^ m) *
            (((r - 1 + m : ℕ) : ℚ) - (j : ℚ) + 1) * y ^ (((n - (r - 1 + m) : ℕ) : ℤ) - 1))
        = ((n.choose (r - 1 + m) : ℚ) * ((r - 1 + m).choose (r - 1) : ℚ)) * (k : ℚ) ^ m *
            (((r - 1 + m : ℕ) : ℚ) - (j : ℚ) + 1) * (y * y ^ (((n - (r - 1 + m) : ℕ) : ℤ) - 1)) := by ring
      _ = ((n.choose (r - 1) : ℚ) * (N.choose m : ℚ)) * (k : ℚ) ^ m * ((m : ℚ) - (k : ℚ)) * y ^ (N - m) := by
          rw [hchoose, hlin, hpow]
      _ = (n.choose (r - 1) : ℚ) * ((N.choose m : ℚ) * (k : ℚ) ^ m * ((m : ℚ) - (k : ℚ)) * y ^ (N - m)) := by ring
  rw [hreidx]
  -- Now `k + y = (j - r) + (n - j + 1) = n - r + 1 = N`, so `∑ C(N, m) k^m (m - k) y^(N - m) = N k N^(N-1) - k N^N = 0`!
  have hky : (k : ℚ) + y = (N : ℚ) := by
    have hk : (k : ℚ) = (j : ℚ) - (r : ℚ) := by rw [Nat.cast_sub (le_of_lt hrj)]
    have hN : (N : ℚ) = (n : ℚ) - ((r - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]
    rw [hk, hN, Nat.cast_sub hr1]; dsimp [y]; ring
  have hS : ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (k : ℚ) ^ m * ((m : ℚ) - (k : ℚ)) * y ^ (N - m) = 0 := by
    have hsub : ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (k : ℚ) ^ m * ((m : ℚ) - (k : ℚ)) * y ^ (N - m) =
        ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (m : ℚ) * (k : ℚ) ^ m * y ^ (N - m) -
        (k : ℚ) * ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (k : ℚ) ^ m * y ^ (N - m) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun m _ => by ring
    rw [hsub]
    have hS2 : ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (k : ℚ) ^ m * y ^ (N - m) = (N : ℚ) ^ N := by
      rw [← hky, add_pow]; refine sum_congr rfl fun m _ => by ring
    have hS1 : ∑ m ∈ range (N + 1), (N.choose m : ℚ) * (m : ℚ) * (k : ℚ) ^ m * y ^ (N - m) =
        (N : ℚ) * (k : ℚ) * (N : ℚ) ^ (N - 1) := by
      obtain ⟨M, hNM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [hNM] at hky ⊢
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      have hrew : ∑ m ∈ range (M + 1), ((M + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) *
          (k : ℚ) ^ (m + 1) * y ^ (M + 1 - (m + 1)) =
          ((M + 1 : ℕ) : ℚ) * (k : ℚ) * ∑ m ∈ range (M + 1), (M.choose m : ℚ) * (k : ℚ) ^ m * y ^ (M - m) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        have hch : ((M + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
            ((M + 1 : ℕ) : ℚ) * (M.choose m : ℚ) := by
          have := Nat.add_one_mul_choose_eq M m
          have hnat : (M + 1).choose (m + 1) * (m + 1) = (M + 1) * M.choose m := by linarith
          exact_mod_cast hnat
        rw [Nat.succ_sub_succ, pow_succ, hch]; ring
      rw [hrew, ← hky, add_pow]
      congr 1; refine sum_congr rfl fun m _ => by ring
    rw [hS1, hS2]
    have hpow : (N : ℚ) ^ N = (N : ℚ) * (N : ℚ) ^ (N - 1) := by
      rw [← pow_succ', show N - 1 + 1 = N by omega]
    rw [hpow]; ring
  rw [hS, mul_zero]


/-! ## Section 3: Exact Abel Inversion, Algebraic Master Theorem, Conjecture 13 & Question 15 -/

/-- Closed-form unrestricted lucky-spot count `A_j(l)` (in `ℚ`). -/
def A_closed (j l : ℕ) : ℚ :=
  if l = 0 then 0
  else if l ≤ j then (l : ℚ) * (2 * (j : ℚ) - l + 1) / 2 * (j : ℚ) ^ ((l : ℤ) - 2)
  else ((j : ℚ) + 1) / 2 * (j : ℚ) ^ (l - 1)

/-- Polynomial remainder `H_closed j l = A_closed j l - ((j + 1) / (2 * j)) * j^l`. -/
def H_closed (j l : ℕ) : ℚ :=
  A_closed j l - ((j : ℚ) + 1) / (2 * (j : ℚ)) * (j : ℚ) ^ l

/-- Explicit formula for `H_closed j l`: vanishes for `l ≥ j`, and equals
`-(j - l) * (j - l + 1) / 2 * j^(l - 2)` for `l < j` (with `j ≥ 1`). -/
lemma H_closed_eq (j l : ℕ) (hj : 1 ≤ j) :
    H_closed j l = if l < j then -(((j - l : ℕ) : ℚ) * ((j - l + 1 : ℕ) : ℚ) / 2) * (j : ℚ) ^ ((l : ℤ) - 2)
    else 0 := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold H_closed A_closed
  by_cases hl0 : l = 0
  · subst hl0
    simp only [↓reduceIte, show 0 < j by omega, Nat.sub_zero, pow_zero, mul_one, zero_sub]
    have hpow : (j : ℚ) ^ ((0 : ℤ) - 2) = 1 / ((j : ℚ) * (j : ℚ)) := by
      have : ((0 : ℤ) - 2) = -2 := by norm_num
      rw [this, zpow_neg, zpow_two]; ring
    rw [Nat.cast_zero, hpow]; push_cast; field_simp [hj0]
  · by_cases hlj : l < j
    · have hle : l ≤ j := le_of_lt hlj
      simp only [hl0, hle, hlj, ↓reduceIte]
      have hpow : (j : ℚ) ^ l = (j : ℚ) ^ (2 : ℤ) * (j : ℚ) ^ ((l : ℤ) - 2) := by
        rw [← zpow_add₀ hj0, show (2 : ℤ) + ((l : ℤ) - 2) = (l : ℤ) by omega, zpow_natCast]
      have hsub : ((j - l : ℕ) : ℚ) = (j : ℚ) - (l : ℚ) := Nat.cast_sub hle
      have hsub1 : ((j - l + 1 : ℕ) : ℚ) = (j : ℚ) - (l : ℚ) + 1 := by push_cast [hsub]; ring
      rw [hpow, hsub, hsub1, zpow_two]
      field_simp [hj0]; ring
    · have hge : j ≤ l := by omega
      by_cases hleq : l = j
      · rw [hleq] at hl0 ⊢
        simp only [hl0, le_refl, lt_irrefl, ↓reduceIte]
        have hpow : (j : ℚ) ^ j = (j : ℚ) ^ (2 : ℤ) * (j : ℚ) ^ ((j : ℤ) - 2) := by
          rw [← zpow_add₀ hj0, show (2 : ℤ) + ((j : ℤ) - 2) = (j : ℤ) by omega, zpow_natCast]
        rw [hpow, zpow_two]; field_simp [hj0]; ring
      · have hgt : ¬ (l ≤ j) := by omega
        simp only [hl0, hgt, hlj, ↓reduceIte]
        have hpow : (j : ℚ) ^ l = (j : ℚ) * (j : ℚ) ^ (l - 1) := by
          rw [← pow_succ', show l - 1 + 1 = l by omega]
        rw [hpow]; field_simp [hj0]; ring

/-- Pollak Toeplitz weight `P_wt r s = (r - s) * r^(s - 1)` for `s < r` (and `0` otherwise). -/
def P_wt (r s : ℕ) : ℚ :=
  if s < r then ((r - s : ℕ) : ℚ) * (r : ℚ) ^ ((s : ℤ) - 1) else 0

/-- Exact Abel convolution inverse of `P_wt`: for all `r ≥ 1` and `l : ℕ`,
`P_wt r l - ∑_{a=1}^{min r (l+1)} C(l, a-1) * a^(a-2) * (if a = r then δ_{l, r-1} else P_wt (r - a) (l - a + 1)) = 0`. -/
lemma abel_toeplitz_inverse (r l : ℕ) (hr : 1 ≤ r) :
    P_wt r l =
    (if l = r - 1 then (r : ℚ) ^ ((r : ℤ) - 2) else 0) +
    ∑ a ∈ Icc 1 (r - 1),
      if l < a - 1 then 0
      else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * P_wt (r - a) (l - (a - 1)) := by
  by_cases hge : r ≤ l
  · -- Both sides are `0`!
    have hP0 : P_wt r l = 0 := by unfold P_wt; simp [show ¬ (l < r) by omega]
    have hne : l ≠ r - 1 := by omega
    rw [hP0, if_neg hne, zero_add]
    symm
    refine sum_eq_zero fun a ha => ?_
    have ha1 := (mem_Icc.mp ha).1
    have har := (mem_Icc.mp ha).2
    have hnotlt : ¬ (l < a - 1) := by omega
    have hP1 : P_wt (r - a) (l - (a - 1)) = 0 := by unfold P_wt; simp [show ¬ (l - (a - 1) < r - a) by omega]
    simp [hnotlt, hP1]
  · by_cases heq : l = r - 1
    · subst heq
      have hPl : P_wt r (r - 1) = (r : ℚ) ^ ((r : ℤ) - 2) := by
        unfold P_wt
        simp only [show r - 1 < r by omega, ↓reduceIte, show r - (r - 1) = 1 by omega, Nat.cast_one, one_mul]
        congr 1; omega
      rw [hPl, if_pos rfl]
      have hsum0 : ∑ a ∈ Icc 1 (r - 1),
          (if r - 1 < a - 1 then (0 : ℚ)
           else ((r - 1).choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * P_wt (r - a) ((r - 1) - (a - 1))) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have ha1 := (mem_Icc.mp ha).1
        have har := (mem_Icc.mp ha).2
        have hnotlt : ¬ (r - 1 < a - 1) := by omega
        have hP1 : P_wt (r - a) ((r - 1) - (a - 1)) = 0 := by
          unfold P_wt; simp [show ¬ ((r - 1) - (a - 1) < r - a) by omega]
        simp [hnotlt, hP1]
      rw [hsum0, add_zero]
    · -- Main case: `l ≤ r - 2`! Apply `abel_II` with `n = l`, `a = 1`, `b = r - l - 1 > 0`!
      have hl_lt : l + 1 < r := by omega
      have hne : l ≠ r - 1 := heq
      rw [if_neg hne, zero_add]
      have hPl : P_wt r l = ((r - l : ℕ) : ℚ) * (r : ℚ) ^ ((l : ℤ) - 1) := by
        unfold P_wt; simp [show l < r by omega]
      rw [hPl]
      -- In the sum over `a ∈ Icc 1 (r - 1)`, only `1 ≤ a ≤ l + 1` survive!
      -- Reindex `k = a - 1 ∈ range (l + 1)`!
      have hreidx : ∑ a ∈ Icc 1 (r - 1),
          (if l < a - 1 then (0 : ℚ)
           else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * P_wt (r - a) (l - (a - 1))) =
          ∑ k ∈ range (l + 1), (l.choose k : ℚ) * 1 * (1 + (k : ℚ)) ^ ((k : ℤ) - 1) *
            (((r - l - 1 : ℕ) : ℚ) * (((r - l - 1 : ℕ) : ℚ) + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 1)) := by
        have hsub : Icc 1 (r - 1) = Icc 1 (l + 1) ∪ Icc (l + 2) (r - 1) := by
          ext x; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc 1 (l + 1)) (Icc (l + 2) (r - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
        rw [hsub, sum_union hdisj]
        have hhigh : ∑ a ∈ Icc (l + 2) (r - 1),
            (if l < a - 1 then (0 : ℚ)
             else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * P_wt (r - a) (l - (a - 1))) = 0 :=
          sum_eq_zero fun a ha => by
            have := (mem_Icc.mp ha).1; simp [show l < a - 1 by omega]
        rw [hhigh, add_zero]
        refine sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_Icc] at ha; simp only [mem_range]; omega
        · intro a1 ha1 a2 ha2 h; simp only [mem_Icc] at ha1 ha2; omega
        · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [mem_range] at hk; simp only [mem_Icc]; omega
        · intro a ha
          simp only [mem_Icc] at ha
          have hnotlt : ¬ (l < a - 1) := by omega
          simp only [hnotlt, ↓reduceIte, mul_one]
          have hP' : P_wt (r - a) (l - (a - 1)) =
              ((r - l - 1 : ℕ) : ℚ) * ((r - a : ℕ) : ℚ) ^ (((l - (a - 1) : ℕ) : ℤ) - 1) := by
            unfold P_wt
            simp only [show l - (a - 1) < r - a by omega, ↓reduceIte]
            congr 2; omega
          rw [hP']
          have ha_cast : (a : ℚ) = 1 + ((a - 1 : ℕ) : ℚ) := by
            rw [Nat.cast_sub ha.1]; ring
          have ha_exp : ((a : ℤ) - 2) = (((a - 1 : ℕ) : ℤ) - 1) := by omega
          have hra : ((r - a : ℕ) : ℚ) = ((r - l - 1 : ℕ) : ℚ) + ((l - (a - 1) : ℕ) : ℚ) := by
            have : r - a = (r - l - 1) + (l - (a - 1)) := by omega
            exact_mod_cast this
          rw [ha_cast, ha_exp, hra]
      rw [hreidx]
      have hrl_pos : (0 : ℚ) < ((r - l - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hab := abel_II l 1 ((r - l - 1 : ℕ) : ℚ) one_ne_zero
        (ne_of_gt hrl_pos)
        (fun k _ => by positivity) (fun k _ => by positivity) (by positivity)
      rw [hab]
      have h1 : 1 + ((r - l - 1 : ℕ) : ℚ) = ((r - l : ℕ) : ℚ) := by
        have : 1 + (r - l - 1) = r - l := by omega
        exact_mod_cast this
      have h2 : 1 + ((r - l - 1 : ℕ) : ℚ) + (l : ℚ) = (r : ℚ) := by
        have : 1 + (r - l - 1) + l = r := by omega
        exact_mod_cast this
      rw [h2, h1]

/-- Exact Abel Inversion: if `V : ℕ → ℕ → ℚ` satisfies the last-empty-spot recurrence
`A_closed j l = V j l + ∑_{r=1}^{j-1} ∑_{s=0}^{r-1} C(l, s) * P_wt r s * V (j - r) (l - s)`,
then `V j l = A_closed j l - ∑_{r=1}^{j-1} (if l < r - 1 then 0 else C(l, r - 1) * r^(r - 2) * A_closed (j - r) (l - r + 1))`. -/
theorem exact_abel_inversion (V : ℕ → ℕ → ℚ)
    (hrec : ∀ j ≥ 1, ∀ l,
      A_closed j l = V j l +
        ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), (l.choose s : ℚ) * P_wt r s * V (j - r) (l - s)) :
    ∀ j ≥ 1, ∀ l,
      V j l = A_closed j l -
        ∑ r ∈ Icc 1 (j - 1),
          if l < r - 1 then 0
          else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * A_closed (j - r) (l - (r - 1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj l
    -- Substitute `hrec (j - r)` into `∑_{r=1}^{j-1} C(l, r - 1) * r^(r - 2) * A_closed (j - r) (l - (r - 1))`
    -- and compare with `hrec j l` using `abel_toeplitz_inverse`!
    have hA := hrec j hj l
    -- Actually even simpler: substitute `A_closed (j - a) (l - (a - 1))` using `hrec`!
    -- For each `a ∈ Icc 1 (j - 1)` with `a - 1 ≤ l`:
    -- `A_closed (j - a) (l - (a - 1)) = V (j - a) (l - (a - 1)) + ∑_{b=1}^{j-a-1} ∑_{t=0}^{l-(a-1)} C(l-(a-1), t) P_wt b t V (j - a - b) (l - (a - 1) - t)`.
    -- Setting `r = a + b` and `s = (a - 1) + t`: `C(l, a-1) C(l-(a-1), t) = C(l, s) C(s, a-1)`!
    -- So the coefficient of `V (j - r) (l - s)` in the sum over `a` is
    -- `C(l, s) * ((if s = r - 1 then r^(r - 2) else 0) + ∑_{a=1}^{r-1} (if s < a - 1 then 0 else C(s, a-1) a^(a-2) P_wt (r - a) (s - (a - 1))))`
    -- `= C(l, s) * P_wt r s` by `abel_toeplitz_inverse r s`!!
    suffices hsum :
        ∑ a ∈ Icc 1 (j - 1),
          (if l < a - 1 then (0 : ℚ)
           else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * A_closed (j - a) (l - (a - 1))) =
        ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), (l.choose s : ℚ) * P_wt r s * V (j - r) (l - s) by
      linarith
    -- Expand `P_wt r s` on the RHS using `abel_toeplitz_inverse r s`!
    have hrhs_exp : ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), (l.choose s : ℚ) * P_wt r s * V (j - r) (l - s) =
        ∑ r ∈ Icc 1 (j - 1),
          (if l < r - 1 then (0 : ℚ)
           else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * V (j - r) (l - (r - 1))) +
        ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), ∑ a ∈ Icc 1 (r - 1),
          (if s < a - 1 then (0 : ℚ)
           else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
             P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have hr1 := (mem_Icc.mp hr).1
      have hterm : ∀ s ∈ range (l + 1),
          (l.choose s : ℚ) * P_wt r s * V (j - r) (l - s) =
          (if s = r - 1 then (l.choose s : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * V (j - r) (l - s) else 0) +
          ∑ a ∈ Icc 1 (r - 1),
            (if s < a - 1 then (0 : ℚ)
             else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) := by
        intro s _
        rw [abel_toeplitz_inverse r s hr1, mul_add, add_mul, mul_sum, sum_mul]
        congr 1
        · split_ifs <;> ring
        · refine sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      by_cases hlt : l < r - 1
      · simp only [hlt, ↓reduceIte]
        refine sum_eq_zero fun s hs => ?_
        have := mem_range.mp hs; simp [show s ≠ r - 1 by omega]
      · simp only [hlt, ↓reduceIte]
        rw [sum_eq_single (r - 1)]
        · simp
        · intro s _ hne; simp [hne]
        · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
    -- Now expand `A_closed (j - a) (l - (a - 1))` on the LHS using `hrec`!
    have hlhs_exp : ∑ a ∈ Icc 1 (j - 1),
          (if l < a - 1 then (0 : ℚ)
           else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * A_closed (j - a) (l - (a - 1))) =
        ∑ a ∈ Icc 1 (j - 1),
          (if l < a - 1 then (0 : ℚ)
           else (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) * V (j - a) (l - (a - 1))) +
        ∑ a ∈ Icc 1 (j - 1),
          (if l < a - 1 then (0 : ℚ)
           else ∑ b ∈ Icc 1 (j - a - 1), ∑ t ∈ range (l - (a - 1) + 1),
             (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               (((l - (a - 1)).choose t : ℚ) * P_wt b t * V (j - a - b) (l - (a - 1) - t))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      have ha1 := (mem_Icc.mp ha).1
      have haj := (mem_Icc.mp ha).2
      by_cases hlt : l < a - 1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [hrec (j - a) (by omega) (l - (a - 1)), mul_add, mul_sum]
        congr 1
        refine sum_congr rfl fun b _ => by rw [mul_sum]
    rw [hrhs_exp, hlhs_exp]
    congr 1
    -- Match the two triple sums by reindexing `(r, s, a)` ↔ `(a, b = r - a, t = s - (a - 1))`!
    -- On the LHS, swap `r` and `a` on the RHS first!
    symm
    -- RHS (now LHS): `∑ r ∈ Icc 1 (j-1), ∑ s ∈ range (l+1), ∑ a ∈ Icc 1 (r-1), ...`
    -- Swap `s` and `a`, then `r` and `a`!
    have hswap1 : ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), ∑ a ∈ Icc 1 (r - 1),
          (if s < a - 1 then (0 : ℚ)
           else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
             P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) =
        ∑ a ∈ Icc 1 (j - 1), ∑ r ∈ Icc (a + 1) (j - 1), ∑ s ∈ range (l + 1),
          (if s < a - 1 then (0 : ℚ)
           else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
             P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) := by
      calc ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), ∑ a ∈ Icc 1 (r - 1),
            (if s < a - 1 then (0 : ℚ)
             else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s))
          = ∑ r ∈ Icc 1 (j - 1), ∑ a ∈ Icc 1 (r - 1), ∑ s ∈ range (l + 1),
            (if s < a - 1 then (0 : ℚ)
             else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) := by
              refine sum_congr rfl fun r _ => sum_comm
        _ = ∑ r ∈ Icc 1 (j - 1), ∑ a ∈ Icc 1 (j - 1),
            if a < r then ∑ s ∈ range (l + 1),
              (if s < a - 1 then (0 : ℚ)
               else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
                 P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) else 0 := by
              refine sum_congr rfl fun r hr => ?_
              have hr' := mem_Icc.mp hr
              rw [← sum_filter]; congr 1; ext a; simp only [mem_Icc, mem_filter]; omega
        _ = ∑ a ∈ Icc 1 (j - 1), ∑ r ∈ Icc 1 (j - 1),
            if a < r then ∑ s ∈ range (l + 1),
              (if s < a - 1 then (0 : ℚ)
               else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
                 P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) else 0 := sum_comm
        _ = ∑ a ∈ Icc 1 (j - 1), ∑ r ∈ Icc (a + 1) (j - 1), ∑ s ∈ range (l + 1),
            (if s < a - 1 then (0 : ℚ)
             else (l.choose s : ℚ) * (s.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               P_wt (r - a) (s - (a - 1)) * V (j - r) (l - s)) := by
              refine sum_congr rfl fun a ha => ?_
              have ha' := mem_Icc.mp ha
              rw [← sum_filter]; congr 1; ext r; simp only [mem_Icc, mem_filter]; omega
    rw [hswap1]
    refine sum_congr rfl fun a ha => ?_
    have ha1 := (mem_Icc.mp ha).1
    have haj := (mem_Icc.mp ha).2
    by_cases hlt : l < a - 1
    · simp only [hlt, ↓reduceIte]
      refine sum_eq_zero fun r _ => sum_eq_zero fun s hs => ?_
      have := mem_range.mp hs; simp [show s < a - 1 by omega]
    · simp only [hlt, ↓reduceIte]
      refine sum_bij (fun r _ => r - a) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 h; simp only [mem_Icc] at hr1 hr2; omega
      · intro b hb; refine ⟨a + b, ?_, by omega⟩; simp only [mem_Icc] at hb ⊢; omega
      · intro r hr
        simp only [mem_Icc] at hr
        have hsplit : l + 1 = (a - 1) + (l - (a - 1) + 1) := by omega
        rw [hsplit, sum_range_add]
        have hlow : ∑ x ∈ range (a - 1),
            (if x < a - 1 then (0 : ℚ)
             else (l.choose x : ℚ) * (x.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
               P_wt (r - a) (x - (a - 1)) * V (j - r) (l - x)) = 0 :=
          sum_eq_zero fun x hx => by simp [mem_range.mp hx]
        rw [hlow, zero_add]
        refine sum_congr rfl fun t ht => ?_
        have htl : t ≤ l - (a - 1) := by have := mem_range.mp ht; omega
        have hnotlt : ¬ (a - 1 + t < a - 1) := by omega
        simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
        have hch : (l.choose (a - 1 + t) : ℚ) * ((a - 1 + t).choose (a - 1) : ℚ) =
            (l.choose (a - 1) : ℚ) * ((l - (a - 1)).choose t : ℚ) := by
          have h1 := Nat.choose_mul (n := l) (k := a - 1 + t) (s := a - 1) (by omega)
          have h2 : a - 1 + t - (a - 1) = t := by omega
          rw [h2] at h1
          exact_mod_cast h1
        have hsub1 : j - a - (r - a) = j - r := by omega
        have hsub2 : l - (a - 1) - t = l - (a - 1 + t) := by omega
        rw [hsub1, hsub2]
        calc (l.choose (a - 1 + t) : ℚ) * ((a - 1 + t).choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
              P_wt (r - a) t * V (j - r) (l - (a - 1 + t))
            = ((l.choose (a - 1 + t) : ℚ) * ((a - 1 + t).choose (a - 1) : ℚ)) * (a : ℚ) ^ ((a : ℤ) - 2) *
              P_wt (r - a) t * V (j - r) (l - (a - 1 + t)) := by ring
          _ = ((l.choose (a - 1) : ℚ) * ((l - (a - 1)).choose t : ℚ)) * (a : ℚ) ^ ((a : ℤ) - 2) *
              P_wt (r - a) t * V (j - r) (l - (a - 1 + t)) := by rw [hch]
          _ = (l.choose (a - 1) : ℚ) * (a : ℚ) ^ ((a : ℤ) - 2) *
              (((l - (a - 1)).choose t : ℚ) * P_wt (r - a) t * V (j - r) (l - (a - 1 + t))) := by ring

/-- Exact closed form of the remainder coefficient `R_coeff j l` for `j ≥ 2` and `l ≤ j - 2`:
`H_closed j l - ∑_{r=1}^{j-1} (if l < r - 1 then 0 else C(l, r - 1) * r^(r - 2) * H_closed (j - r) (l - r + 1)) = j^(l - 1) / (2 * (j - 1 - l))`! -/
lemma R_coeff_closed_form (j l : ℕ) (hj : 2 ≤ j) (hl : l + 2 ≤ j) :
    H_closed j l -
      ∑ r ∈ Icc 1 (j - 1),
        (if l < r - 1 then (0 : ℚ)
         else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) =
    (j : ℚ) ^ ((l : ℤ) - 1) / (2 * ((j - 1 - l : ℕ) : ℚ)) := by
  set y : ℚ := ((j - 1 - l : ℕ) : ℚ)
  have hy : 0 < y := by dsimp [y]; exact Nat.cast_pos.mpr (by omega)
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hy1 : y + 1 ≠ 0 := by linarith
  have hj_eq : (j : ℚ) = y + (l : ℚ) + 1 := by
    dsimp [y]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hHj : H_closed j l = -(y + 1) * (y + 2) / 2 * (j : ℚ) ^ ((l : ℤ) - 2) := by
    rw [H_closed_eq j l (by omega), if_pos (by omega)]
    have h1 : ((j - l : ℕ) : ℚ) = y + 1 := by
      dsimp [y]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((j - l + 1 : ℕ) : ℚ) = y + 2 := by push_cast [h1]; ring
    rw [h1, h2]; ring
  -- Reindex the sum over `r ∈ Icc 1 (l + 1)` via `k = r - 1 ∈ range (l + 1)`!
  have hsum_eq : ∑ r ∈ Icc 1 (j - 1),
        (if l < r - 1 then (0 : ℚ)
         else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) =
      -(y * (y + 1) / 2) * ∑ k ∈ range (l + 1),
        (l.choose k : ℚ) * ((k : ℚ) + 1) ^ ((k : ℤ) - 1) * (y + (l - k : ℕ)) ^ (((l - k : ℕ) : ℤ) - 2) := by
    have hsub : Icc 1 (j - 1) = Icc 1 (l + 1) ∪ Icc (l + 2) (j - 1) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (l + 1)) (Icc (l + 2) (j - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hsub, sum_union hdisj]
    have hhigh : ∑ r ∈ Icc (l + 2) (j - 1),
        (if l < r - 1 then (0 : ℚ)
         else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) = 0 :=
      sum_eq_zero fun r hr => by have := (mem_Icc.mp hr).1; simp [show l < r - 1 by omega]
    rw [hhigh, add_zero, mul_sum]
    refine sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr; simp only [mem_range]; omega
    · intro r1 hr1 r2 hr2 h; simp only [mem_Icc] at hr1 hr2; omega
    · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [mem_range] at hk; simp only [mem_Icc]; omega
    · intro r hr
      simp only [mem_Icc] at hr
      have hnotlt : ¬ (l < r - 1) := by omega
      simp only [hnotlt, ↓reduceIte]
      rw [H_closed_eq (j - r) (l - (r - 1)) (by omega), if_pos (by omega)]
      have h1 : ((j - r - (l - (r - 1)) : ℕ) : ℚ) = y := by
        dsimp [y]; congr 1; omega
      have h2 : ((j - r - (l - (r - 1)) + 1 : ℕ) : ℚ) = y + 1 := by
        push_cast [h1]; ring
      have h3 : ((j - r : ℕ) : ℚ) = y + ((l - (r - 1) : ℕ) : ℚ) := by
        dsimp [y]; have : j - r = (j - 1 - l) + (l - (r - 1)) := by omega
        exact_mod_cast this
      have hr_cast : (r : ℚ) = ((r - 1 : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub hr.1]; ring
      have hr_exp : ((r : ℤ) - 2) = (((r - 1 : ℕ) : ℤ) - 1) := by omega
      rw [h1, h2, h3, hr_cast, hr_exp]; ring
  rw [hHj, hsum_eq, abel_B_identity l y hy, ← hj_eq]
  field_simp [hy0, hy1]
  ring

/-- **Algebraic Master Formula**: if `V : ℕ → ℕ → ℚ` satisfies `hrec` (the last-empty-spot recurrence),
then for ALL `1 ≤ j ≤ n`:
`L_op n j (V j) = ((j + 1) / (2 * j)) * (n + 1)^(n - 1) - (1 / (2 * j)) * ∑_{l=0}^{j-2} C(n, l) * j^l * (n - j + 1)^(n - 1 - l)`! -/
theorem L_op_master_formula (V : ℕ → ℕ → ℚ)
    (hrec : ∀ j ≥ 1, ∀ l,
      A_closed j l = V j l +
        ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1), (l.choose s : ℚ) * P_wt r s * V (j - r) (l - s))
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    L_op n j (V j) =
      ((j : ℚ) + 1) / (2 * (j : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) -
      1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1),
        (n.choose l : ℚ) * (j : ℚ) ^ l * ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Express `V j l` via `exact_abel_inversion`, then split `A_closed k m = (k+1)/(2k) * k^m + H_closed k m`!
  have hV : ∀ l, V j l =
      ((j : ℚ) + 1) / (2 * (j : ℚ)) * (j : ℚ) ^ l -
      ∑ r ∈ Icc 1 (j - 1),
        (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * (r : ℚ) ^ ((r : ℤ) - 2) *
          (if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1))) +
      (H_closed j l -
        ∑ r ∈ Icc 1 (j - 1),
          if l < r - 1 then 0
          else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) := by
    intro l
    rw [exact_abel_inversion V hrec j hj1 l]
    have hA_j : A_closed j l = ((j : ℚ) + 1) / (2 * (j : ℚ)) * (j : ℚ) ^ l + H_closed j l := by
      unfold H_closed; ring
    rw [hA_j]
    have hsum_split : ∑ r ∈ Icc 1 (j - 1),
          (if l < r - 1 then (0 : ℚ)
           else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * A_closed (j - r) (l - (r - 1))) =
        ∑ r ∈ Icc 1 (j - 1),
          (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * (r : ℚ) ^ ((r : ℤ) - 2) *
            (if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1))) +
        ∑ r ∈ Icc 1 (j - 1),
          (if l < r - 1 then (0 : ℚ)
           else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      by_cases hlt : l < r - 1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hA_jr : A_closed (j - r) (l - (r - 1)) =
            (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1)) +
              H_closed (j - r) (l - (r - 1)) := by
          unfold H_closed; ring
        rw [hA_jr]; ring
    rw [hsum_split]; ring
  -- Apply `L_op n j` linearly!
  have hL_add : ∀ f g : ℕ → ℚ, L_op n j (fun l => f l + g l) = L_op n j f + L_op n j g := fun f g => by
    unfold L_op; rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => by ring
  have hL_sub : ∀ f g : ℕ → ℚ, L_op n j (fun l => f l - g l) = L_op n j f - L_op n j g := fun f g => by
    unfold L_op; rw [← sum_sub_distrib]; refine sum_congr rfl fun l _ => by ring
  have hL_smul : ∀ (c : ℚ) (f : ℕ → ℚ), L_op n j (fun l => c * f l) = c * L_op n j f := fun c f => by
    unfold L_op; rw [mul_sum]; refine sum_congr rfl fun l _ => by ring
  have hL_sum : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℚ), L_op n j (fun l => ∑ r ∈ s, F r l) = ∑ r ∈ s, L_op n j (F r) := by
    intro s F; unfold L_op
    have h1 : ∀ l ∈ range (n + 1),
        (n.choose l : ℚ) * (∑ r ∈ s, F r l) * ((l : ℚ) - (j : ℚ) + 1) *
          ((n : ℚ) - (j : ℚ) + 1) ^ (((n - l : ℕ) : ℤ) - 1) =
        ∑ r ∈ s, (n.choose l : ℚ) * F r l * ((l : ℚ) - (j : ℚ) + 1) *
          ((n : ℚ) - (j : ℚ) + 1) ^ (((n - l : ℕ) : ℤ) - 1) := by
      intro l _; rw [mul_sum, sum_mul, sum_mul]
    rw [sum_congr rfl h1, sum_comm]
  have hL_lin : L_op n j (V j) =
      ((j : ℚ) + 1) / (2 * (j : ℚ)) * L_op n j (fun l => (j : ℚ) ^ l) -
      ∑ r ∈ Icc 1 (j - 1),
        (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * (r : ℚ) ^ ((r : ℤ) - 2) *
          L_op n j (fun l => if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1))) +
      L_op n j (fun l => H_closed j l -
        ∑ r ∈ Icc 1 (j - 1),
          if l < r - 1 then 0
          else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) := by
    have hVe : V j = fun l =>
        (((j : ℚ) + 1) / (2 * (j : ℚ)) * (j : ℚ) ^ l -
        ∑ r ∈ Icc 1 (j - 1),
          (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * (r : ℚ) ^ ((r : ℤ) - 2) *
            (if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1)))) +
        (H_closed j l -
          ∑ r ∈ Icc 1 (j - 1),
            if l < r - 1 then 0
            else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) := funext hV
    rw [hVe, hL_add, hL_sub, hL_smul, hL_sum]
    congr 2
    refine sum_congr rfl fun r _ => hL_smul _ _
  rw [hL_lin, L_op_exp_j n j hj1 hjn]
  -- Every `r ∈ Icc 1 (j - 1)` term vanishes by `L_op_annihilates_shifted_exp`!
  have hzero : ∑ r ∈ Icc 1 (j - 1),
        (((j - r : ℕ) : ℚ) + 1) / (2 * ((j - r : ℕ) : ℚ)) * (r : ℚ) ^ ((r : ℤ) - 2) *
          L_op n j (fun l => if l < r - 1 then 0 else (l.choose (r - 1) : ℚ) * ((j - r : ℕ) : ℚ) ^ (l - (r - 1))) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    have hr1 := (mem_Icc.mp hr).1
    have hrj : r < j := by have := (mem_Icc.mp hr).2; omega
    rw [L_op_annihilates_shifted_exp n j r hr1 hrj hjn, mul_zero]
  rw [hzero, sub_zero]
  -- Evaluate the remainder `L_op n j (R_coeff j)`:
  -- For `l ≥ j - 1`: either `l = j - 1` (killed by `(l - j + 1) = 0`) or `l ≥ j` (every `H_closed` is `0`)!
  suffices hrem : L_op n j (fun l => H_closed j l -
        ∑ r ∈ Icc 1 (j - 1),
          if l < r - 1 then 0
          else (l.choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) * H_closed (j - r) (l - (r - 1))) =
      -(1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1),
        (n.choose l : ℚ) * (j : ℚ) ^ l * ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l)) by
    rw [hrem]; ring
  unfold L_op
  have hsplit : n + 1 = (j - 1) + (n - j + 2) := by omega
  rw [hsplit, sum_range_add]
  have hhigh : ∑ x ∈ range (n - j + 2),
      (n.choose (j - 1 + x) : ℚ) *
        (H_closed j (j - 1 + x) -
          ∑ r ∈ Icc 1 (j - 1),
            if j - 1 + x < r - 1 then 0
            else ((j - 1 + x).choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) *
              H_closed (j - r) (j - 1 + x - (r - 1))) *
        (((j - 1 + x : ℕ) : ℚ) - (j : ℚ) + 1) *
        ((n : ℚ) - (j : ℚ) + 1) ^ (((n - (j - 1 + x) : ℕ) : ℤ) - 1) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    cases x with
    | zero =>
      have h0 : (((j - 1 + 0 : ℕ) : ℚ) - (j : ℚ) + 1) = 0 := by
        rw [add_zero, Nat.cast_sub hj1]; ring
      rw [h0, mul_zero, zero_mul]
    | succ y =>
      have hHj0 : H_closed j (j - 1 + (y + 1)) = 0 := by
        rw [H_closed_eq j _ hj1, if_neg (by omega)]
      have hHr0 : ∀ r ∈ Icc 1 (j - 1),
          (if j - 1 + (y + 1) < r - 1 then (0 : ℚ)
           else ((j - 1 + (y + 1)).choose (r - 1) : ℚ) * (r : ℚ) ^ ((r : ℤ) - 2) *
             H_closed (j - r) (j - 1 + (y + 1) - (r - 1))) = 0 := by
        intro r hr
        have hrj := (mem_Icc.mp hr).2
        have hr1 := (mem_Icc.mp hr).1
        rw [if_neg (by omega), H_closed_eq (j - r) _ (by omega), if_neg (by omega), mul_zero]
      rw [hHj0, sum_eq_zero hHr0, sub_self, mul_zero, zero_mul, zero_mul]
  rw [hhigh, add_zero, ← neg_mul, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hlj : l + 2 ≤ j := by have := mem_range.mp hl; omega
  have hj2 : 2 ≤ j := by omega
  dsimp only; rw [R_coeff_closed_form j l hj2 hlj]
  have hlin : ((l : ℚ) - (j : ℚ) + 1) = -(((j - 1 - l : ℕ) : ℚ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hbase : (n : ℚ) - (j : ℚ) + 1 = ((n - j + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]
  have hexp : (((n - l : ℕ) : ℤ) - 1) = ((n - 1 - l : ℕ) : ℤ) := by omega
  have hpowj : (j : ℚ) ^ ((l : ℤ) - 1) = (j : ℚ) ^ l / (j : ℚ) := by
    rw [zpow_sub₀ hj0, zpow_natCast, zpow_one]
  have hne : ((j - 1 - l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlin, hbase, hexp, zpow_natCast, hpowj]
  field_simp [hj0, hne]

/-! ## Section 4: Resolution of Conjecture 13 (Polynomial Form, Exact Degree & Asymptotics) -/

/-- Explicit rational polynomial `f_j(X) ∈ Polynomial ℚ` from Conjecture 13:
`f_j(X) = (1 / (2j)) * ∑_{l=0}^{j-2} (j^l / l!) * (∏_{i=0}^{l-1} (X - i)) * (X - j + 1)^(j - 2 - l)`. -/
noncomputable def f_poly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / (2 * (j : ℚ))) *
    ∑ l ∈ range (j - 1),
      Polynomial.C ((j : ℚ) ^ l / (l.factorial : ℚ)) *
      (∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))) *
      (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)

/-- Explicit rational asymptotic constant `r_j = (1 / (2j)) * ∑_{l=0}^{j-2} j^l / l!`. -/
def r_const (j : ℕ) : ℚ :=
  1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1), (j : ℚ) ^ l / (l.factorial : ℚ)

lemma r_const_pos (j : ℕ) (hj : 2 ≤ j) : 0 < r_const j := by
  unfold r_const
  apply mul_pos (by positivity)
  have h0 : 0 ∈ range (j - 1) := mem_range.mpr (by omega)
  exact sum_pos (fun l _ => by positivity) ⟨0, h0⟩

/-- Evaluation of `f_poly j` at any natural number `n ≥ j`:
`f_poly j .eval n * (n - j + 1)^(n - j + 1) = (1 / (2j)) * ∑_{l=0}^{j-2} C(n, l) * j^l * (n - j + 1)^(n - 1 - l)`. -/
lemma f_poly_eval_mul (j n : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) :
    (f_poly j).eval (n : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j + 1) =
    1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1),
      (n.choose l : ℚ) * (j : ℚ) ^ l * ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
  unfold f_poly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hlj : l + 2 ≤ j := by have := mem_range.mp hl; omega
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hfall : (∏ i ∈ range l, ((n : ℚ) - (i : ℚ))) / (l.factorial : ℚ) = (n.choose l : ℚ) := by
    have hprod : ∏ i ∈ range l, ((n : ℚ) - (i : ℚ)) = (n.descFactorial l : ℚ) := by
      clear hl hlj hjn hj
      induction l with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, ih, Nat.descFactorial_succ]
        push_cast
        by_cases hkn : k ≤ n
        · rw [Nat.cast_sub hkn]; ring
        · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have h1 : n - k = 0 := by omega
          simp [h0, h1]
    rw [hprod]
    have hch := Nat.descFactorial_eq_factorial_mul_choose n l
    have hfac : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [div_eq_iff hfac]
    have hcast : (n.descFactorial l : ℚ) = (l.factorial : ℚ) * (n.choose l : ℚ) := by exact_mod_cast hch
    linarith
  have hsub : (n : ℚ) - ((j - 1 : ℕ) : ℚ) = ((n - j + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hjn]; push_cast; ring
  have hpow : ((n - j + 1 : ℕ) : ℚ) ^ (j - 2 - l) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j + 1) =
      ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
    rw [← pow_add]; congr 1; omega
  have hprod_eq : ∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ)).eval (n : ℚ) =
      ∏ i ∈ range l, ((n : ℚ) - (i : ℚ)) := by
    refine prod_congr rfl fun i _ => by simp
  rw [hprod_eq, hsub]
  calc (j : ℚ) ^ l / (l.factorial : ℚ) * (∏ i ∈ range l, ((n : ℚ) - (i : ℚ))) *
        ((n - j + 1 : ℕ) : ℚ) ^ (j - 2 - l) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j + 1)
      = ((∏ i ∈ range l, ((n : ℚ) - (i : ℚ))) / (l.factorial : ℚ)) * (j : ℚ) ^ l *
        (((n - j + 1 : ℕ) : ℚ) ^ (j - 2 - l) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j + 1)) := by ring
    _ = (n.choose l : ℚ) * (j : ℚ) ^ l * ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by rw [hfall, hpow]

/-- Exact degree and leading coefficient of `f_poly j` (resolving the degree claim of Conjecture 13):
for every `j ≥ 2`, `(f_poly j).natDegree = j - 2` and `(f_poly j).leadingCoeff = r_const j > 0`. -/
theorem f_poly_natDegree_and_leadingCoeff (j : ℕ) (hj : 2 ≤ j) :
    (f_poly j).natDegree = j - 2 ∧ (f_poly j).leadingCoeff = r_const j := by
  have hterm_deg : ∀ l ∈ range (j - 1),
      ((∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))) *
        (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).Monic ∧
      ((∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))) *
        (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).natDegree = j - 2 := by
    intro l hl
    have hlj : l + 2 ≤ j := by have := mem_range.mp hl; omega
    have hm1 : (∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hm2 : ((Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).Monic :=
      (Polynomial.monic_X_sub_C _).pow _
    have hd1 : (∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree = l := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp_rw [Polynomial.natDegree_X_sub_C]; simp
    have hd2 : ((Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).natDegree = j - 2 - l := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    refine ⟨hm1.mul hm2, ?_⟩
    rw [hm1.natDegree_mul hm2, hd1, hd2]; omega
  have hcoeff_top : (f_poly j).coeff (j - 2) = r_const j := by
    unfold f_poly r_const
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have htm := hterm_deg l hl
    have hcoeff1 : ((∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))) * (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).coeff (j - 2) = 1 := by
      have h := htm.1.coeff_natDegree; rw [htm.2] at h; exact h
    rw [hcoeff1, mul_one]
  have hcoeff_hi : ∀ d, j - 2 < d → (f_poly j).coeff d = 0 := by
    intro d hd
    unfold f_poly
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have h0 : ∑ l ∈ range (j - 1),
        (Polynomial.C ((j : ℚ) ^ l / (l.factorial : ℚ)) *
          (∏ i ∈ range l, (Polynomial.X - Polynomial.C (i : ℚ))) *
          (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℚ)) ^ (j - 2 - l)).coeff d = 0 := by
      refine sum_eq_zero fun l hl => ?_
      rw [mul_assoc, Polynomial.coeff_C_mul]
      have htm := hterm_deg l hl
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [h0, mul_zero]
  have hdeg : (f_poly j).natDegree = j - 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hcoeff_hi
    · rw [hcoeff_top]; exact ne_of_gt (r_const_pos j hj)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]⟩


/-! ## Section 5: Question 15 (Dual Formula, Penultimate Closed Form) & Exact Asymptotics -/

/-- Algebraic Dual Formula (Question 15 for ALL `0 ≤ k ≤ n - 1`, `j = n - k`):
`((j + 1) / (2 * j)) * (n + 1)^(n - 1) - (1 / (2 * j)) * ∑_{l=0}^{j-2} C(n, l) * j^l * (k + 1)^(n - 1 - l)`
equals
`(k / (2 * (k + 1))) * (n + 1)^(n - 1) + (1 / (2 * j)) * ∑_{r=0}^{k+1} C(n, r) * j^(n - r) * (k + 1)^(r - 1)`. -/
theorem dual_formula_algebraic (n k : ℕ) (hk : k < n) :
    let j : ℕ := n - k
    ((j : ℚ) + 1) / (2 * (j : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) -
      1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1),
        (n.choose l : ℚ) * (j : ℚ) ^ l * ((k + 1 : ℕ) : ℚ) ^ (n - 1 - l) =
    (k : ℚ) / (2 * ((k + 1 : ℕ) : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) +
      1 / (2 * (j : ℚ)) * ∑ r ∈ range (k + 2),
        (n.choose r : ℚ) * (j : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by
  intro j
  have hj1 : 1 ≤ j := by dsimp [j]; omega
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjk : (j : ℚ) + ((k + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by
    dsimp [j]; rw [Nat.cast_sub (le_of_lt hk)]; push_cast; ring
  -- Binomial theorem: `∑_{l=0}^n C(n, l) j^l (k+1)^(n-l) = (n+1)^n`!
  -- Split at `l = j - 1`: `range (n + 1)` splits into `range (j - 1)` and `l = j - 1 + t` (`t ∈ range (k + 2)`),
  -- then reverse `r = k + 1 - t` (`r = n - l`)!
  have hbinom : ∑ l ∈ range (n + 1), (n.choose l : ℚ) * (j : ℚ) ^ l * ((k + 1 : ℕ) : ℚ) ^ (n - l) =
      ((n : ℚ) + 1) ^ n := by
    rw [← hjk, add_pow]; refine sum_congr rfl fun l _ => by ring
  have hsplit : n + 1 = (j - 1) + (k + 2) := by dsimp [j]; omega
  rw [hsplit, sum_range_add] at hbinom
  have hlow : ∑ l ∈ range (j - 1), (n.choose l : ℚ) * (j : ℚ) ^ l * ((k + 1 : ℕ) : ℚ) ^ (n - l) =
      ((k + 1 : ℕ) : ℚ) * ∑ l ∈ range (j - 1), (n.choose l : ℚ) * (j : ℚ) ^ l * ((k + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hlj : l < j - 1 := mem_range.mp hl
    have hpow : ((k + 1 : ℕ) : ℚ) ^ (n - l) = ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
      rw [← pow_succ']; congr 1; dsimp [j] at hlj; omega
    rw [hpow]; ring
  have hhi : ∑ x ∈ range (k + 2), (n.choose (j - 1 + x) : ℚ) * (j : ℚ) ^ (j - 1 + x) *
        ((k + 1 : ℕ) : ℚ) ^ (n - (j - 1 + x)) =
      ((k + 1 : ℕ) : ℚ) * ∑ r ∈ range (k + 2), (n.choose r : ℚ) * (j : ℚ) ^ (n - r) *
        ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by
    rw [mul_sum]
    refine sum_bij (fun x _ => k + 1 - x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x1 hx1 x2 hx2 h; simp only [mem_range] at hx1 hx2; omega
    · intro r hr; refine ⟨k + 1 - r, ?_, by simp only [mem_range] at hr; omega⟩; simp only [mem_range] at hr ⊢; omega
    · intro x hx
      have hxk : x ≤ k + 1 := by have := mem_range.mp hx; omega
      have hsub1 : n - (j - 1 + x) = k + 1 - x := by dsimp [j]; omega
      have hsub2 : j - 1 + x = n - (k + 1 - x) := by dsimp [j]; omega
      have hch : n.choose (j - 1 + x) = n.choose (k + 1 - x) := by
        rw [hsub2]; exact Nat.choose_symm (by omega)
      have hpow : ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (((k + 1 - x : ℕ) : ℤ) - 1) =
          ((k + 1 : ℕ) : ℚ) ^ (k + 1 - x) := by
        rw [← zpow_one_add₀ hk1, add_sub_cancel, zpow_natCast]
      rw [hch, hsub1, hsub2]
      calc (n.choose (k + 1 - x) : ℚ) * (j : ℚ) ^ (n - (k + 1 - x)) * ((k + 1 : ℕ) : ℚ) ^ (k + 1 - x)
          = (n.choose (k + 1 - x) : ℚ) * (j : ℚ) ^ (n - (k + 1 - x)) *
              (((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (((k + 1 - x : ℕ) : ℤ) - 1)) := by rw [hpow]
        _ = ((k + 1 : ℕ) : ℚ) * ((n.choose (k + 1 - x) : ℚ) * (j : ℚ) ^ (n - (k + 1 - x)) *
              ((k + 1 : ℕ) : ℚ) ^ (((k + 1 - x : ℕ) : ℤ) - 1)) := by ring
  rw [hlow, hhi] at hbinom
  have hpow_n : ((n : ℚ) + 1) ^ n = ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [hpow_n] at hbinom
  have hsum_rel : ∑ l ∈ range (j - 1), (n.choose l : ℚ) * (j : ℚ) ^ l * ((k + 1 : ℕ) : ℚ) ^ (n - 1 - l) =
      ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) / ((k + 1 : ℕ) : ℚ) -
      ∑ r ∈ range (k + 2), (n.choose r : ℚ) * (j : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by
    apply mul_left_cancel₀ hk1
    rw [mul_sub, mul_div_cancel₀ _ hk1]
    linarith
  rw [hsum_rel]
  have hcoef : ((j : ℚ) + 1) / (2 * (j : ℚ)) - ((n : ℚ) + 1) / (2 * (j : ℚ) * ((k + 1 : ℕ) : ℚ)) =
      (k : ℚ) / (2 * ((k + 1 : ℕ) : ℚ)) := by
    have hnj : (n : ℚ) = (j : ℚ) + (k : ℚ) := by dsimp [j]; rw [Nat.cast_sub (le_of_lt hk)]; ring
    rw [hnj]; push_cast; field_simp [hj0, hk1]; ring
  calc ((j : ℚ) + 1) / (2 * (j : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) -
        1 / (2 * (j : ℚ)) *
          (((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) / ((k + 1 : ℕ) : ℚ) -
            ∑ r ∈ range (k + 2), (n.choose r : ℚ) * (j : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1))
      = (((j : ℚ) + 1) / (2 * (j : ℚ)) - ((n : ℚ) + 1) / (2 * (j : ℚ) * ((k + 1 : ℕ) : ℚ))) *
          ((n : ℚ) + 1) ^ (n - 1) +
        1 / (2 * (j : ℚ)) *
          ∑ r ∈ range (k + 2), (n.choose r : ℚ) * (j : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by ring
    _ = (k : ℚ) / (2 * ((k + 1 : ℕ) : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) +
        1 / (2 * (j : ℚ)) *
          ∑ r ∈ range (k + 2), (n.choose r : ℚ) * (j : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by rw [hcoef]

/-- Exact Penultimate Closed Form (`k = 1`, OEIS A374533):
for all `n ≥ 2`, the dual formula at `k = 1` simplifies to
`((n + 1)^(n - 1) + (5 * n - 1) * (n - 1)^(n - 2)) / 4`. -/
theorem penultimate_closed_form_algebraic (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℚ) / (2 * ((1 + 1 : ℕ) : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) +
      1 / (2 * ((n - 1 : ℕ) : ℚ)) * ∑ r ∈ range (1 + 2),
        (n.choose r : ℚ) * ((n - 1 : ℕ) : ℚ) ^ (n - r) * ((1 + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) =
    (((n : ℚ) + 1) ^ (n - 1) + (5 * (n : ℚ) - 1) * ((n - 1 : ℕ) : ℚ) ^ (n - 2)) / 4 := by
  have hn1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ r ∈ range 3, (n.choose r : ℚ) * ((n - 1 : ℕ) : ℚ) ^ (n - r) * (2 : ℚ) ^ ((r : ℤ) - 1) =
      ((n - 1 : ℕ) : ℚ) ^ n / 2 + (n : ℚ) * ((n - 1 : ℕ) : ℚ) ^ (n - 1) +
      (n : ℚ) * ((n : ℚ) - 1) * ((n - 1 : ℕ) : ℚ) ^ (n - 2) := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    have hc2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      have hnat := Nat.choose_two_right n
      have hmul : 2 * n.choose 2 = n * (n - 1) := by
        rw [hnat, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hq : (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
        have hq' : (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hmul
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hq'; exact hq'
      linarith
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_sub, zpow_neg_one, sub_self, zpow_zero, mul_one, hc2]
    have h2 : (2 : ℚ) ^ ((2 : ℕ) - 1 : ℤ) = 2 := by norm_num
    rw [h2]; ring
  have hcast2 : ((1 + 1 : ℕ) : ℚ) = 2 := by norm_num
  rw [hcast2, show 1 + 2 = 3 by rfl, hsum]
  have hp1 : ((n - 1 : ℕ) : ℚ) ^ n = ((n - 1 : ℕ) : ℚ) ^ 2 * ((n - 1 : ℕ) : ℚ) ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  have hp2 : ((n - 1 : ℕ) : ℚ) ^ (n - 1) = ((n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hnm1 : (n : ℚ) - 1 = ((n - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp1, hp2, hnm1]
  have hnm1_eq : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := hnm1.symm
  field_simp [hn1]
  rw [hnm1_eq]; ring

/-- Key Real Limit Lemma: for any fixed `a : ℕ` (`a ≥ 1`) and `l : ℕ`,
`C(n, l) * (n + 1 - a)^(n - 1 - l) / (n + 1)^(n - 1) → exp(-a) / l!` as `n → ∞`. -/
lemma tendsto_choose_pow_div_exp (a l : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (n.choose l : ℝ) * (((n : ℝ) + 1 - (a : ℝ)) ^ (n - 1 - l)) / ((n : ℝ) + 1) ^ (n - 1))
      Filter.atTop (nhds (Real.exp (-(a : ℝ)) / (l.factorial : ℝ))) := by
  -- Factor as: `(C(n, l) / (n + 1)^l) * (1 - a / (n + 1))^(n - 1 - l)`!
  -- Part 1: `C(n, l) / (n + 1)^l → 1 / l!`
  have h1 : Filter.Tendsto (fun n : ℕ => (n.choose l : ℝ) / ((n : ℝ) + 1) ^ l)
      Filter.atTop (nhds (1 / (l.factorial : ℝ))) := by
    have hprod : ∀ n : ℕ, (n.choose l : ℝ) / ((n : ℝ) + 1) ^ l =
        (1 / (l.factorial : ℝ)) * ∏ i ∈ range l, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)) := by
      intro n
      have hfall : ∏ i ∈ range l, ((n : ℝ) - (i : ℝ)) = (n.descFactorial l : ℝ) := by
        induction l with
        | zero => simp
        | succ k ih =>
          rw [prod_range_succ, ih, Nat.descFactorial_succ]
          push_cast
          by_cases hkn : k ≤ n
          · rw [Nat.cast_sub hkn]; ring
          · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            have h1 : n - k = 0 := by omega
            simp [h0, h1]
      have hch := Nat.descFactorial_eq_factorial_mul_choose n l
      have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Finset.prod_div_distrib, prod_const, card_range, hfall]
      have hcast : (n.descFactorial l : ℝ) = (l.factorial : ℝ) * (n.choose l : ℝ) := by exact_mod_cast hch
      rw [hcast]; field_simp [hfac, hnp1]
    simp_rw [hprod]
    have hlim_prod : Filter.Tendsto (fun n : ℕ => ∏ i ∈ range l, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)))
        Filter.atTop (nhds 1) := by
      have hsingle : ∀ i : ℕ, Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        intro i
        have hrew : (fun n : ℕ => ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)) =
            (fun n : ℕ => 1 - ((i : ℝ) + 1) / ((n : ℝ) + 1)) := by
          ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrew]
        have h0 : Filter.Tendsto (fun n : ℕ => ((i : ℝ) + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      simpa using tendsto_finsetProd (range l) (fun i _ => hsingle i)
    simpa using (tendsto_const_nhds (x := 1 / (l.factorial : ℝ))).mul hlim_prod
  -- Part 2: `(1 - a / (n + 1))^(n - 1 - l) → exp(-a)`
  have h2 : Filter.Tendsto (fun n : ℕ => (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (n - 1 - l))
      Filter.atTop (nhds (Real.exp (-(a : ℝ)))) := by
    have hexp_base : Filter.Tendsto (fun n : ℕ => (1 + (-(a : ℝ)) / (n : ℝ)) ^ n)
        Filter.atTop (nhds (Real.exp (-(a : ℝ)))) := by
      have hc := Complex.continuous_re.continuousAt.tendsto.comp (Complex.tendsto_one_add_div_pow_exp ((-(a : ℝ) : ℝ) : ℂ))
      have hre1 : ∀ n : ℕ, ((1 + ((-(a : ℝ) : ℝ) : ℂ) / (n : ℂ)) ^ n).re = (1 + (-(a : ℝ)) / (n : ℝ)) ^ n := by
        intro n
        have hcast : (((1 + (-(a : ℝ)) / (n : ℝ)) ^ n : ℝ) : ℂ) = (1 + ((-(a : ℝ) : ℝ) : ℂ) / (n : ℂ)) ^ n := by
          push_cast; rfl
        rw [← hcast, Complex.ofReal_re]
      have hre2 : (Complex.exp ((-(a : ℝ) : ℝ) : ℂ)).re = Real.exp (-(a : ℝ)) := by
        rw [← Complex.ofReal_exp, Complex.ofReal_re]
      rw [← hre2]
      exact hc.congr fun n => hre1 n
    have hexp_shift : Filter.Tendsto (fun n : ℕ => (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (n + 1))
        Filter.atTop (nhds (Real.exp (-(a : ℝ)))) := by
      have := hexp_base.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    have hbase1 : Filter.Tendsto (fun n : ℕ => (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (l + 2))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (-(a : ℝ)) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow (l + 2)
    have hdiv := hexp_shift.div hbase1 one_ne_zero
    rw [div_one] at hdiv
    refine Filter.Tendsto.congr' ?_ hdiv
    filter_upwards [Filter.eventually_ge_atTop (max (l + 1) a)] with n hn
    have hnl : l + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hna : a ≤ n := le_trans (le_max_right _ _) hn
    have hpow : (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (n + 1) =
        (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (n - 1 - l) * (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (l + 2) := by
      rw [← pow_add]; congr 1; omega
    have hne : (1 + (-(a : ℝ)) / ((n : ℝ) + 1)) ^ (l + 2) ≠ 0 := by
      apply pow_ne_zero
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hna
      have hbase_eq : 1 + (-(a : ℝ)) / ((n : ℝ) + 1) = ((n : ℝ) + 1 - (a : ℝ)) / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hpos]; ring
      have hbase_pos : (0 : ℝ) < 1 + (-(a : ℝ)) / ((n : ℝ) + 1) := by
        rw [hbase_eq]; exact div_pos (by linarith) hpos
      exact ne_of_gt hbase_pos
    dsimp only [Pi.div_apply]; rw [hpow, mul_div_cancel_right₀ _ hne]
  have hmul := h1.mul h2
  have hlim_eq : 1 / (l.factorial : ℝ) * Real.exp (-(a : ℝ)) = Real.exp (-(a : ℝ)) / (l.factorial : ℝ) := by ring
  rw [hlim_eq] at hmul
  refine Filter.Tendsto.congr' ?_ hmul
  filter_upwards [Filter.eventually_ge_atTop (l + 1)] with n hn
  have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hpow : ((n : ℝ) + 1) ^ (n - 1) = ((n : ℝ) + 1) ^ l * ((n : ℝ) + 1) ^ (n - 1 - l) := by
    rw [← pow_add]; congr 1; omega
  have hbase : 1 + (-(a : ℝ)) / ((n : ℝ) + 1) = ((n : ℝ) + 1 - (a : ℝ)) / ((n : ℝ) + 1) := by
    field_simp [hnp1]; ring
  rw [hpow, hbase, div_pow]
  field_simp [hnp1]

/-- **Conjecture 13 Asymptotics** (in `ℝ`): for every fixed `j ≥ 2`,
the normalized master formula converges to `(j + 1) / (2 * j) - r_const j * exp(-j)`! -/
theorem conjecture_13_asymptotics_algebraic (j : ℕ) (_hj : 2 ≤ j) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((((j : ℝ) + 1) / (2 * (j : ℝ)) * ((n : ℝ) + 1) ^ (n - 1) -
          1 / (2 * (j : ℝ)) * ∑ l ∈ range (j - 1),
            (n.choose l : ℝ) * (j : ℝ) ^ l * (((n : ℝ) + 1 - (j : ℝ)) ^ (n - 1 - l))) /
        ((n : ℝ) + 1) ^ (n - 1)))
      Filter.atTop (nhds (((j : ℝ) + 1) / (2 * (j : ℝ)) - (r_const j : ℝ) * Real.exp (-(j : ℝ)))) := by
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ l ∈ range (j - 1),
        (j : ℝ) ^ l * ((n.choose l : ℝ) * (((n : ℝ) + 1 - (j : ℝ)) ^ (n - 1 - l)) / ((n : ℝ) + 1) ^ (n - 1)))
      Filter.atTop (nhds (∑ l ∈ range (j - 1), (j : ℝ) ^ l * (Real.exp (-(j : ℝ)) / (l.factorial : ℝ)))) :=
    tendsto_finsetSum (range (j - 1)) fun l _ =>
      tendsto_const_nhds.mul (tendsto_choose_pow_div_exp j l)
  have hmain := (tendsto_const_nhds (x := ((j : ℝ) + 1) / (2 * (j : ℝ)))).sub ((tendsto_const_nhds (x := 1 / (2 * (j : ℝ)))).mul hsum)
  have hrhs : ((j : ℝ) + 1) / (2 * (j : ℝ)) -
      1 / (2 * (j : ℝ)) * ∑ l ∈ range (j - 1), (j : ℝ) ^ l * (Real.exp (-(j : ℝ)) / (l.factorial : ℝ)) =
      ((j : ℝ) + 1) / (2 * (j : ℝ)) - (r_const j : ℝ) * Real.exp (-(j : ℝ)) := by
    unfold r_const; push_cast
    congr 1
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun l _ => by ring
  rw [hrhs] at hmain
  refine Filter.Tendsto.congr' ?_ hmain
  filter_upwards [Filter.eventually_ge_atTop j] with n hn
  have hnp1 : ((n : ℝ) + 1) ^ (n - 1) ≠ 0 := by positivity
  rw [sub_div, mul_div_cancel_right₀ _ hnp1, mul_div_assoc, sum_div]
  congr 2
  refine sum_congr rfl fun l _ => by ring

/-- **Question 15 Asymptotics** (in `ℝ`): for every fixed `k : ℕ`,
the normalized dual formula for spot `n - k` converges as `n → ∞` to
`k / (2 * (k + 1)) + (1 / (2 * (k + 1))) * (∑_{r=0}^{k+1} (k + 1)^r / r!) * exp(-(k + 1))`! -/
theorem question_15_asymptotics_algebraic (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) ^ (n - 1) +
          1 / (2 * ((n - k : ℕ) : ℝ)) * ∑ r ∈ range (k + 2),
            (n.choose r : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - r) * ((k + 1 : ℕ) : ℝ) ^ ((r : ℤ) - 1)) /
        ((n : ℝ) + 1) ^ (n - 1))
      Filter.atTop
      (nhds ((k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
        (1 / (2 * ((k + 1 : ℕ) : ℝ)) * ∑ r ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) *
          Real.exp (-((k + 1 : ℕ) : ℝ)))) := by
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ range (k + 2),
        ((k + 1 : ℕ) : ℝ) ^ ((r : ℤ) - 1) *
          ((n.choose r : ℝ) * (((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) ^ (n - 1 - r)) / ((n : ℝ) + 1) ^ (n - 1)))
      Filter.atTop
      (nhds (∑ r ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) ^ ((r : ℤ) - 1) *
        (Real.exp (-((k + 1 : ℕ) : ℝ)) / (r.factorial : ℝ)))) :=
    tendsto_finsetSum (range (k + 2)) fun r _ =>
      tendsto_const_nhds.mul (tendsto_choose_pow_div_exp (k + 1) r)
  have hmain := (tendsto_const_nhds (x := (k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)))).add
    ((tendsto_const_nhds (x := (1 : ℝ) / 2)).mul hsum)
  have hrhs : (k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
      (1 : ℝ) / 2 * ∑ r ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) ^ ((r : ℤ) - 1) *
        (Real.exp (-((k + 1 : ℕ) : ℝ)) / (r.factorial : ℝ)) =
      (k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
        (1 / (2 * ((k + 1 : ℕ) : ℝ)) * ∑ r ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) *
          Real.exp (-((k + 1 : ℕ) : ℝ)) := by
    congr 1
    rw [mul_sum, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [zpow_sub₀ hk1_ne, zpow_natCast, zpow_one]
    field_simp [hk1_ne]
  rw [hrhs] at hmain
  refine Filter.Tendsto.congr' ?_ hmain
  filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
  have hnp1 : ((n : ℝ) + 1) ^ (n - 1) ≠ 0 := by positivity
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [add_div, mul_div_cancel_right₀ _ hnp1, mul_div_assoc, sum_div]
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k + 1 := by have := mem_range.mp hr; omega
  have hpow : ((n - k : ℕ) : ℝ) ^ (n - r) = ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - 1 - r) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow, ← hnk_eq]
  field_simp [hnk_ne, hnp1]

/-- Exact verification of Butler et al.'s explicit polynomials `f_2, f_3, f_4, f_5`
and our new `f_6` (plus exact `r_const` values for `j = 2, 3, 4, 5, 6`). -/
theorem butler_special_cases :
    r_const 2 = 1 / 4 ∧
    r_const 3 = 2 / 3 ∧
    r_const 4 = 13 / 8 ∧
    r_const 5 = 59 / 15 ∧
    r_const 6 = 115 / 12 := by
  unfold r_const
  norm_num [sum_range_succ, Nat.factorial]


/-! ## Section 6: Exact Combinatorial Parking Model, Circle Symmetry & Locality -/

/-- Existence of a free spot `s ≥ p` outside any finite occupied set `occ : Finset ℕ`. -/
lemma exists_free_ge (occ : Finset ℕ) (p : ℕ) : ∃ s, p ≤ s ∧ s ∉ occ := by
  refine ⟨max p (occ.sup id + 1), le_max_left _ _, ?_⟩
  intro hmem
  have hle : occ.sup id ≥ max p (occ.sup id + 1) := Finset.le_sup (f := id) hmem
  have : occ.sup id + 1 ≤ max p (occ.sup id + 1) := le_max_right _ _
  omega

/-- First unoccupied spot `s ≥ p` on the one-way street `ℕ`. -/
noncomputable def firstFree (occ : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.find (exists_free_ge occ p)

lemma firstFree_ge (occ : Finset ℕ) (p : ℕ) : p ≤ firstFree occ p :=
  (Nat.find_spec (exists_free_ge occ p)).1

lemma firstFree_notMem (occ : Finset ℕ) (p : ℕ) : firstFree occ p ∉ occ :=
  (Nat.find_spec (exists_free_ge occ p)).2

lemma mem_of_le_of_lt_firstFree {occ : Finset ℕ} {p s : ℕ} (hps : p ≤ s) (hslt : s < firstFree occ p) :
    s ∈ occ := by
  by_contra hnot
  exact Nat.find_min (exists_free_ge occ p) hslt ⟨hps, hnot⟩

lemma firstFree_eq_iff {occ : Finset ℕ} {p s : ℕ} :
    firstFree occ p = s ↔ p ≤ s ∧ s ∉ occ ∧ ∀ t, p ≤ t → t < s → t ∈ occ := by
  constructor
  · rintro rfl
    exact ⟨firstFree_ge occ p, firstFree_notMem occ p, fun t hpt hlt => mem_of_le_of_lt_firstFree hpt hlt⟩
  · rintro ⟨hps, hsnot, hfill⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_free_ge occ p) ⟨hps, hsnot⟩
    · by_contra hlt
      push Not at hlt
      exact firstFree_notMem occ p (hfill (firstFree occ p) (firstFree_ge occ p) hlt)

lemma firstFree_of_notMem {occ : Finset ℕ} {p : ℕ} (h : p ∉ occ) : firstFree occ p = p :=
  firstFree_eq_iff.mpr ⟨le_refl _, h, fun _ h1 h2 => by omega⟩

/-- One step of the sequential parking process on `ℕ`:
car with preference `p` parks at `s = firstFree occ p`. -/
noncomputable def parkStep (st : Finset ℕ × List (ℕ × ℕ)) (p : ℕ) : Finset ℕ × List (ℕ × ℕ) :=
  let s := firstFree st.1 p
  (insert s st.1, (p, s) :: st.2)

/-- Full parking state `(occupied spots, list of (preference, parkedSpot) pairs)` for a preference list `L`. -/
noncomputable def parkState (L : List ℕ) : Finset ℕ × List (ℕ × ℕ) :=
  L.foldl parkStep (∅, [])

noncomputable def parkOcc (L : List ℕ) : Finset ℕ := (parkState L).1
noncomputable def parkLog (L : List ℕ) : List (ℕ × ℕ) := (parkState L).2

/-- A preference vector `α : Fin n → Fin n` is a parking function iff all cars park in `{0, ..., n - 1}`. -/
def IsParkingFunction (n : ℕ) (α : Fin n → Fin n) : Prop :=
  ∀ s ∈ parkOcc (List.ofFn (fun i => (α i : ℕ))), s < n

/-- Spot `j` (0-indexed) is lucky for a preference list `L` iff some car preferring `j` parks at `j`. -/
def IsLuckySpot (L : List ℕ) (j : ℕ) : Prop :=
  (j, j) ∈ parkLog L

/-- Number of parking functions of length `n` in which 1-indexed spot `j` (`1 ≤ j ≤ n`) is lucky
(OEIS A374756). -/
noncomputable def luckySpotCount (n j : ℕ) : ℕ :=
  letI := Classical.decPred (fun α : Fin n → Fin n =>
    IsParkingFunction n α ∧ IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
  (Finset.univ.filter (fun α : Fin n → Fin n =>
    IsParkingFunction n α ∧ IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))).card

/-- Number of preference vectors `α : Fin s → Fin t` with no exits from `{0, ..., t - 1}`. -/
noncomputable def noExitCount (s t : ℕ) : ℕ :=
  letI := Classical.decPred (fun α : Fin s → Fin t =>
    ∀ x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ))), x < t)
  (Finset.univ.filter (fun α : Fin s → Fin t =>
    ∀ x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ))), x < t)).card

/-- Number of unrestricted words `α : Fin l → Fin j` in which 1-indexed spot `j` (0-indexed `j - 1`) is lucky. -/
noncomputable def allLuckyCount (j l : ℕ) : ℕ :=
  letI := Classical.decPred (fun α : Fin l → Fin j =>
    IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
  (Finset.univ.filter (fun α : Fin l → Fin j =>
    IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))).card

/-- Number of valid prefix words `α : Fin l → Fin j` filling all spots `0..j-1` with 0-indexed spot `j - 1` lucky. -/
noncomputable def validLuckyCount (j l : ℕ) : ℕ :=
  letI := Classical.decPred (fun α : Fin l → Fin j =>
    (∀ x < j, x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))) ∧
    IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
  (Finset.univ.filter (fun α : Fin l → Fin j =>
    (∀ x < j, x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))) ∧
    IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))).card

lemma parkOcc_foldl_card (L : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)) :
    (L.foldl parkStep st).1.card = st.1.card + L.length := by
  induction L generalizing st with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    dsimp [parkStep]
    rw [Finset.card_insert_of_notMem (firstFree_notMem st.1 p)]
    omega

lemma parkOcc_card (L : List ℕ) : (parkOcc L).card = L.length := by
  unfold parkOcc parkState
  simpa using parkOcc_foldl_card L (∅, [])

/-- Abelian swap lemma for `firstFree`: swapping two adjacent cars preserves the occupied set! -/
lemma insert_firstFree_comm (occ : Finset ℕ) (a b : ℕ) :
    insert (firstFree (insert (firstFree occ a) occ) b) (insert (firstFree occ a) occ) =
    insert (firstFree (insert (firstFree occ b) occ) a) (insert (firstFree occ b) occ) := by
  set sa := firstFree occ a
  set sb := firstFree occ b
  by_cases hab : sa = sb
  · rw [hab]
    have h1 : firstFree (insert sb occ) b = firstFree (insert sb occ) a := by
      -- Since `sa = sb`, every spot in `[a, sb)` and `[b, sb)` is in `occ`, so `firstFree (insert sb occ)`
      -- for both `a` and `b` is `firstFree (insert sb occ) (sb + 1)`!
      have heq : ∀ x, firstFree occ x = sb → firstFree (insert sb occ) x = firstFree (insert sb occ) (sb + 1) := by
        intro x hx
        rw [firstFree_eq_iff]
        have hxle : x ≤ sb := hx ▸ firstFree_ge occ x
        have hgt : sb + 1 ≤ firstFree (insert sb occ) (sb + 1) := firstFree_ge _ _
        refine ⟨by omega, firstFree_notMem _ _, fun t hxt hlt => ?_⟩
        by_cases ht1 : t < sb
        · exact Finset.mem_insert_of_mem (mem_of_le_of_lt_firstFree hxt (hx.symm ▸ ht1))
        · by_cases ht2 : t = sb
          · subst ht2; exact Finset.mem_insert_self _ _
          · exact mem_of_le_of_lt_firstFree (by omega) hlt
      rw [heq b rfl, heq a hab]
    rw [h1]
  · have hfb : firstFree (insert sa occ) b = sb := by
      rw [firstFree_eq_iff]
      refine ⟨firstFree_ge occ b, ?_, fun t hbt hlt => Finset.mem_insert_of_mem (mem_of_le_of_lt_firstFree hbt hlt)⟩
      rw [Finset.mem_insert]; push Not
      exact ⟨Ne.symm hab, firstFree_notMem occ b⟩
    have hfa : firstFree (insert sb occ) a = sa := by
      rw [firstFree_eq_iff]
      refine ⟨firstFree_ge occ a, ?_, fun t hat hlt => Finset.mem_insert_of_mem (mem_of_le_of_lt_firstFree hat hlt)⟩
      rw [Finset.mem_insert]; push Not
      exact ⟨hab, firstFree_notMem occ a⟩
    rw [hfb, hfa, Finset.insert_comm]

lemma parkOcc_foldl_eq (L : List ℕ) (occ : Finset ℕ) (log1 log2 : List (ℕ × ℕ)) :
    (L.foldl parkStep (occ, log1)).1 = (L.foldl parkStep (occ, log2)).1 := by
  induction L generalizing occ log1 log2 with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, parkStep]
    exact ih _ _ _

/-- Permutation invariance (Abelian property) of `parkOcc`. -/
lemma parkOcc_perm_gen {L1 L2 : List ℕ} (h : L1.Perm L2) (occ : Finset ℕ) :
    (L1.foldl parkStep (occ, [])).1 = (L2.foldl parkStep (occ, [])).1 := by
  induction h generalizing occ with
  | nil => rfl
  | cons x _ ih =>
    rename_i l1 l2 _
    simp only [List.foldl_cons, parkStep]
    rw [parkOcc_foldl_eq l1 _ _ [], parkOcc_foldl_eq l2 _ _ []]
    exact ih _
  | swap x y l =>
    simp only [List.foldl_cons, parkStep]
    rw [parkOcc_foldl_eq l _ _ [], insert_firstFree_comm]; exact (parkOcc_foldl_eq l _ _ _).symm
  | trans _ _ ih1 ih2 =>
    exact (ih1 occ).trans (ih2 occ)

lemma parkOcc_perm {L1 L2 : List ℕ} (h : L1.Perm L2) : parkOcc L1 = parkOcc L2 :=
  parkOcc_perm_gen h ∅

/-- Shift equivariance of `firstFree` and `parkOcc`: adding `d` to every preference shifts every occupied spot by `+ d`. -/
lemma firstFree_image_add (occ : Finset ℕ) (p d : ℕ) :
    firstFree (occ.image (· + d)) (p + d) = firstFree occ p + d := by
  rw [firstFree_eq_iff]
  refine ⟨by have := firstFree_ge occ p; omega, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxd⟩
    have hxeq : x = firstFree occ p := by omega
    exact firstFree_notMem occ p (hxeq ▸ hx)
  · intro t hpt hlt
    refine Finset.mem_image.mpr ⟨t - d, ?_, by omega⟩
    exact mem_of_le_of_lt_firstFree (occ := occ) (p := p) (s := t - d) (by omega) (by omega)

lemma parkOcc_map_add_gen (L : List ℕ) (occ : Finset ℕ) (d : ℕ) :
    ((L.map (· + d)).foldl parkStep (occ.image (· + d), [])).1 =
    (L.foldl parkStep (occ, [])).1.image (· + d) := by
  induction L generalizing occ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons, parkStep]
    rw [firstFree_image_add, ← Finset.image_insert (f := fun x => x + d)]
    rw [parkOcc_foldl_eq (ps.map (· + d)) _ _ [], parkOcc_foldl_eq ps _ _ []]
    exact ih _

lemma parkOcc_map_add (L : List ℕ) (d : ℕ) :
    parkOcc (L.map (· + d)) = (parkOcc L).image (· + d) := by
  unfold parkOcc parkState
  simpa using parkOcc_map_add_gen L ∅ d

/-- Locality of `parkState` below a threshold `j`: cars with preference `≥ j` never touch
spots `< j` and never affect whether any spot `< j` is lucky! -/
lemma parkState_filter_lt_gen (L : List ℕ) (j : ℕ)
    (occ1 occ2 : Finset ℕ) (log1 log2 : List (ℕ × ℕ))
    (hocc : ∀ x < j, x ∈ occ1 ↔ x ∈ occ2)
    (hlog : ∀ x < j, (x, x) ∈ log1 ↔ (x, x) ∈ log2) :
    (∀ x < j, x ∈ (L.foldl parkStep (occ1, log1)).1 ↔
      x ∈ ((L.filter (fun p => decide (p < j))).foldl parkStep (occ2, log2)).1) ∧
    (∀ x < j, (x, x) ∈ (L.foldl parkStep (occ1, log1)).2 ↔
      (x, x) ∈ ((L.filter (fun p => decide (p < j))).foldl parkStep (occ2, log2)).2) := by
  induction L generalizing occ1 occ2 log1 log2 with
  | nil => exact ⟨hocc, hlog⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hp : p < j
    · simp only [decide_eq_true hp, ↓reduceIte, List.foldl_cons, parkStep]
      -- Compare `firstFree occ1 p` and `firstFree occ2 p`:
      -- either both `< j` and equal, or both `≥ j`!
      have hff : (firstFree occ1 p < j ∧ firstFree occ2 p = firstFree occ1 p) ∨
          (j ≤ firstFree occ1 p ∧ j ≤ firstFree occ2 p) := by
        by_cases h1 : firstFree occ1 p < j
        · left
          refine ⟨h1, ?_⟩
          rw [firstFree_eq_iff]
          refine ⟨firstFree_ge occ1 p, ?_, fun t hpt hlt => ?_⟩
          · rw [← hocc _ h1]; exact firstFree_notMem occ1 p
          · rw [← hocc _ (by omega)]; exact mem_of_le_of_lt_firstFree hpt hlt
        · right
          refine ⟨by omega, ?_⟩
          by_contra h2
          push Not at h2
          have hnot1 : firstFree occ2 p ∉ occ1 := by
            rw [hocc _ h2]; exact firstFree_notMem occ2 p
          have hle1 : firstFree occ1 p ≤ firstFree occ2 p :=
            Nat.find_min' (exists_free_ge occ1 p) ⟨firstFree_ge occ2 p, hnot1⟩
          omega
      apply ih
      · intro x hx
        simp only [Finset.mem_insert]
        rcases hff with ⟨_, heq⟩ | ⟨hge1, hge2⟩
        · rw [heq, hocc x hx]
        · have hn1 : x ≠ firstFree occ1 p := by omega
          have hn2 : x ≠ firstFree occ2 p := by omega
          simp [hn1, hn2, hocc x hx]
      · intro x hx
        simp only [List.mem_cons, Prod.mk.injEq]
        rcases hff with ⟨_, heq⟩ | ⟨hge1, hge2⟩
        · rw [heq, hlog x hx]
        · have hn1 : x ≠ firstFree occ1 p := by omega
          have hn2 : x ≠ firstFree occ2 p := by omega
          simp [hn1, hn2, hlog x hx]
    · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, parkStep]
      have hge : j ≤ firstFree occ1 p := le_trans (by omega) (firstFree_ge occ1 p)
      apply ih
      · intro x hx
        simp only [Finset.mem_insert, show x ≠ firstFree occ1 p by omega, false_or]
        exact hocc x hx
      · intro x hx
        simp only [List.mem_cons, Prod.mk.injEq, show x ≠ firstFree occ1 p by omega, and_false, false_or]
        exact hlog x hx

lemma parkState_filter_lt (L : List ℕ) (j : ℕ) :
    (∀ x < j, x ∈ parkOcc L ↔ x ∈ parkOcc (L.filter (fun p => decide (p < j)))) ∧
    (∀ x < j, IsLuckySpot L x ↔ IsLuckySpot (L.filter (fun p => decide (p < j))) x) :=
  parkState_filter_lt_gen L j ∅ ∅ [] [] (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

/-- Pigeonhole lemma: if every element of `occ` is `< n` and `occ.card = n`, then `occ = range n`. -/
lemma eq_range_of_card_eq_of_lt {occ : Finset ℕ} {n : ℕ} (hcard : occ.card = n) (hlt : ∀ s ∈ occ, s < n) :
    occ = range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs; exact mem_range.mpr (hlt s hs)
  · rw [card_range, hcard]

/-- Splitting a list `L` of length `n` at threshold `j ≤ n`:
`L` parks inside `range n` iff `L.filter (· < j)` fills all of `range j` AND
`(L.filter (j ≤ ·)).map (· - j)` parks inside `range (n - j)`! -/
lemma parkOcc_lt_iff_split (L : List ℕ) (j : ℕ) (hjn : j ≤ L.length) :
    (∀ s ∈ parkOcc L, s < L.length) ↔
    (∀ x < j, x ∈ parkOcc (L.filter (fun p => decide (p < j)))) ∧
    (∀ y ∈ parkOcc ((L.filter (fun p => decide (j ≤ p))).map (· - j)), y < L.length - j) := by
  set n := L.length
  set L1 := L.filter (fun p => decide (p < j))
  set L2raw := L.filter (fun p => decide (j ≤ p))
  set L2 := L2raw.map (· - j)
  have hperm : L.Perm (L2raw ++ L1) := by
    have hcomp : ∀ p, decide (j ≤ p) = !decide (p < j) := fun p => by
      by_cases h : p < j
      · simp [h, show ¬ (j ≤ p) by omega]
      · simp [h, show j ≤ p by omega]
    have h1 : L2raw = L.filter (fun p => !decide (p < j)) := by
      dsimp [L2raw]; simp_rw [hcomp]
    rw [h1]
    have hpf : ∀ (M : List ℕ) (f : ℕ → Bool), (M.filter f ++ M.filter (fun x => !f x)).Perm M := by
      intro M f
      induction M with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons]
        cases hfa : f a
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact List.perm_middle.trans (List.Perm.cons a ih)
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
          exact List.Perm.cons a ih
    exact (hpf L (fun p => decide (p < j))).symm.trans List.perm_append_comm
  have hL2raw : L2raw = L2.map (· + j) := by
    dsimp [L2]
    rw [List.map_map]
    symm
    have hmap : ∀ (M : List ℕ), (∀ p ∈ M, j ≤ p) → M.map ((· + j) ∘ (· - j)) = M := by
      intro M hM
      induction M with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, Function.comp_apply]
        have ha : j ≤ a := hM a (List.mem_cons_self ..)
        rw [Nat.sub_add_cancel ha, ih (fun q hq => hM q (List.mem_cons_of_mem _ hq))]
    exact hmap L2raw (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have hocc_eq : parkOcc L = (L1.foldl parkStep (parkOcc L2raw, [])).1 := by
    rw [parkOcc_perm hperm]
    unfold parkOcc parkState
    rw [List.foldl_append]
    exact parkOcc_foldl_eq L1 _ _ []
  have hL2_occ : parkOcc L2raw = (parkOcc L2).image (· + j) := by
    rw [hL2raw, parkOcc_map_add]
  have hL2_sub : parkOcc L2raw ⊆ parkOcc L := by
    rw [hocc_eq]
    have hsub_fold : ∀ (M : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (M.foldl parkStep st).1 := by
      intro M
      induction M with
      | nil => intro st; exact Subset.rfl
      | cons p ps ih =>
        intro st
        simp only [List.foldl_cons]
        exact Subset.trans (Finset.subset_insert _ _) (ih (parkStep st p))
    exact hsub_fold L1 (parkOcc L2raw, [])
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [← (parkState_filter_lt L j).1 x hx]
      have heq := eq_range_of_card_eq_of_lt (parkOcc_card L) hall
      rw [heq]; exact mem_range.mpr (by omega)
    · intro y hy
      have hmem : y + j ∈ parkOcc L := hL2_sub (hL2_occ ▸ Finset.mem_image_of_mem _ hy)
      have hlt := hall (y + j) hmem
      omega
  · rintro ⟨h1, h2⟩
    -- Suppose for contradiction some `s ∈ parkOcc L` satisfies `s ≥ n`.
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨s, hs_mem, hsn⟩
    -- Every spot in `parkOcc L2raw` is `< n` (from `h2`).
    have hL2_lt : ∀ x ∈ parkOcc L2raw, x < n := by
      intro x hx
      rw [hL2_occ] at hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have := h2 y hy; omega
    -- Show that whenever `M` (all preferences `< j`) runs from `occ` (all elements `< n`) and produces
    -- some `s ≥ n`, the final occupied set contains `Ico j n`!
    have hfill_high : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)),
        (∀ p ∈ M, p < j) → (∀ x ∈ occ, x < n) →
        (∃ s ∈ (M.foldl parkStep (occ, log)).1, n ≤ s) →
        ∀ t, j ≤ t → t < n → t ∈ (M.foldl parkStep (occ, log)).1 := by
      intro M
      induction M with
      | nil =>
        intro occ _ _ hocc ⟨s, hs, hsn'⟩
        exact absurd (hocc s hs) (by omega)
      | cons p ps ih =>
        intro occ log hM hocc hex
        simp only [List.foldl_cons, parkStep] at hex ⊢
        have hp : p < j := hM p (List.mem_cons_self ..)
        by_cases hff : n ≤ firstFree occ p
        · -- Every `t ∈ [j, n)` satisfies `p ≤ t < firstFree occ p`, so `t ∈ occ`, hence in the final set!
          intro t hjt htn
          have ht_occ : t ∈ occ := mem_of_le_of_lt_firstFree (occ := occ) (p := p) (s := t) (by omega) (by omega)
          have hsub_fold : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
            intro K; induction K with
            | nil => intro st; exact Subset.rfl
            | cons q qs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st q))
          exact hsub_fold ps _ (Finset.mem_insert_of_mem ht_occ)
        · apply ih
          · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · omega
            · exact hocc x hx'
          · exact hex
    have hhigh : ∀ t, j ≤ t → t < n → t ∈ parkOcc L := by
      rw [hocc_eq]
      refine hfill_high L1 (parkOcc L2raw) [] (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2) hL2_lt ?_
      exact ⟨s, hocc_eq ▸ hs_mem, hsn⟩
    have hlow : ∀ t, t < j → t ∈ parkOcc L := fun t ht => (parkState_filter_lt L j).1 t ht |>.mpr (h1 t ht)
    -- Therefore `insert s (range n) ⊆ parkOcc L`, so `(parkOcc L).card ≥ n + 1`, contradicting `parkOcc_card L = n`!
    have hsub : insert s (range n) ⊆ parkOcc L := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hs_mem
      · have htn : t < n := mem_range.mp ht'
        by_cases htj : t < j
        · exact hlow t htj
        · exact hhigh t (by omega) htn
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [show ¬ (s < n) by omega]), card_range, parkOcc_card] at hcard_le
    omega


/-! ### Circle Parking on `ZMod m`, Pollak's Theorem & Unrestricted Lucky-Spot Formula -/

lemma exists_circle_free {m : ℕ} [NeZero m] (occ : Finset (ZMod m)) (hcard : occ.card < m) (p : ZMod m) :
    ∃ d : ℕ, p + (d : ZMod m) ∉ occ := by
  by_contra hall
  push Not at hall
  have huniv : Finset.univ ⊆ occ := by
    intro x _
    have hmem := hall (x - p).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at hmem
    exact hmem
  have hle := Finset.card_le_card huniv
  rw [Finset.card_univ, ZMod.card] at hle
  omega

noncomputable def circleFirstFree {m : ℕ} [NeZero m] (occ : Finset (ZMod m)) (p : ZMod m) : ZMod m :=
  if h : occ.card < m then p + (Nat.find (exists_circle_free occ h p) : ZMod m) else p

lemma circleFirstFree_notMem {m : ℕ} [NeZero m] {occ : Finset (ZMod m)} (h : occ.card < m) (p : ZMod m) :
    circleFirstFree occ p ∉ occ := by
  unfold circleFirstFree
  rw [dif_pos h]
  exact Nat.find_spec (exists_circle_free occ h p)

lemma circleFirstFree_of_notMem {m : ℕ} [NeZero m] {occ : Finset (ZMod m)} (h : occ.card < m) {p : ZMod m}
    (hp : p ∉ occ) : circleFirstFree occ p = p := by
  unfold circleFirstFree
  rw [dif_pos h]
  have h0 : Nat.find (exists_circle_free occ h p) = 0 :=
    Nat.le_zero.mp (Nat.find_min' (exists_circle_free occ h p) (by simpa using hp))
  simp [h0]

lemma circleFirstFree_image_add {m : ℕ} [NeZero m] (occ : Finset (ZMod m)) (p c : ZMod m) :
    circleFirstFree (occ.image (· + c)) (p + c) = circleFirstFree occ p + c := by
  unfold circleFirstFree
  have hcard : (occ.image (· + c)).card = occ.card :=
    Finset.card_image_of_injective occ (add_left_injective c)
  by_cases h : occ.card < m
  · have h' : (occ.image (· + c)).card < m := hcard ▸ h
    rw [dif_pos h', dif_pos h]
    have hfind : Nat.find (exists_circle_free (occ.image (· + c)) h' (p + c)) =
        Nat.find (exists_circle_free occ h p) := by
      congr 1; ext d
      simp only [Finset.mem_image, not_exists, not_and]
      constructor
      · intro h1 hmem; exact h1 (p + d) hmem (by ring)
      · intro h1 x hx heq
        have : x = p + d := by
          apply add_right_cancel (b := c)
          rw [heq]; ring
        exact h1 (this ▸ hx)
    rw [hfind]; ring
  · have h' : ¬ (occ.image (· + c)).card < m := hcard ▸ h
    rw [dif_neg h', dif_neg h]

noncomputable def circleStep (m : ℕ) [NeZero m]
    (st : Finset (ZMod m) × List (ZMod m × ZMod m)) (p : ZMod m) :
    Finset (ZMod m) × List (ZMod m × ZMod m) :=
  if st.1.card < m then
    let s := circleFirstFree st.1 p
    (insert s st.1, (p, s) :: st.2)
  else st

noncomputable def circleState (m : ℕ) [NeZero m] (L : List (ZMod m)) :
    Finset (ZMod m) × List (ZMod m × ZMod m) :=
  L.foldl (circleStep m) (∅, [])

noncomputable def circleOcc (m : ℕ) [NeZero m] (L : List (ZMod m)) : Finset (ZMod m) :=
  (circleState m L).1

noncomputable def circleLog (m : ℕ) [NeZero m] (L : List (ZMod m)) : List (ZMod m × ZMod m) :=
  (circleState m L).2

lemma circleOcc_foldl_card {m : ℕ} [NeZero m] (L : List (ZMod m))
    (st : Finset (ZMod m) × List (ZMod m × ZMod m)) (h : st.1.card + L.length ≤ m) :
    (L.foldl (circleStep m) st).1.card = st.1.card + L.length := by
  induction L generalizing st with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.length_cons] at h ⊢
    have hlt : st.1.card < m := by omega
    have hstep : circleStep m st p = (insert (circleFirstFree st.1 p) st.1, (p, circleFirstFree st.1 p) :: st.2) := by
      unfold circleStep; rw [if_pos hlt]
    rw [hstep, ih]
    · rw [Finset.card_insert_of_notMem (circleFirstFree_notMem hlt p)]; omega
    · rw [Finset.card_insert_of_notMem (circleFirstFree_notMem hlt p)]; omega

lemma circleOcc_card {m : ℕ} [NeZero m] (L : List (ZMod m)) (h : L.length ≤ m) :
    (circleOcc m L).card = L.length := by
  unfold circleOcc circleState
  simpa using circleOcc_foldl_card L (∅, []) (by simpa using h)

/-- Cyclic shift equivariance of `circleState`: adding `c` to every preference shifts both
`circleOcc` and `circleLog` by `+ c`! -/
lemma circleState_map_add_gen {m : ℕ} [NeZero m] (L : List (ZMod m)) (c : ZMod m)
    (st : Finset (ZMod m) × List (ZMod m × ZMod m)) :
    ((L.map (· + c)).foldl (circleStep m) (st.1.image (· + c), st.2.map (fun x => (x.1 + c, x.2 + c)))) =
    ((L.foldl (circleStep m) st).1.image (· + c), (L.foldl (circleStep m) st).2.map (fun x => (x.1 + c, x.2 + c))) := by
  induction L generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hcard : (st.1.image (· + c)).card = st.1.card :=
      Finset.card_image_of_injective st.1 (add_left_injective c)
    by_cases hlt : st.1.card < m
    · have h1 : circleStep m st p = (insert (circleFirstFree st.1 p) st.1, (p, circleFirstFree st.1 p) :: st.2) := by
        unfold circleStep; rw [if_pos hlt]
      have h2 : circleStep m (st.1.image (· + c), st.2.map (fun x => (x.1 + c, x.2 + c))) (p + c) =
          ((insert (circleFirstFree st.1 p) st.1).image (· + c),
           ((p, circleFirstFree st.1 p) :: st.2).map (fun x => (x.1 + c, x.2 + c))) := by
        unfold circleStep
        dsimp only
        rw [hcard, if_pos hlt, circleFirstFree_image_add, Finset.image_insert, List.map_cons]
      rw [h1, h2]
      exact ih (insert (circleFirstFree st.1 p) st.1, (p, circleFirstFree st.1 p) :: st.2)
    · have h1 : circleStep m st p = st := by unfold circleStep; rw [if_neg hlt]
      have h2 : circleStep m (st.1.image (· + c), st.2.map (fun x => (x.1 + c, x.2 + c))) (p + c) =
          (st.1.image (· + c), st.2.map (fun x => (x.1 + c, x.2 + c))) := by
        unfold circleStep; dsimp only; rw [hcard, if_neg hlt]
      rw [h1, h2]
      exact ih st

lemma circleOcc_map_add {m : ℕ} [NeZero m] (L : List (ZMod m)) (c : ZMod m) :
    circleOcc m (L.map (· + c)) = (circleOcc m L).image (· + c) := by
  unfold circleOcc circleState
  have h := congrArg Prod.fst (circleState_map_add_gen L c (∅, []))
  simpa using h

lemma circleLog_map_add {m : ℕ} [NeZero m] (L : List (ZMod m)) (c : ZMod m) :
    circleLog m (L.map (· + c)) = (circleLog m L).map (fun x => (x.1 + c, x.2 + c)) := by
  unfold circleLog circleState
  have h := congrArg Prod.snd (circleState_map_add_gen L c (∅, []))
  simpa using h

/-- Line-to-circle equivalence when all cars stay `< m`:
if `L : List ℕ` has all entries `< m`, then `(∀ x ∈ parkOcc L, x < m - 1)` iff
`(m - 1 : ZMod m) ∉ circleOcc m (L.map Nat.cast)` (assuming `L.length < m`)! -/
lemma line_circle_no_exit_iff {m : ℕ} [NeZero m] (L : List ℕ) (hL_len : L.length < m)
    (hL_lt : ∀ p ∈ L, p < m) :
    (∀ x ∈ parkOcc L, x < m - 1) ↔
    (((m - 1 : ℕ) : ZMod m) ∉ circleOcc m (L.map Nat.cast)) := by
  -- Prove by induction on `L` generalized over `(occ, log)` matching `cocc = occ.image Nat.cast`
  -- as long as `m - 1 ∉ occ` and `∀ x ∈ occ, x < m - 1`!
  have hgen : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)) (clog : List (ZMod m × ZMod m)),
      occ.card + M.length < m → (∀ p ∈ M, p < m) → (∀ x ∈ occ, x < m - 1) →
      ((∀ x ∈ (M.foldl parkStep (occ, log)).1, x < m - 1) ↔
       (((m - 1 : ℕ) : ZMod m) ∉ ((M.map Nat.cast).foldl (circleStep m) (occ.image Nat.cast, clog)).1)) := by
    intro M
    induction M with
    | nil =>
      intro occ _ _ _ _ hocc
      simp only [List.foldl_nil, List.map_nil]
      refine iff_of_true hocc ?_
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
      have hxlt := hocc x hx
      have hm_pos : 0 < m := NeZero.pos m
      have hval : x = m - 1 := by
        have h1 := congrArg ZMod.val hxeq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
        exact h1
      omega
    | cons p ps ih =>
      intro occ log clog hlen hM hocc
      simp only [List.foldl_cons, List.map_cons, List.length_cons] at hlen ⊢
      have hp : p < m := hM p (List.mem_cons_self ..)
      have hm_pos : 0 < m := NeZero.pos m
      have hcard_im : (occ.image (Nat.cast : ℕ → ZMod m)).card = occ.card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        have hxlt := hocc x hx
        have hylt := hocc y hy
        have h1 := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      have hlt_m : (occ.image (Nat.cast : ℕ → ZMod m)).card < m := by omega
      have hstep : circleStep m (occ.image Nat.cast, clog) (p : ZMod m) =
          (insert (circleFirstFree (occ.image Nat.cast) (p : ZMod m)) (occ.image Nat.cast),
           ((p : ZMod m), circleFirstFree (occ.image Nat.cast) (p : ZMod m)) :: clog) := by
        unfold circleStep; rw [if_pos hlt_m]
      rw [hstep]
      -- Compute `firstFree occ p` and `circleFirstFree (occ.image Nat.cast) (p : ZMod m)`:
      -- Since `m - 1 ∉ occ` and `p < m`, `firstFree occ p ≤ m - 1`!
      have hff_le : firstFree occ p ≤ m - 1 := by
        apply Nat.find_min' (exists_free_ge occ p)
        refine ⟨by omega, fun hmem => by have := hocc _ hmem; omega⟩
      -- And `circleFirstFree (occ.image Nat.cast) p = (firstFree occ p : ZMod m)`!
      have hcff_eq : circleFirstFree (occ.image Nat.cast) (p : ZMod m) = (firstFree occ p : ZMod m) := by
        unfold circleFirstFree
        rw [dif_pos hlt_m]
        have hfind : Nat.find (exists_circle_free (occ.image Nat.cast) hlt_m (p : ZMod m)) = firstFree occ p - p := by
          apply le_antisymm
          · apply Nat.find_min'
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
            have hxlt := hocc x hx
            have hadd : (p : ZMod m) + ((firstFree occ p - p : ℕ) : ZMod m) = (firstFree occ p : ZMod m) := by
              rw [← Nat.cast_add, Nat.add_sub_cancel' (firstFree_ge occ p)]
            rw [hadd] at hxeq
            have h1 := congrArg ZMod.val hxeq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
            exact firstFree_notMem occ p (h1 ▸ hx)
          · by_contra hlt
            push Not at hlt
            set d := Nat.find (exists_circle_free (occ.image Nat.cast) hlt_m (p : ZMod m))
            have hspec : (p : ZMod m) + (d : ZMod m) ∉ occ.image Nat.cast :=
              Nat.find_spec (exists_circle_free (occ.image Nat.cast) hlt_m (p : ZMod m))
            have hpd_lt : p + d < firstFree occ p := by
              have := firstFree_ge occ p; omega
            have hpd_mem : p + d ∈ occ := mem_of_le_of_lt_firstFree (by omega) hpd_lt
            exact hspec (by rw [← Nat.cast_add]; exact Finset.mem_image_of_mem _ hpd_mem)
        rw [hfind, ← Nat.cast_add, Nat.add_sub_cancel' (firstFree_ge occ p)]
      rw [hcff_eq]
      by_cases hff_eq : firstFree occ p = m - 1
      · -- Both sides are FALSE!
        have hsub_line : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
          intro K; induction K with
          | nil => intro st; exact Subset.rfl
          | cons q qs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st q))
        have hsub_circ : ∀ (K : List (ZMod m)) (st : Finset (ZMod m) × List (ZMod m × ZMod m)), st.1 ⊆ (K.foldl (circleStep m) st).1 := by
          intro K; induction K with
          | nil => intro st; exact Subset.rfl
          | cons q qs ihK =>
            intro st; simp only [List.foldl_cons]
            by_cases hlt2 : st.1.card < m
            · have hstep2 : circleStep m st q = (insert (circleFirstFree st.1 q) st.1, (q, circleFirstFree st.1 q) :: st.2) := by
                unfold circleStep; rw [if_pos hlt2]
              rw [hstep2]
              exact Subset.trans (Finset.subset_insert _ _) (ihK (insert (circleFirstFree st.1 q) st.1, (q, circleFirstFree st.1 q) :: st.2))
            · have hstep2 : circleStep m st q = st := by unfold circleStep; rw [if_neg hlt2]
              rw [hstep2]; exact ihK st
        constructor
        · intro hall
          have hmem : m - 1 ∈ (ps.foldl parkStep (parkStep (occ, log) p)).1 :=
            hsub_line ps (parkStep (occ, log) p) (by dsimp [parkStep]; rw [hff_eq]; exact Finset.mem_insert_self _ _)
          have := hall (m - 1) hmem; omega
        · intro hnot
          have hmem : ((m - 1 : ℕ) : ZMod m) ∈ ((ps.map Nat.cast).foldl (circleStep m)
              (insert (firstFree occ p : ZMod m) (occ.image Nat.cast), ((p : ZMod m), (firstFree occ p : ZMod m)) :: clog)).1 :=
            hsub_circ (ps.map Nat.cast) _ (by rw [hff_eq]; exact Finset.mem_insert_self _ _)
          exact absurd hmem hnot
      · -- `firstFree occ p < m - 1`: recurse!
        have hff_lt : firstFree occ p < m - 1 := by omega
        dsimp [parkStep]
        rw [← Finset.image_insert (f := (Nat.cast : ℕ → ZMod m))]
        apply ih
        · rw [Finset.card_insert_of_notMem (firstFree_notMem occ p)]; omega
        · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hff_lt
          · exact hocc x hx'
  unfold parkOcc parkState circleOcc circleState
  simpa using hgen L ∅ [] [] (by simpa using hL_len) hL_lt (by simp)

/-- **Pollak's Circle Theorem**: for all `s ≤ t`,
`(t + 1) * noExitCount s t = (t + 1 - s) * (t + 1) ^ s`. -/
theorem pollak_no_exit_count (s t : ℕ) (hst : s ≤ t) :
    (t + 1) * noExitCount s t = (t + 1 - s) * (t + 1) ^ s := by
  set m := t + 1
  have : NeZero m := ⟨by omega⟩
  -- Double count `S = {(α, e) : (Fin s → ZMod m) × ZMod m | e ∉ circleOcc m (List.ofFn α)}`!
  let _ := Classical.decPred (fun p : (Fin s → ZMod m) × ZMod m => p.2 ∉ circleOcc m (List.ofFn p.1))
  set S := Finset.univ.filter (fun p : (Fin s → ZMod m) × ZMod m => p.2 ∉ circleOcc m (List.ofFn p.1))
  -- Count 1: group by `α : Fin s → ZMod m`
  have h1 : S.card = (m - s) * m ^ s := by
    have hfiber : S.card = ∑ α : Fin s → ZMod m, (Finset.univ.filter (fun e : ZMod m => e ∉ circleOcc m (List.ofFn α))).card := by
      dsimp [S]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun α _ => by rw [Finset.card_filter]; refine sum_congr rfl fun _ _ => by simp
    rw [hfiber]
    have hconst : ∀ α : Fin s → ZMod m,
        (Finset.univ.filter (fun e : ZMod m => e ∉ circleOcc m (List.ofFn α))).card = m - s := by
      intro α
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
      have hfilt : Finset.univ.filter (fun e : ZMod m => e ∈ circleOcc m (List.ofFn α)) = circleOcc m (List.ofFn α) := by
        ext e; simp
      rw [hfilt, circleOcc_card (List.ofFn α) (by rw [List.length_ofFn]; omega), List.length_ofFn]
    simp_rw [hconst, sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- Count 2: group by `e : ZMod m`, each fiber has size `noExitCount s t`!
  have h2 : S.card = m * noExitCount s t := by
    have hfiber : S.card = ∑ e : ZMod m, (Finset.univ.filter (fun α : Fin s → ZMod m => e ∉ circleOcc m (List.ofFn α))).card := by
      dsimp [S]
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun e _ => by rw [Finset.card_filter]; refine sum_congr rfl fun _ _ => by simp
    rw [hfiber]
    have heq : ∀ e : ZMod m,
        (Finset.univ.filter (fun α : Fin s → ZMod m => e ∉ circleOcc m (List.ofFn α))).card = noExitCount s t := by
      intro e
      -- Biject with `noExitCount s t` via shifting by `+(t - e)` so `e` becomes `(t : ZMod m)`!
      let _ := Classical.decPred (fun α : Fin s → Fin t => ∀ x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ))), x < t)
      unfold noExitCount
      refine Finset.card_bij
        (fun α hα => fun i : Fin s =>
          ⟨((α i + ((t : ZMod m) - e)).val), by
            have hnot : e ∉ circleOcc m (List.ofFn α) := (Finset.mem_filter.mp hα).2
            have hshift : (t : ZMod m) ∉ circleOcc m (List.ofFn (fun k => α k + ((t : ZMod m) - e))) := by
              have hlist : List.ofFn (fun k => α k + ((t : ZMod m) - e)) =
                  (List.ofFn α).map (· + ((t : ZMod m) - e)) := by
                rw [List.map_ofFn]; rfl
              rw [hlist, circleOcc_map_add]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
              have : x = e := by
                apply add_right_cancel (b := (t : ZMod m) - e)
                rw [hxeq]; ring
              exact hnot (this ▸ hx)
            -- Since `(t : ZMod m) ∉ circleOcc`, no car prefers `(t : ZMod m)` (Wait: `t` IS `m - 1`, so `val < m` and `val ≠ t`!)
            have hval_lt : (α i + ((t : ZMod m) - e)).val < m := ZMod.val_lt _
            have hne_t : (α i + ((t : ZMod m) - e)).val ≠ t := by
              intro hval_eq
              -- If some car has preference `(t : ZMod m)`, then `(t : ZMod m)` MUST be occupied!
              have hmem_t : (t : ZMod m) ∈ circleOcc m (List.ofFn (fun k => α k + ((t : ZMod m) - e))) := by
                have hline := (line_circle_no_exit_iff (m := m)
                  (List.ofFn (fun k => (α k + ((t : ZMod m) - e)).val))
                  (by rw [List.length_ofFn]; omega)
                  (fun p hp => by
                    rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact ZMod.val_lt _)).mpr
                have hmap : (List.ofFn (fun k => (α k + ((t : ZMod m) - e)).val)).map (Nat.cast : ℕ → ZMod m) =
                    List.ofFn (fun k => α k + ((t : ZMod m) - e)) := by
                  rw [List.map_ofFn]; congr 1; ext k; exact ZMod.natCast_zmod_val _
                rw [hmap, show m - 1 = t by omega] at hline
                have hall := hline hshift
                -- In `parkOcc`, every preference `p` satisfies `∃ x ∈ parkOcc, p ≤ x`? Even simpler:
                -- `p ∈ L` means at the step `p` parks, `firstFree occ p ≥ p`, so `firstFree occ p ∈ parkOcc`!
                -- Wait: we know `p = t` is in `L`, so `firstFree occ t ≥ t`, contradicting `∀ x ∈ parkOcc, x < t`!
                have hpref_le : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)) (q : ℕ),
                    q ∈ M → ∃ x ∈ (M.foldl parkStep (occ, log)).1, q ≤ x := by
                  intro M
                  induction M with
                  | nil => intro _ _ _ hq; cases hq
                  | cons a as ihM =>
                    intro occ log q hq
                    simp only [List.foldl_cons]
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · have hsub_f : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
                        intro K; induction K with
                        | nil => intro st; exact Subset.rfl
                        | cons b bs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st b))
                      exact ⟨firstFree occ q, hsub_f as (parkStep (occ, log) q) (Finset.mem_insert_self _ _), firstFree_ge occ q⟩
                    · exact ihM _ _ q hq'
                have ht_in : t ∈ List.ofFn (fun k => (α k + ((t : ZMod m) - e)).val) :=
                  List.mem_ofFn.mpr ⟨i, hval_eq⟩
                rcases hpref_le _ ∅ [] t ht_in with ⟨x, hx, htx⟩
                have := hall x hx; omega
              exact hshift hmem_t
            omega⟩)
        ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        have hshift : (t : ZMod m) ∉ circleOcc m (List.ofFn (fun k => α k + ((t : ZMod m) - e))) := by
          have hlist : List.ofFn (fun k => α k + ((t : ZMod m) - e)) =
              (List.ofFn α).map (· + ((t : ZMod m) - e)) := by rw [List.map_ofFn]; rfl
          rw [hlist, circleOcc_map_add]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
          have : x = e := by apply add_right_cancel (b := (t : ZMod m) - e); rw [hxeq]; ring
          exact hα (this ▸ hx)
        have hline := (line_circle_no_exit_iff (m := m)
          (List.ofFn (fun k => (α k + ((t : ZMod m) - e)).val))
          (by rw [List.length_ofFn]; omega)
          (fun p hp => by rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact ZMod.val_lt _)).mpr
        have hmap : (List.ofFn (fun k => (α k + ((t : ZMod m) - e)).val)).map (Nat.cast : ℕ → ZMod m) =
            List.ofFn (fun k => α k + ((t : ZMod m) - e)) := by
          rw [List.map_ofFn]; congr 1; ext k; exact ZMod.natCast_zmod_val _
        rw [hmap, show m - 1 = t by omega] at hline
        exact hline hshift
      · intro α1 _ α2 _ h
        ext i
        have hi := congrArg (fun f : Fin s → Fin t => (f i : ℕ)) h
        dsimp at hi
        have h1 : α1 i + ((t : ZMod m) - e) = α2 i + ((t : ZMod m) - e) := by
          rw [← ZMod.natCast_zmod_val (α1 i + ((t : ZMod m) - e)),
              ← ZMod.natCast_zmod_val (α2 i + ((t : ZMod m) - e)), hi]
        exact add_right_cancel h1
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        refine ⟨fun i => (β i : ZMod m) - ((t : ZMod m) - e), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hline := (line_circle_no_exit_iff (m := m)
            (List.ofFn (fun k => (β k : ℕ)))
            (by rw [List.length_ofFn]; omega)
            (fun p hp => by rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; omega)).mp (by simpa [show m - 1 = t by omega] using hβ)
          have hlist : List.ofFn (fun k => (β k : ZMod m) - ((t : ZMod m) - e)) =
              ((List.ofFn (fun k => (β k : ℕ))).map (Nat.cast : ℕ → ZMod m)).map (· + (e - (t : ZMod m))) := by
            rw [List.map_ofFn, List.map_ofFn]; congr 1; ext k; dsimp; ring
          rw [hlist, circleOcc_map_add]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
          have : x = (t : ZMod m) := by
            apply add_right_cancel (b := e - (t : ZMod m))
            rw [hxeq]; ring
          rw [show m - 1 = t by omega] at hline
          exact hline (this ▸ hx)
        · ext i
          dsimp
          have h1 : ((β i : ZMod m) - ((t : ZMod m) - e) + ((t : ZMod m) - e)) = (β i : ZMod m) := by ring
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
    simp_rw [heq, sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← h2, h1]


/-! ### Unrestricted Lucky-Spot Formula (`allLuckyCount_eq_A_closed`) -/

/-- Once spot `s` is already in `occ`, no subsequent car can park at `s` (on the line). -/
lemma parkLog_mem_of_mem_occ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)) {s : ℕ} (hs : s ∈ occ) :
    ∀ p, (p, s) ∈ (M.foldl parkStep (occ, log)).2 ↔ (p, s) ∈ log := by
  induction M generalizing occ log with
  | nil => intro p; exact Iff.rfl
  | cons a as ih =>
    intro p
    simp only [List.foldl_cons, parkStep]
    rw [ih (insert (firstFree occ a) occ) ((a, firstFree occ a) :: log) (Finset.mem_insert_of_mem hs)]
    have hne : s ≠ firstFree occ a := fun h => firstFree_notMem occ a (h ▸ hs)
    simp [hne]

/-- Once spot `s` is already in `cocc`, no subsequent car can park at `s` (on the circle). -/
lemma circleLog_mem_of_mem_occ {m : ℕ} [NeZero m] (M : List (ZMod m))
    (cocc : Finset (ZMod m)) (clog : List (ZMod m × ZMod m)) {s : ZMod m} (hs : s ∈ cocc) :
    ∀ p, (p, s) ∈ (M.foldl (circleStep m) (cocc, clog)).2 ↔ (p, s) ∈ clog := by
  induction M generalizing cocc clog with
  | nil => intro p; exact Iff.rfl
  | cons a as ih =>
    intro p
    simp only [List.foldl_cons]
    by_cases hlt : cocc.card < m
    · have hstep : circleStep m (cocc, clog) a =
          (insert (circleFirstFree cocc a) cocc, (a, circleFirstFree cocc a) :: clog) := by
        unfold circleStep; rw [if_pos hlt]
      rw [hstep, ih _ _ (Finset.mem_insert_of_mem hs)]
      have hne : s ≠ circleFirstFree cocc a := fun h => circleFirstFree_notMem hlt a (h ▸ hs)
      simp [hne]
    · have hstep : circleStep m (cocc, clog) a = (cocc, clog) := by unfold circleStep; rw [if_neg hlt]
      rw [hstep]; exact ih cocc clog hs p

lemma circleLog_snd_mem_occ {j : ℕ} [NeZero j] (M : List (ZMod j))
    (cocc : Finset (ZMod j)) (clog : List (ZMod j × ZMod j))
    (h : ∀ x ∈ clog, x.2 ∈ cocc) :
    ∀ x ∈ (M.foldl (circleStep j) (cocc, clog)).2, x.2 ∈ (M.foldl (circleStep j) (cocc, clog)).1 := by
  induction M generalizing cocc clog with
  | nil => exact h
  | cons a as ih =>
    simp only [List.foldl_cons]
    by_cases hlt : cocc.card < j
    · have hstep : circleStep j (cocc, clog) a =
          (insert (circleFirstFree cocc a) cocc, (a, circleFirstFree cocc a) :: clog) := by
        unfold circleStep; rw [if_pos hlt]
      rw [hstep]
      apply ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h x hx')
    · have hstep : circleStep j (cocc, clog) a = (cocc, clog) := by unfold circleStep; rw [if_neg hlt]
      rw [hstep]; exact ih cocc clog h

/-- Line-to-circle equivalence for luckiness of spot `j - 1` when `L.length ≤ j` (`j ≥ 1`). -/
lemma line_circle_lucky_iff {j : ℕ} [NeZero j] (L : List ℕ) (hL_len : L.length ≤ j)
    (hL_lt : ∀ p ∈ L, p < j) :
    IsLuckySpot L (j - 1) ↔
    (((j - 1 : ℕ) : ZMod j), ((j - 1 : ℕ) : ZMod j)) ∈ circleLog j (L.map Nat.cast) := by
  have hj_pos : 0 < j := NeZero.pos j
  have hgen : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)) (clog : List (ZMod j × ZMod j)),
      occ.card + M.length ≤ j → (∀ p ∈ M, p < j) → (∀ x ∈ occ, x < j - 1) →
      ((j - 1, j - 1) ∈ log ↔ (((j - 1 : ℕ) : ZMod j), ((j - 1 : ℕ) : ZMod j)) ∈ clog) →
      ((j - 1, j - 1) ∈ (M.foldl parkStep (occ, log)).2 ↔
       (((j - 1 : ℕ) : ZMod j), ((j - 1 : ℕ) : ZMod j)) ∈ ((M.map Nat.cast).foldl (circleStep j) (occ.image Nat.cast, clog)).2) := by
    intro M
    induction M with
    | nil => intro _ _ _ _ _ _ hiff; simpa using hiff
    | cons p ps ih =>
      intro occ log clog hlen hM hocc hiff
      simp only [List.foldl_cons, List.map_cons, List.length_cons] at hlen ⊢
      have hp : p < j := hM p (List.mem_cons_self ..)
      have hcard_im : (occ.image (Nat.cast : ℕ → ZMod j)).card = occ.card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        have hxlt := hocc x hx; have hylt := hocc y hy
        have h1 := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      have hlt_j : (occ.image (Nat.cast : ℕ → ZMod j)).card < j := by omega
      have hstep : circleStep j (occ.image Nat.cast, clog) (p : ZMod j) =
          (insert (circleFirstFree (occ.image Nat.cast) (p : ZMod j)) (occ.image Nat.cast),
           ((p : ZMod j), circleFirstFree (occ.image Nat.cast) (p : ZMod j)) :: clog) := by
        unfold circleStep; rw [if_pos hlt_j]
      rw [hstep]
      have hff_le : firstFree occ p ≤ j - 1 :=
        Nat.find_min' (exists_free_ge occ p) ⟨by omega, fun hmem => by have := hocc _ hmem; omega⟩
      have hcff_eq : circleFirstFree (occ.image Nat.cast) (p : ZMod j) = (firstFree occ p : ZMod j) := by
        unfold circleFirstFree
        rw [dif_pos hlt_j]
        have hfind : Nat.find (exists_circle_free (occ.image Nat.cast) hlt_j (p : ZMod j)) = firstFree occ p - p := by
          apply le_antisymm
          · apply Nat.find_min'
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
            have hxlt := hocc x hx
            have hadd : (p : ZMod j) + ((firstFree occ p - p : ℕ) : ZMod j) = (firstFree occ p : ZMod j) := by
              rw [← Nat.cast_add, Nat.add_sub_cancel' (firstFree_ge occ p)]
            rw [hadd] at hxeq
            have h1 := congrArg ZMod.val hxeq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
            exact firstFree_notMem occ p (h1 ▸ hx)
          · by_contra hlt
            push Not at hlt
            set d := Nat.find (exists_circle_free (occ.image Nat.cast) hlt_j (p : ZMod j))
            have hspec : (p : ZMod j) + (d : ZMod j) ∉ occ.image Nat.cast :=
              Nat.find_spec (exists_circle_free (occ.image Nat.cast) hlt_j (p : ZMod j))
            have hpd_lt : p + d < firstFree occ p := by have := firstFree_ge occ p; omega
            have hpd_mem : p + d ∈ occ := mem_of_le_of_lt_firstFree (by omega) hpd_lt
            exact hspec (by rw [← Nat.cast_add]; exact Finset.mem_image_of_mem _ hpd_mem)
        rw [hfind, ← Nat.cast_add, Nat.add_sub_cancel' (firstFree_ge occ p)]
      rw [hcff_eq]
      by_cases hff_eq : firstFree occ p = j - 1
      · dsimp [parkStep]
        rw [parkLog_mem_of_mem_occ ps _ _ (by rw [hff_eq]; exact Finset.mem_insert_self _ _),
            circleLog_mem_of_mem_occ (ps.map Nat.cast) _ _ (by rw [hff_eq]; exact Finset.mem_insert_self _ _)]
        simp only [List.mem_cons, Prod.mk.injEq, hff_eq, and_true, hiff]
        have hp_iff : j - 1 = p ↔ ((j - 1 : ℕ) : ZMod j) = (p : ZMod j) := by
          constructor
          · intro h; rw [h]
          · intro h
            have h1 := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hp] at h1
        rw [hp_iff]
      · have hff_lt : firstFree occ p < j - 1 := by omega
        dsimp [parkStep]
        rw [← Finset.image_insert (f := (Nat.cast : ℕ → ZMod j))]
        apply ih
        · rw [Finset.card_insert_of_notMem (firstFree_notMem occ p)]; omega
        · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hff_lt
          · exact hocc x hx'
        · simp only [List.mem_cons, Prod.mk.injEq]
          have hne1 : j - 1 ≠ firstFree occ p := by omega
          have hne2 : ((j - 1 : ℕ) : ZMod j) ≠ (firstFree occ p : ZMod j) := by
            intro h
            have h1 := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
            exact hne1 h1
          simp [hne1, hne2, hiff]
  unfold IsLuckySpot parkLog parkState circleLog circleState
  simpa using hgen L ∅ [] [] (by simpa using hL_len) hL_lt (by simp) (by simp)

/-- Number of lucky spots on the circle `ZMod j` equals the number of lucky cars (for `l ≤ j`). -/
lemma card_circle_lucky_spots_eq_lucky_cars {j l : ℕ} [NeZero j] (α : Fin l → ZMod j) (hlj : l ≤ j) :
    (let _ := Classical.decPred (fun s : ZMod j => (s, s) ∈ circleLog j (List.ofFn α));
     (Finset.univ.filter (fun s : ZMod j => (s, s) ∈ circleLog j (List.ofFn α))).card) =
    (let _ := Classical.decPred (fun i : Fin l => α i ∉ circleOcc j ((List.ofFn α).take i));
     (Finset.univ.filter (fun i : Fin l => α i ∉ circleOcc j ((List.ofFn α).take i))).card) := by
  induction l with
  | zero => simp [circleLog, circleState]
  | succ k ih =>
    have hkj : k ≤ j := by omega
    set α' : Fin k → ZMod j := fun i => α i.castSucc
    have hofFn : List.ofFn α = List.ofFn α' ++ [α (Fin.last k)] := by rw [List.ofFn_succ', List.concat_eq_append]
    have hocc_card : (circleOcc j (List.ofFn α')).card = k := by
      rw [circleOcc_card (List.ofFn α') (by rw [List.length_ofFn]; omega), List.length_ofFn]
    have hlt : (circleOcc j (List.ofFn α')).card < j := by omega
    have hstep_log : circleLog j (List.ofFn α) =
        (α (Fin.last k), circleFirstFree (circleOcc j (List.ofFn α')) (α (Fin.last k))) ::
        circleLog j (List.ofFn α') := by
      have h1 : circleState j (List.ofFn α) = circleStep j (circleState j (List.ofFn α')) (α (Fin.last k)) := by
        unfold circleState; rw [hofFn, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold circleLog
      rw [h1]
      unfold circleStep
      have hlt' : (circleState j (List.ofFn α')).1.card < j := hlt
      rw [if_pos hlt']; rfl
    have hrhs_split :
        (let _ := Classical.decPred (fun i : Fin (k + 1) => α i ∉ circleOcc j ((List.ofFn α).take i));
         (Finset.univ.filter (fun i : Fin (k + 1) => α i ∉ circleOcc j ((List.ofFn α).take i))).card) =
        (let _ := Classical.decPred (fun i : Fin k => α' i ∉ circleOcc j ((List.ofFn α').take i));
         (Finset.univ.filter (fun i : Fin k => α' i ∉ circleOcc j ((List.ofFn α').take i))).card) +
        if α (Fin.last k) ∉ circleOcc j (List.ofFn α') then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        have htake : (List.ofFn α).take (i : ℕ) = (List.ofFn α').take (i : ℕ) := by
          rw [hofFn, List.take_append_of_le_length (by rw [List.length_ofFn]; exact le_of_lt i.isLt)]
        by_cases h1 : α' i ∉ circleOcc j ((List.ofFn α').take (i : ℕ)) <;> simp only [htake, α', h1, ↓reduceIte]
      · have htake : (List.ofFn α).take k = List.ofFn α' := by
          rw [hofFn, List.take_append_of_le_length (by rw [List.length_ofFn]),
              List.take_of_length_le (by rw [List.length_ofFn])]
        by_cases h1 : α (Fin.last k) ∉ circleOcc j (List.ofFn α') <;> simp only [htake, h1, ↓reduceIte]
    rw [hrhs_split, ← ih α' hkj]
    have hin : ∀ x ∈ circleLog j (List.ofFn α'), x.2 ∈ circleOcc j (List.ofFn α') :=
      circleLog_snd_mem_occ (List.ofFn α') ∅ [] (by simp)
    by_cases hfree : α (Fin.last k) ∉ circleOcc j (List.ofFn α')
    · rw [if_pos hfree]
      have hcff : circleFirstFree (circleOcc j (List.ofFn α')) (α (Fin.last k)) = α (Fin.last k) :=
        circleFirstFree_of_notMem hlt hfree
      have hnot_in : (α (Fin.last k), α (Fin.last k)) ∉ circleLog j (List.ofFn α') :=
        fun hm => hfree (hin _ hm)
      rw [Finset.card_filter, Finset.card_filter]
      have hsum_add : ∀ s : ZMod j,
          (if (s, s) ∈ circleLog j (List.ofFn α) then (1 : ℕ) else 0) =
          (if (s, s) ∈ circleLog j (List.ofFn α') then 1 else 0) + (if s = α (Fin.last k) then 1 else 0) := by
        intro s
        rw [hstep_log, hcff]
        by_cases hs : s = α (Fin.last k)
        · subst hs; simp [hnot_in]
        · simp [hs]
      calc _ = ∑ s : ZMod j, ((if (s, s) ∈ circleLog j (List.ofFn α') then (1 : ℕ) else 0) +
              (if s = α (Fin.last k) then 1 else 0)) := by
            refine sum_congr rfl fun s _ => ?_
            have h := hsum_add s
            by_cases hmem : (s, s) ∈ circleLog j (List.ofFn α)
            · simp only [hmem, ↓reduceIte] at h ⊢; exact h
            · simp only [hmem, ↓reduceIte] at h ⊢; exact h
        _ = (∑ s : ZMod j, if (s, s) ∈ circleLog j (List.ofFn α') then (1 : ℕ) else 0) +
            (∑ s : ZMod j, if s = α (Fin.last k) then 1 else 0) := sum_add_distrib
        _ = _ := by
            congr 1
            · refine sum_congr rfl fun s _ => by by_cases hmem : (s, s) ∈ circleLog j (List.ofFn α') <;> simp [hmem]
            · simp
    · rw [if_neg hfree, add_zero]
      push Not at hfree
      have hne : circleFirstFree (circleOcc j (List.ofFn α')) (α (Fin.last k)) ≠ α (Fin.last k) :=
        fun h => circleFirstFree_notMem hlt (α (Fin.last k)) (h.symm ▸ hfree)
      simp only [Finset.card_filter, hstep_log, List.mem_cons, Prod.mk.injEq]
      refine sum_congr rfl fun s _ => ?_
      have hno : ¬ (s = α (Fin.last k) ∧ s = circleFirstFree (circleOcc j (List.ofFn α')) (α (Fin.last k))) := by
        rintro ⟨rfl, h2⟩; exact hne h2.symm
      simp [hno]

/-- Unrestricted lucky-spot count for `l ≤ j` (`j ≥ 1`):
`2 * j * allLuckyCount j l = l * (2 * j - l + 1) * j ^ (l - 1)` (for `1 ≤ l ≤ j`). -/
lemma allLuckyCount_le (j l : ℕ) (hj : 1 ≤ j) (hlj : l ≤ j) :
    (allLuckyCount j l : ℚ) = A_closed j l := by
  by_cases hl0 : l = 0
  · subst hl0
    unfold allLuckyCount A_closed
    simp [IsLuckySpot, parkLog, parkState]
  have : NeZero j := ⟨by omega⟩
  -- Double count `S = {(α, s) : (Fin l → ZMod j) × ZMod j | (s, s) ∈ circleLog j (List.ofFn α)}`!
  let _ := Classical.decPred (fun p : (Fin l → ZMod j) × ZMod j => (p.2, p.2) ∈ circleLog j (List.ofFn p.1))
  set S := Finset.univ.filter (fun p : (Fin l → ZMod j) × ZMod j => (p.2, p.2) ∈ circleLog j (List.ofFn p.1))
  -- Count 1 (by spot `s`): `S.card = j * allLuckyCount j l`!
  have h1 : S.card = j * allLuckyCount j l := by
    have hfiber : S.card = ∑ s : ZMod j, (let _ := Classical.decPred (fun α : Fin l → ZMod j => (s, s) ∈ circleLog j (List.ofFn α));
        (Finset.univ.filter (fun α : Fin l → ZMod j => (s, s) ∈ circleLog j (List.ofFn α))).card) := by
      dsimp [S]; rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun s _ => by rw [Finset.card_filter]
    rw [hfiber]
    have heq : ∀ s : ZMod j,
        (let _ := Classical.decPred (fun α : Fin l → ZMod j => (s, s) ∈ circleLog j (List.ofFn α));
         (Finset.univ.filter (fun α : Fin l → ZMod j => (s, s) ∈ circleLog j (List.ofFn α))).card) =
        allLuckyCount j l := by
      intro s
      unfold allLuckyCount
      refine Finset.card_bij
        (fun α _ => fun i : Fin l => ⟨(α i + (((j - 1 : ℕ) : ZMod j) - s)).val, ZMod.val_lt _⟩)
        ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        rw [line_circle_lucky_iff (j := j) _ (by rw [List.length_ofFn]; exact hlj)
          (fun p hp => by rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact ZMod.val_lt _)]
        have hlist : (List.ofFn (fun i : Fin l => (α i + (((j - 1 : ℕ) : ZMod j) - s)).val)).map (Nat.cast : ℕ → ZMod j) =
            (List.ofFn α).map (· + (((j - 1 : ℕ) : ZMod j) - s)) := by
          rw [List.map_ofFn, List.map_ofFn]; congr 1; ext i; exact ZMod.natCast_zmod_val _
        rw [hlist, circleLog_map_add]
        exact List.mem_map.mpr ⟨(s, s), hα, by refine Prod.ext ?_ ?_ <;> ring⟩
      · intro α1 _ α2 _ h
        ext i
        have hi := congrArg (fun f : Fin l → Fin j => (f i : ℕ)) h
        dsimp at hi
        have h2 : α1 i + (((j - 1 : ℕ) : ZMod j) - s) = α2 i + (((j - 1 : ℕ) : ZMod j) - s) := by
          rw [← ZMod.natCast_zmod_val (α1 i + _), ← ZMod.natCast_zmod_val (α2 i + _), hi]
        exact add_right_cancel h2
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        refine ⟨fun i => (β i : ZMod j) - (((j - 1 : ℕ) : ZMod j) - s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [line_circle_lucky_iff (j := j) _ (by rw [List.length_ofFn]; exact hlj)
            (fun p hp => by rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact (β k).isLt)] at hβ
          have hlist : List.ofFn (fun i : Fin l => (β i : ZMod j) - (((j - 1 : ℕ) : ZMod j) - s)) =
              ((List.ofFn (fun i : Fin l => (β i : ℕ))).map (Nat.cast : ℕ → ZMod j)).map
                (· + (s - ((j - 1 : ℕ) : ZMod j))) := by
            rw [List.map_ofFn, List.map_ofFn]; congr 1; ext i; dsimp; ring
          rw [hlist, circleLog_map_add]
          exact List.mem_map.mpr ⟨(((j - 1 : ℕ) : ZMod j), ((j - 1 : ℕ) : ZMod j)), hβ, by refine Prod.ext ?_ ?_ <;> ring⟩
        · ext i; dsimp
          have h2 : (β i : ZMod j) - (((j - 1 : ℕ) : ZMod j) - s) + (((j - 1 : ℕ) : ZMod j) - s) = (β i : ZMod j) := by ring
          rw [h2, ZMod.val_natCast_of_lt (β i).isLt]
    simp_rw [heq, sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  -- Count 2 (by car `i : Fin l`): `S.card = ∑_{i=0}^{l-1} (j - i) * j^(l - 1)`!
  have h2 : S.card = ∑ i : Fin l, (j - (i : ℕ)) * j ^ (l - 1) := by
    have hfiber : S.card = ∑ α : Fin l → ZMod j,
        (let _ := Classical.decPred (fun i : Fin l => α i ∉ circleOcc j ((List.ofFn α).take i));
         (Finset.univ.filter (fun i : Fin l => α i ∉ circleOcc j ((List.ofFn α).take i))).card) := by
      dsimp [S]; rw [Finset.card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun α _ => ?_
      rw [← card_circle_lucky_spots_eq_lucky_cars α hlj, Finset.card_filter]
    rw [hfiber]
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    -- For fixed `i : Fin l`, count `α : Fin l → ZMod j` with `α i ∉ circleOcc j ((List.ofFn α).take i)`!
    -- Split `α` into `(α_other : {k : Fin l // k ≠ i} → ZMod j, α_i : ZMod j)`!
    -- Wait: `(List.ofFn α).take i` depends ONLY on `k < i` (which all have `k ≠ i`)!
    -- So for EVERY fixed `α_other`, `circleOcc j ((List.ofFn α).take i)` has cardinality `i`,
    -- leaving `j - i` choices for `α_i`!
    let e : (Fin l → ZMod j) ≃ ({k : Fin l // k ≠ i} → ZMod j) × ZMod j :=
      { toFun := fun α => (fun k => α k.1, α i)
        invFun := fun p k => if h : k = i then p.2 else p.1 ⟨k, h⟩
        left_inv := fun α => by ext k; by_cases h : k = i <;> simp [h]
        right_inv := fun ⟨f, x⟩ => by
          apply Prod.ext
          · ext ⟨k, hk⟩; simp [hk]
          · simp }
    have hsum_e : ∑ α : Fin l → ZMod j, (if α i ∉ circleOcc j ((List.ofFn α).take i) then (1 : ℕ) else 0) =
        ∑ p : ({k : Fin l // k ≠ i} → ZMod j) × ZMod j,
          if p.2 ∉ circleOcc j ((List.ofFn (e.symm p)).take i) then 1 else 0 := by
      refine Fintype.sum_equiv e _ _ fun α => ?_
      have hsym : e.symm (e α) = α := e.left_inv α
      rw [hsym]; rfl
    trans (∑ p : ({k : Fin l // k ≠ i} → ZMod j) × ZMod j,
        if p.2 ∉ circleOcc j ((List.ofFn (e.symm p)).take i) then (1 : ℕ) else 0)
    · rw [← hsum_e]
      refine sum_congr rfl fun α _ => by by_cases h : α i ∉ circleOcc j ((List.ofFn α).take i) <;> simp [h]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ f : {k : Fin l // k ≠ i} → ZMod j,
        ∑ x : ZMod j, (if x ∉ circleOcc j ((List.ofFn (e.symm (f, x))).take i) then (1 : ℕ) else 0) = j - (i : ℕ) := by
      intro f
      -- Show `(List.ofFn (e.symm (f, x))).take i` is independent of `x` (equals `List.ofFn (fun k : Fin i => f ⟨⟨k, ...⟩, ...⟩)`)!
      set pref : List (ZMod j) := List.ofFn (fun k : Fin (i : ℕ) => f ⟨⟨k.1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩)
      have htake_eq : ∀ x : ZMod j, (List.ofFn (e.symm (f, x))).take (i : ℕ) = pref := by
        intro x
        apply List.ext_getElem
        · simp [pref, le_of_lt i.isLt]
        · intro m hm1 hm2
          simp only [List.getElem_take, List.getElem_ofFn, pref]
          dsimp [e]
          have hm_lt : m < (i : ℕ) := by simpa [pref] using hm2
          have hne : (⟨m, by omega⟩ : Fin l) ≠ i := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      simp_rw [htake_eq]
      rw [← Finset.card_filter, Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
      have hfilt : Finset.univ.filter (fun x : ZMod j => x ∈ circleOcc j pref) = circleOcc j pref := by ext x; simp
      rw [hfilt, circleOcc_card pref (by simp [pref]; omega)]
      simp [pref]
    simp_rw [hconst, sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- Combine `h1` and `h2` in `ℚ`!
  have h12 : j * allLuckyCount j l = ∑ i : Fin l, (j - (i : ℕ)) * j ^ (l - 1) := h1.symm.trans h2
  have hsum_q : ((∑ i : Fin l, (j - (i : ℕ)) * j ^ (l - 1) : ℕ) : ℚ) =
      (l : ℚ) * (2 * (j : ℚ) - (l : ℚ) + 1) / 2 * (j : ℚ) ^ (l - 1) := by
    rw [← sum_mul, Nat.cast_mul, Nat.cast_pow]
    congr 1
    have hnat : 2 * ∑ i : Fin l, (j - (i : ℕ)) = l * (2 * j - l + 1) := by
      have hrev : ∑ i : Fin l, (j - (i : ℕ)) = ∑ i ∈ range l, (j - i) := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hrev]
      clear h1 h2 h12 hrev S hl0
      induction l with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, mul_add, ih (by omega)]
        have hk : k ≤ j := by omega
        zify [hk, show k + 1 ≤ 2 * j + 1 by omega, show k ≤ 2 * j + 1 by omega,
          show k ≤ 2 * j by omega, show k + 1 ≤ 2 * j by omega]
        ring
    have hq : (2 : ℚ) * ((∑ i : Fin l, (j - (i : ℕ)) : ℕ) : ℚ) = (l : ℚ) * (2 * (j : ℚ) - (l : ℚ) + 1) := by
      have hq' : (2 : ℚ) * ((∑ i : Fin l, (j - (i : ℕ)) : ℕ) : ℚ) = (l : ℚ) * ((2 * j - l + 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hq'
      exact hq'
    linarith
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12q : (j : ℚ) * (allLuckyCount j l : ℚ) = (l : ℚ) * (2 * (j : ℚ) - (l : ℚ) + 1) / 2 * (j : ℚ) ^ (l - 1) := by
    have : ((j * allLuckyCount j l : ℕ) : ℚ) = ((∑ i : Fin l, (j - (i : ℕ)) * j ^ (l - 1) : ℕ) : ℚ) := by
      exact_mod_cast h12
    rw [Nat.cast_mul, hsum_q] at this; exact this
  unfold A_closed
  simp only [hl0, hlj, ↓reduceIte]
  have hpow : (j : ℚ) ^ (l - 1) = (j : ℚ) * (j : ℚ) ^ ((l : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_one_add₀ hj0]; congr 1; omega
  rw [hpow] at h12q
  apply mul_left_cancel₀ hj0
  linarith

/-- Unrestricted lucky-spot count for ALL `l : ℕ` (`j ≥ 1`): `(allLuckyCount j l : ℚ) = A_closed j l`! -/
theorem allLuckyCount_eq_A_closed (j l : ℕ) (hj : 1 ≤ j) :
    (allLuckyCount j l : ℚ) = A_closed j l := by
  by_cases hlj : l ≤ j
  · exact allLuckyCount_le j l hj hlj
  · -- For `l > j`: the first `j` cars already occupy spot `j - 1` by pigeonhole!
    have hjl : j ≤ l := le_of_lt (not_le.mp hlj)
    have hfirst_occ : ∀ α : Fin l → Fin j,
        j - 1 ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).take j) := by
      intro α
      set L0 := (List.ofFn (fun i => (α i : ℕ))).take j
      have hlen : L0.length = j := by simp [L0, hjl]
      by_contra hnot
      -- Every element of `parkOcc L0` is `< j - 1` (since no car has preference `≥ j`, and `j - 1` is never occupied,
      -- so no car can jump over `j - 1`!)
      have hall_lt : ∀ s ∈ parkOcc L0, s < j - 1 := by
        -- Prove by induction on any list `M` with all entries `< j`: if `j - 1 ∉ parkOcc M`, all entries of `parkOcc M` are `< j - 1`!
        have hgen : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)),
            (∀ p ∈ M, p < j) → (∀ x ∈ occ, x < j - 1) →
            j - 1 ∉ (M.foldl parkStep (occ, log)).1 →
            ∀ s ∈ (M.foldl parkStep (occ, log)).1, s < j - 1 := by
          intro M
          induction M with
          | nil => intro occ _ _ hocc _; exact hocc
          | cons p ps ih =>
            intro occ log hM hocc hnot'
            simp only [List.foldl_cons] at hnot' ⊢
            have hp : p < j := hM p (List.mem_cons_self ..)
            have hff_le : firstFree occ p ≤ j - 1 :=
              Nat.find_min' (exists_free_ge occ p) ⟨by omega, fun hm => by have := hocc _ hm; omega⟩
            have hsub_f : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
              intro K; induction K with
              | nil => intro st; exact Subset.rfl
              | cons q qs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st q))
            have hff_ne : firstFree occ p ≠ j - 1 := fun heq =>
              hnot' (hsub_f ps (parkStep (occ, log) p) (by dsimp [parkStep]; rw [heq]; exact Finset.mem_insert_self _ _))
            apply ih
            · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
            · intro x hx
              dsimp [parkStep] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · omega
              · exact hocc x hx'
            · exact hnot'
        exact hgen L0 ∅ [] (fun p hp => by
          have hm := List.mem_of_mem_take hp
          rw [List.mem_ofFn] at hm; rcases hm with ⟨i, rfl⟩; exact (α i).isLt) (by simp) hnot
      have hsub : parkOcc L0 ⊆ range (j - 1) := fun s hs => mem_range.mpr (hall_lt s hs)
      have hle := Finset.card_le_card hsub
      rw [parkOcc_card, hlen, card_range] at hle
      omega
    -- Therefore `IsLuckySpot (ofFn α) (j - 1) ↔ IsLuckySpot (take j (ofFn α)) (j - 1)`!
    have hlucky_iff : ∀ α : Fin l → Fin j,
        IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1) ↔
        IsLuckySpot (List.ofFn (fun i : Fin j => (α ⟨i.1, by omega⟩ : ℕ))) (j - 1) := by
      intro α
      set L := List.ofFn (fun i => (α i : ℕ))
      have htake : L.take j = List.ofFn (fun i : Fin j => (α ⟨i.1, by omega⟩ : ℕ)) := by
        apply List.ext_getElem
        · simp [L, hjl]
        · intro m hm1 hm2; simp [L]
      have hsplit : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      have hstep : parkState L = (L.drop j).foldl parkStep (parkState (L.take j)) := by
        unfold parkState; conv_lhs => rw [hsplit, List.foldl_append]
      unfold IsLuckySpot parkLog
      rw [hstep, parkLog_mem_of_mem_occ (L.drop j) (parkState (L.take j)).1 (parkState (L.take j)).2 (hfirst_occ α), htake]
    -- Biject `(Fin l → Fin j)` with `(Fin j → Fin j) × (Fin (l - j) → Fin j)`!
    have hcard_mul : allLuckyCount j l = allLuckyCount j j * j ^ (l - j) := by
      unfold allLuckyCount
      let e : (Fin l → Fin j) ≃ (Fin j → Fin j) × (Fin (l - j) → Fin j) :=
        { toFun := fun α => (fun i => α ⟨i.1, by omega⟩, fun i => α ⟨j + i.1, by omega⟩)
          invFun := fun p i => if h : i.1 < j then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - j, by omega⟩
          left_inv := fun α => by
            ext i; dsimp
            split_ifs with h
            · rfl
            · have heq : (⟨j + (i.1 - j), by omega⟩ : Fin l) = i := by ext; dsimp; omega
              rw [heq]
          right_inv := fun ⟨f, g⟩ => by
            ext i
            · simp [i.isLt]
            · simp [show ¬ (j + i.1 < j) by omega] }
      have hbij : (let _ := Classical.decPred (fun α : Fin l → Fin j => IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1));
          (Finset.univ.filter (fun α : Fin l → Fin j => IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))).card) =
          (let _ := Classical.decPred (fun p : (Fin j → Fin j) × (Fin (l - j) → Fin j) =>
            IsLuckySpot (List.ofFn (fun i => (p.1 i : ℕ))) (j - 1));
           (Finset.univ.filter (fun p : (Fin j → Fin j) × (Fin (l - j) → Fin j) =>
            IsLuckySpot (List.ofFn (fun i => (p.1 i : ℕ))) (j - 1))).card) := by
        refine Finset.card_bij (fun α _ => e α) ?_ ?_ ?_
        · intro α hα
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
          exact (hlucky_iff α).mp hα
        · intro α1 _ α2 _ h; exact e.injective h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hlucky_iff]
          have h1 : (fun i : Fin j => (e.symm p ⟨i.1, by omega⟩ : ℕ)) = fun i => (p.1 i : ℕ) := by
            ext i; simp [e, i.isLt]
          rwa [h1]
      classical
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin j → Fin j,
          (∑ _ : Fin (l - j) → Fin j,
            if IsLuckySpot (List.ofFn fun i : Fin j => (x i : ℕ)) (j - 1) then (1 : ℕ) else 0) =
          (if IsLuckySpot (List.ofFn fun i : Fin j => (x i : ℕ)) (j - 1) then 1 else 0) * j ^ (l - j) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]
      trans (∑ x : Fin j → Fin j,
          (if IsLuckySpot (List.ofFn fun i : Fin j => (x i : ℕ)) (j - 1) then (1 : ℕ) else 0) * j ^ (l - j))
      · refine sum_congr rfl fun x _ => ?_
        convert hinner x using 1
      · rw [← sum_mul, Finset.card_filter]
    have hjj := allLuckyCount_le j j hj (le_refl j)
    rw [hcard_mul, Nat.cast_mul, Nat.cast_pow, hjj]
    unfold A_closed
    simp only [show l ≠ 0 by omega, hlj, show j ≠ 0 by omega, le_refl, ↓reduceIte]
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (j : ℚ) ^ ((j : ℤ) - 2) * (j : ℚ) ^ (l - j) = (j : ℚ) ^ (l - 1) / (j : ℚ) := by
      rw [div_eq_mul_inv, ← zpow_natCast (j : ℚ) (l - j), ← zpow_add₀ hj0, ← zpow_natCast (j : ℚ) (l - 1),
        ← zpow_sub_one₀ hj0]
      congr 1; omega
    calc (j : ℚ) * (2 * (j : ℚ) - (j : ℚ) + 1) / 2 * (j : ℚ) ^ ((j : ℤ) - 2) * (j : ℚ) ^ (l - j)
        = (j : ℚ) * ((j : ℚ) + 1) / 2 * ((j : ℚ) ^ ((j : ℤ) - 2) * (j : ℚ) ^ (l - j)) := by ring
      _ = (j : ℚ) * ((j : ℚ) + 1) / 2 * ((j : ℚ) ^ (l - 1) / (j : ℚ)) := by rw [hpow]
      _ = ((j : ℚ) + 1) / 2 * (j : ℚ) ^ (l - 1) := by field_simp [hj0]


/-! ### General Threshold-Splitting Counting Lemma, Locality Factorization & Last-Empty-Spot Decomposition -/

/-- General threshold-splitting counting lemma:
splitting `α : Fin n → Fin (a + b)` by the subset `S = {i | (α i : ℕ) < a}` of cardinality `l`
bijects valid `(P1, P2)` pairs with `∑_{l=0}^n C(n, l) * count(P1 on Fin l → Fin a) * count(P2 on Fin (n - l) → Fin b)`. -/
lemma card_split_by_threshold (n a b : ℕ) (P1 P2 : List ℕ → Prop) :
    (let _ := Classical.decPred (fun α : Fin n → Fin (a + b) =>
      P1 ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < a))) ∧
      P2 (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (a ≤ p))).map (· - a)));
     (Finset.univ.filter (fun α : Fin n → Fin (a + b) =>
      P1 ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < a))) ∧
      P2 (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (a ≤ p))).map (· - a)))).card) =
    ∑ l ∈ range (n + 1), n.choose l *
      (let _ := Classical.decPred (fun f : Fin l → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))));
       (Finset.univ.filter (fun f : Fin l → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))))).card) *
      (let _ := Classical.decPred (fun g : Fin (n - l) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))));
       (Finset.univ.filter (fun g : Fin (n - l) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))))).card) := by
  -- Group `α : Fin n → Fin (a + b)` by the subset `S : Finset (Fin n)` where `(α i : ℕ) < a`!
  let _ := Classical.decPred (fun α : Fin n → Fin (a + b) =>
    P1 ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < a))) ∧
    P2 (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (a ≤ p))).map (· - a)))
  set Good := Finset.univ.filter (fun α : Fin n → Fin (a + b) =>
    P1 ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < a))) ∧
    P2 (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (a ≤ p))).map (· - a)))
  -- Partition `Good` by `S(α) = Finset.univ.filter (fun i : Fin n => (α i : ℕ) < a)`
  have hpart : Good.card = ∑ S : Finset (Fin n),
      (Good.filter (fun α => Finset.univ.filter (fun i : Fin n => (α i : ℕ) < a) = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext α; simp
    · intro S1 _ S2 _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro α h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      exact hne this
  -- For each fixed `S : Finset (Fin n)` with `l = S.card`, biject the fiber with `Good1 × Good2`
  -- using the order-preserving equivalences `S.orderEmbOfFin rfl : Fin l ↪o Fin n` and
  -- `Sᶜ.orderEmbOfFin (by ...) : Fin (n - l) ↪o Fin n`!
  have hfiber : ∀ S : Finset (Fin n),
      (Good.filter (fun α => Finset.univ.filter (fun i : Fin n => (α i : ℕ) < a) = S)).card =
      (let _ := Classical.decPred (fun f : Fin S.card → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))));
       (Finset.univ.filter (fun f : Fin S.card → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))))).card) *
      (let _ := Classical.decPred (fun g : Fin (n - S.card) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))));
       (Finset.univ.filter (fun g : Fin (n - S.card) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))))).card) := by
    intro S
    set l := S.card
    have hcomp_card : Sᶜ.card = n - l := by
      rw [Finset.card_compl, Fintype.card_fin]
    let e1 : Fin l ↪o Fin n := S.orderEmbOfFin rfl
    let e2 : Fin (n - l) ↪o Fin n := Sᶜ.orderEmbOfFin hcomp_card
    -- Helper: filtering `List.ofFn (fun i : Fin n => (α i : ℕ))` by `< a` equals `List.ofFn (fun k : Fin l => (α (e1 k) : ℕ))`!
    have hfilt_order : ∀ (T : Finset (Fin n)) (m : ℕ) (hm : T.card = m) (φ : Fin n → ℕ) (q : ℕ → Bool),
        (∀ i : Fin n, q (φ i) = true ↔ i ∈ T) →
        (List.ofFn φ).filter q = List.ofFn (fun k : Fin m => φ (T.orderEmbOfFin hm k)) := by
      intro T m hm φ q hq
      -- Both lists are `((List.finRange n).filter (· ∈ T)).map φ`!
      have h1 : (List.ofFn φ).filter q = ((List.finRange n).filter (fun i => decide (i ∈ T))).map φ := by
        rw [List.ofFn_eq_map, List.filter_map]
        congr 1
        refine List.filter_congr fun i _ => ?_
        simp only [Function.comp_apply]; exact Bool.eq_iff_iff.mpr (by simpa using hq i)
      have h2 : List.ofFn (fun k : Fin m => φ (T.orderEmbOfFin hm k)) =
          (List.ofFn (fun k : Fin m => T.orderEmbOfFin hm k)).map φ := by
        rw [List.map_ofFn]; rfl
      rw [h1, h2]; congr 1
      -- Both `((List.finRange n).filter (· ∈ T))` and `List.ofFn (T.orderEmbOfFin hm)` are strictly sorted
      -- lists of `Fin n` with the exact same elements (`T`), hence equal!
      have hsort1 : ((List.finRange n).filter (fun i => decide (i ∈ T))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange n).filter _
      have hsort2 : (List.ofFn (fun k : Fin m => T.orderEmbOfFin hm k)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        exact (T.orderEmbOfFin hm).strictMono (Fin.mk_lt_mk.mpr hij)
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) hsort1 hsort2
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_iff, List.mem_ofFn]
      constructor
      · intro hx
        have hmem := Finset.range_orderEmbOfFin T hm
        have hx' : x ∈ Set.range (T.orderEmbOfFin hm) := by rw [hmem]; exact hx
        exact hx'
      · rintro ⟨k, rfl⟩
        exact Finset.orderEmbOfFin_mem T hm k
    let _ := Classical.decPred (fun f : Fin l → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))))
    let _ := Classical.decPred (fun g : Fin (n - l) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))))
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun α hα =>
        (fun k : Fin l => ⟨(α (e1 k) : ℕ), by
           have hS := (Finset.mem_filter.mp hα).2
           have hmem : e1 k ∈ S := Finset.orderEmbOfFin_mem S rfl k
           rw [← hS] at hmem
           exact (Finset.mem_filter.mp hmem).2⟩,
         fun k : Fin (n - l) => ⟨(α (e2 k) : ℕ) - a, by
           have hS := (Finset.mem_filter.mp hα).2
           have hmem : e2 k ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hcomp_card k
           rw [Finset.mem_compl, ← hS, Finset.mem_filter] at hmem
           have hlt := (α (e2 k)).isLt
           have hge : a ≤ (α (e2 k) : ℕ) := by simp at hmem; omega
           omega⟩))
      ?_ ?_ ?_
    · intro α hα
      have hGood := (Finset.mem_filter.mp hα).1
      have hS := (Finset.mem_filter.mp hα).2
      have hP := (Finset.mem_filter.mp hGood).2
      have hf1 : (List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < a)) =
          List.ofFn (fun k : Fin l => (α (e1 k) : ℕ)) :=
        hfilt_order S l rfl (fun i => (α i : ℕ)) (fun p => decide (p < a)) fun i => by
          rw [← hS]; simp
      have hf2 : ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (a ≤ p))).map (· - a) =
          List.ofFn (fun k : Fin (n - l) => (α (e2 k) : ℕ) - a) := by
        rw [hfilt_order Sᶜ (n - l) hcomp_card (fun i => (α i : ℕ)) (fun p => decide (a ≤ p)) fun i => by
          rw [Finset.mem_compl, ← hS]; simp]
        rw [List.map_ofFn]; rfl
      rw [hf1, hf2] at hP
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2⟩⟩
    · intro α1 hα1 α2 hα2 heq
      have hS1 := (Finset.mem_filter.mp hα1).2
      have hS2 := (Finset.mem_filter.mp hα2).2
      ext i
      by_cases hi : i ∈ S
      · have hx : i ∈ Set.range e1 := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hx with ⟨k, rfl⟩
        have h1 := congrArg (fun p => (p.1 k : ℕ)) heq
        exact h1
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hx : i ∈ Set.range e2 := by rw [Finset.range_orderEmbOfFin]; exact hi'
        rcases hx with ⟨k, rfl⟩
        have h2 := congrArg (fun p => (p.2 k : ℕ)) heq
        dsimp at h2
        have hge1 : a ≤ (α1 (e2 k) : ℕ) := by
          have := hi'; rw [Finset.mem_compl, ← hS1, Finset.mem_filter] at this; simp at this; omega
        have hge2 : a ≤ (α2 (e2 k) : ℕ) := by
          have := hi'; rw [Finset.mem_compl, ← hS2, Finset.mem_filter] at this; simp at this; omega
        omega
    · rintro ⟨f, g⟩ hfg
      have hf := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
      have hg := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).2).2
      -- Reconstruct `α : Fin n → Fin (a + b)`!
      let α : Fin n → Fin (a + b) := fun i =>
        if hi : i ∈ S then
          let k := (Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩
          ⟨(f k : ℕ), by have := (f k).isLt; omega⟩
        else
          let k := (Finset.orderIsoOfFin Sᶜ hcomp_card).symm ⟨i, Finset.mem_compl.mpr hi⟩
          ⟨(g k : ℕ) + a, by have := (g k).isLt; omega⟩
      have hα_S : Finset.univ.filter (fun i : Fin n => (α i : ℕ) < a) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, α]
        by_cases hi : i ∈ S
        · simp [hi, (f _).isLt]
        · simp [hi]
      have hα_e1 : ∀ k : Fin l, (α (e1 k) : ℕ) = (f k : ℕ) := by
        intro k
        have hm : e1 k ∈ S := Finset.orderEmbOfFin_mem S rfl k
        simp only [α, dif_pos hm]
        have heq : (Finset.orderIsoOfFin S rfl).symm ⟨e1 k, hm⟩ = k := by
          apply (Finset.orderIsoOfFin S rfl).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext rfl
        rw [heq]
      have hα_e2 : ∀ k : Fin (n - l), (α (e2 k) : ℕ) - a = (g k : ℕ) := by
        intro k
        have hm : e2 k ∉ S := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hcomp_card k)
        simp only [α, dif_neg hm]
        have heq : (Finset.orderIsoOfFin Sᶜ hcomp_card).symm ⟨e2 k, Finset.mem_compl.mpr hm⟩ = k := by
          apply (Finset.orderIsoOfFin Sᶜ hcomp_card).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext rfl
        rw [heq]; omega
      refine ⟨α, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hα_S⟩
        · rw [hfilt_order S l rfl (fun i => (α i : ℕ)) (fun p => decide (p < a)) fun i => by rw [← hα_S]; simp]
          have hfe : (fun k : Fin l => (α (S.orderEmbOfFin rfl k) : ℕ)) = fun k => (f k : ℕ) := funext hα_e1
          rw [hfe]; exact hf
        · rw [hfilt_order Sᶜ (n - l) hcomp_card (fun i => (α i : ℕ)) (fun p => decide (a ≤ p)) fun i => by
            rw [Finset.mem_compl, ← hα_S]; simp, List.map_ofFn]
          have hge : ((· - a) ∘ fun k : Fin (n - l) => (α (Sᶜ.orderEmbOfFin hcomp_card k) : ℕ)) = fun k => (g k : ℕ) := funext hα_e2
          rw [hge]; exact hg
      · apply Prod.ext <;> (ext k; dsimp; simp [hα_e1, hα_e2])
  -- Sum `hfiber S` over all `S : Finset (Fin n)` grouped by `S.card = l ∈ range (n + 1)`!
  rw [hpart]
  simp_rw [hfiber]

  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := range (n + 1)) (g := Finset.card)
    (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine sum_congr rfl fun l _ => ?_
  have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = l),
      (let _ := Classical.decPred (fun f : Fin S.card → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))));
       (Finset.univ.filter (fun f : Fin S.card → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))))).card) *
      (let _ := Classical.decPred (fun g : Fin (n - S.card) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))));
       (Finset.univ.filter (fun g : Fin (n - S.card) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))))).card) =
      (let _ := Classical.decPred (fun f : Fin l → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))));
       (Finset.univ.filter (fun f : Fin l → Fin a => P1 (List.ofFn (fun i => (f i : ℕ))))).card) *
      (let _ := Classical.decPred (fun g : Fin (n - l) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))));
       (Finset.univ.filter (fun g : Fin (n - l) → Fin b => P2 (List.ofFn (fun i => (g i : ℕ))))).card) := by
    intro S hS
    have hSl : S.card = l := (Finset.mem_filter.mp hS).2
    subst hSl; rfl
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_assoc]
  congr 1
  have hpowset : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = l)) =
      Finset.powersetCard l (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hpowset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `validLuckyCount j l = 0` whenever `l < j`. -/
lemma validLuckyCount_eq_zero_of_lt (j l : ℕ) (hlj : l < j) : validLuckyCount j l = 0 := by
  unfold validLuckyCount
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun α hα => ?_)
  have h := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hα).2
  have hsub : range j ⊆ parkOcc (List.ofFn (fun i => (α i : ℕ))) := fun x hx => h.1 x (mem_range.mp hx)
  have hle := Finset.card_le_card hsub
  rw [card_range, parkOcc_card, List.length_ofFn] at hle
  omega

/-- **Locality & Pollak Factorization**: for all `1 ≤ j ≤ n`,
`(luckySpotCount n j : ℚ) = L_op n j (fun l => (validLuckyCount j l : ℚ))`! -/
theorem luckySpotCount_eq_L_op (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (luckySpotCount n j : ℚ) = L_op n j (fun l => (validLuckyCount j l : ℚ)) := by
  -- Use `card_split_by_threshold n j (n - j)`!
  have hsplit := card_split_by_threshold n j (n - j)
    (fun L => (∀ x < j, x ∈ parkOcc L) ∧ IsLuckySpot L (j - 1))
    (fun L => ∀ y ∈ parkOcc L, y < n - j)
  have hnj : j + (n - j) = n := Nat.add_sub_of_le hjn
  have hcard_eq : luckySpotCount n j =
      ∑ l ∈ range (n + 1), n.choose l * validLuckyCount j l * noExitCount (n - l) (n - j) := by
    -- Cast `Fin n ≃ Fin (j + (n - j))` via `finCongr hnj.symm`!
    have hlhs : luckySpotCount n j =
        (let _ := Classical.decPred (fun α : Fin n → Fin (j + (n - j)) =>
          ((∀ x < j, x ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < j)))) ∧
           IsLuckySpot ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < j))) (j - 1)) ∧
          (∀ y ∈ parkOcc (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (j ≤ p))).map (· - j)), y < n - j));
         (Finset.univ.filter (fun α : Fin n → Fin (j + (n - j)) =>
          ((∀ x < j, x ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < j)))) ∧
           IsLuckySpot ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < j))) (j - 1)) ∧
          (∀ y ∈ parkOcc (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (j ≤ p))).map (· - j)), y < n - j))).card) := by
      unfold luckySpotCount
      refine Finset.card_bij (fun α _ i => (α i).cast hnj.symm) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        have hL_eq : (fun i => ((α i).cast hnj.symm : ℕ)) = fun i => (α i : ℕ) := rfl
        rw [hL_eq]
        have hsp := (parkOcc_lt_iff_split (List.ofFn (fun i => (α i : ℕ))) j (by rw [List.length_ofFn]; exact hjn)).mp
          (by simpa [IsParkingFunction, List.length_ofFn] using hα.1)
        rw [List.length_ofFn] at hsp
        exact ⟨⟨hsp.1, (parkState_filter_lt _ j).2 (j - 1) (by omega) |>.mp hα.2⟩, hsp.2⟩
      · intro α1 _ α2 _ h
        ext i; exact congrArg (fun f => (f i : ℕ)) h
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        refine ⟨fun i => (β i).cast hnj, ?_, by ext i; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hL_eq : (fun i => ((β i).cast hnj : ℕ)) = fun i => (β i : ℕ) := rfl
        rw [IsParkingFunction, hL_eq]
        refine ⟨?_, (parkState_filter_lt _ j).2 (j - 1) (by omega) |>.mpr hβ.1.2⟩
        have hsp := (parkOcc_lt_iff_split (List.ofFn (fun i => (β i : ℕ))) j (by rw [List.length_ofFn]; exact hjn)).mpr
          (by rw [List.length_ofFn]; exact ⟨hβ.1.1, hβ.2⟩)
        simpa [List.length_ofFn] using hsp
    rw [hlhs, hsplit]
    rfl
  rw [hcard_eq, Nat.cast_sum]
  unfold L_op
  refine sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := by have := mem_range.mp hl; omega
  by_cases hlj : l < j
  · simp [validLuckyCount_eq_zero_of_lt j l hlj]
  · have hjl : j ≤ l := not_lt.mp hlj
    have hpol := pollak_no_exit_count (n - l) (n - j) (by omega)
    have hpol_q : (((n - j + 1 : ℕ) : ℚ)) * (noExitCount (n - l) (n - j) : ℚ) =
        ((n - j + 1 - (n - l) : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (n - l) := by exact_mod_cast hpol
    have hne : ((n - j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase : (n : ℚ) - (j : ℚ) + 1 = ((n - j + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]
    have hlin : (l : ℚ) - (j : ℚ) + 1 = ((n - j + 1 - (n - l) : ℕ) : ℚ) := by
      have : n - j + 1 - (n - l) = l - j + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub hjl, Nat.cast_one]
    have hnoExit : (noExitCount (n - l) (n - j) : ℚ) =
        ((l : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (((n - l : ℕ) : ℤ) - 1) := by
      rw [hbase, hlin]
      apply mul_left_cancel₀ hne
      rw [hpol_q]
      have hpow : ((n - j + 1 : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (((n - l : ℕ) : ℤ) - 1) =
          ((n - j + 1 : ℕ) : ℚ) ^ (n - l) := by
        rw [← zpow_one_add₀ hne, add_sub_cancel, zpow_natCast]
      symm
      calc ((n - j + 1 : ℕ) : ℚ) * (((n - j + 1 - (n - l) : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (((n - l : ℕ) : ℤ) - 1))
          = ((n - j + 1 - (n - l) : ℕ) : ℚ) * (((n - j + 1 : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (((n - l : ℕ) : ℤ) - 1)) := by ring
        _ = ((n - j + 1 - (n - l) : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (n - l) := by rw [hpow]
    push_cast
    rw [hnoExit]; ring

/-- **Last-Empty-Spot Decomposition**: for all `j ≥ 1` and `l : ℕ`,
`A_closed j l = validLuckyCount j l + ∑_{r=1}^{j-1} ∑_{s=0}^l C(l, s) * P_wt r s * validLuckyCount (j - r) (l - s)`! -/
theorem all_lucky_eq_sum_valid (j l : ℕ) (hj : 1 ≤ j) :
    A_closed j l = (validLuckyCount j l : ℚ) +
      ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1),
        (l.choose s : ℚ) * P_wt r s * (validLuckyCount (j - r) (l - s) : ℚ) := by
  rw [← allLuckyCount_eq_A_closed j l hj]
  -- Partition `All = {α : Fin l → Fin j | IsLuckySpot α (j - 1)}` into:
  -- (a) `Valid` (all `x < j` in `parkOcc α`), and
  -- (b) for each `r ∈ Icc 1 (j - 1)`, `Bad r` = `α ∈ All` whose LARGEST empty spot in `range j` is `r - 1`!
  -- Note: since spot `j - 1` is lucky, `j - 1 ∈ parkOcc α`, so any empty spot in `range j` is `< j - 1`!
  have hlucky_mem : ∀ (L : List ℕ) (x : ℕ), IsLuckySpot L x → x ∈ parkOcc L := by
    intro L x hx
    have hgen : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)),
        (∀ p, p ∈ log → p.2 ∈ occ) → ∀ p, p ∈ (M.foldl parkStep (occ, log)).2 → p.2 ∈ (M.foldl parkStep (occ, log)).1 := by
      intro M
      induction M with
      | nil => intro _ _ h; exact h
      | cons a as ih =>
        intro occ log h
        simp only [List.foldl_cons, parkStep]
        apply ih
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h p hp')
    exact hgen L ∅ [] (by simp) (x, x) hx
  -- Key characterization of `Bad r` (`1 ≤ r ≤ j - 1`):
  -- For `α : Fin l → Fin j` with `IsLuckySpot α (j - 1)`, `r - 1` is the largest empty spot in `range j` iff:
  -- (1) no car prefers `r - 1` (since `r - 1 ∉ parkOcc α`),
  -- (2) `L.filter (· < r - 1)` parks inside `range (r - 1)` (no exits into `r - 1`),
  -- (3) `(L.filter (r ≤ ·)).map (· - r)` fills all of `range (j - r)` and makes spot `j - r - 1` lucky!
  have hbad_char : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrj : r ≤ j - 1) (α : Fin l → Fin j),
      (IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1) ∧
       r - 1 ∉ parkOcc (List.ofFn (fun i => (α i : ℕ))) ∧
       ∀ x, r ≤ x → x < j → x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))) ↔
      ((∀ i : Fin l, (α i : ℕ) ≠ r - 1) ∧
       (∀ x ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < r - 1))), x < r - 1) ∧
       (∀ x < j - r, x ∈ parkOcc (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r ≤ p))).map (· - r))) ∧
       IsLuckySpot (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r ≤ p))).map (· - r)) (j - r - 1)) := by
    intro r hr1 hrj α
    set L := List.ofFn (fun i => (α i : ℕ))
    set L1 := L.filter (fun p => decide (p < r - 1))
    set L2raw := L.filter (fun p => decide (r ≤ p))
    set L2 := L2raw.map (· - r)
    -- Helper: if `L` has no `r - 1` and `L1` stays `< r - 1`, then `L1` and `L2raw` park COMPLETELY INDEPENDENTLY!
    have hindep : (∀ i : Fin l, (α i : ℕ) ≠ r - 1) →
        (∀ x ∈ parkOcc L1, x < r - 1) →
        (parkOcc L = parkOcc L1 ∪ (parkOcc L2).image (· + r)) ∧
        (∀ y : ℕ, IsLuckySpot L (y + r) ↔ IsLuckySpot L2 y) := by
      intro hno hL1_lt
      have hL2raw : L2raw = L2.map (· + r) := by
        dsimp [L2]
        rw [List.map_map]
        have hmap : ∀ (M : List ℕ), (∀ p ∈ M, r ≤ p) → M.map ((· + r) ∘ (· - r)) = M := by
          intro M hM; induction M with
          | nil => rfl
          | cons a as ih =>
            simp only [List.map_cons, Function.comp_apply]
            rw [Nat.sub_add_cancel (hM a (List.mem_cons_self ..)), ih (fun q hq => hM q (List.mem_cons_of_mem _ hq))]
        exact (hmap L2raw (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)).symm
      -- Show inductively on any list `M` whose elements are `< r - 1` or `≥ r` (such that `< r - 1` elements never reach `r - 1`)
      -- that `(parkOcc M, log ≥ r)` splits cleanly into `L1` and `L2raw`!
      have hgen : ∀ (M : List ℕ) (occ1 occ2 : Finset ℕ) (log log2 : List (ℕ × ℕ)),
          (∀ p ∈ M, p < r - 1 ∨ r ≤ p) →
          (∀ x ∈ occ1, x < r - 1) →
          (∀ x ∈ occ2, r ≤ x) →
          (∀ x ∈ ((M.filter (fun p => decide (p < r - 1))).foldl parkStep (occ1, [])).1, x < r - 1) →
          (∀ y, (y + r, y + r) ∈ log ↔ (y, y) ∈ log2) →
          ((M.foldl parkStep (occ1 ∪ occ2, log)).1 =
            ((M.filter (fun p => decide (p < r - 1))).foldl parkStep (occ1, [])).1 ∪
            ((((M.filter (fun p => decide (r ≤ p))).map (· - r)).foldl parkStep (occ2.image (· - r), log2)).1.image (· + r))) ∧
          (∀ y, (y + r, y + r) ∈ (M.foldl parkStep (occ1 ∪ occ2, log)).2 ↔
            (y, y) ∈ (((M.filter (fun p => decide (r ≤ p))).map (· - r)).foldl parkStep (occ2.image (· - r), log2)).2) := by
        intro M
        induction M with
        | nil =>
          intro occ1 occ2 log log2 _ _ hocc2 _ hlog
          simp only [List.foldl_nil, List.filter_nil, List.map_nil]
          refine ⟨?_, hlog⟩
          congr 1; ext x
          simp only [Finset.mem_image]
          constructor
          · intro hx; exact ⟨x - r, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hocc2 x hx)⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩; rw [Nat.sub_add_cancel (hocc2 z hz)] at hzx; exact hzx ▸ hz
        | cons p ps ih =>
          intro occ1 occ2 log log2 hM hocc1 hocc2 hL1_ok hlog
          simp only [List.foldl_cons, List.filter_cons] at hL1_ok ⊢
          rcases hM p (List.mem_cons_self ..) with hp1 | hp2
          · -- `p < r - 1`: `firstFree (occ1 ∪ occ2) p = firstFree occ1 p < r - 1`!
            simp only [decide_eq_true hp1, ↓reduceIte, decide_eq_false (show ¬ (r ≤ p) by omega), Bool.false_eq_true] at hL1_ok ⊢
            have hff_lt : firstFree occ1 p < r - 1 := by
              have hsub_f : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
                intro K; induction K with
                | nil => intro st; exact Subset.rfl
                | cons q qs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st q))
              exact hL1_ok _ (hsub_f _ (parkStep (occ1, []) p) (Finset.mem_insert_self _ _))
            have hff_eq : firstFree (occ1 ∪ occ2) p = firstFree occ1 p := by
              rw [firstFree_eq_iff]
              refine ⟨firstFree_ge occ1 p, ?_, fun t hpt hlt => Finset.mem_union_left _ (mem_of_le_of_lt_firstFree hpt hlt)⟩
              rw [Finset.mem_union]; push Not
              exact ⟨firstFree_notMem occ1 p, fun hm => by have := hocc2 _ hm; omega⟩
            dsimp [parkStep]
            rw [hff_eq, ← Finset.insert_union]
            rw [parkOcc_foldl_eq (ps.filter (fun q => decide (q < r - 1))) _ _ []]
            apply ih (insert (firstFree occ1 p) occ1) occ2 ((p, firstFree occ1 p) :: log) log2
            · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hff_lt
              · exact hocc1 x hx'
            · exact hocc2
            · rwa [parkOcc_foldl_eq (ps.filter (fun q => decide (q < r - 1))) _ [] _]
            · intro y
              simp only [List.mem_cons, Prod.mk.injEq, show y + r ≠ firstFree occ1 p by omega, and_false, false_or]
              exact hlog y
          · -- `r ≤ p`: `firstFree (occ1 ∪ occ2) p = firstFree (occ2.image (· - r)) (p - r) + r`!
            simp only [decide_eq_false (show ¬ (p < r - 1) by omega), Bool.false_eq_true, ↓reduceIte,
              decide_eq_true hp2, List.map_cons, List.foldl_cons] at hL1_ok ⊢
            have hocc2_im : (occ2.image (· - r)).image (· + r) = occ2 := by
              ext x; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [Nat.sub_add_cancel (hocc2 z hz)]
              · intro hx; exact ⟨x - r, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hocc2 x hx)⟩
            have hff_eq : firstFree (occ1 ∪ occ2) p = firstFree (occ2.image (· - r)) (p - r) + r := by
              have h1 : firstFree occ2 p = firstFree (occ2.image (· - r)) (p - r) + r := by
                have h2 := firstFree_image_add (occ2.image (· - r)) (p - r) r
                rwa [hocc2_im, Nat.sub_add_cancel hp2] at h2
              rw [← h1, firstFree_eq_iff]
              refine ⟨firstFree_ge occ2 p, ?_, fun t hpt hlt => Finset.mem_union_right _ (mem_of_le_of_lt_firstFree hpt hlt)⟩
              rw [Finset.mem_union]; push Not
              exact ⟨fun hm => by have := hocc1 _ hm; have := firstFree_ge occ2 p; omega, firstFree_notMem occ2 p⟩
            dsimp [parkStep]
            rw [hff_eq, ← Finset.union_insert]
            have him_ins : insert (firstFree (occ2.image (· - r)) (p - r)) (occ2.image (· - r)) =
                (insert (firstFree (occ2.image (· - r)) (p - r) + r) occ2).image (· - r) := by
              rw [Finset.image_insert]; simp
            rw [him_ins]
            apply ih occ1 (insert (firstFree (occ2.image (· - r)) (p - r) + r) occ2)
              ((p, firstFree (occ2.image (· - r)) (p - r) + r) :: log)
              ((p - r, firstFree (occ2.image (· - r)) (p - r)) :: log2)
            · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
            · exact hocc1
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · omega
              · exact hocc2 x hx'
            · exact hL1_ok
            · intro y
              simp only [List.mem_cons, Prod.mk.injEq, hlog y]
              have h1 : (y + r = p ∧ y + r = firstFree (occ2.image (· - r)) (p - r) + r) ↔
                  (y = p - r ∧ y = firstFree (occ2.image (· - r)) (p - r)) := by omega
              rw [h1]
      have hres := hgen L ∅ ∅ [] []
        (fun p hp => by
          rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
          have := hno i; omega)
        (by simp) (by simp) (by simpa [parkOcc, parkState] using hL1_lt) (by simp)
      exact ⟨by simpa [parkOcc, parkState, L1, L2, L2raw] using hres.1,
             fun y => by simpa [IsLuckySpot, parkLog, parkState, L2, L2raw] using hres.2 y⟩
    constructor
    · rintro ⟨hlk, hempty, hhigh⟩
      have hno : ∀ i : Fin l, (α i : ℕ) ≠ r - 1 := by
        intro i heq
        -- If some car prefers `r - 1`, then `r - 1` must be occupied (since `firstFree occ (r - 1) = r - 1` if `r - 1 ∉ occ`)!
        have hmem_pref : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)) (q : ℕ),
            q ∈ M → q ∈ (M.foldl parkStep (occ, log)).1 := by
          intro M; induction M with
          | nil => intro _ _ _ hq; cases hq
          | cons a as ih =>
            intro occ log q hq
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hq with rfl | hq'
            · have hsub_f : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
                intro K; induction K with
                | nil => intro st; exact Subset.rfl
                | cons b bs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st b))
              by_cases hq_occ : q ∈ occ
              · exact hsub_f as (parkStep (occ, log) q) (Finset.mem_insert_of_mem hq_occ)
              · exact hsub_f as (parkStep (occ, log) q) (by dsimp [parkStep]; rw [firstFree_of_notMem hq_occ]; exact Finset.mem_insert_self _ _)
            · exact ih _ _ q hq'
        exact hempty (hmem_pref L ∅ [] (r - 1) (List.mem_ofFn.mpr ⟨i, heq⟩))
      have hL1_lt : ∀ x ∈ parkOcc L1, x < r - 1 := by
        -- By `parkState_filter_lt L r`, `r - 1 ∉ parkOcc (L.filter (· < r)) = parkOcc L1` (since no car prefers `r - 1`)!
        -- And a list with all entries `< r - 1` that never occupies `r - 1` cannot occupy anything `≥ r - 1`!
        have hL1_eq : L.filter (fun p => decide (p < r)) = L1 := by
          refine List.filter_congr fun p hp => ?_
          rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
          have := hno i; simp only [decide_eq_decide]; omega
        have hnot_r1 : r - 1 ∉ parkOcc L1 := by
          rw [← hL1_eq, ← (parkState_filter_lt L r).1 (r - 1) (by omega)]
          exact hempty
        have hgen : ∀ (M : List ℕ) (occ : Finset ℕ) (log : List (ℕ × ℕ)),
            (∀ p ∈ M, p < r - 1) → (∀ x ∈ occ, x < r - 1) →
            r - 1 ∉ (M.foldl parkStep (occ, log)).1 →
            ∀ x ∈ (M.foldl parkStep (occ, log)).1, x < r - 1 := by
          intro M; induction M with
          | nil => intro occ _ _ hocc _; exact hocc
          | cons a as ih =>
            intro occ log hM hocc hnot'
            simp only [List.foldl_cons] at hnot' ⊢
            have ha : a < r - 1 := hM a (List.mem_cons_self ..)
            have hff_le : firstFree occ a ≤ r - 1 :=
              Nat.find_min' (exists_free_ge occ a) ⟨by omega, fun hm => by have := hocc _ hm; omega⟩
            have hsub_f : ∀ (K : List ℕ) (st : Finset ℕ × List (ℕ × ℕ)), st.1 ⊆ (K.foldl parkStep st).1 := by
              intro K; induction K with
              | nil => intro st; exact Subset.rfl
              | cons b bs ihK => intro st; simp only [List.foldl_cons]; exact Subset.trans (Finset.subset_insert _ _) (ihK (parkStep st b))
            have hff_ne : firstFree occ a ≠ r - 1 := fun heq =>
              hnot' (hsub_f as (parkStep (occ, log) a) (by dsimp [parkStep]; rw [heq]; exact Finset.mem_insert_self _ _))
            apply ih
            · intro q hq; exact hM q (List.mem_cons_of_mem _ hq)
            · intro x hx
              dsimp [parkStep] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · omega
              · exact hocc x hx'
            · exact hnot'
        exact hgen L1 ∅ [] (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2) (by simp) hnot_r1
      have hind := hindep hno hL1_lt
      refine ⟨hno, hL1_lt, ?_, ?_⟩
      · intro x hx
        have hx_in : x + r ∈ parkOcc L := hhigh (x + r) (by omega) (by omega)
        rw [hind.1, Finset.mem_union] at hx_in
        rcases hx_in with hm1 | hm2
        · have := hL1_lt _ hm1; omega
        · rcases Finset.mem_image.mp hm2 with ⟨y, hy, hyx⟩
          have : y = x := by omega
          exact this ▸ hy
      · rw [← hind.2 (j - r - 1), show j - r - 1 + r = j - 1 by omega]
        exact hlk
    · rintro ⟨hno, hL1_lt, hL2_fill, hL2_lk⟩
      have hind := hindep hno hL1_lt
      refine ⟨?_, ?_, ?_⟩
      · rw [show j - 1 = (j - r - 1) + r by omega, hind.2]; exact hL2_lk
      · rw [hind.1, Finset.mem_union]; push Not
        refine ⟨fun hm => by have := hL1_lt _ hm; omega, fun hm => ?_⟩
        rcases Finset.mem_image.mp hm with ⟨y, _, hy⟩; omega
      · intro x hrx hxj
        rw [hind.1, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨x - r, hL2_fill (x - r) (by omega), Nat.sub_add_cancel hrx⟩
  -- Now partition `All` into `Valid` and `⋃_{r ∈ Icc 1 (j - 1)} Bad r`!
  have hpart_nat : allLuckyCount j l = validLuckyCount j l +
      ∑ r ∈ Icc 1 (j - 1), ∑ s ∈ range (l + 1),
        l.choose s * noExitCount s (r - 1) * validLuckyCount (j - r) (l - s) := by
    let _ := Classical.decPred (fun α : Fin l → Fin j => IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
    let _ := Classical.decPred (fun α : Fin l → Fin j =>
      (∀ x < j, x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))) ∧ IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
    let _ := Classical.decPred (fun p : ℕ × (Fin l → Fin j) =>
      IsLuckySpot (List.ofFn (fun i => (p.2 i : ℕ))) (j - 1) ∧
      p.1 - 1 ∉ parkOcc (List.ofFn (fun i => (p.2 i : ℕ))) ∧
      ∀ x, p.1 ≤ x → x < j → x ∈ parkOcc (List.ofFn (fun i => (p.2 i : ℕ))))
    set All := Finset.univ.filter (fun α : Fin l → Fin j => IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
    set Valid := Finset.univ.filter (fun α : Fin l → Fin j =>
      (∀ x < j, x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))) ∧ IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1))
    set Bad := fun r : ℕ => Finset.univ.filter (fun α : Fin l → Fin j =>
      IsLuckySpot (List.ofFn (fun i => (α i : ℕ))) (j - 1) ∧
      r - 1 ∉ parkOcc (List.ofFn (fun i => (α i : ℕ))) ∧
      ∀ x, r ≤ x → x < j → x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ))))
    have hunion : All = Valid ∪ (Icc 1 (j - 1)).biUnion Bad := by
      ext α
      simp only [All, Valid, Bad, Finset.mem_union, Finset.mem_biUnion, mem_Icc,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlk
        by_cases hall : ∀ x < j, x ∈ parkOcc (List.ofFn (fun i => (α i : ℕ)))
        · exact Or.inl ⟨hall, hlk⟩
        · right
          push Not at hall
          -- Let `E = (range j).filter (· ∉ parkOcc α)`, nonempty, take `m = E.max' hne`!
          set E := (range j).filter (fun x => x ∉ parkOcc (List.ofFn (fun i => (α i : ℕ))))
          have hE_ne : E.Nonempty := by
            rcases hall with ⟨x, hxj, hxnot⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨mem_range.mpr hxj, hxnot⟩⟩
          set m := E.max' hE_ne
          have hm_mem : m ∈ E := Finset.max'_mem E hE_ne
          have hm_lt : m < j := mem_range.mp (Finset.mem_filter.mp hm_mem).1
          have hm_not : m ∉ parkOcc (List.ofFn (fun i => (α i : ℕ))) := (Finset.mem_filter.mp hm_mem).2
          have hm_ne : m ≠ j - 1 := fun heq => hm_not (heq ▸ hlucky_mem _ _ hlk)
          refine ⟨m + 1, ⟨by omega, by omega⟩, hlk, by simpa using hm_not, ?_⟩
          intro x hmx hxj
          by_contra hxnot
          have hxE : x ∈ E := Finset.mem_filter.mpr ⟨mem_range.mpr hxj, hxnot⟩
          have hle := Finset.le_max' E x hxE
          omega
      · rintro (⟨_, hlk⟩ | ⟨r, _, hlk, _, _⟩) <;> exact hlk
    have hdisj1 : Disjoint Valid ((Icc 1 (j - 1)).biUnion Bad) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Valid, Bad, Finset.mem_filter, Finset.mem_biUnion, mem_Icc, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨r, ⟨hr1, hrj⟩, _, hnot, _⟩
      exact hnot (h1.1 (r - 1) (by omega))
    have hdisj2 : (Icc 1 (j - 1) : Set ℕ).PairwiseDisjoint Bad := by
      intro r1 hr1 r2 hr2 hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp only [Finset.mem_coe, mem_Icc] at hr1 hr2
      have hr1_1 := hr1.1; have hr1_2 := hr1.2; have hr2_1 := hr2.1; have hr2_2 := hr2.2
      by_cases hlt : r1 < r2
      · exact h2.2.1 (h1.2.2 (r2 - 1) (by omega) (by omega))
      · exact h1.2.1 (h2.2.2 (r1 - 1) (by omega) (by omega))
    have hcard_all : allLuckyCount j l = validLuckyCount j l + ∑ r ∈ Icc 1 (j - 1), (Bad r).card := by
      change All.card = Valid.card + ∑ r ∈ Icc 1 (j - 1), (Bad r).card
      rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
    rw [hcard_all]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr1 := (mem_Icc.mp hr).1
    have hrj := (mem_Icc.mp hr).2
    -- Biject `Bad r` with the `card_split_by_threshold l (r - 1) (j - r)` set by skipping `r - 1`!
    have hsplit := card_split_by_threshold l (r - 1) (j - r)
      (fun L => ∀ x ∈ parkOcc L, x < r - 1)
      (fun L => (∀ x < j - r, x ∈ parkOcc L) ∧ IsLuckySpot L (j - r - 1))
    trans (let _ := Classical.decPred (fun α : Fin l → Fin (r - 1 + (j - r)) =>
      (∀ x ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < r - 1))), x < r - 1) ∧
      ((∀ x < j - r, x ∈ parkOcc (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r - 1 ≤ p))).map (· - (r - 1)))) ∧
       IsLuckySpot (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r - 1 ≤ p))).map (· - (r - 1))) (j - r - 1)));
      (Finset.univ.filter (fun α : Fin l → Fin (r - 1 + (j - r)) =>
      (∀ x ∈ parkOcc ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < r - 1))), x < r - 1) ∧
      ((∀ x < j - r, x ∈ parkOcc (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r - 1 ≤ p))).map (· - (r - 1)))) ∧
       IsLuckySpot (((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r - 1 ≤ p))).map (· - (r - 1))) (j - r - 1)))).card)
    swap
    · exact hsplit
    refine Finset.card_bij
      (fun α hα i =>
        if h : (α i : ℕ) < r - 1 then ⟨(α i : ℕ), by omega⟩
        else ⟨(α i : ℕ) - 1, by
          have hch := (hbad_char r hr1 hrj α).mp (Finset.mem_filter.mp hα).2
          have hne := hch.1 i
          have hlt := (α i).isLt
          omega⟩)
      ?_ ?_ ?_
    · intro α hα
      have hch := (hbad_char r hr1 hrj α).mp (Finset.mem_filter.mp hα).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hf1 : (List.ofFn (fun i : Fin l => (if (α i : ℕ) < r - 1 then (α i : ℕ) else (α i : ℕ) - 1))).filter
            (fun p => decide (p < r - 1)) =
          (List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < r - 1)) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map]
        simp only [Function.comp_def]
        have hfeq : (List.finRange l).filter (fun i => decide ((if (α i : ℕ) < r - 1 then (α i : ℕ) else (α i : ℕ) - 1) < r - 1)) =
            (List.finRange l).filter (fun i => decide ((α i : ℕ) < r - 1)) := by
          refine List.filter_congr fun i _ => ?_
          have hne := hch.1 i
          simp only [decide_eq_decide]; split_ifs <;> omega
        rw [hfeq]
        refine List.map_congr_left fun i hi => ?_
        have hlt : (α i : ℕ) < r - 1 := of_decide_eq_true (List.mem_filter.mp hi).2
        simp [hlt]
      have hf2 : ((List.ofFn (fun i : Fin l => (if (α i : ℕ) < r - 1 then (α i : ℕ) else (α i : ℕ) - 1))).filter
            (fun p => decide (r - 1 ≤ p))).map (· - (r - 1)) =
          ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r ≤ p))).map (· - r) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map, List.map_map, List.map_map]
        simp only [Function.comp_def]
        have hfeq : (List.finRange l).filter (fun i => decide (r - 1 ≤ if (α i : ℕ) < r - 1 then (α i : ℕ) else (α i : ℕ) - 1)) =
            (List.finRange l).filter (fun i => decide (r ≤ (α i : ℕ))) := by
          refine List.filter_congr fun i _ => ?_
          have hne := hch.1 i
          simp only [decide_eq_decide]; split_ifs <;> omega
        rw [hfeq]
        refine List.map_congr_left fun i hi => ?_
        have hge : r ≤ (α i : ℕ) := of_decide_eq_true (List.mem_filter.mp hi).2
        simp only [show ¬ ((α i : ℕ) < r - 1) by omega, ↓reduceIte]; omega
      have hcast_eq : (fun i : Fin l => ((if h : (α i : ℕ) < r - 1 then ⟨(α i : ℕ), by omega⟩
          else ⟨(α i : ℕ) - 1, by have := hch.1 i; have := (α i).isLt; omega⟩ : Fin (r - 1 + (j - r))) : ℕ)) =
          fun i : Fin l => if (α i : ℕ) < r - 1 then (α i : ℕ) else (α i : ℕ) - 1 := by
        ext i; split_ifs <;> rfl
      rw [hcast_eq, hf1, hf2]
      exact ⟨hch.2.1, hch.2.2.1, hch.2.2.2⟩
    · intro α1 hα1 α2 hα2 h
      have hne1 := ((hbad_char r hr1 hrj α1).mp (Finset.mem_filter.mp hα1).2).1
      have hne2 := ((hbad_char r hr1 hrj α2).mp (Finset.mem_filter.mp hα2).2).1
      ext i
      have hi := congrArg (fun f => (f i : ℕ)) h
      dsimp at hi
      have h1 := hne1 i; have h2 := hne2 i
      split_ifs at hi <;> dsimp only at hi <;> omega
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      let α : Fin l → Fin j := fun i =>
        if h : (β i : ℕ) < r - 1 then ⟨(β i : ℕ), by omega⟩
        else ⟨(β i : ℕ) + 1, by have := (β i).isLt; omega⟩
      have hno : ∀ i : Fin l, (α i : ℕ) ≠ r - 1 := by
        intro i; dsimp [α]; split_ifs <;> dsimp only <;> omega
      have hf1 : (List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (p < r - 1)) =
          (List.ofFn (fun i => (β i : ℕ))).filter (fun p => decide (p < r - 1)) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map]
        simp only [Function.comp_def]
        have hfeq : (List.finRange l).filter (fun i => decide ((α i : ℕ) < r - 1)) =
            (List.finRange l).filter (fun i => decide ((β i : ℕ) < r - 1)) := by
          refine List.filter_congr fun i _ => ?_
          dsimp [α]; simp only [decide_eq_decide]; split_ifs <;> dsimp only <;> omega
        rw [hfeq]
        refine List.map_congr_left fun i hi => ?_
        have hlt : (β i : ℕ) < r - 1 := of_decide_eq_true (List.mem_filter.mp hi).2
        simp [α, hlt]
      have hf2 : ((List.ofFn (fun i => (α i : ℕ))).filter (fun p => decide (r ≤ p))).map (· - r) =
          ((List.ofFn (fun i => (β i : ℕ))).filter (fun p => decide (r - 1 ≤ p))).map (· - (r - 1)) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map, List.map_map, List.map_map]
        simp only [Function.comp_def]
        have hfeq : (List.finRange l).filter (fun i => decide (r ≤ (α i : ℕ))) =
            (List.finRange l).filter (fun i => decide (r - 1 ≤ (β i : ℕ))) := by
          refine List.filter_congr fun i _ => ?_
          dsimp [α]; simp only [decide_eq_decide]; split_ifs <;> dsimp only <;> omega
        rw [hfeq]
        refine List.map_congr_left fun i hi => ?_
        have hge : r - 1 ≤ (β i : ℕ) := of_decide_eq_true (List.mem_filter.mp hi).2
        simp only [α, show ¬ ((β i : ℕ) < r - 1) by omega, ↓reduceDIte]; omega
      refine ⟨α, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_char r hr1 hrj α).mpr ⟨hno, ?_, ?_, ?_⟩⟩
        · rw [hf1]; exact hβ.1
        · rw [hf2]; exact hβ.2.1
        · rw [hf2]; exact hβ.2.2
      · ext i
        by_cases hlt : (β i : ℕ) < r - 1
        · have hα_eq : (α i : ℕ) = (β i : ℕ) := by dsimp [α]; rw [dif_pos hlt]
          rw [dif_pos (by omega : (α i : ℕ) < r - 1)]; exact hα_eq
        · have hα_eq : (α i : ℕ) = (β i : ℕ) + 1 := by dsimp [α]; rw [dif_neg hlt]
          rw [dif_neg (by omega : ¬ (α i : ℕ) < r - 1)]; dsimp only; omega
  -- Cast `hpart_nat` to `ℚ` and substitute `noExitCount s (r - 1) = P_wt r s`!
  rw [hpart_nat, Nat.cast_add, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hr1 := (mem_Icc.mp hr).1
  rw [Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  push_cast
  by_cases hsr : s < r
  · have hpol := pollak_no_exit_count s (r - 1) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hpol
    have hpol_q : (r : ℚ) * (noExitCount s (r - 1) : ℚ) = ((r - s : ℕ) : ℚ) * (r : ℚ) ^ s := by exact_mod_cast hpol
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP : (noExitCount s (r - 1) : ℚ) = P_wt r s := by
      unfold P_wt; rw [if_pos hsr]
      apply mul_left_cancel₀ hr0
      rw [hpol_q]
      have hpow : (r : ℚ) * (r : ℚ) ^ ((s : ℤ) - 1) = (r : ℚ) ^ s := by
        rw [← zpow_one_add₀ hr0, add_sub_cancel, zpow_natCast]
      symm
      calc (r : ℚ) * (((r - s : ℕ) : ℚ) * (r : ℚ) ^ ((s : ℤ) - 1))
          = ((r - s : ℕ) : ℚ) * ((r : ℚ) * (r : ℚ) ^ ((s : ℤ) - 1)) := by ring
        _ = ((r - s : ℕ) : ℚ) * (r : ℚ) ^ s := by rw [hpow]
    rw [hP]
  · -- For `s ≥ r`, `noExitCount s (r - 1) = 0` (by pigeonhole!) and `P_wt r s = 0`!
    have hP0 : P_wt r s = 0 := by unfold P_wt; rw [if_neg hsr]
    have hno0 : noExitCount s (r - 1) = 0 := by
      unfold noExitCount
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun α hα => ?_)
      have h := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hα).2
      have hsub : parkOcc (List.ofFn (fun i => (α i : ℕ))) ⊆ range (r - 1) :=
        fun x hx => mem_range.mpr (h x hx)
      have hle := Finset.card_le_card hsub
      rw [parkOcc_card, List.length_ofFn, card_range] at hle
      omega
    rw [hP0, hno0]; simp

/-! ## Section 7: Final End-to-End Main Theorems (Master Formula, Conjecture 13 & Question 15) -/

/-- **Main Theorem 1 (Master Closed-Form Formula for OEIS A374756)**:
for ALL `1 ≤ j ≤ n`, the number `luckySpotCount n j` of parking functions of length `n`
whose `j`-th spot is lucky equals
`((j + 1) / (2 * j)) * (n + 1)^(n - 1) - (1 / (2 * j)) * ∑_{l=0}^{j-2} C(n, l) * j^l * (n - j + 1)^(n - 1 - l)`. -/
theorem luckySpotCount_master_formula (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (luckySpotCount n j : ℚ) =
      ((j : ℚ) + 1) / (2 * (j : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) -
      1 / (2 * (j : ℚ)) * ∑ l ∈ range (j - 1),
        (n.choose l : ℚ) * (j : ℚ) ^ l * ((n - j + 1 : ℕ) : ℚ) ^ (n - 1 - l) := by
  rw [luckySpotCount_eq_L_op n j hj1 hjn]
  exact L_op_master_formula (fun a b => (validLuckyCount a b : ℚ))
    (fun a ha b => all_lucky_eq_sum_valid a b ha) n j hj1 hjn

/-- **Main Theorem 2 (Complete Resolution of Conjecture 13 — Polynomial Form & Exact Degree)**:
for every `j ≥ 2`, there is an explicit polynomial `f_poly j ∈ Polynomial ℚ` of exact degree `j - 2`
and positive leading coefficient `r_const j = (1 / (2j)) ∑_{l=0}^{j-2} j^l / l!` such that
for ALL `n ≥ j`,
`luckySpotCount n j = ((j + 1) / (2 * j)) * (n + 1)^(n - 1) - (f_poly j).eval n * (n - j + 1)^(n - j + 1)`. -/
theorem conjecture_13_polynomial_form (j : ℕ) (hj : 2 ≤ j) :
    (f_poly j).natDegree = j - 2 ∧
    (f_poly j).leadingCoeff = r_const j ∧
    0 < r_const j ∧
    ∀ n ≥ j, (luckySpotCount n j : ℚ) =
      ((j : ℚ) + 1) / (2 * (j : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) -
      (f_poly j).eval (n : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j + 1) := by
  have hdeg := f_poly_natDegree_and_leadingCoeff j hj
  refine ⟨hdeg.1, hdeg.2, r_const_pos j hj, fun n hjn => ?_⟩
  rw [luckySpotCount_master_formula n j (by omega) hjn, f_poly_eval_mul j n hj hjn]

/-- **Main Theorem 3 (Complete Resolution of Conjecture 13 — Exact Asymptotics)**:
for every fixed `j ≥ 2`, the probability that spot `j` is lucky in a uniformly random parking
function of length `n` converges as `n → ∞` to `(j + 1) / (2 * j) - r_const j * exp(-j)`. -/
theorem conjecture_13_asymptotics (j : ℕ) (hj : 2 ≤ j) :
    Filter.Tendsto
      (fun n : ℕ => (luckySpotCount n j : ℝ) / ((n : ℝ) + 1) ^ (n - 1))
      Filter.atTop (nhds (((j : ℝ) + 1) / (2 * (j : ℝ)) - (r_const j : ℝ) * Real.exp (-(j : ℝ)))) := by
  refine Filter.Tendsto.congr' ?_ (conjecture_13_asymptotics_algebraic j hj)
  filter_upwards [Filter.eventually_ge_atTop j] with n hjn
  have hm := luckySpotCount_master_formula n j (by omega) hjn
  have hm_r : (luckySpotCount n j : ℝ) =
      ((j : ℝ) + 1) / (2 * (j : ℝ)) * ((n : ℝ) + 1) ^ (n - 1) -
      1 / (2 * (j : ℝ)) * ∑ l ∈ range (j - 1),
        (n.choose l : ℝ) * (j : ℝ) ^ l * (((n : ℝ) + 1 - (j : ℝ)) ^ (n - 1 - l)) := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hm
    push_cast at hcast
    rw [hcast]
    congr 1; congr 1; refine sum_congr rfl fun l _ => ?_
    have hbase : ((n - j : ℕ) : ℝ) + 1 = (n : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub hjn]; ring
    rw [hbase]
  rw [hm_r]

/-- **Main Theorem 4 (Complete Resolution of Question 15 — Dual Formula for ALL `0 ≤ k < n`)**:
for all `n ≥ 1` and `0 ≤ k < n`,
`luckySpotCount n (n - k) = (k / (2 * (k + 1))) * (n + 1)^(n - 1) + (1 / (2 * (n - k))) * ∑_{r=0}^{k+1} C(n, r) * (n - k)^(n - r) * (k + 1)^(r - 1)`. -/
theorem question_15_dual_formula (n k : ℕ) (hk : k < n) :
    (luckySpotCount n (n - k) : ℚ) =
      (k : ℚ) / (2 * ((k + 1 : ℕ) : ℚ)) * ((n : ℚ) + 1) ^ (n - 1) +
      1 / (2 * ((n - k : ℕ) : ℚ)) * ∑ r ∈ range (k + 2),
        (n.choose r : ℚ) * ((n - k : ℕ) : ℚ) ^ (n - r) * ((k + 1 : ℕ) : ℚ) ^ ((r : ℤ) - 1) := by
  rw [luckySpotCount_master_formula n (n - k) (by omega) (Nat.sub_le n k)]
  have hsub : n - (n - k) + 1 = k + 1 := by omega
  rw [hsub]
  exact dual_formula_algebraic n k hk

/-- **Main Theorem 5 (Question 15 — Exact Penultimate Closed Form for OEIS A374533)**:
for all `n ≥ 2`, `4 * luckySpotCount n (n - 1) = (n + 1)^(n - 1) + (5 * n - 1) * (n - 1)^(n - 2)`. -/
theorem question_15_penultimate_closed_form (n : ℕ) (hn : 2 ≤ n) :
    4 * luckySpotCount n (n - 1) = (n + 1) ^ (n - 1) + (5 * n - 1) * (n - 1) ^ (n - 2) := by
  have hq : (luckySpotCount n (n - 1) : ℚ) =
      (((n : ℚ) + 1) ^ (n - 1) + (5 * (n : ℚ) - 1) * ((n - 1 : ℕ) : ℚ) ^ (n - 2)) / 4 := by
    rw [question_15_dual_formula n 1 (by omega)]
    exact penultimate_closed_form_algebraic n hn
  have hq4 : (4 : ℚ) * (luckySpotCount n (n - 1) : ℚ) =
      ((n : ℚ) + 1) ^ (n - 1) + ((5 * n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) ^ (n - 2) := by
    have h5 : ((5 * n - 1 : ℕ) : ℚ) = 5 * (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hq, h5]; ring
  exact_mod_cast hq4

/-- **Main Theorem 6 (Question 15 — Exact Asymptotics for Spot `n - k`)**:
for every fixed `k : ℕ`, the probability that spot `n - k` is lucky converges as `n → ∞` to
`k / (2 * (k + 1)) + (1 / (2 * (k + 1))) * (∑_{r=0}^{k+1} (k + 1)^r / r!) * exp(-(k + 1))`. -/
theorem question_15_asymptotics (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (luckySpotCount n (n - k) : ℝ) / ((n : ℝ) + 1) ^ (n - 1))
      Filter.atTop
      (nhds ((k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
        (1 / (2 * ((k + 1 : ℕ) : ℝ)) * ∑ r ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) *
          Real.exp (-((k + 1 : ℕ) : ℝ)))) := by
  refine Filter.Tendsto.congr' ?_ (question_15_asymptotics_algebraic k)
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
  have hm := question_15_dual_formula n k (by omega)
  have hcast := congrArg (Rat.cast (K := ℝ)) hm
  push_cast at hcast
  rw [hcast]
  simp [Nat.cast_add, Nat.cast_one]

end LuckySpotsParkingFunctions







/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-!
# OEIS A379458 — Lie-Series Flow Theorem and Resolution of Kurkov's Conjecture

This file resolves Mikhail Kurkov's December 23, 2024 open conjecture on
[OEIS A379458](https://oeis.org/A379458): for the square array defined by
`A(0, k) = 1` and
`A(n, k) = A(n - 1, k + 1) + 2 * (k + 1)! * ∑_{j=0}^{k} A(n - 1, j) / j!` (`n ≥ 1`),
the zero-th column satisfies `A(n, 0) = A217061(n + 1)` for all `n ≥ 0`, where
[OEIS A217061](https://oeis.org/A217061) has exponential generating function
`exp(A006351(x)) = 4 * LambertW(-exp((x - 1)/2)/2)^2 / exp(x)` and
[OEIS A006351](https://oeis.org/A006351) is the unique formal power series `φ(x)`
satisfying `(1 - φ(x)) * φ'(x) = 1 + φ(x)` with `φ(0) = 0`.

We prove a general `c`-parametric Lie-series / autonomous flow theorem over
`PowerSeries ℚ`: for any `c : ℚ`, let `A_gen c` satisfy `A_gen c 0 k = 1` and
`A_gen c (n + 1) k = A_gen c n (k + 1) + c * (k + 1)! * ∑_{j=0}^{k} A_gen c n j / j!`.
Using the formal Lie-series ring homomorphism `Φ_c : ℚ[[y]] →+* ℚ[[x]]` attached to
the derivation `δ_c(h) = v_c * h'` with `v_c(y) = (1 + (c - 1) y) / (1 - y)`:
1. `flowSeries_ode`: `φ_c := Φ_c(Y)` satisfies `(1 - φ_c) * φ_c' = 1 + (c - 1) * φ_c`
   and `φ_c(0) = 0` (uniquely determined by `flowSeries_unique`).
2. `expFlowSeries_ode`: `H_c := Φ_c(exp Y)` satisfies `H_c' = φ_c' * H_c` and `H_c(0) = 1`
   (uniquely determined by `expFlowSeries_unique`), characterizing `H_c = exp(φ_c)`.
3. `egfCol0_eq_fderiv_expFlowSeries`: the zero-th column EGF
   `E_c(x) = ∑_{n ≥ 0} (A_gen c n 0 / n!) x^n` equals `H_c'`.
4. `conjecture_kurkov_a379458`: specializing `c = 2`, for ANY formal power series
   `φ` satisfying the A006351 ODE `(1 - φ) * φ' = 1 + φ, φ(0) = 0` and ANY `H`
   satisfying the A217061 ODE `H' = φ' * H, H(0) = 1`, we have
   `A379458 n 0 = (n + 1)! * [x^(n + 1)] H` for all `n : ℕ`.
5. `a217061_lambert_eq`: `H_2 * exp(x) = (1 + φ_2)^2` in `ℚ[[x]]`.
-/

namespace OEIS379458

open scoped BigOperators
open Finset PowerSeries

/-! ### Section 1: Formal Derivative on `PowerSeries ℚ` -/

/-- Formal derivative on `PowerSeries ℚ`: `d/dx (∑ c_n x^n) = ∑ (n + 1) c_{n+1} x^n`. -/
noncomputable def fderivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

@[simp] lemma coeff_fderivPS (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (fderivPS f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [fderivPS]

lemma fderivPS_add (f g : PowerSeries ℚ) :
    fderivPS (f + g) = fderivPS f + fderivPS g := by
  ext n
  simp [mul_add]

lemma fderivPS_sub (f g : PowerSeries ℚ) :
    fderivPS (f - g) = fderivPS f - fderivPS g := by
  ext n
  simp [mul_sub]

lemma fderivPS_C (a : ℚ) : fderivPS (PowerSeries.C a) = 0 := by
  ext n
  simp

lemma fderivPS_X : fderivPS (X : PowerSeries ℚ) = 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_X]
  | succ n => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

lemma fderivPS_exp : fderivPS (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
  ext n
  rw [coeff_fderivPS, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  rw [Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

lemma fderivPS_mul (f g : PowerSeries ℚ) :
    fderivPS (f * g) = fderivPS f * g + f * fderivPS g := by
  ext n
  simp only [fderivPS, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (n + 1),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff j g) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * (((j + 1 : ℕ) : ℚ) * PowerSeries.coeff (j + 1) g)) n]
  have h1 :
      ∑ i ∈ range (n + 1),
        ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n - i) g =
      ∑ i ∈ range (n + 2),
        (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
  have h2 :
      ∑ i ∈ range (n + 1),
        PowerSeries.coeff i f * (((n - i + 1 : ℕ) : ℚ) * PowerSeries.coeff (n - i + 1) g) =
      ∑ i ∈ range (n + 2),
        ((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < n + 1 := Finset.mem_range.mp hi
    have heq : n + 1 - i = n - i + 1 := by omega
    rw [heq]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hle
  linear_combination (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hadd.symm

/-! ### Section 2: Parametric Array `A_gen c` and Vector-Field Derivation `δ_c` -/

/-- General `c`-parametric square array:
`A_gen c 0 k = 1`,
`A_gen c (n + 1) k = A_gen c n (k + 1) + c * (k + 1)! * ∑_{j=0}^{k} A_gen c n j / j!`.
For `c = 2`, this is OEIS A379458. -/
def A_gen (c : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k =>
      A_gen c n (k + 1) +
        c * ((k + 1).factorial : ℚ) * ∑ j ∈ range (k + 1), A_gen c n j / (j.factorial : ℚ)

/-- The OEIS A379458 square array (`c = 2`). -/
def A379458 (n k : ℕ) : ℚ := A_gen 2 n k

/-- The formal rational series `v_c(y) = (1 + (c - 1) y) / (1 - y) = 1 + c y + c y^2 + ...`. -/
noncomputable def vSeries (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 1 else c

@[simp] lemma constantCoeff_vSeries (c : ℚ) :
    PowerSeries.constantCoeff (vSeries c) = 1 := by
  simp [vSeries]

lemma one_sub_X_mul_vSeries (c : ℚ) :
    (1 - X) * vSeries c = 1 + PowerSeries.C (c - 1) * X := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
      simp [vSeries]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
      cases n with
      | zero =>
          simp [vSeries]
      | succ n =>
          simp [vSeries]

/-- The vector-field derivation `δ_c(h) = v_c * h'` on `PowerSeries ℚ`. -/
noncomputable def delta (c : ℚ) (h : PowerSeries ℚ) : PowerSeries ℚ :=
  vSeries c * fderivPS h

lemma delta_add (c : ℚ) (f g : PowerSeries ℚ) :
    delta c (f + g) = delta c f + delta c g := by
  unfold delta
  rw [fderivPS_add, mul_add]

lemma delta_C (c a : ℚ) : delta c (PowerSeries.C a) = 0 := by
  unfold delta
  rw [fderivPS_C, mul_zero]

lemma delta_one (c : ℚ) : delta c 1 = 0 := by
  simpa using delta_C c 1

lemma delta_mul (c : ℚ) (f g : PowerSeries ℚ) :
    delta c (f * g) = delta c f * g + f * delta c g := by
  unfold delta
  rw [fderivPS_mul]
  ring

lemma delta_X (c : ℚ) : delta c X = vSeries c := by
  unfold delta
  rw [fderivPS_X, mul_one]

lemma delta_exp (c : ℚ) : delta c (PowerSeries.exp ℚ) = vSeries c * PowerSeries.exp ℚ := by
  unfold delta
  rw [fderivPS_exp]

/-- Iterated Leibniz rule for the derivation `δ_c`:
`δ_c^n (f * g) = ∑_{i=0}^{n} C(n, i) * δ_c^i(f) * δ_c^{n - i}(g)`. -/
lemma delta_iter_mul (c : ℚ) : ∀ (n : ℕ) (f g : PowerSeries ℚ),
    (delta c)^[n] (f * g) =
      ∑ i ∈ range (n + 1),
        PowerSeries.C (n.choose i : ℚ) * (delta c)^[i] f * (delta c)^[n - i] g
  | 0, f, g => by
      simp
  | n + 1, f, g => by
      rw [Function.iterate_succ_apply', delta_iter_mul c n f g]
      have hsum_delta : ∀ (s : Finset ℕ) (u : ℕ → PowerSeries ℚ),
          delta c (∑ i ∈ s, u i) = ∑ i ∈ s, delta c (u i) := by
        intro s u
        induction s using Finset.cons_induction with
        | empty => simpa using delta_C c 0
        | cons a s ha ih => rw [Finset.sum_cons, delta_add, ih, Finset.sum_cons]
      rw [hsum_delta]
      have hterm : ∀ i ∈ range (n + 1),
          delta c (PowerSeries.C (n.choose i : ℚ) * (delta c)^[i] f * (delta c)^[n - i] g) =
          PowerSeries.C (n.choose i : ℚ) * (delta c)^[i + 1] f * (delta c)^[n - i] g +
          PowerSeries.C (n.choose i : ℚ) * (delta c)^[i] f * (delta c)^[n - i + 1] g := by
        intro i _
        rw [mul_assoc, delta_mul, delta_C, zero_mul, zero_add, delta_mul]
        simp only [Function.iterate_succ_apply']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      -- Split LHS into two shifted sums and combine via Pascal's identity
      have h1 :
          ∑ i ∈ range (n + 1),
            PowerSeries.C (n.choose i : ℚ) * (delta c)^[i + 1] f * (delta c)^[n - i] g =
          ∑ i ∈ range (n + 1),
            PowerSeries.C (n.choose i : ℚ) * (delta c)^[i + 1] f * (delta c)^[n + 1 - (i + 1)] g := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : n + 1 - (i + 1) = n - i := by omega
        rw [this]
      have h2 :
          ∑ i ∈ range (n + 1),
            PowerSeries.C (n.choose i : ℚ) * (delta c)^[i] f * (delta c)^[n - i + 1] g =
          PowerSeries.C ((n + 1).choose 0 : ℚ) * (delta c)^[0] f * (delta c)^[n + 1 - 0] g +
          ∑ i ∈ range n,
            PowerSeries.C (n.choose (i + 1) : ℚ) * (delta c)^[i + 1] f *
              (delta c)^[n + 1 - (i + 1)] g := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < n := Finset.mem_range.mp hi
          have : n - (i + 1) + 1 = n + 1 - (i + 1) := by omega
          rw [this]
      rw [h1, h2]
      symm
      rw [Finset.sum_range_succ' _ (n + 1), add_comm]
      -- Peel off the top term `i = n` from `range (n + 1)` on both sides
      rw [Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
      have hcombine :
          ∑ i ∈ range n,
            PowerSeries.C ((n + 1).choose (i + 1) : ℚ) * (delta c)^[i + 1] f *
              (delta c)^[n + 1 - (i + 1)] g =
          ∑ i ∈ range n,
            PowerSeries.C (n.choose i : ℚ) * (delta c)^[i + 1] f * (delta c)^[n + 1 - (i + 1)] g +
          ∑ i ∈ range n,
            PowerSeries.C (n.choose (i + 1) : ℚ) * (delta c)^[i + 1] f *
              (delta c)^[n + 1 - (i + 1)] g := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpas : ((n + 1).choose (i + 1) : ℚ) = (n.choose i : ℚ) + (n.choose (i + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ n i
        rw [hpas, map_add]
        ring
      rw [hcombine]
      simp only [Nat.choose_self]
      ring

/-! ### Section 3: Row EGFs and the Lie-Series Ring Homomorphism `Φ_c` -/

/-- The `n`-th row EGF `f_n(y) = ∑_{k ≥ 0} (A_gen c n k / k!) y^k`. -/
noncomputable def rowEGF (c : ℚ) (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => A_gen c n k / (k.factorial : ℚ)

lemma rowEGF_zero (c : ℚ) : rowEGF c 0 = PowerSeries.exp ℚ := by
  ext k
  rw [rowEGF, PowerSeries.coeff_mk, PowerSeries.coeff_exp]
  simp [A_gen]

lemma rowEGF_succ (c : ℚ) (n : ℕ) :
    rowEGF c (n + 1) = fderivPS (vSeries c * rowEGF c n) := by
  ext k
  rw [rowEGF, PowerSeries.coeff_mk, coeff_fderivPS, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (vSeries c) * PowerSeries.coeff j (rowEGF c n)) (k + 1),
    Finset.sum_range_succ']
  simp only [vSeries, PowerSeries.coeff_mk, ↓reduceIte, one_mul, Nat.sub_zero,
    Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hsum :
      ∑ i ∈ range (k + 1), c * PowerSeries.coeff (k + 1 - (i + 1)) (rowEGF c n) =
      c * ∑ j ∈ range (k + 1), A_gen c n j / (j.factorial : ℚ) := by
    rw [← Finset.mul_sum]
    congr 1
    have hrev :
        ∑ i ∈ range (k + 1), PowerSeries.coeff (k - i) (rowEGF c n) =
        ∑ j ∈ range (k + 1), PowerSeries.coeff j (rowEGF c n) := by
      exact Finset.sum_range_reflect (fun j => PowerSeries.coeff j (rowEGF c n)) (k + 1)
    have hsub :
        ∑ i ∈ range (k + 1), PowerSeries.coeff (k + 1 - (i + 1)) (rowEGF c n) =
        ∑ i ∈ range (k + 1), PowerSeries.coeff (k - i) (rowEGF c n) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k + 1 - (i + 1) = k - i := by omega
      rw [this]
    rw [hsub, hrev]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rowEGF]
  rw [hsum]
  dsimp only [A_gen, rowEGF]
  rw [PowerSeries.coeff_mk]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hkf, hk1]
  ring

/-- Conjugated row EGF `g_n = v_c * f_n` satisfies `g_n = δ_c^n (v_c * exp Y)`. -/
lemma vSeries_mul_rowEGF_eq_delta_iter (c : ℚ) : ∀ (n : ℕ),
    vSeries c * rowEGF c n = (delta c)^[n] (vSeries c * PowerSeries.exp ℚ)
  | 0 => by
      simp [rowEGF_zero]
  | n + 1 => by
      rw [rowEGF_succ, Function.iterate_succ_apply', ← vSeries_mul_rowEGF_eq_delta_iter c n]
      rfl

/-- Formal Lie-series map `Φ_c(h) = ∑_{n ≥ 0} (constantCoeff (δ_c^n h) / n!) x^n`. -/
noncomputable def lieMap (c : ℚ) (h : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.constantCoeff ((delta c)^[n] h) / (n.factorial : ℚ)

@[simp] lemma constantCoeff_lieMap (c : ℚ) (h : PowerSeries ℚ) :
    PowerSeries.constantCoeff (lieMap c h) = PowerSeries.constantCoeff h := by
  simp [lieMap]

lemma lieMap_one (c : ℚ) : lieMap c 1 = 1 := by
  ext n
  cases n with
  | zero => simp [lieMap]
  | succ n =>
      rw [lieMap, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
      have h0 : (delta c)^[n + 1] 1 = 0 := by
        induction n with
        | zero => simp [delta_one]
        | succ m ih =>
            rw [Function.iterate_succ_apply', ih]
            simpa using delta_C c 0
      rw [h0, map_zero, zero_div]

lemma lieMap_add (c : ℚ) (f g : PowerSeries ℚ) :
    lieMap c (f + g) = lieMap c f + lieMap c g := by
  ext n
  have hiter : ∀ k, (delta c)^[k] (f + g) = (delta c)^[k] f + (delta c)^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, delta_add]
  simp [lieMap, hiter n, add_div]

lemma lieMap_sub (c : ℚ) (f g : PowerSeries ℚ) :
    lieMap c (f - g) = lieMap c f - lieMap c g := by
  have h : lieMap c (f - g) + lieMap c g = lieMap c f := by
    rw [← lieMap_add, sub_add_cancel]
  linear_combination h

lemma lieMap_C (c a : ℚ) : lieMap c (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n with
  | zero => simp [lieMap]
  | succ n =>
      rw [lieMap, PowerSeries.coeff_mk, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
      have h0 : (delta c)^[n + 1] (PowerSeries.C a) = 0 := by
        induction n with
        | zero => simp [delta_C]
        | succ m ih =>
            rw [Function.iterate_succ_apply', ih]
            simpa using delta_C c 0
      rw [h0, map_zero, zero_div]

/-- `Φ_c` is multiplicative on `PowerSeries ℚ` (via the iterated Leibniz rule). -/
lemma lieMap_mul (c : ℚ) (f g : PowerSeries ℚ) :
    lieMap c (f * g) = lieMap c f * lieMap c g := by
  ext n
  rw [lieMap, PowerSeries.coeff_mk, delta_iter_mul c n f g, map_sum, Finset.sum_div,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (lieMap c f) * PowerSeries.coeff j (lieMap c g)) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [lieMap, PowerSeries.coeff_mk, map_mul, PowerSeries.constantCoeff_C]
  have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsf : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hif, hsf, hnf]
  rw [← hch]
  ring

/-- `Φ_c` intertwines `δ_c` with the formal derivative `fderivPS`: `Φ_c(δ_c h) = (Φ_c h)'`. -/
lemma fderivPS_lieMap (c : ℚ) (h : PowerSeries ℚ) :
    fderivPS (lieMap c h) = lieMap c (delta c h) := by
  ext n
  rw [coeff_fderivPS, lieMap, lieMap, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Function.iterate_succ_apply (delta c) n h]
  rw [Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

/-! ### Section 4: Autonomous Flow ODE, Uniqueness, and Resolution of Kurkov's Conjecture -/

/-- The autonomous flow series `φ_c(x) = Φ_c(Y) ∈ ℚ[[x]]`.
For `c = 2`, this is the e.g.f. of OEIS A006351. -/
noncomputable def flowSeries (c : ℚ) : PowerSeries ℚ := lieMap c X

/-- The exponentiated flow series `H_c(x) = Φ_c(exp Y) = exp(φ_c(x)) ∈ ℚ[[x]]`.
For `c = 2`, this is the e.g.f. of OEIS A217061. -/
noncomputable def expFlowSeries (c : ℚ) : PowerSeries ℚ := lieMap c (PowerSeries.exp ℚ)

/-- The exponential generating function of the zero-th column `n ↦ A_gen c n 0`. -/
noncomputable def egfCol0 (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => A_gen c n 0 / (n.factorial : ℚ)

@[simp] lemma constantCoeff_flowSeries (c : ℚ) :
    PowerSeries.constantCoeff (flowSeries c) = 0 := by
  simp [flowSeries]

@[simp] lemma constantCoeff_expFlowSeries (c : ℚ) :
    PowerSeries.constantCoeff (expFlowSeries c) = 1 := by
  simp [expFlowSeries]

/-- **Main Theorem 1 (Autonomous Flow ODE)**:
For every `c : ℚ`, `φ_c = flowSeries c` satisfies `(1 - φ_c) * φ_c' = 1 + (c - 1) * φ_c`
with `φ_c(0) = 0`. For `c = 2`, this is `(1 - φ) * φ' = 1 + φ` (OEIS A006351). -/
theorem flowSeries_ode (c : ℚ) :
    (1 - flowSeries c) * fderivPS (flowSeries c) = 1 + PowerSeries.C (c - 1) * flowSeries c := by
  unfold flowSeries
  rw [fderivPS_lieMap, delta_X, ← lieMap_one c, ← lieMap_sub, ← lieMap_mul,
    one_sub_X_mul_vSeries, lieMap_add, lieMap_one, lieMap_mul, lieMap_C]

/-- **Main Theorem 2 (Exponentiated Flow ODE)**:
For every `c : ℚ`, `H_c = expFlowSeries c` satisfies `H_c' = φ_c' * H_c` with `H_c(0) = 1`,
characterizing `H_c = exp(φ_c)`. For `c = 2`, this is the e.g.f. of OEIS A217061. -/
theorem expFlowSeries_ode (c : ℚ) :
    fderivPS (expFlowSeries c) = fderivPS (flowSeries c) * expFlowSeries c := by
  unfold expFlowSeries flowSeries
  rw [fderivPS_lieMap, fderivPS_lieMap, delta_exp, delta_X, lieMap_mul]

/-- **Main Theorem 3 (Zero-th Column EGF Identity)**:
For every `c : ℚ`, `egfCol0 c = (expFlowSeries c)'` in `ℚ[[x]]`. -/
theorem egfCol0_eq_fderiv_expFlowSeries (c : ℚ) :
    egfCol0 c = fderivPS (expFlowSeries c) := by
  have h1 : egfCol0 c = lieMap c (vSeries c * PowerSeries.exp ℚ) := by
    ext n
    rw [egfCol0, lieMap, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← vSeries_mul_rowEGF_eq_delta_iter c n, map_mul, constantCoeff_vSeries, one_mul]
    simp [rowEGF]
  rw [h1, expFlowSeries, fderivPS_lieMap, delta_exp]

/-- Uniqueness of the autonomous flow ODE `(1 - φ) * φ' = 1 + (c - 1) * φ` with `φ(0) = 0`. -/
theorem flowSeries_unique (c : ℚ) {φ : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff φ = 0)
    (hode : (1 - φ) * fderivPS φ = 1 + PowerSeries.C (c - 1) * φ) :
    φ = flowSeries c := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        simpa using h0
    | succ n =>
        have h1 := congr_arg (PowerSeries.coeff n) hode
        have h2 := congr_arg (PowerSeries.coeff n) (flowSeries_ode c)
        rw [sub_mul, one_mul, map_sub, map_add, coeff_fderivPS, PowerSeries.coeff_C_mul] at h1 h2
        have heq_rhs : PowerSeries.coeff n φ = PowerSeries.coeff n (flowSeries c) :=
          ih n (Nat.lt_succ_self n)
        have heq_mul :
            PowerSeries.coeff n (φ * fderivPS φ) =
            PowerSeries.coeff n (flowSeries c * fderivPS (flowSeries c)) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i φ * PowerSeries.coeff j (fderivPS φ)) n,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i (flowSeries c) *
                PowerSeries.coeff j (fderivPS (flowSeries c))) n,
            Finset.sum_range_succ', Finset.sum_range_succ']
          have hz1 : PowerSeries.coeff 0 φ = 0 := by simpa using h0
          have hz2 : PowerSeries.coeff 0 (flowSeries c) = 0 := by simp
          rw [hz1, hz2, zero_mul, zero_mul, add_zero, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < n := Finset.mem_range.mp hi
          rw [coeff_fderivPS, coeff_fderivPS]
          have ha : i + 1 < n + 1 := by omega
          have hb : n - (i + 1) + 1 < n + 1 := by omega
          rw [ih (i + 1) ha, ih (n - (i + 1) + 1) hb]
        rw [heq_rhs, heq_mul] at h1
        have hmul : ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) φ =
            ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (flowSeries c) := by
          linarith
        exact mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0) hmul

/-- Uniqueness of the exponentiated flow ODE `H' = φ' * H` with `H(0) = 1`. -/
theorem expFlowSeries_unique (c : ℚ) {H : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff H = 1)
    (hode : fderivPS H = fderivPS (flowSeries c) * H) :
    H = expFlowSeries c := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        simpa using h0
    | succ n =>
        have h1 := congr_arg (PowerSeries.coeff n) hode
        have h2 := congr_arg (PowerSeries.coeff n) (expFlowSeries_ode c)
        rw [coeff_fderivPS] at h1 h2
        have heq_mul :
            PowerSeries.coeff n (fderivPS (flowSeries c) * H) =
            PowerSeries.coeff n (fderivPS (flowSeries c) * expFlowSeries c) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i (fderivPS (flowSeries c)) * PowerSeries.coeff j H) n,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i (fderivPS (flowSeries c)) *
                PowerSeries.coeff j (expFlowSeries c)) n]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : n - i < n + 1 := by
            have := Finset.mem_range.mp hi
            omega
          rw [ih (n - i) hle]
        rw [heq_mul] at h1
        have hmul : ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) H =
            ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (expFlowSeries c) := by
          linarith
        exact mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0) hmul

/-- **Main Theorem 4 (Resolution of Kurkov's Conjecture on OEIS A379458)**:
For any formal power series `φ` satisfying the defining ODE of OEIS A006351
(`(1 - φ) * φ' = 1 + φ`, `φ(0) = 0`) and any `H` satisfying the defining ODE of
OEIS A217061 (`H' = φ' * H`, `H(0) = 1`, i.e., `H = exp(φ)`), we have
`A379458 n 0 = (n + 1)! * [x^(n + 1)] H` (`= A217061(n + 1)`) for all `n : ℕ`. -/
theorem conjecture_kurkov_a379458 {φ H : PowerSeries ℚ}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ : (1 - φ) * fderivPS φ = 1 + φ)
    (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : fderivPS H = fderivPS φ * H) (n : ℕ) :
    A379458 n 0 = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) H := by
  have hφ_eq : φ = flowSeries 2 := by
    apply flowSeries_unique 2 hφ0
    have hC1 : PowerSeries.C (2 - 1 : ℚ) = 1 := by norm_num
    rw [hC1, one_mul]
    exact hφ
  have hH_eq : H = expFlowSeries 2 := by
    apply expFlowSeries_unique 2 hH0
    rwa [← hφ_eq]
  have hegf := congr_arg (PowerSeries.coeff n) (egfCol0_eq_fderiv_expFlowSeries 2)
  rw [egfCol0, PowerSeries.coeff_mk, coeff_fderivPS, ← hH_eq] at hegf
  unfold A379458
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ]
  push_cast
  have hmul := congr_arg (fun t => t * (n.factorial : ℚ)) hegf
  rw [div_mul_cancel₀ _ hnf] at hmul
  push_cast at hmul
  linear_combination hmul

/-- Exact Lambert-W algebraic-exponential identity for OEIS A217061 (`c = 2`):
`H_2(x) * exp(x) = (1 + φ_2(x))^2` in `ℚ[[x]]`
(matching Kotesovec's formula `4 * LambertW(-exp((x-1)/2)/2)^2 / exp(x)`). -/
theorem a217061_lambert_eq :
    expFlowSeries 2 * PowerSeries.exp ℚ = (1 + flowSeries 2) ^ 2 := by
  let D : PowerSeries ℚ := expFlowSeries 2 * PowerSeries.exp ℚ - (1 + flowSeries 2) ^ 2
  have hD0 : PowerSeries.constantCoeff D = 0 := by
    simp [D]
  have hφ : (1 - flowSeries 2) * fderivPS (flowSeries 2) = 1 + flowSeries 2 := by
    have h := flowSeries_ode 2
    have hC1 : PowerSeries.C (2 - 1 : ℚ) = 1 := by norm_num
    rwa [hC1, one_mul] at h
  have hH : fderivPS (expFlowSeries 2) = fderivPS (flowSeries 2) * expFlowSeries 2 :=
    expFlowSeries_ode 2
  have hDode : (1 + flowSeries 2) * fderivPS D = 2 * fderivPS (flowSeries 2) * D := by
    dsimp only [D]
    rw [fderivPS_sub, fderivPS_mul, fderivPS_exp, pow_two, fderivPS_mul, fderivPS_add,
      show fderivPS (1 : PowerSeries ℚ) = 0 by simpa using fderivPS_C 1, zero_add, hH]
    have hfactor : (1 + flowSeries 2) * (fderivPS (flowSeries 2) + 1) =
        2 * fderivPS (flowSeries 2) := by
      linear_combination -hφ
    calc
      (1 + flowSeries 2) *
          (fderivPS (flowSeries 2) * expFlowSeries 2 * PowerSeries.exp ℚ +
            expFlowSeries 2 * PowerSeries.exp ℚ -
            (fderivPS (flowSeries 2) * (1 + flowSeries 2) +
              (1 + flowSeries 2) * fderivPS (flowSeries 2)))
          = ((1 + flowSeries 2) * (fderivPS (flowSeries 2) + 1)) *
              (expFlowSeries 2 * PowerSeries.exp ℚ) -
            2 * fderivPS (flowSeries 2) * (1 + flowSeries 2) * (1 + flowSeries 2) := by ring
      _ = 2 * fderivPS (flowSeries 2) * (expFlowSeries 2 * PowerSeries.exp ℚ) -
            2 * fderivPS (flowSeries 2) * (1 + flowSeries 2) * (1 + flowSeries 2) := by
            rw [hfactor]
      _ = 2 * fderivPS (flowSeries 2) *
            (expFlowSeries 2 * PowerSeries.exp ℚ - (1 + flowSeries 2) * (1 + flowSeries 2)) := by
            ring
  have hDzero : D = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using hD0
      | succ n =>
          have hn := congr_arg (PowerSeries.coeff n) hDode
          rw [add_mul, one_mul, map_add, coeff_fderivPS] at hn
          have hL0 : PowerSeries.coeff n (flowSeries 2 * fderivPS D) = 0 := by
            rw [PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i (flowSeries 2) * PowerSeries.coeff j (fderivPS D)) n,
              Finset.sum_range_succ']
            have hz : PowerSeries.coeff 0 (flowSeries 2) = 0 := by simp
            rw [hz, zero_mul, add_zero]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hilt : i < n := Finset.mem_range.mp hi
            rw [coeff_fderivPS, ih (n - (i + 1) + 1) (by omega)]; simp
          have hR0 : PowerSeries.coeff n (2 * fderivPS (flowSeries 2) * D) = 0 := by
            rw [PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i (2 * fderivPS (flowSeries 2)) *
                  PowerSeries.coeff j D) n]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hle : n - i < n + 1 := by
              have := Finset.mem_range.mp hi
              omega
            rw [ih (n - i) hle]; simp
          rw [hL0, add_zero, hR0] at hn
          exact (mul_eq_zero.mp hn).resolve_left (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0)
  exact sub_eq_zero.mp hDzero

/-- Exact evaluation of the initial 6 terms of `A379458(n, 0)` (`n = 0..5`),
matching `A217061(1..6) = 1, 3, 15, 109, 1053, 12767`. -/
theorem a379458_col0_initial :
    A379458 0 0 = 1 ∧ A379458 1 0 = 3 ∧ A379458 2 0 = 15 ∧
    A379458 3 0 = 109 ∧ A379458 4 0 = 1053 ∧ A379458 5 0 = 12767 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold A379458
    norm_num [A_gen, Finset.sum_range_succ, Nat.factorial]

end OEIS379458

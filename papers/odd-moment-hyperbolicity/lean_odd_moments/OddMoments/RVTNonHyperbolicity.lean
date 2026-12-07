/-
  OddMoments/RVTNonHyperbolicity.lean
  Theorem 3: Universal Non-Hyperbolicity of ALL (ρ, v, θ)-Only Margins
  for ALL Odd Moment Orders M = 2n - 1 ≥ 5 (n ≥ 3).

  Resolves Bandopadhyay (arXiv:2606.26032v2, Section II.E, where only M = 5 / n = 3
  was proved) for EVERY odd order M = 2n - 1 ≥ 5:
  - Odd n ≥ 3: Q_rvt(0) = (n - 1) n! > 0 forces a negative μ = λ² root by Vieta
    (via `odd_deg_pos_const_no_nonneg_factorization`).
  - Even n = 2m ≥ 4: exact closed-form low-degree coefficients q₀, q₁, q₂, q₃ of
    Q_rvt(μ) proved by induction on m from the Hermite three-term recurrence,
    combined with R_m = (2m)! / ((2m-1)!!)^2 ≥ 8/3, strictly violate the universal
    nonnegative-root inequality 3 e₁ e₃ ≤ 2 e₂² (`elemSym2_sq_ge_three_halves`)
    applied to the reciprocal roots 1 / μᵢ > 0.

  100% pure Lean 4.36.0 (zero Mathlib, zero sorry, core axioms only).
-/
import OddMoments.OrderedField
import OddMoments.HermiteCD

namespace OddMoments

section RVTAlgebra

variable {F : Type} [OrdField F]

/-- `k`-th coefficient of a polynomial `p : Poly F` (0 beyond `p.length`). -/
def coeffPoly : Poly F → Nat → F
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeffPoly cs k

theorem coeffPoly_add (p q : Poly F) (k : Nat) :
    coeffPoly (polyAdd p q) k = coeffPoly p k + coeffPoly q k := by
  induction p generalizing q k with
  | nil =>
      cases q with
      | nil => simp [polyAdd, coeffPoly, OrdField.zero_add]
      | cons b bs => simp [polyAdd, coeffPoly, OrdField.zero_add]
  | cons a as ih =>
      cases q with
      | nil => simp [polyAdd, coeffPoly, add_zero']
      | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => exact ih bs k'

theorem coeffPoly_scale (c : F) (p : Poly F) (k : Nat) :
    coeffPoly (polyScale c p) k = c * coeffPoly p k := by
  induction p generalizing k with
  | nil => simp [polyScale, coeffPoly, mul_zero']
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem coeffPoly_sub (p q : Poly F) (k : Nat) :
    coeffPoly (polySub p q) k = coeffPoly p k - coeffPoly q k := by
  unfold polySub polyNeg
  rw [coeffPoly_add, coeffPoly_scale, neg_mul', OrdField.one_mul, OrdField.sub_eq_add_neg]

theorem coeffPoly_mul_polyX_zero (p : Poly F) :
    coeffPoly (polyMul polyX p) 0 = 0 := by
  unfold polyX polyMul
  rw [coeffPoly_add, coeffPoly_scale, zero_mul', OrdField.zero_add]; rfl

theorem coeffPoly_mul_polyX_succ (p : Poly F) (k : Nat) :
    coeffPoly (polyMul polyX p) (k + 1) = coeffPoly p k := by
  unfold polyX polyMul
  rw [coeffPoly_add, coeffPoly_scale, zero_mul', OrdField.zero_add]
  change coeffPoly (polyAdd (polyScale 1 p) (0 :: [])) k = coeffPoly p k
  rw [coeffPoly_add, coeffPoly_scale, OrdField.one_mul]
  cases k with
  | zero => simp [coeffPoly, add_zero']
  | succ k' => simp [coeffPoly, add_zero']

/-- Exact Hermite coefficient recurrence for `k = 0` and `k + 1`. -/
theorem coeff_He_zero_step (n : Nat) :
    coeffPoly (He (F := F) (n + 2)) 0 =
      -(natCast (n + 1)) * coeffPoly (He (F := F) n) 0 := by
  change coeffPoly (polySub (polyMul polyX (He (n + 1))) (polyScale (natCast (n + 1)) (He n))) 0 = _
  rw [coeffPoly_sub, coeffPoly_mul_polyX_zero, coeffPoly_scale,
      OrdField.sub_eq_add_neg, OrdField.zero_add, neg_mul']

theorem coeff_He_succ_step (n k : Nat) :
    coeffPoly (He (F := F) (n + 2)) (k + 1) =
      coeffPoly (He (F := F) (n + 1)) k -
      natCast (n + 1) * coeffPoly (He (F := F) n) (k + 1) := by
  change coeffPoly (polySub (polyMul polyX (He (n + 1))) (polyScale (natCast (n + 1)) (He n))) (k + 1) = _
  rw [coeffPoly_sub, coeffPoly_mul_polyX_succ, coeffPoly_scale]

/-- Odd-parity vanishing: `[x^k] He_n(x) = 0` whenever `n % 2 ≠ k % 2`. -/
theorem coeff_He_parity_zero (n : Nat) :
    ∀ k : Nat, n % 2 ≠ k % 2 → coeffPoly (He (F := F) n) k = 0 := by
  have hpair : ∀ m : Nat,
      (∀ k, m % 2 ≠ k % 2 → coeffPoly (He (F := F) m) k = 0) ∧
      (∀ k, (m + 1) % 2 ≠ k % 2 → coeffPoly (He (F := F) (m + 1)) k = 0) := by
    intro m
    induction m with
    | zero =>
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · cases k with
          | zero => exact absurd rfl hk
          | succ k' => rfl
        · match k with
          | 0 => rfl
          | 1 => exact absurd rfl hk
          | k' + 2 => rfl
    | succ m ih =>
        refine ⟨ih.2, fun k hk => ?_⟩
        cases k with
        | zero =>
            rw [coeff_He_zero_step, ih.1 0 (by omega), mul_zero']
        | succ k' =>
            rw [coeff_He_succ_step, ih.2 k' (by omega), ih.1 (k' + 1) (by omega),
                mul_zero', OrdField.sub_eq_add_neg, neg_zero', OrdField.zero_add]
  exact (hpair n).1

/-- Odd double factorial `(2m - 1)!!`. -/
def doubleFactOdd : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * m + 1) * doubleFactOdd m

theorem doubleFactOdd_pos : ∀ m : Nat, 0 < doubleFactOdd m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (by omega) (doubleFactOdd_pos m)

/-- Sign `(-1)^m` in `F`. -/
def signF (m : Nat) : F :=
  if m % 2 = 0 then 1 else -1

theorem signF_succ (m : Nat) : signF (F := F) (m + 1) = -(signF m) := by
  unfold signF
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    simp [h, h1, neg_neg']

theorem signF_sq (m : Nat) : signF (F := F) m * signF m = 1 := by
  unfold signF
  by_cases h : m % 2 = 0
  · simp [h, OrdField.one_mul]
  · simp [h, neg_mul_neg', OrdField.one_mul]

/-- Exact closed form for `[x^0] He_{2m}(x) = (-1)^m (2m-1)!!`. -/
theorem coeff_He_even_0 (m : Nat) :
    coeffPoly (He (F := F) (2 * m)) 0 = signF m * natCast (doubleFactOdd m) := by
  induction m with
  | zero => simp [He, coeffPoly, signF, doubleFactOdd, natCast_one, OrdField.one_mul]
  | succ m ih =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, coeff_He_zero_step, ih, signF_succ, doubleFactOdd, natCast_mul, neg_mul', neg_mul']
      congr 1; ac_rfl

/-- Exact closed form for `[x^1] He_{2m+1}(x) = (-1)^m (2m+1)!!`. -/
theorem coeff_He_odd_1 (m : Nat) :
    coeffPoly (He (F := F) (2 * m + 1)) 1 = signF m * natCast (doubleFactOdd (m + 1)) := by
  induction m with
  | zero => simp [He, coeffPoly, signF, doubleFactOdd, natCast_one, OrdField.one_mul]
  | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, coeff_He_succ_step]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, coeff_He_even_0, ih, signF_succ]
      have hsum : (1 : F) + natCast (2 * (m + 1)) = natCast (2 * (m + 1) + 1) := by
        rw [← natCast_one, ← natCast_add]; congr 1; omega
      rw [OrdField.sub_eq_add_neg, neg_mul']
      have hfact : -(signF (F := F) m * natCast (doubleFactOdd (m + 1))) +
          -(natCast (2 * (m + 1)) * (signF m * natCast (doubleFactOdd (m + 1)))) =
          -(signF m * (natCast (2 * (m + 1) + 1) * natCast (doubleFactOdd (m + 1)))) := by
        rw [← hsum, right_distrib', OrdField.one_mul, OrdField.left_distrib, neg_add']
        congr 1; congr 1; ac_rfl
      rw [hfact, ← neg_mul', ← natCast_mul]; rfl

/-- Exact closed form for `[x^2] He_{2m}(x) = -(-1)^m m (2m-1)!!`. -/
theorem coeff_He_even_2 (m : Nat) :
    coeffPoly (He (F := F) (2 * m)) 2 =
      -(signF m) * natCast m * natCast (doubleFactOdd m) := by
  induction m with
  | zero => simp [He, coeffPoly, natCast_zero, mul_zero', zero_mul']
  | succ m ih =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, coeff_He_succ_step, coeff_He_odd_1, ih, signF_succ, doubleFactOdd,
          natCast_mul, neg_neg', OrdField.sub_eq_add_neg, neg_mul', neg_mul', mul_neg', neg_neg']
      have hm1 : (natCast (m + 1) : F) = 1 + natCast m := by
        rw [← natCast_one, ← natCast_add]; congr 1; omega
      rw [hm1, OrdField.left_distrib, right_distrib', mul_one']
      congr 1 <;> ac_rfl

/-- Exact closed form for `3 * [x^3] He_{2m+1}(x) = -(-1)^m m (2m+1)!!`. -/
theorem three_mul_coeff_He_odd_3 (m : Nat) :
    (3 : F) * coeffPoly (He (F := F) (2 * m + 1)) 3 =
      -(signF m) * natCast m * natCast (doubleFactOdd (m + 1)) := by
  induction m with
  | zero => simp [He, coeffPoly, natCast_zero, mul_zero', zero_mul']
  | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, coeff_He_succ_step]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg',
          coeff_He_even_2 (m + 1)]
      have hassoc : (3 : F) * (natCast (2 * (m + 1)) * coeffPoly (He (F := F) (2 * m + 1)) 3) =
          natCast (2 * (m + 1)) * ((3 : F) * coeffPoly (He (F := F) (2 * m + 1)) 3) := by ac_rfl
      change (3 : F) * (-(signF (m + 1)) * natCast (m + 1) * natCast (doubleFactOdd (m + 1))) +
        -((3 : F) * (natCast (2 * (m + 1)) * coeffPoly (He (F := F) (2 * m + 1)) 3)) = _
      rw [hassoc, ih, signF_succ, neg_neg']
      have hcoef : (3 : F) * natCast (m + 1) + natCast (2 * (m + 1)) * natCast m =
          natCast (m + 1) * natCast (2 * (m + 1) + 1) := by
        have h3 : (3 : F) = natCast 3 := rfl
        rw [h3, ← natCast_mul, ← natCast_mul, ← natCast_add, ← natCast_mul]
        congr 1
        have h1' : 2 * (m + 1) + 1 = 3 + 2 * m := by omega
        rw [h1', Nat.mul_add (m + 1) 3 (2 * m)]
        congr 1 <;> ac_rfl
      rw [neg_mul', neg_mul', mul_neg', neg_neg']
      have hL : (3 : F) * (signF m * natCast (m + 1) * natCast (doubleFactOdd (m + 1))) +
          natCast (2 * (m + 1)) * (signF m * natCast m * natCast (doubleFactOdd (m + 1))) =
          ((3 : F) * natCast (m + 1) + natCast (2 * (m + 1)) * natCast m) *
            (signF m * natCast (doubleFactOdd (m + 1))) := by
        rw [right_distrib']; congr 1 <;> ac_rfl
      rw [hL, hcoef]
      have hdf : natCast (F := F) (doubleFactOdd (m + 1 + 1)) =
          natCast (2 * (m + 1) + 1) * natCast (doubleFactOdd (m + 1)) := by
        rw [doubleFactOdd, natCast_mul]
      rw [hdf]; ac_rfl

/-- Exact closed form for `6 * [x^4] He_{2m}(x) = (-1)^m m (m - 1) (2m - 1)!!`. -/
theorem six_mul_coeff_He_even_4 (m : Nat) :
    (6 : F) * coeffPoly (He (F := F) (2 * m)) 4 =
      signF m * natCast (m * (m - 1)) * natCast (doubleFactOdd m) := by
  induction m with
  | zero => simp [He, coeffPoly, natCast_zero, mul_zero', zero_mul']
  | succ m ih =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, coeff_He_succ_step, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
      have h6_23 : (6 : F) = 2 * 3 := by
        change natCast (F := F) 6 = natCast 2 * natCast 3; rw [← natCast_mul]
      have hterm1 : (6 : F) * coeffPoly (He (F := F) (2 * m + 1)) 3 =
          2 * ((3 : F) * coeffPoly (He (F := F) (2 * m + 1)) 3) := by
        rw [h6_23, OrdField.mul_assoc]
      have hterm2 : (6 : F) * (natCast (2 * m + 1) * coeffPoly (He (F := F) (2 * m)) 4) =
          natCast (2 * m + 1) * ((6 : F) * coeffPoly (He (F := F) (2 * m)) 4) := by ac_rfl
      rw [hterm1, hterm2, three_mul_coeff_He_odd_3, ih, signF_succ, doubleFactOdd, natCast_mul]
      have hnat : 2 * m + m * (m - 1) = (m + 1) * m := by
        cases m with
        | zero => rfl
        | succ k =>
            simp only [Nat.add_sub_cancel]
            have : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (k + 1) k]; omega
            omega
      have hcoef : (2 : F) * natCast m + natCast (m * (m - 1)) = natCast ((m + 1) * m) := by
        have h2 : (2 : F) = natCast 2 := rfl
        rw [h2, ← natCast_mul, ← natCast_add, hnat]
      simp only [Nat.add_sub_cancel, neg_mul', mul_neg']
      have hL : -(2 * (signF (F := F) m * natCast m * (natCast (2 * m + 1) * natCast (doubleFactOdd m)))) +
          -(natCast (2 * m + 1) * (signF m * natCast (m * (m - 1)) * natCast (doubleFactOdd m))) =
          -((2 * natCast m + natCast (m * (m - 1))) *
            (signF m * (natCast (2 * m + 1) * natCast (doubleFactOdd m)))) := by
        rw [right_distrib', neg_add']; congr 1; congr 1; ac_rfl; congr 1; ac_rfl
      rw [hL, hcoef]; congr 1; ac_rfl

/-- Exact closed form for `30 * [x^5] He_{2m+1}(x) = (-1)^m m (m - 1) (2m+1)!!`. -/
theorem thirty_mul_coeff_He_odd_5 (m : Nat) :
    (30 : F) * coeffPoly (He (F := F) (2 * m + 1)) 5 =
      signF m * natCast (m * (m - 1)) * natCast (doubleFactOdd (m + 1)) := by
  induction m with
  | zero => simp [He, coeffPoly, natCast_zero, mul_zero', zero_mul']
  | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, coeff_He_succ_step]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
      have h30_56 : (30 : F) = 5 * 6 := by
        change natCast (F := F) 30 = natCast 5 * natCast 6; rw [← natCast_mul]
      have hterm1 : (30 : F) * coeffPoly (He (F := F) (2 * (m + 1))) 4 =
          5 * ((6 : F) * coeffPoly (He (F := F) (2 * (m + 1))) 4) := by
        rw [h30_56, OrdField.mul_assoc]
      have hterm2 : (30 : F) * (natCast (2 * (m + 1)) * coeffPoly (He (F := F) (2 * m + 1)) 5) =
          natCast (2 * (m + 1)) * ((30 : F) * coeffPoly (He (F := F) (2 * m + 1)) 5) := by ac_rfl
      change (30 : F) * coeffPoly (He (2 * (m + 1))) 4 +
        -((30 : F) * (natCast (2 * (m + 1)) * coeffPoly (He (2 * m + 1)) 5)) = _
      rw [hterm1, hterm2, six_mul_coeff_He_even_4 (m + 1), ih, signF_succ]
      have hnat : 5 * ((m + 1) * m) + 2 * (m + 1) * (m * (m - 1)) =
          (m + 1) * m * (2 * (m + 1) + 1) := by
        cases m with
        | zero => rfl
        | succ k =>
            simp only [Nat.add_sub_cancel]
            calc 5 * ((k + 1 + 1) * (k + 1)) + 2 * (k + 1 + 1) * ((k + 1) * k)
                = ((k + 1 + 1) * (k + 1)) * (5 + 2 * k) := by
                    rw [Nat.mul_add ((k + 1 + 1) * (k + 1)) 5 (2 * k)]; congr 1 <;> ac_rfl
              _ = (k + 1 + 1) * (k + 1) * (2 * (k + 1 + 1) + 1) := by
                    rw [show 5 + 2 * k = 2 * (k + 1 + 1) + 1 by omega]
      have hcoef : (5 : F) * natCast ((m + 1) * m) + natCast (2 * (m + 1)) * natCast (m * (m - 1)) =
          natCast ((m + 1) * m) * natCast (2 * (m + 1) + 1) := by
        have h5 : (5 : F) = natCast 5 := rfl
        rw [h5, ← natCast_mul, ← natCast_mul, ← natCast_add, ← natCast_mul, hnat]
      simp only [Nat.add_sub_cancel, neg_mul', mul_neg']
      have hL : -(5 * (signF (F := F) m * natCast ((m + 1) * m) * natCast (doubleFactOdd (m + 1)))) +
          -(natCast (2 * (m + 1)) * (signF m * natCast (m * (m - 1)) * natCast (doubleFactOdd (m + 1)))) =
          -((5 * natCast ((m + 1) * m) + natCast (2 * (m + 1)) * natCast (m * (m - 1))) *
            (signF m * natCast (doubleFactOdd (m + 1)))) := by
        rw [right_distrib', neg_add']; congr 1; congr 1; ac_rfl; congr 1; ac_rfl
      rw [hL, hcoef]
      have hdf : natCast (F := F) (doubleFactOdd (m + 1 + 1)) =
          natCast (2 * (m + 1) + 1) * natCast (doubleFactOdd (m + 1)) := by
        rw [doubleFactOdd, natCast_mul]
      rw [hdf]; congr 1; ac_rfl

/-- Exact closed form for `90 * [x^6] He_{2m}(x) = -(-1)^m m (m - 1) (m - 2) (2m - 1)!!`. -/
theorem ninety_mul_coeff_He_even_6 (m : Nat) :
    (90 : F) * coeffPoly (He (F := F) (2 * m)) 6 =
      -(signF m) * natCast (m * (m - 1) * (m - 2)) * natCast (doubleFactOdd m) := by
  induction m with
  | zero => simp [He, coeffPoly, natCast_zero, mul_zero', zero_mul']
  | succ m ih =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, coeff_He_succ_step, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
      have h90_330 : (90 : F) = 3 * 30 := by
        change natCast (F := F) 90 = natCast 3 * natCast 30; rw [← natCast_mul]
      have hterm1 : (90 : F) * coeffPoly (He (F := F) (2 * m + 1)) 5 =
          3 * ((30 : F) * coeffPoly (He (F := F) (2 * m + 1)) 5) := by
        rw [h90_330, OrdField.mul_assoc]
      have hterm2 : (90 : F) * (natCast (2 * m + 1) * coeffPoly (He (F := F) (2 * m)) 6) =
          natCast (2 * m + 1) * ((90 : F) * coeffPoly (He (F := F) (2 * m)) 6) := by ac_rfl
      rw [hterm1, hterm2, thirty_mul_coeff_He_odd_5, ih, signF_succ, doubleFactOdd,
          natCast_mul, neg_neg']
      have hnat : 3 * (m * (m - 1)) + m * (m - 1) * (m - 2) = (m + 1) * m * (m - 1) := by
        cases m with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => rfl
            | succ j =>
                simp only [Nat.add_sub_cancel]
                have h2j : j + 1 + 1 - 2 = j := by omega
                rw [h2j]
                calc 3 * ((j + 1 + 1) * (j + 1)) + (j + 1 + 1) * (j + 1) * j
                    = (3 + j) * ((j + 1 + 1) * (j + 1)) := by
                        rw [Nat.add_mul 3 j ((j + 1 + 1) * (j + 1))]; congr 1; ac_rfl
                  _ = (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1) := by
                        rw [show 3 + j = j + 1 + 1 + 1 by omega]; ac_rfl
      have hcoef : (3 : F) * natCast (m * (m - 1)) + natCast (m * (m - 1) * (m - 2)) =
          natCast ((m + 1) * m * (m - 1)) := by
        have h3 : (3 : F) = natCast 3 := rfl
        rw [h3, ← natCast_mul, ← natCast_add, hnat]
      have hm1 : m + 1 - 1 = m := by omega
      have hm2 : m + 1 - 2 = m - 1 := by omega
      rw [hm1, hm2, neg_mul', neg_mul', mul_neg', neg_neg', ← natCast_mul, natCast_mul (2 * m + 1)]
      have hL : (3 : F) * (signF m * natCast (m * (m - 1)) * (natCast (2 * m + 1) * natCast (doubleFactOdd m))) +
          natCast (2 * m + 1) * (signF m * natCast (m * (m - 1) * (m - 2)) * natCast (doubleFactOdd m)) =
          ((3 : F) * natCast (m * (m - 1)) + natCast (m * (m - 1) * (m - 2))) *
            (signF m * (natCast (2 * m + 1) * natCast (doubleFactOdd m))) := by
        rw [right_distrib']; congr 1 <;> ac_rfl
      rw [hL, hcoef]; ac_rfl

/-- Characteristic polynomial at standardized Gaussian equilibrium of ANY closure whose
    margin `D(U) = D(ρ, v, θ)` depends only on `(ρ, v, θ)`:
    `P_rvt(n; x) = He_n(x)² + (n - 1) n! - n · n! x²`. -/
def P_rvt (n : Nat) : Poly F :=
  polyAdd (polyMul (He n) (He n))
    [natCast ((n - 1) * factNat n), 0, -(natCast (n * factNat n))]

/-- Even-degree compression: `Q_rvt n` satisfies `evalPoly (Q_rvt n) (x²) = evalPoly (P_rvt n) x`. -/
def evenCompress : Poly F → Poly F
  | [] => []
  | [c] => [c]
  | c :: _ :: cs => c :: evenCompress cs

/-- Reduced degree-`n` polynomial `Q_rvt n` in `μ = λ²`. -/
def Q_rvt (n : Nat) : Poly F := evenCompress (P_rvt n)

theorem coeffPoly_evenCompress (p : Poly F) (k : Nat) :
    coeffPoly (evenCompress p) k = coeffPoly p (2 * k) := by
  induction k generalizing p with
  | zero =>
      cases p with
      | nil => rfl
      | cons c cs =>
          cases cs with
          | nil => rfl
          | cons d ds => rfl
  | succ k ih =>
      cases p with
      | nil => rfl
      | cons c cs =>
          cases cs with
          | nil => rfl
          | cons d ds =>
              simp only [evenCompress, coeffPoly]
              rw [ih ds]
              have h2k : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
              rw [h2k]; rfl

theorem evalPoly_evenCompress {p : Poly F}
    (hodd : ∀ k : Nat, coeffPoly p (2 * k + 1) = 0) (x : F) :
    evalPoly (evenCompress p) (x * x) = evalPoly p x := by
  match p with
  | [] => rfl
  | [c] => simp [evenCompress, evalPoly, mul_zero']
  | c :: d :: ds =>
      have hd0 : d = 0 := hodd 0
      have hds : ∀ k : Nat, coeffPoly ds (2 * k + 1) = 0 := fun k => hodd (k + 1)
      simp only [evenCompress, evalPoly, hd0, OrdField.zero_add]
      rw [evalPoly_evenCompress hds x, OrdField.mul_assoc]

theorem coeffPoly_mul_0 (p q : Poly F) :
    coeffPoly (polyMul p q) 0 = coeffPoly p 0 * coeffPoly q 0 := by
  cases p with
  | nil => simp [polyMul, coeffPoly, zero_mul']
  | cons a as =>
      cases q with
      | nil => simp [polyMul, polyAdd, polyScale, coeffPoly, mul_zero']
      | cons b bs => simp [polyMul, polyAdd, polyScale, coeffPoly, add_zero']

/-- General Cauchy-product formula for `coeffPoly (polyMul p q) k`. -/
theorem coeffPoly_mul (p q : Poly F) (k : Nat) :
    coeffPoly (polyMul p q) k =
      sumFin (k + 1) (fun i => coeffPoly p i.val * coeffPoly q (k - i.val)) := by
  induction p generalizing k with
  | nil =>
      simp only [polyMul, coeffPoly]
      symm
      rw [sumFin_congr (g := fun _ => (0 : F)) (fun i => by simp [zero_mul']), sumFin_zero]
  | cons a as ih =>
      simp only [polyMul, coeffPoly_add, coeffPoly_scale]
      cases k with
      | zero =>
          simp only [coeffPoly, add_zero', sumFin, OrdField.zero_add]; rfl
      | succ k' =>
          change a * coeffPoly q (k' + 1) + coeffPoly (polyMul as q) k' = _
          rw [ih k']
          have hsplit : ∀ (m : Nat) (f : Fin (m + 1) → F),
              sumFin (m + 1) f = f ⟨0, by omega⟩ + sumFin m (fun j => f ⟨j.val + 1, by omega⟩) := by
            intro m f
            induction m with
            | zero => simp [sumFin, OrdField.zero_add, add_zero']
            | succ m' ihm =>
                rw [sumFin, ihm (fun i => f i.castSucc), OrdField.add_assoc]
                congr 1
          rw [hsplit (k' + 1)]
          simp only [coeffPoly, Nat.sub_zero]
          congr 1
          apply sumFin_congr
          intro j
          have hsub : k' + 1 - (j.val + 1) = k' - j.val := by omega
          rw [hsub]

/-- All odd coefficients of `P_rvt n` vanish for every `n`. -/
theorem coeff_P_rvt_odd_zero (n k : Nat) :
    coeffPoly (P_rvt (F := F) n) (2 * k + 1) = 0 := by
  unfold P_rvt
  rw [coeffPoly_add, coeffPoly_mul]
  have htail : coeffPoly ([natCast ((n - 1) * factNat n), (0 : F), -(natCast (n * factNat n))]) (2 * k + 1) = 0 := by
    cases k with
    | zero => rfl
    | succ k' => rfl
  rw [htail, add_zero']
  rw [sumFin_congr (g := fun _ => (0 : F)) (fun i => by
    by_cases hi : i.val % 2 = n % 2
    · have hother : n % 2 ≠ (2 * k + 1 - i.val) % 2 := by omega
      rw [coeff_He_parity_zero n (2 * k + 1 - i.val) hother, mul_zero']
    · rw [coeff_He_parity_zero n i.val (Ne.symm hi), zero_mul']), sumFin_zero]

/-- Exact relation `evalPoly (Q_rvt n) (x * x) = evalPoly (P_rvt n) x` for ALL `n` and `x`. -/
theorem eval_Q_rvt_sq (n : Nat) (x : F) :
    evalPoly (Q_rvt n) (x * x) = evalPoly (P_rvt n) x :=
  evalPoly_evenCompress (coeff_P_rvt_odd_zero n) x

/-- **Theorem 3a (Odd `n ≥ 3` Case)**:
    For every odd `n ≥ 3`, `Q_rvt n` has strictly positive constant term `(n - 1) n! > 0`,
    so `Q_rvt n` CANNOT factor into `n` nonnegative roots `μᵢ ≥ 0`. -/
theorem theorem3a_rvt_odd_n_not_hyperbolic {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    0 < evalPoly (Q_rvt (F := F) n) 0 ∧
    ∀ (mu : Fin n → F), (∀ i, 0 ≤ mu i) →
      ¬ (∀ x : F, evalPoly (Q_rvt n) x = prodFin n (fun i => x - mu i)) := by
  have hQ0 : evalPoly (Q_rvt (F := F) n) 0 = natCast ((n - 1) * factNat n) := by
    have h1 := eval_Q_rvt_sq (F := F) n 0
    rw [mul_zero'] at h1
    rw [h1]
    unfold P_rvt
    rw [evalPoly_add, evalPoly_mul]
    have hHe0 : evalPoly (He (F := F) n) 0 = 0 := by
      have hc0 := coeff_He_parity_zero (F := F) n 0 (by omega)
      cases h : He (F := F) n with
      | nil => rfl
      | cons c cs =>
          rw [h] at hc0
          simp only [evalPoly, coeffPoly] at hc0 ⊢
          rw [hc0, zero_mul', add_zero']
    rw [hHe0, mul_zero', OrdField.zero_add]
    simp only [evalPoly, mul_zero', zero_mul', add_zero']
  have hpos : (0 : F) < evalPoly (Q_rvt n) 0 := by
    rw [hQ0]
    exact natCast_pos (Nat.mul_pos (by omega) (factNat_pos n))
  refine ⟨hpos, fun mu hmu => ?_⟩
  exact odd_deg_pos_const_no_nonneg_factorization hodd (evalPoly (Q_rvt n)) hpos mu hmu

-- ============================================================================
-- Theorem 3b: Even n = 2m ≥ 4 Case via Exact Low-Degree Coefficients + 3 e₁ e₃ ≤ 2 e₂²
-- ============================================================================

/-- Exact constant/linear/quadratic/cubic coefficients of `Q_rvt (2m)`. -/
theorem Q_rvt_even_coeffs (m : Nat) :
    let q := Q_rvt (F := F) (2 * m)
    let A : F := natCast (doubleFactOdd m)
    let F2m : F := natCast (factNat (2 * m))
    coeffPoly q 0 = A * A + natCast (2 * m - 1) * F2m ∧
    coeffPoly q 1 = -(natCast (2 * m) * (A * A + F2m)) ∧
    (3 : F) * coeffPoly q 2 = natCast (m * (4 * m - 1)) * (A * A) ∧
    (45 : F) * coeffPoly q 3 = -(natCast (2 * m * (m - 1) * (8 * m - 1)) * (A * A)) := by
  intro q A F2m
  have hA0 := coeff_He_even_0 (F := F) m
  have hA1 : coeffPoly (He (F := F) (2 * m)) 1 = 0 := coeff_He_parity_zero (2 * m) 1 (by omega)
  have hA2 := coeff_He_even_2 (F := F) m
  have hA3 : coeffPoly (He (F := F) (2 * m)) 3 = 0 := coeff_He_parity_zero (2 * m) 3 (by omega)
  have hA4 := six_mul_coeff_He_even_4 (F := F) m
  have hA5 : coeffPoly (He (F := F) (2 * m)) 5 = 0 := coeff_He_parity_zero (2 * m) 5 (by omega)
  have hA6 := ninety_mul_coeff_He_even_6 (F := F) m
  have hsq : signF (F := F) m * signF m = 1 := signF_sq m
  have hq0 : coeffPoly q 0 = A * A + natCast (2 * m - 1) * F2m := by
    unfold q Q_rvt; rw [coeffPoly_evenCompress]
    unfold P_rvt; rw [coeffPoly_add, coeffPoly_mul_0, hA0]
    simp only [coeffPoly, natCast_mul]
    congr 1
    calc signF m * A * (signF m * A) = (signF m * signF m) * (A * A) := by ac_rfl
      _ = A * A := by rw [hsq, OrdField.one_mul]
  have hq1 : coeffPoly q 1 = -(natCast (2 * m) * (A * A + F2m)) := by
    unfold q Q_rvt; rw [coeffPoly_evenCompress]
    unfold P_rvt; rw [coeffPoly_add, coeffPoly_mul]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, coeffPoly, hA0, hA1, hA2, mul_zero',
      OrdField.zero_add, add_zero', natCast_mul]
    have h2m : (natCast (2 * m) : F) = 2 * natCast m := by
      have h2 : (2 : F) = natCast 2 := rfl
      rw [h2, ← natCast_mul]
    have hsum : signF m * A * (-(signF m) * natCast m * A) +
        -(signF m) * natCast m * A * (signF m * A) = -(natCast (2 * m) * (A * A)) := by
      have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
      rw [h2m, h2]; simp only [neg_mul', mul_neg', right_distrib', OrdField.one_mul, neg_add']
      have ht : signF m * A * (signF m * natCast m * A) = natCast m * (A * A) := by
        calc signF m * A * (signF m * natCast m * A)
            = (signF m * signF m) * (natCast m * (A * A)) := by ac_rfl
          _ = natCast m * (A * A) := by rw [hsq, OrdField.one_mul]
      have ht' : signF m * natCast m * A * (signF m * A) = natCast m * (A * A) := by
        calc signF m * natCast m * A * (signF m * A)
            = (signF m * signF m) * (natCast m * (A * A)) := by ac_rfl
          _ = natCast m * (A * A) := by rw [hsq, OrdField.one_mul]
      rw [ht, ht']
    rw [hsum, h2m, OrdField.left_distrib, neg_add']; unfold F2m; rw [← h2m, natCast_mul]
  have hq2 : (3 : F) * coeffPoly q 2 = natCast (m * (4 * m - 1)) * (A * A) := by
    unfold q Q_rvt; rw [coeffPoly_evenCompress]
    unfold P_rvt; rw [coeffPoly_add, coeffPoly_mul]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, coeffPoly, hA1, hA3, mul_zero', OrdField.zero_add, add_zero']
    have h6 : (6 : F) = 3 + 3 := by change natCast (F := F) (3 + 3) = natCast 3 + natCast 3; exact natCast_add 3 3
    have hcomb : (3 : F) * (coeffPoly (He (2 * m)) 0 * coeffPoly (He (2 * m)) 4 +
        coeffPoly (He (2 * m)) 2 * coeffPoly (He (2 * m)) 2 +
        coeffPoly (He (2 * m)) 4 * coeffPoly (He (2 * m)) 0) =
        coeffPoly (He (2 * m)) 0 * ((6 : F) * coeffPoly (He (2 * m)) 4) +
        (3 : F) * (coeffPoly (He (2 * m)) 2 * coeffPoly (He (2 * m)) 2) := by
      rw [h6]; simp only [OrdField.left_distrib, right_distrib']
      have m1 : coeffPoly (He (F := F) (2 * m)) 4 * coeffPoly (He (2 * m)) 0 =
          coeffPoly (He (2 * m)) 0 * coeffPoly (He (2 * m)) 4 := OrdField.mul_comm _ _
      rw [m1]; ac_rfl
    rw [hcomb, hA0, hA4, hA2]
    have ht1 : signF m * A * (signF m * natCast (m * (m - 1)) * A) = natCast (m * (m - 1)) * (A * A) := by
      calc signF m * A * (signF m * natCast (m * (m - 1)) * A)
          = (signF m * signF m) * (natCast (m * (m - 1)) * (A * A)) := by ac_rfl
        _ = natCast (m * (m - 1)) * (A * A) := by rw [hsq, OrdField.one_mul]
    have ht2 : (3 : F) * (-(signF m) * natCast m * A * (-(signF m) * natCast m * A)) =
        (3 : F) * (natCast m * natCast m) * (A * A) := by
      simp only [neg_mul', mul_neg', neg_neg']
      calc (3 : F) * (signF m * natCast m * A * (signF m * natCast m * A))
          = (signF m * signF m) * ((3 : F) * (natCast m * natCast m) * (A * A)) := by ac_rfl
        _ = (3 : F) * (natCast m * natCast m) * (A * A) := by rw [hsq, OrdField.one_mul]
    rw [ht1, ht2, ← right_distrib']
    congr 1
    have h3 : (3 : F) = natCast 3 := rfl
    rw [h3, ← natCast_mul, ← natCast_mul, ← natCast_add]
    congr 1
    cases m with
    | zero => rfl
    | succ k =>
        simp only [Nat.add_sub_cancel]
        calc (k + 1) * k + 3 * ((k + 1) * (k + 1))
            = (k + 1) * (k + 3 * (k + 1)) := by rw [Nat.mul_add (k + 1) k (3 * (k + 1))]; congr 1; ac_rfl
          _ = (k + 1) * (4 * (k + 1) - 1) := by rw [show k + 3 * (k + 1) = 4 * (k + 1) - 1 by omega]
  have hq3 : (45 : F) * coeffPoly q 3 = -(natCast (2 * m * (m - 1) * (8 * m - 1)) * (A * A)) := by
    unfold q Q_rvt; rw [coeffPoly_evenCompress]
    unfold P_rvt; rw [coeffPoly_add, coeffPoly_mul]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, coeffPoly, hA1, hA3, hA5, mul_zero', OrdField.zero_add, add_zero']
    have h90 : (90 : F) = 45 + 45 := by change natCast (F := F) (45 + 45) = natCast 45 + natCast 45; exact natCast_add 45 45
    have h90_15 : (15 : F) * 6 = 45 + 45 := by
      have h1 : (15 : F) * 6 = natCast (15 * 6) := by
        change natCast (F := F) 15 * natCast 6 = natCast (15 * 6); rw [← natCast_mul]
      rw [h1]; exact h90
    have hcomb : (45 : F) * (coeffPoly (He (2 * m)) 0 * coeffPoly (He (2 * m)) 6 +
        coeffPoly (He (2 * m)) 2 * coeffPoly (He (2 * m)) 4 +
        coeffPoly (He (2 * m)) 4 * coeffPoly (He (2 * m)) 2 +
        coeffPoly (He (2 * m)) 6 * coeffPoly (He (2 * m)) 0) =
        coeffPoly (He (2 * m)) 0 * ((90 : F) * coeffPoly (He (2 * m)) 6) +
        (15 : F) * coeffPoly (He (2 * m)) 2 * ((6 : F) * coeffPoly (He (2 * m)) 4) := by
      have m1 : coeffPoly (He (F := F) (2 * m)) 6 * coeffPoly (He (2 * m)) 0 =
          coeffPoly (He (2 * m)) 0 * coeffPoly (He (2 * m)) 6 := OrdField.mul_comm _ _
      have m2 : coeffPoly (He (F := F) (2 * m)) 4 * coeffPoly (He (2 * m)) 2 =
          coeffPoly (He (2 * m)) 2 * coeffPoly (He (2 * m)) 4 := OrdField.mul_comm _ _
      rw [m1, m2, h90]
      have h15 : (15 : F) * coeffPoly (He (2 * m)) 2 * ((6 : F) * coeffPoly (He (2 * m)) 4) =
          ((15 : F) * 6) * (coeffPoly (He (2 * m)) 2 * coeffPoly (He (2 * m)) 4) := by ac_rfl
      rw [h15, h90_15]; simp only [OrdField.left_distrib, right_distrib']; ac_rfl
    rw [hcomb, hA0, hA6, hA2, hA4]
    have ht1 : signF m * A * (-(signF m) * natCast (m * (m - 1) * (m - 2)) * A) =
        -(natCast (m * (m - 1) * (m - 2)) * (A * A)) := by
      simp only [neg_mul', mul_neg']
      congr 1
      calc signF m * A * (signF m * natCast (m * (m - 1) * (m - 2)) * A)
          = (signF m * signF m) * (natCast (m * (m - 1) * (m - 2)) * (A * A)) := by ac_rfl
        _ = natCast (m * (m - 1) * (m - 2)) * (A * A) := by rw [hsq, OrdField.one_mul]
    have ht2 : (15 : F) * (-(signF m) * natCast m * A) * (signF m * natCast (m * (m - 1)) * A) =
        -((15 : F) * natCast m * natCast (m * (m - 1)) * (A * A)) := by
      simp only [neg_mul', mul_neg']
      congr 1
      calc (15 : F) * (signF m * natCast m * A) * (signF m * natCast (m * (m - 1)) * A)
          = (signF m * signF m) * ((15 : F) * natCast m * natCast (m * (m - 1)) * (A * A)) := by ac_rfl
        _ = (15 : F) * natCast m * natCast (m * (m - 1)) * (A * A) := by rw [hsq, OrdField.one_mul]
    rw [ht1, ht2, ← neg_add', ← right_distrib']
    congr 1; congr 1
    have h15 : (15 : F) = natCast 15 := rfl
    rw [h15, ← natCast_mul, ← natCast_mul, ← natCast_add]
    congr 1
    have hnat3 : ∀ t : Nat, t * (t - 1) * (t - 2) + 15 * t * (t * (t - 1)) =
        2 * t * (t - 1) * (8 * t - 1) := by
      intro t
      cases t with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => rfl
          | succ j =>
              have h1' : j + 1 + 1 - 1 = j + 1 := by omega
              have h2' : j + 1 + 1 - 2 = j := by omega
              rw [h1', h2']
              calc (j + 1 + 1) * (j + 1) * j + 15 * (j + 1 + 1) * ((j + 1 + 1) * (j + 1))
                  = (j + 1 + 1) * (j + 1) * (j + 15 * (j + 1 + 1)) := by
                      rw [Nat.mul_add ((j + 1 + 1) * (j + 1)) j (15 * (j + 1 + 1))]; congr 1; ac_rfl
                _ = (j + 1 + 1) * (j + 1) * (2 * (8 * (j + 1 + 1) - 1)) := by
                      rw [show j + 15 * (j + 1 + 1) = 2 * (8 * (j + 1 + 1) - 1) by omega]
                _ = 2 * (j + 1 + 1) * (j + 1) * (8 * (j + 1 + 1) - 1) := by ac_rfl
    exact hnat3 m
  exact ⟨hq0, hq1, hq2, hq3⟩

/-- Key ratio lower bound `8 * ((2m-1)!!)^2 ≤ 3 * (2m)!` for all `m ≥ 2` (i.e. `R_m ≥ 8/3`). -/
theorem R_m_ge_eight_thirds : ∀ m : Nat, 2 ≤ m →
    8 * (doubleFactOdd m * doubleFactOdd m) ≤ 3 * factNat (2 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm2 : m = 1
      · subst hm2; decide
      · have hm_ge2 : 2 ≤ m := by omega
        have hprev := ih hm_ge2
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, factNat, factNat, doubleFactOdd]
        have hstep1 : (2 * m + 1) * (8 * (doubleFactOdd m * doubleFactOdd m)) ≤
            (2 * m + 1) * (3 * factNat (2 * m)) := Nat.mul_le_mul_left _ hprev
        have hstep2 : (2 * m + 1) * ((2 * m + 1) * (8 * (doubleFactOdd m * doubleFactOdd m))) ≤
            (2 * m + 2) * ((2 * m + 1) * (3 * factNat (2 * m))) :=
          Nat.le_trans (Nat.mul_le_mul_left _ hstep1)
            (Nat.mul_le_mul_right _ (by omega : 2 * m + 1 ≤ 2 * m + 2))
        have hL : 8 * ((2 * m + 1) * doubleFactOdd m * ((2 * m + 1) * doubleFactOdd m)) =
            (2 * m + 1) * ((2 * m + 1) * (8 * (doubleFactOdd m * doubleFactOdd m))) := by ac_rfl
        have hR : 3 * ((2 * m + 1 + 1) * ((2 * m + 1) * factNat (2 * m))) =
            (2 * m + 2) * ((2 * m + 1) * (3 * factNat (2 * m))) := by
          rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]; ac_rfl
        rw [hL, hR]; exact hstep2

/-- **Key Algebraic Violation**: For EVERY `m ≥ 2`, `2 * q₂² < 3 * q₁ * q₃`! -/
theorem rvt_even_q2_sq_lt_three_halves_q1_q3 {m : Nat} (hm : 2 ≤ m) :
    let q := Q_rvt (F := F) (2 * m)
    (2 : F) * (coeffPoly q 2 * coeffPoly q 2) <
      (3 : F) * (coeffPoly q 1 * coeffPoly q 3) := by
  intro q
  rcases Q_rvt_even_coeffs (F := F) m with ⟨_, hq1, hq2, hq3⟩
  let A : F := natCast (doubleFactOdd m)
  let F2m : F := natCast (factNat (2 * m))
  have hApos : 0 < A := natCast_pos (doubleFactOdd_pos m)
  have hA2pos : 0 < A * A := OrdField.mul_pos hApos hApos
  have hA4pos : 0 < (A * A) * (A * A) := OrdField.mul_pos hA2pos hA2pos
  have hnat_ineq : 90 * (m * (4 * m - 1)) * (m * (4 * m - 1)) <
      396 * (m * (m * (m - 1) * (8 * m - 1))) := by
    have hk_ex : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rcases hk_ex with ⟨k, rfl⟩
    have hcore : 90 * ((4 * (k + 2) - 1) * (4 * (k + 2) - 1)) <
        396 * ((k + 2 - 1) * (8 * (k + 2) - 1)) := by
      have h1 : 4 * (k + 2) - 1 = 4 * k + 7 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      have h3 : 8 * (k + 2) - 1 = 8 * k + 15 := by omega
      rw [h1, h2, h3]
      have hL : 90 * ((4 * k + 7) * (4 * k + 7)) = 1440 * (k * k) + 5040 * k + 4410 := by
        have hsq : (4 * k + 7) * (4 * k + 7) = 16 * (k * k) + 56 * k + 49 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have b1 : 4 * k * (4 * k) = 16 * (k * k) := by
            calc 4 * k * (4 * k) = (4 * 4) * (k * k) := by ac_rfl
              _ = 16 * (k * k) := rfl
          have b2 : 4 * k * 7 = 28 * k := by
            calc 4 * k * 7 = (4 * 7) * k := by ac_rfl
              _ = 28 * k := rfl
          have b3 : 7 * (4 * k) = 28 * k := by
            calc 7 * (4 * k) = (7 * 4) * k := by ac_rfl
              _ = 28 * k := rfl
          rw [b1, b2, b3]; omega
        rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
      have hR : 396 * ((k + 1) * (8 * k + 15)) = 3168 * (k * k) + 9108 * k + 5940 := by
        have hpr : (k + 1) * (8 * k + 15) = 8 * (k * k) + 23 * k + 15 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          have b1 : k * (8 * k) = 8 * (k * k) := by ac_rfl
          have b2 : k * 15 = 15 * k := Nat.mul_comm _ _
          rw [b1, b2]; omega
        rw [hpr, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
      rw [hL, hR]; omega
    have hmul := Nat.mul_lt_mul_of_pos_left hcore (Nat.mul_pos (by omega : 0 < k + 2) (by omega : 0 < k + 2))
    have hL : 90 * ((k + 2) * (4 * (k + 2) - 1)) * ((k + 2) * (4 * (k + 2) - 1)) =
        (k + 2) * (k + 2) * (90 * ((4 * (k + 2) - 1) * (4 * (k + 2) - 1))) := by ac_rfl
    have hR : 396 * ((k + 2) * ((k + 2) * (k + 2 - 1) * (8 * (k + 2) - 1))) =
        (k + 2) * (k + 2) * (396 * ((k + 2 - 1) * (8 * (k + 2) - 1))) := by ac_rfl
    rw [hL, hR]; exact hmul
  have h11 : (11 : F) * (A * A) ≤ (3 : F) * (A * A + F2m) := by
    have h83 := R_m_ge_eight_thirds m hm
    have h83F : (8 : F) * (A * A) ≤ (3 : F) * F2m := by
      have hL : (8 : F) * (A * A) = natCast (8 * (doubleFactOdd m * doubleFactOdd m)) := by
        have h8 : (8 : F) = natCast 8 := rfl
        unfold A; rw [h8, ← natCast_mul, ← natCast_mul]
      have hR : (3 : F) * F2m = natCast (3 * factNat (2 * m)) := by
        have h3 : (3 : F) = natCast 3 := rfl
        unfold F2m; rw [h3, ← natCast_mul]
      rw [hL, hR]
      have hd_ex : ∃ d, 3 * factNat (2 * m) = 8 * (doubleFactOdd m * doubleFactOdd m) + d :=
        ⟨3 * factNat (2 * m) - 8 * (doubleFactOdd m * doubleFactOdd m), by omega⟩
      rcases hd_ex with ⟨d, hd⟩
      rw [hd, natCast_add]
      have hd0 : (0 : F) ≤ natCast d := by
        cases d with
        | zero => rw [natCast_zero]; exact le_refl' 0
        | succ d' => exact le_of_lt' (pos_of_natCast_succ d')
      have hadd := add_le_add' (le_refl' (natCast (8 * (doubleFactOdd m * doubleFactOdd m)) : F)) hd0
      rw [add_zero'] at hadd; exact hadd
    have h11_38 : (11 : F) = 3 + 8 := by change natCast (F := F) (3 + 8) = natCast 3 + natCast 8; exact natCast_add 3 8
    rw [h11_38, right_distrib', OrdField.left_distrib]
    exact add_le_add' (le_refl' ((3 : F) * (A * A))) h83F
  have h405_pos : (0 : F) < 405 := pos_of_natCast_succ 404
  have hLHS : (405 : F) * ((2 : F) * (coeffPoly q 2 * coeffPoly q 2)) =
      natCast (90 * (m * (4 * m - 1)) * (m * (4 * m - 1))) * ((A * A) * (A * A)) := by
    have h405_2 : (405 : F) * 2 = 90 * (3 * 3) := by
      change natCast (F := F) 405 * natCast 2 = natCast 90 * (natCast 3 * natCast 3)
      rw [← natCast_mul, ← natCast_mul, ← natCast_mul]
    have hL : (405 : F) * ((2 : F) * (coeffPoly q 2 * coeffPoly q 2)) =
        (90 : F) * (((3 : F) * coeffPoly q 2) * ((3 : F) * coeffPoly q 2)) := by
      calc (405 : F) * ((2 : F) * (coeffPoly q 2 * coeffPoly q 2))
          = ((405 : F) * 2) * (coeffPoly q 2 * coeffPoly q 2) := by ac_rfl
        _ = (90 * (3 * 3)) * (coeffPoly q 2 * coeffPoly q 2) := by rw [h405_2]
        _ = (90 : F) * (((3 : F) * coeffPoly q 2) * ((3 : F) * coeffPoly q 2)) := by ac_rfl
    rw [hL, hq2]
    have h90 : (90 : F) = natCast 90 := rfl
    unfold A; simp only [h90, natCast_mul]; ac_rfl
  have hRHS : (405 : F) * ((3 : F) * (coeffPoly q 1 * coeffPoly q 3)) =
      (36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * ((3 : F) * (A * A + F2m)) * (A * A) := by
    have h405_3 : (405 : F) * 3 = 9 * 3 * 45 := by
      change natCast (F := F) 405 * natCast 3 = natCast 9 * natCast 3 * natCast 45
      rw [← natCast_mul, ← natCast_mul, ← natCast_mul]
    have hL : (405 : F) * ((3 : F) * (coeffPoly q 1 * coeffPoly q 3)) =
        (9 : F) * (3 : F) * (coeffPoly q 1 * ((45 : F) * coeffPoly q 3)) := by
      calc (405 : F) * ((3 : F) * (coeffPoly q 1 * coeffPoly q 3))
          = ((405 : F) * 3) * (coeffPoly q 1 * coeffPoly q 3) := by ac_rfl
        _ = (9 * 3 * 45) * (coeffPoly q 1 * coeffPoly q 3) := by rw [h405_3]
        _ = (9 : F) * (3 : F) * (coeffPoly q 1 * ((45 : F) * coeffPoly q 3)) := by ac_rfl
    rw [hL, hq1, hq3, neg_mul_neg']
    have h36 : (36 : F) = 9 * 2 * 2 := by
      change natCast (F := F) 36 = natCast 9 * natCast 2 * natCast 2
      rw [← natCast_mul, ← natCast_mul]
    have h2m : natCast (F := F) (2 * m) = 2 * natCast m := by
      rw [natCast_mul]; rfl
    have h2m2 : natCast (F := F) (2 * m * (m - 1) * (8 * m - 1)) =
        2 * natCast (m * (m - 1) * (8 * m - 1)) := by
      have : 2 * m * (m - 1) * (8 * m - 1) = 2 * (m * (m - 1) * (8 * m - 1)) := by ac_rfl
      rw [this, natCast_mul]; rfl
    unfold A F2m; simp only [h2m, h2m2, h36, natCast_mul]; ac_rfl
  have hscaled : (405 : F) * ((2 : F) * (coeffPoly q 2 * coeffPoly q 2)) <
      (405 : F) * ((3 : F) * (coeffPoly q 1 * coeffPoly q 3)) := by
    rw [hLHS, hRHS]
    have hnatF : (natCast (90 * (m * (4 * m - 1)) * (m * (4 * m - 1))) : F) <
        natCast (396 * (m * (m * (m - 1) * (8 * m - 1)))) := by
      have hd_ex : ∃ d, 396 * (m * (m * (m - 1) * (8 * m - 1))) =
          90 * (m * (4 * m - 1)) * (m * (4 * m - 1)) + (d + 1) :=
        ⟨396 * (m * (m * (m - 1) * (8 * m - 1))) - 90 * (m * (4 * m - 1)) * (m * (4 * m - 1)) - 1, by omega⟩
      rcases hd_ex with ⟨d, hd⟩
      rw [hd, natCast_add]
      have h := OrdField.add_lt_add_left (pos_of_natCast_succ (F := F) d)
        (natCast (90 * (m * (4 * m - 1)) * (m * (4 * m - 1))))
      rw [add_zero'] at h; exact h
    have hstep1 : natCast (90 * (m * (4 * m - 1)) * (m * (4 * m - 1))) * ((A * A) * (A * A)) <
        natCast (396 * (m * (m * (m - 1) * (8 * m - 1)))) * ((A * A) * (A * A)) :=
      mul_lt_mul_of_pos_right' hnatF hA4pos
    have hstep2 : natCast (396 * (m * (m * (m - 1) * (8 * m - 1)))) * ((A * A) * (A * A)) ≤
        (36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * ((3 : F) * (A * A + F2m)) * (A * A) := by
      have h396 : (natCast (396 * (m * (m * (m - 1) * (8 * m - 1)))) : F) * ((A * A) * (A * A)) =
          ((36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * (A * A)) * ((11 : F) * (A * A)) := by
        have h3611 : (36 : F) * 11 = natCast 396 := by
          change natCast (F := F) 36 * natCast 11 = natCast (36 * 11); rw [← natCast_mul]
        rw [natCast_mul, ← h3611]; ac_rfl
      have hR' : (36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * ((3 : F) * (A * A + F2m)) * (A * A) =
          ((36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * (A * A)) * ((3 : F) * (A * A + F2m)) := by ac_rfl
      rw [h396, hR']
      have hfac_nonneg : (0 : F) ≤ (36 : F) * natCast (m * (m * (m - 1) * (8 * m - 1))) * (A * A) := by
        have h36p : (0 : F) ≤ 36 := le_of_lt' (pos_of_natCast_succ 35)
        have hmp : (0 : F) ≤ natCast (m * (m * (m - 1) * (8 * m - 1))) := by
          cases h : m * (m * (m - 1) * (8 * m - 1)) with
          | zero => rw [natCast_zero]; exact le_refl' 0
          | succ k => exact le_of_lt' (pos_of_natCast_succ k)
        exact mul_nonneg' (mul_nonneg' h36p hmp) (le_of_lt' hA2pos)
      rcases (OrdField.le_iff_lt_or_eq _ _).mp h11 with hlt | heq
      · rcases (OrdField.le_iff_lt_or_eq _ _).mp hfac_nonneg with hfp | hfz
        · exact le_of_lt' (mul_lt_mul_of_pos_left' hlt hfp)
        · rw [← hfz, zero_mul', zero_mul']; exact le_refl' 0
      · rw [heq]; exact le_refl' _
    exact lt_of_lt_of_le' hstep1 hstep2
  have hinv := inv_pos' h405_pos
  have hfin := mul_lt_mul_of_pos_left' hscaled hinv
  rw [← OrdField.mul_assoc (OrdField.inv 405) 405, ← OrdField.mul_assoc (OrdField.inv 405) 405,
      OrdField.mul_comm (OrdField.inv 405) 405,
      OrdField.mul_inv_cancel (ne_of_gt' h405_pos), OrdField.one_mul, OrdField.one_mul] at hfin
  exact hfin

/-- Product polynomial `polyProdRoots n mu` representing `∏_{i=0}^{n-1} (x - mu i)`. -/
def polyProdRoots : (n : Nat) → (Fin n → F) → Poly F
  | 0, _ => [1]
  | n + 1, mu =>
      polyMul (polyProdRoots n (fun i => mu i.castSucc)) [-(mu (Fin.last n)), 1]

theorem evalPoly_polyProdRoots (n : Nat) (mu : Fin n → F) (x : F) :
    evalPoly (polyProdRoots n mu) x = prodFin n (fun i => x - mu i) := by
  induction n with
  | zero =>
      simp [polyProdRoots, evalPoly, prodFin, mul_zero', add_zero']
  | succ n ih =>
      simp only [polyProdRoots, evalPoly_mul, ih, prodFin]
      congr 1
      simp only [evalPoly, mul_zero', add_zero', mul_one', OrdField.sub_eq_add_neg]
      exact OrdField.add_comm _ _

/-- Exact low-degree Vieta formulas for `polyProdRoots n mu` when every `mu i ≠ 0`
    (expressed in terms of `y i = 1 / mu i` and `c0 = ∏ (-mu i)`). -/
theorem coeff_polyProdRoots_vieta (n : Nat) (mu : Fin n → F) (hmu : ∀ i, mu i ≠ 0) :
    let y : Fin n → F := fun i => 1 / mu i
    let c0 := coeffPoly (polyProdRoots n mu) 0
    c0 ≠ 0 ∧
    coeffPoly (polyProdRoots n mu) 1 = -(c0 * elemSym 1 n y) ∧
    coeffPoly (polyProdRoots n mu) 2 = c0 * elemSym 2 n y ∧
    coeffPoly (polyProdRoots n mu) 3 = -(c0 * elemSym 3 n y) := by
  induction n with
  | zero =>
      simp only [polyProdRoots, coeffPoly, elemSym, mul_zero', neg_zero']
      exact ⟨ne_of_gt' OrdField.zero_lt_one, trivial, trivial, trivial⟩
  | succ n ih =>
      let mu' : Fin n → F := fun i => mu i.castSucc
      let a : F := mu (Fin.last n)
      have ha : a ≠ 0 := hmu (Fin.last n)
      rcases ih mu' (fun i => hmu i.castSucc) with ⟨hc0', hc1', hc2', hc3'⟩
      let P := polyProdRoots n mu'
      let c0' := coeffPoly P 0
      let y' : Fin n → F := fun i => 1 / mu' i
      let y : Fin (n + 1) → F := fun i => 1 / mu i
      have hmul_c0 : coeffPoly (polyMul P [-a, 1]) 0 = -(a * c0') := by
        rw [coeffPoly_mul_0]; simp only [coeffPoly, mul_neg']; congr 1; exact OrdField.mul_comm _ _
      have hmul_ck : ∀ k, coeffPoly (polyMul P [-a, 1]) (k + 1) =
          coeffPoly P k - a * coeffPoly P (k + 1) := by
        intro k
        rw [coeffPoly_mul]
        have hstep : sumFin (k + 1 + 1) (fun i => coeffPoly P i.val * coeffPoly [-a, 1] (k + 1 - i.val)) =
            sumFin k (fun i => coeffPoly P i.val * coeffPoly [-a, 1] (k + 1 - i.val)) +
            coeffPoly P k * coeffPoly [-a, 1] (k + 1 - k) +
            coeffPoly P (k + 1) * coeffPoly [-a, 1] (k + 1 - (k + 1)) := by
          rw [sumFin, sumFin]; rfl
        rw [hstep]
        have hpref : sumFin k (fun i => coeffPoly P i.val * coeffPoly [-a, 1] (k + 1 - i.val)) = 0 := by
          rw [sumFin_congr (g := fun _ => (0 : F)) (fun i => by
            have hge2 : ∃ j, k + 1 - i.val = j + 2 := ⟨k - 1 - i.val, by omega⟩
            rcases hge2 with ⟨j, hj⟩
            rw [hj]; simp [coeffPoly, mul_zero']), sumFin_zero]
        rw [hpref, OrdField.zero_add]
        have hk1 : k + 1 - k = 1 := by omega
        have hk0 : k + 1 - (k + 1) = 0 := by omega
        rw [hk1, hk0]; simp only [coeffPoly, mul_one', mul_neg', OrdField.sub_eq_add_neg]
        congr 1; congr 1; exact OrdField.mul_comm _ _
      have ha_inv : a * (1 / a) = 1 := by
        rw [OrdField.div_eq_mul_inv, OrdField.one_mul, OrdField.mul_inv_cancel ha]
      have hnew0_ne : coeffPoly (polyProdRoots (n + 1) mu) 0 ≠ 0 := by
        change coeffPoly (polyMul P [-a, 1]) 0 ≠ 0
        rw [hmul_c0]
        intro h0
        have h1 := congrArg (fun z => -z) h0
        rw [neg_neg', neg_zero'] at h1
        exact hc0' (by
          have h2 := congrArg (OrdField.inv a * ·) h1
          rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv a), OrdField.mul_inv_cancel ha,
              OrdField.one_mul, mul_zero'] at h2
          exact h2)
      have he1 : elemSym 1 (n + 1) y = elemSym 1 n y' + (1 / a) * 1 := by simp [elemSym, y, y', a, mu']
      have he2 : elemSym 2 (n + 1) y = elemSym 2 n y' + (1 / a) * elemSym 1 n y' := rfl
      have he3 : elemSym 3 (n + 1) y = elemSym 3 n y' + (1 / a) * elemSym 2 n y' := rfl
      refine ⟨hnew0_ne, ?_, ?_, ?_⟩
      · change coeffPoly (polyMul P [-a, 1]) 1 = -(coeffPoly (polyMul P [-a, 1]) 0 * elemSym 1 (n + 1) y)
        rw [hmul_ck 0, hmul_c0, hc1', he1, mul_one']
        simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, neg_mul', mul_neg', neg_add', neg_neg']
        have h1 : a * c0' * (1 / a) = c0' := by
          calc a * c0' * (1 / a) = c0' * (a * (1 / a)) := by ac_rfl
            _ = c0' := by rw [ha_inv, mul_one']
        rw [h1]; ac_rfl
      · change coeffPoly (polyMul P [-a, 1]) 2 = coeffPoly (polyMul P [-a, 1]) 0 * elemSym 2 (n + 1) y
        rw [hmul_ck 1, hmul_c0, hc1', hc2', he2]
        simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, neg_mul']
        have h1 : a * c0' * ((1 / a) * elemSym 1 n y') = c0' * elemSym 1 n y' := by
          calc a * c0' * ((1 / a) * elemSym 1 n y') = (c0' * elemSym 1 n y') * (a * (1 / a)) := by ac_rfl
            _ = c0' * elemSym 1 n y' := by rw [ha_inv, mul_one']
        rw [h1]; ac_rfl
      · change coeffPoly (polyMul P [-a, 1]) 3 = -(coeffPoly (polyMul P [-a, 1]) 0 * elemSym 3 (n + 1) y)
        rw [hmul_ck 2, hmul_c0, hc2', hc3', he3]
        simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, neg_mul', mul_neg', neg_add', neg_neg']
        have h1 : a * c0' * ((1 / a) * elemSym 2 n y') = c0' * elemSym 2 n y' := by
          calc a * c0' * ((1 / a) * elemSym 2 n y') = (c0' * elemSym 2 n y') * (a * (1 / a)) := by ac_rfl
            _ = c0' * elemSym 2 n y' := by rw [ha_inv, mul_one']
        rw [h1]; ac_rfl

/-- Polynomial coefficient uniqueness over any ordered field:
    if `evalPoly p x = evalPoly q x` for all `x : F`, then `coeffPoly p k = coeffPoly q k`. -/
theorem coeffPoly_eq_of_eval_eq (p q : Poly F) (h : ∀ x : F, evalPoly p x = evalPoly q x) :
    ∀ k : Nat, coeffPoly p k = coeffPoly q k := by
  have habs_add : ∀ a b : F, absF (a + b) ≤ absF a + absF b := by
    intro a b
    have h1 : a + b ≤ absF a + absF b := add_le_add' (le_absF a) (le_absF b)
    have h2 : -(a + b) ≤ absF a + absF b := by
      rw [neg_add']
      have ha : -a ≤ absF a := by
        rcases (OrdField.le_iff_lt_or_eq (-(absF a)) a).mp (neg_absF_le a) with hlt | heq
        · have hn := neg_lt_neg' hlt; rw [neg_neg'] at hn; exact le_of_lt' hn
        · have h := congrArg (fun z => -z) heq; rw [neg_neg'] at h; rw [← h]; exact le_refl' (absF a)
      have hb : -b ≤ absF b := by
        rcases (OrdField.le_iff_lt_or_eq (-(absF b)) b).mp (neg_absF_le b) with hlt | heq
        · have hn := neg_lt_neg' hlt; rw [neg_neg'] at hn; exact le_of_lt' hn
        · have h := congrArg (fun z => -z) heq; rw [neg_neg'] at h; rw [← h]; exact le_refl' (absF b)
      exact add_le_add' ha hb
    rcases OrdField.lt_total (a + b) 0 with hlt | heq | hgt
    · rw [absF_of_neg hlt]; exact h2
    · rw [heq]; unfold absF; simp only [OrdField.lt_irrefl, ite_false]
      exact add_nonneg' (absF_nonneg a) (absF_nonneg b)
    · rw [absF_of_pos hgt]; exact h1
  have habs_mul : ∀ a b : F, absF (a * b) = absF a * absF b := by
    intro a b
    rcases OrdField.lt_total a 0 with ha | rfl | ha
    · rcases OrdField.lt_total b 0 with hb | rfl | hb
      · rw [absF_of_neg ha, absF_of_neg hb, absF_of_pos (mul_pos_of_neg_of_neg' ha hb), neg_mul_neg']
      · rw [mul_zero']; unfold absF; simp only [OrdField.lt_irrefl, ite_false, mul_zero']
      · rw [absF_of_neg ha, absF_of_pos hb, absF_of_neg (mul_neg_of_neg_of_pos' ha hb), neg_mul']
    · rw [zero_mul']; unfold absF; simp only [OrdField.lt_irrefl, ite_false, zero_mul']
    · rcases OrdField.lt_total b 0 with hb | rfl | hb
      · rw [absF_of_pos ha, absF_of_neg hb, absF_of_neg (mul_neg_of_pos_of_neg' ha hb), mul_neg']
      · rw [mul_zero']; unfold absF; simp only [OrdField.lt_irrefl, ite_false, mul_zero']
      · rw [absF_of_pos ha, absF_of_pos hb, absF_of_pos (OrdField.mul_pos ha hb)]
  have habs_neg : ∀ a : F, absF (-a) = absF a := by
    intro a
    rcases OrdField.lt_total a 0 with ha | rfl | ha
    · rw [absF_of_neg ha, absF_of_pos (neg_pos_of_neg' ha)]
    · rw [neg_zero']
    · rw [absF_of_pos ha, absF_of_neg (neg_neg_of_pos' ha), neg_neg']
  have hzero : ∀ (r : Poly F), (∀ x : F, 0 < x → evalPoly r x = 0) → ∀ k, coeffPoly r k = 0 := by
    intro r
    induction r with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro hr k
        have hc0 : c = 0 := by
          by_cases hc : c = 0
          · exact hc
          · have hbd : ∀ (p : Poly F) (x : F), 0 < x → x ≤ 1 → absF (evalPoly p x) ≤ polyNorm1 p := by
              intro p x hx0 hx1
              induction p with
              | nil =>
                  unfold evalPoly polyNorm1 absF; simp only [OrdField.lt_irrefl, ite_false]
                  exact le_refl' 0
              | cons a as iha =>
                  simp only [evalPoly, polyNorm1]
                  have htri := habs_add a (x * evalPoly as x)
                  have hmul : absF (x * evalPoly as x) ≤ absF (evalPoly as x) := by
                    rw [habs_mul, absF_of_pos hx0]
                    rcases (OrdField.le_iff_lt_or_eq x 1).mp hx1 with hlt | rfl
                    · rcases (OrdField.le_iff_lt_or_eq 0 (absF (evalPoly as x))).mp (absF_nonneg _) with hp | hz
                      · have h1 := mul_lt_mul_of_pos_right' hlt hp
                        rw [OrdField.one_mul] at h1; exact le_of_lt' h1
                      · rw [← hz, mul_zero']; exact le_refl' 0
                    · rw [OrdField.one_mul]; exact le_refl' _
                  exact le_trans' htri (add_le_add' (le_refl' (absF a)) (le_trans' hmul iha))
            have hS_nonneg : 0 ≤ polyNorm1 cs := polyNorm1_nonneg cs
            have hc_pos : 0 < absF c := by
              rcases OrdField.lt_total c 0 with h | h | h
              · rw [absF_of_neg h]; exact neg_pos_of_neg' h
              · exact absurd h hc
              · rw [absF_of_pos h]; exact h
            let denom : F := polyNorm1 cs + 1 + absF c
            have hdenom_pos : 0 < denom :=
              add_pos' (add_pos_of_nonneg_of_pos' hS_nonneg OrdField.zero_lt_one) hc_pos
            let x : F := absF c / (2 * denom)
            have h2pos : (0 : F) < 2 := pos_of_natCast_succ 1
            have h2d_pos : 0 < 2 * denom := OrdField.mul_pos h2pos hdenom_pos
            have hx_pos : 0 < x := div_pos' hc_pos h2d_pos
            have hx_le1 : x ≤ 1 := by
              have hlt : absF c < 2 * denom := by
                have h1 : absF c < denom := by
                  unfold denom
                  have hp := OrdField.add_lt_add_left (add_pos_of_nonneg_of_pos' hS_nonneg OrdField.zero_lt_one) (absF c)
                  rw [add_zero', OrdField.add_comm] at hp; exact hp
                have h2 : denom < 2 * denom := by
                  have h2eq : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
                  rw [h2eq, right_distrib', OrdField.one_mul]
                  have hp := OrdField.add_lt_add_left hdenom_pos denom; rw [add_zero'] at hp; exact hp
                exact OrdField.lt_trans h1 h2
              have hdiv := mul_lt_mul_of_pos_right' hlt (inv_pos' h2d_pos)
              rw [OrdField.mul_inv_cancel (ne_of_gt' h2d_pos)] at hdiv
              unfold x; rw [OrdField.div_eq_mul_inv]; exact le_of_lt' hdiv
            have hxe : absF (x * evalPoly cs x) < absF c := by
              rw [habs_mul, absF_of_pos hx_pos]
              have h1 := hbd cs x hx_pos hx_le1
              have h2 : x * absF (evalPoly cs x) ≤ x * polyNorm1 cs := by
                rcases (OrdField.le_iff_lt_or_eq _ _).mp h1 with hlt | heq
                · exact le_of_lt' (mul_lt_mul_of_pos_left' hlt hx_pos)
                · rw [heq]; exact le_refl' _
              have h3 : x * polyNorm1 cs < absF c := by
                have hs_lt : polyNorm1 cs < 2 * denom := by
                  have h1' : polyNorm1 cs < denom := by
                    unfold denom
                    have hp := OrdField.add_lt_add_left (add_pos' OrdField.zero_lt_one hc_pos) (polyNorm1 cs)
                    rw [add_zero', ← OrdField.add_assoc] at hp; exact hp
                  have h2' : denom < 2 * denom := by
                    have h2eq : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
                    rw [h2eq, right_distrib', OrdField.one_mul]
                    have hp := OrdField.add_lt_add_left hdenom_pos denom; rw [add_zero'] at hp; exact hp
                  exact OrdField.lt_trans h1' h2'
                have hmul := mul_lt_mul_of_pos_left' hs_lt hc_pos
                have hdiv := mul_lt_mul_of_pos_right' hmul (inv_pos' h2d_pos)
                have hL : absF c * polyNorm1 cs * OrdField.inv (2 * denom) = x * polyNorm1 cs := by
                  unfold x; rw [OrdField.div_eq_mul_inv]; ac_rfl
                have hR : absF c * (2 * denom) * OrdField.inv (2 * denom) = absF c := by
                  rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (ne_of_gt' h2d_pos), mul_one']
                rw [hL, hR] at hdiv; exact hdiv
              exact lt_of_le_of_lt' h2 h3
            have hev := hr x hx_pos
            simp only [evalPoly] at hev
            have hceq : c = -(x * evalPoly cs x) := by
              have h1 := congrArg (· + -(x * evalPoly cs x)) hev
              rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', OrdField.zero_add] at h1
              exact h1
            have habs : absF c = absF (x * evalPoly cs x) := by rw [hceq, habs_neg]
            rw [← habs] at hxe
            exact absurd hxe (OrdField.lt_irrefl _)
        cases k with
        | zero => exact hc0
        | succ k' =>
            apply ih
            intro x hx
            have hev := hr x hx
            simp only [evalPoly, hc0, OrdField.zero_add] at hev
            have hinv := congrArg (OrdField.inv x * ·) hev
            rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv x),
                OrdField.mul_inv_cancel (ne_of_gt' hx), OrdField.one_mul, mul_zero'] at hinv
            exact hinv
  intro k
  have hsub := hzero (polySub p q) (fun x _ => by
    rw [evalPoly_sub, h x, OrdField.sub_eq_add_neg, OrdField.add_neg_cancel]) k
  rw [coeffPoly_sub] at hsub
  have h1 := congrArg (· + coeffPoly q k) hsub
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, OrdField.add_comm (-(coeffPoly q k)),
      OrdField.add_neg_cancel, add_zero', OrdField.zero_add] at h1
  exact h1

/-- **Theorem 3b (Even `n = 2m ≥ 4` Case)**:
    For EVERY `m ≥ 2` (`n = 2m ≥ 4`, `M = 4m - 1 ≥ 7`), `Q_rvt (2m)` CANNOT factor into
    `2m` nonnegative roots `μᵢ ≥ 0` (contradicting `3 e₁ e₃ ≤ 2 e₂²` on reciprocal roots `1 / μᵢ`)! -/
theorem theorem3b_rvt_even_n_not_hyperbolic {m : Nat} (hm : 2 ≤ m) :
    ∀ (mu : Fin (2 * m) → F), (∀ i, 0 ≤ mu i) →
      ¬ (∀ x : F, evalPoly (Q_rvt (2 * m)) x = prodFin (2 * m) (fun i => x - mu i)) := by
  intro mu hmu hfac
  have heq : ∀ x : F, evalPoly (Q_rvt (2 * m)) x = evalPoly (polyProdRoots (2 * m) mu) x := by
    intro x; rw [hfac x, evalPoly_polyProdRoots]
  have hcoeff := coeffPoly_eq_of_eval_eq (Q_rvt (2 * m)) (polyProdRoots (2 * m) mu) heq
  have hq0_pos : 0 < coeffPoly (Q_rvt (F := F) (2 * m)) 0 := by
    rcases Q_rvt_even_coeffs (F := F) m with ⟨hq0, _, _, _⟩
    rw [hq0]
    exact add_pos' (OrdField.mul_pos (natCast_pos (doubleFactOdd_pos m)) (natCast_pos (doubleFactOdd_pos m)))
      (OrdField.mul_pos (natCast_pos (by omega : 0 < 2 * m - 1)) (natCast_pos (factNat_pos (2 * m))))
  have hmu_ne0 : ∀ i : Fin (2 * m), mu i ≠ 0 := by
    intro i hi0
    have h0 := hfac 0
    have hQ0_ev : evalPoly (Q_rvt (F := F) (2 * m)) 0 = coeffPoly (Q_rvt (2 * m)) 0 := by
      cases h : Q_rvt (F := F) (2 * m) with
      | nil => rfl
      | cons c cs => simp [evalPoly, coeffPoly, zero_mul', add_zero']
    rw [hQ0_ev] at h0
    have hprod0 : prodFin (2 * m) (fun j => (0 : F) - mu j) = 0 := by
      have hzero_in : ∀ (N : Nat) (f : Fin N → F) (idx : Fin N), f idx = 0 → prodFin N f = 0 := by
        intro N f idx hidx
        induction N with
        | zero => exact absurd idx.isLt (by omega)
        | succ N' ihN =>
            rw [prodFin]
            by_cases hlast : idx.val = N'
            · have heq_idx : idx = Fin.last N' := Fin.ext hlast
              rw [← heq_idx, hidx, mul_zero']
            · rw [ihN (fun j => f j.castSucc) ⟨idx.val, by omega⟩ hidx, zero_mul']
      exact hzero_in (2 * m) (fun j => 0 - mu j) i (by rw [hi0, OrdField.sub_eq_add_neg, neg_zero', add_zero'])
    rw [hprod0] at h0
    exact ne_of_gt' hq0_pos h0
  have hmu_pos : ∀ i : Fin (2 * m), 0 < mu i := fun i => by
    rcases (OrdField.le_iff_lt_or_eq 0 (mu i)).mp (hmu i) with h | h
    · exact h
    · exact absurd h.symm (hmu_ne0 i)
  rcases coeff_polyProdRoots_vieta (2 * m) mu hmu_ne0 with ⟨hc0_ne, hc1, hc2, hc3⟩
  let y : Fin (2 * m) → F := fun i => 1 / mu i
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i => le_of_lt' (div_pos' OrdField.zero_lt_one (hmu_pos i))
  have hineq := elemSym2_sq_ge_three_halves (n := 2 * m) (x := y) hy_nonneg
  let c0 := coeffPoly (polyProdRoots (2 * m) mu) 0
  have hc0_sq_pos : 0 < c0 * c0 := sq_pos_of_ne_zero' hc0_ne
  have hge : (3 : F) * (coeffPoly (Q_rvt (2 * m)) 1 * coeffPoly (Q_rvt (2 * m)) 3) ≤
      (2 : F) * (coeffPoly (Q_rvt (2 * m)) 2 * coeffPoly (Q_rvt (2 * m)) 2) := by
    rw [hcoeff 1, hcoeff 2, hcoeff 3, hc1, hc2, hc3, neg_mul_neg']
    have hL : (3 : F) * (c0 * elemSym 1 (2 * m) y * (c0 * elemSym 3 (2 * m) y)) =
        (c0 * c0) * (3 * elemSym 1 (2 * m) y * elemSym 3 (2 * m) y) := by ac_rfl
    have hR : (2 : F) * (c0 * elemSym 2 (2 * m) y * (c0 * elemSym 2 (2 * m) y)) =
        (c0 * c0) * (2 * (elemSym 2 (2 * m) y * elemSym 2 (2 * m) y)) := by ac_rfl
    rw [hL, hR]
    rcases (OrdField.le_iff_lt_or_eq _ _).mp hineq with hlt | heq'
    · exact le_of_lt' (mul_lt_mul_of_pos_left' hlt hc0_sq_pos)
    · rw [heq']; exact le_refl' _
  have hlt := rvt_even_q2_sq_lt_three_halves_q1_q3 (F := F) hm
  exact OrdField.lt_irrefl _ (lt_of_lt_of_le' hlt hge)

/-- **Master Theorem 3 (Universal Non-Hyperbolicity of ALL `(ρ, v, θ)`-Only Margins for ALL Odd `M = 2n - 1 ≥ 5`)**:
    For EVERY `n ≥ 3` (`M = 2n - 1 ≥ 5`), the standardized Gaussian equilibrium characteristic
    polynomial `P_rvt n` of ANY `(ρ, v, θ)`-only closure CANNOT have `2n` real roots (its even
    reduction `Q_rvt n` cannot factor into `n` nonnegative roots `μᵢ = λᵢ² ≥ 0`). -/
theorem theorem3_universal_rvt_nonhyperbolicity {n : Nat} (hn : 3 ≤ n) :
    ∀ (mu : Fin n → F), (∀ i, 0 ≤ mu i) →
      ¬ (∀ x : F, evalPoly (Q_rvt n) x = prodFin n (fun i => x - mu i)) := by
  by_cases hpar : n % 2 = 1
  · exact (theorem3a_rvt_odd_n_not_hyperbolic hn hpar).2
  · have heven : ∃ m, 2 ≤ m ∧ n = 2 * m := ⟨n / 2, by omega, by omega⟩
    rcases heven with ⟨m, hm, rfl⟩
    exact theorem3b_rvt_even_n_not_hyperbolic hm

end RVTAlgebra

end OddMoments

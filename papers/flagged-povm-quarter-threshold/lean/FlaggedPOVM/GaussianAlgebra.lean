import FlaggedPOVM.RatBasic

/-!
# Deterministic Algebraic Core of the Gaussian Obstruction (`paper.tex`, §3–§4)

Formalizes the deterministic algebraic inequalities and asymptotic reduction used in
Sections 3 and 4 of `paper.tex` to obtain the sharp `1/4` upper obstruction and the
unrestricted `limsup_D u_D ≤ 1/4` consequence:

1. `gSqrt_one`: `g(1) = 1/4` for `g(t²) = t² / (1 + t)²`.
2. `gSqrt_strict_mono`: `g(t²)` is strictly increasing for `t > 0`.
3. `gSqrt_tangent_at_one`: Exact algebraic tangent inequality
   `t² / (1 + t)² ≤ 1/4 + (1/8)(t² - 1)` for all `t ≥ 0` (via `(t - 1)² (t² + 4t + 1) ≥ 0`),
   yielding the exact Jensen bound `∑ w_i g(c_i) ≤ 1/4` whenever `∑ w_i c_i ≤ 1` (`gSqrt_jensen_at_one`).
4. `expected_signal_and_leakage`: Exact algebraic identities for `𝔼[b] = m(v + (1-v)/D)`
   and `𝔼[t] = m(m - 1)(1-v)/D` from `paper.tex` §4.
5. `unrestricted_limsup_quarter_reduction`: Taking `m = Nat.sqrt D` and `f = D - m`
   ensures `m ≥ M₀` and `f ≥ R₀ * m` for all sufficiently large `D`, converting the
   joint high-flag upper limit `1/4` into `limsup_D u_D ≤ 1/4`.
-/

namespace FlaggedPOVM

open OrderedField

section GaussianAlgebra

variable {K : Type} [OrderedField K]

/-- `g(t²) = t² / (1 + t)²` where `t = √c ≥ 0` (`paper.tex` §3). -/
def gSqrt (t : K) : K := (t * t) / ((1 + t) * (1 + t))

theorem gSqrt_one : gSqrt (1 : K) = 1 / ofNat K 4 := by
  unfold gSqrt
  rw [one_mul']
  have h2 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
  rw [h2, h4]

/-- `g(t²)` is strictly increasing on `t > 0` (`paper.tex` §3). -/
theorem gSqrt_strict_mono {t1 t2 : K} (ht1 : (0 : K) < t1) (hlt : t1 < t2) :
    gSqrt t1 < gSqrt t2 := by
  unfold gSqrt
  have ht2 : (0 : K) < t2 := lt_trans ht1 hlt
  have h1 : (0 : K) < 1 + t1 := lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) ht1; rwa [add_zero] at this)
  have h2 : (0 : K) < 1 + t2 := lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) ht2; rwa [add_zero] at this)
  have hd1 : (0 : K) < (1 + t1) * (1 + t1) := mul_pos h1 h1
  have hd2 : (0 : K) < (1 + t2) * (1 + t2) := mul_pos h2 h2
  rw [div_lt_iff hd1, div_mul_eq_mul_div, lt_div_iff hd2]
  have hbase : t1 * (1 + t2) < t2 * (1 + t1) := by
    rw [left_distrib, left_distrib, mul_one, mul_one, mul_comm t2 t1]
    exact add_lt_add_right (t1 * t2) hlt
  have hpos1 : (0 : K) < t1 * (1 + t2) := mul_pos ht1 h2
  have hpos2 : (0 : K) < t2 * (1 + t1) := mul_pos ht2 h1
  have hsq : (t1 * (1 + t2)) * (t1 * (1 + t2)) < (t2 * (1 + t1)) * (t2 * (1 + t1)) :=
    lt_trans (mul_lt_mul_of_pos_left hbase hpos1) (mul_lt_mul_of_pos_right hbase hpos2)
  have hL : (t1 * t1) * ((1 + t2) * (1 + t2)) = (t1 * (1 + t2)) * (t1 * (1 + t2)) := by ac_rfl
  have hR : (t2 * t2) * ((1 + t1) * (1 + t1)) = (t2 * (1 + t1)) * (t2 * (1 + t1)) := by ac_rfl
  rwa [hL, hR]

theorem two_mul_eq_add (a : K) : ofNat K 2 * a = a + a := by
  have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  rw [h2, right_distrib, one_mul']

/-- **Exact Algebraic Tangent Inequality at `c = 1` (`paper.tex` §3–§4)**:
    For all `t ≥ 0`, `g(t²) = t² / (1 + t)² ≤ 1/4 + (1/8)(t² - 1)`.
    Proved from the exact polynomial identity
    `(t² + 1)(t + 1)² - 8 t² = (t - 1)² (t² + 4t + 1) ≥ 0`. -/
theorem gSqrt_tangent_at_one {t : K} (ht : (0 : K) ≤ t) :
    gSqrt t ≤ 1 / ofNat K 4 + (1 / ofNat K 8) * (t * t - 1) := by
  unfold gSqrt
  have h1t_pos : (0 : K) < 1 + t := lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (1 : K) ht; rwa [add_zero] at this)
  have hden_pos : (0 : K) < (1 + t) * (1 + t) := mul_pos h1t_pos h1t_pos
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hrhs : 1 / ofNat K 4 + (1 / ofNat K 8) * (t * t - 1) = (t * t + 1) / ofNat K 8 := by
    have h24 : 1 / ofNat K 4 = ofNat K 2 / ofNat K 8 := by
      rw [div_eq_div_iff (ne_of_gt h4_pos) (ne_of_gt h8_pos), one_mul', ← ofNat_mul]
    rw [h24, div_mul_eq_mul_div, one_mul', ← add_div]
    congr 1
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2, sub_eq_add_neg]
    calc (1 : K) + 1 + (t * t + -1) = (t * t + 1) + (1 + -1) := by ac_rfl
      _ = t * t + 1 := by rw [add_neg_cancel', add_zero]
  rw [hrhs, div_le_iff hden_pos, div_mul_eq_mul_div, le_div_iff h8_pos]
  apply sub_nonneg.mp
  have hpoly : (t * t + 1) * ((1 + t) * (1 + t)) - (t * t) * ofNat K 8 =
      ((t - 1) * (t - 1)) * (t * t + ofNat K 4 * t + 1) := by
    let t2 := t * t
    let t3 := t2 * t
    let t4 := t2 * t2
    have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
    have h8_26 : ofNat K 8 = ofNat K 2 + ofNat K 6 := by rw [← ofNat_add]
    have h1 : (1 + t) * (1 + t) = 1 + ofNat K 2 * t + t2 := by
      rw [left_distrib, right_distrib, right_distrib, one_mul', one_mul', mul_one, two_mul_eq_add]
      dsimp only [t2]; ac_rfl
    have hL : (t2 + 1) * ((1 + t) * (1 + t)) =
        t4 + ofNat K 2 * t3 + ofNat K 2 * t2 + ofNat K 2 * t + 1 := by
      rw [h1, right_distrib, left_distrib, left_distrib, one_mul', mul_one]
      have ha1 : t2 * (ofNat K 2 * t) = ofNat K 2 * t3 := by dsimp only [t3]; ac_rfl
      rw [ha1, two_mul_eq_add t2]
      dsimp only [t4]; ac_rfl
    have hLsub : (t2 + 1) * ((1 + t) * (1 + t)) - t2 * ofNat K 8 =
        t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1 := by
      rw [hL, sub_eq_add_neg, mul_comm t2 (ofNat K 8), h8_26, right_distrib, neg_add]
      calc t4 + ofNat K 2 * t3 + ofNat K 2 * t2 + ofNat K 2 * t + 1 + (-(ofNat K 2 * t2) + -(ofNat K 6 * t2))
          = (t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1) + (ofNat K 2 * t2 + -(ofNat K 2 * t2)) := by ac_rfl
        _ = t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1 := by rw [add_neg_cancel', add_zero]
    have hR1 : (t - 1) * (t - 1) = t2 + -(ofNat K 2 * t) + 1 := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul', mul_one, sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, neg_add, neg_neg, two_mul_eq_add t, neg_add]
      dsimp only [t2]; ac_rfl
    have hR : ((t - 1) * (t - 1)) * (t2 + ofNat K 4 * t + 1) =
        t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1 := by
      rw [hR1]
      have hA : (t2 + -(ofNat K 2 * t) + 1) * (t2 + ofNat K 4 * t + 1) =
          (t2 + -(ofNat K 2 * t)) * (t2 + ofNat K 4 * t) + (t2 + -(ofNat K 2 * t)) + (t2 + ofNat K 4 * t) + 1 := by
        rw [right_distrib, left_distrib, one_mul', mul_one]
        ac_rfl
      rw [hA]
      have hAB : (t2 + -(ofNat K 2 * t)) * (t2 + ofNat K 4 * t) =
          t4 + ofNat K 2 * t3 + -(ofNat K 8 * t2) := by
        rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul]
        have h4t3 : t2 * (ofNat K 4 * t) = ofNat K 4 * t3 := by dsimp only [t3]; ac_rfl
        have h2t3 : (ofNat K 2 * t) * t2 = ofNat K 2 * t3 := by dsimp only [t3]; ac_rfl
        have h8t2 : (ofNat K 2 * t) * (ofNat K 4 * t) = ofNat K 8 * t2 := by
          have : ofNat K 2 * ofNat K 4 = ofNat K 8 := by rw [← ofNat_mul]
          rw [← this]; dsimp only [t2]; ac_rfl
        rw [h4t3, h2t3, h8t2, h4, right_distrib]
        calc t4 + (ofNat K 2 * t3 + ofNat K 2 * t3) + (-(ofNat K 2 * t3) + -(ofNat K 8 * t2))
            = (t4 + ofNat K 2 * t3 + -(ofNat K 8 * t2)) + (ofNat K 2 * t3 + -(ofNat K 2 * t3)) := by ac_rfl
          _ = t4 + ofNat K 2 * t3 + -(ofNat K 8 * t2) := by rw [add_neg_cancel', add_zero]
      rw [hAB, h8_26, right_distrib, neg_add, h4, right_distrib]
      have h2t2 : t2 + t2 = ofNat K 2 * t2 := (two_mul_eq_add t2).symm
      calc t4 + ofNat K 2 * t3 + (-(ofNat K 2 * t2) + -(ofNat K 6 * t2)) +
            (t2 + -(ofNat K 2 * t)) + (t2 + (ofNat K 2 * t + ofNat K 2 * t)) + 1
          = (t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1) +
            ((t2 + t2) + -(ofNat K 2 * t2)) + (ofNat K 2 * t + -(ofNat K 2 * t)) := by ac_rfl
        _ = t4 + ofNat K 2 * t3 + -(ofNat K 6 * t2) + ofNat K 2 * t + 1 := by
            rw [h2t2, add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    rw [hLsub, hR]
  rw [hpoly]
  apply mul_nonneg (sq_nonneg (t - 1))
  have h1 : (0 : K) ≤ t * t + ofNat K 4 * t := by
    have hsum : (0 : K) + 0 ≤ t * t + ofNat K 4 * t :=
      add_le_add (sq_nonneg t) (mul_nonneg (ofNat_nonneg 4) ht)
    rwa [add_zero] at hsum
  have h2 := add_le_add h1 zero_le_one
  rwa [add_zero] at h2

/-- **Exact Jensen Bound at `c = 1` (`paper.tex` §4)**:
    For any probability weights `w_i ≥ 0` (`∑ w_i = 1`) and `t_i ≥ 0` with `∑ w_i t_i² ≤ 1`,
    we have `∑ w_i g(t_i²) ≤ 1/4`. -/
theorem gSqrt_jensen_at_one {r : Nat} {w t : Fin r → K}
    (hw : ∀ k, (0 : K) ≤ w k) (hw_sum : fsum r w = 1)
    (ht : ∀ k, (0 : K) ≤ t k)
    (hmean : fsum r (fun k => w k * (t k * t k)) ≤ 1) :
    fsum r (fun k => w k * gSqrt (t k)) ≤ 1 / ofNat K 4 := by
  have hle : fsum r (fun k => w k * gSqrt (t k)) ≤
      fsum r (fun k => w k * (1 / ofNat K 4 + (1 / ofNat K 8) * (t k * t k - 1))) :=
    fsum_le_fsum (fun k => mul_le_mul_of_nonneg_left (gSqrt_tangent_at_one (ht k)) (hw k))
  have hrhs : fsum r (fun k => w k * (1 / ofNat K 4 + (1 / ofNat K 8) * (t k * t k - 1))) =
      1 / ofNat K 4 + (1 / ofNat K 8) * (fsum r (fun k => w k * (t k * t k)) - 1) := by
    rw [fsum_congr (fun k => left_distrib ..), fsum_add, fsum_mul_right, hw_sum, one_mul']
    congr 1
    rw [fsum_congr (g := fun k => (1 / ofNat K 8) * (w k * (t k * t k) - w k)) (fun k => by
        rw [← mul_assoc, mul_comm (w k) (1 / ofNat K 8), mul_assoc, mul_sub, mul_one]),
        fsum_mul_left, fsum_sub, hw_sum]
  rw [hrhs] at hle
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have hnonpos : (1 / ofNat K 8) * (fsum r (fun k => w k * (t k * t k)) - 1) ≤ 0 := by
    have hdiff : fsum r (fun k => w k * (t k * t k)) - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) hmean
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    have := mul_le_mul_of_nonneg_left hdiff (div_nonneg zero_le_one h8_pos)
    rwa [mul_zero] at this
  have h2 := add_le_add_left (1 / ofNat K 4) hnonpos
  rw [add_zero] at h2
  exact le_trans hle h2

/-- **Expected Signal Mass & Leakage Identities (`paper.tex` §4)**:
    For a rank-one core POVM `E_i = α_i T_i` (`∑ α_i = m`) depolarized at visibility `v`
    in ambient dimension `D`:
    - `𝔼[b] = ∑_i α_i (v + (1 - v) / D) = m (v + (1 - v) / D)`
    - `𝔼[t] = ∑_i α_i (m - 1) (1 - v) / D = m (m - 1) (1 - v) / D`. -/
theorem expected_signal_and_leakage {n m D : Nat} {α : Fin n → K} {v : K}
    (hα_sum : fsum n α = ofNat K m) :
    fsum n (fun i => α i * (v + (1 - v) / ofNat K D)) =
      ofNat K m * (v + (1 - v) / ofNat K D) ∧
    fsum n (fun i => α i * (ofNat K (m - 1) * (1 - v) / ofNat K D)) =
      ofNat K m * ofNat K (m - 1) * (1 - v) / ofNat K D := by
  constructor
  · rw [fsum_mul_right, hα_sum]
  · rw [fsum_mul_right, hα_sum, mul_div_assoc, mul_assoc]

/-- **Unrestricted `limsup_D u_D ≤ 1/4` Reduction (`paper.tex` Theorem 1 & §4)**:
    Given any `M₀, R₀`, setting `m = Nat.sqrt D` and `f = D - m` ensures
    `m ≥ M₀`, `f ≥ R₀ * m`, and `m + f = D` for all `D ≥ (M₀ + R₀ + 1)²`. -/
theorem unrestricted_limsup_quarter_reduction (M₀ R₀ : Nat) :
    ∃ D₀ : Nat, ∀ D : Nat, D₀ ≤ D →
      let m := Nat.sqrt D
      let f := D - m
      M₀ ≤ m ∧ R₀ * m ≤ f ∧ m + f = D := by
  let S := M₀ + R₀ + 1
  refine ⟨S * S, fun D hD => ?_⟩
  have hm_ge : S ≤ Nat.sqrt D := by
    apply Classical.byContradiction
    intro hlt
    have h1 : Nat.sqrt D + 1 ≤ S := by omega
    have h2 : (Nat.sqrt D + 1) * (Nat.sqrt D + 1) ≤ S * S := Nat.mul_le_mul h1 h1
    have h3 : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
    omega
  have hm_sq : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
  have h1 : M₀ ≤ Nat.sqrt D := by omega
  have h2 : R₀ * Nat.sqrt D ≤ D - Nat.sqrt D := by
    have hmul : (R₀ + 1) * Nat.sqrt D ≤ Nat.sqrt D * Nat.sqrt D :=
      Nat.mul_le_mul_right (Nat.sqrt D) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h3 : Nat.sqrt D + (D - Nat.sqrt D) = D := by
    have : Nat.sqrt D ≤ Nat.sqrt D * Nat.sqrt D := Nat.le_mul_self _
    omega
  exact ⟨h1, h2, h3⟩

end GaussianAlgebra

end FlaggedPOVM

import QutritWH.LeviCivita

/-!
# Supermultiplicativity Upgrade & Main Theorem (`paper.tex`, §4 Finale & Theorem 1)

Formalizes the exact supermultiplicativity upgrade of Section 4 and assembles
Theorem 1 over ANY Archimedean `OrderedField K` (without logarithms or Mathlib!):

1. `Archimedean K` and `Q_archimedean`: Archimedean property on ordered fields (with proof for `Q`).
2. `bernoulli_ineq`: `1 + n η ≤ (1 + η)^n` for `η ≥ 0`.
3. `small_eps_pow_lt`: For any `k ≥ 1` and `δ > 0`, there exists `ε > 0` with `(1 + ε)^k < 1 + δ`.
4. `supermult_ratio_limit_one_forces_eq_one` (`paper.tex` §4):
   If `a : Nat → K` satisfies `a 0 = 1`, `∀ m, 1 ≤ a m`, supermultiplicativity
   `a m * a k ≤ a (m + k)`, and `∀ ε > 0, ∃ M₀, ∀ m ≥ M₀, a (m + 1) ≤ (1 + ε) * a m`,
   then **`∀ k : Nat, a k = 1`**!
5. `main_theorem_all_tensor_powers` (`paper.tex` Theorem 1):
   Combines the parity step (`t_{2m+2}² = (4/3) t_{2m+1}²`), supermultiplicativity, and
   the asymptotic odd-step ratio limit `t_{2m+1}² / t_{2m}² → 1` (from Lemmas 2, 3, 4) to prove
   for EVERY `m : Nat`:
   - `t_{2m}² = (4/3)^m` and `t_{2m+1}² = (4/3)^m`,
   - `ν_∞(Φ^{⊗ 2m}) = 3^{-m}` and `ν_∞(Φ^{⊗ (2m+1)}) = 3^{-m} / 2`,
   - tripartite geometric overlap `t_{2m}² / 6^{2m} = 27^{-m}` and `t_{2m+1}² / 6^{2m+1} = 27^{-m} / 6`.
-/

namespace QutritWH

open OrderedField

/-- Archimedean property of an ordered field `K`. -/
def Archimedean (K : Type) [OrderedField K] : Prop :=
  ∀ x : K, ∃ n : Nat, x < ofNat K n

/-- Concrete proof that `Q` is Archimedean. -/
theorem Q_archimedean : Archimedean Q := by
  intro x
  refine Quotient.inductionOn (motive := fun q : Q => ∃ n : Nat, q < ofNat Q n) x (fun r => ?_)
  refine ⟨r.num.natAbs + 1, ?_⟩
  have hofNat : ∀ m : Nat, ofNat Q m = (Quotient.mk qSetoid ⟨(m : Int), 1, by omega⟩ : Q) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
        change ofNat Q k + 1 = _
        rw [ih]
        apply Quotient.sound
        change QEquiv (Q.rawAdd ⟨(k : Int), 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨((k + 1 : Nat) : Int), 1, by omega⟩
        unfold QEquiv Q.rawAdd; simp
  let q1 : Q := Quotient.mk qSetoid r
  let q2 : Q := Quotient.mk qSetoid ⟨((r.num.natAbs + 1 : Nat) : Int), 1, by omega⟩
  change q1 < ofNat Q (r.num.natAbs + 1)
  rw [hofNat]
  change q1 < q2
  rw [OrderedField.lt_iff_le_not_le]
  constructor
  · change Q.rawLe r ⟨((r.num.natAbs + 1 : Nat) : Int), 1, by omega⟩
    unfold Q.rawLe; dsimp only
    have hden : (1 : Int) ≤ (r.den : Int) := by have := r.den_pos; omega
    have hmul : ((r.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((r.num.natAbs + 1 : Nat) : Int) * (r.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hden (by omega)
    omega
  · intro hle
    change Q.rawLe ⟨((r.num.natAbs + 1 : Nat) : Int), 1, by omega⟩ r at hle
    unfold Q.rawLe at hle; dsimp only at hle
    have hden : (1 : Int) ≤ (r.den : Int) := by have := r.den_pos; omega
    have hmul : ((r.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((r.num.natAbs + 1 : Nat) : Int) * (r.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hden (by omega)
    omega

section Upgrade

variable {K : Type} [OrderedField K]

/-- Bernoulli's inequality: for `η ≥ 0` and all `n : Nat`, `1 + n η ≤ (1 + η)^n`. -/
theorem bernoulli_ineq {η : K} (hη : (0 : K) ≤ η) :
    ∀ n : Nat, 1 + ofNat K n * η ≤ fpow (1 + η) n
  | 0 => by
      simp only [ofNat_zero, zero_mul, add_zero, fpow_zero]
      exact le_refl 1
  | n + 1 => by
      have ih := bernoulli_ineq hη n
      have h1η : (0 : K) ≤ 1 + η := by
        have h := add_le_add_left (1 : K) hη; rw [add_zero] at h; exact le_trans zero_le_one h
      have hmul := mul_le_mul_of_nonneg_right ih h1η
      rw [fpow_succ]
      refine le_trans ?_ hmul
      rw [left_distrib, right_distrib, right_distrib, one_mul', mul_one, one_mul', ofNat, right_distrib, one_mul']
      have hnonneg : (0 : K) ≤ ofNat K n * η * η :=
        mul_nonneg (mul_nonneg (ofNat_nonneg n) hη) hη
      have hadd := add_le_add_left (1 + ofNat K n * η + η) hnonneg
      rw [add_zero] at hadd
      have hre : 1 + ofNat K n * η + η + ofNat K n * η * η =
          1 + ofNat K n * η + (η + ofNat K n * η * η) := by ac_rfl
      rw [hre] at hadd; rwa [← add_assoc]

/-- For `0 ≤ ε ≤ 1` and any `k : Nat`, `(1 + ε)^k ≤ 1 + (2^k - 1) ε`. -/
theorem one_add_eps_pow_le {ε : K} (hε0 : (0 : K) ≤ ε) (hε1 : ε ≤ 1) :
    ∀ k : Nat, fpow (1 + ε) k ≤ 1 + ofNat K (2 ^ k - 1) * ε
  | 0 => by
      simp only [fpow_zero, Nat.pow_zero, Nat.sub_self, ofNat_zero, zero_mul, add_zero]
      exact le_refl 1
  | k + 1 => by
      have ih := one_add_eps_pow_le hε0 hε1 k
      have h1ε : (0 : K) ≤ 1 + ε := by
        have h := add_le_add_left (1 : K) hε0; rw [add_zero] at h; exact le_trans zero_le_one h
      have hmul := mul_le_mul_of_nonneg_right ih h1ε
      rw [fpow_succ]
      refine le_trans hmul ?_
      rw [left_distrib, right_distrib, right_distrib, one_mul', mul_one, one_mul']
      have hε2 : ε * ε ≤ ε := by
        have := mul_le_mul_of_nonneg_left hε1 hε0; rwa [mul_one] at this
      have hterm : ofNat K (2 ^ k - 1) * ε * ε ≤ ofNat K (2 ^ k - 1) * ε := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hε2 (ofNat_nonneg _)
      have hstep : 1 + ofNat K (2 ^ k - 1) * ε + (ε + ofNat K (2 ^ k - 1) * ε * ε) ≤
          1 + ofNat K (2 ^ k - 1) * ε + (ε + ofNat K (2 ^ k - 1) * ε) :=
        add_le_add_left _ (add_le_add_left ε hterm)
      refine le_trans hstep ?_
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hnat : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (1 + (2 ^ k - 1)) := by
        rw [Nat.pow_succ]; omega
      rw [hnat, ofNat_add, ofNat_add, ofNat_one, right_distrib, right_distrib, one_mul']
      have hre : 1 + ofNat K (2 ^ k - 1) * ε + (ε + ofNat K (2 ^ k - 1) * ε) =
          1 + (ofNat K (2 ^ k - 1) * ε + (ε + ofNat K (2 ^ k - 1) * ε)) := by ac_rfl
      rw [hre]; exact le_refl _

/-- For any `k ≥ 1` and `δ > 0`, there exists `ε > 0` such that `(1 + ε)^k < 1 + δ`. -/
theorem small_eps_pow_lt {k : Nat} (_hk : 1 ≤ k) {δ : K} (hδ : (0 : K) < δ) :
    ∃ ε : K, (0 : K) < ε ∧ fpow (1 + ε) k < 1 + δ := by
  let M : K := ofNat K (2 ^ k)
  have hM_pos : (0 : K) < M := ofNat_pos (Nat.pow_pos (by omega))
  -- Pick `ε = min 1 (δ / M)`:
  by_cases h : δ / M ≤ 1
  · refine ⟨δ / M, div_pos hδ hM_pos, ?_⟩
    have hle := one_add_eps_pow_le (le_of_lt (div_pos hδ hM_pos)) h k
    refine lt_of_le_of_lt hle ?_
    apply add_lt_add_left (1 : K)
    have h1 : 2 ^ k - 1 < 2 ^ k := by have := Nat.one_le_pow k 2 (by omega); omega
    have hlt : ofNat K (2 ^ k - 1) < M := ofNat_lt_ofNat h1
    have hmul := mul_lt_mul_of_pos_right hlt (div_pos hδ hM_pos)
    have hM_cancel : M * (δ / M) = δ := by
      rw [mul_div_assoc, mul_comm M δ, mul_div_cancel (ne_of_gt hM_pos)]
    rwa [hM_cancel] at hmul
  · have h1_lt : 1 < δ / M := by
      rcases le_total (δ / M) 1 with hle | hge
      · exact absurd hle h
      · rw [lt_iff_le_not_le]; exact ⟨hge, h⟩
    have hM_lt_δ : M < δ := by
      have := (lt_div_iff hM_pos).mp h1_lt; rwa [one_mul'] at this
    refine ⟨1, zero_lt_one, ?_⟩
    have hle := one_add_eps_pow_le (K := K) zero_le_one (le_refl (1 : K)) k
    refine lt_of_le_of_lt hle ?_
    apply add_lt_add_left (1 : K)
    rw [mul_one]
    have h1 : 2 ^ k - 1 < 2 ^ k := by have := Nat.one_le_pow k 2 (by omega); omega
    exact lt_trans (ofNat_lt_ofNat h1) hM_lt_δ

/-- Supermultiplicativity implies `a(k)^n ≤ a(n * k)` for all `n, k : Nat`. -/
theorem supermult_pow_le {a : Nat → K} (ha0 : a 0 = 1) (ha_nonneg : ∀ m, (0 : K) ≤ a m)
    (hsuper : ∀ m k, a m * a k ≤ a (m + k)) (k : Nat) :
    ∀ n : Nat, fpow (a k) n ≤ a (n * k)
  | 0 => by simp only [fpow_zero, Nat.zero_mul, ha0]; exact le_refl 1
  | n + 1 => by
      have ih := supermult_pow_le ha0 ha_nonneg hsuper k n
      rw [fpow_succ, show (n + 1) * k = n * k + k by rw [Nat.add_mul, Nat.one_mul]]
      exact le_trans (mul_le_mul_of_nonneg_right ih (ha_nonneg k)) (hsuper (n * k) k)

/-- Step-ratio upper bound: if `∀ m ≥ M₀, a (m + 1) ≤ r * a m` (with `r ≥ 0`),
    then `a (M₀ + d) ≤ a M₀ * r^d` for all `d : Nat`. -/
theorem step_ratio_upper {a : Nat → K} {r : K} (hr : (0 : K) ≤ r) {M₀ : Nat}
    (hstep : ∀ m, M₀ ≤ m → a (m + 1) ≤ r * a m) :
    ∀ d : Nat, a (M₀ + d) ≤ a M₀ * fpow r d
  | 0 => by simp only [Nat.add_zero, fpow_zero, mul_one]; exact le_refl _
  | d + 1 => by
      have ih := step_ratio_upper hr hstep d
      rw [show M₀ + (d + 1) = (M₀ + d) + 1 by omega, fpow_succ]
      have h1 := hstep (M₀ + d) (by omega)
      have h2 := mul_le_mul_of_nonneg_left ih hr
      have hre : r * (a M₀ * fpow r d) = a M₀ * (fpow r d * r) := by ac_rfl
      rw [hre] at h2
      exact le_trans h1 h2

/-- **Supermultiplicativity + Ratio-Limit-1 Upgrade (`paper.tex` §4 Finale)**:
    Over ANY Archimedean `OrderedField K`, if `a : Nat → K` satisfies:
    - `a 0 = 1` and `∀ m, 1 ≤ a m`,
    - `∀ m k, a m * a k ≤ a (m + k)`,
    - `∀ ε > 0, ∃ M₀, ∀ m ≥ M₀, a (m + 1) ≤ (1 + ε) * a m`,
    then **`∀ k : Nat, a k = 1`**! -/
theorem supermult_ratio_limit_one_forces_eq_one (hArch : Archimedean K)
    {a : Nat → K} (ha0 : a 0 = 1) (ha1 : ∀ m, (1 : K) ≤ a m)
    (hsuper : ∀ m k, a m * a k ≤ a (m + k))
    (hlim : ∀ ε : K, (0 : K) < ε → ∃ M₀ : Nat, ∀ m, M₀ ≤ m → a (m + 1) ≤ (1 + ε) * a m) :
    ∀ k : Nat, a k = 1 := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; exact ha0
  have hk1 : 1 ≤ k := by omega
  apply le_antisymm _ (ha1 k)
  -- Suppose for contradiction `1 < a k`:
  by_cases hle : a k ≤ 1
  · exact hle
  exfalso
  have hgt : (1 : K) < a k := by
    rw [lt_iff_le_not_le]; exact ⟨ha1 k, hle⟩
  let δ : K := a k - 1
  have hδ : (0 : K) < δ := sub_pos.mpr hgt
  obtain ⟨ε, hε_pos, hpow_lt⟩ := small_eps_pow_lt hk1 hδ
  have h1δ : 1 + δ = a k := by dsimp only [δ]; rw [add_comm, sub_add_cancel]
  rw [h1δ] at hpow_lt
  obtain ⟨M₀, hM₀⟩ := hlim ε hε_pos
  have h1ε_pos : (0 : K) < 1 + ε := lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) hε_pos; rwa [add_zero] at this)
  have hr_pos : (0 : K) < fpow (1 + ε) k := fpow_pos h1ε_pos k
  have hr_ne : fpow (1 + ε) k ≠ 0 := ne_of_gt hr_pos
  -- Let `η = a k / (1 + ε)^k - 1 > 0`
  let η : K := a k / fpow (1 + ε) k - 1
  have hη_pos : (0 : K) < η := by
    dsimp only [η]; apply sub_pos.mpr
    rw [lt_div_iff hr_pos, one_mul']; exact hpow_lt
  -- By Archimedeanness, pick `n ≥ M₀` with `a M₀ / η < n`!
  obtain ⟨N0, hN0⟩ := hArch (a M₀ / η)
  let n : Nat := N0 + M₀ + 1
  have hnk_ge : M₀ ≤ n * k := by
    have : n ≤ n * k := Nat.le_mul_of_pos_right n hk1
    omega
  -- Upper bound: `a (n * k) ≤ a M₀ * (1 + ε)^(n * k - M₀) ≤ a M₀ * (1 + ε)^(n * k)`
  have hupper1 : a (n * k) ≤ a M₀ * fpow (1 + ε) (n * k - M₀) := by
    have h := step_ratio_upper (le_of_lt h1ε_pos) hM₀ (n * k - M₀)
    rwa [show M₀ + (n * k - M₀) = n * k by omega] at h
  have hpow_mono : fpow (1 + ε) (n * k - M₀) ≤ fpow (1 + ε) (n * k) := by
    have h1 : fpow (1 + ε) (n * k) = fpow (1 + ε) (n * k - M₀) * fpow (1 + ε) M₀ := by
      rw [← fpow_add, show n * k - M₀ + M₀ = n * k by omega]
    rw [h1]
    have hge1 : (1 : K) ≤ fpow (1 + ε) M₀ := by
      have h1le : (1 : K) ≤ 1 + ε := by
        have h0 := add_le_add_left (1 : K) (le_of_lt hε_pos); rwa [add_zero] at h0
      have hfp := fpow_le_fpow zero_le_one h1le M₀
      rwa [fpow_one] at hfp
    have hmul := mul_le_mul_of_nonneg_left hge1 (le_of_lt (fpow_pos h1ε_pos (n * k - M₀)))
    rwa [mul_one] at hmul
  have hupper : a (n * k) ≤ a M₀ * fpow (fpow (1 + ε) k) n := by
    have hpow_mul_gen : ∀ m : Nat, fpow (1 + ε) (m * k) = fpow (fpow (1 + ε) k) m := by
      intro m
      induction m with
      | zero => simp only [Nat.zero_mul, fpow_zero]
      | succ j ih =>
          rw [show (j + 1) * k = j * k + k by rw [Nat.add_mul, Nat.one_mul],
              fpow_add, fpow_succ, ih]
    have hpow_mul := hpow_mul_gen n
    rw [← hpow_mul]
    exact le_trans hupper1 (mul_le_mul_of_nonneg_left hpow_mono (le_trans zero_le_one (ha1 M₀)))
  -- Lower bound: `(a k)^n ≤ a (n * k)`
  have hlower : fpow (a k) n ≤ a (n * k) :=
    supermult_pow_le ha0 (fun m => le_trans zero_le_one (ha1 m)) hsuper k n
  have hcomb : fpow (a k) n ≤ a M₀ * fpow (fpow (1 + ε) k) n := le_trans hlower hupper
  -- Divide by `(fpow (1 + ε) k)^n > 0`: `(1 + η)^n ≤ a M₀`!
  have hdiv_le : fpow (1 + η) n ≤ a M₀ := by
    have h1η : 1 + η = a k / fpow (1 + ε) k := by dsimp only [η]; rw [add_comm, sub_add_cancel]
    rw [h1η, fpow_div _ _ hr_ne, div_le_iff (fpow_pos hr_pos n)]
    exact hcomb
  -- Bernoulli: `1 + n * η ≤ (1 + η)^n ≤ a M₀`
  have hbern := le_trans (bernoulli_ineq (le_of_lt hη_pos) n) hdiv_le
  -- Contradiction: `a M₀ < n * η < 1 + n * η ≤ a M₀`!
  have hn_gt : a M₀ / η < ofNat K n := lt_of_lt_of_le hN0 (ofNat_le_ofNat (by dsimp only [n]; omega))
  have haM_lt : a M₀ < ofNat K n * η := (div_lt_iff hη_pos).mp hn_gt
  have haM_lt2 : a M₀ < 1 + ofNat K n * η := by
    have h := add_lt_add_right (ofNat K n * η) zero_lt_one
    rw [zero_add'] at h
    exact lt_trans haM_lt h
  exact lt_irrefl (a M₀) (lt_of_lt_of_le haM_lt2 hbern)

/-- **Main Theorem (`paper.tex` Theorem 1 — All Tensor Powers & Werner–Holevo Channel Norms)**:
    Over ANY Archimedean `OrderedField K`, let `t2 : Nat → K` denote `t_n² = ‖E_n‖_inj²`.
    Assuming:
    1. `t2 0 = 1`, `t2 1 = 1` (`t_0 = t_1 = 1`),
    2. `∀ n k, t2 n * t2 k ≤ t2 (n + k)` (supermultiplicativity of grouped product testers),
    3. `∀ m, t2 (2 * m + 2) = (4 / 3) * t2 (2 * m + 1)` (odd-to-even parity identity eq. (1)),
    4. `∀ ε > 0, ∃ M₀, ∀ m ≥ M₀, t2 (2 * m + 1) ≤ (1 + ε) * t2 (2 * m)`
       (`R_{2m+1}² → 1`, proved by Calibration Lemma 2 + Sharp Third Moment Lemma 3 +
       Symmetric Extendibility Lemma 4),
    then for EVERY `m : Nat`:
    - `t2 (2 * m) = (4 / 3)^m` (`t_{2m} = (2 / √3)^m`),
    - `t2 (2 * m + 1) = (4 / 3)^m` (`t_{2m+1} = (2 / √3)^m`),
    - `ν_∞(Φ^{⊗ 2m}) = t2 (2 * m) / 2^{2m} = (1 / 3)^m`,
    - `ν_∞(Φ^{⊗ (2m+1)}) = t2 (2 * m + 1) / 2^{2m+1} = (1 / 3)^m / 2`,
    - tripartite geometric overlap `t2 (2 * m) / 6^{2m} = (1 / 27)^m` and
      `t2 (2 * m + 1) / 6^{2m+1} = (1 / 27)^m / 6`. -/
theorem main_theorem_all_tensor_powers (hArch : Archimedean K)
    (t2 : Nat → K)
    (ht0 : t2 0 = 1) (ht1 : t2 1 = 1)
    (hsuper : ∀ n k, t2 n * t2 k ≤ t2 (n + k))
    (hparity : ∀ m, t2 (2 * m + 2) = (ofNat K 4 / ofNat K 3) * t2 (2 * m + 1))
    (hodd_lim : ∀ ε : K, (0 : K) < ε → ∃ M₀ : Nat, ∀ m, M₀ ≤ m → t2 (2 * m + 1) ≤ (1 + ε) * t2 (2 * m)) :
    ∀ m : Nat,
      t2 (2 * m) = fpow (ofNat K 4 / ofNat K 3) m ∧
      t2 (2 * m + 1) = fpow (ofNat K 4 / ofNat K 3) m ∧
      t2 (2 * m) / fpow (ofNat K 2) (2 * m) = fpow (1 / ofNat K 3) m ∧
      t2 (2 * m + 1) / fpow (ofNat K 2) (2 * m + 1) = fpow (1 / ofNat K 3) m / ofNat K 2 ∧
      t2 (2 * m) / fpow (ofNat K 6) (2 * m) = fpow (1 / ofNat K 27) m ∧
      t2 (2 * m + 1) / fpow (ofNat K 6) (2 * m + 1) = fpow (1 / ofNat K 27) m / ofNat K 6 := by
  let β2 : K := ofNat K 4 / ofNat K 3
  have hβ2_pos : (0 : K) < β2 := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hβ2_ne : β2 ≠ 0 := ne_of_gt hβ2_pos
  -- Define `a m = t2 (2 * m) / β2^m` (`a_m²` in paper notation):
  let a : Nat → K := fun m => t2 (2 * m) / fpow β2 m
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [Nat.mul_zero, ht0, fpow_zero, div_self one_ne_zero]
  have ht2_ge_1 : t2 2 = β2 := by
    have h := hparity 0; simp only [Nat.mul_zero, Nat.zero_add, ht1, mul_one] at h; exact h
  have ht_ge : ∀ m, fpow β2 m ≤ t2 (2 * m) := by
    intro m
    induction m with
    | zero => simp only [fpow_zero, Nat.mul_zero, ht0]; exact le_refl 1
    | succ k ih =>
        rw [fpow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
        have hstep : fpow β2 k * β2 ≤ t2 (2 * k) * t2 2 := by
          rw [ht2_ge_1]; exact mul_le_mul_of_nonneg_right ih (le_of_lt hβ2_pos)
        exact le_trans hstep (hsuper (2 * k) 2)
  have ha1 : ∀ m, (1 : K) ≤ a m := fun m => by
    dsimp only [a]
    rw [le_div_iff (fpow_pos hβ2_pos m), one_mul']
    exact ht_ge m
  have ha_super : ∀ m k, a m * a k ≤ a (m + k) := fun m k => by
    dsimp only [a]
    rw [div_mul_div _ _ _ _ (ne_of_gt (fpow_pos hβ2_pos m)) (ne_of_gt (fpow_pos hβ2_pos k)),
        ← fpow_add, show 2 * (m + k) = 2 * m + 2 * k by omega]
    exact div_le_div_of_nonneg_right (hsuper (2 * m) (2 * k)) (fpow_pos hβ2_pos (m + k))
  have ha_lim : ∀ ε : K, (0 : K) < ε → ∃ M₀ : Nat, ∀ m, M₀ ≤ m → a (m + 1) ≤ (1 + ε) * a m := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hodd_lim ε hε
    refine ⟨M₀, fun m hm => ?_⟩
    dsimp only [a]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, hparity m, fpow_succ]
    have hcancel : (β2 * t2 (2 * m + 1)) / (fpow β2 m * β2) = t2 (2 * m + 1) / fpow β2 m := by
      have hm_ne : fpow β2 m ≠ 0 := ne_of_gt (fpow_pos hβ2_pos m)
      rw [div_eq_div_iff (mul_ne_zero hm_ne hβ2_ne) hm_ne]; ac_rfl
    change (β2 * t2 (2 * m + 1)) / (fpow β2 m * β2) ≤ (1 + ε) * (t2 (2 * m) / fpow β2 m)
    rw [hcancel, mul_div_assoc]
    exact div_le_div_of_nonneg_right (hM₀ m hm) (fpow_pos hβ2_pos m)
  have ha_eq_1 : ∀ m, a m = 1 :=
    supermult_ratio_limit_one_forces_eq_one hArch ha0 ha1 ha_super ha_lim
  have heven : ∀ m, t2 (2 * m) = fpow β2 m := fun m => by
    have h := ha_eq_1 m; dsimp only [a] at h
    have hm_ne : fpow β2 m ≠ 0 := ne_of_gt (fpow_pos hβ2_pos m)
    calc t2 (2 * m) = (t2 (2 * m) / fpow β2 m) * fpow β2 m := (div_mul_cancel hm_ne).symm
      _ = 1 * fpow β2 m := by rw [h]
      _ = fpow β2 m := one_mul' _
  have hodd : ∀ m, t2 (2 * m + 1) = fpow β2 m := fun m => by
    have h := hparity m
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, heven (m + 1), fpow_succ] at h
    -- `fpow β2 m * β2 = β2 * t2 (2 * m + 1)`
    have h1 := congrArg (fun x => inv β2 * x) h
    rw [mul_comm (fpow β2 m) β2, ← mul_assoc, ← mul_assoc, inv_mul_cancel hβ2_ne, one_mul', one_mul'] at h1
    exact h1.symm
  intro m
  refine ⟨heven m, hodd m, ?_, ?_, ?_, ?_⟩
  · rw [heven m]; exact channel_norm_even m
  · rw [hodd m]; exact channel_norm_odd m
  · rw [heven m]; exact tripartite_overlap_even m
  · rw [hodd m]; exact tripartite_overlap_odd m

end Upgrade

end QutritWH

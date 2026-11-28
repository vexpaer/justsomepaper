import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Least First Occurrences in Metallic-Mean Beatty Arrays

This file formalizes the complete resolution of Conjecture 15 of Alex Ashburn
(*On three conjectures of Kimberling concerning the array `⌊k φ^n⌋`*,
arXiv:2610.05776, October 2026) and its generalization to all metallic means
`x_c = (c + √(c² + 4)) / 2` for integers `c ≥ 1`.

Main results (0 `sorry`, standard axioms only):
1. `consecutive_rows_disjoint`: `R_m^(c) ∩ R_{m+1}^(c) = ∅` for all `c ≥ 1, m ≥ 1`.
2. `conjugate_gap_lemma`: For `c ≥ 1` and `(a, b) ∈ ℤ²` with `b ≠ 0` and
   `|a + b x_c| < 1`, we have `|a + b x̄_c| ≥ x_c`, and if `(a, b) ≠ ±(-c, 1)`
   then `|a + b x̄_c| ≥ x_c + 1`.
3. `odd_cLucas_rowSet_iff` and `odd_cLucas_occCount`: Exact row membership set
   and multiplicity `a_c(Q_m(c)) = (m + 1) / 4 + 1` for odd `m ≥ 3`.
4. `metallic_lower_bound`: For all `c ≥ 1`, `v ≥ 2`, `N ≥ 1`,
   `v ≤ a_c(N) → Q_{4v-5}(c) ≤ N`.
5. `metallic_least_occurrence` and `ashburn_conjecture_15`: `Q_{4v-5}(c)` is the
   least positive integer `N` with `a_c(N) = v` (and with `a_c(N) ≥ v`); for `c = 1`
   this is the Lucas number `L_{4v-5}`.
6. `occCount_log_upper_bound`: Sharp logarithmic upper bound
   `4 * a_c(N) - 5 < log(N + 1) / log(x_c)` for all `c ≥ 1, N ≥ 1`.
-/

namespace MetallicBeatty

/-- The `c`-th metallic mean `x_c = (c + √(c² + 4)) / 2`. -/
noncomputable def metallicMean (c : ℕ) : ℝ :=
  ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

/-- The Galois conjugate `x̄_c = (c - √(c² + 4)) / 2 = -x_c⁻¹`. -/
noncomputable def metallicConj (c : ℕ) : ℝ :=
  ((c : ℝ) - Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

/-- The `c`-Fibonacci sequence: `P_0 = 0, P_1 = 1, P_{n+2} = c P_{n+1} + P_n`. -/
def cFib (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * cFib c (n + 1) + cFib c n

/-- The `c`-Lucas sequence: `Q_0 = 2, Q_1 = c, Q_{n+2} = c Q_{n+1} + Q_n`. -/
def cLucas (c : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => c
  | n + 2 => c * cLucas c (n + 1) + cLucas c n

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := metallicMean 1

/-- The classical Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ := cLucas 1

/-- `N` lies in the `m`-th row `R_m^(c) = {⌊k x_c^m⌋ : k ≥ 1}`. -/
def inBeattyRow (c N m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nat.floor ((k : ℝ) * (metallicMean c) ^ m) = N

/-- The finite set of row indices `m ≥ 1` containing `N` (bounded above by `2N + 2`). -/
noncomputable def rowFinset (c N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 * N + 2)).filter (fun m => inBeattyRow c N m)

/-- The multiplicity `a_c(N) = #{m ≥ 1 : N ∈ R_m^(c)}`. -/
noncomputable def occCount (c N : ℕ) : ℕ :=
  (rowFinset c N).card

/-! ### Basic algebraic identities for `metallicMean` and `metallicConj` -/

lemma sq_add_four_pos (c : ℕ) : (0 : ℝ) < (c : ℝ) ^ 2 + 4 := by
  positivity

lemma sqrt_sq_add_four_gt (c : ℕ) : (c : ℝ) < Real.sqrt ((c : ℝ) ^ 2 + 4) := by
  have h1 : (c : ℝ) ^ 2 < (c : ℝ) ^ 2 + 4 := by linarith
  have h2 : Real.sqrt ((c : ℝ) ^ 2) < Real.sqrt ((c : ℝ) ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) h1
  rwa [Real.sqrt_sq (Nat.cast_nonneg c)] at h2

lemma sqrt_sq_add_four_lt (c : ℕ) (hc : 1 ≤ c) :
    Real.sqrt ((c : ℝ) ^ 2 + 4) < (c : ℝ) + 2 := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h1 : (c : ℝ) ^ 2 + 4 < ((c : ℝ) + 2) ^ 2 := by nlinarith
  have h2 : Real.sqrt ((c : ℝ) ^ 2 + 4) < Real.sqrt (((c : ℝ) + 2) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) h1
  rwa [Real.sqrt_sq (by linarith)] at h2

lemma metallicMean_gt_c (c : ℕ) : (c : ℝ) < metallicMean c := by
  unfold metallicMean
  linarith [sqrt_sq_add_four_gt c]

lemma metallicMean_lt_c_add_one (c : ℕ) (hc : 1 ≤ c) :
    metallicMean c < (c : ℝ) + 1 := by
  unfold metallicMean
  linarith [sqrt_sq_add_four_lt c hc]

lemma metallicMean_gt_one (c : ℕ) (hc : 1 ≤ c) : 1 < metallicMean c := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  linarith [metallicMean_gt_c c]

lemma metallicMean_pos (c : ℕ) (hc : 1 ≤ c) : 0 < metallicMean c :=
  lt_trans zero_lt_one (metallicMean_gt_one c hc)

lemma metallicMean_add_conj (c : ℕ) :
    metallicMean c + metallicConj c = (c : ℝ) := by
  unfold metallicMean metallicConj
  ring

lemma metallicMean_sub_conj (c : ℕ) :
    metallicMean c - metallicConj c = Real.sqrt ((c : ℝ) ^ 2 + 4) := by
  unfold metallicMean metallicConj
  ring

lemma metallicMean_mul_conj (c : ℕ) :
    metallicMean c * metallicConj c = -1 := by
  unfold metallicMean metallicConj
  have hsq : (Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 = (c : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma metallicConj_eq_neg_inv (c : ℕ) (hc : 1 ≤ c) :
    metallicConj c = -((metallicMean c)⁻¹) := by
  have hx : metallicMean c ≠ 0 := ne_of_gt (metallicMean_pos c hc)
  have hmul := metallicMean_mul_conj c
  field_simp [hx]
  linarith

lemma metallicMean_sq (c : ℕ) :
    (metallicMean c) ^ 2 = (c : ℝ) * metallicMean c + 1 := by
  unfold metallicMean
  have hsq : (Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 = (c : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma metallicConj_sq (c : ℕ) :
    (metallicConj c) ^ 2 = (c : ℝ) * metallicConj c + 1 := by
  unfold metallicConj
  have hsq : (Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 = (c : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma metallicMean_sq_gt_two (c : ℕ) (hc : 1 ≤ c) :
    2 < (metallicMean c) ^ 2 := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hx : 1 < metallicMean c := metallicMean_gt_one c hc
  rw [metallicMean_sq]
  nlinarith

/-! ### `c`-Fibonacci and `c`-Lucas identities -/

lemma cFib_pos (c : ℕ) (hc : 1 ≤ c) : ∀ n ≥ 1, 1 ≤ cFib c n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [cFib]
  | n + 2, _ => by
    simp only [cFib]
    have h1 := cFib_pos c hc (n + 1) (by omega)
    nlinarith

lemma metallicMean_pow_succ_eq_cFib (c : ℕ) :
    ∀ n : ℕ, (metallicMean c) ^ (n + 1) = (cFib c (n + 1) : ℝ) * metallicMean c + (cFib c n : ℝ)
  | 0 => by simp [cFib]
  | 1 => by
    simp only [cFib, Nat.cast_one, mul_one, add_zero]
    exact metallicMean_sq c
  | n + 2 => by
    have ih1 := metallicMean_pow_succ_eq_cFib c (n + 1)
    have ih2 := metallicMean_pow_succ_eq_cFib c n
    have hpow : (metallicMean c) ^ (n + 3) =
        (c : ℝ) * (metallicMean c) ^ (n + 2) + (metallicMean c) ^ (n + 1) := by
      have : (metallicMean c) ^ (n + 3) = (metallicMean c) ^ (n + 1) * (metallicMean c) ^ 2 := by
        ring
      rw [this, metallicMean_sq]; ring
    rw [hpow, ih1, ih2]
    change (c : ℝ) * ((cFib c (n + 2) : ℝ) * metallicMean c + (cFib c (n + 1) : ℝ)) +
        ((cFib c (n + 1) : ℝ) * metallicMean c + (cFib c n : ℝ)) =
        (((c * cFib c (n + 2) + cFib c (n + 1) : ℕ) : ℝ)) * metallicMean c +
        (((c * cFib c (n + 1) + cFib c n : ℕ) : ℝ))
    push_cast; ring

lemma metallicMean_pow_eq_cFib (c n : ℕ) (hn : 1 ≤ n) :
    (metallicMean c) ^ n = (cFib c n : ℝ) * metallicMean c + (cFib c (n - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa using metallicMean_pow_succ_eq_cFib c k

lemma metallicConj_pow_succ_eq_cFib (c : ℕ) :
    ∀ n : ℕ, (metallicConj c) ^ (n + 1) = (cFib c (n + 1) : ℝ) * metallicConj c + (cFib c n : ℝ)
  | 0 => by simp [cFib]
  | 1 => by
    simp only [cFib, Nat.cast_one, mul_one, add_zero]
    exact metallicConj_sq c
  | n + 2 => by
    have ih1 := metallicConj_pow_succ_eq_cFib c (n + 1)
    have ih2 := metallicConj_pow_succ_eq_cFib c n
    have hpow : (metallicConj c) ^ (n + 3) =
        (c : ℝ) * (metallicConj c) ^ (n + 2) + (metallicConj c) ^ (n + 1) := by
      have : (metallicConj c) ^ (n + 3) = (metallicConj c) ^ (n + 1) * (metallicConj c) ^ 2 := by
        ring
      rw [this, metallicConj_sq]; ring
    rw [hpow, ih1, ih2]
    change (c : ℝ) * ((cFib c (n + 2) : ℝ) * metallicConj c + (cFib c (n + 1) : ℝ)) +
        ((cFib c (n + 1) : ℝ) * metallicConj c + (cFib c n : ℝ)) =
        (((c * cFib c (n + 2) + cFib c (n + 1) : ℕ) : ℝ)) * metallicConj c +
        (((c * cFib c (n + 1) + cFib c n : ℕ) : ℝ))
    push_cast; ring

lemma metallicConj_pow_eq_cFib (c n : ℕ) (hn : 1 ≤ n) :
    (metallicConj c) ^ n = (cFib c n : ℝ) * metallicConj c + (cFib c (n - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa using metallicConj_pow_succ_eq_cFib c k

lemma metallicMean_pow_add_conj_pow (c : ℕ) :
    ∀ n : ℕ, (metallicMean c) ^ n + (metallicConj c) ^ n = (cLucas c n : ℝ)
  | 0 => by simp [cLucas]; norm_num
  | 1 => by simp [cLucas, metallicMean_add_conj]
  | n + 2 => by
    have ih1 := metallicMean_pow_add_conj_pow c (n + 1)
    have ih2 := metallicMean_pow_add_conj_pow c n
    have h1 : (metallicMean c) ^ (n + 2) =
        (c : ℝ) * (metallicMean c) ^ (n + 1) + (metallicMean c) ^ n := by
      have : (metallicMean c) ^ (n + 2) = (metallicMean c) ^ n * (metallicMean c) ^ 2 := by ring
      rw [this, metallicMean_sq]; ring
    have h2 : (metallicConj c) ^ (n + 2) =
        (c : ℝ) * (metallicConj c) ^ (n + 1) + (metallicConj c) ^ n := by
      have : (metallicConj c) ^ (n + 2) = (metallicConj c) ^ n * (metallicConj c) ^ 2 := by ring
      rw [this, metallicConj_sq]; ring
    rw [h1, h2]
    simp only [cLucas, Nat.cast_add, Nat.cast_mul]
    nlinarith

lemma metallicConj_pow_eq (c : ℕ) (hc : 1 ≤ c) (n : ℕ) :
    (metallicConj c) ^ n = (-1 : ℝ) ^ n * ((metallicMean c) ^ n)⁻¹ := by
  rw [metallicConj_eq_neg_inv c hc, neg_eq_neg_one_mul, mul_pow, inv_pow]

lemma metallicMean_pow_odd (c : ℕ) (hc : 1 ≤ c) (m : ℕ) (hm : m % 2 = 1) :
    (metallicMean c) ^ m = (cLucas c m : ℝ) + ((metallicMean c) ^ m)⁻¹ := by
  have h := metallicMean_pow_add_conj_pow c m
  rw [metallicConj_pow_eq c hc m] at h
  have hneg : (-1 : ℝ) ^ m = -1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    simp [pow_add, pow_mul]
  rw [hneg] at h
  linarith

lemma metallicMean_pow_even (c : ℕ) (hc : 1 ≤ c) (m : ℕ) (hm : m % 2 = 0) :
    (metallicMean c) ^ m = (cLucas c m : ℝ) - ((metallicMean c) ^ m)⁻¹ := by
  have h := metallicMean_pow_add_conj_pow c m
  rw [metallicConj_pow_eq c hc m] at h
  have hpos : (-1 : ℝ) ^ m = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    simp [pow_mul]
  rw [hpos] at h
  linarith

/-! ### Irrationality of `metallicMean c` and its positive powers -/

lemma not_sq_sq_add_four (c : ℕ) (hc : 1 ≤ c) :
    ∀ k : ℕ, k ^ 2 ≠ c ^ 2 + 4 := by
  intro k hk
  by_cases hc1 : c = 1
  · subst hc1
    have : k ≤ 2 ∨ k ≥ 3 := by omega
    rcases this with h | h <;> nlinarith
  · have hc2 : 2 ≤ c := by omega
    have hlt1 : c ^ 2 < k ^ 2 := by omega
    have hlt2 : k ^ 2 < (c + 1) ^ 2 := by nlinarith
    have h1 : c < k := by nlinarith
    have h2 : k < c + 1 := by nlinarith
    omega

lemma metallicMean_not_rat (c : ℕ) (hc : 1 ≤ c) (a b : ℤ) (hb : b ≠ 0) :
    (a : ℝ) + (b : ℝ) * metallicMean c ≠ 0 := by
  intro h
  have hsqrt : (2 * (a : ℝ) + (b : ℝ) * (c : ℝ)) = -(b : ℝ) * Real.sqrt ((c : ℝ) ^ 2 + 4) := by
    unfold metallicMean at h
    linarith
  have hsq_real : (2 * (a : ℝ) + (b : ℝ) * (c : ℝ)) ^ 2 = (b : ℝ) ^ 2 * ((c : ℝ) ^ 2 + 4) := by
    calc (2 * (a : ℝ) + (b : ℝ) * (c : ℝ)) ^ 2
        = (-(b : ℝ) * Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 := by rw [hsqrt]
      _ = (b : ℝ) ^ 2 * (Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 := by ring
      _ = (b : ℝ) ^ 2 * ((c : ℝ) ^ 2 + 4) := by rw [Real.sq_sqrt (by positivity)]
  have hsq_int : (2 * a + b * (c : ℤ)) ^ 2 = b ^ 2 * ((c : ℤ) ^ 2 + 4) := by
    exact_mod_cast hsq_real
  set p : ℕ := (2 * a + b * (c : ℤ)).natAbs
  set q : ℕ := b.natAbs
  have hq_pos : 0 < q := Int.natAbs_pos.mpr hb
  have hpq : p ^ 2 = q ^ 2 * (c ^ 2 + 4) := by
    have h1 : ((p : ℤ)) ^ 2 = (2 * a + b * (c : ℤ)) ^ 2 := Int.natAbs_sq _
    have h2 : ((q : ℤ)) ^ 2 = b ^ 2 := Int.natAbs_sq _
    have h3 : ((p ^ 2 : ℕ) : ℤ) = ((q ^ 2 * (c ^ 2 + 4) : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2]
      exact hsq_int
    exact_mod_cast h3
  have hdvd : q ^ 2 ∣ p ^ 2 := ⟨c ^ 2 + 4, hpq⟩
  have hq_dvd_p : q ∣ p := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
  obtain ⟨k, hk⟩ := hq_dvd_p
  have hk_sq : k ^ 2 = c ^ 2 + 4 := by
    have hq2_pos : 0 < q ^ 2 := by positivity
    have : q ^ 2 * k ^ 2 = q ^ 2 * (c ^ 2 + 4) := by
      calc q ^ 2 * k ^ 2 = (q * k) ^ 2 := by ring
        _ = p ^ 2 := by rw [← hk]
        _ = q ^ 2 * (c ^ 2 + 4) := hpq
    exact Nat.eq_of_mul_eq_mul_left hq2_pos this
  exact not_sq_sq_add_four c hc k hk_sq

lemma metallicMean_pow_not_rat (c : ℕ) (hc : 1 ≤ c) (d : ℕ) (hd : 1 ≤ d)
    (a b : ℤ) (hb : b ≠ 0) :
    (a : ℝ) + (b : ℝ) * (metallicMean c) ^ d ≠ 0 := by
  rw [metallicMean_pow_eq_cFib c d hd]
  have h1 : (a : ℝ) + (b : ℝ) * ((cFib c d : ℝ) * metallicMean c + (cFib c (d - 1) : ℝ)) =
      (((a + b * (cFib c (d - 1) : ℤ)) : ℤ) : ℝ) +
      (((b * (cFib c d : ℤ)) : ℤ) : ℝ) * metallicMean c := by
    push_cast; ring
  rw [h1]
  apply metallicMean_not_rat c hc
  have hPd : 1 ≤ cFib c d := cFib_pos c hc d hd
  exact mul_ne_zero hb (by omega)

lemma inBeattyRow_iff_strict (c N m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    inBeattyRow c N m ↔ ∃ k : ℕ, 1 ≤ k ∧
      (N : ℝ) < (k : ℝ) * (metallicMean c) ^ m ∧ (k : ℝ) * (metallicMean c) ^ m < (N : ℝ) + 1 := by
  have hx_nonneg : 0 ≤ metallicMean c := le_of_lt (metallicMean_pos c hc)
  constructor
  · rintro ⟨k, hk, hfl⟩
    have hkn : 0 ≤ (k : ℝ) * (metallicMean c) ^ m :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx_nonneg m)
    refine ⟨k, hk, ?_, ?_⟩
    · have hle : (N : ℝ) ≤ (k : ℝ) * (metallicMean c) ^ m := by
        rw [← hfl]
        exact Nat.floor_le hkn
      have hne : (N : ℝ) ≠ (k : ℝ) * (metallicMean c) ^ m := by
        intro heq
        have h0 : ((-(N : ℤ) : ℤ) : ℝ) + ((k : ℤ) : ℝ) * (metallicMean c) ^ m = 0 := by
          push_cast; linarith
        exact metallicMean_pow_not_rat c hc m hm (-(N : ℤ)) (k : ℤ) (by omega) h0
      exact lt_of_le_of_ne hle hne
    · rw [← hfl]
      exact Nat.lt_floor_add_one _
  · rintro ⟨k, hk, hlt1, hlt2⟩
    have hkn : 0 ≤ (k : ℝ) * (metallicMean c) ^ m :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx_nonneg m)
    refine ⟨k, hk, ?_⟩
    exact (Nat.floor_eq_iff hkn).mpr ⟨le_of_lt hlt1, hlt2⟩

/-! ### Finiteness bound for `rowFinset` -/

lemma metallicMean_pow_bound (c : ℕ) (hc : 1 ≤ c) (N m : ℕ) (hm : 2 * N + 2 < m) :
    (N : ℝ) + 1 < (metallicMean c) ^ m := by
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hx2 : 2 < (metallicMean c) ^ 2 := metallicMean_sq_gt_two c hc
  have h2pow : (N : ℝ) + 1 < (2 : ℝ) ^ (N + 1) := by
    have hnat : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hpow1 : (2 : ℝ) ^ (N + 1) < ((metallicMean c) ^ 2) ^ (N + 1) :=
    pow_lt_pow_left₀ hx2 (by norm_num) (by omega)
  have hpow2 : ((metallicMean c) ^ 2) ^ (N + 1) = (metallicMean c) ^ (2 * N + 2) := by ring
  have hpow3 : (metallicMean c) ^ (2 * N + 2) < (metallicMean c) ^ m :=
    pow_lt_pow_right₀ hx1 hm
  linarith

lemma mem_rowFinset_iff (c N m : ℕ) (hc : 1 ≤ c) :
    m ∈ rowFinset c N ↔ 1 ≤ m ∧ inBeattyRow c N m := by
  unfold rowFinset
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, _⟩, hrow⟩
    exact ⟨hm1, hrow⟩
  · rintro ⟨hm1, hrow⟩
    refine ⟨⟨hm1, ?_⟩, hrow⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk, _, hlt⟩ := (inBeattyRow_iff_strict c N m hc hm1).mp hrow
    have hbig := metallicMean_pow_bound c hc N m hgt
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_pos : (0 : ℝ) < (metallicMean c) ^ m := pow_pos (metallicMean_pos c hc) m
    nlinarith

/-! ### Theorem 1: Disjointness of consecutive rows -/

theorem consecutive_rows_disjoint (c N m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    ¬(inBeattyRow c N m ∧ inBeattyRow c N (m + 1)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨k, hk, hk_lo, hk_hi⟩ := (inBeattyRow_iff_strict c N m hc hm).mp h1
  obtain ⟨l, hl, hl_lo, hl_hi⟩ := (inBeattyRow_iff_strict c N (m + 1) hc (by omega)).mp h2
  have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
  have hxm_pos : 0 < (metallicMean c) ^ m := pow_pos hx_pos m
  have hxm1_pos : 0 < (metallicMean c) ^ (m + 1) := pow_pos hx_pos (m + 1)
  have hP1_pos : (0 : ℝ) < (cFib c (m + 1) : ℝ) := by
    exact_mod_cast (cFib_pos c hc (m + 1) (by omega))
  have hP0_pos : (0 : ℝ) < (cFib c m : ℝ) := by
    exact_mod_cast (cFib_pos c hc m hm)
  have hsum_one :
      (cFib c (m + 1) : ℝ) / (metallicMean c) ^ m +
      (cFib c m : ℝ) / (metallicMean c) ^ (m + 1) = 1 := by
    have hrec := metallicMean_pow_succ_eq_cFib c m
    field_simp [ne_of_gt hxm_pos, ne_of_gt hxm1_pos]
    have : (metallicMean c) ^ (m + 1) = (metallicMean c) ^ m * metallicMean c := by ring
    nlinarith
  have hineq1_lo : (N : ℝ) * ((cFib c (m + 1) : ℝ) / (metallicMean c) ^ m) <
      (k : ℝ) * (cFib c (m + 1) : ℝ) := by
    have := mul_lt_mul_of_pos_right hk_lo (div_pos hP1_pos hxm_pos)
    have heq : (k : ℝ) * (metallicMean c) ^ m * ((cFib c (m + 1) : ℝ) / (metallicMean c) ^ m) =
        (k : ℝ) * (cFib c (m + 1) : ℝ) := by field_simp [ne_of_gt hxm_pos]
    linarith
  have hineq1_hi : (k : ℝ) * (cFib c (m + 1) : ℝ) <
      ((N : ℝ) + 1) * ((cFib c (m + 1) : ℝ) / (metallicMean c) ^ m) := by
    have := mul_lt_mul_of_pos_right hk_hi (div_pos hP1_pos hxm_pos)
    have heq : (k : ℝ) * (metallicMean c) ^ m * ((cFib c (m + 1) : ℝ) / (metallicMean c) ^ m) =
        (k : ℝ) * (cFib c (m + 1) : ℝ) := by field_simp [ne_of_gt hxm_pos]
    linarith
  have hineq2_lo : (N : ℝ) * ((cFib c m : ℝ) / (metallicMean c) ^ (m + 1)) <
      (l : ℝ) * (cFib c m : ℝ) := by
    have := mul_lt_mul_of_pos_right hl_lo (div_pos hP0_pos hxm1_pos)
    have heq : (l : ℝ) * (metallicMean c) ^ (m + 1) * ((cFib c m : ℝ) / (metallicMean c) ^ (m + 1)) =
        (l : ℝ) * (cFib c m : ℝ) := by field_simp [ne_of_gt hxm1_pos]
    linarith
  have hineq2_hi : (l : ℝ) * (cFib c m : ℝ) <
      ((N : ℝ) + 1) * ((cFib c m : ℝ) / (metallicMean c) ^ (m + 1)) := by
    have := mul_lt_mul_of_pos_right hl_hi (div_pos hP0_pos hxm1_pos)
    have heq : (l : ℝ) * (metallicMean c) ^ (m + 1) * ((cFib c m : ℝ) / (metallicMean c) ^ (m + 1)) =
        (l : ℝ) * (cFib c m : ℝ) := by field_simp [ne_of_gt hxm1_pos]
    linarith
  set M : ℕ := k * cFib c (m + 1) + l * cFib c m
  have hM_cast : (M : ℝ) = (k : ℝ) * (cFib c (m + 1) : ℝ) + (l : ℝ) * (cFib c m : ℝ) := by
    push_cast [M]; ring
  have hM_lo : (N : ℝ) < (M : ℝ) := by nlinarith
  have hM_hi : (M : ℝ) < (N : ℝ) + 1 := by nlinarith
  have h1_nat : N < M := by exact_mod_cast hM_lo
  have h2_nat : M < N + 1 := by exact_mod_cast hM_hi
  omega

/-! ### Theorem 2: Universal Conjugate Gap Lemma in `ℤ[x_c]` -/

theorem conjugate_gap_lemma (c : ℕ) (hc : 1 ≤ c) (a b : ℤ) (hb : b ≠ 0)
    (hsmall : |(a : ℝ) + (b : ℝ) * metallicMean c| < 1) :
    metallicMean c ≤ |(a : ℝ) + (b : ℝ) * metallicConj c| ∧
    (¬((a = -(c : ℤ) ∧ b = 1) ∨ (a = (c : ℤ) ∧ b = -1)) →
      metallicMean c + 1 ≤ |(a : ℝ) + (b : ℝ) * metallicConj c|) := by
  have hpos : ∀ a' b' : ℤ, 1 ≤ b' → |(a' : ℝ) + (b' : ℝ) * metallicMean c| < 1 →
      metallicMean c ≤ |(a' : ℝ) + (b' : ℝ) * metallicConj c| ∧
      (¬(a' = -(c : ℤ) ∧ b' = 1) →
        metallicMean c + 1 ≤ |(a' : ℝ) + (b' : ℝ) * metallicConj c|) := by
    intro a' b' hb' hsm'
    have hlo' : -1 < (a' : ℝ) + (b' : ℝ) * metallicMean c := (abs_lt.mp hsm').1
    have hhi' : (a' : ℝ) + (b' : ℝ) * metallicMean c < 1 := (abs_lt.mp hsm').2
    by_cases hb1 : b' = 1
    · have hlo1 : -1 < (a' : ℝ) + metallicMean c := by simpa [hb1] using hlo'
      have hhi1 : (a' : ℝ) + metallicMean c < 1 := by simpa [hb1] using hhi'
      have hxc : (c : ℝ) < metallicMean c := metallicMean_gt_c c
      have hxc1 : metallicMean c < (c : ℝ) + 1 := metallicMean_lt_c_add_one c hc
      have ha_lo : ((-(c : ℤ) - 2 : ℤ) : ℝ) < (a' : ℝ) := by push_cast; linarith
      have ha_hi : (a' : ℝ) < ((1 - (c : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      have ha_lo_z : -(c : ℤ) - 2 < a' := by exact_mod_cast ha_lo
      have ha_hi_z : a' < 1 - (c : ℤ) := by exact_mod_cast ha_hi
      have ha_cases : a' = -(c : ℤ) ∨ a' = -(c : ℤ) - 1 := by omega
      have hadd := metallicMean_add_conj c
      have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
      rcases ha_cases with ha_eq | ha_eq
      · constructor
        · have heq : (a' : ℝ) + (b' : ℝ) * metallicConj c = -metallicMean c := by
            rw [ha_eq, hb1]; push_cast; linarith
          rw [heq, abs_neg, abs_of_pos hx_pos]
        · intro hne; exact absurd ⟨ha_eq, hb1⟩ hne
      · have heq : (a' : ℝ) + (b' : ℝ) * metallicConj c = -(metallicMean c + 1) := by
          rw [ha_eq, hb1]; push_cast; linarith
        have habs : |(a' : ℝ) + (b' : ℝ) * metallicConj c| = metallicMean c + 1 := by
          rw [heq, abs_neg, abs_of_pos (by linarith)]
        exact ⟨by linarith, fun _ => le_of_eq habs.symm⟩
    · have hb2 : (2 : ℝ) ≤ (b' : ℝ) := by
        have : (2 : ℤ) ≤ b' := by omega
        exact_mod_cast this
      have hsub := metallicMean_sub_conj c
      have hsq : (Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 = (c : ℝ) ^ 2 + 4 :=
        Real.sq_sqrt (by positivity)
      have hsqrt_pos : 0 < Real.sqrt ((c : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (sq_add_four_pos c)
      have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hkey : metallicMean c + 1 < 2 * Real.sqrt ((c : ℝ) ^ 2 + 4) - 1 := by
        unfold metallicMean
        have h9 : ((c : ℝ) + 4) ^ 2 < (3 * Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 := by
          have : (3 * Real.sqrt ((c : ℝ) ^ 2 + 4)) ^ 2 = 9 * ((c : ℝ) ^ 2 + 4) := by nlinarith
          rw [this]; nlinarith
        have h3 : (c : ℝ) + 4 < 3 * Real.sqrt ((c : ℝ) ^ 2 + 4) := by nlinarith
        linarith
      have hneg_val : -((a' : ℝ) + (b' : ℝ) * metallicConj c) > metallicMean c + 1 := by
        have : -((a' : ℝ) + (b' : ℝ) * metallicConj c) =
            (b' : ℝ) * (metallicMean c - metallicConj c) - ((a' : ℝ) + (b' : ℝ) * metallicMean c) := by
          ring
        rw [this, hsub]
        nlinarith
      have habs : metallicMean c + 1 < |(a' : ℝ) + (b' : ℝ) * metallicConj c| := by
        have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
        have hlt0 : (a' : ℝ) + (b' : ℝ) * metallicConj c < 0 := by linarith
        rw [abs_of_neg hlt0]
        exact hneg_val
      exact ⟨by linarith, fun _ => le_of_lt habs⟩
  by_cases hb_pos : 1 ≤ b
  · have ⟨h1, h2⟩ := hpos a b hb_pos hsmall
    exact ⟨h1, fun hne => h2 (fun h => hne (Or.inl h))⟩
  · have hb_neg : 1 ≤ -b := by omega
    have hsm_neg : |((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * metallicMean c| < 1 := by
      have : ((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * metallicMean c =
          -((a : ℝ) + (b : ℝ) * metallicMean c) := by push_cast; ring
      rw [this, abs_neg]
      exact hsmall
    have ⟨h1, h2⟩ := hpos (-a) (-b) hb_neg hsm_neg
    have habs_eq : |((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * metallicConj c| =
        |(a : ℝ) + (b : ℝ) * metallicConj c| := by
      have : ((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * metallicConj c =
          -((a : ℝ) + (b : ℝ) * metallicConj c) := by push_cast; ring
      rw [this, abs_neg]
    rw [habs_eq] at h1 h2
    refine ⟨h1, fun hne => h2 ?_⟩
    rintro ⟨ha', hb'⟩
    exact hne (Or.inr ⟨by omega, by omega⟩)

/-! ### Theorem 3: Exact row set and multiplicity of odd-indexed `c`-Lucas numbers -/

lemma metallicMean_inv_add_pow_lt_one (c m : ℕ) (hc : 1 ≤ c) (hm : 3 ≤ m) :
    (metallicMean c)⁻¹ + ((metallicMean c) ^ m)⁻¹ < 1 := by
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
  have hpow3 : (metallicMean c) ^ 3 ≤ (metallicMean c) ^ m :=
    pow_le_pow_right₀ (le_of_lt hx1) hm
  have hinv_le : ((metallicMean c) ^ m)⁻¹ ≤ ((metallicMean c) ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hx_pos 3) hpow3
  have hsq := metallicMean_sq c
  have hcube : (metallicMean c) ^ 3 = (c : ℝ) * (metallicMean c) ^ 2 + metallicMean c := by
    calc (metallicMean c) ^ 3 = metallicMean c * (metallicMean c) ^ 2 := by ring
      _ = metallicMean c * ((c : ℝ) * metallicMean c + 1) := by rw [hsq]
      _ = (c : ℝ) * (metallicMean c) ^ 2 + metallicMean c := by ring
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hlt : (metallicMean c) ^ 2 + 1 < (metallicMean c) ^ 3 := by
    have : (metallicMean c) ^ 3 - (metallicMean c) ^ 2 - 1 =
        ((c : ℝ) - 1) * (metallicMean c) ^ 2 + (metallicMean c - 1) := by linarith
    have hsq_pos : 0 < (metallicMean c) ^ 2 := sq_pos_of_pos hx_pos
    nlinarith
  have hinv3 : (metallicMean c)⁻¹ + ((metallicMean c) ^ 3)⁻¹ < 1 := by
    have hx3_pos : 0 < (metallicMean c) ^ 3 := pow_pos hx_pos 3
    have hdiff : 0 < 1 - ((metallicMean c)⁻¹ + ((metallicMean c) ^ 3)⁻¹) := by
      have : 1 - ((metallicMean c)⁻¹ + ((metallicMean c) ^ 3)⁻¹) =
          ((metallicMean c) ^ 3 - (metallicMean c) ^ 2 - 1) / (metallicMean c) ^ 3 := by
        field_simp [ne_of_gt hx_pos]
        ring
      rw [this]
      exact div_pos (by linarith) hx3_pos
    linarith
  linarith

theorem odd_cLucas_rowSet_iff (c m i : ℕ) (hc : 1 ≤ c) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1)
    (hi : 1 ≤ i) :
    inBeattyRow c (cLucas c m) i ↔ (i % 2 = 1 ∧ 2 * i + 1 ≤ m) ∨ i = m := by
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
  have hQm : (cLucas c m : ℝ) = (metallicMean c) ^ m - ((metallicMean c) ^ m)⁻¹ := by
    linarith [metallicMean_pow_odd c hc m hmodd]
  rw [inBeattyRow_iff_strict c (cLucas c m) i hc hi]
  constructor
  · rintro ⟨k, hk, hlo, hhi⟩
    by_cases him : i = m
    · exact Or.inr him
    · by_cases hgt : m < i
      · exfalso
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hxi : (metallicMean c) ^ (m + 1) ≤ (metallicMean c) ^ i :=
          pow_le_pow_right₀ (le_of_lt hx1) (by omega)
        have hxm1 : (metallicMean c) ^ (m + 1) = (metallicMean c) ^ m * metallicMean c := by ring
        have hsq := metallicMean_sq c
        have hdiff_ge : (1 : ℝ) ≤ (metallicMean c) ^ m * (metallicMean c - 1) := by
          have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
          have hx2_le_xm : (metallicMean c) ^ 2 ≤ (metallicMean c) ^ m :=
            pow_le_pow_right₀ (le_of_lt hx1) (by omega)
          have hstep : (metallicMean c) ^ 2 * (metallicMean c - 1) =
              ((c : ℝ) ^ 2 - (c : ℝ) + 1) * metallicMean c + ((c : ℝ) - 1) := by nlinarith
          have hstep2 : 1 < (metallicMean c) ^ 2 * (metallicMean c - 1) := by
            rw [hstep]; nlinarith
          have hstep3 : (metallicMean c) ^ 2 * (metallicMean c - 1) ≤
              (metallicMean c) ^ m * (metallicMean c - 1) :=
            mul_le_mul_of_nonneg_right hx2_le_xm (by linarith)
          linarith
        have hinv_pos : 0 < ((metallicMean c) ^ m)⁻¹ := inv_pos.mpr (pow_pos hx_pos m)
        nlinarith
      · have hlt : i < m := by omega
        by_cases hieven : i % 2 = 0
        · exfalso
          have hd_odd : (m - i) % 2 = 1 := by omega
          have hmi_pow := metallicMean_pow_odd c hc (m - i) hd_odd
          have hxi_pos : 0 < (metallicMean c) ^ i := pow_pos hx_pos i
          have hsplit : (metallicMean c) ^ m = (metallicMean c) ^ (m - i) * (metallicMean c) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          have hQ_eq : (cLucas c m : ℝ) =
              (cLucas c (m - i) : ℝ) * (metallicMean c) ^ i +
              ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i -
              ((metallicMean c) ^ m)⁻¹ := by
            have hmul : (metallicMean c) ^ (m - i) * (metallicMean c) ^ i =
                ((cLucas c (m - i) : ℝ) + ((metallicMean c) ^ (m - i))⁻¹) * (metallicMean c) ^ i :=
              congrArg (· * (metallicMean c) ^ i) hmi_pow
            linarith
          have hpos_err : 0 < ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i -
              ((metallicMean c) ^ m)⁻¹ := by
            have h1 : ((metallicMean c) ^ m)⁻¹ =
                ((metallicMean c) ^ (m - i))⁻¹ * ((metallicMean c) ^ i)⁻¹ := by
              rw [hsplit, mul_inv]
            rw [h1]
            have hinv_lt : ((metallicMean c) ^ i)⁻¹ < (metallicMean c) ^ i := by
              have hgt1 : 1 < (metallicMean c) ^ i := one_lt_pow₀ hx1 (by omega)
              have hlt1 : ((metallicMean c) ^ i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
              linarith
            have hmi_pos : 0 < ((metallicMean c) ^ (m - i))⁻¹ := inv_pos.mpr (pow_pos hx_pos (m - i))
            nlinarith
          have hk_gt : (cLucas c (m - i) : ℝ) < (k : ℝ) := by
            have : (cLucas c (m - i) : ℝ) * (metallicMean c) ^ i < (k : ℝ) * (metallicMean c) ^ i := by
              linarith
            exact lt_of_mul_lt_mul_right this (le_of_lt hxi_pos)
          have hk_ge : cLucas c (m - i) + 1 ≤ k := by
            have : cLucas c (m - i) < k := by exact_mod_cast hk_gt
            omega
          have hi2 : 2 ≤ i := by omega
          have hxi_ge_x2 : (metallicMean c) ^ 2 ≤ (metallicMean c) ^ i :=
            pow_le_pow_right₀ (le_of_lt hx1) hi2
          have hinv_mi : ((metallicMean c) ^ (m - i))⁻¹ ≤ (metallicMean c)⁻¹ := by
            have hle : metallicMean c ≤ (metallicMean c) ^ (m - i) := by
              simpa using pow_le_pow_right₀ (le_of_lt hx1) (by omega : 1 ≤ m - i)
            exact inv_anti₀ hx_pos hle
          have hmain : 1 ≤ (metallicMean c) ^ i * (1 - ((metallicMean c) ^ (m - i))⁻¹) := by
            have hstep1 : 1 - (metallicMean c)⁻¹ ≤ 1 - ((metallicMean c) ^ (m - i))⁻¹ := by linarith
            have hstep2 : (metallicMean c) ^ 2 * (1 - (metallicMean c)⁻¹) ≤
                (metallicMean c) ^ i * (1 - (metallicMean c)⁻¹) :=
              mul_le_mul_of_nonneg_right hxi_ge_x2 (by
                have : (metallicMean c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
                linarith)
            have hstep3 : (metallicMean c) ^ i * (1 - (metallicMean c)⁻¹) ≤
                (metallicMean c) ^ i * (1 - ((metallicMean c) ^ (m - i))⁻¹) :=
              mul_le_mul_of_nonneg_left hstep1 (le_of_lt hxi_pos)
            have hcalc : (metallicMean c) ^ 2 * (1 - (metallicMean c)⁻¹) =
                (metallicMean c) ^ 2 - metallicMean c := by
              field_simp [ne_of_gt hx_pos]
            have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            have hsq := metallicMean_sq c
            have hge1 : 1 ≤ (metallicMean c) ^ 2 - metallicMean c := by nlinarith
            linarith
          have hinv_m_pos : 0 < ((metallicMean c) ^ m)⁻¹ := inv_pos.mpr (pow_pos hx_pos m)
          have hk_ge_r : (cLucas c (m - i) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
          nlinarith
        · left
          have hiodd : i % 2 = 1 := by omega
          refine ⟨hiodd, ?_⟩
          by_contra hbig
          push Not at hbig
          have hmi_even : (m - i) % 2 = 0 := by omega
          have hmi_pow := metallicMean_pow_even c hc (m - i) hmi_even
          have hxi_pos : 0 < (metallicMean c) ^ i := pow_pos hx_pos i
          have hsplit : (metallicMean c) ^ m = (metallicMean c) ^ (m - i) * (metallicMean c) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          have hQ_eq : (cLucas c m : ℝ) =
              (cLucas c (m - i) : ℝ) * (metallicMean c) ^ i -
              ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i -
              ((metallicMean c) ^ m)⁻¹ := by
            have hmul : (metallicMean c) ^ (m - i) * (metallicMean c) ^ i =
                ((cLucas c (m - i) : ℝ) - ((metallicMean c) ^ (m - i))⁻¹) * (metallicMean c) ^ i :=
              congrArg (· * (metallicMean c) ^ i) hmi_pow
            linarith
          have h2i_sub_m : 1 ≤ 2 * i - m := by omega
          have herr_gt_1 : 1 < ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i +
              ((metallicMean c) ^ m)⁻¹ := by
            have hpow_eq : ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i =
                (metallicMean c) ^ (2 * i - m) := by
              have hmi_pos : 0 < (metallicMean c) ^ (m - i) := pow_pos hx_pos (m - i)
              rw [inv_mul_eq_div, div_eq_iff (ne_of_gt hmi_pos), ← pow_add]
              congr 1; omega
            rw [hpow_eq]
            have hge_x : metallicMean c ≤ (metallicMean c) ^ (2 * i - m) := by
              simpa using pow_le_pow_right₀ (le_of_lt hx1) h2i_sub_m
            have hinv_m_pos : 0 < ((metallicMean c) ^ m)⁻¹ := inv_pos.mpr (pow_pos hx_pos m)
            linarith
          have hk_lt : (k : ℝ) < (cLucas c (m - i) : ℝ) := by
            have : (k : ℝ) * (metallicMean c) ^ i < (cLucas c (m - i) : ℝ) * (metallicMean c) ^ i := by
              linarith
            exact lt_of_mul_lt_mul_right this (le_of_lt hxi_pos)
          have hk_le : k + 1 ≤ cLucas c (m - i) := by
            have : k < cLucas c (m - i) := by exact_mod_cast hk_lt
            omega
          have herr_lt_xi : ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i +
              ((metallicMean c) ^ m)⁻¹ < (metallicMean c) ^ i := by
            have h1 : ((metallicMean c) ^ (m - i))⁻¹ ≤ (metallicMean c)⁻¹ :=
              inv_anti₀ hx_pos (by simpa using pow_le_pow_right₀ (le_of_lt hx1) (by omega : 1 ≤ m - i))
            have h2 : ((metallicMean c) ^ m)⁻¹ < ((metallicMean c) ^ m)⁻¹ * (metallicMean c) ^ i := by
              have hinv_m_pos : 0 < ((metallicMean c) ^ m)⁻¹ := inv_pos.mpr (pow_pos hx_pos m)
              have hgt1 : 1 < (metallicMean c) ^ i := one_lt_pow₀ hx1 (by omega)
              nlinarith
            have h3 := metallicMean_inv_add_pow_lt_one c m hc hm3
            nlinarith
          have hk_le_r : (k : ℝ) + 1 ≤ (cLucas c (m - i) : ℝ) := by exact_mod_cast hk_le
          nlinarith
  · rintro (⟨hiodd, h2i⟩ | him)
    · have hlt : i < m := by omega
      have hmi_even : (m - i) % 2 = 0 := by omega
      have hmi_pow := metallicMean_pow_even c hc (m - i) hmi_even
      have hsplit : (metallicMean c) ^ m = (metallicMean c) ^ (m - i) * (metallicMean c) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      have hQ_eq : (cLucas c m : ℝ) =
          (cLucas c (m - i) : ℝ) * (metallicMean c) ^ i -
          ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i -
          ((metallicMean c) ^ m)⁻¹ := by
        have hmul : (metallicMean c) ^ (m - i) * (metallicMean c) ^ i =
            ((cLucas c (m - i) : ℝ) - ((metallicMean c) ^ (m - i))⁻¹) * (metallicMean c) ^ i :=
          congrArg (· * (metallicMean c) ^ i) hmi_pow
        linarith
      have hQmi_pos : 1 ≤ cLucas c (m - i) := by
        have hgt : (0 : ℝ) < (cLucas c (m - i) : ℝ) := by
          have : (0 : ℝ) < (metallicMean c) ^ (m - i) + ((metallicMean c) ^ (m - i))⁻¹ := by
            positivity
          linarith
        have : 0 < cLucas c (m - i) := by exact_mod_cast hgt
        omega
      refine ⟨cLucas c (m - i), hQmi_pos, ?_, ?_⟩
      · have hpos1 : 0 < ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i := by positivity
        have hpos2 : 0 < ((metallicMean c) ^ m)⁻¹ := by positivity
        linarith
      · have hm2i : 1 ≤ m - 2 * i := by omega
        have hpow_eq : ((metallicMean c) ^ (m - i))⁻¹ * (metallicMean c) ^ i =
            ((metallicMean c) ^ (m - 2 * i))⁻¹ := by
          have hmi_pos : 0 < (metallicMean c) ^ (m - i) := pow_pos hx_pos (m - i)
          have hm2i_pos : 0 < (metallicMean c) ^ (m - 2 * i) := pow_pos hx_pos (m - 2 * i)
          field_simp [ne_of_gt hmi_pos, ne_of_gt hm2i_pos]
          rw [← pow_add]
          congr 1; omega
        rw [hQ_eq, hpow_eq]
        have hinv_le : ((metallicMean c) ^ (m - 2 * i))⁻¹ ≤ (metallicMean c)⁻¹ :=
          inv_anti₀ hx_pos (by simpa using pow_le_pow_right₀ (le_of_lt hx1) hm2i)
        have hsum_lt := metallicMean_inv_add_pow_lt_one c m hc hm3
        linarith
    · subst him
      refine ⟨1, le_refl 1, ?_, ?_⟩
      · simp only [Nat.cast_one, one_mul]
        have hinv_pos : 0 < ((metallicMean c) ^ i)⁻¹ := inv_pos.mpr (pow_pos hx_pos i)
        linarith
      · simp only [Nat.cast_one, one_mul]
        have hinv_lt : ((metallicMean c) ^ i)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx1 (by omega))
        linarith

theorem odd_cLucas_occCount (c m : ℕ) (hc : 1 ≤ c) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    occCount c (cLucas c m) = (m + 1) / 4 + 1 := by
  unfold occCount
  set S : Finset ℕ := ((Finset.range ((m + 1) / 4)).image (fun t => 2 * t + 1)) ∪ {m}
  have hS_eq : rowFinset c (cLucas c m) = S := by
    ext i
    rw [mem_rowFinset_iff c (cLucas c m) i hc]
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi1, hrow⟩
      rw [odd_cLucas_rowSet_iff c m i hc hm3 hmodd hi1] at hrow
      rcases hrow with ⟨hiodd, h2i⟩ | him
      · left
        refine ⟨i / 2, ?_, ?_⟩ <;> omega
      · right; exact him
    · rintro (⟨t, ht, rfl⟩ | him)
      · refine ⟨by omega, ?_⟩
        rw [odd_cLucas_rowSet_iff c m (2 * t + 1) hc hm3 hmodd (by omega)]
        left; omega
      · rw [him]
        refine ⟨by omega, ?_⟩
        rw [odd_cLucas_rowSet_iff c m m hc hm3 hmodd (by omega)]
        right; rfl
  rw [hS_eq]
  have hdisj : Disjoint ((Finset.range ((m + 1) / 4)).image (fun t => 2 * t + 1)) {m} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro t ht heq
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hinj : Function.Injective (fun t : ℕ => 2 * t + 1) := by
    intro x y hxy
    dsimp at hxy
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem cLucas_4v_sub_5_occCount (c v : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v) :
    occCount c (cLucas c (4 * v - 5)) = v := by
  have hm3 : 3 ≤ 4 * v - 5 := by omega
  have hmodd : (4 * v - 5) % 2 = 1 := by omega
  rw [odd_cLucas_occCount c (4 * v - 5) hc hm3 hmodd]
  omega

/-! ### Helper: Extracting two largest elements with no consecutive elements -/

lemma exists_top_two_of_no_consec (S : Finset ℕ) (v : ℕ) (hv : 2 ≤ v)
    (hcard : v ≤ S.card) (hpos : ∀ m ∈ S, 1 ≤ m)
    (hnoconsec : ∀ m ∈ S, m + 1 ∉ S) :
    ∃ i j : ℕ, i ∈ S ∧ j ∈ S ∧ 2 * v - 3 ≤ i ∧ i + 2 ≤ j := by
  set L : List ℕ := S.sort (· ≤ ·)
  have hlen : v ≤ L.length := by simpa [L, Finset.length_sort] using hcard
  have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hmem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
  have hlt_get : ∀ p q (hp : p < L.length) (hq : q < L.length), p < q → L[p] < L[q] := by
    intro p q hp hq hpq
    have hle : L[p] ≤ L[q] := List.pairwise_iff_getElem.mp hsorted p q hp hq hpq
    have hne : L[p] ≠ L[q] := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨p, hp⟩ : Fin L.length) = ⟨q, hq⟩ := hinj heq
      have hpq_eq : p = q := congrArg Fin.val hfin
      omega
    exact lt_of_le_of_ne hle hne
  have hstep : ∀ idx (hidx : idx < L.length), 2 * idx + 1 ≤ L[idx] := by
    intro idx
    induction idx with
    | zero =>
      intro h0
      exact hpos L[0] (hmem _ (List.getElem_mem h0))
    | succ k ih =>
      intro hk1
      have hk : k < L.length := by omega
      have hprev := ih hk
      have hlt : L[k] < L[k + 1] := hlt_get k (k + 1) hk hk1 (by omega)
      have hne : L[k] + 1 ≠ L[k + 1] := by
        intro heq
        have hm1 : L[k] ∈ S := hmem _ (List.getElem_mem hk)
        have hm2 : L[k + 1] ∈ S := hmem _ (List.getElem_mem hk1)
        rw [← heq] at hm2
        exact hnoconsec L[k] hm1 hm2
      omega
  have hi_lt : v - 2 < L.length := by omega
  have hj_lt : v - 1 < L.length := by omega
  refine ⟨L[v - 2], L[v - 1],
    hmem _ (List.getElem_mem hi_lt),
    hmem _ (List.getElem_mem hj_lt), ?_, ?_⟩
  · have := hstep (v - 2) hi_lt
    omega
  · have hlt : L[v - 2] < L[v - 1] := hlt_get (v - 2) (v - 1) hi_lt hj_lt (by omega)
    have hne : L[v - 2] + 1 ≠ L[v - 1] := by
      intro heq
      have hm1 : L[v - 2] ∈ S := hmem _ (List.getElem_mem hi_lt)
      have hm2 : L[v - 1] ∈ S := hmem _ (List.getElem_mem hj_lt)
      rw [← heq] at hm2
      exact hnoconsec L[v - 2] hm1 hm2
    omega

/-! ### Theorem 4: Sharp Lower Bound `v ≤ a_c(N) → x_c^{4v-5} < N + 1` and `Q_{4v-5}(c) ≤ N` -/

/-- Helper lemma: ruling out the opposite-parity unit case `i = 2v - 3` (odd), `j` even,
`j - i ≥ 3`, with `kj x^j - ki x^i = ± x⁻¹`. -/
lemma opposite_parity_unit_impossible (c N i j ki kj : ℕ) (hc : 1 ≤ c)
    (hi_odd : i % 2 = 1) (hj_even : j % 2 = 0) (hd3 : i + 3 ≤ j)
    (hki_hi : (ki : ℝ) * (metallicMean c) ^ i < (N : ℝ) + 1)
    (hkj_lo : (N : ℝ) < (kj : ℝ) * (metallicMean c) ^ j)
    (hkj : 1 ≤ kj) (hki : 1 ≤ ki)
    (hunit : (kj : ℝ) * (metallicMean c) ^ j - (ki : ℝ) * (metallicMean c) ^ i = -((metallicMean c)⁻¹))
    (hconj : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ + (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ = metallicMean c) :
    False := by
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
  have hxi_pos : 0 < (metallicMean c) ^ i := pow_pos hx_pos i
  have hxj_pos : 0 < (metallicMean c) ^ j := pow_pos hx_pos j
  have hki_gt_kj : (kj : ℝ) * (metallicMean c) ^ j < (ki : ℝ) * (metallicMean c) ^ i := by
    have : 0 < (metallicMean c)⁻¹ := inv_pos.mpr hx_pos
    linarith
  have hki_inv_gt : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ * (metallicMean c) ^ (2 * (j - i)) <
      (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
    have h2i_pos : 0 < (metallicMean c) ^ (2 * i) := pow_pos hx_pos (2 * i)
    have h1 := mul_lt_mul_of_pos_right hki_gt_kj (inv_pos.mpr h2i_pos)
    have hrhs : (ki : ℝ) * (metallicMean c) ^ i * ((metallicMean c) ^ (2 * i))⁻¹ =
        (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
      have : (metallicMean c) ^ (2 * i) = (metallicMean c) ^ i * (metallicMean c) ^ i := by ring
      rw [this]; field_simp [ne_of_gt hxi_pos]
    have hlhs : (kj : ℝ) * (metallicMean c) ^ j * ((metallicMean c) ^ (2 * i))⁻¹ =
        (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ * (metallicMean c) ^ (2 * (j - i)) := by
      field_simp [ne_of_gt hxj_pos, ne_of_gt h2i_pos]
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    linarith
  have hkj_inv_pos : 0 < (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ := by
    have : (0 : ℝ) < (kj : ℝ) := by exact_mod_cast (by omega : 0 < kj)
    positivity
  have hx6_le : (metallicMean c) ^ 6 ≤ (metallicMean c) ^ (2 * (j - i)) :=
    pow_le_pow_right₀ (le_of_lt hx1) (by omega)
  have hkj_x6 : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ * (metallicMean c) ^ 6 < metallicMean c := by
    nlinarith
  have hkj_inv_lt_xinv : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ < (metallicMean c)⁻¹ := by
    have hx6_gt_x2 : (metallicMean c) ^ 2 < (metallicMean c) ^ 6 :=
      pow_lt_pow_right₀ hx1 (by omega)
    have h1 : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ * (metallicMean c) ^ 2 < metallicMean c := by
      nlinarith
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr (pow_pos hx_pos 2))
    have hlhs : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ * (metallicMean c) ^ 2 *
        ((metallicMean c) ^ 2)⁻¹ = (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ := by
      field_simp [ne_of_gt hx_pos]
    have hrhs : metallicMean c * ((metallicMean c) ^ 2)⁻¹ = (metallicMean c)⁻¹ := by
      field_simp [ne_of_gt hx_pos]
    linarith
  have hjeven_pow := metallicMean_pow_even c hc j hj_even
  set M : ℕ := kj * cLucas c j
  have hkj_eq : (kj : ℝ) * (metallicMean c) ^ j =
      (M : ℝ) - (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ := by
    have hmul := congrArg ((kj : ℝ) * ·) hjeven_pow
    simp only [M]; push_cast; linarith
  have hM_gt : (N : ℝ) < (M : ℝ) := by linarith
  have hM_lt : (M : ℝ) < (N : ℝ) + 1 := by linarith
  have h1_nat : N < M := by exact_mod_cast hM_gt
  have h2_nat : M < N + 1 := by exact_mod_cast hM_lt
  omega

lemma abs_signed_sub_le (x y : ℝ) (i j : ℕ) (hx : 0 < x) (hy : 0 < y) :
    |(-1 : ℝ) ^ j * x - (-1 : ℝ) ^ i * y| ≤ x + y := by
  have h1 : |(-1 : ℝ) ^ j * x| = x := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hx]
  have h2 : |(-1 : ℝ) ^ i * y| = y := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hy]
  calc |(-1 : ℝ) ^ j * x - (-1 : ℝ) ^ i * y|
      ≤ |(-1 : ℝ) ^ j * x| + |(-1 : ℝ) ^ i * y| := abs_sub _ _
    _ = x + y := by rw [h1, h2]

theorem metallic_pow_lower_bound (c v N : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v)
    (hocc : v ≤ occCount c N) :
    (metallicMean c) ^ (4 * v - 5) < (N : ℝ) + 1 := by
  have hpos_S : ∀ m ∈ rowFinset c N, 1 ≤ m := fun m hm =>
    ((mem_rowFinset_iff c N m hc).mp hm).1
  have hnoconsec_S : ∀ m ∈ rowFinset c N, m + 1 ∉ rowFinset c N := by
    intro m hm hm1
    have h1 := (mem_rowFinset_iff c N m hc).mp hm
    have h2 := (mem_rowFinset_iff c N (m + 1) hc).mp hm1
    exact consecutive_rows_disjoint c N m hc h1.1 ⟨h1.2, h2.2⟩
  obtain ⟨i, j, hiS, hjS, hi_ge, hj_ge⟩ :=
    exists_top_two_of_no_consec (rowFinset c N) v hv hocc hpos_S hnoconsec_S
  have hi_mem := (mem_rowFinset_iff c N i hc).mp hiS
  have hj_mem := (mem_rowFinset_iff c N j hc).mp hjS
  obtain ⟨ki, hki, hki_lo, hki_hi⟩ := (inBeattyRow_iff_strict c N i hc hi_mem.1).mp hi_mem.2
  obtain ⟨kj, hkj, hkj_lo, hkj_hi⟩ := (inBeattyRow_iff_strict c N j hc hj_mem.1).mp hj_mem.2
  set a : ℤ := (kj : ℤ) * (cFib c (j - 1) : ℤ) - (ki : ℤ) * (cFib c (i - 1) : ℤ)
  set b : ℤ := (kj : ℤ) * (cFib c j : ℤ) - (ki : ℤ) * (cFib c i : ℤ)
  have hα : (a : ℝ) + (b : ℝ) * metallicMean c =
      (kj : ℝ) * (metallicMean c) ^ j - (ki : ℝ) * (metallicMean c) ^ i := by
    rw [metallicMean_pow_eq_cFib c j hj_mem.1, metallicMean_pow_eq_cFib c i hi_mem.1]
    simp only [a, b]; push_cast; ring
  have hσα : (a : ℝ) + (b : ℝ) * metallicConj c =
      (kj : ℝ) * (metallicConj c) ^ j - (ki : ℝ) * (metallicConj c) ^ i := by
    rw [metallicConj_pow_eq_cFib c j hj_mem.1, metallicConj_pow_eq_cFib c i hi_mem.1]
    simp only [a, b]; push_cast; ring
  have hsmall : |(a : ℝ) + (b : ℝ) * metallicMean c| < 1 := by
    rw [hα, abs_lt]; constructor <;> linarith
  have hb_ne : b ≠ 0 := by
    intro hb0
    have ha0 : a = 0 := by
      have : |(a : ℝ)| < 1 := by simpa [hb0] using hsmall
      have h1 : (-1 : ℝ) < (a : ℝ) := (abs_lt.mp this).1
      have h2 : (a : ℝ) < 1 := (abs_lt.mp this).2
      have h1z : (-1 : ℤ) < a := by exact_mod_cast h1
      have h2z : a < 1 := by exact_mod_cast h2
      omega
    have heq : (kj : ℝ) * (metallicMean c) ^ j = (ki : ℝ) * (metallicMean c) ^ i := by
      have : (a : ℝ) + (b : ℝ) * metallicMean c = 0 := by simp [ha0, hb0]
      linarith [hα]
    have hxi_pos : 0 < (metallicMean c) ^ i := pow_pos (metallicMean_pos c hc) i
    have hpow_split : (metallicMean c) ^ j = (metallicMean c) ^ (j - i) * (metallicMean c) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_split] at heq
    have hcancel : (kj : ℝ) * (metallicMean c) ^ (j - i) = (ki : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hxi_pos) (by linarith)
    have h0 : ((-(ki : ℤ) : ℤ) : ℝ) + ((kj : ℤ) : ℝ) * (metallicMean c) ^ (j - i) = 0 := by
      push_cast; linarith
    exact metallicMean_pow_not_rat c hc (j - i) (by omega) (-(ki : ℤ)) (kj : ℤ) (by omega) h0
  have ⟨hgap1, hgap2⟩ := conjugate_gap_lemma c hc a b hb_ne hsmall
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hx_pos : 0 < metallicMean c := metallicMean_pos c hc
  have hxi_pos : 0 < (metallicMean c) ^ i := pow_pos hx_pos i
  have hxj_pos : 0 < (metallicMean c) ^ j := pow_pos hx_pos j
  have h2i_pos : 0 < (metallicMean c) ^ (2 * i) := pow_pos hx_pos (2 * i)
  have hki_pos : 0 < (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
    have : (0 : ℝ) < (ki : ℝ) := by exact_mod_cast (by omega : 0 < ki)
    positivity
  have hkj_pos : 0 < (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ := by
    have : (0 : ℝ) < (kj : ℝ) := by exact_mod_cast (by omega : 0 < kj)
    positivity
  have hki_inv : (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ < ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ := by
    have hmul := mul_lt_mul_of_pos_right hki_hi (inv_pos.mpr h2i_pos)
    have hlhs : (ki : ℝ) * (metallicMean c) ^ i * ((metallicMean c) ^ (2 * i))⁻¹ =
        (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
      have h2i : (metallicMean c) ^ (2 * i) = (metallicMean c) ^ i * (metallicMean c) ^ i := by ring
      rw [h2i]; field_simp [ne_of_gt hxi_pos]
    linarith
  have hkj_inv : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ < ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * j))⁻¹ := by
    have h2j_pos : 0 < (metallicMean c) ^ (2 * j) := pow_pos hx_pos (2 * j)
    have hmul := mul_lt_mul_of_pos_right hkj_hi (inv_pos.mpr h2j_pos)
    have hlhs : (kj : ℝ) * (metallicMean c) ^ j * ((metallicMean c) ^ (2 * j))⁻¹ =
        (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ := by
      have h2j : (metallicMean c) ^ (2 * j) = (metallicMean c) ^ j * (metallicMean c) ^ j := by ring
      rw [h2j]; field_simp [ne_of_gt hxj_pos]
    linarith
  have hσα_eq : (a : ℝ) + (b : ℝ) * metallicConj c =
      (-1 : ℝ) ^ j * ((kj : ℝ) * ((metallicMean c) ^ j)⁻¹) -
      (-1 : ℝ) ^ i * ((ki : ℝ) * ((metallicMean c) ^ i)⁻¹) := by
    rw [hσα, metallicConj_pow_eq c hc j, metallicConj_pow_eq c hc i]
    ring
  have h2i1_ge : (metallicMean c) ^ (4 * v - 5) ≤ (metallicMean c) ^ (2 * i + 1) :=
    pow_le_pow_right₀ (le_of_lt hx1) (by omega)
  by_cases hunit : (a = -(c : ℤ) ∧ b = 1) ∨ (a = (c : ℤ) ∧ b = -1)
  · by_cases hpar : i % 2 = j % 2
    · -- Subcase 2a: same parity
      have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ i := by
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p := ⟨i / 2, by omega⟩
          obtain ⟨q, hq⟩ : ∃ q, j = 2 * q := ⟨j / 2, by omega⟩
          simp [hp, hq, pow_mul]
        · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
          obtain ⟨q, hq⟩ : ∃ q, j = 2 * q + 1 := ⟨j / 2, by omega⟩
          simp [hp, hq, pow_add, pow_mul]
      have habs_diff : |(a : ℝ) + (b : ℝ) * metallicConj c| =
          |(kj : ℝ) * ((metallicMean c) ^ j)⁻¹ - (ki : ℝ) * ((metallicMean c) ^ i)⁻¹| := by
        rw [hσα_eq, hsign, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hkj_inv_lt_i : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ <
          ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ := by
        have hle : (metallicMean c) ^ (2 * i) ≤ (metallicMean c) ^ (2 * j) :=
          pow_le_pow_right₀ (le_of_lt hx1) (by omega)
        have hinv := inv_anti₀ h2i_pos hle
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        nlinarith
      have hlt_M : |(a : ℝ) + (b : ℝ) * metallicConj c| <
          ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ := by
        rw [habs_diff, abs_lt]; constructor <;> linarith
      have hx_lt : metallicMean c < ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ := by linarith
      have hmul := mul_lt_mul_of_pos_right hx_lt h2i_pos
      have hrhs : ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * (metallicMean c) ^ (2 * i) =
          (N : ℝ) + 1 := by field_simp [ne_of_gt h2i_pos]
      have hlhs : metallicMean c * (metallicMean c) ^ (2 * i) = (metallicMean c) ^ (2 * i + 1) := by
        ring
      linarith
    · -- Subcase 2b: opposite parity -> j - i ≥ 3 is odd
      have hj_ge3 : i + 3 ≤ j := by omega
      by_cases hi_big : 2 * v - 2 ≤ i
      · -- Subcase 2b-i: i ≥ 2v - 2
        have htri : |(a : ℝ) + (b : ℝ) * metallicConj c| ≤
            (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ + (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
          rw [hσα_eq]
          exact abs_signed_sub_le _ _ i j hkj_pos hki_pos
        have hkj_inv6 : ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * j))⁻¹ ≤
            ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * ((metallicMean c) ^ 6)⁻¹ := by
          have hle : (metallicMean c) ^ (2 * i + 6) ≤ (metallicMean c) ^ (2 * j) :=
            pow_le_pow_right₀ (le_of_lt hx1) (by omega)
          have hinv := inv_anti₀ (pow_pos hx_pos (2 * i + 6)) hle
          rw [pow_add, mul_inv] at hinv
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          exact mul_le_mul_of_nonneg_left hinv (le_of_lt hN1) |> fun h => by linarith
        have hlt_sum : metallicMean c <
            ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * (1 + ((metallicMean c) ^ 6)⁻¹) := by
          linarith
        have hmul := mul_lt_mul_of_pos_right hlt_sum h2i_pos
        have hrhs : ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ *
            (1 + ((metallicMean c) ^ 6)⁻¹) * (metallicMean c) ^ (2 * i) =
            ((N : ℝ) + 1) * (1 + ((metallicMean c) ^ 6)⁻¹) := by
          field_simp [ne_of_gt h2i_pos]
        have hlhs : metallicMean c * (metallicMean c) ^ (2 * i) = (metallicMean c) ^ (2 * i + 1) := by
          ring
        have h2i1_lt : (metallicMean c) ^ (2 * i + 1) <
            ((N : ℝ) + 1) * (1 + ((metallicMean c) ^ 6)⁻¹) := by linarith
        have hx2_gt : 1 + ((metallicMean c) ^ 6)⁻¹ < (metallicMean c) ^ 2 := by
          have h2 := metallicMean_sq_gt_two c hc
          have hinv6 : ((metallicMean c) ^ 6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx1 (by omega))
          linarith
        have h2i1_ge2 : (metallicMean c) ^ (4 * v - 5) * (metallicMean c) ^ 2 ≤
            (metallicMean c) ^ (2 * i + 1) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (le_of_lt hx1) (by omega)
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hstep1 : (metallicMean c) ^ (4 * v - 5) * (metallicMean c) ^ 2 <
            ((N : ℝ) + 1) * (metallicMean c) ^ 2 :=
          lt_of_le_of_lt h2i1_ge2 (lt_trans h2i1_lt (mul_lt_mul_of_pos_left hx2_gt hN1_pos))
        exact lt_of_mul_lt_mul_right hstep1 (le_of_lt (pow_pos hx_pos 2))
      · -- Subcase 2b-ii: i = 2v - 3 (odd), j even -> impossible!
        exfalso
        have hi_odd : i % 2 = 1 := by omega
        have hj_even : j % 2 = 0 := by omega
        have hneg_i : (-1 : ℝ) ^ i = -1 := by
          obtain ⟨p, hp⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
          simp [hp, pow_add, pow_mul]
        have hpos_j : (-1 : ℝ) ^ j = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, j = 2 * q := ⟨j / 2, by omega⟩
          simp [hq, pow_mul]
        have hσα_pos : (a : ℝ) + (b : ℝ) * metallicConj c =
            (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ + (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
          rw [hσα_eq, hneg_i, hpos_j]; ring
        have hσα_gt0 : 0 < (a : ℝ) + (b : ℝ) * metallicConj c := by linarith
        have hab_case : a = (c : ℤ) ∧ b = -1 := by
          rcases hunit with ⟨ha_eq, hb_eq⟩ | h
          · exfalso
            have : (a : ℝ) + (b : ℝ) * metallicConj c = -metallicMean c := by
              rw [ha_eq, hb_eq]; push_cast; linarith [metallicMean_add_conj c]
            linarith
          · exact h
        have hα_val : (kj : ℝ) * (metallicMean c) ^ j - (ki : ℝ) * (metallicMean c) ^ i =
            -((metallicMean c)⁻¹) := by
          have : (a : ℝ) + (b : ℝ) * metallicMean c = metallicConj c := by
            rw [hab_case.1, hab_case.2]; push_cast; linarith [metallicMean_add_conj c]
          rw [metallicConj_eq_neg_inv c hc] at this
          linarith [hα]
        have hσα_val : (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ + (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ =
            metallicMean c := by
          have : (a : ℝ) + (b : ℝ) * metallicConj c = metallicMean c := by
            rw [hab_case.1, hab_case.2]; push_cast; linarith [metallicMean_add_conj c]
          linarith [hσα_pos]
        exact opposite_parity_unit_impossible c N i j ki kj hc hi_odd hj_even hj_ge3
          hki_hi hkj_lo hkj hki hα_val hσα_val
  · -- Case 1: (a, b) ≠ ±(-c, 1) -> |σ(α)| ≥ x + 1
    have hge_x1 : metallicMean c + 1 ≤ |(a : ℝ) + (b : ℝ) * metallicConj c| := hgap2 hunit
    have htri : |(a : ℝ) + (b : ℝ) * metallicConj c| ≤
        (kj : ℝ) * ((metallicMean c) ^ j)⁻¹ + (ki : ℝ) * ((metallicMean c) ^ i)⁻¹ := by
      rw [hσα_eq]
      exact abs_signed_sub_le _ _ i j hkj_pos hki_pos
    have hkj_inv4 : ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * j))⁻¹ ≤
        ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * ((metallicMean c) ^ 4)⁻¹ := by
      have hle : (metallicMean c) ^ (2 * i + 4) ≤ (metallicMean c) ^ (2 * j) :=
        pow_le_pow_right₀ (le_of_lt hx1) (by omega)
      have hinv := inv_anti₀ (pow_pos hx_pos (2 * i + 4)) hle
      rw [pow_add, mul_inv] at hinv
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_left hinv (le_of_lt hN1) |> fun h => by linarith
    have hlt_sum : metallicMean c + 1 <
        ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * (1 + ((metallicMean c) ^ 4)⁻¹) := by
      linarith
    have hx_mul_lt : metallicMean c * (1 + ((metallicMean c) ^ 4)⁻¹) < metallicMean c + 1 := by
      have hcalc : metallicMean c * (1 + ((metallicMean c) ^ 4)⁻¹) =
          metallicMean c + ((metallicMean c) ^ 3)⁻¹ := by
        field_simp [ne_of_gt hx_pos]
      rw [hcalc]
      have hinv3 : ((metallicMean c) ^ 3)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx1 (by omega))
      linarith
    have hfac_pos : 0 < 1 + ((metallicMean c) ^ 4)⁻¹ := by positivity
    have hx_lt : metallicMean c < ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ :=
      lt_of_mul_lt_mul_right (lt_trans hx_mul_lt hlt_sum) (le_of_lt hfac_pos)
    have hmul := mul_lt_mul_of_pos_right hx_lt h2i_pos
    have hrhs : ((N : ℝ) + 1) * ((metallicMean c) ^ (2 * i))⁻¹ * (metallicMean c) ^ (2 * i) =
        (N : ℝ) + 1 := by field_simp [ne_of_gt h2i_pos]
    have hlhs : metallicMean c * (metallicMean c) ^ (2 * i) = (metallicMean c) ^ (2 * i + 1) := by
      ring
    linarith

theorem metallic_lower_bound (c v N : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v)
    (hocc : v ≤ occCount c N) :
    cLucas c (4 * v - 5) ≤ N := by
  have hpow := metallic_pow_lower_bound c v N hc hv hocc
  have hodd : (4 * v - 5) % 2 = 1 := by omega
  have hQ := metallicMean_pow_odd c hc (4 * v - 5) hodd
  have hinv_pos : 0 < ((metallicMean c) ^ (4 * v - 5))⁻¹ :=
    inv_pos.mpr (pow_pos (metallicMean_pos c hc) _)
  have hlt : (cLucas c (4 * v - 5) : ℝ) < (N : ℝ) + 1 := by linarith
  have hnat : cLucas c (4 * v - 5) < N + 1 := by exact_mod_cast hlt
  omega

/-! ### Theorem 5: Full Resolution of Ashburn's Conjecture 15 and Metallic-Mean Generalization -/

theorem metallic_least_occurrence (c v : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v) :
    occCount c (cLucas c (4 * v - 5)) = v ∧
    (∀ N : ℕ, occCount c N = v → cLucas c (4 * v - 5) ≤ N) ∧
    (∀ N : ℕ, v ≤ occCount c N → cLucas c (4 * v - 5) ≤ N) :=
  ⟨cLucas_4v_sub_5_occCount c v hc hv,
   fun N hN => metallic_lower_bound c v N hc hv (le_of_eq hN.symm),
   fun N hN => metallic_lower_bound c v N hc hv hN⟩

/-- Resolution of Conjecture 15 of Alex Ashburn (arXiv:2610.05776, Oct 2026):
For every `v ≥ 2`, the least positive integer `N` lying in `v` rows of Kimberling's
array `⌊k φ^n⌋` (OEIS A128440 / A358359) is the Lucas number `L_{4v - 5}`. -/
theorem ashburn_conjecture_15 (v : ℕ) (hv : 2 ≤ v) :
    occCount 1 (lucas (4 * v - 5)) = v ∧
    (∀ N : ℕ, occCount 1 N = v → lucas (4 * v - 5) ≤ N) ∧
    (∀ N : ℕ, v ≤ occCount 1 N → lucas (4 * v - 5) ≤ N) :=
  metallic_least_occurrence 1 v (le_refl 1) hv

/-! ### Theorem 6: Sharp Logarithmic Upper Bound on `a_c(N)` -/

theorem occCount_log_upper_bound (c N : ℕ) (hc : 1 ≤ c) (hN : 1 ≤ N) :
    4 * (occCount c N : ℝ) - 5 < Real.log ((N : ℝ) + 1) / Real.log (metallicMean c) := by
  have hx1 : 1 < metallicMean c := metallicMean_gt_one c hc
  have hlogx_pos : 0 < Real.log (metallicMean c) := Real.log_pos hx1
  rw [lt_div_iff₀ hlogx_pos]
  by_cases hv : 2 ≤ occCount c N
  · have hpow := metallic_pow_lower_bound c (occCount c N) N hc hv (le_refl _)
    have hpow_pos : 0 < (metallicMean c) ^ (4 * occCount c N - 5) :=
      pow_pos (metallicMean_pos c hc) _
    have hlog := Real.log_lt_log hpow_pos hpow
    rw [Real.log_pow] at hlog
    have hcast : ((4 * occCount c N - 5 : ℕ) : ℝ) = 4 * (occCount c N : ℝ) - 5 := by
      have h5 : 5 ≤ 4 * occCount c N := by omega
      rw [Nat.cast_sub h5]; push_cast; ring
    rw [hcast] at hlog
    exact hlog
  · have hle1 : occCount c N ≤ 1 := by omega
    have hle1_r : (occCount c N : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hneg : (4 * (occCount c N : ℝ) - 5) * Real.log (metallicMean c) < 0 := by nlinarith
    have hlogN : 0 < Real.log ((N : ℝ) + 1) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith

/-! ### Explicit verification of small values for `c = 1` (golden ratio) and `c = 2` (silver ratio) -/

lemma goldenRatio_eq : goldenRatio = (1 + Real.sqrt 5) / 2 := by
  unfold goldenRatio metallicMean
  norm_num

lemma lucas_rec (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  simp [lucas, cLucas]

lemma lucas_small : lucas 3 = 4 ∧ lucas 7 = 29 ∧ lucas 11 = 199 ∧ lucas 15 = 1364 := by
  decide

lemma pellLucas_small : cLucas 2 3 = 14 ∧ cLucas 2 7 = 478 ∧ cLucas 2 11 = 16238 := by
  decide

end MetallicBeatty

#print axioms MetallicBeatty.consecutive_rows_disjoint
#print axioms MetallicBeatty.conjugate_gap_lemma
#print axioms MetallicBeatty.odd_cLucas_rowSet_iff
#print axioms MetallicBeatty.odd_cLucas_occCount
#print axioms MetallicBeatty.metallic_lower_bound
#print axioms MetallicBeatty.metallic_least_occurrence
#print axioms MetallicBeatty.ashburn_conjecture_15
#print axioms MetallicBeatty.occCount_log_upper_bound

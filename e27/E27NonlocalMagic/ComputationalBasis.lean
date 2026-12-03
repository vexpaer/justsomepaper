module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section


/-!
# Concrete Computational-Basis Stabilizer Purity Functional `F_CB`

This module defines the exact computational-basis stabilizer purity functional
  `F_CB n μ = ∑ u, ∑ v, (∑ x, μ x * μ (x ⊕ u) * μ (x ⊕ v) * μ (x ⊕ u ⊕ v)) ^ 2`
on `Fin (2 ^ n) → ℝ` and proves its exact structural properties:
1. Nonnegativity (`F_CB_nonneg`), monotonicity (`F_CB_mono`), scaling (`F_CB_scale`).
2. Superadditivity (`F_CB_superadd`): `F_CB n (α + δ) ≥ F_CB n α + F_CB n δ` for `α, δ ≥ 0`.
3. Bell-pair multiplicativity (`F_CB_tensor_ones`):
   `F_CB (n + r) (inflate n r μ) = (2 ^ r : ℝ) ^ 4 * F_CB n μ`.
4. Exact integer evaluation for four-qubit flat spectra, including `F_CB 4 (flat 9) = 4209`
   and `F_CB 4 (flat 16) = 65536`.
5. Disjoint-`u` head lower bound (`F_CB_head_lower_bound`):
   `F_CB N Δ ≥ (1 / 2) * (2 : ℝ) ^ (-(4 * k : ℤ)) * ∑ j ∈ Icc (k + 2) N, (2 ^ (j - 1) * d j ^ 2) ^ 4`.
-/

namespace E27NonlocalMagic

open Finset

/-- XOR on `Fin (2 ^ n)` is closed in `< 2 ^ n`. -/
lemma xor_lt_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

/-- Bitwise XOR operation on `Fin (2 ^ n)`. -/
def fxor {n : ℕ} (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.1 ^^^ y.1, xor_lt_two_pow x.2 y.2⟩

/-- Inner quadruple sum `S_cb n μ u v = ∑ x, μ x * μ (x ⊕ u) * μ (x ⊕ v) * μ (x ⊕ u ⊕ v)`. -/
def S_cb (n : ℕ) (μ : Fin (2 ^ n) → ℝ) (u v : Fin (2 ^ n)) : ℝ :=
  ∑ x : Fin (2 ^ n), μ x * μ (fxor x u) * μ (fxor x v) * μ (fxor (fxor x u) v)

/-- Computational-basis stabilizer purity functional `F_CB n μ`. -/
def F_CB (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : ℝ :=
  ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), (S_cb n μ u v) ^ 2

lemma S_cb_nonneg {n : ℕ} {μ : Fin (2 ^ n) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (u v : Fin (2 ^ n)) :
    0 ≤ S_cb n μ u v :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ x) (hμ _)) (hμ _)) (hμ _)

lemma F_CB_nonneg (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : 0 ≤ F_CB n μ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma S_cb_mono {n : ℕ} {μ ν : Fin (2 ^ n) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hle : ∀ x, μ x ≤ ν x) (u v : Fin (2 ^ n)) :
    S_cb n μ u v ≤ S_cb n ν u v := by
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := hle x
  have h2 := hle (fxor x u)
  have h3 := hle (fxor x v)
  have h4 := hle (fxor (fxor x u) v)
  have hn1 := hμ x
  have hn2 := hμ (fxor x u)
  have hn3 := hμ (fxor x v)
  have hn4 := hμ (fxor (fxor x u) v)
  have hν1 := le_trans hn1 h1
  have hν2 := le_trans hn2 h2
  have hν3 := le_trans hn3 h3
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hn2 hν1) h3 hn3 (mul_nonneg hν1 hν2))
    h4 hn4 (mul_nonneg (mul_nonneg hν1 hν2) hν3)

/-- Monotonicity of `F_CB` for nonnegative spectra. -/
theorem F_CB_mono {n : ℕ} {μ ν : Fin (2 ^ n) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hle : ∀ x, μ x ≤ ν x) :
    F_CB n μ ≤ F_CB n ν := by
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hS := S_cb_mono hμ hle u v
  exact pow_le_pow_left₀ (S_cb_nonneg hμ u v) hS 2

/-- Superadditivity of `S_cb` for nonnegative spectra. -/
lemma S_cb_superadd {n : ℕ} {α δ : Fin (2 ^ n) → ℝ}
    (hα : ∀ x, 0 ≤ α x) (hδ : ∀ x, 0 ≤ δ x) (u v : Fin (2 ^ n)) :
    S_cb n α u v + S_cb n δ u v ≤ S_cb n (fun x => α x + δ x) u v := by
  unfold S_cb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have a1 := hα x; have a2 := hα (fxor x u); have a3 := hα (fxor x v); have a4 := hα (fxor (fxor x u) v)
  have d1 := hδ x; have d2 := hδ (fxor x u); have d3 := hδ (fxor x v); have d4 := hδ (fxor (fxor x u) v)
  nlinarith [mul_nonneg a1 a2, mul_nonneg a3 a4, mul_nonneg d1 d2, mul_nonneg d3 d4,
             mul_nonneg a1 d2, mul_nonneg d1 a2, mul_nonneg a3 d4, mul_nonneg d3 a4]

/-- **Superadditivity of `F_CB`**: for all `α, δ ≥ 0`, `F_CB(α + δ) ≥ F_CB(α) + F_CB(δ)`. -/
theorem F_CB_superadd {n : ℕ} {α δ : Fin (2 ^ n) → ℝ}
    (hα : ∀ x, 0 ≤ α x) (hδ : ∀ x, 0 ≤ δ x) :
    F_CB n α + F_CB n δ ≤ F_CB n (fun x => α x + δ x) := by
  unfold F_CB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := S_cb_nonneg hα u v
  have h2 := S_cb_nonneg hδ u v
  have h3 := S_cb_superadd hα hδ u v
  nlinarith

/-- Bell-pair inflation: repeat each entry of `μ` exactly `2 ^ r` times in the low `r` bits. -/
def inflate (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) : Fin (2 ^ (n + r)) → ℝ :=
  fun x => μ ⟨x.1 / 2 ^ r, by
    have hpow : 2 ^ (n + r) = 2 ^ n * 2 ^ r := Nat.pow_add 2 n r
    exact Nat.div_lt_of_lt_mul (by linarith [x.2, hpow])⟩

lemma div_two_pow_xor (a b r : ℕ) : (a ^^^ b) / 2 ^ r = (a / 2 ^ r) ^^^ (b / 2 ^ r) := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  exact Nat.shiftRight_xor_distrib

/-- Equiv splitting `Fin (2 ^ (n + r))` into high `n` bits and low `r` bits. -/
def splitEquiv (n r : ℕ) : Fin (2 ^ (n + r)) ≃ Fin (2 ^ n) × Fin (2 ^ r) where
  toFun x := (⟨x.1 / 2 ^ r, by
    have hpow : 2 ^ (n + r) = 2 ^ n * 2 ^ r := Nat.pow_add 2 n r
    exact Nat.div_lt_of_lt_mul (by linarith [x.2, hpow])⟩,
    ⟨x.1 % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩)
  invFun p := ⟨p.1.1 * 2 ^ r + p.2.1, by
    have hpow : 2 ^ (n + r) = 2 ^ n * 2 ^ r := Nat.pow_add 2 n r
    rw [hpow]
    have h1 : (p.1.1 + 1) * 2 ^ r ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ p.1.2
    linarith [p.2.2]⟩
  left_inv x := by
    ext
    dsimp
    have := Nat.div_add_mod x.1 (2 ^ r)
    linarith [Nat.mul_comm (2 ^ r) (x.1 / 2 ^ r)]
  right_inv p := by
    ext
    · dsimp
      rw [Nat.mul_comm p.1.1 (2 ^ r), Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.2]

/-- **Bell-pair multiplicativity**: `F_CB (n + r) (inflate n r μ) = (2 ^ r) ^ 4 * F_CB n μ`. -/
theorem F_CB_tensor_ones (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    F_CB (n + r) (inflate n r μ) = ((2 ^ r : ℕ) : ℝ) ^ 4 * F_CB n μ := by
  have hS : ∀ u v : Fin (2 ^ (n + r)),
      S_cb (n + r) (inflate n r μ) u v =
      ((2 ^ r : ℕ) : ℝ) * S_cb n μ (splitEquiv n r u).1 (splitEquiv n r v).1 := by
    intro u v
    unfold S_cb
    rw [← Equiv.sum_comp (splitEquiv n r).symm]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (y : Fin (2 ^ n)) (z : Fin (2 ^ r)),
        inflate n r μ ((splitEquiv n r).symm (y, z)) *
        inflate n r μ (fxor ((splitEquiv n r).symm (y, z)) u) *
        inflate n r μ (fxor ((splitEquiv n r).symm (y, z)) v) *
        inflate n r μ (fxor (fxor ((splitEquiv n r).symm (y, z)) u) v) =
        μ y * μ (fxor y (splitEquiv n r u).1) * μ (fxor y (splitEquiv n r v).1) *
        μ (fxor (fxor y (splitEquiv n r u).1) (splitEquiv n r v).1) := by
      intro y z
      have hy : ((splitEquiv n r).symm (y, z)).1 / 2 ^ r = y.1 := by
        change (y.1 * 2 ^ r + z.1) / 2 ^ r = y.1
        rw [Nat.mul_comm y.1 (2 ^ r), Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt z.2, add_zero]
      unfold inflate fxor
      dsimp only
      simp only [div_two_pow_xor, hy]
      rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
             ← Finset.mul_sum]
  unfold F_CB
  rw [← Equiv.sum_comp (splitEquiv n r).symm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u1 : Fin (2 ^ n), ∀ u2 : Fin (2 ^ r),
      ∑ v : Fin (2 ^ (n + r)), (S_cb (n + r) (inflate n r μ) ((splitEquiv n r).symm (u1, u2)) v) ^ 2 =
      ((2 ^ r : ℕ) : ℝ) ^ 3 * ∑ v1 : Fin (2 ^ n), (S_cb n μ u1 v1) ^ 2 := by
    intro u1 u2
    rw [← Equiv.sum_comp (splitEquiv n r).symm, Fintype.sum_prod_type]
    have h2 : ∀ v1 : Fin (2 ^ n), ∀ v2 : Fin (2 ^ r),
        (S_cb (n + r) (inflate n r μ) ((splitEquiv n r).symm (u1, u2))
          ((splitEquiv n r).symm (v1, v2))) ^ 2 =
        ((2 ^ r : ℕ) : ℝ) ^ 2 * (S_cb n μ u1 v1) ^ 2 := by
      intro v1 v2
      rw [hS, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      ring
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
             ← Finset.mul_sum]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
           ← Finset.mul_sum]
  ring

/-- Flat spectrum of rank `r` on `n` qubits (unnormalized: `1` on `x < r`, `0` otherwise). -/
def flatSpec (n r : ℕ) : Fin (2 ^ n) → ℝ :=
  fun x => if x.1 < r then 1 else 0

/-- Exact integer version of `F_CB` for decidable kernel verification on finite `n`. -/
def F_CB_nat (n r : ℕ) : ℕ :=
  ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n),
    (∑ x : Fin (2 ^ n),
      (if x.1 < r then 1 else 0) *
      (if (x.1 ^^^ u.1) < r then 1 else 0) *
      (if (x.1 ^^^ v.1) < r then 1 else 0) *
      (if ((x.1 ^^^ u.1) ^^^ v.1) < r then 1 else 0)) ^ 2

lemma F_CB_flat_eq_nat (n r : ℕ) : F_CB n (flatSpec n r) = (F_CB_nat n r : ℝ) := by
  unfold F_CB S_cb flatSpec F_CB_nat fxor
  push_cast
  rfl

/-- Exact kernel-verified value `F_CB 4 (flatSpec 4 9) = 4209`. -/
theorem F_CB_flat_9_eq : F_CB 4 (flatSpec 4 9) = 4209 := by
  rw [F_CB_flat_eq_nat]
  have h : F_CB_nat 4 9 = 4209 := by decide
  rw [h]; norm_num

/-- Exact kernel-verified value `F_CB 4 (flatSpec 4 16) = 65536`. -/
theorem F_CB_flat_16_eq : F_CB 4 (flatSpec 4 16) = 65536 := by
  rw [F_CB_flat_eq_nat]
  have h : F_CB_nat 4 16 = 65536 := by decide
  rw [h]; norm_num

/-- Exact kernel-verified values for `r = 3, 5, 6, 7` on 3 qubits (`n = 3`). -/
theorem F_CB_flat_small_values :
    F_CB 3 (flatSpec 3 3) = 45 ∧
    F_CB 3 (flatSpec 3 5) = 313 ∧
    F_CB 3 (flatSpec 3 6) = 720 ∧
    F_CB 3 (flatSpec 3 7) = 1477 ∧
    F_CB 3 (flatSpec 3 8) = 4096 := by
  simp only [F_CB_flat_eq_nat]
  have h3 : F_CB_nat 3 3 = 45 := by decide
  have h5 : F_CB_nat 3 5 = 313 := by decide
  have h6 : F_CB_nat 3 6 = 720 := by decide
  have h7 : F_CB_nat 3 7 = 1477 := by decide
  have h8 : F_CB_nat 3 8 = 4096 := by decide
  rw [h3, h5, h6, h7, h8]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For `x ∈ [2^a, 2^a + 2^b)` with `b ≤ a` and `u < 2^b`, `x ⊕ u ∈ [2^a, 2^a + 2^b)`. -/
lemma xor_mem_head {a b x u : ℕ} (hba : b ≤ a)
    (hx_lo : 2 ^ a ≤ x) (hx_hi : x < 2 ^ a + 2 ^ b) (hu : u < 2 ^ b) :
    2 ^ a ≤ x ^^^ u ∧ x ^^^ u < 2 ^ a + 2 ^ b := by
  have hx_eq : x = 2 ^ a + (x - 2 ^ a) := (Nat.add_sub_cancel' hx_lo).symm
  set r := x - 2 ^ a
  have hr : r < 2 ^ b := by omega
  have hdisj : 2 ^ a + r = 2 ^ a ||| r := by
    have hr_lt : r < 2 ^ a := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hba)
    simpa using (Nat.two_pow_add_eq_or_of_lt hr_lt 1)
  have hxor_eq : x ^^^ u = 2 ^ a + (r ^^^ u) := by
    have hru : r ^^^ u < 2 ^ b := Nat.xor_lt_two_pow hr hu
    have hru_lt : r ^^^ u < 2 ^ a := lt_of_lt_of_le hru (Nat.pow_le_pow_right (by norm_num) hba)
    have hdisj2 : 2 ^ a + (r ^^^ u) = 2 ^ a ||| (r ^^^ u) :=
      by simpa using (Nat.two_pow_add_eq_or_of_lt hru_lt 1)
    rw [hdisj2]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or, hx_eq, hdisj, Nat.testBit_or, Nat.testBit_xor]
    by_cases hia : i = a
    · subst hia
      have hu_lt : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hba)
      have hr_lt : r < 2 ^ i := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hba)
      simp [Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow hu_lt, Nat.testBit_lt_two_pow hr_lt]
    · have hne : a ≠ i := Ne.symm hia
      simp [hne]
  have hru : r ^^^ u < 2 ^ b := Nat.xor_lt_two_pow hr hu
  rw [hxor_eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hru _⟩

/-- **Disjoint-`u` Head Lower Bound**:
If `Δ : Fin (2 ^ N) → ℝ` is nonnegative and satisfies `Δ x ≥ d j ≥ 0` on every head
`H_j = [2^(j-1), 2^(j-1) + 2^(j-1-k))` for `j ∈ Icc (k + 2) N`, then
  `(1 / 2) * (2 ^ (4 * k))⁻¹ * ∑ j ∈ Icc (k + 2) N, ((2 ^ (j - 1) : ℝ) * (d j) ^ 2) ^ 4 ≤ F_CB N Δ`. -/
theorem F_CB_head_lower_bound (N k : ℕ) (Δ : Fin (2 ^ N) → ℝ) (d : ℕ → ℝ)
    (hΔ : ∀ x, 0 ≤ Δ x)
    (hd : ∀ j ∈ Finset.Icc (k + 2) N, 0 ≤ d j)
    (hhead : ∀ j ∈ Finset.Icc (k + 2) N, ∀ x : Fin (2 ^ N),
      2 ^ (j - 1) ≤ x.1 → x.1 < 2 ^ (j - 1) + 2 ^ (j - 1 - k) → d j ≤ Δ x) :
    (1 / 2 : ℝ) * (((2 : ℝ) ^ (4 * k))⁻¹) *
      ∑ j ∈ Finset.Icc (k + 2) N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4 ≤ F_CB N Δ := by
  -- For each j ∈ Icc (k+2) N, define the pairwise-disjoint u-band U_j = {u | 2^(j-2-k) ≤ u < 2^(j-1-k)}
  let U : ℕ → Finset (Fin (2 ^ N)) := fun j =>
    Finset.univ.filter fun u : Fin (2 ^ N) => 2 ^ (j - 2 - k) ≤ u.1 ∧ u.1 < 2 ^ (j - 1 - k)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (k + 2) N : Set ℕ) U := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint (U j1) (U j2)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j1 - 1 - k ≤ j2 - 2 - k := by omega
      have hpow : 2 ^ (j1 - 1 - k) ≤ 2 ^ (j2 - 2 - k) := Nat.pow_le_pow_right (by norm_num) hle
      omega
    · have hle : j2 - 1 - k ≤ j1 - 2 - k := by omega
      have hpow : 2 ^ (j2 - 1 - k) ≤ 2 ^ (j1 - 2 - k) := Nat.pow_le_pow_right (by norm_num) hle
      omega
  -- Bound F_CB N Δ from below by restricting u to ⋃ j, U j
  have hsub : ∑ j ∈ Finset.Icc (k + 2) N, ∑ u ∈ U j, ∑ v : Fin (2 ^ N), (S_cb N Δ u v) ^ 2 ≤
      F_CB N Δ := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun u =>
      Finset.sum_nonneg fun v _ => sq_nonneg _
  refine le_trans ?_ hsub
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hdj := hd j hj
  -- Restrict v to V_j = {v | v < 2^(j-1-k)}
  let Vj : Finset (Fin (2 ^ N)) := Finset.univ.filter fun v : Fin (2 ^ N) => v.1 < 2 ^ (j - 1 - k)
  let Hj : Finset (Fin (2 ^ N)) := Finset.univ.filter fun x : Fin (2 ^ N) =>
    2 ^ (j - 1) ≤ x.1 ∧ x.1 < 2 ^ (j - 1) + 2 ^ (j - 1 - k)
  have hj_le_N : j - 1 - k ≤ N := by omega
  have hpow_le : 2 ^ (j - 1 - k) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hj_le_N
  have hpow_half_le : 2 ^ (j - 2 - k) ≤ 2 ^ (j - 1 - k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhead_le : 2 ^ (j - 1) + 2 ^ (j - 1 - k) ≤ 2 ^ N := by
    have h1 : 2 ^ (j - 1 - k) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
      have : j = (j - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have h3 : 2 ^ j ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hj_mem.2
    omega
  -- Cardinalities of U j, Vj, Hj
  have hcardU : (U j).card = 2 ^ (j - 2 - k) := by
    have hbij : (U j).card = (Finset.Ico (2 ^ (j - 2 - k)) (2 ^ (j - 1 - k))).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_Ico.mpr hu
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hm'.2 hpow_le⟩, ?_, rfl⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'
    rw [hbij, Nat.card_Ico]
    have hstep : 2 ^ (j - 1 - k) = 2 ^ (j - 2 - k) + 2 ^ (j - 2 - k) := by
      have : j - 1 - k = (j - 2 - k) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  have hcardV : Vj.card = 2 ^ (j - 1 - k) := by
    have hbij : Vj.card = (Finset.range (2 ^ (j - 1 - k))).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Vj, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_range.mpr hv
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hm' hpow_le⟩, ?_, rfl⟩
        simp only [Vj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'
    rw [hbij, Finset.card_range]
  have hcardH : Hj.card = 2 ^ (j - 1 - k) := by
    have hbij : Hj.card = (Finset.Ico (2 ^ (j - 1)) (2 ^ (j - 1) + 2 ^ (j - 1 - k))).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Hj, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_Ico.mpr hx
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hm'.2 hhead_le⟩, ?_, rfl⟩
        simp only [Hj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'
    rw [hbij, Nat.card_Ico]; omega
  -- For u ∈ U j and v ∈ Vj, S_cb N Δ u v ≥ 2^(j-1-k) * (d j)^4
  have hS_lb : ∀ u ∈ U j, ∀ v ∈ Vj,
      ((2 ^ (j - 1 - k) : ℕ) : ℝ) * (d j) ^ 4 ≤ S_cb N Δ u v := by
    intro u hu v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Vj, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold S_cb
    have hsubH : ∑ x ∈ Hj, Δ x * Δ (fxor x u) * Δ (fxor x v) * Δ (fxor (fxor x u) v) ≤
        ∑ x : Fin (2 ^ N), Δ x * Δ (fxor x u) * Δ (fxor x v) * Δ (fxor (fxor x u) v) :=
      Finset.sum_le_univ_sum_of_nonneg fun x =>
        mul_nonneg (mul_nonneg (mul_nonneg (hΔ x) (hΔ _)) (hΔ _)) (hΔ _)
    refine le_trans ?_ hsubH
    have hterm : ∀ x ∈ Hj, (d j) ^ 4 ≤ Δ x * Δ (fxor x u) * Δ (fxor x v) * Δ (fxor (fxor x u) v) := by
      intro x hx
      simp only [Hj, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hba : j - 1 - k ≤ j - 1 := by omega
      have hxu := xor_mem_head hba hx.1 hx.2 hu.2
      have hxv := xor_mem_head hba hx.1 hx.2 hv
      have hxuv := xor_mem_head hba hxu.1 hxu.2 hv
      have h1 := hhead j hj x hx.1 hx.2
      have h2 := hhead j hj (fxor x u) hxu.1 hxu.2
      have h3 := hhead j hj (fxor x v) hxv.1 hxv.2
      have h4 := hhead j hj (fxor (fxor x u) v) hxuv.1 hxuv.2
      have h1' : 0 ≤ Δ x := hΔ x
      have h2' : 0 ≤ Δ (fxor x u) := hΔ _
      have h3' : 0 ≤ Δ (fxor x v) := hΔ _
      have hmul := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hdj h1') h3 hdj (mul_nonneg h1' h2'))
        h4 hdj (mul_nonneg (mul_nonneg h1' h2') h3')
      simpa [pow_succ, mul_assoc] using hmul
    calc ((2 ^ (j - 1 - k) : ℕ) : ℝ) * (d j) ^ 4
        = ∑ _x ∈ Hj, (d j) ^ 4 := by rw [Finset.sum_const, hcardH, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Hj, Δ x * Δ (fxor x u) * Δ (fxor x v) * Δ (fxor (fxor x u) v) :=
          Finset.sum_le_sum hterm
  -- Now sum over u ∈ U j and v ∈ Vj
  have hUV : ∑ u ∈ U j, ∑ v ∈ Vj, (((2 ^ (j - 1 - k) : ℕ) : ℝ) * (d j) ^ 4) ^ 2 ≤
      ∑ u ∈ U j, ∑ v : Fin (2 ^ N), (S_cb N Δ u v) ^ 2 := by
    refine Finset.sum_le_sum fun u hu => ?_
    calc ∑ v ∈ Vj, (((2 ^ (j - 1 - k) : ℕ) : ℝ) * (d j) ^ 4) ^ 2
        ≤ ∑ v ∈ Vj, (S_cb N Δ u v) ^ 2 :=
          Finset.sum_le_sum fun v hv =>
            pow_le_pow_left₀ (by positivity) (hS_lb u hu v hv) 2
      _ ≤ ∑ v : Fin (2 ^ N), (S_cb N Δ u v) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  refine le_trans ?_ hUV
  simp only [Finset.sum_const, hcardV, hcardU, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- Algebraic identity: (1/2) * (2^(4k))⁻¹ * (2^(j-1) * d^2)^4 = 2^(j-2-k) * 2^(j-1-k) * (2^(j-1-k) * d^4)^2
  have hexp1 : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (j - 1 - k) * (2 : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hexp2 : (2 : ℝ) ^ (j - 1 - k) = 2 * (2 : ℝ) ^ (j - 2 - k) := by
    have : j - 1 - k = (j - 2 - k) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [hexp1, hexp2]
  have h2k : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ k) ^ 4 := by rw [← pow_mul]; ring_nf
  rw [h2k]
  have hne : ((2 : ℝ) ^ k) ^ 4 ≠ 0 := by positivity
  field_simp [hne]
  apply le_of_eq; ring

end E27NonlocalMagic

import Mathlib.Tactic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Maxima of Odd-Power Displacement Sums over the Symmetric Group

We prove Jean-Christophe Pain's conjecture (*INTEGERS* 26 (2026), #A125) in full generality:
for every integer `n ≥ 1` and every odd exponent `q = 2*r + 1 ≥ 3`, the maximum of
`F n q σ = ∑ k : Fin n, ((k : ℤ) - (σ k : ℤ)) ^ q` over `σ ∈ Equiv.Perm (Fin n)` is attained
within the shift-and-reverse family `shiftRevPerm n s` with `0 ≤ s ≤ n / 2` (and in fact
`1 ≤ s ≤ n / 3` for all `n ≥ 3`).

The proof uses an explicit symmetric linear-programming dual `(u, v)` with `v j = u (n - 1 - j)`,
whose four-quadrant feasibility reduces to elementary convexity of `t ↦ t ^ q` on `[0, ∞)` and
the first-order discrete optimality conditions of `s ↦ G n q s`.

We also establish exact closed-form formulas for `q = 3` and `q = 5`, the exact global maximizer
`s = (n + 1) / 4` for `q = 3` for every `n ≥ 1`, and the sharp non-asymptotic sandwich
`27 * n ^ 4 - 120 * n ^ 2 ≤ 256 * F_3^{max}(n) ≤ 27 * n ^ 4`.
-/

namespace OddPowerPermMax

open Finset BigOperators

/-! ### 1. Core Definitions -/

/-- The odd-power displacement functional `F_{q,n}(σ) = ∑_{k=0}^{n-1} (k - σ(k))^q`. -/
def F (n q : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ k : Fin n, ((k : ℤ) - (σ k : ℤ)) ^ q

/-- The shift-and-reverse permutation `σ_{n,s}` on `Fin n` (for `s ≤ n`):
shifts `0, …, n - s - 1` forward by `s`, and reverses `n - s, …, n - 1` onto `s - 1, …, 0`. -/
def shiftRevPerm (n s : ℕ) (hs : s ≤ n) : Equiv.Perm (Fin n) where
  toFun k :=
    if h : k.1 < n - s then ⟨k.1 + s, by omega⟩
    else ⟨n - 1 - k.1, by omega⟩
  invFun j :=
    if h : j.1 < s then ⟨n - 1 - j.1, by omega⟩
    else ⟨j.1 - s, by omega⟩
  left_inv k := by
    ext
    by_cases h : k.1 < n - s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(k.1 + s < s) := by omega
      simp [h2]
    · simp only [h, ↓reduceDIte]
      have h2 : n - 1 - k.1 < s := by omega
      simp only [h2, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    by_cases h : j.1 < s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(n - 1 - j.1 < n - s) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.1 - s < n - s := by omega
      simp only [h2, ↓reduceDIte]
      omega

/-- The closed-form value `G(n, q, s) = F_{q,n}(σ_{n,s})`. -/
def G (n q s : ℕ) : ℤ :=
  (∑ j ∈ Finset.range s, ((n : ℤ) - 2 * s + 1 + 2 * j) ^ q) - ((n : ℤ) - s) * (s : ℤ) ^ q

/-! ### 2. Elementary Convexity Lemmas for `t ↦ t^q` on `ℚ` -/

/-- Exact telescoping factorization `b^q - a^q = (b - a) * ∑_{i < q} b^i a^{q-1-i}`. -/
private lemma pow_sub_pow_eq_sum {R : Type*} [CommRing R] (b a : R) (q : ℕ) :
    b ^ q - a ^ q = (b - a) * ∑ i ∈ Finset.range q, b ^ i * a ^ (q - 1 - i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range q, b ^ i * a ^ (q - i) =
        a * ∑ i ∈ Finset.range q, b ^ i * a ^ (q - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < q := Finset.mem_range.mp hi
      have hexp : q - i = (q - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (b - a) a, mul_assoc, ← ih]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

/-- Secant monotonicity for `t ↦ t^q` on `ℚ`: if `0 ≤ a ≤ x ≤ b`, then
`(b - x) * (x^q - a^q) ≤ (x - a) * (b^q - x^q)`. -/
private lemma pow_secant_mono {a x b : ℚ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (q : ℕ) :
    (b - x) * (x ^ q - a ^ q) ≤ (x - a) * (b ^ q - x ^ q) := by
  rw [pow_sub_pow_eq_sum x a q, pow_sub_pow_eq_sum b x q]
  have h1 : (b - x) * ((x - a) * ∑ i ∈ Finset.range q, x ^ i * a ^ (q - 1 - i)) =
      (b - x) * (x - a) * ∑ i ∈ Finset.range q, x ^ i * a ^ (q - 1 - i) := by ring
  have h2 : (x - a) * ((b - x) * ∑ i ∈ Finset.range q, b ^ i * x ^ (q - 1 - i)) =
      (b - x) * (x - a) * ∑ i ∈ Finset.range q, b ^ i * x ^ (q - 1 - i) := by ring
  rw [h1, h2]
  have hprod : 0 ≤ (b - x) * (x - a) := mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hax)
  refine mul_le_mul_of_nonneg_left ?_ hprod
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : 0 ≤ x := le_trans ha hax
  exact mul_le_mul (pow_le_pow_left₀ hx hxb i) (pow_le_pow_left₀ ha hax _)
    (pow_nonneg ha _) (pow_nonneg (le_trans hx hxb) _)

/-- Increment monotonicity: if `0 ≤ a ≤ b` and `0 ≤ h`, then `(a+h)^q - a^q ≤ (b+h)^q - b^q`. -/
private lemma pow_inc_mono {a b h : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) (q : ℕ) :
    (a + h) ^ q - a ^ q ≤ (b + h) ^ q - b ^ q := by
  rw [pow_sub_pow_eq_sum (a + h) a q, pow_sub_pow_eq_sum (b + h) b q]
  simp only [add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hh
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : 0 ≤ b := le_trans ha hab
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg ha hh) (by linarith) i)
    (pow_le_pow_left₀ ha hab _) (pow_nonneg ha _) (pow_nonneg (add_nonneg hb hh) _)

/-- Two-point Jensen inequality for `t ↦ t^q` on `[0, ∞)`: `2 * ((A + B)/2)^q ≤ A^q + B^q`. -/
private lemma pow_jensen_two {A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B) (q : ℕ) :
    2 * ((A + B) / 2) ^ q ≤ A ^ q + B ^ q := by
  by_cases hAB : A ≤ B
  · have key := pow_inc_mono hA (by linarith : A ≤ (A + B) / 2) (by linarith : 0 ≤ (B - A) / 2) q
    have h1 : A + (B - A) / 2 = (A + B) / 2 := by ring
    have h2 : (A + B) / 2 + (B - A) / 2 = B := by ring
    rw [h1, h2] at key
    linarith
  · push Not at hAB
    have key := pow_inc_mono hB (by linarith : B ≤ (A + B) / 2) (by linarith : 0 ≤ (A - B) / 2) q
    have h1 : B + (A - B) / 2 = (A + B) / 2 := by ring
    have h2 : (A + B) / 2 + (A - B) / 2 = A := by ring
    rw [h1, h2] at key
    linarith

/-- Convexity at zero: for `0 ≤ x ≤ M` and `1 ≤ q`, `M * x^q ≤ x * M^q`. -/
private lemma mul_pow_le_mul_pow {x M : ℚ} (hx : 0 ≤ x) (hxM : x ≤ M) {q : ℕ} (hq : 1 ≤ q) :
    M * x ^ q ≤ x * M ^ q := by
  have h1 : x ^ (q - 1) ≤ M ^ (q - 1) := pow_le_pow_left₀ hx hxM _
  have hM : 0 ≤ M := le_trans hx hxM
  have hxq : x ^ q = x * x ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by omega]
    rw [pow_add, pow_one]
  have hMq : M ^ q = M * M ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by omega]
    rw [pow_add, pow_one]
  rw [hxq, hMq]
  have hmul : (M * x) * x ^ (q - 1) ≤ (M * x) * M ^ (q - 1) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hM hx)
  linarith

/-- Odd power sign identity: `(-x)^(2*r + 1) = -(x^(2*r + 1))`. -/
private lemma neg_pow_odd {R : Type*} [CommRing R] (x : R) (r : ℕ) :
    (-x) ^ (2 * r + 1) = -(x ^ (2 * r + 1)) := by
  rw [neg_pow, Odd.neg_one_pow ⟨r, rfl⟩, neg_one_mul]

/-! ### 3. Evaluation and First-Difference Identities for `G(n, q, s)` -/

/-- Exact evaluation: `F n q (shiftRevPerm n s hs) = G n q s` for odd `q = 2*r + 1`. -/
theorem F_shiftRevPerm (n r s : ℕ) (hs : s ≤ n) :
    F n (2 * r + 1) (shiftRevPerm n s hs) = G n (2 * r + 1) s := by
  unfold F G
  have hsplit : ∑ k : Fin n, ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
        ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬(k.1 < n - s)),
        ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
      ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1) =
      -((n : ℤ) - s) * (s : ℤ) ^ (2 * r + 1) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
        ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1) = -((s : ℤ) ^ (2 * r + 1)) := by
      intro k hk
      have hlt : k.1 < n - s := (Finset.mem_filter.mp hk).2
      simp only [shiftRevPerm, Equiv.coe_fn_mk, hlt, ↓reduceDIte, Nat.cast_add]
      have : (k.1 : ℤ) - ((k.1 : ℤ) + (s : ℤ)) = -(s : ℤ) := by ring
      rw [this, neg_pow_odd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun k : Fin n => k.1 < n - s)).card = n - s := by
      refine (Finset.card_bij (t := Finset.range (n - s)) (fun (k : Fin n) _ => k.1) ?_ ?_ ?_).trans
        (Finset.card_range (n - s))
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < n - s := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hcard, nsmul_eq_mul, Nat.cast_sub hs]
    ring
  have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬(k.1 < n - s)),
      ((k : ℤ) - (shiftRevPerm n s hs k : ℤ)) ^ (2 * r + 1) =
      ∑ j ∈ Finset.range s, ((n : ℤ) - 2 * s + 1 + 2 * j) ^ (2 * r + 1) := by
    refine Finset.sum_bij (fun k _ => k.1 - (n - s)) ?_ ?_ ?_ ?_
    · intro k hk
      have hge : ¬(k.1 < n - s) := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 h
      have h1 : ¬(k1.1 < n - s) := (Finset.mem_filter.mp hk1).2
      have h2 : ¬(k2.1 < n - s) := (Finset.mem_filter.mp hk2).2
      exact Fin.ext (by omega)
    · intro j hj
      have hj' : j < s := Finset.mem_range.mp hj
      refine ⟨⟨n - s + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      dsimp; omega
    · intro k hk
      have hge : ¬(k.1 < n - s) := (Finset.mem_filter.mp hk).2
      simp only [shiftRevPerm, Equiv.coe_fn_mk, hge, ↓reduceDIte]
      have hle1 : k.1 ≤ n - 1 := by omega
      have hle2 : n - s ≤ k.1 := by omega
      congr 1
      omega
  rw [hpart1, hpart2]
  ring

/-- Exact first difference `G(n, q, s + 1) - G(n, q, s)`. -/
lemma G_diff_succ (n q s : ℕ) :
    G n q (s + 1) - G n q s =
      ((n : ℤ) - 2 * s - 1) ^ q + (s : ℤ) ^ q -
        ((n : ℤ) - s - 1) * (((s : ℤ) + 1) ^ q - (s : ℤ) ^ q) := by
  unfold G
  have hsum : ∑ j ∈ Finset.range (s + 1), ((n : ℤ) - 2 * ↑(s + 1) + 1 + 2 * ↑j) ^ q =
      ((n : ℤ) - 2 * s - 1) ^ q + ∑ j ∈ Finset.range s, ((n : ℤ) - 2 * s + 1 + 2 * ↑j) ^ q := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ring
  rw [hsum]
  push_cast
  ring

/-- Helper: for `s ≥ 2` and `q ≥ 3`, `s^q > (s + 1) * (s - 1)^(q - 1)`. -/
private lemma pow_gt_succ_mul_pred_pow {s q : ℕ} (hs : 2 ≤ s) (hq : 3 ≤ q) :
    (s + 1 : ℤ) * ((s : ℤ) - 1) ^ (q - 1) < (s : ℤ) ^ q := by
  have hbase : (s + 1 : ℤ) * ((s : ℤ) - 1) ^ 2 < (s : ℤ) ^ 3 := by
    have : (s : ℤ) ^ 3 - (s + 1 : ℤ) * ((s : ℤ) - 1) ^ 2 = (s : ℤ) ^ 2 + (s : ℤ) - 1 := by ring
    nlinarith
  have h1 : (s : ℤ) - 1 ≤ (s : ℤ) := by linarith
  have hpos : (0 : ℤ) < (s : ℤ) - 1 := by omega
  have hq1 : ((s : ℤ) - 1) ^ (q - 1) = ((s : ℤ) - 1) ^ 2 * ((s : ℤ) - 1) ^ (q - 3) := by
    rw [← pow_add]; congr 1; omega
  have hq2 : (s : ℤ) ^ q = (s : ℤ) ^ 3 * (s : ℤ) ^ (q - 3) := by
    rw [← pow_add]; congr 1; omega
  rw [hq1, hq2, ← mul_assoc]
  have hp1 : (0 : ℤ) < ((s : ℤ) - 1) ^ (q - 3) := pow_pos hpos _
  have hp2 : ((s : ℤ) - 1) ^ (q - 3) ≤ (s : ℤ) ^ (q - 3) :=
    pow_le_pow_left₀ (le_of_lt hpos) h1 _
  calc (s + 1 : ℤ) * ((s : ℤ) - 1) ^ 2 * ((s : ℤ) - 1) ^ (q - 3)
      < (s : ℤ) ^ 3 * ((s : ℤ) - 1) ^ (q - 3) := mul_lt_mul_of_pos_right hbase hp1
    _ ≤ (s : ℤ) ^ 3 * (s : ℤ) ^ (q - 3) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)

/-- Universal `3s ≤ n` bound: whenever `s ≥ 2`, `2s ≤ n`, and `3s ≥ n + 1`,
we have `G(n, 2r+1, s) < G(n, 2r+1, s - 1)`. -/
theorem G_decrease_above_third (n r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (h2s : 2 * s ≤ n) (h3s : n + 1 ≤ 3 * s) :
    G n (2 * r + 1) s < G n (2 * r + 1) (s - 1) := by
  have hs1 : s = (s - 1) + 1 := by omega
  have hdiff := G_diff_succ n (2 * r + 1) (s - 1)
  rw [← hs1] at hdiff
  suffices hneg : G n (2 * r + 1) s - G n (2 * r + 1) (s - 1) < 0 by linarith
  rw [hdiff]
  have hcast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  rw [hcast]
  have hq : 3 ≤ 2 * r + 1 := by omega
  have hterm1 : ((n : ℤ) - 2 * ((s : ℤ) - 1) - 1) ^ (2 * r + 1) ≤ (s : ℤ) ^ (2 * r + 1) := by
    have hnn : (0 : ℤ) ≤ (n : ℤ) - 2 * ((s : ℤ) - 1) - 1 := by omega
    have hle : (n : ℤ) - 2 * ((s : ℤ) - 1) - 1 ≤ (s : ℤ) := by omega
    exact pow_le_pow_left₀ hnn hle _
  have hinc_nn : (0 : ℤ) ≤ (s : ℤ) ^ (2 * r + 1) - ((s : ℤ) - 1) ^ (2 * r + 1) := by
    have h1 : ((s : ℤ) - 1) ^ (2 * r + 1) ≤ (s : ℤ) ^ (2 * r + 1) :=
      pow_le_pow_left₀ (by omega) (by linarith) _
    linarith
  have hns : (s : ℤ) ≤ (n : ℤ) - ((s : ℤ) - 1) - 1 := by omega
  have hmul : (s : ℤ) * ((s : ℤ) ^ (2 * r + 1) - ((s : ℤ) - 1) ^ (2 * r + 1)) ≤
      ((n : ℤ) - ((s : ℤ) - 1) - 1) * ((s : ℤ) ^ (2 * r + 1) - ((s : ℤ) - 1) ^ (2 * r + 1)) :=
    mul_le_mul_of_nonneg_right hns hinc_nn
  have hstrict : (s : ℤ) ^ (2 * r + 1) + ((s : ℤ) - 1) ^ (2 * r + 1) <
      (s : ℤ) * ((s : ℤ) ^ (2 * r + 1) - ((s : ℤ) - 1) ^ (2 * r + 1)) := by
    have hkey := pow_gt_succ_mul_pred_pow hs hq
    have hexp : 2 * r + 1 - 1 = 2 * r := by omega
    rw [hexp] at hkey
    have hfactor : (s : ℤ) * ((s : ℤ) ^ (2 * r + 1) - ((s : ℤ) - 1) ^ (2 * r + 1)) -
        ((s : ℤ) ^ (2 * r + 1) + ((s : ℤ) - 1) ^ (2 * r + 1)) =
        ((s : ℤ) - 1) * ((s : ℤ) ^ (2 * r + 1) - (s + 1 : ℤ) * ((s : ℤ) - 1) ^ (2 * r)) := by
      have : ((s : ℤ) - 1) ^ (2 * r + 1) = ((s : ℤ) - 1) * ((s : ℤ) - 1) ^ (2 * r) := by
        rw [pow_succ, mul_comm]
      rw [this]; ring
    have hpos : (0 : ℤ) < (s : ℤ) - 1 := by omega
    nlinarith
  have hsimp : ((s : ℤ) - 1 + 1) = (s : ℤ) := by ring
  rw [hsimp]
  linarith

/-! ### 4. Symmetric LP Duality Proof for All Odd Powers `q = 2r + 1 ≥ 3` -/

/-- Quadrant 1 dual inequality: `k < n - s`, `s ≤ j`. -/
private lemma dual_quadrant1 {n r s : ℕ} {c : ℚ}
    (hs1 : 1 ≤ s) (_h3s : 3 * s ≤ n)
    (hcL1 : (s : ℚ) ^ (2 * r + 1) - ((s : ℚ) - 1) ^ (2 * r + 1) ≤ c)
    (hcU1 : c ≤ ((s : ℚ) + 1) ^ (2 * r + 1) - (s : ℚ) ^ (2 * r + 1))
    (hcL2_mul : ((n : ℚ) - 2 * (s : ℚ) - 1) ^ (2 * r + 1) + (s : ℚ) ^ (2 * r + 1) ≤
      c * ((n : ℚ) - (s : ℚ) - 1))
    {k j : Fin n} (hk : k.1 < n - s) (hj : ¬(j.1 < s)) :
    ((k.1 : ℚ) - (j.1 : ℚ)) ^ (2 * r + 1) ≤
      -(s : ℚ) ^ (2 * r + 1) + c * ((s : ℚ) - ((j.1 : ℚ) - (k.1 : ℚ))) := by
  set q := 2 * r + 1 with hq_def
  set d : ℚ := (j.1 : ℚ) - (k.1 : ℚ)
  have hneg : ((k.1 : ℚ) - (j.1 : ℚ)) ^ q = -(d ^ q) := by
    have : (k.1 : ℚ) - (j.1 : ℚ) = -d := by ring
    rw [this, hq_def, neg_pow_odd]
  rw [hneg]
  by_cases hds : s ≤ j.1 - k.1 ∧ k.1 ≤ j.1
  · rcases hds with ⟨hge, hkj⟩
    by_cases hdeq : j.1 - k.1 = s
    · have hd_eq : d = (s : ℚ) := by
        have h1 : (j.1 : ℚ) = (k.1 : ℚ) + (s : ℚ) := by exact_mod_cast (show j.1 = k.1 + s by omega)
        linarith
      rw [hd_eq]; linarith
    · have hd_ge : (s : ℚ) + 1 ≤ d := by
        have h1 : ((k.1 + s + 1 : ℕ) : ℚ) ≤ (j.1 : ℚ) := by
          exact_mod_cast (show k.1 + s + 1 ≤ j.1 by omega)
        push_cast at h1; linarith
      have hsec := pow_secant_mono (by positivity : (0 : ℚ) ≤ (s : ℚ))
        (by linarith : (s : ℚ) ≤ (s : ℚ) + 1) hd_ge q
      have hstep : (((s : ℚ) + 1) ^ q - (s : ℚ) ^ q) * (d - (s : ℚ)) ≤ d ^ q - (s : ℚ) ^ q := by
        linarith
      have hstep2 : c * (d - (s : ℚ)) ≤ (((s : ℚ) + 1) ^ q - (s : ℚ) ^ q) * (d - (s : ℚ)) :=
        mul_le_mul_of_nonneg_right hcU1 (by linarith)
      linarith
  · by_cases hkj : k.1 ≤ j.1
    · have hd_nn : 0 ≤ d := by
        have : (k.1 : ℚ) ≤ (j.1 : ℚ) := by exact_mod_cast hkj
        linarith
      have hd_le : d ≤ (s : ℚ) - 1 := by
        have h1 : ((j.1 + 1 : ℕ) : ℚ) ≤ ((k.1 + s : ℕ) : ℚ) := by
          exact_mod_cast (show j.1 + 1 ≤ k.1 + s by omega)
        push_cast at h1; linarith
      have hsec := pow_secant_mono hd_nn hd_le (by linarith : (s : ℚ) - 1 ≤ (s : ℚ)) q
      have hstep : (s : ℚ) ^ q - d ^ q ≤ ((s : ℚ) ^ q - ((s : ℚ) - 1) ^ q) * ((s : ℚ) - d) := by
        linarith
      have hstep2 : ((s : ℚ) ^ q - ((s : ℚ) - 1) ^ q) * ((s : ℚ) - d) ≤ c * ((s : ℚ) - d) :=
        mul_le_mul_of_nonneg_right hcL1 (by linarith)
      linarith
    · set m : ℚ := -d
      have hm_nn : 0 ≤ m := by
        have : (j.1 : ℚ) ≤ (k.1 : ℚ) := by exact_mod_cast (show j.1 ≤ k.1 by omega)
        linarith
      set M : ℚ := (n : ℚ) - 2 * (s : ℚ) - 1
      have hmM : m ≤ M := by
        have h4 : ((k.1 + 2 * s + 1 : ℕ) : ℚ) ≤ ((n + j.1 : ℕ) : ℚ) := by
          exact_mod_cast (show k.1 + 2 * s + 1 ≤ n + j.1 by omega)
        push_cast at h4; linarith
      have hneg_m : -(d ^ q) = m ^ q := by
        have : d = -m := by ring
        rw [this, hq_def, neg_pow_odd, neg_neg]
      rw [hneg_m]
      have h0 : (s : ℚ) ^ q ≤ c * (s : ℚ) := by
        have hs1Q : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs1
        have hsec := pow_secant_mono (le_refl (0 : ℚ)) (by linarith : (0 : ℚ) ≤ (s : ℚ) - 1)
          (by linarith : (s : ℚ) - 1 ≤ (s : ℚ)) q
        rw [zero_pow (by omega : q ≠ 0)] at hsec
        have hstep : (s : ℚ) ^ q ≤ (s : ℚ) * ((s : ℚ) ^ q - ((s : ℚ) - 1) ^ q) := by linarith
        have hstep2 : (s : ℚ) * ((s : ℚ) ^ q - ((s : ℚ) - 1) ^ q) ≤ (s : ℚ) * c :=
          mul_le_mul_of_nonneg_left hcL1 (by positivity)
        linarith
      have hM : M ^ q + (s : ℚ) ^ q ≤ c * ((s : ℚ) + M) := by
        have : (s : ℚ) + M = (n : ℚ) - (s : ℚ) - 1 := by ring
        rw [this]; exact hcL2_mul
      by_cases hM0 : M = 0
      · have hm0 : m = 0 := by linarith
        have hd0 : d = 0 := by linarith
        rw [hm0, hd0, zero_pow (by omega : q ≠ 0)]; linarith
      · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans hm_nn hmM) (Ne.symm hM0)
        have hpow_le := mul_pow_le_mul_pow hm_nn hmM (by omega : 1 ≤ q)
        have hcomb1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hmM)
        have hcomb2 := mul_le_mul_of_nonneg_left hM hm_nn
        have : (s : ℚ) - d = (s : ℚ) + m := by ring
        rw [this]
        nlinarith

/-- Quadrant 3 dual inequality: `k < n - s`, `j < s`. -/
private lemma dual_quadrant3 {n r s : ℕ} {c : ℚ}
    (h3s : 3 * s ≤ n)
    (hcL1 : (s : ℚ) ^ (2 * r + 1) - ((s : ℚ) - 1) ^ (2 * r + 1) ≤ c)
    (hcU1 : c ≤ ((s : ℚ) + 1) ^ (2 * r + 1) - (s : ℚ) ^ (2 * r + 1))
    (hcL2_mul : ((n : ℚ) - 2 * (s : ℚ) - 1) ^ (2 * r + 1) + (s : ℚ) ^ (2 * r + 1) ≤
      c * ((n : ℚ) - (s : ℚ) - 1))
    (hcU2_mul : c * ((n : ℚ) - (s : ℚ) - 1) ≤
      ((n : ℚ) - 2 * (s : ℚ) + 1) ^ (2 * r + 1) - (s : ℚ) ^ (2 * r + 1) +
        2 * ((s : ℚ) - 1) ^ (2 * r + 1))
    {k j : Fin n} (hk : k.1 < n - s) (hj : j.1 < s) :
    2 * ((k.1 : ℚ) - (j.1 : ℚ)) ^ (2 * r + 1) ≤
      ((n : ℚ) - 1 - 2 * (j.1 : ℚ)) ^ (2 * r + 1) - (s : ℚ) ^ (2 * r + 1) +
        c * (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ)) := by
  set q := 2 * r + 1 with hq_def
  by_cases hkj : j.1 ≤ k.1
  · set B : ℚ := (n : ℚ) - 1 - 2 * (j.1 : ℚ)
    have hB_ge : (s : ℚ) + 1 ≤ B := by
      have h2 : ((s + 1 + 2 * j.1 + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast (show s + 1 + 2 * j.1 + 1 ≤ n by omega)
      push_cast at h2; linarith
    have hEnd1 : 0 ≤ B ^ q - (s : ℚ) ^ q + c * (2 * (j.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ)) := by
      have hsec := pow_secant_mono (by positivity : (0 : ℚ) ≤ (s : ℚ))
        (by linarith : (s : ℚ) ≤ (s : ℚ) + 1) hB_ge q
      have hBs : (0 : ℚ) < B - (s : ℚ) := by linarith
      have hstep : (((s : ℚ) + 1) ^ q - (s : ℚ) ^ q) * (B - (s : ℚ)) ≤ B ^ q - (s : ℚ) ^ q := by
        linarith
      have hstep2 : c * (B - (s : ℚ)) ≤ (((s : ℚ) + 1) ^ q - (s : ℚ) ^ q) * (B - (s : ℚ)) :=
        mul_le_mul_of_nonneg_right hcU1 (le_of_lt hBs)
      have hlin : 2 * (j.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ) = -(B - (s : ℚ)) := by ring
      rw [hlin]
      linarith
    have hEnd2 : 2 * ((n : ℚ) - (s : ℚ) - 1 - (j.1 : ℚ)) ^ q ≤
        B ^ q - (s : ℚ) ^ q + c * ((n : ℚ) - (s : ℚ) - 1) := by
      have hA_nn : (0 : ℚ) ≤ (n : ℚ) - 2 * (s : ℚ) - 1 := by
        have h2 : ((2 * s + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
          exact_mod_cast (show 2 * s + 1 ≤ n by omega)
        push_cast at h2; linarith
      have hB_nn : (0 : ℚ) ≤ B := by linarith
      have hjen := pow_jensen_two hB_nn hA_nn q
      have havg : (B + ((n : ℚ) - 2 * (s : ℚ) - 1)) / 2 = (n : ℚ) - (s : ℚ) - 1 - (j.1 : ℚ) := by
        ring
      rw [havg] at hjen
      linarith
    set x : ℚ := (k.1 : ℚ) - (j.1 : ℚ)
    set M : ℚ := (n : ℚ) - (s : ℚ) - 1 - (j.1 : ℚ)
    have hx_nn : 0 ≤ x := by
      have : (j.1 : ℚ) ≤ (k.1 : ℚ) := by exact_mod_cast hkj
      linarith
    have hxM : x ≤ M := by
      have h2 : ((k.1 + s + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast (show k.1 + s + 1 ≤ n by omega)
      push_cast at h2; linarith
    by_cases hM0 : M = 0
    · have hx0 : x = 0 := by linarith
      have hkj_eq : (k.1 : ℚ) = (j.1 : ℚ) := by linarith
      rw [hx0, zero_pow (by omega : q ≠ 0), mul_zero, hkj_eq]
      exact hEnd1
    · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans hx_nn hxM) (Ne.symm hM0)
      have hpow_le := mul_pow_le_mul_pow hx_nn hxM (by omega : 1 ≤ q)
      have hcomb : 2 * (M * x ^ q) ≤ (M - x) * (B ^ q - (s : ℚ) ^ q +
          c * (2 * (j.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ))) +
          x * (B ^ q - (s : ℚ) ^ q + c * ((n : ℚ) - (s : ℚ) - 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hEnd1 (sub_nonneg.mpr hxM)
        have h2 := mul_le_mul_of_nonneg_left hEnd2 hx_nn
        linarith
      have hident : (M - x) * (B ^ q - (s : ℚ) ^ q +
          c * (2 * (j.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ))) +
          x * (B ^ q - (s : ℚ) ^ q + c * ((n : ℚ) - (s : ℚ) - 1)) =
          M * (B ^ q - (s : ℚ) ^ q + c * (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ))) := by
        ring
      rw [hident] at hcomb
      nlinarith
  · push Not at hkj
    have hneg : ((k.1 : ℚ) - (j.1 : ℚ)) ^ q = -(((j.1 : ℚ) - (k.1 : ℚ)) ^ q) := by
      have : (k.1 : ℚ) - (j.1 : ℚ) = -((j.1 : ℚ) - (k.1 : ℚ)) := by ring
      rw [this, hq_def, neg_pow_odd]
    rw [hneg]
    have hstep_k : ((j.1 : ℚ) ^ q - ((j.1 : ℚ) - (k.1 : ℚ)) ^ q) ≤ (k.1 : ℚ) * c := by
      have hjs1 : (j.1 : ℚ) ≤ (s : ℚ) - 1 := by
        have h1 : ((j.1 + 1 : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show j.1 + 1 ≤ s by omega)
        push_cast at h1; linarith
      have hjk_nn : (0 : ℚ) ≤ (j.1 : ℚ) - (k.1 : ℚ) := by
        have : (k.1 : ℚ) ≤ (j.1 : ℚ) := by exact_mod_cast (le_of_lt hkj)
        linarith
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · have hk1 : (1 : ℚ) ≤ (k.1 : ℚ) := by exact_mod_cast (show 1 ≤ k.1 by omega)
        have hsec_a := pow_secant_mono hjk_nn
          (by linarith : (j.1 : ℚ) - (k.1 : ℚ) ≤ (j.1 : ℚ) - 1)
          (by linarith : (j.1 : ℚ) - 1 ≤ (j.1 : ℚ)) q
        have hstep_a : (j.1 : ℚ) ^ q - ((j.1 : ℚ) - (k.1 : ℚ)) ^ q ≤
            (k.1 : ℚ) * ((j.1 : ℚ) ^ q - ((j.1 : ℚ) - 1) ^ q) := by linarith
        have hj1_nn : (0 : ℚ) ≤ (j.1 : ℚ) - 1 := by
          have : (1 : ℚ) ≤ (j.1 : ℚ) := by exact_mod_cast (show 1 ≤ j.1 by omega)
          linarith
        have hinc_b := pow_inc_mono hj1_nn (by linarith : (j.1 : ℚ) - 1 ≤ (s : ℚ) - 1)
          (by norm_num : (0 : ℚ) ≤ 1) q
        have hj_eq : (j.1 : ℚ) - 1 + 1 = (j.1 : ℚ) := by ring
        have hs_eq : (s : ℚ) - 1 + 1 = (s : ℚ) := by ring
        rw [hj_eq, hs_eq] at hinc_b
        have hk_nn : (0 : ℚ) ≤ (k.1 : ℚ) := by positivity
        calc (j.1 : ℚ) ^ q - ((j.1 : ℚ) - (k.1 : ℚ)) ^ q
            ≤ (k.1 : ℚ) * ((j.1 : ℚ) ^ q - ((j.1 : ℚ) - 1) ^ q) := hstep_a
          _ ≤ (k.1 : ℚ) * ((s : ℚ) ^ q - ((s : ℚ) - 1) ^ q) :=
              mul_le_mul_of_nonneg_left hinc_b hk_nn
          _ ≤ (k.1 : ℚ) * c := mul_le_mul_of_nonneg_left hcL1 hk_nn
    have hstep_j : 2 * (((s : ℚ) - 1) ^ q - (j.1 : ℚ) ^ q) ≤
        ((n : ℚ) - 1 - 2 * (j.1 : ℚ)) ^ q - ((n : ℚ) - 2 * (s : ℚ) + 1) ^ q := by
      set h := (s : ℚ) - 1 - (j.1 : ℚ)
      have hh_nn : 0 ≤ h := by
        have h1 : ((j.1 + 1 : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show j.1 + 1 ≤ s by omega)
        push_cast at h1; linarith
      set A0 := (n : ℚ) - 2 * (s : ℚ) + 1
      have hA0_ge : (s : ℚ) - 1 ≤ A0 := by
        have : (3 * s : ℚ) ≤ (n : ℚ) := by exact_mod_cast h3s
        linarith
      have hj_nn : (0 : ℚ) ≤ (j.1 : ℚ) := by positivity
      have hinc1 := pow_inc_mono hj_nn (by linarith : (j.1 : ℚ) ≤ A0) hh_nn q
      have hinc2 := pow_inc_mono hj_nn (by linarith : (j.1 : ℚ) ≤ A0 + h) hh_nn q
      have h1 : (j.1 : ℚ) + h = (s : ℚ) - 1 := by ring
      have h2 : A0 + h + h = (n : ℚ) - 1 - 2 * (j.1 : ℚ) := by ring
      rw [h1] at hinc1 hinc2
      rw [h2] at hinc2
      linarith
    linarith

/-- Master LP-duality theorem: if `1 ≤ s`, `3 * s ≤ n`, and `s` is a discrete local maximizer
of `G(n, 2r+1, ·)` (meaning `G(s) ≥ G(s - 1)` and `G(s) ≥ G(s + 1)`), then
`F n (2*r + 1) σ ≤ G n (2*r + 1) s` for EVERY permutation `σ ∈ S_n`. -/
theorem F_le_G_of_local_max (n r s : ℕ) (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hprev : G n (2 * r + 1) (s - 1) ≤ G n (2 * r + 1) s)
    (hnext : G n (2 * r + 1) (s + 1) ≤ G n (2 * r + 1) s)
    (σ : Equiv.Perm (Fin n)) :
    F n (2 * r + 1) σ ≤ G n (2 * r + 1) s := by
  set q := 2 * r + 1 with hq_def
  have hns1_pos : (0 : ℚ) < (n : ℚ) - (s : ℚ) - 1 := by
    have h1 : (s : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast (show s + 2 ≤ n by omega)
    linarith
  set L1 : ℚ := (s : ℚ) ^ q - ((s : ℚ) - 1) ^ q
  set U1 : ℚ := ((s : ℚ) + 1) ^ q - (s : ℚ) ^ q
  set L2 : ℚ := (((n : ℚ) - 2 * (s : ℚ) - 1) ^ q + (s : ℚ) ^ q) / ((n : ℚ) - (s : ℚ) - 1)
  set U2 : ℚ := (((n : ℚ) - 2 * (s : ℚ) + 1) ^ q - (s : ℚ) ^ q + 2 * ((s : ℚ) - 1) ^ q) /
    ((n : ℚ) - (s : ℚ) - 1)
  set c : ℚ := max L1 L2
  have hcL1 : L1 ≤ c := le_max_left L1 L2
  have hcL2 : L2 ≤ c := le_max_right L1 L2
  have hL1U1 : L1 ≤ U1 := by
    have hs_nn : (0 : ℚ) ≤ (s : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs1
      linarith
    have key := pow_inc_mono hs_nn (by linarith : (s : ℚ) - 1 ≤ (s : ℚ))
      (by norm_num : (0 : ℚ) ≤ 1) q
    have h1 : (s : ℚ) - 1 + 1 = (s : ℚ) := by ring
    rw [h1] at key
    exact key
  have hL1U2 : L1 ≤ U2 := by
    rw [le_div_iff₀ hns1_pos]
    have hdiff := G_diff_succ n q (s - 1)
    have hs_eq : (s - 1) + 1 = s := by omega
    rw [hs_eq] at hdiff
    have hge : (0 : ℤ) ≤ G n q s - G n q (s - 1) := by linarith
    rw [hdiff] at hge
    have hcast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    rw [hcast] at hge
    have hgeQ : (0 : ℚ) ≤ (((n : ℚ) - 2 * ((s : ℚ) - 1) - 1) ^ q + ((s : ℚ) - 1) ^ q -
        ((n : ℚ) - ((s : ℚ) - 1) - 1) * ((((s : ℚ) - 1) + 1) ^ q - ((s : ℚ) - 1) ^ q)) := by
      exact_mod_cast hge
    have ha1 : (n : ℚ) - 2 * ((s : ℚ) - 1) - 1 = (n : ℚ) - 2 * (s : ℚ) + 1 := by ring
    have ha2 : (s : ℚ) - 1 + 1 = (s : ℚ) := by ring
    rw [ha1, ha2] at hgeQ
    linarith
  have hL2U1 : L2 ≤ U1 := by
    rw [div_le_iff₀ hns1_pos]
    have hdiff := G_diff_succ n q s
    have hle : G n q (s + 1) - G n q s ≤ 0 := by linarith
    rw [hdiff] at hle
    have hleQ : ((n : ℚ) - 2 * (s : ℚ) - 1) ^ q + (s : ℚ) ^ q -
        ((n : ℚ) - (s : ℚ) - 1) * (((s : ℚ) + 1) ^ q - (s : ℚ) ^ q) ≤ 0 := by
      exact_mod_cast hle
    linarith
  have hL2U2 : L2 ≤ U2 := by
    rw [div_le_div_iff_of_pos_right hns1_pos]
    set a : ℚ := (n : ℚ) - 2 * (s : ℚ)
    have ha_ge_s : (s : ℚ) ≤ a := by
      have : (3 * s : ℚ) ≤ (n : ℚ) := by exact_mod_cast h3s
      linarith
    have hs1_nn : (0 : ℚ) ≤ (s : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs1
      linarith
    have hinc1 := pow_inc_mono hs1_nn (by linarith : (s : ℚ) - 1 ≤ a - 1)
      (by norm_num : (0 : ℚ) ≤ 1) q
    have hinc2 := pow_inc_mono hs1_nn (by linarith : (s : ℚ) - 1 ≤ a)
      (by norm_num : (0 : ℚ) ≤ 1) q
    have hs_eq : (s : ℚ) - 1 + 1 = (s : ℚ) := by ring
    have ha_eq : a - 1 + 1 = a := by ring
    rw [hs_eq, ha_eq] at hinc1
    rw [hs_eq] at hinc2
    have h1 : (n : ℚ) - 2 * (s : ℚ) - 1 = a - 1 := by ring
    have h2 : (n : ℚ) - 2 * (s : ℚ) + 1 = a + 1 := by ring
    rw [h1, h2]
    linarith
  have hcU1 : c ≤ U1 := max_le hL1U1 hL2U1
  have hcU2 : c ≤ U2 := max_le hL1U2 hL2U2
  have hcL2_mul : ((n : ℚ) - 2 * (s : ℚ) - 1) ^ q + (s : ℚ) ^ q ≤ c * ((n : ℚ) - (s : ℚ) - 1) := by
    rwa [div_le_iff₀ hns1_pos] at hcL2
  have hcU2_mul : c * ((n : ℚ) - (s : ℚ) - 1) ≤
      ((n : ℚ) - 2 * (s : ℚ) + 1) ^ q - (s : ℚ) ^ q + 2 * ((s : ℚ) - 1) ^ q := by
    rwa [le_div_iff₀ hns1_pos] at hcU2
  let u : Fin n → ℚ := fun k =>
    if k.1 < n - s then
      (-(s : ℚ) ^ q + c * (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ))) / 2
    else
      ((2 * (k.1 : ℚ) + 1 - (n : ℚ)) ^ q) / 2
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun j => ⟨n - 1 - j.1, by omega⟩
      invFun := fun j => ⟨n - 1 - j.1, by omega⟩
      left_inv := fun j => by ext; dsimp; omega
      right_inv := fun j => by ext; dsimp; omega }
  let v : Fin n → ℚ := fun j => u (rev j)
  have hrev_val : ∀ j : Fin n, ((rev j).1 : ℚ) = (n : ℚ) - 1 - (j.1 : ℚ) := by
    intro j
    simp only [rev, Equiv.coe_fn_mk]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hQ3_uv : ∀ k j : Fin n, k.1 < n - s → j.1 < s →
      ((k.1 : ℚ) - (j.1 : ℚ)) ^ q ≤ u k + v j := by
    intro k j hk hj
    have hrev_ge : ¬((rev j).1 < n - s) := by simp only [rev, Equiv.coe_fn_mk]; omega
    simp only [u, v, hk, hrev_ge, ↓reduceIte, hrev_val]
    have h2 := dual_quadrant3 h3s hcL1 hcU1 hcL2_mul hcU2_mul hk hj
    have heq : 2 * ((n : ℚ) - 1 - (j.1 : ℚ)) + 1 - (n : ℚ) = (n : ℚ) - 1 - 2 * (j.1 : ℚ) := by ring
    rw [heq]
    linarith
  have hdual : ∀ k j : Fin n, ((k.1 : ℚ) - (j.1 : ℚ)) ^ q ≤ u k + v j := by
    intro k j
    by_cases hk : k.1 < n - s
    · by_cases hj : j.1 < s
      · exact hQ3_uv k j hk hj
      · have hrev_lt : (rev j).1 < n - s := by simp only [rev, Equiv.coe_fn_mk]; omega
        simp only [u, v, hk, hrev_lt, ↓reduceIte, hrev_val]
        have hsum_eq : (-(s : ℚ) ^ q + c * (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ))) / 2 +
            (-(s : ℚ) ^ q + c * (2 * ((n : ℚ) - 1 - (j.1 : ℚ)) + 1 - (n : ℚ) + (s : ℚ))) / 2 =
            -(s : ℚ) ^ q + c * ((s : ℚ) - ((j.1 : ℚ) - (k.1 : ℚ))) := by ring
        rw [hsum_eq]
        exact dual_quadrant1 hs1 h3s hcL1 hcU1 hcL2_mul hk hj
    · by_cases hj : j.1 < s
      · have hrev_ge : ¬((rev j).1 < n - s) := by simp only [rev, Equiv.coe_fn_mk]; omega
        simp only [u, v, hk, hrev_ge, ↓reduceIte, hrev_val]
        set A : ℚ := 2 * (k.1 : ℚ) + 1 - (n : ℚ)
        set B : ℚ := (n : ℚ) - 1 - 2 * (j.1 : ℚ)
        have hA_nn : 0 ≤ A := by
          have h1 : (n : ℚ) ≤ ((2 * k.1 + 1 : ℕ) : ℚ) := by
            exact_mod_cast (show n ≤ 2 * k.1 + 1 by omega)
          push_cast at h1; linarith
        have hB_nn : 0 ≤ B := by
          have h1 : ((2 * j.1 + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
            exact_mod_cast (show 2 * j.1 + 1 ≤ n by omega)
          push_cast at h1; linarith
        have hjen := pow_jensen_two hA_nn hB_nn q
        have havg : (A + B) / 2 = (k.1 : ℚ) - (j.1 : ℚ) := by ring
        have hBeq : 2 * ((n : ℚ) - 1 - (j.1 : ℚ)) + 1 - (n : ℚ) = B := by ring
        rw [havg] at hjen
        rw [hBeq]
        linarith
      · have hk' : (rev j).1 < n - s := by simp only [rev, Equiv.coe_fn_mk]; omega
        have hj' : (rev k).1 < s := by simp only [rev, Equiv.coe_fn_mk]; omega
        have hsym := hQ3_uv (rev j) (rev k) hk' hj'
        have hdiff_eq : ((rev j).1 : ℚ) - ((rev k).1 : ℚ) = (k.1 : ℚ) - (j.1 : ℚ) := by
          rw [hrev_val j, hrev_val k]; ring
        have hv_rev : v (rev k) = u k := by
          simp only [v]
          have : rev (rev k) = k := rev.left_inv k
          rw [this]
        rw [hdiff_eq, hv_rev, add_comm] at hsym
        exact hsym
  -- Sum the dual inequality over all k : Fin n and evaluate ∑ (u k + v k) = G n q s
  have hsum_le : (F n q σ : ℚ) ≤ ∑ k : Fin n, (u k + v (σ k)) := by
    unfold F
    push_cast
    exact Finset.sum_le_sum fun k _ => hdual k (σ k)
  have hsum_perm : ∑ k : Fin n, (u k + v (σ k)) = ∑ k : Fin n, (u k + v k) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp σ v
  have hsum_v : ∑ k : Fin n, v k = ∑ k : Fin n, u k := Equiv.sum_comp rev u
  have hsum_u : 2 * ∑ k : Fin n, u k = (G n q s : ℚ) := by
    have hsplit : ∑ k : Fin n, u k =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s), u k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬(k.1 < n - s)), u k) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hp1 : 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s), u k =
        -((n : ℚ) - (s : ℚ)) * (s : ℚ) ^ q := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
          2 * u k = -(s : ℚ) ^ q + c * (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ)) := by
        intro k hk
        have hlt : k.1 < n - s := (Finset.mem_filter.mp hk).2
        simp only [u, hlt, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
          (2 * (k.1 : ℚ) + 1 - (n : ℚ) + (s : ℚ)) =
          ∑ i ∈ Finset.range (n - s), (2 * (i : ℚ) + 1 - ((n - s : ℕ) : ℚ)) := by
        refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro i hi
          have hi' : i < n - s := Finset.mem_range.mp hi
          exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩
        · intro k _
          rw [Nat.cast_sub (by omega : s ≤ n)]; ring
      have hzero : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1 - (m : ℚ)) = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have h1 : ∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1 - ((m + 1 : ℕ) : ℚ)) =
              (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1 - (m : ℚ))) - (m : ℚ) := by
            have hsub : ∀ i ∈ Finset.range m,
                (2 * (i : ℚ) + 1 - ((m + 1 : ℕ) : ℚ)) =
                (2 * (i : ℚ) + 1 - (m : ℚ)) - 1 := by
              intro i _; push_cast; ring
            rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one]
          rw [h1, ih]; push_cast; ring
      rw [hbij, hzero (n - s), mul_zero, add_zero, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun k : Fin n => k.1 < n - s)).card = n - s := by
        refine (Finset.card_bij (t := Finset.range (n - s)) (fun (k : Fin n) _ => k.1) ?_ ?_ ?_).trans
          (Finset.card_range (n - s))
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro i hi
          have hi' : i < n - s := Finset.mem_range.mp hi
          exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩
      rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega : s ≤ n)]
      ring
    have hp2 : 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬(k.1 < n - s)), u k =
        ∑ j ∈ Finset.range s, ((n : ℚ) - 2 * (s : ℚ) + 1 + 2 * (j : ℚ)) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k.1 - (n - s)) ?_ ?_ ?_ ?_
      · intro k hk
        have hge : ¬(k.1 < n - s) := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k1 hk1 k2 hk2 h
        have h1 : ¬(k1.1 < n - s) := (Finset.mem_filter.mp hk1).2
        have h2 : ¬(k2.1 < n - s) := (Finset.mem_filter.mp hk2).2
        exact Fin.ext (by omega)
      · intro j hj
        have hj' : j < s := Finset.mem_range.mp hj
        exact ⟨⟨n - s + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro k hk
        have hge : ¬(k.1 < n - s) := (Finset.mem_filter.mp hk).2
        simp only [u, hge, ↓reduceIte]
        have hle : n - s ≤ k.1 := by omega
        have hcast : ((k.1 - (n - s) : ℕ) : ℚ) = (k.1 : ℚ) - ((n : ℚ) - (s : ℚ)) := by
          rw [Nat.cast_sub hle, Nat.cast_sub (by omega : s ≤ n)]
        rw [hcast]
        ring
    unfold G
    push_cast
    linarith
  have hfinalQ : (F n q σ : ℚ) ≤ (G n q s : ℚ) := by
    calc (F n q σ : ℚ) ≤ ∑ k : Fin n, (u k + v (σ k)) := hsum_le
      _ = ∑ k : Fin n, (u k + v k) := hsum_perm
      _ = ∑ k : Fin n, u k + ∑ k : Fin n, v k := Finset.sum_add_distrib
      _ = 2 * ∑ k : Fin n, u k := by rw [hsum_v]; ring
      _ = (G n q s : ℚ) := hsum_u
  exact_mod_cast hfinalQ

/-! ### 5. Main Theorem: Pain's Conjecture for All Odd Powers `q = 2r + 1 ≥ 3` and All `n ≥ 1` -/

/-- For `n ≤ 2` and any odd exponent `q = 2*r + 1`, `F n q σ = 0` for every `σ ∈ S_n`. -/
theorem F_triv_le_two (n r : ℕ) (hn : n ≤ 2) (σ : Equiv.Perm (Fin n)) :
    F n (2 * r + 1) σ = 0 := by
  unfold F
  match n with
  | 0 => simp
  | 1 =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp [zero_pow (by omega : 2 * r + 1 ≠ 0)]
  | 2 =>
    rw [Fin.sum_univ_two]
    have hne : (σ 0).1 ≠ (σ 1).1 := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
    have h0 : (σ 0).1 = 0 ∨ (σ 0).1 = 1 := by omega
    have h1 : (σ 1).1 = 0 ∨ (σ 1).1 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · simp [h0, h1, zero_pow (by omega : 2 * r + 1 ≠ 0)]
    · simp only [Fin.val_zero, Fin.val_one, h0, h1, Nat.cast_zero, Nat.cast_one, zero_sub, sub_zero]
      rw [neg_pow_odd, one_pow]; ring
    · exact absurd (h0.trans h1.symm) hne

/-- **Main Theorem (Pain's Conjecture for All Odd Powers)**:
For every integer `n ≥ 1` and every odd integer `q = 2*r + 1 ≥ 3`, there exists `s ≤ n / 2`
(with `1 ≤ s` and `3 * s ≤ n` whenever `n ≥ 3`) such that `shiftRevPerm n s` maximizes
`F n q σ` over all `σ ∈ S_n`. -/
theorem odd_power_perm_max_eq (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ s : ℕ, ∃ hs : s ≤ n / 2,
      (3 ≤ n → 1 ≤ s ∧ 3 * s ≤ n) ∧
      (∀ σ : Equiv.Perm (Fin n), F n (2 * r + 1) σ ≤ G n (2 * r + 1) s) ∧
      F n (2 * r + 1) (shiftRevPerm n s (by omega)) = G n (2 * r + 1) s := by
  by_cases hn3 : n < 3
  · refine ⟨0, Nat.zero_le _, fun h => by omega, fun σ => ?_, ?_⟩
    · rw [F_triv_le_two n r (by omega) σ]
      simp [G, zero_pow (by omega : 2 * r + 1 ≠ 0)]
    · exact F_shiftRevPerm n r 0 (by omega)
  · push Not at hn3
    have hne : (Finset.range (n / 2 + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (Finset.range (n / 2 + 1))
      (fun t => G n (2 * r + 1) t) hne
    have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      have h1_mem : 1 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
      have hle := hs_max 1 h1_mem
      have hG0 : G n (2 * r + 1) 0 = 0 := by simp [G, zero_pow (by omega : 2 * r + 1 ≠ 0)]
      have hG1 : G n (2 * r + 1) 1 = ((n : ℤ) - 1) ^ (2 * r + 1) - ((n : ℤ) - 1) := by
        simp [G]; ring
      rw [hG0, hG1] at hle
      have hn1 : (2 : ℤ) ≤ (n : ℤ) - 1 := by omega
      have hpow : ((n : ℤ) - 1) ^ 3 ≤ ((n : ℤ) - 1) ^ (2 * r + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hgt : (n : ℤ) - 1 < ((n : ℤ) - 1) ^ 3 := by
        have hfac : ((n : ℤ) - 1) ^ 3 - ((n : ℤ) - 1) = ((n : ℤ) - 2) * ((n : ℤ) - 1) * (n : ℤ) := by
          ring
        have ha : (0 : ℤ) < (n : ℤ) - 2 := by omega
        have hb : (0 : ℤ) < (n : ℤ) - 1 := by omega
        have hc : (0 : ℤ) < (n : ℤ) := by omega
        have hpos : (0 : ℤ) < ((n : ℤ) - 2) * ((n : ℤ) - 1) * (n : ℤ) := by positivity
        linarith
      linarith
    have h3s : 3 * s ≤ n := by
      by_contra hgt
      have hge : n + 1 ≤ 3 * s := by omega
      have hs2 : 2 ≤ s := by omega
      have hdec := G_decrease_above_third n r s hr hs2 (by omega) hge
      have hprev_mem : s - 1 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
      have hle := hs_max (s - 1) hprev_mem
      linarith
    have hprev : G n (2 * r + 1) (s - 1) ≤ G n (2 * r + 1) s :=
      hs_max (s - 1) (Finset.mem_range.mpr (by omega))
    have hnext : G n (2 * r + 1) (s + 1) ≤ G n (2 * r + 1) s := by
      by_cases hlt : s + 1 ≤ n / 2
      · exact hs_max (s + 1) (Finset.mem_range.mpr (by omega))
      · have hn3_eq : n = 3 := by omega
        have hs1_eq : s = 1 := by omega
        subst hn3_eq; subst hs1_eq
        have hdiff := G_diff_succ 3 (2 * r + 1) 1
        have hle0 : G 3 (2 * r + 1) 2 - G 3 (2 * r + 1) 1 ≤ 0 := by
          rw [hdiff]
          norm_num
          have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ (2 * r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        linarith
    refine ⟨s, hs_le, fun _ => ⟨hs1, h3s⟩, fun σ =>
      F_le_G_of_local_max n r s hs1 h3s hprev hnext σ,
      F_shiftRevPerm n r s (by omega)⟩

/-! ### 6. Exact Closed-Form Theorems for `q = 3` and `q = 5` and Sharp Sandwich -/

/-- Exact closed-form polynomial for `q = 3`:
`G(n, 3, s) = s * (n - s - 1) * (n - s) * (n - s + 1)`. -/
theorem G_cube_closed_form (n s : ℕ) :
    G n 3 s = (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  induction s with
  | zero => simp [G]
  | succ s ih =>
    have hdiff := G_diff_succ n 3 s
    have : G n 3 (s + 1) = G n 3 s + (G n 3 (s + 1) - G n 3 s) := by ring
    rw [this, hdiff, ih]
    push_cast
    ring

/-- **Exact Closed-Form Global Maximum for `q = 3`**:
For every `n ≥ 1`, letting `s = (n + 1) / 4`, we have
`max_{σ ∈ S_n} ∑ (k - σ(k))^3 = s * (n - s - 1) * (n - s) * (n - s + 1)`,
attained by `shiftRevPerm n s`. -/
theorem cube_perm_max_exact (n : ℕ) (hn : 1 ≤ n) :
    let s := (n + 1) / 4
    (∀ σ : Equiv.Perm (Fin n),
      F n 3 σ ≤ (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1)) ∧
    F n 3 (shiftRevPerm n s (by omega)) =
      (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  intro s
  have hval : F n 3 (shiftRevPerm n s (by omega)) =
      (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, F_shiftRevPerm n 1 s (by omega),
      show 2 * 1 + 1 = 3 from rfl, G_cube_closed_form]
  refine ⟨fun σ => ?_, hval⟩
  by_cases hn3 : n < 3
  · rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, F_triv_le_two n 1 (by omega) σ]
    have hs0 : s = 0 := by omega
    simp [hs0]
  · push Not at hn3
    have hs1 : 1 ≤ s := by omega
    have h3s : 3 * s ≤ n := by omega
    have hprev : G n 3 (s - 1) ≤ G n 3 s := by
      rw [G_cube_closed_form, G_cube_closed_form]
      have hcast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      rw [hcast]
      have hfactor : (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) -
          ((s : ℤ) - 1) * ((n : ℤ) - ((s : ℤ) - 1) - 1) * ((n : ℤ) - ((s : ℤ) - 1)) *
            ((n : ℤ) - ((s : ℤ) - 1) + 1) =
          ((n : ℤ) - s) * ((n : ℤ) - s + 1) * ((n : ℤ) - 4 * s + 2) := by ring
      have h1 : (0 : ℤ) ≤ (n : ℤ) - s := by omega
      have h2 : (0 : ℤ) ≤ (n : ℤ) - s + 1 := by omega
      have h3 : (0 : ℤ) ≤ (n : ℤ) - 4 * s + 2 := by omega
      have hprod : 0 ≤ ((n : ℤ) - s) * ((n : ℤ) - s + 1) * ((n : ℤ) - 4 * s + 2) := by positivity
      linarith
    have hnext : G n 3 (s + 1) ≤ G n 3 s := by
      rw [G_cube_closed_form, G_cube_closed_form]
      push_cast
      have hfactor : (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) -
          ((s : ℤ) + 1) * ((n : ℤ) - ((s : ℤ) + 1) - 1) * ((n : ℤ) - ((s : ℤ) + 1)) *
            ((n : ℤ) - ((s : ℤ) + 1) + 1) =
          ((n : ℤ) - s - 1) * ((n : ℤ) - s) * (4 * (s : ℤ) + 2 - (n : ℤ)) := by ring
      have h1 : (0 : ℤ) ≤ (n : ℤ) - s - 1 := by omega
      have h2 : (0 : ℤ) ≤ (n : ℤ) - s := by omega
      have h3 : (0 : ℤ) ≤ 4 * (s : ℤ) + 2 - (n : ℤ) := by omega
      have hprod : 0 ≤ ((n : ℤ) - s - 1) * ((n : ℤ) - s) * (4 * (s : ℤ) + 2 - (n : ℤ)) := by
        positivity
      linarith
    have hbound := F_le_G_of_local_max n 1 s hs1 h3s hprev hnext σ
    rw [show 2 * 1 + 1 = 3 from rfl, G_cube_closed_form] at hbound
    exact hbound

/-- Exact closed-form polynomial for `q = 5`:
`3 * G(n, 5, s) = s * (n - s - 1) * (n - s) * (n - s + 1) * (3*n^2 - 6*n*s + 13*s^2 - 7)`. -/
theorem G_fifth_closed_form (n s : ℕ) :
    3 * G n 5 s = (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) *
      (3 * (n : ℤ) ^ 2 - 6 * (n : ℤ) * s + 13 * (s : ℤ) ^ 2 - 7) := by
  induction s with
  | zero => simp [G]
  | succ s ih =>
    have hdiff := G_diff_succ n 5 s
    have : 3 * G n 5 (s + 1) = 3 * G n 5 s + 3 * (G n 5 (s + 1) - G n 5 s) := by ring
    rw [this, hdiff, ih]
    push_cast
    ring

/-- Sharp non-asymptotic sandwich for `q = 3`:
for every `n : ℕ`, `27 * n^4 - 120 * n^2 ≤ 256 * F_3^{max}(n) ≤ 27 * n^4`. -/
theorem cube_asymptotic_sandwich (n : ℕ) :
    let s := (n + 1) / 4
    let M : ℤ := (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1)
    27 * (n : ℤ) ^ 4 - 120 * (n : ℤ) ^ 2 ≤ 256 * M ∧ 256 * M ≤ 27 * (n : ℤ) ^ 4 := by
  intro s M
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  set k := n / 4
  rcases hmod with h0 | h1 | h2 | h3
  · have hn_eq : (n : ℤ) = 4 * (k : ℤ) := by omega
    have hs_eq : (s : ℤ) = (k : ℤ) := by omega
    have hdiff : 27 * (n : ℤ) ^ 4 - 256 * M = 768 * (k : ℤ) ^ 2 := by
      dsimp only [M]; rw [hn_eq, hs_eq]; ring
    have h120 : 120 * (n : ℤ) ^ 2 = 1920 * (k : ℤ) ^ 2 := by rw [hn_eq]; ring
    constructor <;> nlinarith
  · have hn_eq : (n : ℤ) = 4 * (k : ℤ) + 1 := by omega
    have hs_eq : (s : ℤ) = (k : ℤ) := by omega
    have hdiff : 27 * (n : ℤ) ^ 4 - 256 * M = 1056 * (k : ℤ) ^ 2 + 432 * (k : ℤ) + 27 := by
      dsimp only [M]; rw [hn_eq, hs_eq]; ring
    have h120 : 120 * (n : ℤ) ^ 2 = 1920 * (k : ℤ) ^ 2 + 960 * (k : ℤ) + 120 := by
      rw [hn_eq]; ring
    constructor <;> nlinarith
  · have hn_eq : (n : ℤ) = 4 * (k : ℤ) + 2 := by omega
    have hs_eq : (s : ℤ) = (k : ℤ) := by omega
    have hdiff : 27 * (n : ℤ) ^ 4 - 256 * M = 1920 * (k : ℤ) ^ 2 + 1920 * (k : ℤ) + 432 := by
      dsimp only [M]; rw [hn_eq, hs_eq]; ring
    have h120 : 120 * (n : ℤ) ^ 2 = 1920 * (k : ℤ) ^ 2 + 1920 * (k : ℤ) + 480 := by
      rw [hn_eq]; ring
    constructor <;> nlinarith
  · have hn_eq : (n : ℤ) = 4 * (k : ℤ) + 3 := by omega
    have hs_eq : (s : ℤ) = (k : ℤ) + 1 := by omega
    have hdiff : 27 * (n : ℤ) ^ 4 - 256 * M = 1056 * (k : ℤ) ^ 2 + 1680 * (k : ℤ) + 651 := by
      dsimp only [M]; rw [hn_eq, hs_eq]; ring
    have h120 : 120 * (n : ℤ) ^ 2 = 1920 * (k : ℤ) ^ 2 + 2880 * (k : ℤ) + 1080 := by
      rw [hn_eq]; ring
    constructor <;> nlinarith

end OddPowerPermMax

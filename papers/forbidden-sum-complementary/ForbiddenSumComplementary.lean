import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push

/-!
# Generalized $m$-Term Forbidden-Sum Complementary Sequences (OEIS A394676 & All $m \ge 3$)

For every integer $m \ge 3$, consider the unique strictly increasing complementary sequences
$(a_n)_{n \ge 1}$ and $(b_k)_{k \ge 1}$ partitioning $\mathbb{Z}_{>0}$ such that
$$b_k = \sum_{j=0}^{m-1} a_{k+j} \qquad (k \ge 1).$$
For $m = 3$ this is OEIS A394576, and for $m = 4$ this is OEIS A394676 (Hoang Xuan Thanh, 2026).

We prove existence, uniqueness, the exact self-referential trapezoidal wave formula for the offset
$e(k) = b_k - (m+1)k$, the sharp universal envelope bounds
$$0 \le \left\lfloor \frac{(m+1)n - 1}{m} \right\rfloor - a_n \le \left\lfloor \frac{m}{2} \right\rfloor,$$
the exact maximal stable-block lengths $L_m(k) = m^{2(k-1)} + m - 1$ and closed-form endpoints
$S_m(k), E_m(k)$, resolving OEIS A394676 Conjectures 1 and 2 (and correcting the off-by-1 starting
index typo for $k \ge 3$ in the OEIS comment) as well as all three conjectures of OEIS A394576.
-/

namespace ForbiddenSumComplementary

open Finset

/-! ## Section 1: Wave Parameters $M$, $\Delta_t$, $u_t$, $v_t$ and Closed Forms -/

/-- Wave amplitude $M(m) = (m + 1)(m - 2) / 2$. -/
def M_val (m : ℕ) : ℕ := (m + 1) * (m - 2) / 2

lemma two_mul_M_val (m : ℕ) (hm : 3 ≤ m) : 2 * M_val m = (m + 1) * (m - 2) := by
  unfold M_val
  have heven : 2 ∣ (m + 1) * (m - 2) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨k - 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨k + 1, by omega⟩ _
  exact Nat.mul_div_cancel' heven

lemma M_val_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ M_val m := by
  have h := two_mul_M_val m hm
  have h1 : 4 ≤ (m + 1) * (m - 2) := by zify [show 2 ≤ m by omega]; nlinarith
  omega

/-- Step spacing $\Delta_t(m)$ in Phase $t$: $\Delta_0 = 1$,
$\Delta_{t+1} = m \Delta_t - 1$ (even $t$), $\Delta_{t+1} = m \Delta_t + 1$ (odd $t$). -/
def delta_val (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if t % 2 = 0 then m * delta_val m t - 1 else m * delta_val m t + 1

lemma delta_val_pos (m t : ℕ) (hm : 3 ≤ m) : 1 ≤ delta_val m t := by
  induction t with
  | zero => simp [delta_val]
  | succ t ih =>
    simp only [delta_val]
    split_ifs
    · have : 3 ≤ m * delta_val m t := by nlinarith
      omega
    · nlinarith

lemma delta_val_closed_even (m j : ℕ) (hm : 3 ≤ m) :
    (m + 1) * delta_val m (2 * j) = m ^ (2 * j + 1) + 1 := by
  induction j with
  | zero => simp [delta_val]
  | succ j ih =>
    have hpos : 1 ≤ delta_val m (2 * j) := delta_val_pos m (2 * j) hm
    have h1 : delta_val m (2 * j + 1) = m * delta_val m (2 * j) - 1 := by
      simp [delta_val]
    have h2 : delta_val m (2 * j + 2) = m * delta_val m (2 * j + 1) + 1 := by
      simp [delta_val]
    have hpow : m ^ (2 * j + 2 + 1) = m * m * m ^ (2 * j + 1) := by ring
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, h2, h1, hpow]
    have hge : 1 ≤ m * delta_val m (2 * j) := by nlinarith
    zify [hge] at *
    nlinarith

lemma delta_val_closed_odd (m j : ℕ) (hm : 3 ≤ m) :
    (m + 1) * delta_val m (2 * j + 1) + 1 = m ^ (2 * j + 2) := by
  have he := delta_val_closed_even m j hm
  have hpos : 1 ≤ delta_val m (2 * j) := delta_val_pos m (2 * j) hm
  have h1 : delta_val m (2 * j + 1) = m * delta_val m (2 * j) - 1 := by simp [delta_val]
  rw [h1]
  have hge : 1 ≤ m * delta_val m (2 * j) := by nlinarith
  have hpow : m ^ (2 * j + 2) = m * m ^ (2 * j + 1) := by ring
  rw [hpow]
  zify [hge] at *
  nlinarith

/-- Starting step index $u_t(m)$ of Phase $t$: $u_0 = 1$,
$u_{2j+1} = m u_{2j} + M$, $u_{2j+2} = m u_{2j+1} + 1$. -/
def u_val (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if t % 2 = 0 then m * u_val m t + M_val m else m * u_val m t + 1

/-- Ending step index $v_t(m) = u_t(m) + (M(m) - 1) \Delta_t(m)$ of Phase $t$. -/
def v_val (m t : ℕ) : ℕ := u_val m t + (M_val m - 1) * delta_val m t

lemma u_val_pos (m t : ℕ) (hm : 3 ≤ m) : 1 ≤ u_val m t := by
  induction t with
  | zero => simp [u_val]
  | succ t ih =>
    simp only [u_val]
    split_ifs
    · have := M_val_ge_two m hm; nlinarith
    · nlinarith

lemma u_sub_v_eq_pow (m t : ℕ) (hm : 3 ≤ m) :
    v_val m t + m ^ (t + 1) = u_val m (t + 1) := by
  induction t with
  | zero =>
    have hM := M_val_ge_two m hm
    have hu0 : u_val m 0 = 1 := rfl
    have hu1 : u_val m 1 = m + M_val m := by simp [u_val]
    have hd0 : delta_val m 0 = 1 := rfl
    unfold v_val; rw [hu0, hu1, hd0]; simp only [mul_one, zero_add, pow_one]; omega
  | succ t ih =>
    have hM := M_val_ge_two m hm
    rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hdp := delta_val_pos m (2 * j) hm
      have hu1 : u_val m (2 * j + 1) = m * u_val m (2 * j) + M_val m := by simp [u_val]
      have hu2 : u_val m (2 * j + 2) = m * u_val m (2 * j + 1) + 1 := by simp [u_val]
      have hd1 : delta_val m (2 * j + 1) = m * delta_val m (2 * j) - 1 := by simp [delta_val]
      unfold v_val at ih ⊢
      rw [show j + j = 2 * j by omega] at ih ⊢
      rw [hu2, hd1]
      have hge1 : 1 ≤ m * delta_val m (2 * j) := by nlinarith
      have hpow : m ^ (2 * j + 1 + 1) = m * m ^ (2 * j + 1) := by ring
      rw [hpow]
      zify [show 1 ≤ M_val m by omega, hge1] at ih hu1 ⊢
      nlinarith
    · have hu1 : u_val m (2 * j + 2) = m * u_val m (2 * j + 1) + 1 := by simp [u_val]
      have hu2 : u_val m (2 * j + 3) = m * u_val m (2 * j + 2) + M_val m := by
        simp [u_val, show (2 * j + 2) % 2 = 0 by omega]
      have hd1 : delta_val m (2 * j + 2) = m * delta_val m (2 * j + 1) + 1 := by simp [delta_val]
      unfold v_val at ih ⊢
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at ih ⊢
      rw [hu2, hd1]
      have hpow : m ^ (2 * j + 2 + 1) = m * m ^ (2 * j + 2) := by ring
      rw [hpow]
      zify [show 1 ≤ M_val m by omega] at ih hu1 ⊢
      nlinarith

lemma v_val_lt_u_val_succ (m t : ℕ) (hm : 3 ≤ m) :
    v_val m t < u_val m (t + 1) := by
  have h := u_sub_v_eq_pow m t hm
  have hpow : 1 ≤ m ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma u_val_strictMono (m : ℕ) (hm : 3 ≤ m) : StrictMono (u_val m) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have h1 : u_val m t ≤ v_val m t := Nat.le_add_right _ _
  have h2 := v_val_lt_u_val_succ m t hm
  omega

lemma u_val_gt_id (m t : ℕ) (hm : 3 ≤ m) : t < u_val m t := by
  induction t with
  | zero => simp [u_val]
  | succ t ih =>
    have hlt : u_val m t < u_val m (t + 1) := u_val_strictMono m hm (Nat.lt_succ_self t)
    omega

/-- Closed form for $u_{2j}(m)$: $2(m+1) u_{2j}(m) + (m^2 - 2) = m(m+2) m^{2j}$. -/
theorem u_even_closed_form (m j : ℕ) (hm : 3 ≤ m) :
    2 * (m + 1) * u_val m (2 * j) + (m ^ 2 - 2) = m * (m + 2) * m ^ (2 * j) := by
  have hM := two_mul_M_val m hm
  induction j with
  | zero =>
    simp only [mul_zero, u_val, pow_zero, mul_one]
    zify [show 2 ≤ m ^ 2 by nlinarith]
    ring
  | succ j ih =>
    have h1 : u_val m (2 * j + 1) = m * u_val m (2 * j) + M_val m := by simp [u_val]
    have h2 : u_val m (2 * j + 2) = m * u_val m (2 * j + 1) + 1 := by
      simp [u_val]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, h2, h1]
    have hpow : m ^ (2 * j + 2) = m ^ 2 * m ^ (2 * j) := by ring
    rw [hpow]
    zify [show 2 ≤ m ^ 2 by nlinarith, show 2 ≤ m by omega] at ih hM ⊢
    nlinarith

/-- Closed form for $u_{2j+1}(m) + 1$: $2(m+1)(u_{2j+1}(m) + 1) = m(m+2) m^{2j+1} + m$. -/
theorem u_odd_succ_closed_form (m j : ℕ) (hm : 3 ≤ m) :
    2 * (m + 1) * (u_val m (2 * j + 1) + 1) = m * (m + 2) * m ^ (2 * j + 1) + m := by
  have hM := two_mul_M_val m hm
  have he := u_even_closed_form m j hm
  have h1 : u_val m (2 * j + 1) = m * u_val m (2 * j) + M_val m := by simp [u_val]
  rw [h1]
  have hpow : m ^ (2 * j + 1) = m * m ^ (2 * j) := by ring
  rw [hpow]
  zify [show 2 ≤ m ^ 2 by nlinarith, show 2 ≤ m by omega] at he hM ⊢
  nlinarith

/-! ## Section 2: Explicit Trapezoidal Wave $e^*(m, k)$ and Exact Step Characterization -/

/-- The unique phase index $t$ such that $u_t(m) \le k < u_{t+1}(m)$ (for $k \ge 1$). -/
def phaseOf (m k : ℕ) : ℕ :=
  if h : 1 ≤ k then
    ((Finset.range (k + 1)).filter (fun t => u_val m t ≤ k)).max' (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simpa [u_val] using h)
  else 0

lemma phaseOf_spec (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    u_val m (phaseOf m k) ≤ k ∧ k < u_val m (phaseOf m k + 1) := by
  unfold phaseOf
  rw [dif_pos hk]
  set S := (Finset.range (k + 1)).filter (fun t => u_val m t ≤ k)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [u_val] using hk⟩⟩
  set t := S.max' hne
  have ht_mem : t ∈ S := Finset.max'_mem S hne
  have hle : u_val m t ≤ k := (Finset.mem_filter.mp ht_mem).2
  refine ⟨hle, ?_⟩
  by_contra hnot
  push Not at hnot
  have ht1_lt : t + 1 < k + 1 := by
    have := u_val_gt_id m (t + 1) hm
    omega
  have ht1_mem : t + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, hnot⟩
  have := Finset.le_max' S (t + 1) ht1_mem
  omega

lemma phaseOf_eq_of_bounds (m k t : ℕ) (hm : 3 ≤ m) (h1 : u_val m t ≤ k) (h2 : k < u_val m (t + 1)) :
    phaseOf m k = t := by
  have hk : 1 ≤ k := le_trans (u_val_pos m t hm) h1
  have hs := phaseOf_spec m k hm hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : u_val m (phaseOf m k + 1) ≤ u_val m t := (u_val_strictMono m hm).monotone (by omega)
    omega
  · have : u_val m (t + 1) ≤ u_val m (phaseOf m k) := (u_val_strictMono m hm).monotone (by omega)
    omega

/-- Explicit trapezoidal wave offset $e^*(m, k)$ for $k \ge 1$. -/
def e_star (m k : ℕ) : ℕ :=
  let t := phaseOf m k
  let u := u_val m t
  let d := delta_val m t
  let steps := min (M_val m) ((k - u + d - 1) / d)
  if t % 2 = 0 then M_val m - steps else steps

lemma e_star_le_M (m k : ℕ) : e_star m k ≤ M_val m := by
  unfold e_star
  dsimp only
  split_ifs
  · exact Nat.sub_le _ _
  · exact min_le_left _ _

lemma e_star_in_phase (m k t : ℕ) (hm : 3 ≤ m) (h1 : u_val m t ≤ k) (h2 : k < u_val m (t + 1)) :
    e_star m k =
      let d := delta_val m t
      let steps := min (M_val m) ((k - u_val m t + d - 1) / d)
      if t % 2 = 0 then M_val m - steps else steps := by
  unfold e_star
  rw [phaseOf_eq_of_bounds m k t hm h1 h2]

lemma e_star_at_u_even (m j : ℕ) (hm : 3 ≤ m) :
    e_star m (u_val m (2 * j)) = M_val m := by
  have hlt := u_val_strictMono m hm (Nat.lt_succ_self (2 * j))
  rw [e_star_in_phase m (u_val m (2 * j)) (2 * j) hm le_rfl hlt]
  have hd := delta_val_pos m (2 * j) hm
  simp only [Nat.sub_self, zero_add, Nat.mul_mod_right, ↓reduceIte]
  have hdiv : (delta_val m (2 * j) - 1) / delta_val m (2 * j) = 0 :=
    Nat.div_eq_of_lt (by omega)
  simp [hdiv]

lemma e_star_at_u_odd (m j : ℕ) (hm : 3 ≤ m) :
    e_star m (u_val m (2 * j + 1)) = 0 := by
  have hlt := u_val_strictMono m hm (Nat.lt_succ_self (2 * j + 1))
  rw [e_star_in_phase m (u_val m (2 * j + 1)) (2 * j + 1) hm le_rfl hlt]
  have hd := delta_val_pos m (2 * j + 1) hm
  simp only [Nat.sub_self, zero_add, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  have hdiv : (delta_val m (2 * j + 1) - 1) / delta_val m (2 * j + 1) = 0 :=
    Nat.div_eq_of_lt (by omega)
  simp [hdiv]

lemma e_star_at_step_even (m j i : ℕ) (hm : 3 ≤ m) (hi : i < M_val m) :
    e_star m (u_val m (2 * j) + i * delta_val m (2 * j)) = M_val m - i := by
  have hd := delta_val_pos m (2 * j) hm
  have hM := M_val_ge_two m hm
  have hle_v : u_val m (2 * j) + i * delta_val m (2 * j) ≤ v_val m (2 * j) := by
    unfold v_val
    have : i ≤ M_val m - 1 := by omega
    nlinarith
  have hlt := lt_of_le_of_lt hle_v (v_val_lt_u_val_succ m (2 * j) hm)
  rw [e_star_in_phase m _ (2 * j) hm (Nat.le_add_right _ _) hlt]
  simp only [Nat.add_sub_cancel_left, Nat.mul_mod_right, ↓reduceIte]
  have hdiv : (i * delta_val m (2 * j) + delta_val m (2 * j) - 1) / delta_val m (2 * j) = i := by
    rw [show i * delta_val m (2 * j) + delta_val m (2 * j) - 1 =
      (delta_val m (2 * j) - 1) + delta_val m (2 * j) * i by
        rw [Nat.add_sub_assoc hd, add_comm]; ring]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hdiv, min_eq_right (le_of_lt hi)]

lemma e_star_at_step_odd (m j i : ℕ) (hm : 3 ≤ m) (hi : i < M_val m) :
    e_star m (u_val m (2 * j + 1) + i * delta_val m (2 * j + 1)) = i := by
  have hd := delta_val_pos m (2 * j + 1) hm
  have hM := M_val_ge_two m hm
  have hle_v : u_val m (2 * j + 1) + i * delta_val m (2 * j + 1) ≤ v_val m (2 * j + 1) := by
    unfold v_val
    have : i ≤ M_val m - 1 := by omega
    nlinarith
  have hlt := lt_of_le_of_lt hle_v (v_val_lt_u_val_succ m (2 * j + 1) hm)
  rw [e_star_in_phase m _ (2 * j + 1) hm (Nat.le_add_right _ _) hlt]
  simp only [Nat.add_sub_cancel_left, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  have hdiv : (i * delta_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1) / delta_val m (2 * j + 1) = i := by
    rw [show i * delta_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1 =
      (delta_val m (2 * j + 1) - 1) + delta_val m (2 * j + 1) * i by
        rw [Nat.add_sub_assoc hd, add_comm]; ring]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hdiv, min_eq_right (le_of_lt hi)]

/-- On the $j$-th zero-plateau $v_{2j} + 1 \le k \le u_{2j+1}$, $e^*(m, k) = 0$. -/
lemma e_star_eq_zero_on_plateau (m j k : ℕ) (hm : 3 ≤ m)
    (h1 : v_val m (2 * j) + 1 ≤ k) (h2 : k ≤ u_val m (2 * j + 1)) :
    e_star m k = 0 := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact e_star_at_u_odd m j hm
  · have hM := M_val_ge_two m hm
    have hd := delta_val_pos m (2 * j) hm
    have hu_le : u_val m (2 * j) ≤ k := by unfold v_val at h1; omega
    rw [e_star_in_phase m k (2 * j) hm hu_le hlt]
    simp only [Nat.mul_mod_right, ↓reduceIte]
    have hge : M_val m * delta_val m (2 * j) ≤ k - u_val m (2 * j) + delta_val m (2 * j) - 1 := by
      unfold v_val at h1
      have : (M_val m - 1) * delta_val m (2 * j) + delta_val m (2 * j) = M_val m * delta_val m (2 * j) := by
        zify [show 1 ≤ M_val m by omega]; ring
      omega
    have hdiv : M_val m ≤ (k - u_val m (2 * j) + delta_val m (2 * j) - 1) / delta_val m (2 * j) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hge
    rw [min_eq_left hdiv, Nat.sub_self]

/-- On the $j$-th $M$-plateau $v_{2j+1} + 1 \le k \le u_{2j+2}$, $e^*(m, k) = M(m)$. -/
lemma e_star_eq_M_on_plateau (m j k : ℕ) (hm : 3 ≤ m)
    (h1 : v_val m (2 * j + 1) + 1 ≤ k) (h2 : k ≤ u_val m (2 * j + 2)) :
    e_star m k = M_val m := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact e_star_at_u_even m (j + 1) hm
  · have hM := M_val_ge_two m hm
    have hd := delta_val_pos m (2 * j + 1) hm
    have hu_le : u_val m (2 * j + 1) ≤ k := by unfold v_val at h1; omega
    rw [e_star_in_phase m k (2 * j + 1) hm hu_le hlt]
    simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    have hge : M_val m * delta_val m (2 * j + 1) ≤ k - u_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1 := by
      unfold v_val at h1
      have : (M_val m - 1) * delta_val m (2 * j + 1) + delta_val m (2 * j + 1) =
          M_val m * delta_val m (2 * j + 1) := by
        zify [show 1 ≤ M_val m by omega]; ring
      omega
    have hdiv : M_val m ≤ (k - u_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1) / delta_val m (2 * j + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hge
    rw [min_eq_left hdiv]

/-- Exact characterization of when $e^*(m, k) = 0$ for $k \ge 1$. -/
lemma e_star_eq_zero_iff (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    e_star m k = 0 ↔ ∃ j, v_val m (2 * j) + 1 ≤ k ∧ k ≤ u_val m (2 * j + 1) := by
  constructor
  · intro hz
    have hs := phaseOf_spec m k hm hk
    set t := phaseOf m k
    have hd := delta_val_pos m t hm
    have hM := M_val_ge_two m hm
    rw [e_star_in_phase m k t hm hs.1 hs.2] at hz
    rcases Nat.even_or_odd t with ⟨j, ht⟩ | ⟨j, ht⟩
    · rw [show j + j = 2 * j by omega] at ht
      rw [ht] at hz hs hd
      simp only [Nat.mul_mod_right, ↓reduceIte] at hz
      have hge : M_val m ≤ (k - u_val m (2 * j) + delta_val m (2 * j) - 1) / delta_val m (2 * j) := by
        omega
      have hmul := (Nat.le_div_iff_mul_le (by omega)).mp hge
      refine ⟨j, ?_, le_of_lt hs.2⟩
      unfold v_val
      have : (M_val m - 1) * delta_val m (2 * j) + delta_val m (2 * j) = M_val m * delta_val m (2 * j) := by
        zify [show 1 ≤ M_val m by omega]; ring
      omega
    · rw [ht] at hz hs hd
      simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hz
      have hdiv0 : (k - u_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1) / delta_val m (2 * j + 1) = 0 := by
        omega
      have hlt : k - u_val m (2 * j + 1) + delta_val m (2 * j + 1) - 1 < delta_val m (2 * j + 1) :=
        (Nat.div_eq_zero_iff_lt (by omega)).mp hdiv0
      have hkeq : k = u_val m (2 * j + 1) := by omega
      exact ⟨j, by rw [hkeq]; exact v_val_lt_u_val_succ m (2 * j) hm, le_of_eq hkeq⟩
  · rintro ⟨j, h1, h2⟩
    exact e_star_eq_zero_on_plateau m j k hm h1 h2

/-- Exact one-step difference of $e^*(m, \cdot)$ for all $k \ge 1$. -/
lemma e_star_step_cases (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (∃ j i, i < M_val m ∧ k = u_val m (2 * j) + i * delta_val m (2 * j) ∧
      (e_star m (k + 1) : ℤ) - (e_star m k : ℤ) = -1) ∨
    (∃ j i, i < M_val m ∧ k = u_val m (2 * j + 1) + i * delta_val m (2 * j + 1) ∧
      (e_star m (k + 1) : ℤ) - (e_star m k : ℤ) = 1) ∨
    ((¬ ∃ j i, i < M_val m ∧ k = u_val m (2 * j) + i * delta_val m (2 * j)) ∧
     (¬ ∃ j i, i < M_val m ∧ k = u_val m (2 * j + 1) + i * delta_val m (2 * j + 1)) ∧
     (e_star m (k + 1) : ℤ) - (e_star m k : ℤ) = 0) := by
  have hs := phaseOf_spec m k hm hk
  set t := phaseOf m k
  have hd := delta_val_pos m t hm
  have hM := M_val_ge_two m hm
  have hstep_in : ∀ (q : ℕ) (h1 : k + 1 < u_val m (t + 1)),
      let s1 := min (M_val m) ((k - u_val m t + delta_val m t - 1) / delta_val m t)
      let s2 := min (M_val m) ((k + 1 - u_val m t + delta_val m t - 1) / delta_val m t)
      (∃ i < M_val m, k = u_val m t + i * delta_val m t) ∧ s2 = s1 + 1 ∨
      (¬ ∃ i < M_val m, k = u_val m t + i * delta_val m t) ∧ s2 = s1 := by
    intro _ _
    dsimp only
    set x := k - u_val m t
    have hx : k = u_val m t + x := by omega
    have hq_step : (x + 1 + delta_val m t - 1) / delta_val m t =
        (x + delta_val m t - 1) / delta_val m t + if delta_val m t ∣ x then 1 else 0 := by
      rcases Nat.eq_zero_or_pos x with hxz | hxpos
      · rw [hxz, zero_add, zero_add, Nat.add_sub_cancel_left,
          Nat.div_self (by omega : 0 < delta_val m t),
          Nat.div_eq_of_lt (by omega : delta_val m t - 1 < delta_val m t),
          if_pos (dvd_zero _), zero_add]
      · set r := x % delta_val m t
        set q := x / delta_val m t
        have hxr : x = delta_val m t * q + r := (Nat.div_add_mod x (delta_val m t)).symm
        have hrlt : r < delta_val m t := Nat.mod_lt x (by omega)
        by_cases hr0 : r = 0
        · have hdvd : delta_val m t ∣ x := ⟨q, by omega⟩
          rw [if_pos hdvd]
          have h1 : (x + 1 + delta_val m t - 1) / delta_val m t = q + 1 := by
            rw [show x + 1 + delta_val m t - 1 = delta_val m t * (q + 1) by
              rw [show x + 1 + delta_val m t - 1 = x + delta_val m t by omega, hxr, hr0, add_zero, mul_add, mul_one]]
            exact Nat.mul_div_cancel_left (q + 1) (by omega)
          have h2 : (x + delta_val m t - 1) / delta_val m t = q := by
            rw [show x + delta_val m t - 1 = (delta_val m t - 1) + delta_val m t * q by
              rw [Nat.add_sub_assoc hd, hxr, hr0, add_zero, add_comm]]
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          omega
        · have hndvd : ¬ delta_val m t ∣ x := by
            intro ⟨c, hc⟩
            have : x % delta_val m t = 0 := by rw [hc, Nat.mul_mod_right]
            omega
          rw [if_neg hndvd]
          have h1 : (x + 1 + delta_val m t - 1) / delta_val m t = q + 1 := by
            rw [show x + 1 + delta_val m t - 1 = r + delta_val m t * (q + 1) by
              rw [show x + 1 + delta_val m t - 1 = x + delta_val m t by omega, hxr]; ring]
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrlt, zero_add]
          have h2 : (x + delta_val m t - 1) / delta_val m t = q + 1 := by
            rw [show x + delta_val m t - 1 = (r - 1) + delta_val m t * (q + 1) by
              rw [hxr, mul_add, mul_one]; omega]
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          omega
    have hx1 : k + 1 - u_val m t = x + 1 := by omega
    rw [hx1]
    by_cases hcond : delta_val m t ∣ x ∧ x / delta_val m t < M_val m
    · left
      rcases hcond with ⟨hdvd, hqlt⟩
      have hxeq : x = (x / delta_val m t) * delta_val m t := by
        have := Nat.mul_div_cancel' hdvd; nlinarith
      refine ⟨⟨x / delta_val m t, hqlt, by omega⟩, ?_⟩
      have hdiv1 : (x + delta_val m t - 1) / delta_val m t = x / delta_val m t := by
        rw [show x + delta_val m t - 1 = (delta_val m t - 1) + delta_val m t * (x / delta_val m t) by
          conv_lhs => rw [Nat.add_sub_assoc hd, hxeq, mul_comm, add_comm]]
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hq_step, if_pos hdvd, hdiv1]
      omega
    · right
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, heq⟩
        have hxi : x = i * delta_val m t := by omega
        have hdvd : delta_val m t ∣ x := ⟨i, by nlinarith⟩
        have hqeq : x / delta_val m t = i := by rw [hxi, Nat.mul_div_cancel _ (by omega)]
        exact hcond ⟨hdvd, by omega⟩
      · by_cases hdvd : delta_val m t ∣ x
        · have hqge : M_val m ≤ x / delta_val m t := by omega
          have hxeq : x = (x / delta_val m t) * delta_val m t := by
            have := Nat.mul_div_cancel' hdvd; nlinarith
          have hdiv1 : (x + delta_val m t - 1) / delta_val m t = x / delta_val m t := by
            rw [show x + delta_val m t - 1 = (delta_val m t - 1) + delta_val m t * (x / delta_val m t) by
              conv_lhs => rw [Nat.add_sub_assoc hd, hxeq, mul_comm, add_comm]]
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [hq_step, if_pos hdvd, hdiv1]
          omega
        · rw [hq_step, if_neg hdvd, add_zero]
  -- Helper: any step index `u_val m t' + i * delta_val m t'` with `i < M_val m` lies in phase `t'`!
  have hphase_of_step : ∀ t' i, i < M_val m →
      k = u_val m t' + i * delta_val m t' → t' = t := by
    intro t' i hi heq
    have hle1 : u_val m t' ≤ k := by omega
    have hle2 : k ≤ v_val m t' := by
      unfold v_val
      have : i ≤ M_val m - 1 := by omega
      have := delta_val_pos m t' hm
      nlinarith
    have hlt2 := lt_of_le_of_lt hle2 (v_val_lt_u_val_succ m t' hm)
    exact (phaseOf_eq_of_bounds m k t' hm hle1 hlt2).symm
  -- Split on whether `k + 1 = u_val m (t + 1)` (end of plateau!) or `k + 1 < u_val m (t + 1)`
  by_cases hend : k + 1 = u_val m (t + 1)
  · -- At the end of a plateau: `v_val m t < k` since `u_val m (t+1) - v_val m t = m^(t+1) ≥ 3`!
    have hgap := u_sub_v_eq_pow m t hm
    have hpow : 3 ≤ m ^ (t + 1) := le_trans hm (Nat.le_self_pow (by omega) m)
    have hkv : v_val m t + 1 ≤ k := by omega
    right; right
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, i, hi, heq⟩
      have ht' := hphase_of_step (2 * j) i hi heq
      have hle_v : k ≤ v_val m (2 * j) := by
        unfold v_val; have : i ≤ M_val m - 1 := by omega
        have := delta_val_pos m (2 * j) hm; nlinarith
      rw [ht'] at hle_v; omega
    · rintro ⟨j, i, hi, heq⟩
      have ht' := hphase_of_step (2 * j + 1) i hi heq
      have hle_v : k ≤ v_val m (2 * j + 1) := by
        unfold v_val; have : i ≤ M_val m - 1 := by omega
        have := delta_val_pos m (2 * j + 1) hm; nlinarith
      rw [ht'] at hle_v; omega
    · rcases Nat.even_or_odd t with ⟨j, ht⟩ | ⟨j, ht⟩
      · rw [show j + j = 2 * j by omega] at ht
        have hk0 : e_star m k = 0 :=
          e_star_eq_zero_on_plateau m j k hm (by rw [← ht]; exact hkv) (by rw [← ht]; omega)
        have hk1 : e_star m (k + 1) = 0 := by
          rw [hend, ht]; exact e_star_at_u_odd m j hm
        rw [hk0, hk1]; ring
      · have hk0 : e_star m k = M_val m :=
          e_star_eq_M_on_plateau m j k hm (by rw [← ht]; exact hkv) (by rw [show 2 * j + 2 = t + 1 by omega]; omega)
        have hk1 : e_star m (k + 1) = M_val m := by
          rw [hend, ht]; exact e_star_at_u_even m (j + 1) hm
        rw [hk0, hk1]; ring
  · have hk1_lt : k + 1 < u_val m (t + 1) := by omega
    have hek := e_star_in_phase m k t hm hs.1 hs.2
    have hek1 := e_star_in_phase m (k + 1) t hm (by omega) hk1_lt
    rcases hstep_in 0 hk1_lt with ⟨⟨i, hi, heq⟩, hs2⟩ | ⟨hno, hs2⟩
    · rcases Nat.even_or_odd t with ⟨j, ht⟩ | ⟨j, ht⟩
      · rw [show j + j = 2 * j by omega] at ht
        left
        refine ⟨j, i, hi, by rw [← ht]; exact heq, ?_⟩
        rw [hek, hek1]
        simp only [ht, Nat.mul_mod_right, ↓reduceIte] at hs2 ⊢
        have hleM : min (M_val m) ((k - u_val m (2 * j) + delta_val m (2 * j) - 1) / delta_val m (2 * j)) + 1 ≤ M_val m := by
          rw [← hs2]; exact min_le_left _ _
        rw [hs2]
        omega
      · right; left
        refine ⟨j, i, hi, by rw [← ht]; exact heq, ?_⟩
        rw [hek, hek1]
        simp only [ht, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hs2 ⊢
        rw [hs2]; omega
    · right; right
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨j, i, hi, heq⟩
        have ht' := hphase_of_step (2 * j) i hi heq
        exact hno ⟨i, hi, by rw [← ht']; exact heq⟩
      · rintro ⟨j, i, hi, heq⟩
        have ht' := hphase_of_step (2 * j + 1) i hi heq
        exact hno ⟨i, hi, by rw [← ht']; exact heq⟩
      · rw [hek, hek1]
        dsimp only at hs2 ⊢
        rw [hs2]; split_ifs <;> ring

/-! ## Section 3: Explicit Sequences $p^*, b^*, g^*, a^*$, Complementarity & Exact Echo Law -/

/-- The count $p^*(m, k) = m k + e^*(m, k)$ of $a$-terms strictly less than $b^*(m, k)$. -/
def p_star (m k : ℕ) : ℕ := m * k + e_star m k

/-- The explicit forbidden-sum sequence $b^*(m, k) = (m + 1) k + e^*(m, k) = p^*(m, k) + k$. -/
def b_star (m k : ℕ) : ℕ := p_star m k + k

/-- The counting function $g^*(m, n) = \#\{k \in [1, n] : p^*(m, k) < n\}$. -/
def g_star (m n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => p_star m k < n)).card

/-- The explicit main sequence $a^*(m, n) = n + g^*(m, n)$. -/
def a_star (m n : ℕ) : ℕ := n + g_star m n

lemma p_star_step_bounds (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    p_star m k + (m - 1) ≤ p_star m (k + 1) ∧ p_star m (k + 1) ≤ p_star m k + (m + 1) := by
  unfold p_star
  rw [mul_add, mul_one]
  rcases e_star_step_cases m k hm hk with ⟨j, i, hi, _, hdiff⟩ | ⟨j, i, hi, _, hdiff⟩ | ⟨_, _, hdiff⟩ <;> omega

lemma p_star_strictMono_on (m : ℕ) (hm : 3 ≤ m) :
    ∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → p_star m k₁ < p_star m k₂ := by
  intro k₁ k₂ hk1 hlt
  induction hlt with
  | refl =>
    have := (p_star_step_bounds m k₁ hm hk1).1
    change p_star m k₁ < p_star m (k₁ + 1); omega
  | @step k₂ hlt ih =>
    have hk2 : 1 ≤ k₂ := by have := Nat.lt_of_succ_le hlt; omega
    have := (p_star_step_bounds m k₂ hm hk2).1
    change p_star m k₁ < p_star m (k₂ + 1); omega

lemma p_star_ge_mul (m k : ℕ) : m * k ≤ p_star m k := Nat.le_add_right _ _

lemma p_star_gt_self (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) : k < p_star m k := by
  have := p_star_ge_mul m k; nlinarith

lemma b_star_strictMono_on (m : ℕ) (hm : 3 ≤ m) :
    ∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → b_star m k₁ < b_star m k₂ := by
  intro k₁ k₂ hk1 hlt
  unfold b_star
  have := p_star_strictMono_on m hm k₁ k₂ hk1 hlt
  omega

/-- Exact value of $g^*(m, n)$ as the count of all $k \ge 1$ with $p^*(m, k) < n$:
for any $n \ge 1$, $p^*(m, k) < n \iff 1 \le k \le g^*(m, n)$ (when $k \ge 1$). -/
lemma g_star_eq_card_Icc (m n : ℕ) (hm : 3 ≤ m) :
    (Finset.Icc 1 n).filter (fun k => p_star m k < n) = Finset.Icc 1 (g_star m n) := by
  set S := (Finset.Icc 1 n).filter (fun k => p_star m k < n)
  have hcard : S.card = g_star m n := rfl
  have hdown : ∀ a b, 1 ≤ a → a ≤ b → b ∈ S → a ∈ S := by
    intro a b ha hab hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    refine ⟨⟨ha, le_trans hab hb.1.2⟩, ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb.2
    · exact lt_trans (p_star_strictMono_on m hm a b ha hlt) hb.2
  -- Prove S = Icc 1 S.card by showing S ⊆ Icc 1 S.card (since both have card S.card)
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Nat.card_Icc, hcard]; omega)
  intro x hx
  simp only [Finset.mem_Icc] at hx
  by_contra hnot
  have hsub : S ⊆ Finset.Icc 1 (x - 1) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hylt : y < x := by
      by_contra hge; push Not at hge
      exact hnot (hdown x y hx.1 hge hy)
    exact Finset.mem_Icc.mpr ⟨hy1, by omega⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc, hcard] at hle
  omega

lemma p_star_lt_iff_le_g_star (m n k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    p_star m k < n ↔ k ≤ g_star m n := by
  constructor
  · intro hlt
    have hkn : k ≤ n := by have := p_star_gt_self m k hm hk; omega
    have hmem : k ∈ (Finset.Icc 1 n).filter (fun r => p_star m r < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, hlt⟩
    rw [g_star_eq_card_Icc m n hm, Finset.mem_Icc] at hmem
    exact hmem.2
  · intro hle
    have hmem : k ∈ Finset.Icc 1 (g_star m n) := Finset.mem_Icc.mpr ⟨hk, hle⟩
    rw [← g_star_eq_card_Icc m n hm, Finset.mem_filter] at hmem
    exact hmem.2

lemma g_star_mono (m : ℕ) (hm : 3 ≤ m) : Monotone (g_star m) := by
  intro n₁ n₂ hle
  by_cases h0 : g_star m n₁ = 0
  · omega
  · have h1 : 1 ≤ g_star m n₁ := by omega
    have hlt := (p_star_lt_iff_le_g_star m n₁ (g_star m n₁) hm h1).mpr le_rfl
    exact (p_star_lt_iff_le_g_star m n₂ (g_star m n₁) hm h1).mp (lt_of_lt_of_le hlt hle)

lemma a_star_strictMono_on (m : ℕ) (hm : 3 ≤ m) :
    ∀ n₁ n₂, 1 ≤ n₁ → n₁ < n₂ → a_star m n₁ < a_star m n₂ := by
  intro n₁ n₂ _ hlt
  unfold a_star
  have := g_star_mono m hm (le_of_lt hlt)
  omega

/-- **Lambek–Moser Complementarity**: $(a^*, b^*)$ partitions $\mathbb{Z}_{>0}$. -/
lemma a_star_b_star_complementary (m x : ℕ) (hm : 3 ≤ m) (hx : 1 ≤ x) :
    (∃ n ≥ 1, a_star m n = x) ↔ ¬ (∃ k ≥ 1, b_star m k = x) := by
  constructor
  · rintro ⟨n, hn, rfl⟩ ⟨k, hk, heq⟩
    unfold a_star b_star at heq
    by_cases hlt : p_star m k < n
    · have hle : k ≤ g_star m n := (p_star_lt_iff_le_g_star m n k hm hk).mp hlt
      omega
    · have hge : n ≤ p_star m k := by omega
      have hgt : g_star m n < k := by
        by_contra hle; push Not at hle
        exact hlt ((p_star_lt_iff_le_g_star m n k hm hk).mpr hle)
      omega
  · intro hnot
    -- Count how many `k ≥ 1` satisfy `b_star m k < x`!
    set K := ((Finset.Icc 1 x).filter (fun k => b_star m k < x)).card
    have hK_iff : ∀ k ≥ 1, b_star m k < x ↔ k ≤ K := by
      intro k hk
      have hdown : ∀ a b, 1 ≤ a → a ≤ b → b ∈ (Finset.Icc 1 x).filter (fun r => b_star m r < x) →
          a ∈ (Finset.Icc 1 x).filter (fun r => b_star m r < x) := by
        intro a b ha hab hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        refine ⟨⟨ha, le_trans hab hb.1.2⟩, ?_⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact hb.2
        · exact lt_trans (b_star_strictMono_on m hm a b ha hlt) hb.2
      have hIcc : (Finset.Icc 1 x).filter (fun r => b_star m r < x) = Finset.Icc 1 K := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Nat.card_Icc]; omega)
        intro y hy; simp only [Finset.mem_Icc] at hy
        by_contra hnm
        have hsub : (Finset.Icc 1 x).filter (fun r => b_star m r < x) ⊆ Finset.Icc 1 (y - 1) := by
          intro z hz
          have hz1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
          have hzlt : z < y := by
            by_contra hge; push Not at hge; exact hnm (hdown y z hy.1 hge hz)
          exact Finset.mem_Icc.mpr ⟨hz1, by omega⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle; omega
      constructor
      · intro hlt
        have hkx : k ≤ x := by unfold b_star at hlt; have := p_star_gt_self m k hm hk; omega
        have hmem : k ∈ Finset.Icc 1 K := by
          rw [← hIcc]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkx⟩, hlt⟩
        exact (Finset.mem_Icc.mp hmem).2
      · intro hle
        have hmem : k ∈ (Finset.Icc 1 x).filter (fun r => b_star m r < x) := by
          rw [hIcc]; exact Finset.mem_Icc.mpr ⟨hk, hle⟩
        exact (Finset.mem_filter.mp hmem).2
    have hK_lt_x : K < x := by
      by_cases hK0 : K = 0
      · omega
      · have hlt := (hK_iff K (by omega)).mpr le_rfl
        unfold b_star at hlt
        have := p_star_gt_self m K hm (by omega)
        omega
    refine ⟨x - K, by omega, ?_⟩
    unfold a_star
    have hgK : g_star m (x - K) = K := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hlt := (p_star_lt_iff_le_g_star m (x - K) (K + 1) hm (by omega)).mpr hgt
        have hblt : b_star m (K + 1) ≤ x := by unfold b_star; omega
        rcases eq_or_lt_of_le hblt with heq | hlt'
        · exact hnot ⟨K + 1, by omega, heq⟩
        · have := (hK_iff (K + 1) (by omega)).mp hlt'; omega
      · by_cases hK0 : K = 0
        · omega
        · have hblt := (hK_iff K (by omega)).mpr le_rfl
          have hplt : p_star m K < x - K := by unfold b_star at hblt; omega
          exact (p_star_lt_iff_le_g_star m (x - K) K hm (by omega)).mp hplt
    omega

/-- Exact echo of down-steps into up-steps: $p^*(u_{2j} + i \Delta_{2j}) = u_{2j+1} + i \Delta_{2j+1}$. -/
lemma p_star_echo_even (m j i : ℕ) (hm : 3 ≤ m) (hi : i < M_val m) :
    p_star m (u_val m (2 * j) + i * delta_val m (2 * j)) =
      u_val m (2 * j + 1) + i * delta_val m (2 * j + 1) := by
  unfold p_star
  rw [e_star_at_step_even m j i hm hi]
  have hu1 : u_val m (2 * j + 1) = m * u_val m (2 * j) + M_val m := by simp [u_val]
  have hd1 : delta_val m (2 * j + 1) = m * delta_val m (2 * j) - 1 := by simp [delta_val]
  have hdp := delta_val_pos m (2 * j) hm
  have hge1 : 1 ≤ m * delta_val m (2 * j) := by nlinarith
  rw [hu1, hd1]
  zify [le_of_lt hi, hge1]
  ring

/-- Exact echo of up-steps into down-steps: $p^*(u_{2j+1} + i \Delta_{2j+1}) + 1 = u_{2j+2} + i \Delta_{2j+2}$. -/
lemma p_star_echo_odd (m j i : ℕ) (hm : 3 ≤ m) (hi : i < M_val m) :
    p_star m (u_val m (2 * j + 1) + i * delta_val m (2 * j + 1)) + 1 =
      u_val m (2 * j + 2) + i * delta_val m (2 * j + 2) := by
  unfold p_star
  rw [e_star_at_step_odd m j i hm hi]
  have hu2 : u_val m (2 * j + 2) = m * u_val m (2 * j + 1) + 1 := by simp [u_val]
  have hd2 : delta_val m (2 * j + 2) = m * delta_val m (2 * j + 1) + 1 := by simp [delta_val]
  rw [hu2, hd2]
  ring

/-- **The Exact Echo Law**: for every $m \ge 3$ and every $k \ge 1$,
$g^*(m, k + m) - g^*(m, k) = 1 + (e^*(m, k + 1) - e^*(m, k))$. -/
theorem echo_law (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (g_star m (k + m) : ℤ) - (g_star m k : ℤ) =
      1 + ((e_star m (k + 1) : ℤ) - (e_star m k : ℤ)) := by
  -- Express `g_star m (k + m) - g_star m k` by characterizing how many `r ≥ 1` satisfy `k ≤ p_star m r < k + m`!
  have hM := M_val_ge_two m hm
  have hp1 : p_star m 1 = m + M_val m := by
    unfold p_star
    have he1 : e_star m 1 = M_val m := e_star_at_u_even m 0 hm
    rw [he1]; ring
  -- Helper: `g_star m (k + m) - g_star m k = 0` iff no `r ≥ 1` has `k ≤ p_star m r < k + m`, etc.
  have hg_le : g_star m k ≤ g_star m (k + m) := g_star_mono m hm (Nat.le_add_right k m)
  rcases e_star_step_cases m k hm hk with
    ⟨j, i, hi, hk_eq, hdiff⟩ | ⟨j, i, hi, hk_eq, hdiff⟩ | ⟨hno_ev, hno_od, hdiff⟩
  · -- Case 1: Down-step `k = u_{2j} + i * Δ_{2j}`, `hdiff = -1`, so need `g_star m (k+m) = g_star m k`!
    rw [hdiff]
    suffices heq : g_star m (k + m) = g_star m k by omega
    apply le_antisymm _ hg_le
    by_cases hj0 : j = 0
    · -- Phase 0: `k = 1 + i ≤ M`, so `k + m ≤ M + m = p_star m 1`, hence `g_star m (k + m) = 0`!
      subst hj0
      have hkM : k ≤ M_val m := by simp [u_val, delta_val] at hk_eq; omega
      have h0 : g_star m (k + m) = 0 := by
        by_contra hne
        have hlt := (p_star_lt_iff_le_g_star m (k + m) 1 hm le_rfl).mpr (by omega)
        omega
      omega
    · -- Phase 2j (j ≥ 1): `k = u_{2j} + i * Δ_{2j} = p_star m r + 1` where `r = u_{2j-1} + i * Δ_{2j-1}`!
      set j' := j - 1
      have hj_eq : 2 * j = 2 * j' + 2 := by omega
      set r := u_val m (2 * j' + 1) + i * delta_val m (2 * j' + 1)
      have hr1 : 1 ≤ r := le_trans (u_val_pos m _ hm) (Nat.le_add_right _ _)
      have hpr : p_star m r + 1 = k := by
        rw [hk_eq, hj_eq]; exact p_star_echo_odd m j' i hm hi
      -- Since `r` is an up-step, `e_star m (r+1) = e_star m r + 1`, so `p_star m (r+1) = p_star m r + m + 1 = k + m`!
      have hpr1 : p_star m (r + 1) = k + m := by
        have hstep := e_star_step_cases m r hm hr1
        rcases hstep with ⟨j2, i2, hi2, heq2, _⟩ | ⟨j2, i2, hi2, heq2, hdiff_r⟩ | ⟨_, hno_od_r, _⟩
        · -- impossible: `r` is in odd phase `2*j'+1`, cannot be in even phase `2*j2`
          exfalso
          have h1 : u_val m (2 * j' + 1) ≤ r := Nat.le_add_right _ _
          have h2 : r < u_val m (2 * j' + 2) := by
            have hv : r ≤ v_val m (2 * j' + 1) := by
              dsimp [r]; unfold v_val; have : i ≤ M_val m - 1 := by omega
              have := delta_val_pos m (2 * j' + 1) hm; nlinarith
            exact lt_of_le_of_lt hv (v_val_lt_u_val_succ m (2 * j' + 1) hm)
          have h3 : u_val m (2 * j2) ≤ r := by omega
          have h4 : r < u_val m (2 * j2 + 1) := by
            have hv : r ≤ v_val m (2 * j2) := by
              unfold v_val; have : i2 ≤ M_val m - 1 := by omega
              have := delta_val_pos m (2 * j2) hm; nlinarith
            exact lt_of_le_of_lt hv (v_val_lt_u_val_succ m (2 * j2) hm)
          have hp1 := phaseOf_eq_of_bounds m r (2 * j' + 1) hm h1 h2
          have hp2 := phaseOf_eq_of_bounds m r (2 * j2) hm h3 h4
          omega
        · unfold p_star at hpr ⊢; rw [mul_add, mul_one]; omega
        · exfalso; exact hno_od_r ⟨j', i, hi, rfl⟩
      have hgr : r ≤ g_star m k := (p_star_lt_iff_le_g_star m k r hm hr1).mp (by omega)
      have hgr1 : g_star m (k + m) ≤ r := by
        by_contra hgt; push Not at hgt
        have := (p_star_lt_iff_le_g_star m (k + m) (r + 1) hm (by omega)).mpr hgt
        omega
      omega
  · -- Case 2: Up-step `k = u_{2j+1} + i * Δ_{2j+1}`, `hdiff = +1`, so need `g_star m (k+m) = g_star m k + 2`!
    rw [hdiff]
    suffices heq : g_star m (k + m) = g_star m k + 2 by omega
    set r := u_val m (2 * j) + i * delta_val m (2 * j)
    have hr1 : 1 ≤ r := le_trans (u_val_pos m _ hm) (Nat.le_add_right _ _)
    have hpr : p_star m r = k := by
      rw [hk_eq]; exact p_star_echo_even m j i hm hi
    -- Since `r` is a down-step, `p_star m (r+1) = p_star m r + m - 1 = k + m - 1 < k + m`!
    have hpr1 : p_star m (r + 1) = k + m - 1 := by
      have hstep := e_star_step_cases m r hm hr1
      rcases hstep with ⟨_, _, _, _, hdiff_r⟩ | ⟨j2, i2, hi2, heq2, _⟩ | ⟨hno_ev_r, _, _⟩
      · unfold p_star at hpr ⊢; rw [mul_add, mul_one]; omega
      · exfalso
        have h1 : u_val m (2 * j) ≤ r := Nat.le_add_right _ _
        have h2 : r < u_val m (2 * j + 1) := by
          have hv : r ≤ v_val m (2 * j) := by
            dsimp [r]; unfold v_val; have : i ≤ M_val m - 1 := by omega
            have := delta_val_pos m (2 * j) hm; nlinarith
          exact lt_of_le_of_lt hv (v_val_lt_u_val_succ m (2 * j) hm)
        have h3 : u_val m (2 * j2 + 1) ≤ r := by omega
        have h4 : r < u_val m (2 * j2 + 2) := by
          have hv : r ≤ v_val m (2 * j2 + 1) := by
            unfold v_val; have : i2 ≤ M_val m - 1 := by omega
            have := delta_val_pos m (2 * j2 + 1) hm; nlinarith
          exact lt_of_le_of_lt hv (v_val_lt_u_val_succ m (2 * j2 + 1) hm)
        have hp1 := phaseOf_eq_of_bounds m r (2 * j) hm h1 h2
        have hp2 := phaseOf_eq_of_bounds m r (2 * j2 + 1) hm h3 h4
        omega
      · exfalso; exact hno_ev_r ⟨j, i, hi, rfl⟩
    have hpr2 : k + m ≤ p_star m (r + 2) := by
      have := (p_star_step_bounds m (r + 1) hm (by omega)).1
      rw [show r + 1 + 1 = r + 2 by omega] at this
      omega
    -- Also `g_star m k = r - 1` (since `p_star m r = k` and if `r > 1`, `p_star m (r - 1) < p_star m r = k`)!
    have hgk : g_star m k = r - 1 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have := (p_star_lt_iff_le_g_star m k r hm hr1).mpr (by omega)
        omega
      · by_cases hr_eq : r = 1
        · omega
        · have hlt := p_star_strictMono_on m hm (r - 1) r (by omega) (by omega)
          exact (p_star_lt_iff_le_g_star m k (r - 1) hm (by omega)).mp (by omega)
    have hgk_m : g_star m (k + m) = r + 1 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have := (p_star_lt_iff_le_g_star m (k + m) (r + 2) hm (by omega)).mpr (by omega)
        omega
      · exact (p_star_lt_iff_le_g_star m (k + m) (r + 1) hm (by omega)).mp (by omega)
    omega
  · -- Case 3: Flat step `hdiff = 0`, need `g_star m (k + m) = g_star m k + 1`!
    rw [hdiff]
    suffices heq : g_star m (k + m) = g_star m k + 1 by omega
    -- First note `k ≥ M + 1` (since `k = 1..M` are Phase 0 down-steps excluded by `hno_ev`!)
    have hk_gt_M : M_val m + 1 ≤ k := by
      by_contra hle; push Not at hle
      exact hno_ev ⟨0, k - 1, by omega, by simp [u_val, delta_val]; omega⟩
    -- Let `r = g_star m k`. Then `p_star m (r + 1) ≥ k`, and if `r ≥ 1`, `p_star m r < k`.
    set r := g_star m k
    have hpr1_ge : k ≤ p_star m (r + 1) := by
      by_contra hlt; push Not at hlt
      have := (p_star_lt_iff_le_g_star m k (r + 1) hm (by omega)).mp hlt
      omega
    -- Show `p_star m (r + 1) < k + m` (giving `g_star m (k+m) ≥ r + 1`)!
    have hpr1_lt : p_star m (r + 1) < k + m := by
      by_cases hr0 : r = 0
      · rw [hr0, zero_add, hp1]; omega
      · have hpr_lt : p_star m r < k := (p_star_lt_iff_le_g_star m k r hm (by omega)).mpr le_rfl
        have hstep := (p_star_step_bounds m r hm (by omega)).2
        -- `p_star m (r + 1) ≤ p_star m r + m + 1 ≤ (k - 1) + m + 1 = k + m`, with equality ONLY if
        -- `p_star m r = k - 1` AND `p_star m (r + 1) = p_star m r + m + 1` (i.e. `r` is an up-step!)
        by_contra hge; push Not at hge
        have hpr_eq : p_star m r = k - 1 := by omega
        have he_up : (e_star m (r + 1) : ℤ) - (e_star m r : ℤ) = 1 := by
          unfold p_star at hstep hge hpr_eq; rw [mul_add, mul_one] at hstep hge; omega
        rcases e_star_step_cases m r hm (by omega) with ⟨_, _, _, _, hd⟩ | ⟨j, i, hi, hr_eq, _⟩ | ⟨_, _, hd⟩
        · omega
        · have hech := p_star_echo_odd m j i hm hi
          rw [← hr_eq] at hech
          exact hno_ev ⟨j + 1, i, hi, by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; omega⟩
        · omega
    -- Show `k + m ≤ p_star m (r + 2)` (giving `g_star m (k+m) ≤ r + 1`)!
    have hpr2_ge : k + m ≤ p_star m (r + 2) := by
      have hstep := (p_star_step_bounds m (r + 1) hm (by omega)).1
      rw [show r + 1 + 1 = r + 2 by omega] at hstep
      by_contra hlt; push Not at hlt
      have hpr1_eq : p_star m (r + 1) = k := by omega
      have he_dn : (e_star m (r + 1 + 1) : ℤ) - (e_star m (r + 1) : ℤ) = -1 := by
        rw [show r + 1 + 1 = r + 2 by omega]
        unfold p_star at hstep hlt hpr1_eq
        rw [show m * (r + 2) = m * (r + 1) + m by ring] at hstep hlt
        omega
      rcases e_star_step_cases m (r + 1) hm (by omega) with ⟨j, i, hi, hr1_eq, _⟩ | ⟨_, _, _, _, hd⟩ | ⟨_, _, hd⟩
      · have hech := p_star_echo_even m j i hm hi
        rw [← hr1_eq] at hech
        exact hno_od ⟨j, i, hi, by omega⟩
      · omega
      · omega
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have := (p_star_lt_iff_le_g_star m (k + m) (r + 2) hm (by omega)).mpr (by omega)
      omega
    · exact (p_star_lt_iff_le_g_star m (k + m) (r + 1) hm (by omega)).mp hpr1_lt

/-- **Exact Sum Identity**: $b^*(m, k) = \sum_{j=0}^{m-1} a^*(m, k + j)$ for all $k \ge 1$. -/
theorem b_star_eq_sum_a_star (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    b_star m k = ∑ j ∈ Finset.range m, a_star m (k + j) := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- For `1 ≤ n ≤ m`, `p_star m 1 = m + M ≥ m + 2 > n`, so `g_star m n = 0` and `a_star m n = n`!
    have hM := M_val_ge_two m hm
    have hp1 : p_star m 1 = m + M_val m := by
      unfold p_star; rw [show e_star m 1 = M_val m from e_star_at_u_even m 0 hm]; ring
    have ha_id : ∀ j ∈ Finset.range m, a_star m (1 + j) = 1 + j := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      unfold a_star
      suffices hg0 : g_star m (1 + j) = 0 by omega
      by_contra hne
      have := (p_star_lt_iff_le_g_star m (1 + j) 1 hm le_rfl).mpr (by omega)
      omega
    rw [Finset.sum_congr rfl ha_id]
    have hsum : 2 * ∑ j ∈ Finset.range m, (1 + j) = m * (m + 1) := by
      have h1 : ∑ j ∈ Finset.range m, (1 + j) = m + ∑ j ∈ Finset.range m, j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]; simp
      have htri := Finset.sum_range_id_mul_two m
      rw [h1, mul_add]
      zify [show 1 ≤ m by omega] at htri ⊢
      nlinarith
    unfold b_star
    rw [hp1]
    have h2M := two_mul_M_val m hm
    zify [show 2 ≤ m by omega] at hsum h2M ⊢
    nlinarith
  | succ k hk ih =>
    -- Telescoping sum difference: `∑_{j=0}^{m-1} a*(k+1+j) - ∑_{j=0}^{m-1} a*(k+j) = a*(k+m) - a*(k)`!
    have htel : ∑ j ∈ Finset.range m, a_star m (k + 1 + j) + a_star m k =
        ∑ j ∈ Finset.range m, a_star m (k + j) + a_star m (k + m) := by
      have h1 : ∑ j ∈ Finset.range (m + 1), a_star m (k + j) =
          ∑ j ∈ Finset.range m, a_star m (k + j) + a_star m (k + m) :=
        Finset.sum_range_succ _ m
      have h2 : ∑ j ∈ Finset.range (m + 1), a_star m (k + j) =
          a_star m k + ∑ j ∈ Finset.range m, a_star m (k + (j + 1)) := by
        rw [Finset.sum_range_succ', add_comm, add_zero]
      have h3 : ∑ j ∈ Finset.range m, a_star m (k + (j + 1)) =
          ∑ j ∈ Finset.range m, a_star m (k + 1 + j) :=
        Finset.sum_congr rfl fun j _ => by congr 1; omega
      omega
    have hecho := echo_law m k hm hk
    unfold b_star p_star at ih ⊢
    rw [mul_add, mul_one]
    have htel' : ∑ j ∈ Finset.range m, a_star m (k + 1 + j) + (k + g_star m k) =
        ∑ j ∈ Finset.range m, a_star m (k + j) + (k + m + g_star m (k + m)) := htel
    omega

/-! ## Section 4: Existence, Uniqueness, Envelope Bounds, Stable Blocks & OEIS A394676 / A394576 -/

/-- Specification of the $m$-term forbidden-sum complementary sequence pair $(a, b)$ on $\mathbb{Z}_{>0}$. -/
structure IsForbiddenSumPair (m : ℕ) (a b : ℕ → ℕ) : Prop where
  a_strictMono : ∀ n₁ n₂, 1 ≤ n₁ → n₁ < n₂ → a n₁ < a n₂
  b_strictMono : ∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → b k₁ < b k₂
  a_pos : ∀ n ≥ 1, 1 ≤ a n
  b_eq_sum : ∀ k ≥ 1, b k = ∑ j ∈ Finset.range m, a (k + j)
  complementary : ∀ x ≥ 1, (∃ n ≥ 1, a n = x) ↔ ¬ (∃ k ≥ 1, b k = x)

/-- **Main Theorem 1 (Existence)**: for every $m \ge 3$, $(a^*(m), b^*(m))$ satisfies `IsForbiddenSumPair m`. -/
theorem forbidden_sum_pair_exists (m : ℕ) (hm : 3 ≤ m) :
    IsForbiddenSumPair m (a_star m) (b_star m) where
  a_strictMono := a_star_strictMono_on m hm
  b_strictMono := b_star_strictMono_on m hm
  a_pos := fun n hn => by unfold a_star; omega
  b_eq_sum := fun k hk => b_star_eq_sum_a_star m k hm hk
  complementary := fun x hx => a_star_b_star_complementary m x hm hx

/-- **Main Theorem 2 (Uniqueness & Global Wave Theorem)**: for every $m \ge 3$, any pair $(a, b)$
satisfying `IsForbiddenSumPair m a b` coincides identically with $(a^*(m), b^*(m))$ on $\mathbb{Z}_{>0}$. -/
theorem forbidden_sum_pair_unique (m : ℕ) (hm : 3 ≤ m) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n ≥ 1, a n = a_star m n) ∧ (∀ k ≥ 1, b k = b_star m k) := by
  have hex := forbidden_sum_pair_exists m hm
  have ha : ∀ n ≥ 1, a n = a_star m n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      -- Key: any `b k` or `b_star m k` with `k + m - 1 < n` agrees!
      have hb_lt : ∀ k ≥ 1, k + m - 1 < n → b k = b_star m k := by
        intro k hk hkn
        rw [h.b_eq_sum k hk, hex.b_eq_sum k hk]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        exact ih (k + j) (by omega) (by omega)
      -- And any `b k` (resp. `b_star m k`) with `k + m - 1 ≥ n` is strictly greater than `a n` (resp. `a_star m n`)!
      have hb_gt : ∀ k ≥ 1, n ≤ k + m - 1 → a n < b k := by
        intro k hk hkn
        rw [h.b_eq_sum k hk]
        have hmem1 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hmem2 : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hne : (0 : ℕ) ≠ m - 1 := by omega
        have hsub : {0, m - 1} ⊆ Finset.range m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_ge : a (k + 0) + a (k + (m - 1)) ≤ ∑ j ∈ Finset.range m, a (k + j) := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => a (k + j)) hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hne] at this
        have ha1 : 1 ≤ a (k + 0) := h.a_pos _ (by omega)
        have ha2 : a n ≤ a (k + (m - 1)) := by
          rcases eq_or_lt_of_le (show n ≤ k + (m - 1) by omega) with heq | hlt
          · rw [heq]
          · exact le_of_lt (h.a_strictMono n _ hn hlt)
        omega
      have hbs_gt : ∀ k ≥ 1, n ≤ k + m - 1 → a_star m n < b_star m k := by
        intro k hk hkn
        rw [hex.b_eq_sum k hk]
        have hmem1 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hmem2 : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hne : (0 : ℕ) ≠ m - 1 := by omega
        have hsub : {0, m - 1} ⊆ Finset.range m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_ge : a_star m (k + 0) + a_star m (k + (m - 1)) ≤
            ∑ j ∈ Finset.range m, a_star m (k + j) := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => a_star m (k + j)) hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hne] at this
        have ha1 : 1 ≤ a_star m (k + 0) := hex.a_pos _ (by omega)
        have ha2 : a_star m n ≤ a_star m (k + (m - 1)) := by
          rcases eq_or_lt_of_le (show n ≤ k + (m - 1) by omega) with heq | hlt
          · rw [heq]
          · exact le_of_lt (hex.a_strictMono n _ hn hlt)
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `a n < a_star m n`: so `a n` is NOT in `range(a_star m)` (since all `< n` agree!), hence `a n = b_star m k`!
        have hnot_as : ¬ (∃ r ≥ 1, a_star m r = a n) := by
          rintro ⟨r, hr, heq⟩
          rcases lt_trichotomy r n with hrlt | rfl | hrgt
          · rw [← ih r hrlt hr] at heq
            exact ne_of_lt (h.a_strictMono r n hr hrlt) heq
          · omega
          · have := hex.a_strictMono n r hn hrgt; omega
        have hb_ex : ∃ k ≥ 1, b_star m k = a n := by
          by_contra hnb
          exact hnot_as ((hex.complementary (a n) (h.a_pos n hn)).mpr hnb)
        rcases hb_ex with ⟨k, hk, hbk⟩
        by_cases hkn : k + m - 1 < n
        · rw [← hb_lt k hk hkn] at hbk
          exact (h.complementary (a n) (h.a_pos n hn)).mp ⟨n, hn, rfl⟩ ⟨k, hk, hbk⟩
        · have := hbs_gt k hk (by omega); omega
      · -- Symmetric: `a_star m n < a n`
        have hnot_a : ¬ (∃ r ≥ 1, a r = a_star m n) := by
          rintro ⟨r, hr, heq⟩
          rcases lt_trichotomy r n with hrlt | rfl | hrgt
          · rw [ih r hrlt hr] at heq
            exact ne_of_lt (hex.a_strictMono r n hr hrlt) heq
          · omega
          · have := h.a_strictMono n r hn hrgt; omega
        have hb_ex : ∃ k ≥ 1, b k = a_star m n := by
          by_contra hnb
          exact hnot_a ((h.complementary (a_star m n) (hex.a_pos n hn)).mpr hnb)
        rcases hb_ex with ⟨k, hk, hbk⟩
        by_cases hkn : k + m - 1 < n
        · rw [hb_lt k hk hkn] at hbk
          exact (hex.complementary (a_star m n) (hex.a_pos n hn)).mp ⟨n, hn, rfl⟩ ⟨k, hk, hbk⟩
        · have := hb_gt k hk (by omega); omega
  refine ⟨ha, fun k hk => ?_⟩
  rw [h.b_eq_sum k hk, hex.b_eq_sum k hk]
  exact Finset.sum_congr rfl fun j _ => ha (k + j) (by omega)

/-- **Main Theorem 3 (Universal Envelope Bounds & Sharpness)**: for every $m \ge 3$, every
`IsForbiddenSumPair m a b`, and every $n \ge 1$,
$$0 \le \left\lfloor \frac{(m+1)n - 1}{m} \right\rfloor - a_n \le \left\lfloor \frac{m}{2} \right\rfloor,$$
and the upper bound $\lfloor m/2 \rfloor$ is attained infinitely often (for every $j \ge 0$). -/
theorem universal_envelope_bounds (m : ℕ) (hm : 3 ≤ m) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n ≥ 1, a n ≤ ((m + 1) * n - 1) / m ∧ ((m + 1) * n - 1) / m ≤ a n + m / 2) ∧
    (∀ j : ℕ, ∃ n ≥ u_val m (2 * j + 2), ((m + 1) * n - 1) / m = a n + m / 2) := by
  have hun := (forbidden_sum_pair_unique m hm h).1
  have hfloor : ∀ n ≥ 1, ((m + 1) * n - 1) / m = n + (n - 1) / m := by
    intro n hn
    have hge1 : 1 ≤ (m + 1) * n := by nlinarith
    rw [show (m + 1) * n - 1 = (n - 1) + m * n by zify [hn, hge1]; ring]
    rw [Nat.add_mul_div_left _ _ (by omega), add_comm]
  constructor
  · intro n hn
    rw [hun n hn, hfloor n hn]
    unfold a_star
    -- Upper bound: `g_star m n ≤ (n - 1) / m`
    have hub : g_star m n ≤ (n - 1) / m := by
      by_cases h0 : g_star m n = 0
      · rw [h0]; exact Nat.zero_le _
      · have hlt := (p_star_lt_iff_le_g_star m n (g_star m n) hm (by omega)).mpr le_rfl
        have hmul : m * g_star m n ≤ p_star m (g_star m n) := p_star_ge_mul m _
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by zify [hn] at hlt hmul ⊢; nlinarith)
    -- Lower bound: `(n - 1) / m ≤ g_star m n + m / 2`
    have hlb : (n - 1) / m ≤ g_star m n + m / 2 := by
      set q := (n - 1) / m
      by_cases hq : q ≤ m / 2
      · omega
      · set k := q - m / 2
        have hk1 : 1 ≤ k := by omega
        have hM2 := two_mul_M_val m hm
        -- Need `p_star m k < n`, i.e. `m * k + e_star m k < n`!
        -- Since `e_star m k ≤ M_val m` and `m * q ≤ n - 1`, it suffices that `M_val m ≤ m * (m / 2)`!
        have hMle : M_val m ≤ m * (m / 2) := by
          rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hdiv : (r + r) / 2 = r := by omega
            rw [hdiv]; zify [show 2 ≤ r + r by omega] at hM2 ⊢; nlinarith
          · have hdiv : (2 * r + 1) / 2 = r := by omega
            rw [hdiv]; zify [show 2 ≤ 2 * r + 1 by omega] at hM2 ⊢; nlinarith
        have hqk : m * q ≤ n - 1 := Nat.mul_div_le (n - 1) m
        have hplt : p_star m k < n := by
          unfold p_star
          have he := e_star_le_M m k
          have : m * k + m * (m / 2) = m * q := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hk_le := (p_star_lt_iff_le_g_star m n k hm hk1).mp hplt
        omega
    omega
  · -- Sharpness: for each `j`, pick `k = u_{2j+2}` (on the `j`-th `M`-plateau, where `e*(k) = M`)
    -- and set `n = m * (k + m / 2) + 1`!Wait: `k` is at the END of the `M`-plateau, so pick `k = u_{2j+2} - m / 2`!
    -- Since the `M`-plateau has length `m^(2j+2) ≥ 9 > m / 2` (wait: for `j=0`, `m^2 ≥ 3m > m/2`!),
    -- `k_0 = v_{2j+1} + 1` has `e*(k_0) = M`, and we pick `n = m * k_0 + M`!
    -- Let's check `n = m * k_0 + M`:
    -- 1. `p*(k_0) = m * k_0 + M = n`, so `g*(n) = k_0 - 1`!
    -- 2. `(n - 1) / m = (m * k_0 + M - 1) / m = k_0 + (M - 1) / m`!
    -- Wait: `(M - 1) / m`:
    --   - `m = 2r`: `M = (2r+1)(r-1) = 2r^2 - r - 1`, so `M - 1 = 2r^2 - r - 2 = (2r)(r - 1) + (r - 2)`,
    --     so `(M - 1) / m = r - 1 = m / 2 - 1` (for `r ≥ 2`)!
    --     Then `(n - 1) / m - g*(n) = (k_0 + r - 1) - (k_0 - 1) = r = m / 2`!!
    --   - `m = 2r + 1`: `M = (r+1)(2r-1) = 2r^2 + r - 1`, so `M - 1 = 2r^2 + r - 2 = (2r+1)(r - 1) + (2r - 1)`,
    --     so `(M - 1) / m = r - 1 = m / 2 - 1` (for `r ≥ 1`)!
    --     Then `(n - 1) / m - g*(n) = (k_0 + r - 1) - (k_0 - 1) = r = m / 2`!!
    -- OH!! MY!! GOD!! `n = m * u_{2j+2} + M` WORKS FOR EVERY SINGLE `m ≥ 3` AND EVERY `j ≥ 0`!!
    intro j
    set k0 := u_val m (2 * j + 2)
    have hk0_pos : 1 ≤ k0 := u_val_pos m (2 * j + 2) hm
    have hek0 : e_star m k0 = M_val m := e_star_at_u_even m (j + 1) hm
    set n := m * k0 + M_val m
    have hM := M_val_ge_two m hm
    have hM2 := two_mul_M_val m hm
    have hn_ge : u_val m (2 * j + 2) ≤ n := by dsimp [n, k0]; nlinarith
    refine ⟨n, hn_ge, ?_⟩
    rw [hun n (by omega), hfloor n (by omega)]
    unfold a_star
    have hpk0 : p_star m k0 = n := by unfold p_star; rw [hek0]
    have hgn : g_star m n = k0 - 1 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have := (p_star_lt_iff_le_g_star m n k0 hm hk0_pos).mpr (by omega)
        omega
      · by_cases hk0_1 : k0 = 1
        · omega
        · have hlt := p_star_strictMono_on m hm (k0 - 1) k0 (by omega) (by omega)
          exact (p_star_lt_iff_le_g_star m n (k0 - 1) hm (by omega)).mp (by omega)
    have hdiv : (M_val m - 1) / m = m / 2 - 1 := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr : 2 ≤ r := by omega
        have h1 : M_val (r + r) - 1 = (r - 2) + (r + r) * (r - 1) := by
          zify [hr, show 1 ≤ r by omega, show 1 ≤ M_val (r + r) by omega,
            show 2 ≤ r + r by omega] at hM2 ⊢
          nlinarith
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        omega
      · have hr : 1 ≤ r := by omega
        have h1 : M_val (2 * r + 1) - 1 = (2 * r - 1) + (2 * r + 1) * (r - 1) := by
          zify [hr, show 1 ≤ 2 * r by omega, show 1 ≤ M_val (2 * r + 1) by omega,
            show 2 ≤ 2 * r + 1 by omega] at hM2 ⊢
          nlinarith
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        omega
    have hdiv_n : (n - 1) / m = k0 + (m / 2 - 1) := by
      rw [show n - 1 = (M_val m - 1) + m * k0 by omega]
      rw [Nat.add_mul_div_left _ _ (by omega), hdiv, add_comm]
    have hm2 : 1 ≤ m / 2 := by omega
    omega

/-- Exact start index $S_m(k)$ of the $k$-th stable block ($k \ge 1$). -/
def S_block (m k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else m * v_val m (2 * (k - 2)) + 2

/-- Exact end index $E_m(k)$ of the $k$-th stable block ($k \ge 1$). -/
def E_block (m k : ℕ) : ℕ :=
  if k ≤ 1 then m else m * (u_val m (2 * (k - 2) + 1) + 1)

/-- Exact stable-block length $L_m(k) = m^{2(k-1)} + m - 1$ for all $m \ge 3$ and $k \ge 1$. -/
theorem stable_block_length (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    E_block m k - S_block m k + 1 = m ^ (2 * (k - 1)) + m - 1 := by
  unfold S_block E_block
  by_cases hk1 : k ≤ 1
  · have hkeq : k = 1 := by omega
    subst hkeq; simp; omega
  · simp only [hk1, ↓reduceIte]
    have hsub := u_sub_v_eq_pow m (2 * (k - 2)) hm
    have hpow : m * m ^ (2 * (k - 2) + 1) = m ^ (2 * (k - 1)) := by
      rw [← pow_succ', show 2 * (k - 2) + 1 + 1 = 2 * (k - 1) by omega]
    have hle : m * v_val m (2 * (k - 2)) + 2 ≤ m * (u_val m (2 * (k - 2) + 1) + 1) := by
      have := v_val_lt_u_val_succ m (2 * (k - 2)) hm; nlinarith
    zify [hle, show 1 ≤ m ^ (2 * (k - 1)) + m by
      have := Nat.one_le_pow (2 * (k - 1)) m (by omega); omega]
    zify at hsub hpow
    nlinarith

/-- Closed forms for $E_m(k)$ and $S_m(k)$ for all $m \ge 3$ and $k \ge 2$:
$2(m+1) E_m(k) = m(m+2) m^{2(k-1)} + m^2$,
$2(m+1) S_m(k) + m^2 = (m^2 - 2) m^{2(k-1)} + 2m + 4$. -/
theorem stable_block_endpoints_closed_form (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) :
    2 * (m + 1) * E_block m k = m * (m + 2) * m ^ (2 * (k - 1)) + m ^ 2 ∧
    2 * (m + 1) * S_block m k + m ^ 2 = (m ^ 2 - 2) * m ^ (2 * (k - 1)) + 2 * m + 4 := by
  have hE_def : E_block m k = m * (u_val m (2 * (k - 2) + 1) + 1) := by
    unfold E_block; simp [show ¬ k ≤ 1 by omega]
  have hodd := u_odd_succ_closed_form m (k - 2) hm
  have hpow : m * m ^ (2 * (k - 2) + 1) = m ^ (2 * (k - 1)) := by
    rw [← pow_succ', show 2 * (k - 2) + 1 + 1 = 2 * (k - 1) by omega]
  have hE : 2 * (m + 1) * E_block m k = m * (m + 2) * m ^ (2 * (k - 1)) + m ^ 2 := by
    rw [hE_def]
    calc 2 * (m + 1) * (m * (u_val m (2 * (k - 2) + 1) + 1))
        = m * (2 * (m + 1) * (u_val m (2 * (k - 2) + 1) + 1)) := by ring
      _ = m * (m * (m + 2) * m ^ (2 * (k - 2) + 1) + m) := by rw [hodd]
      _ = m * (m + 2) * (m * m ^ (2 * (k - 2) + 1)) + m ^ 2 := by ring
      _ = m * (m + 2) * m ^ (2 * (k - 1)) + m ^ 2 := by rw [hpow]
  refine ⟨hE, ?_⟩
  have hlen := stable_block_length m k hm (by omega)
  have hle : S_block m k ≤ E_block m k := by
    unfold S_block E_block
    simp only [show ¬ k ≤ 1 by omega, ↓reduceIte]
    have := v_val_lt_u_val_succ m (2 * (k - 2)) hm
    nlinarith
  zify [hle, show 2 ≤ m ^ 2 by nlinarith,
    show 1 ≤ m ^ (2 * (k - 1)) + m by
      have := Nat.one_le_pow (2 * (k - 1)) m (by omega); omega] at hlen hE ⊢
  nlinarith

/-- **Main Theorem 4 (Exact Maximal Stable Blocks)**: for every $m \ge 3$, every
`IsForbiddenSumPair m a b`, and every $k \ge 1$:
(1) $a(n) = \lfloor ((m+1)n - 1)/m \rfloor$ for all $n \in [S_m(k), E_m(k)]$;
(2) $a(E_m(k) + 1) < \lfloor ((m+1)(E_m(k)+1) - 1)/m \rfloor$ (right maximality);
(3) for $k \ge 2$, $a(S_m(k) - 1) < \lfloor ((m+1)(S_m(k)-1) - 1)/m \rfloor$ (left maximality). -/
theorem stable_blocks_exact (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n, S_block m k ≤ n → n ≤ E_block m k → a n = ((m + 1) * n - 1) / m) ∧
    a (E_block m k + 1) < ((m + 1) * (E_block m k + 1) - 1) / m ∧
    (2 ≤ k → a (S_block m k - 1) < ((m + 1) * (S_block m k - 1) - 1) / m) := by
  have hun := (forbidden_sum_pair_unique m hm h).1
  have hfloor : ∀ n ≥ 1, ((m + 1) * n - 1) / m = n + (n - 1) / m := by
    intro n hn
    have hge1 : 1 ≤ (m + 1) * n := by nlinarith
    rw [show (m + 1) * n - 1 = (n - 1) + m * n by zify [hn, hge1]; ring]
    rw [Nat.add_mul_div_left _ _ (by omega), add_comm]
  have hub : ∀ n ≥ 1, g_star m n ≤ (n - 1) / m := by
    intro n hn
    by_cases h0 : g_star m n = 0
    · rw [h0]; exact Nat.zero_le _
    · have hlt := (p_star_lt_iff_le_g_star m n (g_star m n) hm (by omega)).mpr le_rfl
      have hmul : m * g_star m n ≤ p_star m (g_star m n) := p_star_ge_mul m _
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by zify [hn] at hlt hmul ⊢; nlinarith)
  by_cases hk1 : k ≤ 1
  · have hkeq : k = 1 := by omega
    subst hkeq
    have hS : S_block m 1 = 1 := by simp [S_block]
    have hE : E_block m 1 = m := by simp [E_block]
    rw [hS, hE]
    have hp1 : p_star m 1 = m + M_val m := by
      unfold p_star; rw [show e_star m 1 = M_val m from e_star_at_u_even m 0 hm]; ring
    have hM := M_val_ge_two m hm
    refine ⟨fun n hn1 hnm => ?_, ?_, fun h2 => by omega⟩
    · rw [hun n hn1, hfloor n hn1]; unfold a_star
      have hg0 : g_star m n = 0 := by
        by_contra hne
        have := (p_star_lt_iff_le_g_star m n 1 hm le_rfl).mpr (by omega)
        omega
      have hd0 : (n - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · rw [hun (m + 1) (by omega), hfloor (m + 1) (by omega)]; unfold a_star
      have hg0 : g_star m (m + 1) = 0 := by
        by_contra hne
        have := (p_star_lt_iff_le_g_star m (m + 1) 1 hm le_rfl).mpr (by omega)
        omega
      have hd1 : (m + 1 - 1) / m = 1 := by simp [Nat.div_self (by omega : 0 < m)]
      omega
  · set j := k - 2
    have hS : S_block m k = m * v_val m (2 * j) + 2 := by unfold S_block; simp [hk1, j]
    have hE : E_block m k = m * (u_val m (2 * j + 1) + 1) := by unfold E_block; simp [hk1, j]
    rw [hS, hE]
    have hM := M_val_ge_two m hm
    have hv_pos : 1 ≤ v_val m (2 * j) := le_trans (u_val_pos m (2 * j) hm) (Nat.le_add_right _ _)
    refine ⟨fun n hn1 hn2 => ?_, ?_, fun _ => ?_⟩
    · -- Inside `[m * v_{2j} + 2, m * (u_{2j+1} + 1)]`: let `q = (n - 1) / m`.
      -- Then `v_{2j} + 1 ≤ q ≤ u_{2j+1}` (WAIT: at `n = m * v_{2j} + 2`, `q = v_{2j}` and `p*(v_{2j}) = m*v_{2j} + 1 < n`!).
      rw [hun n (by omega), hfloor n (by omega)]; unfold a_star
      suffices hge : (n - 1) / m ≤ g_star m n by have := hub n (by omega); omega
      set q := (n - 1) / m
      have hq_lo : v_val m (2 * j) ≤ q :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      have hq_hi : q ≤ u_val m (2 * j + 1) := by
        have hlt : n - 1 < (u_val m (2 * j + 1) + 1) * m := by rw [mul_comm]; omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt
        omega
      rcases eq_or_lt_of_le hq_lo with hqv | hqv_lt
      · -- `q = v_{2j}`: `e*(v_{2j}) = 1` (last down-step of Phase `2j`!), so `p*(v_{2j}) = m*v_{2j} + 1 < n`!
        have hev : e_star m (v_val m (2 * j)) = 1 := by
          unfold v_val
          have := e_star_at_step_even m j (M_val m - 1) hm (by omega)
          omega
        have hplt : p_star m q < n := by
          unfold p_star; rw [← hqv, hev]; omega
        exact (p_star_lt_iff_le_g_star m n q hm (by omega)).mp hplt
      · -- `v_{2j} + 1 ≤ q ≤ u_{2j+1}`: on the zero-plateau, so `e*(q) = 0` and `p*(q) = m * q ≤ n - 1 < n`!
        have heq : e_star m q = 0 := e_star_eq_zero_on_plateau m j q hm (by omega) hq_hi
        have hqm : m * q ≤ n - 1 := Nat.mul_div_le (n - 1) m
        have hplt : p_star m q < n := by unfold p_star; rw [heq]; omega
        exact (p_star_lt_iff_le_g_star m n q hm (by omega)).mp hplt
    · -- Right maximality at `n = m * (u_{2j+1} + 1) + 1`: `(n - 1) / m = u_{2j+1} + 1`,
      -- while `e*(u_{2j+1} + 1) = 1` (since `u_{2j+1}` is the first up-step of Phase `2j+1`!),
      -- so `p*(u_{2j+1} + 1) = m * (u_{2j+1} + 1) + 1 = n`, hence `g*(n) < u_{2j+1} + 1`!
      set n := m * (u_val m (2 * j + 1) + 1) + 1
      rw [hun n (by omega), hfloor n (by omega)]; unfold a_star
      have hdiv : (n - 1) / m = u_val m (2 * j + 1) + 1 := by
        rw [show n - 1 = m * (u_val m (2 * j + 1) + 1) by omega]
        exact Nat.mul_div_cancel_left _ (by omega)
      have he1 : e_star m (u_val m (2 * j + 1) + 1) = 1 := by
        have h0 := e_star_at_u_odd m j hm
        have hst := e_star_step_cases m (u_val m (2 * j + 1)) hm (u_val_pos m _ hm)
        rcases hst with ⟨j2, i2, hi2, heq2, _⟩ | ⟨_, _, _, _, hdiff⟩ | ⟨_, hno_od, _⟩
        · exfalso
          have h1 := phaseOf_eq_of_bounds m (u_val m (2 * j + 1)) (2 * j + 1) hm le_rfl
            (u_val_strictMono m hm (Nat.lt_succ_self _))
          have hle_v : u_val m (2 * j + 1) ≤ v_val m (2 * j2) := by
            rw [heq2]; unfold v_val; have := delta_val_pos m (2 * j2) hm; nlinarith
          have h2 := phaseOf_eq_of_bounds m (u_val m (2 * j + 1)) (2 * j2) hm (by omega)
            (lt_of_le_of_lt hle_v (v_val_lt_u_val_succ m (2 * j2) hm))
          omega
        · omega
        · exfalso; exact hno_od ⟨j, 0, by omega, by simp⟩
      have hp_eq : p_star m (u_val m (2 * j + 1) + 1) = n := by
        unfold p_star; rw [he1]
      have hglt : g_star m n < u_val m (2 * j + 1) + 1 := by
        by_contra hge; push Not at hge
        have := (p_star_lt_iff_le_g_star m n (u_val m (2 * j + 1) + 1) hm (by omega)).mpr hge
        omega
      omega
    · -- Left maximality at `n = m * v_{2j} + 1`: `(n - 1) / m = v_{2j}`,
      -- while `e*(v_{2j}) = 1`, so `p*(v_{2j}) = m * v_{2j} + 1 = n`, hence `g*(n) < v_{2j}`!
      set n := m * v_val m (2 * j) + 1
      have hsub1 : m * v_val m (2 * j) + 2 - 1 = n := by omega
      rw [hsub1, hun n (by omega), hfloor n (by omega)]; unfold a_star
      have hdiv : (n - 1) / m = v_val m (2 * j) := by
        rw [show n - 1 = m * v_val m (2 * j) by omega]
        exact Nat.mul_div_cancel_left _ (by omega)
      have hev : e_star m (v_val m (2 * j)) = 1 := by
        unfold v_val
        have := e_star_at_step_even m j (M_val m - 1) hm (by omega)
        omega
      have hp_eq : p_star m (v_val m (2 * j)) = n := by unfold p_star; rw [hev]
      have hglt : g_star m n < v_val m (2 * j) := by
        by_contra hge; push Not at hge
        have := (p_star_lt_iff_le_g_star m n (v_val m (2 * j)) hm hv_pos).mpr hge
        omega
      omega

/-- **Main Theorem 5 (Complete Resolution of OEIS A394676 Conjectures 1 & 2, $m = 4$)**:
for the 4-term forbidden-sum sequence $(a, b)$ (`IsForbiddenSumPair 4 a b`):
(1) $0 \le \lfloor (5n - 1)/4 \rfloor - a(n) \le 2$ for all $n \ge 1$, with defect $2$ attained infinitely often;
(2) for every $k \ge 1$, the $k$-th maximal stable block $[S_4(k), E_4(k)]$ has exact length $16^{k-1} + 3$;
(3) for every $k \ge 2$, $5 S_4(k) = 7 \cdot 16^{k-1} - 2$ and $5 E_4(k) = 12 \cdot 16^{k-1} + 8$;
(4) concrete exact blocks for $k = 1, 2, 3, 4, 5$: $[1, 4], [22, 40], [358, 616], [5734, 9832], [91750, 157288]$
    (correcting the off-by-1 starting-index typo in the OEIS A394676 comment for $k \ge 3$). -/
theorem a394676_complete_resolution {a b : ℕ → ℕ} (h : IsForbiddenSumPair 4 a b) :
    (∀ n ≥ 1, a n ≤ (5 * n - 1) / 4 ∧ (5 * n - 1) / 4 ≤ a n + 2) ∧
    (∀ k ≥ 1, E_block 4 k - S_block 4 k + 1 = 16 ^ (k - 1) + 3 ∧
      (∀ n, S_block 4 k ≤ n → n ≤ E_block 4 k → a n = (5 * n - 1) / 4)) ∧
    (∀ k ≥ 2, 5 * S_block 4 k + 2 = 7 * 16 ^ (k - 1) ∧ 5 * E_block 4 k = 12 * 16 ^ (k - 1) + 8) ∧
    (S_block 4 1 = 1 ∧ E_block 4 1 = 4 ∧
     S_block 4 2 = 22 ∧ E_block 4 2 = 40 ∧
     S_block 4 3 = 358 ∧ E_block 4 3 = 616 ∧
     S_block 4 4 = 5734 ∧ E_block 4 4 = 9832 ∧
     S_block 4 5 = 91750 ∧ E_block 4 5 = 157288) := by
  have henv := (universal_envelope_bounds 4 (by omega) h).1
  refine ⟨henv, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have hlen := stable_block_length 4 k (by omega) hk
    have hpow : (4 : ℕ) ^ (2 * (k - 1)) = 16 ^ (k - 1) := by
      rw [pow_mul]; norm_num
    rw [hpow] at hlen
    exact ⟨by omega, (stable_blocks_exact 4 k (by omega) hk h).1⟩
  · have hcf := stable_block_endpoints_closed_form 4 k (by omega) hk
    have hpow : (4 : ℕ) ^ (2 * (k - 1)) = 16 ^ (k - 1) := by
      rw [pow_mul]; norm_num
    rw [hpow] at hcf
    omega
  · have h1 : S_block 4 1 = 1 ∧ E_block 4 1 = 4 := by simp [S_block, E_block]
    have hcf2 := stable_block_endpoints_closed_form 4 2 (by omega) (by omega)
    have hcf3 := stable_block_endpoints_closed_form 4 3 (by omega) (by omega)
    have hcf4 := stable_block_endpoints_closed_form 4 4 (by omega) (by omega)
    have hcf5 := stable_block_endpoints_closed_form 4 5 (by omega) (by omega)
    omega

/-- **Main Theorem 6 (Formal Verification of OEIS A394576 Conjectures 1 & 2, $m = 3$)**:
for the 3-term forbidden-sum sequence $(a, b)$ (`IsForbiddenSumPair 3 a b`):
(1) $0 \le \lfloor (4n - 1)/3 \rfloor - a(n) \le 1$ for all $n \ge 1$;
(2) for every $k \ge 1$, the $k$-th maximal stable block $[S_3(k), E_3(k)]$ has exact length $9^{k-1} + 2$;
(3) for every $k \ge 2$, $8 S_3(k) = 7 \cdot 9^{k-1} + 1$ and $8 E_3(k) = 15 \cdot 9^{k-1} + 9$;
(4) exact gap length $G_3(k) = S_3(k) - E_3(k - 1) - 1 = 6 \cdot 9^{k-2} - 2$ for all $k \ge 2$. -/
theorem a394576_conjectures_1_2 {a b : ℕ → ℕ} (h : IsForbiddenSumPair 3 a b) :
    (∀ n ≥ 1, a n ≤ (4 * n - 1) / 3 ∧ (4 * n - 1) / 3 ≤ a n + 1) ∧
    (∀ k ≥ 1, E_block 3 k - S_block 3 k + 1 = 9 ^ (k - 1) + 2 ∧
      (∀ n, S_block 3 k ≤ n → n ≤ E_block 3 k → a n = (4 * n - 1) / 3)) ∧
    (∀ k ≥ 2, 8 * S_block 3 k = 7 * 9 ^ (k - 1) + 1 ∧ 8 * E_block 3 k = 15 * 9 ^ (k - 1) + 9) ∧
    (∀ k ≥ 2, S_block 3 k - E_block 3 (k - 1) - 1 = 6 * 9 ^ (k - 2) - 2) := by
  have henv := (universal_envelope_bounds 3 (by omega) h).1
  refine ⟨henv, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hlen := stable_block_length 3 k (by omega) hk
    have hpow : (3 : ℕ) ^ (2 * (k - 1)) = 9 ^ (k - 1) := by
      rw [pow_mul]; norm_num
    rw [hpow] at hlen
    exact ⟨by omega, (stable_blocks_exact 3 k (by omega) hk h).1⟩
  · have hcf := stable_block_endpoints_closed_form 3 k (by omega) hk
    have hpow : (3 : ℕ) ^ (2 * (k - 1)) = 9 ^ (k - 1) := by
      rw [pow_mul]; norm_num
    rw [hpow] at hcf
    omega
  · by_cases hk2 : k = 2
    · subst hk2
      have hcf2 := stable_block_endpoints_closed_form 3 2 (by omega) (by omega)
      have hE1 : E_block 3 (2 - 1) = 3 := by simp [E_block]
      omega
    · have hcfk := stable_block_endpoints_closed_form 3 k (by omega) (by omega)
      have hcfp := stable_block_endpoints_closed_form 3 (k - 1) (by omega) (by omega)
      have hpow1 : (3 : ℕ) ^ (2 * (k - 1)) = 9 * 9 ^ (k - 2) := by
        rw [show 2 * (k - 1) = 2 + 2 * (k - 2) by omega, pow_add, pow_mul]; norm_num
      have hpow2 : (3 : ℕ) ^ (2 * (k - 1 - 1)) = 9 ^ (k - 2) := by
        rw [show k - 1 - 1 = k - 2 by omega, pow_mul]; norm_num
      rw [hpow1] at hcfk
      rw [hpow2] at hcfp
      have h9ge : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
      omega

end ForbiddenSumComplementary

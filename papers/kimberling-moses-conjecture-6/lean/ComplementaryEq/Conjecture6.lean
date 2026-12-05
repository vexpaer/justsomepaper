import ComplementaryEq.Basic

namespace ComplementaryEq

/-!
# Complete Resolution and Correction of Conjecture 6 (Kimberling & Moses, JIS 24, 2021)

For all integers `h ≥ 2` and `k ≥ 2`, consider the complementary equation
  `a n = b (h * n) + b (k * h * n)`   (`n ≥ 0`),   `b 0 = 1`.

Set:
  `S h k := h * (k + 1) + 1`
  `M h k := (k + 1) * S h k = (k + 1) * (h * (k + 1) + 1)`   (value period of `a` and `b`)
  `P h k := h * (k + 1) * (k + 1) = M h k - (k + 1)`          (index period of `b`)

We construct the explicit complementary pair `(aSeq h k, bSeq h k)` and prove:
1. `IsSolution h k 0 (aSeq h k) (bSeq h k)` (so by `solution_unique`, it is the UNIQUE solution!).
2. `a` satisfies the exact initial terms `a 0 = 2`, `a j = j * h * (k + 1) + j + 3` (`1 ≤ j ≤ k`),
   the periodicity `a (n + (k + 1)) = a n + M h k`, the linear recurrence
   `a n = a (n - 1) + a (n - k - 1) - a (n - k - 2)` (`n ≥ k + 2`), and consists precisely of
   all positive integers congruent modulo `M h k` to `{a 0, a 1, ..., a k}`.
3. `b` satisfies the periodicity `b (n + P h k) = b n + M h k` and the linear recurrence
   `b n = b (n - 1) + b (n - P h k) - b (n - P h k - 1)` (`n ≥ P h k + 1`).
4. **Refutation of the two printed formula errors in Conjecture 6**:
   - For every `h ≥ 3, k ≥ 2`, the printed modulus `M_conj = (k + 1) * (2 * k + h + 1)` fails:
     `a 0 + M_conj` is NOT in `range a` (and `M_conj < M h k`; they agree iff `h = 2`).
   - For every `h ≥ 2, k ≥ 2`, the printed lag `m_conj = (k + 2) * h * k + h - 5 = P h k - 5`
     fails the recurrence `b n = b (n - 1) + b (n - m_conj) - b (n - m_conj - 1)` at `n = P h k + 1`.
-/

/-- Step parameter `S = h(k + 1) + 1`. -/
def stepS (h k : Nat) : Nat := h * (k + 1) + 1

/-- True value modulus `M = (k + 1)(h(k + 1) + 1)`. -/
def modM (h k : Nat) : Nat := (k + 1) * stepS h k

/-- True index period of `b`: `P = h(k + 1)^2 = M - (k + 1)`. -/
def perP (h k : Nat) : Nat := h * (k + 1) * (k + 1)

/-- Residue representative `r_j` in `{1, ..., M}` for `0 ≤ j ≤ k`. -/
def resA (h k j : Nat) : Nat :=
  if j = 0 then 2 else j * stepS h k + 3

/-- Explicit closed form for `a n`. -/
def aSeq (h k n : Nat) : Nat :=
  (n / (k + 1)) * modM h k + resA h k (n % (k + 1))

/-- Within-period closed form for `b t` (`0 ≤ t < P h k`):
    - `t = 0` → `1`
    - `1 ≤ t ≤ S` → `t + 2` (covers `3, ..., S + 2`)
    - `t ≥ S + 1`: let `u = (t - 2) / (S - 1)` (so `1 ≤ u ≤ k`), then `b_0(t) = t + u + 2`!
    Remarkably, this single formula covers ALL `1 ≤ t < P h k`! Let's verify:
    - For `t = 1`: `u = 0`, `t + u + 2 = 3`.
    - For `2 ≤ t ≤ S`: `0 ≤ t - 2 ≤ S - 2 < S - 1`, so `u = 0` and `t + u + 2 = t + 2`!
    - For `j(S - 1) + 2 ≤ t ≤ (j + 1)(S - 1) + 1` (`1 ≤ j ≤ k - 1`): `u = j`, so `t + u + 2 = t + j + 2`,
      which ranges from `j*S + 4` to `(j + 1)*S + 2`!
    - For `k(S - 1) + 2 ≤ t < (k + 1)(S - 1)`: `u = k`, so `t + u + 2 = t + k + 2`,
      which ranges from `k*S + 4` to `(k + 1)*S = M`! -/
def bRem (h k t : Nat) : Nat :=
  if t = 0 then 1
  else t + (t - 2) / (h * (k + 1)) + 2

/-- Explicit closed form for `b m`. -/
def bSeq (h k m : Nat) : Nat :=
  (m / perP h k) * modM h k + bRem h k (m % perP h k)

theorem stepS_ge_seven {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) : 7 ≤ stepS h k := by
  dsimp [stepS]
  have : 2 * 3 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega)
  omega

theorem hkp1_pos {h k : Nat} (hh : 2 ≤ h) : 0 < h * (k + 1) :=
  Nat.mul_pos (by omega) (Nat.succ_pos k)

theorem perP_eq {h k : Nat} : perP h k = (k + 1) * (h * (k + 1)) := by
  dsimp [perP]
  rw [Nat.mul_comm (k + 1) (h * (k + 1))]

theorem perP_pos {h k : Nat} (hh : 2 ≤ h) : 0 < perP h k := by
  rw [perP_eq]
  exact Nat.mul_pos (Nat.succ_pos k) (hkp1_pos hh)

theorem modM_eq_perP_add {h k : Nat} : modM h k = perP h k + (k + 1) := by
  dsimp [modM, stepS, perP]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (k + 1) (h * (k + 1))]

theorem resA_pos {h k j : Nat} : 1 ≤ resA h k j := by
  dsimp [resA]; split <;> omega

theorem resA_lt_modM {h k j : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (hj : j ≤ k) :
    resA h k j < modM h k := by
  have hS := stepS_ge_seven hh hk
  dsimp [resA, modM]
  split
  · have : 3 * 7 ≤ (k + 1) * stepS h k := Nat.mul_le_mul (by omega) hS
    omega
  · have h1 : j * stepS h k ≤ k * stepS h k := Nat.mul_le_mul_right _ hj
    have h2 : (k + 1) * stepS h k = k * stepS h k + stepS h k := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem resA_strict {h k j : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    resA h k j < resA h k (j + 1) := by
  have hS := stepS_ge_seven hh hk
  dsimp [resA]
  split
  · simp
  · simp; rw [Nat.add_mul, Nat.one_mul]; omega

theorem aSeq_pos (h k n : Nat) : 1 ≤ aSeq h k n := by
  dsimp [aSeq]; have := @resA_pos h k (n % (k + 1)); omega

theorem aSeq_strict {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (n : Nat) :
    aSeq h k n < aSeq h k (n + 1) := by
  dsimp [aSeq]
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hmod_lt : n % (k + 1) < k + 1 := Nat.mod_lt n hpos
  by_cases hlast : n % (k + 1) = k
  · have hdiv : (n + 1) / (k + 1) = n / (k + 1) + 1 := by
      have h1 : n + 1 = (n / (k + 1) + 1) * (k + 1) := by
        have := Nat.div_add_mod n (k + 1)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / (k + 1))]
        omega
      rw [h1, Nat.mul_div_cancel _ hpos]
    have hmod : (n + 1) % (k + 1) = 0 := by
      have h1 : n + 1 = (n / (k + 1) + 1) * (k + 1) := by
        have := Nat.div_add_mod n (k + 1)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / (k + 1))]
        omega
      rw [h1, Nat.mul_mod_left]
    rw [hdiv, hmod, hlast, Nat.add_mul, Nat.one_mul]
    have hlt := resA_lt_modM hh hk (Nat.le_refl k)
    have hr0 : resA h k 0 = 2 := rfl
    omega
  · have hdiv : (n + 1) / (k + 1) = n / (k + 1) := by
      have h1 : n + 1 = (k + 1) * (n / (k + 1)) + (n % (k + 1) + 1) := by
        have := Nat.div_add_mod n (k + 1); omega
      have h0 : (n % (k + 1) + 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, Nat.mul_add_div hpos, h0, Nat.add_zero]
    have hmod : (n + 1) % (k + 1) = n % (k + 1) + 1 := by
      have h1 : n + 1 = (k + 1) * (n / (k + 1)) + (n % (k + 1) + 1) := by
        have := Nat.div_add_mod n (k + 1); omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    have hlt := resA_strict (j := n % (k + 1)) hh hk
    omega

theorem bRem_pos (h k t : Nat) : 1 ≤ bRem h k t := by
  dsimp [bRem]; split
  · omega
  · exact Nat.le_add_left 1 _

theorem bRem_le_modM {h k t : Nat} (hh : 2 ≤ h) (ht : t < perP h k) :
    bRem h k t ≤ modM h k := by
  dsimp [bRem]
  split
  · have : 0 < modM h k := by rw [modM_eq_perP_add]; omega
    omega
  · have hd : (t - 2) / (h * (k + 1)) ≤ k := by
      have hpos := hkp1_pos (k := k) hh
      have hlt : t - 2 < (k + 1) * (h * (k + 1)) := by
        rw [← perP_eq]; omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    have hM := @modM_eq_perP_add h k
    omega

theorem bRem_strict (h k t : Nat) :
    bRem h k t < bRem h k (t + 1) := by
  dsimp [bRem]
  split
  · simp
  · simp
    have h1 : (t - 2) / (h * (k + 1)) ≤ (t - 1) / (h * (k + 1)) :=
      Nat.div_le_div_right (by omega)
    omega

theorem bSeq_pos (h k m : Nat) : 1 ≤ bSeq h k m := by
  dsimp [bSeq]; have := bRem_pos h k (m % perP h k); omega

theorem bSeq_zero (h k : Nat) : bSeq h k 0 = 1 := by
  dsimp [bSeq, bRem]; simp

theorem bSeq_strict {h k : Nat} (hh : 2 ≤ h) (m : Nat) :
    bSeq h k m < bSeq h k (m + 1) := by
  dsimp [bSeq]
  have hP := perP_pos (k := k) hh
  have hmod_lt : m % perP h k < perP h k := Nat.mod_lt m hP
  by_cases hlast : m % perP h k = perP h k - 1
  · have h1 : m + 1 = (m / perP h k + 1) * perP h k := by
      have := Nat.div_add_mod m (perP h k)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / perP h k)]
      omega
    have hdiv : (m + 1) / perP h k = m / perP h k + 1 := by
      rw [h1, Nat.mul_div_cancel _ hP]
    have hmod : (m + 1) % perP h k = 0 := by
      rw [h1, Nat.mul_mod_left]
    rw [hdiv, hmod, Nat.add_mul, Nat.one_mul]
    have hle := bRem_le_modM hh hmod_lt
    have hb0 : bRem h k 0 = 1 := rfl
    omega
  · have h1 : m + 1 = perP h k * (m / perP h k) + (m % perP h k + 1) := by
      have := Nat.div_add_mod m (perP h k); omega
    have hdiv : (m + 1) / perP h k = m / perP h k := by
      have h0 : (m % perP h k + 1) / perP h k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, Nat.mul_add_div hP, h0, Nat.add_zero]
    have hmod : (m + 1) % perP h k = m % perP h k + 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    have hlt := bRem_strict h k (m % perP h k)
    omega

/-- Within a single period `{1, ..., M h k}`, `resA h k j` and `bRem h k t` are disjoint! -/
theorem resA_ne_bRem {h k j t : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (hj : j ≤ k) (ht : t < perP h k) :
    resA h k j ≠ bRem h k t := by
  have hS := stepS_ge_seven hh hk
  have hd_pos : 0 < h * (k + 1) := hkp1_pos hh
  dsimp [resA, bRem]
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]
    split
    · omega
    · rename_i ht0; have : 0 ≤ (t - 2) / (h * (k + 1)) := Nat.zero_le _; omega
  · simp only [hj0, ↓reduceIte]
    split
    · omega
    · rename_i ht0
      intro heq
      -- Let `d = h * (k + 1) = S - 1` and `u = (t - 2) / d`.
      -- Then `t - 2 = d * u + r` with `0 ≤ r < d`, so
      -- `t + u + 2 = d * u + r + 2 + u + 2 = u * (d + 1) + r + 4 = u * S + r + 4` (when `t ≥ 2`)!
      -- Wait: if `t = 1`, LHS = `j * S + 3 ≥ 10`, RHS = `1 + 0 + 2 = 3`, impossible!
      -- If `t ≥ 2`: `t + u + 2 = u * S + (t - 2) % d + 4`!
      -- Compare mod `S`: LHS = `j * S + 3`, RHS = `u * S + ((t - 2) % d + 4)`.
      -- Since `0 ≤ (t - 2) % d ≤ d - 1 = S - 2`, we have `4 ≤ (t - 2) % d + 4 ≤ S + 2`!
      -- For `u * S + r + 4 = j * S + 3`, we must have `r + 4 ≡ 3 (mod S)`, i.e. `r + 4 = S + 3`,
      -- impossible since `r + 4 ≤ S + 2 < S + 3`!!
      by_cases ht1 : t = 1
      · subst ht1; simp at heq
        have : 1 * 7 ≤ j * stepS h k := Nat.mul_le_mul (by omega) hS
        omega
      · have ht2 : 2 ≤ t := by omega
        let d := h * (k + 1)
        let u := (t - 2) / d
        let r := (t - 2) % d
        have hr_lt : r < d := Nat.mod_lt _ hd_pos
        have hdiv : d * u + r = t - 2 := Nat.div_add_mod (t - 2) d
        have hS_eq : stepS h k = d + 1 := rfl
        have hrhs : t + u + 2 = u * stepS h k + (r + 4) := by
          rw [hS_eq, Nat.mul_add, Nat.mul_one, Nat.mul_comm u d]
          omega
        rw [hrhs] at heq
        -- Now `j * stepS h k + 3 = u * stepS h k + (r + 4)` with `r < stepS h k - 1`, i.e., `r + 4 ≤ stepS h k + 2`!
        rcases Nat.lt_trichotomy j u with hlt | he | hgt
        · have : (j + 1) * stepS h k ≤ u * stepS h k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        · subst he; omega
        · have : (u + 1) * stepS h k ≤ j * stepS h k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega

/-- `aSeq h k` and `bSeq h k` are globally disjoint! -/
theorem ab_disjoint {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (m n : Nat) :
    aSeq h k m ≠ bSeq h k n := by
  intro heq
  dsimp [aSeq, bSeq] at heq
  have hM_pos : 0 < modM h k := by rw [modM_eq_perP_add]; omega
  have ha_lt : resA h k (m % (k + 1)) < modM h k :=
    resA_lt_modM hh hk (Nat.le_of_lt_succ (Nat.mod_lt m (Nat.succ_pos k)))
  have ha_pos : 1 ≤ resA h k (m % (k + 1)) := resA_pos
  have hb_le : bRem h k (n % perP h k) ≤ modM h k :=
    bRem_le_modM hh (Nat.mod_lt n (perP_pos hh))
  have hb_pos : 1 ≤ bRem h k (n % perP h k) := bRem_pos h k _
  -- Since `1 ≤ resA < M` and `1 ≤ bRem ≤ M`, equality `q1 * M + r1 = q2 * M + r2` forces `q1 = q2` and `r1 = r2`!
  rcases Nat.lt_trichotomy (m / (k + 1)) (n / perP h k) with hlt | hq | hgt
  · have : (m / (k + 1) + 1) * modM h k ≤ (n / perP h k) * modM h k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · rw [hq] at heq
    have hr : resA h k (m % (k + 1)) = bRem h k (n % perP h k) := by omega
    exact resA_ne_bRem hh hk (Nat.le_of_lt_succ (Nat.mod_lt m (Nat.succ_pos k)))
      (Nat.mod_lt n (perP_pos hh)) hr
  · have : (n / perP h k + 1) * modM h k ≤ (m / (k + 1)) * modM h k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Within a single period `{1, ..., M h k}`, every `x` is either `resA h k j` (for some `j ≤ k`)
    or `bRem h k t` (for some `t < P h k`)! -/
theorem cover_period {h k x : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (hx1 : 1 ≤ x) (hxM : x ≤ modM h k) :
    (∃ j, j ≤ k ∧ resA h k j = x) ∨ (∃ t, t < perP h k ∧ bRem h k t = x) := by
  have hS := stepS_ge_seven hh hk
  have hd_pos : 0 < h * (k + 1) := hkp1_pos hh
  let d := h * (k + 1)
  have hS_eq : stepS h k = d + 1 := rfl
  by_cases hx_small : x ≤ 3
  · have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inr ⟨0, perP_pos hh, rfl⟩
    · exact Or.inl ⟨0, Nat.zero_le k, rfl⟩
    · refine Or.inr ⟨1, ?_, ?_⟩
      · rw [perP_eq]; have hd6 : 2 * 3 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega)
        have : 3 * 6 ≤ (k + 1) * (h * (k + 1)) := Nat.mul_le_mul (by omega) (by omega); omega
      · dsimp [bRem]; simp
  · -- `4 ≤ x ≤ (k + 1) * S`: write `x - 4 = u * S + r` with `0 ≤ r < S` and `0 ≤ u ≤ k`!
    let u := (x - 4) / stepS h k
    let r := (x - 4) % stepS h k
    have hr_lt : r < stepS h k := Nat.mod_lt _ (by omega)
    have hdiv : stepS h k * u + r = x - 4 := Nat.div_add_mod (x - 4) (stepS h k)
    have hu_le : u ≤ k := by
      have hlt : x - 4 < (k + 1) * stepS h k := by dsimp [modM] at hxM; omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    by_cases hlast : r = d
    · -- `r = d = S - 1`: then `x = u * S + (S - 1) + 4 = (u + 1) * S + 3 = resA h k (u + 1)`!
      -- Wait: can `u = k`? If `u = k` and `r = S - 1`, then `x = (k + 1) * S + 3 > M`, impossible!
      have hu_lt : u < k := by
        suffices ¬ k ≤ u by omega
        intro hge
        have huk : u = k := by omega
        dsimp [modM] at hxM
        have hM1 : (k + 1) * stepS h k = stepS h k * k + stepS h k := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        rw [huk, hlast] at hdiv
        omega
      refine Or.inl ⟨u + 1, by omega, ?_⟩
      dsimp [resA]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm u (stepS h k)]
      omega
    · -- `0 ≤ r < d`: take `t = u * d + r + 2`!
      -- Check `t < P = (k + 1) * d`: if `u < k`, `t ≤ (k-1)*d + (d-1) + 2 = k*d + 1 < (k+1)*d`!
      -- If `u = k`, since `x ≤ (k + 1) * S = k * S + S`, we have `r ≤ S - 4 = d - 3`, so
      -- `t = k * d + r + 2 ≤ k * d + d - 1 < (k + 1) * d`!
      have ht_lt : u * d + r + 2 < perP h k := by
        rw [perP_eq]
        by_cases huk : u = k
        · rw [huk] at hdiv ⊢
          dsimp [modM] at hxM
          have hM1 : (k + 1) * stepS h k = stepS h k * k + stepS h k := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          have hr_bound : r + 4 ≤ stepS h k := by omega
          change k * d + r + 2 < (k + 1) * d
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · have hu1 : u + 1 ≤ k := by omega
          have h1 : (u + 1) * d ≤ k * d := Nat.mul_le_mul_right d hu1
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : (k + 1) * d = k * d + d := by rw [Nat.add_mul, Nat.one_mul]
          change u * d + r + 2 < (k + 1) * d
          omega
      refine Or.inr ⟨u * d + r + 2, ht_lt, ?_⟩
      dsimp [bRem]
      have hsub : u * d + r + 2 - 2 = d * u + r := by rw [Nat.mul_comm]; omega
      rw [hsub, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have h1 : stepS h k * u = u * d + u := by
        rw [Nat.mul_comm, hS_eq, Nat.mul_add, Nat.mul_one]
      omega

/-- Global coverage of `ℤ_{≥ 1}` by `aSeq h k` and `bSeq h k`! -/
theorem ab_cover {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (x : Nat) (hx : 1 ≤ x) :
    (∃ n, aSeq h k n = x) ∨ (∃ m, bSeq h k m = x) := by
  have hM_pos : 0 < modM h k := by rw [modM_eq_perP_add]; omega
  let q := (x - 1) / modM h k
  let r := (x - 1) % modM h k + 1
  have hr1 : 1 ≤ r := by omega
  have hrM : r ≤ modM h k := by have := Nat.mod_lt (x - 1) hM_pos; omega
  have hx_eq : q * modM h k + r = x := by
    dsimp [q, r]
    have := Nat.div_add_mod (x - 1) (modM h k)
    rw [Nat.mul_comm] at this
    omega
  rcases cover_period hh hk hr1 hrM with ⟨j, hj, hres⟩ | ⟨t, ht, hbrem⟩
  · refine Or.inl ⟨q * (k + 1) + j, ?_⟩
    dsimp [aSeq]
    have hpos : 0 < k + 1 := Nat.succ_pos k
    have hdiv : (q * (k + 1) + j) / (k + 1) = q := by
      rw [Nat.mul_comm q, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (q * (k + 1) + j) % (k + 1) = j := by
      rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod, hres, hx_eq]
  · refine Or.inr ⟨q * perP h k + t, ?_⟩
    dsimp [bSeq]
    have hP := perP_pos (k := k) hh
    have hdiv : (q * perP h k + t) / perP h k = q := by
      rw [Nat.mul_comm q, Nat.mul_add_div hP, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (q * perP h k + t) % perP h k = t := by
      rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hdiv, hmod, hbrem, hx_eq]

/-- Key closed-form evaluation of `bSeq h k` on multiples of `d = h(k + 1)`:
    `bSeq h k (u * (h * (k + 1))) = u * stepS h k + 1`. -/
theorem bSeq_mul_d {h k : Nat} (hh : 2 ≤ h) (u : Nat) :
    bSeq h k (u * (h * (k + 1))) = u * stepS h k + 1 := by
  let d := h * (k + 1)
  have hd_pos : 0 < d := hkp1_pos hh
  have hP : perP h k = (k + 1) * d := perP_eq
  let q := u / (k + 1)
  let j := u % (k + 1)
  have hj_lt : j < k + 1 := Nat.mod_lt u (Nat.succ_pos k)
  have hu_eq : q * (k + 1) + j = u := by
    have := Nat.div_add_mod u (k + 1); rw [Nat.mul_comm] at this; exact this
  have hm_eq : u * d = perP h k * q + j * d := by
    rw [← hu_eq, Nat.add_mul, hP]
    have : q * (k + 1) * d = (k + 1) * d * q := by
      rw [Nat.mul_assoc, Nat.mul_comm q]
    omega
  have hjd_lt : j * d < perP h k := by
    rw [hP]; exact Nat.mul_lt_mul_of_pos_right hj_lt hd_pos
  have hP_pos := perP_pos (k := k) hh
  dsimp [bSeq]
  rw [hm_eq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hjd_lt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hjd_lt]
  by_cases hj0 : j = 0
  · rw [hj0]
    simp only [Nat.zero_mul, bRem, ↓reduceIte]
    have huq : u = q * (k + 1) := by omega
    rw [huq]; dsimp [modM]; rw [Nat.mul_assoc]
  · have hjd_ge2 : 2 ≤ j * d := by
      have : 1 * 2 ≤ j * d := Nat.mul_le_mul (by omega) (by have : 2 * 1 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega); omega)
      omega
    dsimp [bRem]
    have hjd_ne : j * d ≠ 0 := by omega
    simp only [hjd_ne, ↓reduceIte]
    -- `(j * d - 2) / d = j - 1` because `j * d - 2 = (j - 1) * d + (d - 2)` and `0 ≤ d - 2 < d`!
    have hd_ge2 : 2 ≤ d := by
      have : 2 * 1 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega); omega
    have hsub : j * d - 2 = d * (j - 1) + (d - 2) := by
      have h1 : j * d = (j - 1) * d + d := by
        have : j = (j - 1) + 1 := by omega
        calc j * d = ((j - 1) + 1) * d := by rw [← this]
          _ = (j - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm d (j - 1)]
      omega
    rw [hsub, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    -- Now `q * modM h k + (j * d + (j - 1) + 2) = u * stepS h k + 1`!
    have h1 : q * modM h k = q * (k + 1) * stepS h k := by
      dsimp [modM]; rw [Nat.mul_assoc]
    have h2 : j * stepS h k = j * d + j := by
      dsimp [stepS]; rw [Nat.mul_add, Nat.mul_one]
    rw [← hu_eq, Nat.add_mul, h1, h2]
    omega

/-- Key closed-form evaluation of `bSeq h k` on `u * d + r` with `2 ≤ r ≤ d - 1`:
    `bSeq h k (u * (h * (k + 1)) + r) = u * stepS h k + r + 2`! -/
theorem bSeq_mul_d_add {h k : Nat} (hh : 2 ≤ h) (u r : Nat)
    (hr2 : 2 ≤ r) (hrd : r < h * (k + 1)) :
    bSeq h k (u * (h * (k + 1)) + r) = u * stepS h k + r + 2 := by
  let d := h * (k + 1)
  have hd_pos : 0 < d := hkp1_pos hh
  have hP : perP h k = (k + 1) * d := perP_eq
  let q := u / (k + 1)
  let j := u % (k + 1)
  have hj_lt : j < k + 1 := Nat.mod_lt u (Nat.succ_pos k)
  have hu_eq : q * (k + 1) + j = u := by
    have := Nat.div_add_mod u (k + 1); rw [Nat.mul_comm] at this; exact this
  have hm_eq : u * d + r = perP h k * q + (j * d + r) := by
    rw [← hu_eq, Nat.add_mul, hP]
    have : q * (k + 1) * d = (k + 1) * d * q := by
      rw [Nat.mul_assoc, Nat.mul_comm q]
    omega
  have hjdr_lt : j * d + r < perP h k := by
    rw [hP]
    have h1 : (j + 1) * d ≤ (k + 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hP_pos := perP_pos (k := k) hh
  dsimp [bSeq]
  rw [hm_eq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hjdr_lt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hjdr_lt]
  dsimp [bRem]
  have hne : j * d + r ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hsub : j * d + r - 2 = d * j + (r - 2) := by rw [Nat.mul_comm d j]; omega
  rw [hsub, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h1 : q * modM h k = q * (k + 1) * stepS h k := by
    dsimp [modM]; rw [Nat.mul_assoc]
  have h2 : j * stepS h k = j * d + j := by
    dsimp [stepS]; rw [Nat.mul_add, Nat.mul_one]
  rw [← hu_eq, Nat.add_mul, h1, h2]
  omega

/-- **Main Solution Verification for Conjecture 6**:
    For every `h ≥ 2` and `k ≥ 2`, `(aSeq h k, bSeq h k)` is a solution of
    `a n = b (h * n) + b (k * h * n)` with `b 0 = 1`. -/
theorem conjecture6_isSolution {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    IsSolution h k 0 (aSeq h k) (bSeq h k) := by
  refine ⟨⟨aSeq_pos h k, bSeq_pos h k, aSeq_strict hh hk, bSeq_strict hh,
           ab_disjoint hh hk, ab_cover hh hk⟩, bSeq_zero h k, ?_⟩
  intro n
  rw [Nat.add_zero]
  let q := n / (k + 1)
  let j := n % (k + 1)
  have hj_lt : j < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
  have hn_eq : q * (k + 1) + j = n := by
    have := Nat.div_add_mod n (k + 1); rw [Nat.mul_comm] at this; exact this
  let d := h * (k + 1)
  dsimp [aSeq]
  by_cases hj0 : j = 0
  · -- `j = 0`: `h * n = q * d` and `k * h * n = (q * k) * d`!
    have hhn : h * n = q * d := by
      rw [← hn_eq, hj0, Nat.add_zero]; dsimp [d]
      rw [← Nat.mul_assoc, Nat.mul_comm h q, Nat.mul_assoc]
    have hkhn : k * h * n = (q * k) * d := by
      rw [Nat.mul_assoc, hhn]; rw [Nat.mul_comm k (q * d), Nat.mul_assoc, Nat.mul_comm d k, ← Nat.mul_assoc]
    rw [hhn, hkhn, bSeq_mul_d hh q, bSeq_mul_d hh (q * k)]
    have hj_res : resA h k (n % (k + 1)) = 2 := by
      change resA h k j = 2; rw [hj0]; rfl
    rw [hj_res]
    have hM : q * modM h k = q * stepS h k + q * k * stepS h k := by
      dsimp [modM]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm]
    change q * modM h k + 2 = q * stepS h k + 1 + (q * k * stepS h k + 1)
    omega
  · -- `1 ≤ j ≤ k`:
    -- `h * n = q * d + h * j` with `2 ≤ h * j < d`,
    -- `k * h * n = (q * k + j - 1) * d + (d - h * j)` with `2 ≤ d - h * j < d`!
    have hhj_ge2 : 2 ≤ h * j := by
      have : 2 * 1 ≤ h * j := Nat.mul_le_mul hh (by omega); omega
    have hhj_lt_d : h * j < d := by
      dsimp [d]; exact Nat.mul_lt_mul_of_pos_left hj_lt (by omega)
    have hdhj_ge2 : 2 ≤ d - h * j := by
      have : h * (j + 1) ≤ d := Nat.mul_le_mul_left h (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hdhj_lt_d : d - h * j < d := by omega
    have hhn : h * n = q * d + h * j := by
      rw [← hn_eq, Nat.mul_add]; dsimp [d]
      have : h * (q * (k + 1)) = q * (h * (k + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm h q, Nat.mul_assoc]
      omega
    have hkhn : k * h * n = (q * k + j - 1) * d + (d - h * j) := by
      rw [Nat.mul_assoc, hhn, Nat.mul_add]
      have h1 : k * (q * d) = (q * k) * d := by
        rw [← Nat.mul_assoc, Nat.mul_comm k q]
      have h2 : k * (h * j) + h * j = j * d := by
        dsimp [d]
        calc k * (h * j) + h * j = (k + 1) * (h * j) := by rw [Nat.add_mul, Nat.one_mul]
          _ = j * (h * (k + 1)) := by
            rw [Nat.mul_comm h j, ← Nat.mul_assoc, Nat.mul_comm (k + 1) j, Nat.mul_assoc, Nat.mul_comm (k + 1) h]
      have h3 : (q * k + j - 1) * d + d = (q * k + j) * d := by
        have : (q * k + j - 1) + 1 = q * k + j := by omega
        calc (q * k + j - 1) * d + d = (q * k + j - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
          _ = (q * k + j) * d := by rw [this]
      have h4 : (q * k + j) * d = q * k * d + j * d := Nat.add_mul _ _ _
      omega
    rw [hhn, hkhn, bSeq_mul_d_add hh q (h * j) hhj_ge2 hhj_lt_d,
        bSeq_mul_d_add hh (q * k + j - 1) (d - h * j) hdhj_ge2 hdhj_lt_d]
    have hj_res : resA h k (n % (k + 1)) = j * stepS h k + 3 := by
      change resA h k j = j * stepS h k + 3
      dsimp [resA]; simp only [hj0, ↓reduceIte]
    rw [hj_res]
    have hS_eq : stepS h k = d + 1 := rfl
    have hstep : (q * k + j - 1) * stepS h k + stepS h k = (q * k + j) * stepS h k := by
      have : (q * k + j - 1) + 1 = q * k + j := by omega
      calc (q * k + j - 1) * stepS h k + stepS h k
          = (q * k + j - 1 + 1) * stepS h k := by rw [Nat.add_mul, Nat.one_mul]
        _ = (q * k + j) * stepS h k := by rw [this]
    have hM : q * modM h k + j * stepS h k = q * stepS h k + (q * k + j) * stepS h k := by
      dsimp [modM]
      have h1 : q * ((k + 1) * stepS h k) = q * stepS h k + q * k * stepS h k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm]
      rw [h1, Nat.add_mul]
      omega
    change q * modM h k + (j * stepS h k + 3) =
      q * stepS h k + h * j + 2 + ((q * k + j - 1) * stepS h k + (d - h * j) + 2)
    omega

/-! ### Consequences for ANY solution `(a, b)` of `a n = b (h * n) + b (k * h * n)` -/

theorem aSeq_period (h k n : Nat) :
    aSeq h k (n + (k + 1)) = aSeq h k n + modM h k := by
  dsimp [aSeq]
  have hpos : 0 < k + 1 := Nat.succ_pos k
  rw [Nat.add_div_right _ hpos, Nat.add_mod_right, Nat.add_mul, Nat.one_mul]
  omega

theorem bSeq_period {h k : Nat} (hh : 2 ≤ h) (m : Nat) :
    bSeq h k (m + perP h k) = bSeq h k m + modM h k := by
  dsimp [bSeq]
  have hP := perP_pos (k := k) hh
  rw [Nat.add_div_right _ hP, Nat.add_mod_right, Nat.add_mul, Nat.one_mul]
  omega

/-- **Affirmative part of Conjecture 6 (Initial Terms, Periodicity, Recurrence, and Corrected Modulus)**:
    For ANY `h ≥ 2`, `k ≥ 2` and ANY solution `(a, b)` of `IsSolution h k 0 a b`:
    1. `a 0 = 2`, and `a j = j * h * (k + 1) + j + 3` for all `1 ≤ j ≤ k`.
    2. `a (n + (k + 1)) = a n + modM h k` for all `n`.
    3. `a n = a (n - 1) + a (n - (k + 1)) - a (n - (k + 2))` for all `n ≥ k + 2`.
    4. `a` consists precisely of all positive integers `x ≥ 1` with `x % modM h k ∈ {a 0, ..., a k}`.
    5. `b (m + perP h k) = b m + modM h k` for all `m`, and
       `b m = b (m - 1) + b (m - perP h k) - b (m - perP h k - 1)` for all `m ≥ perP h k + 1`. -/
theorem conjecture6_exact_characterization {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {a b : Nat → Nat} (hs : IsSolution h k 0 a b) :
    (a 0 = 2) ∧
    (∀ j, 1 ≤ j → j ≤ k → a j = j * h * (k + 1) + j + 3) ∧
    (∀ n, a (n + (k + 1)) = a n + modM h k) ∧
    (∀ n, k + 2 ≤ n → a n = a (n - 1) + a (n - (k + 1)) - a (n - (k + 2))) ∧
    (∀ x, 1 ≤ x → ((∃ n, a n = x) ↔ ∃ j, j ≤ k ∧ x % modM h k = a j)) ∧
    (∀ m, b (m + perP h k) = b m + modM h k) ∧
    (∀ m, perP h k + 1 ≤ m → b m = b (m - 1) + b (m - perP h k) - b (m - perP h k - 1)) := by
  have ⟨ha_eq, hb_eq⟩ := solution_unique hs (conjecture6_isSolution hh hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha_eq 0]; dsimp [aSeq, resA]; simp
  · intro j hj1 hjk
    rw [ha_eq j]; dsimp [aSeq]
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    dsimp [resA, stepS]
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  · intro n; rw [ha_eq, ha_eq]; exact aSeq_period h k n
  · intro n hn
    have h1 := aSeq_period h k (n - (k + 1))
    have h2 := aSeq_period h k (n - (k + 2))
    have he1 : n - (k + 1) + (k + 1) = n := by omega
    have he2 : n - (k + 2) + (k + 1) = n - 1 := by omega
    rw [he1] at h1; rw [he2] at h2
    rw [ha_eq n, ha_eq (n - 1), ha_eq (n - (k + 1)), ha_eq (n - (k + 2))]
    omega
  · intro x hx
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % (k + 1), Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos k)), ?_⟩
      rw [ha_eq n, ha_eq (n % (k + 1))]
      dsimp [aSeq]
      have hlt := resA_lt_modM hh hk (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos k)))
      have h1 : (n % (k + 1)) / (k + 1) = 0 := Nat.div_eq_of_lt (Nat.mod_lt n (Nat.succ_pos k))
      have h2 : (n % (k + 1)) % (k + 1) = n % (k + 1) := Nat.mod_eq_of_lt (Nat.mod_lt n (Nat.succ_pos k))
      rw [h1, Nat.zero_mul, Nat.zero_add, h2, Nat.mul_comm (n / (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · rintro ⟨j, hjk, hmod⟩
      have hM_pos : 0 < modM h k := by rw [modM_eq_perP_add]; omega
      have haj : a j = resA h k j := by
        rw [ha_eq j]; dsimp [aSeq]
        rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨(x / modM h k) * (k + 1) + j, ?_⟩
      rw [ha_eq]; dsimp [aSeq]
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have hjdiv : j / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hjmod : j % (k + 1) = j := Nat.mod_eq_of_lt (by omega)
      rw [Nat.mul_comm (x / modM h k), Nat.mul_add_div hpos, hjdiv, Nat.add_zero,
          Nat.mul_add_mod, hjmod, ← haj, ← hmod]
      have := Nat.div_add_mod x (modM h k)
      rw [Nat.mul_comm] at this
      exact this
  · intro m; rw [hb_eq, hb_eq]; exact bSeq_period hh m
  · intro m hm
    have h1 := bSeq_period (k := k) hh (m - perP h k)
    have h2 := bSeq_period (k := k) hh (m - perP h k - 1)
    have he1 : m - perP h k + perP h k = m := by omega
    have he2 : m - perP h k - 1 + perP h k = m - 1 := by omega
    rw [he1] at h1; rw [he2] at h2
    rw [hb_eq m, hb_eq (m - 1), hb_eq (m - perP h k), hb_eq (m - perP h k - 1)]
    omega

/-- **Refutation of the printed modulus `M_conj = (k + 1) * (2 * k + h + 1)` in Conjecture 6 for ALL `h ≥ 3, k ≥ 2`**:
    The sequence `a` is NOT the set of positive integers congruent modulo `M_conj` to `{a 0, ..., a k}`.
    Specifically, either `x₁ = a 0 + M_conj ∉ range a`, or (when `(h - 2) * k = h`, i.e. `(3,3)` or `(4,2)`,
    where `x₁ = a k`) `x₂ = a 0 + 2 * M_conj ∉ range a` (since `x₂ % M = a (k - 1) + 1`). -/
theorem conjecture6_printed_modulus_false {h k : Nat} (hh : 3 ≤ h) (hk : 2 ≤ k)
    {a b : Nat → Nat} (hs : IsSolution h k 0 a b) :
    let M_conj := (k + 1) * (2 * k + h + 1)
    ¬ (∀ x, 1 ≤ x → ((∃ n, a n = x) ↔ ∃ j, j ≤ k ∧ x % M_conj = a j % M_conj)) := by
  intro M_conj hfalse
  have hchar := conjecture6_exact_characterization (by omega) hk hs
  have ha0 : a 0 = 2 := hchar.1
  have hM_pos : 0 < modM h k := by rw [modM_eq_perP_add]; omega
  have hlt_S : 2 * k + h + 1 + 2 ≤ stepS h k := by
    dsimp [stepS]
    have : 1 * 2 ≤ (h - 2) * k := Nat.mul_le_mul (by omega) hk
    have hmul : h * (k + 1) = (h - 2) * k + 2 * k + h := by
      rw [Nat.mul_add, Nat.mul_one]
      have : (h - 2) * k + 2 * k = h * k := by rw [← Nat.add_mul]; congr 1; omega
      omega
    omega
  have hx1_lt_M : a 0 + M_conj < modM h k := by
    rw [ha0]; dsimp [M_conj, modM]
    have h1 : (k + 1) * (2 * k + h + 1 + 2) ≤ (k + 1) * stepS h k := Nat.mul_le_mul_left _ hlt_S
    rw [Nat.mul_add] at h1
    omega
  -- By `hfalse`, `x₁ = a 0 + M_conj` must lie in `range a`!
  have hx1_mem : ∃ n, a n = a 0 + M_conj :=
    (hfalse (a 0 + M_conj) (by omega)).2 ⟨0, Nat.zero_le k, by rw [Nat.add_mod_right]⟩
  rcases (hchar.2.2.2.2.1 (a 0 + M_conj) (by omega)).1 hx1_mem with ⟨j, hjk, hmod1⟩
  rw [Nat.mod_eq_of_lt hx1_lt_M, ha0] at hmod1
  by_cases hj0 : j = 0
  · subst hj0; rw [ha0] at hmod1
    have : 0 < M_conj := Nat.mul_pos (Nat.succ_pos k) (by omega)
    omega
  · have haj := hchar.2.1 j (by omega) hjk
    rw [haj] at hmod1
    by_cases hjk_eq : j = k
    · -- `a 0 + M_conj = a k`, i.e. `M_conj = a k - 2`!
      -- Now test `x₂ = a 0 + 2 * M_conj = 2 * a k - 2`!
      rw [hjk_eq] at hmod1
      have hM_conj_eq : M_conj = k * stepS h k + 1 := by
        dsimp [stepS] at *; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
        omega
      have hx2_mem : ∃ n, a n = a 0 + 2 * M_conj :=
        (hfalse (a 0 + 2 * M_conj) (by omega)).2 ⟨0, Nat.zero_le k, by
          rw [Nat.mul_comm 2, Nat.add_mul_mod_self_left]⟩
      rcases (hchar.2.2.2.2.1 (a 0 + 2 * M_conj) (by omega)).1 hx2_mem with ⟨j2, hj2k, hmod2⟩
      -- Compute `(a 0 + 2 * M_conj) % modM h k`!
      -- `a 0 + 2 * M_conj = 2 + 2 * (k * S + 1) = 2 * k * S + 4 = (k + 1) * S + ((k - 1) * S + 4)`!
      -- Since `k ≥ 2`, `1 ≤ k - 1 < k`, so `(k - 1) * S + 4 < k * S + 3 < (k + 1) * S = modM h k`!
      have hS := stepS_ge_seven (by omega) hk
      have hr2_lt : (k - 1) * stepS h k + 4 < modM h k := by
        dsimp [modM]
        have h1 : (k - 1) * stepS h k + stepS h k + stepS h k = (k + 1) * stepS h k := by
          have : (k - 1) + 1 + 1 = k + 1 := by omega
          calc (k - 1) * stepS h k + stepS h k + stepS h k
              = ((k - 1) + 1 + 1) * stepS h k := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            _ = (k + 1) * stepS h k := by rw [this]
        omega
      have hx2_eq : a 0 + 2 * M_conj = modM h k + ((k - 1) * stepS h k + 4) := by
        rw [ha0, hM_conj_eq]; dsimp [modM]
        have h1 : (k + 1) * stepS h k + (k - 1) * stepS h k = 2 * k * stepS h k := by
          have : (k + 1) + (k - 1) = 2 * k := by omega
          rw [← Nat.add_mul, this]
        have h2 : 2 * (k * stepS h k) = 2 * k * stepS h k := (Nat.mul_assoc 2 k _).symm
        omega
      rw [hx2_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hr2_lt] at hmod2
      -- Now `(k - 1) * stepS h k + 4 = a j2`, impossible!
      -- Since `a 0 = 2 < (k - 1) * S + 4`, `j2 ≥ 1`, so `a j2 = j2 * S + 3`, giving
      -- `(k - 1) * S + 4 = j2 * S + 3 ⇔ (k - 1) * S + 1 = j2 * S`, impossible mod `S` since `S ≥ 7`!
      by_cases hj20 : j2 = 0
      · subst hj20; rw [ha0] at hmod2; omega
      · have haj2 := hchar.2.1 j2 (by omega) hj2k
        have haj2' : a j2 = j2 * stepS h k + 3 := by
          rw [haj2]; dsimp [stepS]; congr 1; symm; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
        rw [haj2'] at hmod2
        rcases Nat.lt_trichotomy (k - 1) j2 with hlt | heq | hgt
        · have : ((k - 1) + 1) * stepS h k ≤ j2 * stepS h k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · rw [heq] at hmod2; omega
        · have : (j2 + 1) * stepS h k ≤ (k - 1) * stepS h k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
    · -- `1 ≤ j < k`: reduce `2 + (k + 1) * (2 * k + h + 1) = j * h * (k + 1) + j + 3` modulo `k + 1`!
      have hmod_k1 := congrArg (fun z => z % (k + 1)) hmod1
      have hlhs : (2 + M_conj) % (k + 1) = 2 % (k + 1) := by
        dsimp [M_conj]; rw [Nat.add_comm, Nat.mul_add_mod]
      have hrhs : (j * h * (k + 1) + j + 3) % (k + 1) = (j + 3) % (k + 1) := by
        have : j * h * (k + 1) + j + 3 = (k + 1) * (j * h) + (j + 3) := by
          rw [Nat.mul_comm (k + 1)]; omega
        rw [this, Nat.mul_add_mod]
      rw [hlhs, hrhs] at hmod_k1
      have h2 : 2 % (k + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      have h3 : (j + 3) % (k + 1) ≠ 2 := by
        by_cases h1 : j + 3 < k + 1
        · rw [Nat.mod_eq_of_lt h1]; omega
        · have h2' : j + 3 - (k + 1) < k + 1 := by omega
          have h3' : j + 3 = (k + 1) * 1 + (j + 3 - (k + 1)) := by omega
          rw [h3', Nat.mul_add_mod, Nat.mod_eq_of_lt h2']; omega
      omega

/-- **Refutation of the printed lag `m_conj = (k + 2) * h * k + h - 5` in Conjecture 6 for ALL `h ≥ 2, k ≥ 2`**:
    At `m = perP h k + 1`, we have `b m - b (m - 1) = 2`, whereas `b (m - m_conj) - b (m - m_conj - 1) = b 6 - b 5 = 1`,
    so `b m ≠ b (m - 1) + b (m - m_conj) - b (m - m_conj - 1)`. -/
theorem conjecture6_printed_lag_false {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {a b : Nat → Nat} (hs : IsSolution h k 0 a b) :
    let m_conj := (k + 2) * h * k + h - 5
    let m := perP h k + 1
    b m ≠ b (m - 1) + b (m - m_conj) - b (m - m_conj - 1) := by
  have ⟨_, hb_eq⟩ := solution_unique hs (conjecture6_isSolution hh hk)
  intro m_conj m
  have hP_eq_conj : perP h k = (k + 2) * h * k + h := by
    dsimp [perP]
    have : (k + 1) * (k + 1) = (k + 2) * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_mul]
      omega
    rw [Nat.mul_assoc, this, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h (k + 2)]
  have hP_ge18 : 18 ≤ perP h k := by
    dsimp [perP]
    have : 2 * 3 * 3 ≤ h * (k + 1) * (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hh (by omega)) (by omega)
    omega
  have hm_conj_eq : m_conj = perP h k - 5 := by
    dsimp [m_conj]; omega
  have hdiff6 : m - m_conj = 6 := by dsimp [m]; omega
  have hdiff5 : m - m_conj - 1 = 5 := by dsimp [m]; omega
  have hm1 : m - 1 = perP h k := Nat.add_sub_cancel (perP h k) 1
  rw [hdiff5, hdiff6, hm1]
  have hbm : b m = modM h k + 3 := by
    rw [hb_eq m]; dsimp [m]
    have := bSeq_period (k := k) hh 1
    rw [Nat.add_comm 1] at this
    rw [this]
    dsimp [bSeq, bRem]
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  have hbm1 : b (perP h k) = modM h k + 1 := by
    rw [hb_eq (perP h k)]
    have := bSeq_period (k := k) hh 0
    rw [Nat.zero_add] at this
    rw [this, bSeq_zero]; omega
  have hb6 : b 6 = 8 := by
    rw [hb_eq 6]; dsimp [bSeq, bRem]
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hd : 6 ≤ h * (k + 1) := by
      have : 2 * 3 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega); omega
    have hne : (6 : Nat) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [Nat.div_eq_of_lt (by omega)]
  have hb5 : b 5 = 7 := by
    rw [hb_eq 5]; dsimp [bSeq, bRem]
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hd : 6 ≤ h * (k + 1) := by
      have : 2 * 3 ≤ h * (k + 1) := Nat.mul_le_mul hh (by omega); omega
    have hne : (5 : Nat) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [Nat.div_eq_of_lt (by omega)]
  rw [hbm, hbm1, hb6, hb5]
  omega

end ComplementaryEq

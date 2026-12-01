import AlanaziPart1.Basic
import AlanaziPart1.Transfer
import AlanaziPart1.Euler
import AlanaziPart1.BaseDP
import AlanaziPart1.BaseSmall

namespace AlanaziPart1

/-!
# Main Theorems: Remark 10.4 and Conjecture 10.3 (Part 1) of Alanazi–Kalita–Mahanta–Saikia

This file completes the 100% elementary, zero-asymptotic proof of:
1. `p2_ge_quad`: `∀ k ≥ 160, 364130 * (k + 1) * (k + 1) ≤ partGe2Count k`.
2. `p2_ratio_bound`: `∀ m ≥ 94, 8 * partGe2Count m ≤ 9 * partGe2Count (m - 1)`.
3. `p_gt_four_sum_p2_ge_114`: `∀ m ≥ 114, 4 * ∑_{t=1}^m 1_{2t(t-1) ≤ m} p_{>=2}(m - 2t(t-1)) < p(m)`.
4. **`remark_10_4_stronger`**: `∀ m ≥ 1, 4 * qOdEuCount (2 * m) < partCount m`.
5. **`conjecture_10_3_part1`**: `∀ m ≥ 1, 5 * qOdEuCount (2 * m) < qEuOdCount (2 * m)`.
-/

/-! ### Section 1: Monotonicity Iterated & Basic `p_{>=2}` Values -/

theorem p2_mono_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    partGe2Count a ≤ partGe2Count b := by
  induction b with
  | zero => omega
  | succ b' ih =>
    by_cases h : a ≤ b'
    · exact Nat.le_trans (ih h) (p2_mono b' (by omega))
    · have heq : a = b' + 1 := by omega
      rw [heq]
      exact Nat.le_refl _

theorem p2_val_0 : partGe2Count 0 = 1 := by
  rw [← p2Tree_eq 0 (by omega)]; rfl

theorem p2_val_1 : partGe2Count 1 = 0 := by
  rw [← p2Tree_eq 1 (by omega)]; rfl

theorem p2_val_2 : partGe2Count 2 = 1 := by
  rw [← p2Tree_eq 2 (by omega)]; rfl

theorem p2_val_3 : partGe2Count 3 = 1 := by
  rw [← p2Tree_eq 3 (by omega)]; rfl

/-! ### Section 2: Quadratic Lower Bound `p_{>=2}(k) ≥ 364130 * (k + 1)^2` for `k ≥ 160` -/

theorem sum1To_id (n : Nat) : 2 * sum1To n (fun d => d) = n * (n + 1) := by
  induction n with
  | zero => simp [sum1To]
  | succ k ih =>
    have hstep : sum1To (k + 1) (fun d => d) = sum1To k (fun d => d) + (k + 1) := rfl
    rw [hstep, Nat.mul_add, ih]
    rw [Nat.mul_succ (k + 1), Nat.succ_mul k, Nat.mul_succ k]; omega

theorem sum1To_split {n m : Nat} (hmn : m ≤ n) (f : Nat → Nat) :
    sum1To m f ≤ sum1To n f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]; exact Nat.le_refl 0
  | succ n' ih =>
    by_cases h : m ≤ n'
    · have := ih h; simp only [sum1To]; omega
    · have : m = n' + 1 := by omega
      rw [this]; exact Nat.le_refl _

theorem p2_ge_quad : ∀ k, 160 ≤ k → 364130 * (k + 1) * (k + 1) ≤ partGe2Count k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk160
    by_cases hk319 : k ≤ 319
    · exact p2_quad_base k hk160 hk319
    · -- Strong induction step for k ≥ 320
      let L := k / 2
      have hL160 : 160 ≤ L := by omega
      have hLk : L ≤ k := by omega
      have heuler := p2_euler_recurrence k
      have htrunc : sum1To L (fun d => sigGe2 d * partGe2Count (k - d)) ≤ k * partGe2Count k := by
        rw [heuler]; exact sum1To_split hLk _
      -- For d ∈ [2, L], sigGe2 d ≥ d and p2(k - d) ≥ 364130 * (L + 1)^2
      let C := 364130 * (L + 1) * (L + 1)
      have hterm : sum1To L (fun d => (if 2 ≤ d then d else 0) * C) ≤
          sum1To L (fun d => sigGe2 d * partGe2Count (k - d)) := by
        apply sum1To_le_sum1To
        intro d hd1 hdL
        by_cases hd2 : 2 ≤ d
        · simp only [hd2, ↓reduceIte]
          have hsig : d ≤ sigGe2 d := sigGe2_ge_self d hd2
          have hkd_ge : 160 ≤ k - d := by omega
          have hkd_lt : k - d < k := by omega
          have hih := ih (k - d) hkd_lt hkd_ge
          have hL_le : L + 1 ≤ k - d + 1 := by omega
          have hC_le : C ≤ partGe2Count (k - d) := by
            have hsq : (L + 1) * (L + 1) ≤ (k - d + 1) * (k - d + 1) :=
              Nat.mul_le_mul hL_le hL_le
            have hmul : 364130 * ((L + 1) * (L + 1)) ≤ 364130 * ((k - d + 1) * (k - d + 1)) :=
              Nat.mul_le_mul_left 364130 hsq
            simp only [C, Nat.mul_assoc] at hmul ⊢
            exact Nat.le_trans hmul (by simpa [Nat.mul_assoc] using hih)
          exact Nat.mul_le_mul hsig hC_le
        · simp only [hd2, ↓reduceIte, Nat.zero_mul]; exact Nat.zero_le _
      have hsum_d : 2 * sum1To L (fun d => if 2 ≤ d then d else 0) + 2 = L * (L + 1) := by
        have h1 : sum1To L (fun d => d) = 1 + sum1To L (fun d => if 2 ≤ d then d else 0) := by
          have : ∀ n, 1 ≤ n → sum1To n (fun d => d) = 1 + sum1To n (fun d => if 2 ≤ d then d else 0) := by
            intro n hn; induction n with
            | zero => omega
            | succ n' ihn =>
              cases n' with
              | zero => simp [sum1To]
              | succ n'' =>
                have ih' := ihn (Nat.succ_pos n'')
                simp only [sum1To] at ih' ⊢
                have h2 : 2 ≤ n'' + 2 := by omega
                simp only [h2, ↓reduceIte]; omega
          exact this L (by omega)
        have h2 := sum1To_id L
        omega
      have hfactor : sum1To L (fun d => (if 2 ≤ d then d else 0) * C) =
          sum1To L (fun d => if 2 ≤ d then d else 0) * C := by
        have : ∀ n, sum1To n (fun d => (if 2 ≤ d then d else 0) * C) =
            sum1To n (fun d => if 2 ≤ d then d else 0) * C := by
          intro n; induction n with
          | zero => simp [sum1To]
          | succ n' ihn => simp only [sum1To, ihn, Nat.add_mul]
        exact this L
      have hlow : sum1To L (fun d => if 2 ≤ d then d else 0) * C ≤ k * partGe2Count k := by
        rw [← hfactor]; exact Nat.le_trans hterm htrunc
      -- Show: k * (364130 * (k + 1) * (k + 1)) ≤ sum1To L (fun d => if 2 ≤ d then d else 0) * C
      -- Since 2 * S = L*(L+1) - 2 ≥ 8 * (2*L + 2) for L ≥ 160, S ≥ 4 * (2*L + 2) ≥ 4 * k,
      -- and 4 * (L + 1)^2 = (2*L + 2)^2 ≥ (k + 1)^2!
      have hS_ge : 4 * k ≤ sum1To L (fun d => if 2 ≤ d then d else 0) := by
        have hL2 : 160 * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right (L + 1) hL160
        omega
      have h4L : (k + 1) * (k + 1) ≤ 4 * ((L + 1) * (L + 1)) := by
        have h1 : k + 1 ≤ 2 * (L + 1) := by omega
        have h2 : (k + 1) * (k + 1) ≤ (2 * (L + 1)) * (2 * (L + 1)) := Nat.mul_le_mul h1 h1
        have h3 : (2 * (L + 1)) * (2 * (L + 1)) = 4 * ((L + 1) * (L + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (L + 1) 2 (L + 1), ← Nat.mul_assoc]
        omega
      have hprod : k * (364130 * (k + 1) * (k + 1)) ≤
          sum1To L (fun d => if 2 ≤ d then d else 0) * C := by
        have h1 : (4 * k) * C ≤ sum1To L (fun d => if 2 ≤ d then d else 0) * C :=
          Nat.mul_le_mul_right C hS_ge
        have h2 : k * (364130 * ((k + 1) * (k + 1))) ≤ k * (364130 * (4 * ((L + 1) * (L + 1)))) :=
          Nat.mul_le_mul_left k (Nat.mul_le_mul_left 364130 h4L)
        have h3 : k * (364130 * (4 * ((L + 1) * (L + 1)))) = (4 * k) * C := by
          simp only [C]
          rw [Nat.mul_left_comm 364130 4 ((L + 1) * (L + 1)),
              Nat.mul_left_comm k 4 (364130 * ((L + 1) * (L + 1))),
              ← Nat.mul_assoc 4 k, Nat.mul_assoc 364130 (L + 1) (L + 1)]
        have h4 : k * (364130 * (k + 1) * (k + 1)) = k * (364130 * ((k + 1) * (k + 1))) := by
          rw [Nat.mul_assoc 364130 (k + 1) (k + 1)]
        rw [← h4, h3] at h2
        exact Nat.le_trans h2 h1
      have hfin : k * (364130 * (k + 1) * (k + 1)) ≤ k * partGe2Count k :=
        Nat.le_trans hprod hlow
      exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-! ### Section 3: Ratio Bound `8 * p_{>=2}(m) ≤ 9 * p_{>=2}(m - 1)` for `m ≥ 94` -/

theorem p2_ratio_bound : ∀ m, 94 ≤ m → 8 * partGe2Count m ≤ 9 * partGe2Count (m - 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm94
    by_cases hm160 : m ≤ 160
    · exact p2_ratio_base m hm94 hm160
    · -- Strong induction step for m ≥ 161
      have hm1 : 1 ≤ m := by omega
      have heul_m := p2_euler_recurrence m
      have heul_m1 := p2_euler_recurrence (m - 1)
      -- Split m * (8 * p2 m) = 8 * sigGe2 m + ∑_{d=1}^{m-1} sigGe2 d * (8 * p2 (m - d))
      have hlhs : m * (8 * partGe2Count m) =
          8 * sigGe2 m + sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d))) := by
        have h1 : m * (8 * partGe2Count m) = 8 * (m * partGe2Count m) := by
          rw [Nat.mul_left_comm]
        rw [h1, heul_m, sum1To_mul_left]
        cases m with
        | zero => omega
        | succ m' =>
          simp only [sum1To, Nat.add_sub_cancel, Nat.sub_self, p2_val_0, Nat.mul_one]
          have hcongr : sum1To m' (fun d => 8 * (sigGe2 d * partGe2Count (m' + 1 - d))) =
              sum1To m' (fun d => sigGe2 d * (8 * partGe2Count (m' + 1 - d))) := by
            apply sum1To_congr; intro d _ _; rw [Nat.mul_left_comm]
          rw [hcongr]; omega
      -- Express m * (9 * p2 (m - 1)) = 9 * p2 (m - 1) + ∑_{d=1}^{m-1} sigGe2 d * (9 * p2 (m - 1 - d))
      have hrhs : m * (9 * partGe2Count (m - 1)) =
          9 * partGe2Count (m - 1) + sum1To (m - 1) (fun d => sigGe2 d * (9 * partGe2Count (m - 1 - d))) := by
        have h1 : m * (9 * partGe2Count (m - 1)) = 9 * partGe2Count (m - 1) + 9 * ((m - 1) * partGe2Count (m - 1)) := by
          cases m with
          | zero => omega
          | succ m' =>
            rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_left_comm m' 9]; omega
        rw [h1, heul_m1, sum1To_mul_left]
        congr 1
        apply sum1To_congr; intro d _ _; rw [Nat.mul_left_comm]
      -- Bound each term d ∈ [1, m-1]:
      -- sigGe2 d * (8 * p2 (m - d)) ≤ sigGe2 d * (9 * p2 (m - 1 - d)) + sigGe2 d * (8 * p2 (m - d) - 9 * p2 (m - 1 - d))
      have hterm_le : sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d))) ≤
          sum1To (m - 1) (fun d => sigGe2 d * (9 * partGe2Count (m - 1 - d))) +
          sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d))) := by
        rw [← sum1To_add]
        apply sum1To_le_sum1To
        intro d _ _
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (sigGe2 d) (by omega)
      -- Bound the positive-excess sum by m^2 * ∑_{k=1}^{93} (8 * p2 k - 9 * p2 (k - 1))
      have hexcess : sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d))) ≤
          m * m * sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1)) := by
        -- First bound sigGe2 d ≤ m * m, and note terms with m - d ≥ 94 vanish by IH!
        have h1 : sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d))) ≤
            sum1To (m - 1) (fun d => m * m * (if m - d ≤ 93 then 8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d) else 0)) := by
          apply sum1To_le_sum1To
          intro d hd1 hdm
          by_cases h93 : m - d ≤ 93
          · simp only [h93, ↓reduceIte]
            have hsig : sigGe2 d ≤ m * m :=
              Nat.le_trans (sigGe2_le_sq d) (Nat.mul_le_mul (by omega) (by omega))
            exact Nat.mul_le_mul_right _ hsig
          · simp only [h93, ↓reduceIte, Nat.mul_zero]
            have hih := ih (m - d) (by omega) (by omega)
            have heq_sub : m - d - 1 = m - 1 - d := by omega
            rw [heq_sub] at hih
            have hzero : 8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d) = 0 := by omega
            rw [hzero, Nat.mul_zero]
            exact Nat.le_refl 0
        rw [← sum1To_mul_left] at h1
        -- Reindex k = m - d: ∑_{d=1}^{m-1} (if m - d ≤ 93 then f (m - d) else 0) = ∑_{k=1}^{93} f k
        have hreindex : ∀ (f : Nat → Nat),
            sum1To (m - 1) (fun d => if m - d ≤ 93 then f (m - d) else 0) = sum1To 93 f := by
          intro f
          -- First reverse the sum: ∑_{d=1}^{m-1} g (m - d) = ∑_{k=1}^{m-1} g k
          have hrev : ∀ n (g : Nat → Nat), sum1To n (fun d => g (n + 1 - d)) = sum1To n g := by
            intro n g
            induction n with
            | zero => rfl
            | succ n' ihn =>
              -- Pull out d = 1 from LHS: sum1To (n'+1) h = h 1 + sum1To n' (fun d => h (d + 1))
              have hpull : ∀ r (h : Nat → Nat), sum1To (r + 1) h = h 1 + sum1To r (fun d => h (d + 1)) := by
                intro r h; induction r with
                | zero => simp [sum1To]
                | succ r' ihr =>
                  have : sum1To (r' + 2) h = sum1To (r' + 1) h + h (r' + 2) := rfl
                  rw [this, ihr]
                  have : sum1To (r' + 1) (fun d => h (d + 1)) = sum1To r' (fun d => h (d + 1)) + h (r' + 2) := rfl
                  omega
              rw [hpull n' (fun d => g (n' + 2 - d))]
              have h1' : n' + 2 - 1 = n' + 1 := by omega
              have h2' : sum1To n' (fun d => g (n' + 2 - (d + 1))) = sum1To n' (fun d => g (n' + 1 - d)) := by
                apply sum1To_congr; intro d _ _; congr 1; omega
              rw [h1', h2', ihn]
              simp only [sum1To]; omega
          have hm_eq : (m - 1) + 1 = m := by omega
          have hr := hrev (m - 1) (fun k => if k ≤ 93 then f k else 0)
          simp only [hm_eq] at hr
          rw [hr]
          -- Truncate sum1To (m - 1) (if k ≤ 93 then f k else 0) to sum1To 93 f
          have htrunc93 : ∀ n, 93 ≤ n → sum1To n (fun k => if k ≤ 93 then f k else 0) = sum1To 93 f := by
            intro n hn
            induction n with
            | zero => omega
            | succ n' ihn =>
              by_cases h93' : 93 ≤ n'
              · have hstep : sum1To (n' + 1) (fun k => if k ≤ 93 then f k else 0) =
                    sum1To n' (fun k => if k ≤ 93 then f k else 0) + (if n' + 1 ≤ 93 then f (n' + 1) else 0) := rfl
                rw [hstep, ihn h93']
                have hgt : ¬ (n' + 1 ≤ 93) := by omega
                simp only [hgt, ↓reduceIte, Nat.add_zero]
              · have heq93 : n' + 1 = 93 := by omega
                rw [heq93]
                apply sum1To_congr; intro k _ hk; simp [hk]
          exact htrunc93 (m - 1) (by omega)
        have hf := hreindex (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1))
        have hf_eq : sum1To (m - 1) (fun d => if m - d ≤ 93 then 8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d) else 0) =
            sum1To (m - 1) (fun d => if m - d ≤ 93 then 8 * partGe2Count (m - d) - 9 * partGe2Count (m - d - 1) else 0) := by
          apply sum1To_congr; intro d _ _; split
          · have : m - 1 - d = m - d - 1 := by omega
            rw [this]
          · rfl
        rw [hf_eq, hf] at h1
        exact h1
      -- Combine: 8 * sigGe2 m + excess ≤ 3277169 * m * m ≤ 9 * p2 (m - 1)
      have hsig_m : 8 * sigGe2 m ≤ 8 * (m * m) := Nat.mul_le_mul_left 8 (sigGe2_le_sq m)
      have hdconst := dconst_base_le
      have htot_excess : 8 * sigGe2 m +
          sum1To (m - 1) (fun d => sigGe2 d * (8 * partGe2Count (m - d) - 9 * partGe2Count (m - 1 - d))) ≤
          3277169 * (m * m) := by
        have h1 : 8 * (m * m) + m * m * sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1)) =
            (8 + sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1))) * (m * m) := by
          rw [Nat.add_mul, Nat.mul_comm (m * m)]
        have h2 : (8 + sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1))) * (m * m) ≤
            3277169 * (m * m) := Nat.mul_le_mul_right (m * m) hdconst
        omega
      have hquad := p2_ge_quad (m - 1) (by omega)
      have hm_sub : m - 1 + 1 = m := by omega
      rw [hm_sub] at hquad
      have h9p2 : 3277169 * (m * m) ≤ 9 * partGe2Count (m - 1) := by
        have h1 : 9 * (364130 * m * m) ≤ 9 * partGe2Count (m - 1) := Nat.mul_le_mul_left 9 hquad
        have h2 : 9 * (364130 * m * m) = 3277170 * (m * m) := by
          rw [Nat.mul_assoc 364130 m m, ← Nat.mul_assoc 9 364130 (m * m)]
        have h3 : 3277169 * (m * m) ≤ 3277170 * (m * m) := Nat.mul_le_mul_right (m * m) (by omega)
        omega
      have hfin : m * (8 * partGe2Count m) ≤ m * (9 * partGe2Count (m - 1)) := by omega
      exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- Iterated ratio bound: for all `c` and `m` with `94 + c ≤ m`, `8^c * p2(m) ≤ 9^c * p2(m - c)`. -/
theorem p2_ratio_iter : ∀ c m, 94 + c ≤ m → 8 ^ c * partGe2Count m ≤ 9 ^ c * partGe2Count (m - c) := by
  intro c
  induction c with
  | zero => intro m _; simp
  | succ c' ih =>
    intro m hm
    have hstep := p2_ratio_bound m (by omega)
    have hih := ih (m - 1) (by omega)
    have hsub : m - 1 - c' = m - (c' + 1) := by omega
    rw [hsub] at hih
    have h1 : 8 ^ (c' + 1) * partGe2Count m = 8 ^ c' * (8 * partGe2Count m) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have h2 : 8 ^ c' * (8 * partGe2Count m) ≤ 8 ^ c' * (9 * partGe2Count (m - 1)) :=
      Nat.mul_le_mul_left (8 ^ c') hstep
    have h3 : 8 ^ c' * (9 * partGe2Count (m - 1)) = 9 * (8 ^ c' * partGe2Count (m - 1)) := by
      rw [Nat.mul_left_comm]
    have h4 : 9 * (8 ^ c' * partGe2Count (m - 1)) ≤ 9 * (9 ^ c' * partGe2Count (m - (c' + 1))) :=
      Nat.mul_le_mul_left 9 hih
    have h5 : 9 * (9 ^ c' * partGe2Count (m - (c' + 1))) = 9 ^ (c' + 1) * partGe2Count (m - (c' + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (9 ^ c') 9, Nat.mul_assoc]
    omega

/-! ### Section 4: 12-Term Unused-Offset Domination for `m ≥ 114` -/

/-- The 12 unused offsets `U_{12} = {5,6,7,8,13,14,15,16,17,18,19,20}`. -/
def unused12 : List Nat := [5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20]

def sumUnused12 (f : Nat → Nat) : Nat :=
  f 5 + f 6 + f 7 + f 8 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20

theorem unused12_weight_ineq :
    3 * 9 ^ 20 + 781531566263289757 =
    8 ^ 5 * 9 ^ 15 + 8 ^ 6 * 9 ^ 14 + 8 ^ 7 * 9 ^ 13 + 8 ^ 8 * 9 ^ 12 +
    8 ^ 13 * 9 ^ 7 + 8 ^ 14 * 9 ^ 6 + 8 ^ 15 * 9 ^ 5 + 8 ^ 16 * 9 ^ 4 +
    8 ^ 17 * 9 ^ 3 + 8 ^ 18 * 9 ^ 2 + 8 ^ 19 * 9 ^ 1 + 8 ^ 20 * 9 ^ 0 := by
  decide

theorem gap_mul_p2_114_gt : 9 ^ 20 < 781531566263289757 * 100674037 := by
  decide

/-- For every `m ≥ 114`, `3 * partGe2Count m + 1 < sumUnused12 (fun c => partGe2Count (m - c))`. -/
theorem unused12_domination (m : Nat) (hm : 114 ≤ m) :
    3 * partGe2Count m + 1 < sumUnused12 (fun c => partGe2Count (m - c)) := by
  have hterm : ∀ c, c ≤ 20 → 8 ^ c * 9 ^ (20 - c) * partGe2Count m ≤ 9 ^ 20 * partGe2Count (m - c) := by
    intro c hc
    have h1 := p2_ratio_iter c m (by omega)
    have h2 : 9 ^ (20 - c) * (8 ^ c * partGe2Count m) ≤ 9 ^ (20 - c) * (9 ^ c * partGe2Count (m - c)) :=
      Nat.mul_le_mul_left (9 ^ (20 - c)) h1
    have h3 : 9 ^ (20 - c) * (8 ^ c * partGe2Count m) = 8 ^ c * 9 ^ (20 - c) * partGe2Count m := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    have h4 : 9 ^ (20 - c) * (9 ^ c * partGe2Count (m - c)) = 9 ^ 20 * partGe2Count (m - c) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have : 20 - c + c = 20 := by omega
      rw [this]
    omega
  have h5 := hterm 5 (by omega)
  have h6 := hterm 6 (by omega)
  have h7 := hterm 7 (by omega)
  have h8 := hterm 8 (by omega)
  have h13 := hterm 13 (by omega)
  have h14 := hterm 14 (by omega)
  have h15 := hterm 15 (by omega)
  have h16 := hterm 16 (by omega)
  have h17 := hterm 17 (by omega)
  have h18 := hterm 18 (by omega)
  have h19 := hterm 19 (by omega)
  have h20 := hterm 20 (by omega)
  have hsum : (3 * 9 ^ 20 + 781531566263289757) * partGe2Count m ≤
      9 ^ 20 * sumUnused12 (fun c => partGe2Count (m - c)) := by
    rw [unused12_weight_ineq]
    unfold sumUnused12
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hp2_ge : 100674037 ≤ partGe2Count m :=
    Nat.le_trans p2_114_ge (p2_mono_le (by omega) hm)
  have hgap : 9 ^ 20 < 781531566263289757 * partGe2Count m :=
    Nat.lt_of_lt_of_le gap_mul_p2_114_gt (Nat.mul_le_mul_left _ hp2_ge)
  have hlt : 9 ^ 20 * (3 * partGe2Count m + 1) < 9 ^ 20 * sumUnused12 (fun c => partGe2Count (m - c)) := by
    have h1 : 9 ^ 20 * (3 * partGe2Count m + 1) = 3 * 9 ^ 20 * partGe2Count m + 9 ^ 20 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (9 ^ 20) 3, ← Nat.mul_assoc]
    have h2 : (3 * 9 ^ 20 + 781531566263289757) * partGe2Count m =
        3 * 9 ^ 20 * partGe2Count m + 781531566263289757 * partGe2Count m := Nat.add_mul _ _ _
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### Section 5: Disjoint 4-Term Block Packing for `m ≥ 114` -/

/-- Indicator of whether offset `c ∈ 1..m` belongs to `U_{12}`. -/
def isUnused12 (c : Nat) : Bool :=
  c == 5 || c == 6 || c == 7 || c == 8 ||
  c == 13 || c == 14 || c == 15 || c == 16 || c == 17 || c == 18 || c == 19 || c == 20

/-- Indicator of whether offset `c ∈ 1..m` belongs to the 4-term block of `t ≥ 2`:
    `2t(t-1) - 3 ≤ c ≤ 2t(t-1)`. -/
def inBlock (t c : Nat) : Bool :=
  decide (2 ≤ t ∧ 2 * t * (t - 1) - 3 ≤ c ∧ c ≤ 2 * t * (t - 1))

theorem inBlock_disjoint {t₁ t₂ c : Nat} (hne : t₁ ≠ t₂)
    (h1 : inBlock t₁ c = true) (h2 : inBlock t₂ c = true) : False := by
  unfold inBlock at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  -- Show 2 * t * (t - 1) is strictly increasing with gap ≥ 4 for t ≥ 2
  have hgap : ∀ a b, 2 ≤ a → a < b → 2 * a * (a - 1) + 4 ≤ 2 * b * (b - 1) := by
    intro a b ha hab
    have hstep : 2 * a * (a - 1) + 4 ≤ 2 * (a + 1) * a := by
      have h1 : 2 * (a + 1) * a = 2 * a * a + 2 * a := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have h2 : 2 * a * a = 2 * a * (a - 1) + 2 * a := by
        cases a with | zero => omega | succ a' => simp [Nat.mul_succ]
      omega
    have hmono : 2 * (a + 1) * a ≤ 2 * b * (b - 1) := by
      have : (a + 1) * a ≤ b * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_assoc 2 (a + 1) a, Nat.mul_assoc 2 b (b - 1)]
      exact Nat.mul_le_mul_left 2 this
    omega
  by_cases hlt : t₁ < t₂
  · have := hgap t₁ t₂ h1.1 hlt; omega
  · have := hgap t₂ t₁ h2.1 (by omega); omega

theorem inBlock_disjoint_unused12 {t c : Nat}
    (hb : inBlock t c = true) (hu : isUnused12 c = true) : False := by
  unfold inBlock at hb
  simp only [decide_eq_true_eq] at hb
  have hc20 : c ≤ 20 := by
    unfold isUnused12 at hu
    simp only [Bool.or_eq_true, beq_iff_eq] at hu
    omega
  have ht_le : t ≤ 4 := by
    by_cases h5 : 5 ≤ t
    · have : 5 * 4 ≤ t * (t - 1) := Nat.mul_le_mul h5 (by omega)
      have : 2 * t * (t - 1) = 2 * (t * (t - 1)) := Nat.mul_assoc 2 t (t - 1)
      omega
    · omega
  have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl | rfl <;>
    (unfold isUnused12 at hu; simp only [Bool.or_eq_true, beq_iff_eq] at hu; omega)

/-- For a fixed `t ≥ 2` with `2t(t-1) ≤ m`, the 4-term block sum beats `4 * p2(m - 2t(t-1))`
    up to a defect of 1 if `2t(t-1) = m`. -/
theorem block_sum_ge (m t : Nat) (ht : 2 ≤ t) (hb : 2 * t * (t - 1) ≤ m) :
    4 * partGe2Count (m - 2 * t * (t - 1)) ≤
      sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0) +
      (if 2 * t * (t - 1) = m then 1 else 0) := by
  let b := 2 * t * (t - 1)
  change 4 * partGe2Count (m - b) ≤ sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0) + (if b = m then 1 else 0)
  have hb4 : 4 ≤ b := by
    have : 2 * 1 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega)
    have : 2 * t * (t - 1) = 2 * (t * (t - 1)) := Nat.mul_assoc 2 t (t - 1)
    omega
  -- Extract the 4 terms c = b - 3, b - 2, b - 1, b from sum1To m
  have h4 : partGe2Count (m - (b - 3)) + partGe2Count (m - (b - 2)) +
      partGe2Count (m - (b - 1)) + partGe2Count (m - b) ≤
      sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0) := by
    have hstep : ∀ n, b ≤ n →
        partGe2Count (m - (b - 3)) + partGe2Count (m - (b - 2)) +
        partGe2Count (m - (b - 1)) + partGe2Count (m - b) ≤
        sum1To n (fun c => if inBlock t c then partGe2Count (m - c) else 0) := by
      intro n hn
      have h1 := sum1To_split hn (fun c => if inBlock t c then partGe2Count (m - c) else 0)
      refine Nat.le_trans ?_ h1
      -- Unroll last 4 terms of sum1To b
      have hb_eq : b = (b - 4) + 1 + 1 + 1 + 1 := by omega
      have hu : ∀ r (f : Nat → Nat), f (r + 1) + f (r + 2) + f (r + 3) + f (r + 4) ≤ sum1To (r + 4) f := by
        intro r f
        have : sum1To (r + 4) f = sum1To r f + f (r + 1) + f (r + 2) + f (r + 3) + f (r + 4) := rfl
        omega
      have h2 := hu (b - 4) (fun c => if inBlock t c then partGe2Count (m - c) else 0)
      have heq4 : (b - 4) + 4 = b := by omega
      have heq3 : (b - 4) + 3 = b - 1 := by omega
      have heq2 : (b - 4) + 2 = b - 2 := by omega
      have heq1 : (b - 4) + 1 = b - 3 := by omega
      rw [heq4, heq3, heq2, heq1] at h2
      have hin0 : inBlock t b = true := by unfold inBlock; simp only [decide_eq_true_eq]; omega
      have hin1 : inBlock t (b - 1) = true := by unfold inBlock; simp only [decide_eq_true_eq]; omega
      have hin2 : inBlock t (b - 2) = true := by unfold inBlock; simp only [decide_eq_true_eq]; omega
      have hin3 : inBlock t (b - 3) = true := by unfold inBlock; simp only [decide_eq_true_eq]; omega
      simp only [hin0, hin1, hin2, hin3, ↓reduceIte] at h2
      exact h2
    exact hstep m hb
  by_cases heq : b = m
  · simp only [heq, ↓reduceIte, Nat.sub_self] at h4 ⊢
    have h0 : m - (m - 3) = 3 := by omega
    have h1 : m - (m - 2) = 2 := by omega
    have h2 : m - (m - 1) = 1 := by omega
    rw [h0, h1, h2, p2_val_3, p2_val_2, p2_val_1, p2_val_0] at h4
    rw [p2_val_0]
    omega
  · simp only [heq, ↓reduceIte, Nat.add_zero]
    have hpos : 1 ≤ m - b := by omega
    have hm1 : partGe2Count (m - b) ≤ partGe2Count (m - (b - 1)) := p2_mono_le hpos (by omega)
    have hm2 : partGe2Count (m - b) ≤ partGe2Count (m - (b - 2)) := p2_mono_le hpos (by omega)
    have hm3 : partGe2Count (m - b) ≤ partGe2Count (m - (b - 3)) := p2_mono_le hpos (by omega)
    omega

/-- At most one `t ≥ 2` satisfies `2 * t * (t - 1) = m`. -/
theorem sum_eq_m_le_one (m : Nat) :
    sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) = m then 1 else 0) ≤ 1 := by
  have huniq : ∀ t₁ t₂, 2 ≤ t₁ → 2 ≤ t₂ → 2 * t₁ * (t₁ - 1) = m → 2 * t₂ * (t₂ - 1) = m → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq1 heq2
    by_cases hlt : t₁ < t₂
    · have : t₁ * (t₁ - 1) < t₂ * (t₂ - 1) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega)) (Nat.mul_le_mul_left t₂ (by omega))
      have : 2 * t₁ * (t₁ - 1) = 2 * (t₁ * (t₁ - 1)) := Nat.mul_assoc 2 _ _
      have : 2 * t₂ * (t₂ - 1) = 2 * (t₂ * (t₂ - 1)) := Nat.mul_assoc 2 _ _
      omega
    · by_cases hgt : t₂ < t₁
      · have : t₂ * (t₂ - 1) < t₁ * (t₁ - 1) :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt (by omega)) (Nat.mul_le_mul_left t₁ (by omega))
        have : 2 * t₁ * (t₁ - 1) = 2 * (t₁ * (t₁ - 1)) := Nat.mul_assoc 2 _ _
        have : 2 * t₂ * (t₂ - 1) = 2 * (t₂ * (t₂ - 1)) := Nat.mul_assoc 2 _ _
        omega
      · omega
  have hgen : ∀ n, sum1To n (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) = m then 1 else 0) ≤ 1 := by
    intro n
    induction n with
    | zero => simp [sum1To]
    | succ n' ih =>
      simp only [sum1To]
      by_cases hcond : 2 ≤ n' + 1 ∧ 2 * (n' + 1) * (n' + 1 - 1) = m
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        have hprev : sum1To n' (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) = m then 1 else 0) = 0 := by
          rw [sum1To_congr (g := fun _ => 0) (fun t _ htn => by
            have hne : ¬ (2 ≤ t ∧ 2 * t * (t - 1) = m) := by
              intro ⟨ht2, hteq⟩
              have := huniq t (n' + 1) ht2 hcond.1 hteq hcond.2
              omega
            simp [hne]), sum1To_zero]
        omega
      · simp only [hcond, ↓reduceIte]; omega
  exact hgen m

/-- For every `m ≥ 114`, `4 * ∑_{t=1}^m (if 2t(t-1) ≤ m then p_{>=2}(m - 2t(t-1)) else 0) < p(m)`. -/
theorem p_gt_four_sum_p2_ge_114 (m : Nat) (hm : 114 ≤ m) :
    4 * sum1To m (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) <
    partCount m := by
  rw [partCount_eq_sum_p2, sum0To_eq_f0_add_sum1To]
  simp only [Nat.sub_zero]
  -- Pull out t = 1 from LHS
  have hpull1 : sum1To m (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
      partGe2Count m +
      sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
    have : ∀ k, 1 ≤ k →
        sum1To k (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
        partGe2Count m +
        sum1To k (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
      intro k hk; induction k with
      | zero => omega
      | succ k' ih =>
        cases k' with
        | zero => simp [sum1To]
        | succ k'' =>
          have ih' := ih (Nat.succ_pos k'')
          simp only [sum1To] at ih' ⊢
          have hge2 : 2 ≤ k'' + 2 := by omega
          simp only [hge2, true_and]; omega
    exact this m (by omega)
  rw [hpull1, Nat.mul_add]
  -- Bound 4 * ∑_{t≥2} p2(m - 2t(t-1)) ≤ ∑_{t=2}^m blockSum(t) + 1
  have hblocks : 4 * sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) ≤
      sum1To m (fun t => sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0)) + 1 := by
    rw [sum1To_mul_left]
    have h1 : sum1To m (fun t => 4 * (if 2 ≤ t ∧ 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0)) ≤
        sum1To m (fun t => sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0) +
                           (if 2 ≤ t ∧ 2 * t * (t - 1) = m then 1 else 0)) := by
      apply sum1To_le_sum1To
      intro t _ _
      by_cases hc : 2 ≤ t ∧ 2 * t * (t - 1) ≤ m
      · simp only [hc.1, hc.2, and_self, ↓reduceIte]
        have hbs := block_sum_ge m t hc.1 hc.2
        by_cases heq : 2 * t * (t - 1) = m
        · simp only [heq, and_self, ↓reduceIte] at hbs ⊢; exact hbs
        · simp only [heq, and_false, ↓reduceIte] at hbs ⊢; exact hbs
      · simp only [hc, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
    rw [sum1To_add] at h1
    have hdef := sum_eq_m_le_one m
    omega
  -- Show: sumUnused12 (fun c => p2 (m - c)) + ∑_{t=1}^m ∑_{c=1}^m (if inBlock t c then p2 (m - c) else 0)
  --       ≤ ∑_{c=1}^m p2 (m - c)
  have hpack : sumUnused12 (fun c => partGe2Count (m - c)) +
      sum1To m (fun t => sum1To m (fun c => if inBlock t c then partGe2Count (m - c) else 0)) ≤
      sum1To m (fun c => partGe2Count (m - c)) := by
    -- Express sumUnused12 as sum1To m (fun c => if isUnused12 c then p2 (m - c) else 0)
    have hu_eq : sumUnused12 (fun c => partGe2Count (m - c)) =
        sum1To m (fun c => if isUnused12 c then partGe2Count (m - c) else 0) := by
      have htrunc20 : ∀ n, 20 ≤ n →
          sum1To n (fun c => if isUnused12 c then partGe2Count (m - c) else 0) =
          sum1To 20 (fun c => if isUnused12 c then partGe2Count (m - c) else 0) := by
        intro n hn; induction n with
        | zero => omega
        | succ n' ihn =>
          by_cases h20 : 20 ≤ n'
          · have hstep : sum1To (n' + 1) (fun c => if isUnused12 c then partGe2Count (m - c) else 0) =
                sum1To n' (fun c => if isUnused12 c then partGe2Count (m - c) else 0) +
                (if isUnused12 (n' + 1) then partGe2Count (m - (n' + 1)) else 0) := rfl
            rw [hstep, ihn h20]
            have hnot : isUnused12 (n' + 1) = false := by
              unfold isUnused12
              cases hb : ((n' + 1 == 5 || n' + 1 == 6 || n' + 1 == 7 || n' + 1 == 8 ||
                n' + 1 == 13 || n' + 1 == 14 || n' + 1 == 15 || n' + 1 == 16 ||
                n' + 1 == 17 || n' + 1 == 18 || n' + 1 == 19 || n' + 1 == 20)) with
              | false => rfl
              | true => simp only [Bool.or_eq_true, beq_iff_eq] at hb; omega
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · have heq : n' + 1 = 20 := by omega
            rw [heq]
      rw [htrunc20 m (by omega)]
      simp [sum1To, isUnused12, sumUnused12]
    rw [hu_eq, sum1To_swap, ← sum1To_add]
    apply sum1To_le_sum1To
    intro c _ _
    -- For each c, either isUnused12 c = true (so all inBlock t c = false), or at most one t has inBlock t c = true!
    by_cases hu : isUnused12 c = true
    · simp only [hu, ↓reduceIte]
      have hzero : sum1To m (fun t => if inBlock t c then partGe2Count (m - c) else 0) = 0 := by
        rw [sum1To_congr (g := fun _ => 0) (fun t _ _ => by
          cases hb : inBlock t c with
          | false => rfl
          | true => exact False.elim (inBlock_disjoint_unused12 hb hu)), sum1To_zero]
      omega
    · have huf : isUnused12 c = false := by cases hb : isUnused12 c with | false => rfl | true => exact absurd hb hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hatmost1 : ∀ n, sum1To n (fun t => if inBlock t c then partGe2Count (m - c) else 0) ≤ partGe2Count (m - c) := by
        intro n; induction n with
        | zero => simp [sum1To]
        | succ n' ihn =>
          simp only [sum1To]
          cases hb : inBlock (n' + 1) c with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihn
          | true =>
            simp only [↓reduceIte]
            have hprev : sum1To n' (fun t => if inBlock t c then partGe2Count (m - c) else 0) = 0 := by
              rw [sum1To_congr (g := fun _ => 0) (fun t _ htn => by
                cases hbt : inBlock t c with
                | false => rfl
                | true => exact False.elim (inBlock_disjoint (by omega) hbt hb)), sum1To_zero]
            omega
      exact hatmost1 m
  have hdom := unused12_domination m hm
  omega

/-! ### Section 6: Main Theorems (Remark 10.4 & Conjecture 10.3 Part 1) -/

/-- **Remark 10.4 (Stronger Inequality)** of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
    For every integer `m ≥ 1`, `4 * q_{od}^{eu,(A)}(2m) < p(m)`. -/
theorem remark_10_4_stronger (m : Nat) (hm : 1 ≤ m) :
    4 * qOdEuCount (2 * m) < partCount m := by
  by_cases h113 : m ≤ 113
  · exact base_1_113 m hm h113
  · have hB := qOdEuCount_le_sum_p2 m
    have hgt := p_gt_four_sum_p2_ge_114 m (by omega)
    omega

/-- **Conjecture 10.3 (Part 1)** of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
    For every integer `m ≥ 1` (i.e., every even integer `n = 2m ≥ 2`),
    `5 * q_{od}^{eu,(A)}(2m) < q_{eu}^{od,(A)}(2m)`. -/
theorem conjecture_10_3_part1 (m : Nat) (hm : 1 ≤ m) :
    5 * qOdEuCount (2 * m) < qEuOdCount (2 * m) := by
  have hA := qEuOdCount_ge_qOdEuCount_add_partCount m
  have hR := remark_10_4_stronger m hm
  omega

/-- Equivalent phrasing for every even integer `n ≥ 2`. -/
theorem conjecture_10_3_part1_even (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    5 * qOdEuCount n < qEuOdCount n := by
  have hm : n = 2 * (n / 2) := by omega
  rw [hm]
  exact conjecture_10_3_part1 (n / 2) (by omega)

end AlanaziPart1

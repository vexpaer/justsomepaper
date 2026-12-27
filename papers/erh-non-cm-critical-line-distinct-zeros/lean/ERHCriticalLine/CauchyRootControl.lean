/-
ERHCriticalLine/CauchyRootControl.lean

Formalization of Lemma 4.2 (Cauchy-root prime-power control on GL_m):
  - Algebraic Cauchy root bounds for unitary generic Satake parameters:
      * GL_3: z^3 - e_1 z^2 + ω ē_1 z - ω = 0, |ω| = 1 ⇒ |z| ≤ 2|e_1| + 1
      * GL_4: z^4 - e_1 z^3 + e_2 z^2 - ω ē_1 z + ω = 0, |ω| = 1 ⇒ |z| ≤ 2|e_1| + |e_2| + 1
  - Prime-power exponent monotonicity & power-saving control for all k ≥ 2:
      * (1 + 2(k-1)θ_m) / k ≤ 1/2 + θ_m < 1 whenever θ_m < 1/2
      * k - 2(k-1)θ_m ≥ 2 - 2θ_m > 1 whenever θ_m < 1/2 (Hypothesis H)
  - Exact rational certifications for GL_2 (θ_2 = 7/64), GL_3 (θ_3 = 5/14, LRS 2/5),
    and GL_4 (θ_4 = 9/22, LRS 15/34).

Pure Lean 4.33.1, zero external dependencies, zero sorry.
-/

import ERHCriticalLine.OrderedField

namespace ERHCriticalLine

/-! ### Algebraic Cauchy Root Bounds (Lemma 4.2, Step 2) -/

/-- **Lemma 4.2 (Cauchy root bound for `GL_3`):**
    If `r = |z| ≥ 0` and `e1 = |e_1(p)| ≥ 0` satisfy the triangle-inequality
    consequence of `z^3 = e_1 z^2 - ω ē_1 z + ω` (`|ω| = 1`), namely
    `r^3 ≤ e1 * r^2 + e1 * r + 1`, then `r ≤ 2 * e1 + 1`. -/
theorem cauchy_root_bound_gl3 {F : Type u} [OrderedField F]
    (r e1 : F) (hr : (0 : F) ≤ r) (he1 : (0 : F) ≤ e1)
    (hpoly : r * (r * r) ≤ e1 * (r * r) + e1 * r + 1) :
    r ≤ (e1 + e1) + 1 := by
  rcases OrderedField.le_total r 1 with hle1 | hge1
  · -- Case r ≤ 1: since 2 e1 ≥ 0, r ≤ 1 ≤ 2 e1 + 1
    have h2e1 : (0 : F) ≤ e1 + e1 := by
      have h := OrderedField.add_le_add he1 he1
      rw [OrderedField.add_zero] at h; exact h
    have h1 : (1 : F) ≤ (e1 + e1) + 1 := by
      have h := OrderedField.add_le_add_right h2e1 1
      rw [OrderedField.zero_add] at h; exact h
    exact OrderedField.le_trans hle1 h1
  · -- Case r ≥ 1: r^2 ≥ r ≥ 1 > 0, so e1 * r ≤ e1 * r^2 and 1 ≤ r^2
    have hr_pos : (0 : F) < r := OrderedField.lt_of_lt_of_le OrderedField.zero_lt_one hge1
    have hr2_pos : (0 : F) < r * r := OrderedField.mul_pos hr_pos hr_pos
    have hr_le_r2 : r ≤ r * r := by
      have h := OrderedField.mul_le_mul_of_nonneg_left hge1 hr
      rw [OrderedField.mul_one] at h; exact h
    have h1_le_r2 : (1 : F) ≤ r * r := OrderedField.le_trans hge1 hr_le_r2
    have hstep : r * (r * r) ≤ ((e1 + e1) + 1) * (r * r) := by
      have h1 := OrderedField.mul_le_mul_of_nonneg_left hr_le_r2 he1
      have h2 := OrderedField.add_le_add (OrderedField.le_refl (e1 * (r * r))) h1
      have h3 := OrderedField.add_le_add h2 h1_le_r2
      have h4 := OrderedField.le_trans hpoly h3
      rw [OrderedField.right_distrib, OrderedField.right_distrib, OrderedField.one_mul]
      exact h4
    -- Divide both sides by r^2 > 0
    have hdiv := OrderedField.mul_le_mul_of_nonneg_right hstep
      (OrderedField.le_of_lt (OrderedField.inv_pos hr2_pos))
    rw [OrderedField.mul_assoc r (r * r), OrderedField.mul_assoc ((e1 + e1) + 1) (r * r),
        OrderedField.mul_inv_cancel (r * r) (OrderedField.ne_of_gt hr2_pos),
        OrderedField.mul_one, OrderedField.mul_one] at hdiv
    exact hdiv

/-- **Lemma 4.2 (Cauchy root bound for `GL_4`):**
    If `r = |z| ≥ 0`, `e1 = |e_1(p)| ≥ 0`, `e2 = |e_2(p)| ≥ 0` satisfy
    `r^4 ≤ e1 * r^3 + e2 * r^2 + e1 * r + 1` (from `z^4 - e_1 z^3 + e_2 z^2 - ω ē_1 z + ω = 0`
    with `|ω| = 1`), then `r ≤ 2 * e1 + e2 + 1`. -/
theorem cauchy_root_bound_gl4 {F : Type u} [OrderedField F]
    (r e1 e2 : F) (hr : (0 : F) ≤ r) (he1 : (0 : F) ≤ e1) (he2 : (0 : F) ≤ e2)
    (hpoly : r * (r * (r * r)) ≤ e1 * (r * (r * r)) + e2 * (r * r) + e1 * r + 1) :
    r ≤ (e1 + e1) + e2 + 1 := by
  rcases OrderedField.le_total r 1 with hle1 | hge1
  · have h2e1 : (0 : F) ≤ e1 + e1 := by
      have h := OrderedField.add_le_add he1 he1
      rw [OrderedField.add_zero] at h; exact h
    have h2e12 : (0 : F) ≤ (e1 + e1) + e2 := by
      have h := OrderedField.add_le_add h2e1 he2
      rw [OrderedField.add_zero] at h; exact h
    have h1 : (1 : F) ≤ (e1 + e1) + e2 + 1 := by
      have h := OrderedField.add_le_add_right h2e12 1
      rw [OrderedField.zero_add] at h; exact h
    exact OrderedField.le_trans hle1 h1
  · have hr_pos : (0 : F) < r := OrderedField.lt_of_lt_of_le OrderedField.zero_lt_one hge1
    have hr2_pos : (0 : F) < r * r := OrderedField.mul_pos hr_pos hr_pos
    have hr3_pos : (0 : F) < r * (r * r) := OrderedField.mul_pos hr_pos hr2_pos
    have hr_le_r2 : r ≤ r * r := by
      have h := OrderedField.mul_le_mul_of_nonneg_left hge1 hr
      rw [OrderedField.mul_one] at h; exact h
    have hr2_le_r3 : r * r ≤ r * (r * r) := by
      have h := OrderedField.mul_le_mul_of_nonneg_left hr_le_r2 hr
      exact h
    have hr_le_r3 : r ≤ r * (r * r) := OrderedField.le_trans hr_le_r2 hr2_le_r3
    have h1_le_r3 : (1 : F) ≤ r * (r * r) := OrderedField.le_trans hge1 hr_le_r3
    have hstep : r * (r * (r * r)) ≤ ((e1 + e1) + e2 + 1) * (r * (r * r)) := by
      let r3 := r * (r * r)
      have ha := OrderedField.mul_le_mul_of_nonneg_left hr2_le_r3 he2
      have hb := OrderedField.mul_le_mul_of_nonneg_left hr_le_r3 he1
      have hab := OrderedField.add_le_add (OrderedField.le_refl (e1 * r3)) ha
      have habc := OrderedField.add_le_add hab hb
      have h4 := OrderedField.le_trans hpoly (OrderedField.add_le_add habc h1_le_r3)
      have heq : e1 * r3 + e2 * r3 + e1 * r3 + r3 = ((e1 + e1) + e2 + 1) * r3 := by
        rw [OrderedField.right_distrib, OrderedField.right_distrib,
            OrderedField.right_distrib, OrderedField.one_mul]
        congr 1
        rw [OrderedField.add_assoc (e1 * r3) (e2 * r3) (e1 * r3),
            OrderedField.add_comm (e2 * r3) (e1 * r3),
            ← OrderedField.add_assoc (e1 * r3) (e1 * r3) (e2 * r3)]
      rw [heq] at h4
      exact h4
    have hdiv := OrderedField.mul_le_mul_of_nonneg_right hstep
      (OrderedField.le_of_lt (OrderedField.inv_pos hr3_pos))
    rw [OrderedField.mul_assoc r (r * (r * r)), OrderedField.mul_assoc ((e1 + e1) + e2 + 1) (r * (r * r)),
        OrderedField.mul_inv_cancel (r * (r * r)) (OrderedField.ne_of_gt hr3_pos),
        OrderedField.mul_one, OrderedField.mul_one] at hdiv
    exact hdiv

/-! ### Prime-Power Exponent Monotonicity & Power Saving (Lemma 4.2, Step 2) -/

/-- **Lemma 4.2 (Unweighted prime-power exponent bound):**
    For any `θ < 1/2` and any integer `k ≥ 2`,
    `(1 + 2(k-1)θ) / k ≤ 1/2 + θ < 1`. -/
theorem prime_power_exponent_bound {F : Type u} [OrderedField F]
    (θ : F) (hθ : θ + θ < 1) (k : Nat) (hk : 2 ≤ k) :
    (1 + (OrderedField.ofNatF (k - 1) + OrderedField.ofNatF (k - 1)) * θ) / OrderedField.ofNatF k ≤
      1 / (1 + 1) + θ ∧
    (1 : F) / (1 + 1) + θ < 1 := by
  have h2pos : (0 : F) < 1 + 1 := OrderedField.add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have hk_pos : (0 : F) < OrderedField.ofNatF k :=
    OrderedField.ofNatF_pos (by omega)
  have hlt1 : (1 : F) / (1 + 1) + θ < 1 := by
    have h1 := OrderedField.add_lt_add_left hθ 1
    -- 1 + (θ + θ) < 1 + 1 ⇒ (1/2 + θ) * 2 < 2 ⇒ 1/2 + θ < 1
    have hmul : ((1 : F) / (1 + 1) + θ) * (1 + 1) < 1 * (1 + 1) := by
      rw [OrderedField.right_distrib, OrderedField.div_mul_cancel 1 (OrderedField.ne_of_gt h2pos),
          OrderedField.left_distrib, OrderedField.mul_one, OrderedField.one_mul]
      exact h1
    have hinv := OrderedField.mul_lt_mul_of_pos_right hmul (OrderedField.inv_pos h2pos)
    rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel (1 + 1) (OrderedField.ne_of_gt h2pos),
        OrderedField.mul_one, OrderedField.mul_one] at hinv
    exact hinv
  refine ⟨?_, hlt1⟩
  rw [OrderedField.div_le_iff hk_pos]
  -- Goal: 1 + 2(k-1)θ ≤ (1/2 + θ) * k = k/2 + k*θ
  -- Equivalently (multiply by 2 > 0): 2 + 4(k-1)θ ≤ k + 2kθ ⇔ (k - 2) * (1 - 2θ) ≥ 0!
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- k = 2 + m, k - 1 = 1 + m
  have hk1 : 2 + m - 1 = 1 + m := by omega
  rw [hk1]
  -- Multiply both sides by (1 + 1) > 0 via contradiction/monotonicity: show diff ≥ 0
  have h1m2θ : (0 : F) ≤ 1 - (θ + θ) :=
    OrderedField.sub_nonneg_of_le (OrderedField.le_of_lt hθ)
  have hm_nonneg : (0 : F) ≤ OrderedField.ofNatF m := OrderedField.ofNatF_nonneg m
  have hprod : (0 : F) ≤ OrderedField.ofNatF m * (1 - (θ + θ)) :=
    OrderedField.mul_nonneg hm_nonneg h1m2θ
  -- Check: 2 * ((1/2 + θ) * (2 + m) - (1 + 2*(1+m)*θ)) = m * (1 - 2θ)
  have h2eq :
      ((1 : F) / (1 + 1) + θ) * OrderedField.ofNatF (2 + m) * (1 + 1) -
      (1 + (OrderedField.ofNatF (1 + m) + OrderedField.ofNatF (1 + m)) * θ) * (1 + 1) =
      OrderedField.ofNatF m * (1 - (θ + θ)) := by
    have hof2 : OrderedField.ofNatF (F := F) 2 = 1 + 1 := by
      simp [OrderedField.ofNatF, OrderedField.zero_add]
    have hof1 : OrderedField.ofNatF (F := F) 1 = 1 := by
      simp [OrderedField.ofNatF, OrderedField.zero_add]
    rw [OrderedField.ofNatF_add, OrderedField.ofNatF_add, hof2, hof1]
    let M : F := OrderedField.ofNatF m
    -- LHS1 = ((1/2 + θ) * (2 + M)) * 2 = ((1/2 + θ) * 2) * (2 + M) = (1 + 2θ) * (2 + M)
    have hL1 : ((1 : F) / (1 + 1) + θ) * ((1 + 1) + M) * (1 + 1) =
               (1 + (θ + θ)) * ((1 + 1) + M) := by
      rw [OrderedField.mul_assoc, OrderedField.mul_comm ((1 + 1) + M) (1 + 1),
          ← OrderedField.mul_assoc, OrderedField.right_distrib ((1 : F) / (1 + 1)) θ (1 + 1),
          OrderedField.div_mul_cancel 1 (OrderedField.ne_of_gt h2pos),
          OrderedField.left_distrib θ 1 1, OrderedField.mul_one]
    rw [hL1]
    let t := θ + θ
    have h1 : (1 + t) * ((1 + 1) + M) = (1 + 1) + M + (t + t) + M * t := by
      rw [OrderedField.right_distrib 1 t ((1 + 1) + M), OrderedField.one_mul,
          OrderedField.left_distrib t (1 + 1) M, OrderedField.left_distrib t 1 1,
          OrderedField.mul_one, OrderedField.mul_comm t M, ← OrderedField.add_assoc]
    have h2 : (1 + ((1 + M) + (1 + M)) * θ) * (1 + 1) =
              (1 + 1) + (t + t) + M * t + M * t := by
      have hmid : ((1 + M) + (1 + M)) * θ = t + M * t := by
        rw [OrderedField.right_distrib, OrderedField.right_distrib, OrderedField.one_mul,
            OrderedField.left_distrib M θ θ]
        calc (θ + M * θ) + (θ + M * θ)
            = θ + (M * θ + (θ + M * θ)) := OrderedField.add_assoc _ _ _
          _ = θ + (θ + (M * θ + M * θ)) := by
                rw [← OrderedField.add_assoc (M * θ) θ, OrderedField.add_comm (M * θ) θ,
                    OrderedField.add_assoc θ (M * θ)]
          _ = (θ + θ) + (M * θ + M * θ) := (OrderedField.add_assoc _ _ _).symm
      rw [hmid, OrderedField.right_distrib 1 (t + M * t) (1 + 1), OrderedField.one_mul,
          OrderedField.left_distrib (t + M * t) 1 1, OrderedField.mul_one]
      have hre : (t + M * t) + (t + M * t) = (t + t) + M * t + M * t := by
        calc (t + M * t) + (t + M * t)
            = t + (M * t + (t + M * t)) := OrderedField.add_assoc _ _ _
          _ = t + (t + (M * t + M * t)) := by
                rw [← OrderedField.add_assoc (M * t) t, OrderedField.add_comm (M * t) t,
                    OrderedField.add_assoc t (M * t)]
          _ = ((t + t) + M * t) + M * t := by
                rw [← OrderedField.add_assoc, ← OrderedField.add_assoc]
      rw [hre, ← OrderedField.add_assoc, ← OrderedField.add_assoc]
    rw [h1, h2, OrderedField.left_distrib_sub, OrderedField.mul_one]
    apply OrderedField.add_right_cancel (a := (1 + 1) + (t + t) + M * t + M * t)
    rw [OrderedField.sub_add_cancel, OrderedField.sub_eq_add_neg]
    symm
    calc (M + -(M * t)) + (((1 + 1) + (t + t) + M * t) + M * t)
        = (M + -(M * t)) + (M * t + (((1 + 1) + (t + t)) + M * t)) := by
            rw [OrderedField.add_comm (((1 + 1) + (t + t)) + M * t) (M * t)]
      _ = (M + (-(M * t) + M * t)) + (((1 + 1) + (t + t)) + M * t) := by
            rw [← OrderedField.add_assoc, OrderedField.add_assoc M (-(M * t)) (M * t)]
      _ = M + (((1 + 1) + (t + t)) + M * t) := by
            rw [OrderedField.neg_add_cancel, OrderedField.add_zero]
      _ = (((1 + 1) + M) + (t + t)) + M * t := by
            rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
                OrderedField.add_comm M (1 + 1)]
  rw [← h2eq] at hprod
  have hle2 := OrderedField.le_of_sub_nonneg hprod
  have hdiv := OrderedField.mul_le_mul_of_nonneg_right hle2
    (OrderedField.le_of_lt (OrderedField.inv_pos h2pos))
  rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
      OrderedField.mul_inv_cancel (1 + 1) (OrderedField.ne_of_gt h2pos),
      OrderedField.mul_one, OrderedField.mul_one] at hdiv
  exact hdiv

/-- **Lemma 4.2 (Hypothesis H exponent bound):**
    For any `θ < 1/2` and `k ≥ 2`, `k - 2(k-1)θ ≥ 2 - 2θ > 1`. -/
theorem hypothesis_H_exponent_bound {F : Type u} [OrderedField F]
    (θ : F) (hθ : θ + θ < 1) (k : Nat) (hk : 2 ≤ k) :
    (1 : F) < (1 + 1) - (θ + θ) ∧
    (1 + 1) - (θ + θ) ≤ OrderedField.ofNatF k - (OrderedField.ofNatF (k - 1) + OrderedField.ofNatF (k - 1)) * θ := by
  constructor
  · have h1 := OrderedField.add_lt_add_left hθ 1
    -- 1 + (θ + θ) < 1 + 1 ⇒ 1 < (1 + 1) - (θ + θ)
    have h2 := OrderedField.add_lt_add_right h1 (-(θ + θ))
    rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.add_zero,
        ← OrderedField.sub_eq_add_neg] at h2
    exact h2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hk1 : 2 + m - 1 = 1 + m := by omega
    rw [hk1]
    have h1m2θ : (0 : F) ≤ 1 - (θ + θ) :=
      OrderedField.sub_nonneg_of_le (OrderedField.le_of_lt hθ)
    have hprod : (0 : F) ≤ OrderedField.ofNatF m * (1 - (θ + θ)) :=
      OrderedField.mul_nonneg (OrderedField.ofNatF_nonneg m) h1m2θ
    -- Show RHS - LHS = m * (1 - 2θ)
    have hdiff :
        (OrderedField.ofNatF (2 + m) - (OrderedField.ofNatF (1 + m) + OrderedField.ofNatF (1 + m)) * θ) -
        ((1 + 1) - (θ + θ)) = OrderedField.ofNatF m * (1 - (θ + θ)) := by
      have hof2 : OrderedField.ofNatF (F := F) 2 = 1 + 1 := by
        simp [OrderedField.ofNatF, OrderedField.zero_add]
      have hof1 : OrderedField.ofNatF (F := F) 1 = 1 := by
        simp [OrderedField.ofNatF, OrderedField.zero_add]
      rw [OrderedField.ofNatF_add, OrderedField.ofNatF_add, hof2, hof1]
      let M : F := OrderedField.ofNatF m
      let t : F := θ + θ
      have hmid : ((1 + M) + (1 + M)) * θ = t + M * t := by
        rw [OrderedField.right_distrib, OrderedField.right_distrib, OrderedField.one_mul,
            OrderedField.left_distrib M θ θ]
        calc (θ + M * θ) + (θ + M * θ)
            = θ + (M * θ + (θ + M * θ)) := OrderedField.add_assoc _ _ _
          _ = θ + (θ + (M * θ + M * θ)) := by
                rw [← OrderedField.add_assoc (M * θ) θ, OrderedField.add_comm (M * θ) θ,
                    OrderedField.add_assoc θ (M * θ)]
          _ = (θ + θ) + (M * θ + M * θ) := (OrderedField.add_assoc _ _ _).symm
      rw [hmid, OrderedField.left_distrib_sub, OrderedField.mul_one]
      apply OrderedField.add_right_cancel (a := (1 + 1) - t)
      rw [OrderedField.sub_add_cancel]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.neg_add]
      symm
      calc (M + -(M * t)) + ((1 + 1) + -t)
          = (M + (1 + 1)) + (-(M * t) + -t) := by
              rw [OrderedField.add_assoc M, ← OrderedField.add_assoc (-(M * t)),
                  OrderedField.add_comm (-(M * t)) (1 + 1), OrderedField.add_assoc (1 + 1),
                  ← OrderedField.add_assoc M (1 + 1)]
        _ = ((1 + 1) + M) + (-t + -(M * t)) := by
              rw [OrderedField.add_comm M (1 + 1), OrderedField.add_comm (-(M * t)) (-t)]
    rw [← hdiff] at hprod
    exact OrderedField.le_of_sub_nonneg hprod

/-- **Lemma 4.2 Exact Rational Power-Saving Certifications for `GL_2`, `GL_3`, `GL_4`:**
    * `GL_2` (`θ_2 = 7/64`): `1/2 + 2θ_2 = 23/32 < 1`, `2 - 4θ_2 = 25/16 > 1`.
    * `GL_3` (`θ_3 = 5/14`, LRS `2/5`): `1/2 + θ_3 = 6/7 < 9/10 < 1`, `2 - 2θ_3 = 9/7 > 1`.
    * `GL_4` (`θ_4 = 9/22`, LRS `15/34`): `1/2 + θ_4 = 10/11 < 16/17 < 1`, `2 - 2θ_4 = 13/11 > 1`. -/
theorem gl234_prime_power_exponents :
    -- GL_2 (Kim-Sarnak θ_2 = 7/64)
    (Q.eqv (Q.mk' 1 2 + Q.mk' 14 64) (Q.mk' 23 32) ∧ Q.mk' 23 32 < Q.mk' 1 1 ∧
     Q.eqv (Q.mk' 2 1 - Q.mk' 28 64) (Q.mk' 25 16) ∧ Q.mk' 1 1 < Q.mk' 25 16) ∧
    -- GL_3 (Kim-Sarnak 5/14, LRS 2/5)
    (Q.mk' 5 14 < Q.mk' 2 5 ∧ Q.mk' 2 5 < Q.mk' 1 2 ∧
     Q.eqv (Q.mk' 1 2 + Q.mk' 5 14) (Q.mk' 6 7) ∧ Q.mk' 6 7 < Q.mk' 1 1 ∧
     Q.eqv (Q.mk' 1 2 + Q.mk' 2 5) (Q.mk' 9 10) ∧ Q.mk' 9 10 < Q.mk' 1 1 ∧
     Q.eqv (Q.mk' 2 1 - Q.mk' 10 14) (Q.mk' 9 7) ∧ Q.mk' 1 1 < Q.mk' 9 7) ∧
    -- GL_4 (Kim-Sarnak 9/22, LRS 15/34)
    (Q.mk' 9 22 < Q.mk' 15 34 ∧ Q.mk' 15 34 < Q.mk' 1 2 ∧
     Q.eqv (Q.mk' 1 2 + Q.mk' 9 22) (Q.mk' 10 11) ∧ Q.mk' 10 11 < Q.mk' 1 1 ∧
     Q.eqv (Q.mk' 1 2 + Q.mk' 15 34) (Q.mk' 16 17) ∧ Q.mk' 16 17 < Q.mk' 1 1 ∧
     Q.eqv (Q.mk' 2 1 - Q.mk' 18 22) (Q.mk' 13 11) ∧ Q.mk' 1 1 < Q.mk' 13 11) := by
  decide

end ERHCriticalLine

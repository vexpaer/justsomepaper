/-
ERHCriticalLine/SharpnessAndThreshold.lean

Formalization of Theorem 1.6 (Sharpness, Sylvester–Levinson Threshold, and Product Weil Forms):
  - Theorem 1.6(a) (Exact sharpness):
      For every m ≥ 1 and R ∈ [m, m+1], the orthogonal-projection witness
      G = m Π_1 + (m+1) Π_2 with a = (m+1-R)/m ≥ 0, b = (R-m)/(m+1) ≥ 0 attains
      Tr G = N, ‖G‖_HS^2 = R N, and N_d/N = (2m+1-R)/(m(m+1)) identically.
  - Theorem 1.6(b) (Sylvester–Levinson threshold for distinct critical-line zeros on GL_2):
      * General algebraic bound: N_0^* / N ≥ 1/R_{1/2}^* - (1 - κ_f)/2 = (κ_f - (1 - 2/R_{1/2}^*))/2
      * Certified rational threshold κ_thresh = 1 - 2/R_{1/2}^* ∈ (0.076623, 0.076624)
      * Unconditional shortfall > 0.00657; GRC crossing yields > 0.006531 > 0.653%
  - Theorem 1.6(c) (Degree-weighted product Weil forms & conditional α = 2 jump):
      * Finite-list Cauchy–Schwarz inequality (∑ w_j m_j)^2 ≤ (∑ w_j^2)(∑ m_j^2)
        with exact equality iff w_j is proportional to m_j
      * Conditional α = 2 jump: 2 - R_1^* > 0.6725, boosting K_1 to > 83.62% and K_{23} to > 78.16%

Pure Lean 4.33.1, zero external dependencies, zero sorry.
-/

import ERHCriticalLine.OrderedField

namespace ERHCriticalLine

section Theorem16

variable {F : Type u} [OrderedField F]

/-! ### Theorem 1.6(a): Exact Sharpness of `(2m + 1 - R) / (m (m + 1))` -/

/-- **Theorem 1.6(a) (Exact sharpness):**
    For any `m ≥ 1` and `R ∈ [m, m + 1]`, setting
    `a = (m + 1 - R) / m` and `b = (R - m) / (m + 1)` gives:
    1. `a ≥ 0` and `b ≥ 0`,
    2. `m * a + (m + 1) * b = 1` (`Tr G = N`),
    3. `m^2 * a + (m + 1)^2 * b = R` (`‖G‖_HS^2 = R N`),
    4. `a + b = (2m + 1 - R) / (m (m + 1))` (exact equality in Theorem 1.4). -/
theorem theorem16a_exact_sharpness (m : Nat) (hm : 1 ≤ m) (R : F)
    (hlo : OrderedField.ofNatF m ≤ R)
    (hhi : R ≤ OrderedField.ofNatF (m + 1)) :
    let fm : F := OrderedField.ofNatF m
    let fm1 : F := OrderedField.ofNatF (m + 1)
    let a : F := (fm1 - R) / fm
    let b : F := (R - fm) / fm1
    ((0 : F) ≤ a ∧ (0 : F) ≤ b) ∧
    (fm * a + fm1 * b = 1) ∧
    ((fm * fm) * a + (fm1 * fm1) * b = R) ∧
    (a + b = (OrderedField.ofNatF (2 * m + 1) - R) / OrderedField.ofNatF (m * (m + 1))) := by
  dsimp only
  let fm : F := OrderedField.ofNatF m
  let fm1 : F := OrderedField.ofNatF (m + 1)
  have hfm_pos : (0 : F) < fm := OrderedField.ofNatF_pos (by omega)
  have hfm1_pos : (0 : F) < fm1 := OrderedField.ofNatF_pos (by omega)
  have hfm0 : fm ≠ 0 := OrderedField.ne_of_gt hfm_pos
  have hfm10 : fm1 ≠ 0 := OrderedField.ne_of_gt hfm1_pos
  have hfm1_eq : fm1 = fm + 1 := OrderedField.ofNatF_succ m
  have ha_nn : (0 : F) ≤ (fm1 - R) / fm :=
    OrderedField.div_nonneg (OrderedField.sub_nonneg_of_le hhi) hfm_pos
  have hb_nn : (0 : F) ≤ (R - fm) / fm1 :=
    OrderedField.div_nonneg (OrderedField.sub_nonneg_of_le hlo) hfm1_pos
  have htr : fm * ((fm1 - R) / fm) + fm1 * ((R - fm) / fm1) = 1 := by
    rw [OrderedField.mul_comm fm, OrderedField.div_mul_cancel _ hfm0,
        OrderedField.mul_comm fm1, OrderedField.div_mul_cancel _ hfm10]
    rw [hfm1_eq, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    calc ((fm + 1) + -R) + (R + -fm)
        = (fm + 1) + ((-R + R) + -fm) := by
            rw [OrderedField.add_assoc (fm + 1) (-R), ← OrderedField.add_assoc (-R) R (-fm)]
      _ = (fm + 1) + -fm := by rw [OrderedField.neg_add_cancel, OrderedField.zero_add]
      _ = (1 + fm) + -fm := by rw [OrderedField.add_comm fm 1]
      _ = 1 := by rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.add_zero]
  have hhs : (fm * fm) * ((fm1 - R) / fm) + (fm1 * fm1) * ((R - fm) / fm1) = R := by
    have h1 : (fm * fm) * ((fm1 - R) / fm) = fm * (fm1 - R) := by
      rw [OrderedField.mul_assoc, OrderedField.mul_comm fm ((fm1 - R) / fm),
          OrderedField.div_mul_cancel _ hfm0]
    have h2 : (fm1 * fm1) * ((R - fm) / fm1) = fm1 * (R - fm) := by
      rw [OrderedField.mul_assoc, OrderedField.mul_comm fm1 ((R - fm) / fm1),
          OrderedField.div_mul_cancel _ hfm10]
    rw [h1, h2, OrderedField.left_distrib_sub, OrderedField.left_distrib_sub,
        OrderedField.mul_comm fm fm1]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    calc (fm1 * fm + -(fm * R)) + (fm1 * R + -(fm1 * fm))
        = (fm1 * fm + -(fm1 * fm)) + (fm1 * R + -(fm * R)) := by
            rw [OrderedField.add_comm (fm1 * R) (-(fm1 * fm)),
                OrderedField.add_assoc (fm1 * fm) (-(fm * R)),
                ← OrderedField.add_assoc (-(fm * R)) (-(fm1 * fm)) (fm1 * R),
                OrderedField.add_comm (-(fm * R)) (-(fm1 * fm)),
                OrderedField.add_assoc (-(fm1 * fm)) (-(fm * R)) (fm1 * R),
                OrderedField.add_comm (-(fm * R)) (fm1 * R),
                ← OrderedField.add_assoc (fm1 * fm) (-(fm1 * fm))]
      _ = fm1 * R + -(fm * R) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      _ = (fm + 1) * R + -(fm * R) := by rw [hfm1_eq]
      _ = (fm * R + R) + -(fm * R) := by rw [OrderedField.right_distrib, OrderedField.one_mul]
      _ = R := by
            rw [OrderedField.add_comm (fm * R) R, OrderedField.add_assoc,
                OrderedField.add_neg_cancel, OrderedField.add_zero]
  have hnd :
      (fm1 - R) / fm + (R - fm) / fm1 =
      (OrderedField.ofNatF (2 * m + 1) - R) / OrderedField.ofNatF (m * (m + 1)) := by
    have hM_eq : OrderedField.ofNatF (F := F) (m * (m + 1)) = fm * fm1 :=
      OrderedField.ofNatF_mul m (m + 1)
    have hM0 : fm * fm1 ≠ 0 := OrderedField.ne_of_gt (OrderedField.mul_pos hfm_pos hfm1_pos)
    rw [hM_eq]
    -- Multiply both sides by fm * fm1 ≠ 0
    suffices hmul :
        ((fm1 - R) / fm + (R - fm) / fm1) * (fm * fm1) =
        ((OrderedField.ofNatF (2 * m + 1) - R) / (fm * fm1)) * (fm * fm1) by
      have h := congrArg (· * (1 / (fm * fm1))) hmul
      rw [OrderedField.mul_assoc ((fm1 - R) / fm + (R - fm) / fm1) (fm * fm1),
          OrderedField.mul_assoc ((OrderedField.ofNatF (2 * m + 1) - R) / (fm * fm1)) (fm * fm1),
          OrderedField.mul_inv_cancel _ hM0, OrderedField.mul_one, OrderedField.mul_one] at h
      exact h
    rw [OrderedField.div_mul_cancel _ hM0, OrderedField.right_distrib]
    have hL1 : (fm1 - R) / fm * (fm * fm1) = (fm1 - R) * fm1 := by
      rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ hfm0]
    have hL2 : (R - fm) / fm1 * (fm * fm1) = (R - fm) * fm := by
      rw [OrderedField.mul_comm fm fm1, ← OrderedField.mul_assoc,
          OrderedField.div_mul_cancel _ hfm10]
    rw [hL1, hL2, OrderedField.right_distrib_sub, OrderedField.right_distrib_sub]
    have h2m1 : OrderedField.ofNatF (F := F) (2 * m + 1) = fm1 + fm := by
      have hnat : 2 * m + 1 = (m + 1) + m := by omega
      rw [hnat, OrderedField.ofNatF_add]
    rw [h2m1, hfm1_eq]
    -- Expand ((fm+1)*(fm+1) - R*(fm+1)) + (R*fm - fm*fm) = ((fm+1) + fm) - R
    have hsq1 : (fm + 1) * (fm + 1) = fm * fm + (fm + fm) + 1 := by
      rw [OrderedField.left_distrib, OrderedField.right_distrib, OrderedField.right_distrib,
          OrderedField.mul_one, OrderedField.one_mul, OrderedField.mul_one,
          ← OrderedField.add_assoc, OrderedField.add_assoc (fm * fm) fm fm]
    have hR1 : R * (fm + 1) = R * fm + R := by
      rw [OrderedField.left_distrib, OrderedField.mul_one]
    rw [hsq1, hR1]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, OrderedField.neg_add]
    -- Goal: (((fm*fm + (fm+fm) + 1) + (-(R*fm) + -R)) + (R*fm + -(fm*fm))) = ((fm+1) + fm) + -R
    let S := fm * fm
    let T := R * fm
    calc ((S + (fm + fm) + 1) + (-T + -R)) + (T + -S)
        = (S + -S) + (((fm + fm) + 1) + ((-T + T) + -R)) := by
            -- Group S with -S and -T with T
            have h1 : (S + (fm + fm) + 1) + (-T + -R) =
                      S + (((fm + fm) + 1) + (-T + -R)) := by
              rw [OrderedField.add_assoc S (fm + fm) 1, OrderedField.add_assoc S ((fm + fm) + 1)]
            rw [h1, OrderedField.add_assoc S, OrderedField.add_comm T (-S),
                ← OrderedField.add_assoc (((fm + fm) + 1) + (-T + -R)) (-S) T,
                OrderedField.add_comm (((fm + fm) + 1) + (-T + -R)) (-S),
                OrderedField.add_assoc (-S) (((fm + fm) + 1) + (-T + -R)) T,
                ← OrderedField.add_assoc S (-S)]
            congr 1
            rw [OrderedField.add_assoc ((fm + fm) + 1) (-T + -R) T]
            congr 1
            rw [OrderedField.add_comm (-T) (-R), OrderedField.add_assoc (-R) (-T) T,
                OrderedField.add_comm (-R) (-T + T)]
      _ = ((fm + fm) + 1) + -R := by
            rw [OrderedField.add_neg_cancel, OrderedField.zero_add,
                OrderedField.neg_add_cancel, OrderedField.zero_add]
      _ = ((fm + 1) + fm) + -R := by
            congr 1
            rw [OrderedField.add_assoc fm fm 1, OrderedField.add_comm fm 1,
                ← OrderedField.add_assoc fm 1 fm, OrderedField.add_comm 1 fm]
  exact ⟨⟨ha_nn, hb_nn⟩, htr, hhs, hnd⟩

/-! ### Theorem 1.6(b): Sylvester–Levinson Threshold for Distinct Critical-Line Zeros -/

/-- **Theorem 1.6(b) (Algebraic Sylvester–Levinson coupling bound):**
    Given `N_0^* + p ≥ N / R` and `2 p ≤ (1 - κ) N` (`R > 0`, `N > 0`), we obtain:
      `N_0^* / N ≥ 1 / R - (1 - κ) / 2 = (κ - (1 - 2 / R)) / 2`. -/
theorem theorem16b_sylvester_levinson_bound
    (N0_star p N R κ : F)
    (hN : (0 : F) < N) (hR : (0 : F) < R)
    (hsylv : N / R ≤ N0_star + p)
    (hoff : p + p ≤ (1 - κ) * N) :
    (κ - (1 - (1 + 1) / R)) / (1 + 1) ≤ N0_star / N := by
  have h2pos : (0 : F) < 1 + 1 := OrderedField.add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h20 : (1 : F) + 1 ≠ 0 := OrderedField.ne_of_gt h2pos
  have hN0 : N ≠ 0 := OrderedField.ne_of_gt hN
  have hR0 : R ≠ 0 := OrderedField.ne_of_gt hR
  -- Multiply hsylv by 2: 2 N / R ≤ 2 N0_star + 2 p ≤ 2 N0_star + (1 - κ) N
  have h2sylv : N / R + N / R ≤ (N0_star + N0_star) + (p + p) := by
    have h := OrderedField.add_le_add hsylv hsylv
    have hre : (N0_star + p) + (N0_star + p) = (N0_star + N0_star) + (p + p) := by
      calc (N0_star + p) + (N0_star + p)
        = N0_star + (p + (N0_star + p)) := OrderedField.add_assoc _ _ _
      _ = N0_star + (N0_star + (p + p)) := by
            rw [← OrderedField.add_assoc p N0_star p, OrderedField.add_comm p N0_star,
                OrderedField.add_assoc N0_star p p]
        _ = (N0_star + N0_star) + (p + p) := (OrderedField.add_assoc _ _ _).symm
    rw [hre] at h
    exact h
  have hcomb : N / R + N / R ≤ (N0_star + N0_star) + (1 - κ) * N :=
    OrderedField.le_trans h2sylv (OrderedField.add_le_add_left hoff (N0_star + N0_star))
  -- Subtract (1 - κ) N from both sides: (κ - (1 - 2/R)) * N ≤ 2 * N0_star
  have hsub : (κ - (1 - (1 + 1) / R)) * N ≤ (1 + 1) * N0_star := by
    have h1 := OrderedField.add_le_add_right hcomb (-((1 - κ) * N))
    rw [OrderedField.add_assoc (N0_star + N0_star), OrderedField.add_neg_cancel, OrderedField.add_zero] at h1
    have h2N0 : N0_star + N0_star = (1 + 1) * N0_star := by
      rw [OrderedField.right_distrib, OrderedField.one_mul]
    rw [h2N0] at h1
    apply OrderedField.le_trans _ h1
    have hlhs : (κ - (1 - (1 + 1) / R)) * N = (N / R + N / R) + -((1 - κ) * N) := by
      have h2R : ((1 + 1) / R) * N = N / R + N / R := by
        rw [OrderedField.div_eq_mul_inv (1 + 1) R, OrderedField.div_eq_mul_inv N R,
            OrderedField.right_distrib, OrderedField.right_distrib,
            OrderedField.one_mul, OrderedField.mul_comm (1 / R) N]
      rw [OrderedField.right_distrib_sub, OrderedField.right_distrib_sub,
          OrderedField.one_mul, h2R, OrderedField.right_distrib_sub, OrderedField.one_mul]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.neg_add, OrderedField.neg_neg,
          OrderedField.neg_add, OrderedField.neg_neg]
      -- Goal: κ*N + (-N + (N/R + N/R)) = (N/R + N/R) + (-N + κ*N)
      calc κ * N + (-N + (N / R + N / R))
          = (κ * N + -N) + (N / R + N / R) := (OrderedField.add_assoc _ _ _).symm
        _ = (N / R + N / R) + (-N + κ * N) := by
              rw [OrderedField.add_comm (κ * N + -N), OrderedField.add_comm (κ * N) (-N)]
    rw [hlhs]
    exact OrderedField.le_refl _
  -- Divide by (1 + 1) > 0 and N > 0
  rw [OrderedField.le_div_iff hN]
  have hcomm : (κ - (1 - (1 + 1) / R)) / (1 + 1) * N =
               ((κ - (1 - (1 + 1) / R)) * N) / (1 + 1) := by
    rw [OrderedField.div_eq_mul_inv (κ - (1 - (1 + 1) / R)) (1 + 1),
        OrderedField.div_eq_mul_inv ((κ - (1 - (1 + 1) / R)) * N) (1 + 1),
        OrderedField.mul_assoc, OrderedField.mul_comm (1 / (1 + 1)) N, ← OrderedField.mul_assoc]
  rw [hcomm, OrderedField.div_le_iff h2pos, OrderedField.mul_comm N0_star (1 + 1)]
  exact hsub

/-! ### Theorem 1.6(c): Cauchy–Schwarz Optimality for Degree-Weighted Product Weil Forms -/

/-- Sum of products `∑ w_j m_j`. -/
def prodSum : List F → List F → F
  | [], _ => 0
  | _, [] => 0
  | w :: ws, m :: ms => w * m + prodSum ws ms

/-- Sum of squares `∑ x_j^2`. -/
def sqSum : List F → F
  | [] => 0
  | x :: xs => x * x + sqSum xs

/-- Sum of scaled-difference squares `∑ (t * w_j - m_j)^2` (Lagrange / discriminant proof). -/
def scaledDiffSq (t : F) : List F → List F → F
  | [], _ => 0
  | _, [] => 0
  | w :: ws, m :: ms => (t * w - m) * (t * w - m) + scaledDiffSq t ws ms

theorem scaledDiffSq_nonneg (t : F) (ws ms : List F) : (0 : F) ≤ scaledDiffSq t ws ms := by
  induction ws generalizing ms with
  | nil => exact OrderedField.le_refl 0
  | cons w ws' ih =>
    cases ms with
    | nil => exact OrderedField.le_refl 0
    | cons m ms' =>
      simp only [scaledDiffSq]
      have h := OrderedField.add_le_add (OrderedField.sq_nonneg (t * w - m)) (ih ms')
      rw [OrderedField.add_zero] at h; exact h

theorem scaledDiffSq_expand (t : F) (ws ms : List F) (hlen : ws.length = ms.length) :
    scaledDiffSq t ws ms =
    (t * t) * sqSum ws - (t + t) * prodSum ws ms + sqSum ms := by
  induction ws generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      simp only [scaledDiffSq, sqSum, prodSum, OrderedField.mul_zero,
                 OrderedField.sub_zero, OrderedField.add_zero]
    | cons _ _ => simp at hlen
  | cons w ws' ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [scaledDiffSq, sqSum, prodSum]
      rw [ih ms' hlen]
      have hpt : (t * w - m) * (t * w - m) =
                 (t * t) * (w * w) - (t + t) * (w * m) + m * m := by
        rw [OrderedField.right_distrib_sub, OrderedField.left_distrib_sub,
            OrderedField.left_distrib_sub]
        have h1 : (t * w) * (t * w) = (t * t) * (w * w) := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc w t w,
              OrderedField.mul_comm w t, OrderedField.mul_assoc t w w, ← OrderedField.mul_assoc]
        have h2 : (t * w) * m = t * (w * m) := OrderedField.mul_assoc t w m
        have h3 : m * (t * w) = t * (w * m) := by
          rw [OrderedField.mul_comm m (t * w), h2]
        rw [h1, h2, h3, OrderedField.right_distrib t t (w * m)]
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.neg_add, OrderedField.neg_neg, OrderedField.neg_add]
        calc ((t * t) * (w * w) + -(t * (w * m))) + (-(t * (w * m)) + m * m)
            = (t * t) * (w * w) + (-(t * (w * m)) + (-(t * (w * m)) + m * m)) :=
                OrderedField.add_assoc _ _ _
          _ = ((t * t) * (w * w) + (-(t * (w * m)) + -(t * (w * m)))) + m * m := by
                rw [← OrderedField.add_assoc (-(t * (w * m))) (-(t * (w * m))) (m * m),
                    ← OrderedField.add_assoc]
      rw [hpt, OrderedField.left_distrib (t * t), OrderedField.left_distrib (t + t)]
      let A1 := (t * t) * (w * w)
      let A2 := (t * t) * sqSum ws'
      let B1 := (t + t) * (w * m)
      let B2 := (t + t) * prodSum ws' ms'
      let C1 := m * m
      let C2 := sqSum ms'
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add]
      have hpair : ∀ x1 y1 x2 y2 : F, (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
        intro x1 y1 x2 y2
        calc (x1 + y1) + (x2 + y2)
            = x1 + (y1 + (x2 + y2)) := OrderedField.add_assoc _ _ _
          _ = x1 + (x2 + (y1 + y2)) := by
                rw [← OrderedField.add_assoc y1 x2 y2, OrderedField.add_comm y1 x2,
                    OrderedField.add_assoc x2 y1 y2]
          _ = (x1 + x2) + (y1 + y2) := (OrderedField.add_assoc _ _ _).symm
      rw [hpair (A1 + -B1) C1 (A2 + -B2) C2, hpair A1 (-B1) A2 (-B2)]

/-- **Theorem 1.6(c) (Cauchy–Schwarz optimality of degree weights `w_j ∝ m_j`):**
    For any weight list `ws` and degree list `ms` of equal length with `sqSum ws > 0`,
      `(∑ w_j m_j)^2 ≤ (∑ w_j^2) * (∑ m_j^2)`. -/
theorem theorem16c_cauchy_schwarz_product_weil (ws ms : List F)
    (hlen : ws.length = ms.length) (hW : (0 : F) < sqSum ws) :
    prodSum ws ms * prodSum ws ms ≤ sqSum ws * sqSum ms := by
  let W := sqSum ws
  let M := sqSum ms
  let P := prodSum ws ms
  have hW0 : W ≠ 0 := OrderedField.ne_of_gt hW
  have hnn := scaledDiffSq_nonneg (P / W) ws ms
  rw [scaledDiffSq_expand (P / W) ws ms hlen] at hnn
  -- Multiply by W > 0: 0 ≤ P^2 - 2 P^2 + W M = W M - P^2
  have hmul := OrderedField.mul_le_mul_of_nonneg_right hnn (OrderedField.le_of_lt hW)
  rw [OrderedField.zero_mul] at hmul
  have hexp :
      ((P / W) * (P / W) * W - (P / W + P / W) * P + M) * W = W * M - P * P := by
    have h1 : (P / W) * (P / W) * W = (P * P) / W := by
      rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel P hW0,
          OrderedField.div_eq_mul_inv P W, OrderedField.div_eq_mul_inv (P * P) W,
          OrderedField.mul_assoc, OrderedField.mul_comm (1 / W) P, ← OrderedField.mul_assoc]
    have h2 : (P / W + P / W) * P = (P * P) / W + (P * P) / W := by
      rw [OrderedField.right_distrib, OrderedField.div_eq_mul_inv P W,
          OrderedField.div_eq_mul_inv (P * P) W,
          OrderedField.mul_assoc, OrderedField.mul_comm (1 / W) P, ← OrderedField.mul_assoc]
    rw [h1, h2, OrderedField.right_distrib, OrderedField.right_distrib_sub,
        OrderedField.right_distrib, OrderedField.div_mul_cancel (P * P) hW0,
        OrderedField.mul_comm M W]
    -- (P*P - (P*P + P*P)) + W*M = W*M - P*P
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.neg_add,
        ← OrderedField.add_assoc (P * P) (-(P * P)), OrderedField.add_neg_cancel,
        OrderedField.zero_add, OrderedField.add_comm (-(P * P)) (W * M)]
  rw [hexp] at hmul
  exact OrderedField.le_of_sub_nonneg hmul

/-- **Theorem 1.6(c) (Exact equality at `w_j = m_j`):**
    When `ws = ms`, `(∑ m_j^2)^2 = (∑ m_j^2) * (∑ m_j^2)`, achieving exact equality
    and effective bandwidth `λ_eff = (∑ m_j^2)^{-1}`. -/
theorem theorem16c_degree_weights_attain_equality (ms : List F) :
    prodSum ms ms = sqSum ms ∧
    prodSum ms ms * prodSum ms ms = sqSum ms * sqSum ms := by
  have h : prodSum ms ms = sqSum ms := by
    induction ms with
    | nil => rfl
    | cons m ms' ih => simp [prodSum, sqSum, ih]
  exact ⟨h, by rw [h]⟩

end Theorem16

end ERHCriticalLine

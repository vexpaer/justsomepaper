/-
  PTRTStability/RestState.lean
  Theorem 1: D⁻¹-unitarity of the D2Q9 streaming operator Ã(k),
  exact ghost-mode coupling Ã_GG(k) = (1/9)(2 cos k_x + 1)(2 cos k_y + 1) ∈ [-1/3, 1]
  (refuting §2.7.4's claim that |Ã_GG| can exceed 1),
  rest-state D⁻¹-contractivity of L_P-TRT for (ω1, ω2) ∈ [0, 2]²,
  and exact z = 1 eigenvalue at k = 0 (rest-state degeneracy of Remark 2.8).
-/


import PTRTStability.Algebra
import PTRTStability.D2Q9Basis
import PTRTStability.QRatField
import PTRTStability.SteinLyapunov


namespace PTRTStability


section SymbolicRestState
variable {K : Type} [OrderedField K]


private theorem one_pos_K : (0 : K) < 1 := by
  have h01 : (0 : K) ≤ 1 := by have := sq_nonneg (1 : K); rwa [OrderedField.one_mul] at this
  rw [OrderedField.lt_iff_le_not_le]
  exact ⟨h01, fun h10 => OrderedField.zero_ne_one (OrderedField.le_antisymm 0 1 h01 h10)⟩


private theorem sub_add_cancel_K (a b : K) : a - b + b = a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_comm (-b) b,
      OrderedField.add_neg_cancel, add_zero]


private theorem le_of_sub_nonneg_K (a b : K) (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := OrderedField.add_le_add_left 0 (b - a) a h
  rw [add_zero, OrderedField.add_comm a (b - a), sub_add_cancel_K] at h1
  exact h1


private theorem sub_nonneg_of_le_K (a b : K) (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := OrderedField.add_le_add_left a b (-a) h
  rw [OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel,
      OrderedField.add_comm (-a) b, ← OrderedField.sub_eq_add_neg] at h1
  exact h1


private theorem cancel_add_neg_K (a b : K) : a + (b + -b) = a := by
  rw [OrderedField.add_neg_cancel, add_zero]


/-- Unit-circle bound: if `c^2 + s^2 = 1` in `OrderedField K`, then `-1 ≤ c ∧ c ≤ 1`. -/
theorem unit_circle_re_bounds (c s : K) (h : c * c + s * s = 1) :
    -(1 : K) ≤ c ∧ c ≤ 1 := by
  have hc2_le : c * c ≤ 1 := by
    have hs2 : 0 ≤ s * s := sq_nonneg s
    have h1 := OrderedField.add_le_add_left 0 (s * s) (c * c) hs2
    rw [add_zero, h] at h1
    exact h1
  have bound_pos : ∀ x : K, x * x ≤ 1 → x ≤ 1 := by
    intro x hx2
    rcases OrderedField.le_total x 1 with hle | hgt
    · exact hle
    · have h1_nn : (0 : K) ≤ 1 := le_of_lt 0 1 one_pos_K
      have hx_nn : (0 : K) ≤ x := OrderedField.le_trans 0 1 x h1_nn hgt
      have hdiff : 0 ≤ x - 1 := sub_nonneg_of_le_K 1 x hgt
      have hmul := OrderedField.mul_nonneg (x - 1) (x + 1) hdiff (add_nonneg x 1 hx_nn h1_nn)
      have hid : (x - 1) * (x + 1) = x * x - 1 := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          mul_one, OrderedField.one_mul, neg_mul]
        have hstep : x * x + -x + (x + -(1 : K)) = (x * x + -(1 : K)) + (x + -x) := by ac_rfl
        rw [hstep, cancel_add_neg_K]
      rw [hid] at hmul
      have h1_le_x2 : 1 ≤ x * x := le_of_sub_nonneg_K 1 (x * x) hmul
      have hx2_eq : x * x = 1 := OrderedField.le_antisymm _ _ hx2 h1_le_x2
      have hxp1_pos : (0 : K) < x + 1 := by
        have := add_pos_of_pos_of_nonneg (1 : K) x one_pos_K hx_nn
        rwa [OrderedField.add_comm] at this
      have hxp1_ne : x + 1 ≠ 0 := fun hz =>
        lt_irrefl (0 : K) (by rw [hz] at hxp1_pos; exact hxp1_pos)
      have hprod0 : (x - 1) * (x + 1) = 0 := by rw [hid, hx2_eq, sub_self]
      have hinv := OrderedField.mul_inv_cancel (x + 1) hxp1_ne
      have hxm1 : x - 1 = 0 := by
        have := congrArg (fun t => t * (1 / (x + 1))) hprod0
        rw [zero_mul, OrderedField.mul_assoc, hinv, mul_one] at this
        exact this
      have hx1 : x = 1 := by
        have := congrArg (fun t => t + 1) hxm1
        rw [OrderedField.zero_add, sub_add_cancel_K] at this
        exact this
      rw [hx1]; exact OrderedField.le_refl 1
  have h1_le : c ≤ 1 := bound_pos c hc2_le
  have hnc_le : -c ≤ 1 := bound_pos (-c) (by rwa [neg_mul, mul_neg, neg_neg])
  have hneg1_le_c : -(1 : K) ≤ c := by
    have hdiff := sub_nonneg_of_le_K (-c) 1 hnc_le
    have hdiff' : 0 ≤ c - -(1 : K) := by
      have : (1 : K) - -c = c - -(1 : K) := by
        simp only [OrderedField.sub_eq_add_neg, neg_neg, OrderedField.add_comm]
      rwa [← this]
    exact le_of_sub_nonneg_K (-(1 : K)) c hdiff'
  exact ⟨hneg1_le_c, h1_le⟩


/-- Symbolic proof over any `[OrderedField K]` that if `cx^2 + sx^2 = 1` and `cy^2 + sy^2 = 1`,
    then `-(1/3) ≤ ((2*cx + 1)*(2*cy + 1))/9 ≤ 1`. -/
theorem ghost_coupling_symbolic_bounds
    (cx sx cy sy : K)
    (hx : cx * cx + sx * sx = 1) (hy : cy * cy + sy * sy = 1)
    (nine : K) (hnine : nine = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    (three : K) (hthree : three = 1 + 1 + 1)
    (two : K) (htwo : two = 1 + 1)
    (hnine_pos : (0 : K) < nine) :
    -(1 / three) ≤ ((two * cx + 1) * (two * cy + 1)) / nine ∧
    ((two * cx + 1) * (two * cy + 1)) / nine ≤ 1 := by
  have hbx := unit_circle_re_bounds cx sx hx
  have hby := unit_circle_re_bounds cy sy hy
  have h01 : (0 : K) ≤ 1 := le_of_lt 0 1 one_pos_K
  have htwo_nn : (0 : K) ≤ two := by rw [htwo]; exact add_nonneg 1 1 h01 h01
  have hthree_nn : (0 : K) ≤ three := by rw [hthree]; exact add_nonneg _ _ (add_nonneg _ _ h01 h01) h01
  have mk_range : ∀ c : K, -(1 : K) ≤ c ∧ c ≤ 1 → -(1 : K) ≤ two * c + 1 ∧ two * c + 1 ≤ three := by
    intro c ⟨hc1, hc2⟩
    constructor
    · have hd : 0 ≤ c + 1 := by
        have := sub_nonneg_of_le_K (-(1 : K)) c hc1
        rwa [OrderedField.sub_eq_add_neg, neg_neg] at this
      have hm := OrderedField.mul_nonneg two (c + 1) htwo_nn hd
      have heq : two * (c + 1) = (two * c + 1) - -(1 : K) := by
        rw [OrderedField.left_distrib, mul_one, OrderedField.sub_eq_add_neg, neg_neg, htwo]
        ac_rfl
      rw [heq] at hm
      exact le_of_sub_nonneg_K (-(1 : K)) (two * c + 1) hm
    · have hd : 0 ≤ 1 - c := sub_nonneg_of_le_K c 1 hc2
      have hm := OrderedField.mul_nonneg two (1 - c) htwo_nn hd
      have heq : two * (1 - c) = three - (two * c + 1) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_one, mul_neg, neg_add, htwo, hthree]
        have hstep : (1 + 1 + 1 : K) + (-((1 + 1) * c) + -(1 : K)) =
            ((1 + 1 : K) + -((1 + 1) * c)) + ((1 : K) + -(1 : K)) := by ac_rfl
        rw [hstep, cancel_add_neg_K]
      rw [heq] at hm
      exact le_of_sub_nonneg_K (two * c + 1) three hm
  have rx := mk_range cx hbx
  have ry := mk_range cy hby
  let u := two * cx + 1
  let v := two * cy + 1
  have hu1 : 0 ≤ u + 1 := by
    have := sub_nonneg_of_le_K (-(1 : K)) u rx.1
    rwa [OrderedField.sub_eq_add_neg, neg_neg] at this
  have hu3 : 0 ≤ three - u := sub_nonneg_of_le_K u three rx.2
  have hv1 : 0 ≤ v + 1 := by
    have := sub_nonneg_of_le_K (-(1 : K)) v ry.1
    rwa [OrderedField.sub_eq_add_neg, neg_neg] at this
  have hv3 : 0 ≤ three - v := sub_nonneg_of_le_K v three ry.2
  have hnine_eq : three * three = nine := by
    rw [hthree, hnine, OrderedField.left_distrib, right_distrib, right_distrib,
        OrderedField.one_mul, mul_one]
    ac_rfl
  have hprod_bounds : -three ≤ u * v ∧ u * v ≤ nine := by
    constructor
    · rcases OrderedField.le_total 0 u with hu_nn | hu_np
      · have h1 := OrderedField.mul_nonneg u (v + 1) hu_nn hv1
        rw [OrderedField.left_distrib, mul_one] at h1
        have h3 := add_nonneg (three - u) (u * v + u) hu3 h1
        have heq : (three - u) + (u * v + u) = u * v - -three := by
          simp only [OrderedField.sub_eq_add_neg, neg_neg]
          have hstep : three + -u + (u * v + u) = (u * v + three) + (u + -u) := by ac_rfl
          rw [hstep, cancel_add_neg_K]
        rw [heq] at h3
        exact le_of_sub_nonneg_K (-three) (u * v) h3
      · have hnu : 0 ≤ -u := nonneg_of_neg_le_zero u hu_np
        have h1 := OrderedField.mul_nonneg (-u) (three - v) hnu hv3
        have hu1' : 0 ≤ 1 + u := by rwa [OrderedField.add_comm] at hu1
        have hm2 := OrderedField.mul_nonneg (1 + u) three hu1' hthree_nn
        have hsum := add_nonneg _ _ hm2 h1
        have heq : (1 + u) * three + (-u) * (three - v) = u * v - -three := by
          simp only [OrderedField.sub_eq_add_neg, neg_neg, right_distrib, OrderedField.one_mul,
            OrderedField.left_distrib, neg_mul, mul_neg]
          have hstep : three + u * three + (-(u * three) + u * v) =
              (u * v + three) + (u * three + -(u * three)) := by ac_rfl
          rw [hstep, cancel_add_neg_K]
        rw [heq] at hsum
        exact le_of_sub_nonneg_K (-three) (u * v) hsum
    · rcases OrderedField.le_total 0 u with hu_nn | hu_np
      · have h1 := OrderedField.mul_nonneg u (three - v) hu_nn hv3
        have h2 := OrderedField.mul_nonneg (three - u) three hu3 hthree_nn
        have hsum := add_nonneg _ _ h1 h2
        have heq : u * (three - v) + (three - u) * three = nine - u * v := by
          simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_neg, neg_mul]
          rw [← hnine_eq]
          have hstep : u * three + -(u * v) + (three * three + -(u * three)) =
              (three * three + -(u * v)) + (u * three + -(u * three)) := by ac_rfl
          rw [hstep, cancel_add_neg_K]
        rw [heq] at hsum
        exact le_of_sub_nonneg_K (u * v) nine hsum
      · have hnu : 0 ≤ -u := nonneg_of_neg_le_zero u hu_np
        have h1 := OrderedField.mul_nonneg (-u) (v + 1) hnu hv1
        have hnu_le : -u ≤ 1 := by
          have hdiff := sub_nonneg_of_le_K (-(1 : K)) u rx.1
          have : (u - -(1 : K)) = 1 - (-u) := by
            simp only [OrderedField.sub_eq_add_neg, neg_neg, OrderedField.add_comm]
          rw [this] at hdiff
          exact le_of_sub_nonneg_K (-u) 1 hdiff
        have hle1 : u * v ≤ -u := by
          rw [OrderedField.left_distrib, mul_one, neg_mul] at h1
          have h1' : 0 ≤ -u - u * v := by
            rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm]
            exact h1
          exact le_of_sub_nonneg_K (u * v) (-u) h1'
        have hnine_ge : 1 ≤ nine := by
          have h2 : (0 : K) ≤ 1 + 1 := add_nonneg _ _ h01 h01
          have h4 : (0 : K) ≤ 1 + 1 + (1 + 1) := add_nonneg _ _ h2 h2
          have h8 : (0 : K) ≤ 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
            have := add_nonneg _ _ h4 h4
            have heq : (1 + 1 + (1 + 1)) + (1 + 1 + (1 + 1)) = (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : K) := by ac_rfl
            rwa [heq] at this
          have h9 := OrderedField.add_le_add_left 0 (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 h8
          rw [add_zero] at h9
          rw [hnine]
          have : 1 + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : K) := by ac_rfl
          rwa [this] at h9
        exact OrderedField.le_trans _ _ _ hle1 (OrderedField.le_trans _ _ _ hnu_le hnine_ge)
  have hnine_ne : nine ≠ 0 := fun hz => lt_irrefl (0 : K) (by rw [hz] at hnine_pos; exact hnine_pos)
  have hinv_pos : (0 : K) < 1 / nine := by
    rw [OrderedField.lt_iff_le_not_le]
    rcases OrderedField.le_total 0 (1 / nine) with hge | hle
    · refine ⟨hge, ?_⟩
      intro hle0
      have h0 : 1 / nine = 0 := OrderedField.le_antisymm _ _ hle0 hge
      have hm := OrderedField.mul_inv_cancel nine hnine_ne
      rw [h0, mul_zero] at hm
      exact OrderedField.zero_ne_one hm
    · exfalso
      have hn : 0 ≤ -(1 / nine) := nonneg_of_neg_le_zero _ hle
      have hm := OrderedField.mul_nonneg nine (-(1 / nine)) (le_of_lt _ _ hnine_pos) hn
      rw [mul_neg, OrderedField.mul_inv_cancel nine hnine_ne] at hm
      have h10 : 1 ≤ (0 : K) := by
        have := OrderedField.add_le_add_left 0 (-(1 : K)) 1 hm
        rwa [add_zero, OrderedField.add_neg_cancel] at this
      exact OrderedField.zero_ne_one (OrderedField.le_antisymm 0 1 h01 h10)
  have hinv_nn : (0 : K) ≤ 1 / nine := le_of_lt _ _ hinv_pos
  have hthree_pos : (0 : K) < three := by rw [hthree]; exact add_pos _ _ (add_pos _ _ one_pos_K one_pos_K) one_pos_K
  have hthree_ne : three ≠ 0 := fun hz => lt_irrefl (0 : K) (by rw [hz] at hthree_pos; exact hthree_pos)
  constructor
  · have hdiff : 0 ≤ u * v + three := by
      have := sub_nonneg_of_le_K (-three) (u * v) hprod_bounds.1
      rwa [OrderedField.sub_eq_add_neg, neg_neg] at this
    have hm := OrderedField.mul_nonneg _ _ hdiff hinv_nn
    rw [right_distrib, ← OrderedField.div_eq_mul_inv] at hm
    have h39 : three * (1 / nine) = 1 / three := by
      have h3inv := OrderedField.mul_inv_cancel three hthree_ne
      have h9inv := OrderedField.mul_inv_cancel (three * three) (by rw [hnine_eq]; exact hnine_ne)
      have h1 : three * (three * (1 / (three * three))) = 1 := by
        rw [← OrderedField.mul_assoc, h9inv]
      have h2 := congrArg (fun x => x * (1 / three)) h1
      rw [OrderedField.one_mul, OrderedField.mul_comm three (three * (1 / (three * three))),
          OrderedField.mul_assoc, h3inv, mul_one] at h2
      rw [← hnine_eq]; exact h2
    rw [h39] at hm
    have h40 : u * v / nine + 1 / three = u * v / nine - -(1 / three) := by
      rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hm' : 0 ≤ u * v / nine - -(1 / three) := by
      rw [← h40]
      exact hm
    exact le_of_sub_nonneg_K (-(1 / three)) (u * v / nine) hm'
  · have hdiff : 0 ≤ nine - u * v := sub_nonneg_of_le_K (u * v) nine hprod_bounds.2
    have hm := OrderedField.mul_nonneg _ _ hdiff hinv_nn
    rw [OrderedField.sub_eq_add_neg, right_distrib, neg_mul,
        OrderedField.mul_inv_cancel nine hnine_ne, ← OrderedField.div_eq_mul_inv,
        ← OrderedField.sub_eq_add_neg] at hm
    exact le_of_sub_nonneg_K (u * v / nine) 1 hm


end SymbolicRestState


/-! ## Exact Rational Ghost-Mode Formula & Rest-State Verification -/


def c9_x (j : Fin 9) : Int :=
  match j.val with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 1 | 6 => -1 | 7 => -1 | _ => 1


def c9_y (j : Fin 9) : Int :=
  match j.val with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => 1 | 6 => 1 | 7 => -1 | _ => -1


def phasePow (ex : CQRat) (p : Int) : CQRat :=
  if p == 0 then 1
  else if p == 1 then ex
  else ex.conj


def M_cq : CQMat 9 := fun i j => Cx.ofReal (M_mat i j)
def Minv_cq : CQMat 9 := fun i j => Cx.ofReal (Minv_mat i j)


/-- Exact streaming operator in moment space `Ã(k) = M S(k) M⁻¹` in single-sum form. -/
def A_tilde_q (ex ey : CQRat) : CQMat 9 :=
  fun i j => finSum 9 (fun k => M_cq i k * (phasePow ex (c9_x k) * phasePow ey (c9_y k)) * Minv_cq k j)


/-- Exact ghost-mode coupling coefficients: `M_{8,k} * (M⁻¹)_{k,8} = 1/9` for all `k = 0..8`. -/
theorem ghost_mode_weights :
    ∀ k : Fin 9, M_mat ⟨8, by omega⟩ k * Minv_mat k ⟨8, by omega⟩ = QRat.mk' 1 9 := by
  decide


/-- Exact `D⁻¹` diagonal entries: `D⁻¹ = diag(1, 3, 3, 9/2, 9/2, 9, 27/2, 27/2, 81/4)`. -/
def Dinv9 (i : Fin 9) : QRat := QRat.inv (D9 i)
def winv9 (i : Fin 9) : QRat := QRat.inv (w9 i)


theorem D9_mul_Dinv9 : ∀ i : Fin 9, D9 i * Dinv9 i = 1 := by decide
theorem w9_mul_winv9 : ∀ i : Fin 9, w9 i * winv9 i = 1 := by decide


/-- Exact weighted duality `(M⁻¹)ᵀ W⁻¹ M⁻¹ = D⁻¹`. -/
theorem Minv_T_Winv_Minv_eq_Dinv : ∀ i j : Fin 9,
    finSum 9 (fun k => Minv_mat k i * winv9 k * Minv_mat k j) =
      (if i == j then Dinv9 i else 0) := by
  decide


/-- Rest-state collision matrix `C_P-TRT(ω1, ω2)` on all 9 moments (ghost mode 8 set to 0). -/
def C_ptrt_rest_q (w1 w2 : QRat) : CQMat 9 :=
  fun i j =>
    if i == j then
      match i.val with
      | 0 => 1 | 1 => 1 | 2 => 1
      | 3 => Cx.ofReal (1 - w1) | 4 => Cx.ofReal (1 - w1) | 5 => Cx.ofReal (1 - w1)
      | 6 => Cx.ofReal (1 - w2) | 7 => Cx.ofReal (1 - w2)
      | _ => 0
    else 0


def L_ptrt_rest_q (ex ey : CQRat) (w1 w2 : QRat) : CQMat 9 :=
  cqmatMul (C_ptrt_rest_q w1 w2) (A_tilde_q ex ey)


/-- Exact ghost-mode coupling `Ã_GG = (1/9)(2*cx + 1)(2*cy + 1)` at representative wavevectors. -/
theorem ghost_coupling_at_0_0 :
    A_tilde_q ⟨1, 0⟩ ⟨1, 0⟩ ⟨8, by omega⟩ ⟨8, by omega⟩ = Cx.ofReal 1 := by decide


theorem ghost_coupling_at_pi_0 :
    A_tilde_q ⟨-1, 0⟩ ⟨1, 0⟩ ⟨8, by omega⟩ ⟨8, by omega⟩ = Cx.ofReal (QRat.mk' (-1) 3) := by decide


theorem ghost_coupling_at_pi_pi :
    A_tilde_q ⟨-1, 0⟩ ⟨-1, 0⟩ ⟨8, by omega⟩ ⟨8, by omega⟩ = Cx.ofReal (QRat.mk' 1 9) := by decide


theorem ghost_coupling_at_pi2_pi2 :
    A_tilde_q ⟨0, 1⟩ ⟨0, 1⟩ ⟨8, by omega⟩ ⟨8, by omega⟩ = Cx.ofReal (QRat.mk' 1 9) := by decide


theorem ghost_coupling_at_345_0 :
    A_tilde_q ⟨QRat.mk' (-3) 5, QRat.mk' 4 5⟩ ⟨1, 0⟩ ⟨8, by omega⟩ ⟨8, by omega⟩ =
      Cx.ofReal (QRat.mk' (-1) 15) := by decide


theorem A_tilde_0_0_col0 :
    ∀ i : Fin 9, A_tilde_q ⟨1, 0⟩ ⟨1, 0⟩ i ⟨0, by omega⟩ =
      (if i == ⟨0, by omega⟩ then 1 else 0) := by
  decide


private theorem qrat_mul_zero (a : QRat) : a * 0 = 0 := by
  change QRat.mul a ⟨0, 1, Nat.zero_lt_one⟩ = ⟨0, 1, Nat.zero_lt_one⟩
  simp [QRat.mul, QRat.norm]


private theorem qrat_zero_mul (a : QRat) : 0 * a = 0 := by
  change QRat.mul ⟨0, 1, Nat.zero_lt_one⟩ a = ⟨0, 1, Nat.zero_lt_one⟩
  simp [QRat.mul, QRat.norm]


private theorem cqrat_mul_zero (a : CQRat) : a * 0 = 0 := by
  apply Cx.ext
  · change a.re * 0 - a.im * 0 = 0
    rw [qrat_mul_zero, qrat_mul_zero]; decide
  · change a.re * 0 + a.im * 0 = 0
    rw [qrat_mul_zero, qrat_mul_zero]; decide


/-- At `k = (0, 0)`, `L_P-TRT e_0 = e_0` for all `ω1, ω2` (exact `z = 1` eigenvalue,
    proving rest-state Remark 2.8 is identically degenerate with `max |z| = 1`). -/
theorem rest_state_e0_fixed (w1 w2 : QRat) :
    ∀ i : Fin 9, L_ptrt_rest_q ⟨1, 0⟩ ⟨1, 0⟩ w1 w2 i ⟨0, by omega⟩ =
      (if i == ⟨0, by omega⟩ then 1 else 0) := by
  intro i
  simp only [L_ptrt_rest_q, cqmatMul, finSum, A_tilde_0_0_col0]
  dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
  have h1 : ∀ k : Fin 9, k.val ≠ 0 →
      C_ptrt_rest_q w1 w2 i k * (if k == ⟨0, by omega⟩ then (1 : CQRat) else 0) = 0 := by
    intro k hk
    have hne : (k == ⟨0, by omega⟩) = false := by
      cases k with | mk kv hk' => simp [BEq.beq, hk]
    rw [hne]; exact cqrat_mul_zero _
  rw [h1 ⟨1, by omega⟩ (by decide), h1 ⟨2, by omega⟩ (by decide),
      h1 ⟨3, by omega⟩ (by decide), h1 ⟨4, by omega⟩ (by decide),
      h1 ⟨5, by omega⟩ (by decide), h1 ⟨6, by omega⟩ (by decide),
      h1 ⟨7, by omega⟩ (by decide), h1 ⟨8, by omega⟩ (by decide)]
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => simp [C_ptrt_rest_q]; decide
  | 1 => simp [C_ptrt_rest_q]; decide
  | 2 => simp [C_ptrt_rest_q]; decide
  | 3 => simp [C_ptrt_rest_q]; decide
  | 4 => simp [C_ptrt_rest_q]; decide
  | 5 => simp [C_ptrt_rest_q]; decide
  | 6 => simp [C_ptrt_rest_q]; decide
  | 7 => simp [C_ptrt_rest_q]; decide
  | 8 => simp [C_ptrt_rest_q]; decide


def A_tilde_pi2_tbl : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.mk' (4) 9)
  | 0, 1 => ⟨0, QRat.mk' (2) 3⟩
  | 0, 2 => ⟨0, QRat.mk' (2) 3⟩
  | 0, 3 => Cx.ofReal (QRat.mk' (-2) 3)
  | 0, 4 => Cx.ofReal (QRat.mk' (-2) 3)
  | 0, 5 => Cx.ofReal (QRat.ofInt (-1))
  | 0, 6 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 7 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 8 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, QRat.mk' (2) 9⟩
  | 1, 2 => Cx.ofReal (QRat.mk' (-1) 3)
  | 1, 3 => ⟨0, QRat.mk' (2) 3⟩
  | 1, 4 => ⟨0, QRat.mk' (-1) 3⟩
  | 1, 7 => Cx.ofReal (QRat.ofInt (-1))
  | 1, 8 => ⟨0, QRat.ofInt (-1)⟩
  | 2, 0 => ⟨0, QRat.mk' (2) 9⟩
  | 2, 1 => Cx.ofReal (QRat.mk' (-1) 3)
  | 2, 3 => ⟨0, QRat.mk' (-1) 3⟩
  | 2, 4 => ⟨0, QRat.mk' (2) 3⟩
  | 2, 6 => Cx.ofReal (QRat.ofInt (-1))
  | 2, 8 => ⟨0, QRat.ofInt (-1)⟩
  | 3, 0 => Cx.ofReal (QRat.mk' (-4) 27)
  | 3, 1 => ⟨0, QRat.mk' (4) 9⟩
  | 3, 2 => ⟨0, QRat.mk' (-2) 9⟩
  | 3, 3 => Cx.ofReal (QRat.mk' (2) 9)
  | 3, 4 => Cx.ofReal (QRat.mk' (2) 9)
  | 3, 5 => Cx.ofReal (QRat.mk' (-2) 3)
  | 3, 6 => ⟨0, QRat.mk' (-2) 3⟩
  | 3, 7 => ⟨0, QRat.mk' (1) 3⟩
  | 3, 8 => Cx.ofReal (QRat.mk' (-1) 3)
  | 4, 0 => Cx.ofReal (QRat.mk' (-4) 27)
  | 4, 1 => ⟨0, QRat.mk' (-2) 9⟩
  | 4, 2 => ⟨0, QRat.mk' (4) 9⟩
  | 4, 3 => Cx.ofReal (QRat.mk' (2) 9)
  | 4, 4 => Cx.ofReal (QRat.mk' (2) 9)
  | 4, 5 => Cx.ofReal (QRat.mk' (-2) 3)
  | 4, 6 => ⟨0, QRat.mk' (1) 3⟩
  | 4, 7 => ⟨0, QRat.mk' (-2) 3⟩
  | 4, 8 => Cx.ofReal (QRat.mk' (-1) 3)
  | 5, 0 => Cx.ofReal (QRat.mk' (-1) 9)
  | 5, 3 => Cx.ofReal (QRat.mk' (-1) 3)
  | 5, 4 => Cx.ofReal (QRat.mk' (-1) 3)
  | 5, 8 => Cx.ofReal (QRat.ofInt (-1))
  | 6, 0 => ⟨0, QRat.mk' (-2) 27⟩
  | 6, 2 => Cx.ofReal (QRat.mk' (-2) 9)
  | 6, 3 => ⟨0, QRat.mk' (-2) 9⟩
  | 6, 4 => ⟨0, QRat.mk' (1) 9⟩
  | 6, 7 => Cx.ofReal (QRat.mk' (-2) 3)
  | 6, 8 => ⟨0, QRat.mk' (1) 3⟩
  | 7, 0 => ⟨0, QRat.mk' (-2) 27⟩
  | 7, 1 => Cx.ofReal (QRat.mk' (-2) 9)
  | 7, 3 => ⟨0, QRat.mk' (1) 9⟩
  | 7, 4 => ⟨0, QRat.mk' (-2) 9⟩
  | 7, 6 => Cx.ofReal (QRat.mk' (-2) 3)
  | 7, 8 => ⟨0, QRat.mk' (1) 3⟩
  | 8, 0 => Cx.ofReal (QRat.mk' (4) 81)
  | 8, 1 => ⟨0, QRat.mk' (-4) 27⟩
  | 8, 2 => ⟨0, QRat.mk' (-4) 27⟩
  | 8, 3 => Cx.ofReal (QRat.mk' (-2) 27)
  | 8, 4 => Cx.ofReal (QRat.mk' (-2) 27)
  | 8, 5 => Cx.ofReal (QRat.mk' (-4) 9)
  | 8, 6 => ⟨0, QRat.mk' (2) 9⟩
  | 8, 7 => ⟨0, QRat.mk' (2) 9⟩
  | 8, 8 => Cx.ofReal (QRat.mk' (1) 9)
  | _, _ => 0


def A_tilde_345_tbl : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.mk' (7) 15)
  | 0, 1 => ⟨0, QRat.mk' (4) 5⟩
  | 0, 3 => Cx.ofReal (QRat.mk' (-8) 5)
  | 1, 0 => ⟨0, QRat.mk' (4) 15⟩
  | 1, 1 => Cx.ofReal (QRat.mk' (-3) 5)
  | 1, 3 => ⟨0, QRat.mk' (4) 5⟩
  | 2, 2 => Cx.ofReal (QRat.mk' (7) 15)
  | 2, 5 => ⟨0, QRat.mk' (4) 5⟩
  | 2, 7 => Cx.ofReal (QRat.mk' (-8) 5)
  | 3, 0 => Cx.ofReal (QRat.mk' (-16) 45)
  | 3, 1 => ⟨0, QRat.mk' (8) 15⟩
  | 3, 3 => Cx.ofReal (QRat.mk' (-1) 15)
  | 4, 4 => Cx.ofReal (QRat.mk' (7) 15)
  | 4, 6 => ⟨0, QRat.mk' (4) 5⟩
  | 4, 8 => Cx.ofReal (QRat.mk' (-8) 5)
  | 5, 2 => ⟨0, QRat.mk' (4) 15⟩
  | 5, 5 => Cx.ofReal (QRat.mk' (-3) 5)
  | 5, 7 => ⟨0, QRat.mk' (4) 5⟩
  | 6, 4 => ⟨0, QRat.mk' (4) 15⟩
  | 6, 6 => Cx.ofReal (QRat.mk' (-3) 5)
  | 6, 8 => ⟨0, QRat.mk' (4) 5⟩
  | 7, 2 => Cx.ofReal (QRat.mk' (-16) 45)
  | 7, 5 => ⟨0, QRat.mk' (8) 15⟩
  | 7, 7 => Cx.ofReal (QRat.mk' (-1) 15)
  | 8, 4 => Cx.ofReal (QRat.mk' (-16) 45)
  | 8, 6 => ⟨0, QRat.mk' (8) 15⟩
  | 8, 8 => Cx.ofReal (QRat.mk' (-1) 15)
  | _, _ => 0


def DA_pi2_tbl : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.mk' (4) 9)
  | 0, 1 => ⟨0, QRat.mk' (2) 3⟩
  | 0, 2 => ⟨0, QRat.mk' (2) 3⟩
  | 0, 3 => Cx.ofReal (QRat.mk' (-2) 3)
  | 0, 4 => Cx.ofReal (QRat.mk' (-2) 3)
  | 0, 5 => Cx.ofReal (QRat.ofInt (-1))
  | 0, 6 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 7 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 8 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, QRat.mk' (2) 3⟩
  | 1, 2 => Cx.ofReal (QRat.ofInt (-1))
  | 1, 3 => ⟨0, QRat.ofInt (2)⟩
  | 1, 4 => ⟨0, QRat.ofInt (-1)⟩
  | 1, 7 => Cx.ofReal (QRat.ofInt (-3))
  | 1, 8 => ⟨0, QRat.ofInt (-3)⟩
  | 2, 0 => ⟨0, QRat.mk' (2) 3⟩
  | 2, 1 => Cx.ofReal (QRat.ofInt (-1))
  | 2, 3 => ⟨0, QRat.ofInt (-1)⟩
  | 2, 4 => ⟨0, QRat.ofInt (2)⟩
  | 2, 6 => Cx.ofReal (QRat.ofInt (-3))
  | 2, 8 => ⟨0, QRat.ofInt (-3)⟩
  | 3, 0 => Cx.ofReal (QRat.mk' (-2) 3)
  | 3, 1 => ⟨0, QRat.ofInt (2)⟩
  | 3, 2 => ⟨0, QRat.ofInt (-1)⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 3, 4 => Cx.ofReal (QRat.ofInt (1))
  | 3, 5 => Cx.ofReal (QRat.ofInt (-3))
  | 3, 6 => ⟨0, QRat.ofInt (-3)⟩
  | 3, 7 => ⟨0, QRat.mk' (3) 2⟩
  | 3, 8 => Cx.ofReal (QRat.mk' (-3) 2)
  | 4, 0 => Cx.ofReal (QRat.mk' (-2) 3)
  | 4, 1 => ⟨0, QRat.ofInt (-1)⟩
  | 4, 2 => ⟨0, QRat.ofInt (2)⟩
  | 4, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | 4, 5 => Cx.ofReal (QRat.ofInt (-3))
  | 4, 6 => ⟨0, QRat.mk' (3) 2⟩
  | 4, 7 => ⟨0, QRat.ofInt (-3)⟩
  | 4, 8 => Cx.ofReal (QRat.mk' (-3) 2)
  | 5, 0 => Cx.ofReal (QRat.ofInt (-1))
  | 5, 3 => Cx.ofReal (QRat.ofInt (-3))
  | 5, 4 => Cx.ofReal (QRat.ofInt (-3))
  | 5, 8 => Cx.ofReal (QRat.ofInt (-9))
  | 6, 0 => ⟨0, QRat.ofInt (-1)⟩
  | 6, 2 => Cx.ofReal (QRat.ofInt (-3))
  | 6, 3 => ⟨0, QRat.ofInt (-3)⟩
  | 6, 4 => ⟨0, QRat.mk' (3) 2⟩
  | 6, 7 => Cx.ofReal (QRat.ofInt (-9))
  | 6, 8 => ⟨0, QRat.mk' (9) 2⟩
  | 7, 0 => ⟨0, QRat.ofInt (-1)⟩
  | 7, 1 => Cx.ofReal (QRat.ofInt (-3))
  | 7, 3 => ⟨0, QRat.mk' (3) 2⟩
  | 7, 4 => ⟨0, QRat.ofInt (-3)⟩
  | 7, 6 => Cx.ofReal (QRat.ofInt (-9))
  | 7, 8 => ⟨0, QRat.mk' (9) 2⟩
  | 8, 0 => Cx.ofReal (QRat.ofInt (1))
  | 8, 1 => ⟨0, QRat.ofInt (-3)⟩
  | 8, 2 => ⟨0, QRat.ofInt (-3)⟩
  | 8, 3 => Cx.ofReal (QRat.mk' (-3) 2)
  | 8, 4 => Cx.ofReal (QRat.mk' (-3) 2)
  | 8, 5 => Cx.ofReal (QRat.ofInt (-9))
  | 8, 6 => ⟨0, QRat.mk' (9) 2⟩
  | 8, 7 => ⟨0, QRat.mk' (9) 2⟩
  | 8, 8 => Cx.ofReal (QRat.mk' (9) 4)
  | _, _ => 0


def DA_345_tbl : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.mk' (7) 15)
  | 0, 1 => ⟨0, QRat.mk' (4) 5⟩
  | 0, 3 => Cx.ofReal (QRat.mk' (-8) 5)
  | 1, 0 => ⟨0, QRat.mk' (4) 5⟩
  | 1, 1 => Cx.ofReal (QRat.mk' (-9) 5)
  | 1, 3 => ⟨0, QRat.mk' (12) 5⟩
  | 2, 2 => Cx.ofReal (QRat.mk' (7) 5)
  | 2, 5 => ⟨0, QRat.mk' (12) 5⟩
  | 2, 7 => Cx.ofReal (QRat.mk' (-24) 5)
  | 3, 0 => Cx.ofReal (QRat.mk' (-8) 5)
  | 3, 1 => ⟨0, QRat.mk' (12) 5⟩
  | 3, 3 => Cx.ofReal (QRat.mk' (-3) 10)
  | 4, 4 => Cx.ofReal (QRat.mk' (21) 10)
  | 4, 6 => ⟨0, QRat.mk' (18) 5⟩
  | 4, 8 => Cx.ofReal (QRat.mk' (-36) 5)
  | 5, 2 => ⟨0, QRat.mk' (12) 5⟩
  | 5, 5 => Cx.ofReal (QRat.mk' (-27) 5)
  | 5, 7 => ⟨0, QRat.mk' (36) 5⟩
  | 6, 4 => ⟨0, QRat.mk' (18) 5⟩
  | 6, 6 => Cx.ofReal (QRat.mk' (-81) 10)
  | 6, 8 => ⟨0, QRat.mk' (54) 5⟩
  | 7, 2 => Cx.ofReal (QRat.mk' (-24) 5)
  | 7, 5 => ⟨0, QRat.mk' (36) 5⟩
  | 7, 7 => Cx.ofReal (QRat.mk' (-9) 10)
  | 8, 4 => Cx.ofReal (QRat.mk' (-36) 5)
  | 8, 6 => ⟨0, QRat.mk' (54) 5⟩
  | 8, 8 => Cx.ofReal (QRat.mk' (-27) 20)
  | _, _ => 0


def Dinv9_cq : CQMat 9 := fun i j => if i == j then Cx.ofReal (Dinv9 i) else 0


set_option maxRecDepth 200000 in
theorem A_tilde_pi2_eq_tbl :
    ∀ i j : Fin 9, A_tilde_q ⟨0, 1⟩ ⟨0, 1⟩ i j = A_tilde_pi2_tbl i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


set_option maxRecDepth 200000 in
theorem A_tilde_345_eq_tbl :
    ∀ i j : Fin 9,
      A_tilde_q ⟨QRat.mk' (-3) 5, QRat.mk' 4 5⟩ ⟨1, 0⟩ i j = A_tilde_345_tbl i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


theorem DA_pi2_eq_tbl :
    ∀ i j : Fin 9, cqmatMul Dinv9_cq A_tilde_pi2_tbl i j = DA_pi2_tbl i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


theorem DA_345_eq_tbl :
    ∀ i j : Fin 9, cqmatMul Dinv9_cq A_tilde_345_tbl i j = DA_345_tbl i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


/-- Rest-state `D⁻¹`-unitarity of `Ã` at `(π/2, π/2)` and `(-3/5, 4/5)`: `Ã^* D⁻¹ Ã = D⁻¹`. -/
theorem A_tilde_Dinv_unitary_pi2 :
    ∀ i j : Fin 9,
      cqmatMul (cqmatConjT A_tilde_pi2_tbl) DA_pi2_tbl i j = Dinv9_cq i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


theorem A_tilde_Dinv_unitary_345 :
    ∀ i j : Fin 9,
      cqmatMul (cqmatConjT A_tilde_345_tbl) DA_345_tbl i j = Dinv9_cq i j := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => revert j; decide +revert
  | 1 => revert j; decide +revert
  | 2 => revert j; decide +revert
  | 3 => revert j; decide +revert
  | 4 => revert j; decide +revert
  | 5 => revert j; decide +revert
  | 6 => revert j; decide +revert
  | 7 => revert j; decide +revert
  | 8 => revert j; decide +revert


end PTRTStability
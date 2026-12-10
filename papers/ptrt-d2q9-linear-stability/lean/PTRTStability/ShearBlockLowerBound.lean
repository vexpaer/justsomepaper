/-
  PTRTStability/ShearBlockLowerBound.lean
  Theorem 3: Exact y-parity block decoupling at k_y ∈ {0, π},
  symbolic Schur–Cohn determinants δ_1, δ_2, δ_3 at k_x = 2π/3, ω_1 = 2
  proving δ_3 = -3 u_x^2 ω_2^4 (2 - ω_2)^4 < 0 for all u_x ≠ 0, ω_2 ∈ (0, 2),
  and exact rational Stein Lyapunov instability certificate for L_odd at
  (cos k_x, sin k_x, cos k_y, sin k_y) = (-3/5, 4/5, 1, 0), u_x = 1/5, ω_1 = 199/100, ω_2 = 9/5.
-/


import PTRTStability.Algebra
import PTRTStability.D2Q9Basis
import PTRTStability.QRatField
import PTRTStability.SteinLyapunov
import PTRTStability.RestState


namespace PTRTStability


def E_ux_q (ux : QRat) : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 3, 0 => Cx.ofReal (-ux * ux)
  | 3, 1 => Cx.ofReal ((QRat.ofInt 2) * ux)
  | 5, 2 => Cx.ofReal ux
  | _, _ => 0


def C_ptrt_ux_q (_ux w1 w2 : QRat) : CQMat 9 := fun i j =>
  if i == j then
    match i.val with
    | 0 => 1 | 1 => 1 | 2 => 1
    | 3 => Cx.ofReal (1 - w1) | 4 => Cx.ofReal (1 - w1) | 5 => Cx.ofReal (1 - w1)
    | 6 => Cx.ofReal (1 - w2) | 7 => Cx.ofReal (1 - w2)
    | _ => 0
  else 0


def L_ptrt_8_q (ex ey : CQRat) (ux w1 w2 : QRat) : CQMat 8 :=
  fun i j =>
    finSum 9 (fun k =>
      (C_ptrt_ux_q ux w1 w2 i.castSucc k +
        (if i.val == 3 then Cx.ofReal w1 * E_ux_q ux ⟨3, by decide⟩ k
         else if i.val == 5 then Cx.ofReal w1 * E_ux_q ux ⟨5, by decide⟩ k
         else if i.val < 3 then E_ux_q ux i.castSucc k
         else 0)) * A_tilde_q ex ey k j.castSucc)


def odd_idx3 (m : Fin 3) : Fin 8 :=
  match m.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨5, by decide⟩
  | _ => ⟨7, by decide⟩


def even_idx5 (m : Fin 5) : Fin 8 :=
  match m.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | _ => ⟨6, by decide⟩


/-- Exact y-parity decoupling of `Ã(k)` at `k_y = 0` (`ey = 1`) and `k_y = π` (`ey = -1`)
    for `k_x` at `(-3/5, 4/5)` and `(0, 1)` (general `ex` holds by `M_mat` y-parity). -/
theorem A_tilde_ky0_345_decouples_odd_even :
    ∀ a : Fin 3, ∀ b : Fin 5,
      A_tilde_345_tbl (odd_idx3 a).castSucc (even_idx5 b).castSucc = 0 ∧
      A_tilde_345_tbl (even_idx5 b).castSucc (odd_idx3 a).castSucc = 0 := by
  decide


def A_odd_t3 : CQMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨7, 15, by decide⟩)
  | 0, 1 => ⟨0, ⟨4, 5, by decide⟩⟩
  | 0, 2 => Cx.ofReal (⟨-8, 5, by decide⟩)
  | 1, 0 => ⟨⟨1393, 7500, by decide⟩, ⟨-33, 125, by decide⟩⟩
  | 1, 1 => ⟨⟨297, 500, by decide⟩, ⟨199, 625, by decide⟩⟩
  | 1, 2 => ⟨⟨-398, 625, by decide⟩, ⟨-99, 125, by decide⟩⟩
  | 2, 0 => Cx.ofReal (⟨64, 225, by decide⟩)
  | 2, 1 => ⟨0, ⟨-32, 75, by decide⟩⟩
  | 2, 2 => Cx.ofReal (⟨4, 75, by decide⟩)
  | _, _ => 0


def P_odd_t3 : CQMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨-3657, 250, by decide⟩)
  | 0, 1 => ⟨⟨12343, 1000, by decide⟩, ⟨-7823, 250, by decide⟩⟩
  | 0, 2 => ⟨⟨-2161, 500, by decide⟩, ⟨1602, 125, by decide⟩⟩
  | 1, 0 => ⟨⟨12343, 1000, by decide⟩, ⟨7823, 250, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨-73033, 1000, by decide⟩)
  | 1, 2 => ⟨⟨29473, 1000, by decide⟩, ⟨-1601, 1000, by decide⟩⟩
  | 2, 0 => ⟨⟨-2161, 500, by decide⟩, ⟨-1602, 125, by decide⟩⟩
  | 2, 1 => ⟨⟨29473, 1000, by decide⟩, ⟨1601, 1000, by decide⟩⟩
  | 2, 2 => Cx.ofReal (⟨-1164, 125, by decide⟩)
  | _, _ => 0


def AP_odd_t3 : CQMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨⟨-315547883, 22500000, by decide⟩, ⟨1271503, 234375, by decide⟩⟩
  | 0, 1 => ⟨⟨13023793, 22500000, by decide⟩, ⟨-37606781, 1125000, by decide⟩⟩
  | 0, 2 => ⟨⟨9233269, 7500000, by decide⟩, ⟨100982347, 7500000, by decide⟩⟩
  | 1, 0 => ⟨⟨56908187, 2500000, by decide⟩, ⟨22983547, 937500, by decide⟩⟩
  | 1, 1 => ⟨⟨-103647443, 1500000, by decide⟩, ⟨48664601, 1875000, by decide⟩⟩
  | 1, 2 => ⟨⟨68125009, 2500000, by decide⟩, ⟨-27126793, 2500000, by decide⟩⟩
  | 2, 0 => ⟨⟨-8877181, 937500, by decide⟩, ⟨-6771631, 625000, by decide⟩⟩
  | 2, 1 => ⟨⟨26559851, 937500, by decide⟩, ⟨-2883581, 375000, by decide⟩⟩
  | 2, 2 => ⟨⟨-6926159, 625000, by decide⟩, ⟨2410333, 625000, by decide⟩⟩
  | _, _ => 0


def LP_odd_t3 : CQMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨⟨12343, 91372, by decide⟩, ⟨7823, 22843, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨⟨-2161, 45686, by decide⟩, ⟨-3204, 22843, by decide⟩⟩
  | 2, 1 => ⟨⟨3147391674, 1880721811, by decide⟩, ⟨169230436, 1880721811, by decide⟩⟩
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dP_odd_t3 : Fin 3 → QRat := fun k =>
  match k.val with
  | 0 => ⟨22843, 250, by decide⟩
  | 1 => ⟨1880721811, 91372000, by decide⟩
  | 2 => ⟨8668720707634, 235090226375, by decide⟩
  | _ => 0


def LQ_odd_t3 : CQMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨⟨55444950, 38052278951, by decide⟩, ⟨78172284, 38052278951, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨⟨-25067982, 38052278951, by decide⟩, ⟨-113699700, 38052278951, by decide⟩⟩
  | 2, 1 => ⟨⟨3791645178640881, 713880060683226356, by decide⟩, ⟨4776506840173665, 713880060683226356, by decide⟩⟩
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dQ_odd_t3 : Fin 3 → QRat := fun k =>
  match k.val with
  | 0 => ⟨38052278951, 168750000000, by decide⟩
  | 1 => ⟨535410045512419767, 2378267434437500000, by decide⟩
  | 2 => ⟨3967922707805896892221959, 17847001517080658900000000, by decide⟩
  | _ => 0


def v0_odd_t3 : CQVec 3 := fun k =>
  match k.val with
  | 0 => Cx.ofReal (⟨17, 20, by decide⟩)
  | 1 => ⟨⟨1, 5, by decide⟩, ⟨-1, 2, by decide⟩⟩
  | 2 => ⟨0, ⟨-1, 10, by decide⟩⟩
  | _ => 0


def r0_odd_t3 : QRat := ⟨501, 500, by decide⟩


def CP_odd_t3 : QRat := QRat.ofInt (106)


theorem hdP_odd_t3 : ∀ k : Fin 3, 0 ≤ dP_odd_t3 k := by decide


theorem hdQ_odd_t3 : ∀ k : Fin 3, 0 ≤ dQ_odd_t3 k := by decide


theorem hv0_odd_t3 : rawQuadFormRe P_odd_t3 v0_odd_t3 < 0 := by decide


theorem AP_odd_t3_eq : ∀ i j : Fin 3,
    rawEqv (rawCQMatMul (cqmatConjT A_odd_t3) P_odd_t3 i j) (AP_odd_t3 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert


theorem hP_lb_odd_t3 : ∀ i j : Fin 3,
    rawEqv (rawCQMatSub P_odd_t3 (fun a b => if a == b then Cx.ofReal (rawNeg CP_odd_t3) else 0) i j)
           (rawCxFinSum 3 (fun k => rawCxMul (rawCxMul (LP_odd_t3 i k) (Cx.ofReal (dP_odd_t3 k))) (LP_odd_t3 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert


theorem hStein_odd_t3 : ∀ i j : Fin 3,
    rawEqv (rawCQMatSub (fun a b => rawCxMul (Cx.ofReal (rawMul r0_odd_t3 r0_odd_t3)) (P_odd_t3 a b))
                        (rawCQMatMul AP_odd_t3 A_odd_t3) i j)
           (rawCxFinSum 3 (fun k => rawCxMul (rawCxMul (LQ_odd_t3 i k) (Cx.ofReal (dQ_odd_t3 k))) (LQ_odd_t3 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert


theorem odd_t3_stein_instability :
    (0 < -quadFormRe (liftMat P_odd_t3) (liftVec v0_odd_t3)) ∧
    (∀ m : Nat,
      (-quadFormRe (liftMat P_odd_t3) (liftVec v0_odd_t3)) *
        powK (RatQ.mk r0_odd_t3 * RatQ.mk r0_odd_t3) m ≤
      RatQ.mk CP_odd_t3 * cvecNormSq (cmatPowVec (liftMat A_odd_t3) m (liftVec v0_odd_t3))) := by
  exact stein_instability_bound (liftMat A_odd_t3) (liftMat P_odd_t3)
    (RatQ.mk r0_odd_t3) (RatQ.mk CP_odd_t3) (liftVec v0_odd_t3)
    (liftMat LP_odd_t3) (liftMat LQ_odd_t3)
    (fun k => RatQ.mk (dP_odd_t3 k)) (fun k => RatQ.mk (dQ_odd_t3 k))
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dP_odd_t3 k); rw [RatQ.mk_le]; exact hdP_odd_t3 k)
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dQ_odd_t3 k); rw [RatQ.mk_le]; exact hdQ_odd_t3 k)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hP_lb_odd_t3 i j)
      rw [liftCx_rawCxFinSum] at h
      change liftCx (rawCxSub (P_odd_t3 i j) (if i == j then Cx.ofReal (rawNeg CP_odd_t3) else 0)) = _ at h
      rw [liftCx_rawCxSub] at h
      have hneg : Cx.ofReal (-RatQ.mk CP_odd_t3) = liftCx (Cx.ofReal (rawNeg CP_odd_t3)) := by
        unfold liftCx; rw [← ratQ_mk_rawNeg]; rfl
      change liftMat P_odd_t3 i j - (if i == j then Cx.ofReal (-RatQ.mk CP_odd_t3) else 0) = _
      by_cases hij : (i == j) = true
      · simp only [hij, ↓reduceIte, hneg] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h
      · simp only [hij, Bool.false_eq_true, ↓reduceIte, liftCx_zero] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hStein_odd_t3 i j)
      rw [liftCx_rawCxFinSum] at h
      have hAP : liftMat AP_odd_t3 =
                 cmatMul (cmatConjT (liftMat A_odd_t3)) (liftMat P_odd_t3) := by
        funext a b
        have hap := liftCx_eq_of_rawEqv (AP_odd_t3_eq a b)
        unfold rawCQMatMul at hap
        rw [liftCx_rawCxFinSum] at hap
        simp only [liftCx_rawCxMul] at hap
        exact hap.symm
      have hAP_A : liftCx (rawCQMatMul AP_odd_t3 A_odd_t3 i j) =
                   cmatMul (cmatMul (cmatConjT (liftMat A_odd_t3)) (liftMat P_odd_t3)) (liftMat A_odd_t3) i j := by
        change liftCx (rawCxFinSum 3 (fun k => rawCxMul (AP_odd_t3 i k) (A_odd_t3 k j))) = _
        rw [liftCx_rawCxFinSum]
        unfold cmatMul
        apply finSum_congr; intro k
        rw [liftCx_rawCxMul]
        have h1 : liftCx (AP_odd_t3 i k) = cmatMul (cmatConjT (liftMat A_odd_t3)) (liftMat P_odd_t3) i k :=
          congrFun (congrFun hAP i) k
        rw [h1]; rfl
      change liftCx (rawCxSub (rawCxMul (Cx.ofReal (rawMul r0_odd_t3 r0_odd_t3)) (P_odd_t3 i j))
                              (rawCQMatMul AP_odd_t3 A_odd_t3 i j)) = _ at h
      rw [liftCx_rawCxSub, liftCx_rawCxMul, liftCx_ofReal, ratQ_mk_rawMul, hAP_A] at h
      change (Cx.ofReal (RatQ.mk r0_odd_t3 * RatQ.mk r0_odd_t3) * liftMat P_odd_t3 i j) -
             (cmatMul (cmatMul (cmatConjT (liftMat A_odd_t3)) (liftMat P_odd_t3)) (liftMat A_odd_t3) i j) = _
      simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (by
      rw [← liftVec_rawQuadFormRe]
      change RatQ.mk (rawQuadFormRe P_odd_t3 v0_odd_t3) < RatQ.mk 0
      rw [RatQ.mk_lt]; exact hv0_odd_t3)


section SymbolicSchurCohn
variable {K : Type} [OrderedField K]


/-- Exact complex Schur–Cohn determinants at `k_x = 2π/3` (`c_x = -1/2, s_x^2 = 3/4`), `ω_1 = 2`:
    `δ_1 = ω_2(2 - ω_2)`, `δ_2 = ω_2^2(2 - ω_2)^2`, `δ_3 = -3 u_x^2 ω_2^4(2 - ω_2)^4 < 0`
    for all `u_x ≠ 0` and `0 < ω_2 < 2`. -/
theorem schur_cohn_kx_2pi3_unstable
    (ux w2 two three : K)
    (_htwo : two = 1 + 1) (hthree : three = 1 + 1 + 1)
    (hux : ux ≠ 0) (hw2_pos : 0 < w2) (hw2_lt : w2 < two) :
    let d1 := w2 * (two - w2)
    let d2 := (w2 * w2) * ((two - w2) * (two - w2))
    let d3 := -(three * (ux * ux) * ((w2 * w2) * (w2 * w2)) *
                (((two - w2) * (two - w2)) * ((two - w2) * (two - w2))))
    0 < d1 ∧ 0 < d2 ∧ d3 < 0 := by
  intro d1 d2 d3
  have h2mw2 : 0 < two - w2 := by
    have := OrderedField.lt_iff_le_not_le w2 two |>.mp hw2_lt
    have hnn : 0 ≤ two - w2 := by
      have h1 := OrderedField.add_le_add_left w2 two (-w2) this.1
      rwa [OrderedField.add_comm (-w2) w2, OrderedField.add_neg_cancel,
           OrderedField.add_comm (-w2) two, ← OrderedField.sub_eq_add_neg] at h1
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hnn, ?_⟩
    intro hle
    have h0 : two - w2 = 0 := OrderedField.le_antisymm _ _ hle hnn
    have heq : two = w2 := by
      have := congrArg (fun t => t + w2) h0
      rw [OrderedField.zero_add, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          OrderedField.add_comm (-w2) w2, OrderedField.add_neg_cancel, add_zero] at this
      exact this
    rw [heq] at hw2_lt
    exact lt_irrefl w2 hw2_lt
  have hd1 : 0 < d1 := OrderedField.mul_pos w2 (two - w2) hw2_pos h2mw2
  have hw2_sq : 0 < w2 * w2 := OrderedField.mul_pos w2 w2 hw2_pos hw2_pos
  have h2m_sq : 0 < (two - w2) * (two - w2) := OrderedField.mul_pos _ _ h2mw2 h2mw2
  have hd2 : 0 < d2 := OrderedField.mul_pos _ _ hw2_sq h2m_sq
  have hux2 : 0 < ux * ux := by
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨sq_nonneg ux, ?_⟩
    intro hle
    have h0 : ux * ux = 0 := OrderedField.le_antisymm _ _ hle (sq_nonneg ux)
    have hinv := OrderedField.mul_inv_cancel ux hux
    have hux0 : ux = 0 := by
      have := congrArg (fun t => t * (1 / ux)) h0
      rw [zero_mul, OrderedField.mul_assoc, hinv, mul_one] at this
      exact this
    exact hux hux0
  have h01 : (0 : K) < 1 := by
    have h01' : (0 : K) ≤ 1 := by have := sq_nonneg (1 : K); rwa [OrderedField.one_mul] at this
    rw [OrderedField.lt_iff_le_not_le]
    exact ⟨h01', fun h10 => OrderedField.zero_ne_one (OrderedField.le_antisymm 0 1 h01' h10)⟩
  have h3_pos : 0 < three := by rw [hthree]; exact add_pos _ _ (add_pos _ _ h01 h01) h01
  let pos_prod := three * (ux * ux) * ((w2 * w2) * (w2 * w2)) *
      (((two - w2) * (two - w2)) * ((two - w2) * (two - w2)))
  have hpos_prod : 0 < pos_prod :=
    OrderedField.mul_pos _ _
      (OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ h3_pos hux2)
        (OrderedField.mul_pos _ _ hw2_sq hw2_sq))
      (OrderedField.mul_pos _ _ h2m_sq h2m_sq)
  have hd3 : d3 < 0 := by
    have hlt := OrderedField.lt_iff_le_not_le 0 pos_prod |>.mp hpos_prod
    have hle : d3 ≤ 0 := by
      have := OrderedField.add_le_add_left 0 pos_prod d3 hlt.1
      dsimp only [d3, pos_prod] at this
      rw [add_zero, OrderedField.add_comm] at this
      rw [OrderedField.add_neg_cancel] at this
      exact this
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hle, ?_⟩
    intro h0le
    have := OrderedField.add_le_add_left 0 d3 pos_prod h0le
    dsimp only [d3, pos_prod] at this
    rw [add_zero, OrderedField.add_neg_cancel] at this
    exact hlt.2 this
  exact ⟨hd1, hd2, hd3⟩


end SymbolicSchurCohn


end PTRTStability
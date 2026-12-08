/-
  MoistThermalSW/Theorem2Complementarity.lean
  Theorem 2: Exact Lagrangian invariance of total moisture q_t = (D_v + D_c)/D
  and dry air q_d = D_d/D from Eq. (1), exact algebraic closure for the
  phase-change rate j and effective buoyancy-dilation coupling Gamma_moist in
  the saturated regime (q_v = q_sat(b, D)), and the thermodynamic singularity
  obstruction on the moist-runaway surface g * Theta = 2 * L * q_sat_b.
-/

import MoistThermalSW.Theorem1Energy

namespace MoistThermalSW

open OrdField

/-- Effective buoyancy-dilation coupling in the saturated regime:
    Gamma_moist = 2 * L * q_sat_D / (g * Theta - 2 * L * q_sat_b). -/
def gammaMoist {F : Type u} [OrdField F]
    (P : MSWParams F) (D H q_sat_b q_sat_D : F) : F :=
  ((1 + 1) * P.L * q_sat_D) / (P.g * thetaDenom P D H - (1 + 1) * P.L * q_sat_b)

/-- Closed phase-change rate j in the saturated regime:
    j_sat = -g * D^2 * Theta * q_sat_D * div_u / (g * Theta - 2 * L * q_sat_b). -/
def jSaturated {F : Type u} [OrdField F]
    (P : MSWParams F) (D H q_sat_b q_sat_D div_u : F) : F :=
  (-P.g * (D * D) * thetaDenom P D H * q_sat_D * div_u) /
    (P.g * thetaDenom P D H - (1 + 1) * P.L * q_sat_b)

/-- From Eq. (1), total moisture D_t := D_v + D_c satisfies ∂_t D_t + ∇·(u D_t) = 0,
    and hence the mixing ratio q_t = (D_v + D_c)/D is a Lagrangian invariant:
    D * (∂_t + u·∇)(D_v + D_c) - (D_v + D_c) * (∂_t + u·∇)D = 0. -/
theorem total_moisture_lagrangian_invariant {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) :
    let Mt := S.Dv + S.Dc
    let Mt_t := S.Dvt + S.Dct
    let Mt_x := S.Dvx + S.Dcx
    let Mt_y := S.Dvy + S.Dcy
    let mat_Mt := Mt_t + S.u * Mt_x + S.v * Mt_y
    let mat_D := S.Dt + S.u * S.Dx + S.v * S.Dy
    (Mt_t + (S.u * Mt_x + Mt * S.ux + S.v * Mt_y + Mt * S.vy) = 0) ∧
    (S.D * mat_Mt - Mt * mat_D = 0) := by
  intro Mt Mt_t Mt_x Mt_y mat_Mt mat_D
  have hMt_cons : Mt_t + (S.u * Mt_x + Mt * S.ux + S.v * Mt_y + Mt * S.vy) = 0 := by
    dsimp [Mt, Mt_t, Mt_x, Mt_y]
    have hsum : (S.Dvt + S.Dct) + (S.u * (S.Dvx + S.Dcx) + (S.Dv + S.Dc) * S.ux
          + S.v * (S.Dvy + S.Dcy) + (S.Dv + S.Dc) * S.vy)
        = (S.Dvt + (S.u * S.Dvx + S.Dv * S.ux + S.v * S.Dvy + S.Dv * S.vy))
          + (S.Dct + (S.u * S.Dcx + S.Dc * S.ux + S.v * S.Dcy + S.Dc * S.vy)) := by
      simp only [left_distrib, right_distrib]
      ac_rfl
    rw [hsum, S.eq_Dv, S.eq_Dc, add_right_neg]
  refine ⟨hMt_cons, ?_⟩
  have hD_cons := total_mass_conservation S
  have hmat_Mt : mat_Mt = -(Mt * (S.ux + S.vy)) := by
    have h1 : mat_Mt + Mt * (S.ux + S.vy) = 0 := by
      calc mat_Mt + Mt * (S.ux + S.vy)
          = (Mt_t + S.u * Mt_x + S.v * Mt_y) + (Mt * S.ux + Mt * S.vy) := by
            dsimp [mat_Mt]; rw [left_distrib Mt S.ux S.vy]
        _ = Mt_t + (S.u * Mt_x + Mt * S.ux + S.v * Mt_y + Mt * S.vy) := by ac_rfl
        _ = 0 := hMt_cons
    have h2 := congrArg (· - Mt * (S.ux + S.vy)) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  have hmat_D : mat_D = -(S.D * (S.ux + S.vy)) := by
    have h1 : mat_D + S.D * (S.ux + S.vy) = 0 := by
      calc mat_D + S.D * (S.ux + S.vy)
          = (S.Dt + S.u * S.Dx + S.v * S.Dy) + (S.D * S.ux + S.D * S.vy) := by
            dsimp [mat_D]; rw [left_distrib]
        _ = S.Dt + (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) := by ac_rfl
        _ = 0 := hD_cons
    have h2 := congrArg (· - S.D * (S.ux + S.vy)) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  rw [hmat_Mt, hmat_D]
  simp only [mul_neg, sub_eq_add_neg, neg_neg]
  have hp : S.D * (Mt * (S.ux + S.vy)) = Mt * (S.D * (S.ux + S.vy)) := by ac_rfl
  rw [hp, add_left_neg]

/-- From Eq. (1), dry air mixing ratio q_d = D_d / D is also a Lagrangian invariant:
    D * (∂_t + u·∇)D_d - D_d * (∂_t + u·∇)D = 0. -/
theorem dry_air_lagrangian_invariant {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) :
    let mat_Dd := S.Ddt + S.u * S.Ddx + S.v * S.Ddy
    let mat_D := S.Dt + S.u * S.Dx + S.v * S.Dy
    S.D * mat_Dd - S.Dd * mat_D = 0 := by
  intro mat_Dd mat_D
  have hD_cons := total_mass_conservation S
  have hmat_Dd : mat_Dd = -(S.Dd * (S.ux + S.vy)) := by
    have h1 : mat_Dd + S.Dd * (S.ux + S.vy) = 0 := by
      calc mat_Dd + S.Dd * (S.ux + S.vy)
          = (S.Ddt + S.u * S.Ddx + S.v * S.Ddy) + (S.Dd * S.ux + S.Dd * S.vy) := by
            dsimp [mat_Dd]; rw [left_distrib]
        _ = S.Ddt + (S.u * S.Ddx + S.Dd * S.ux + S.v * S.Ddy + S.Dd * S.vy) := by ac_rfl
        _ = 0 := S.eq_Dd
    have h2 := congrArg (· - S.Dd * (S.ux + S.vy)) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  have hmat_D : mat_D = -(S.D * (S.ux + S.vy)) := by
    have h1 : mat_D + S.D * (S.ux + S.vy) = 0 := by
      calc mat_D + S.D * (S.ux + S.vy)
          = (S.Dt + S.u * S.Dx + S.v * S.Dy) + (S.D * S.ux + S.D * S.vy) := by
            dsimp [mat_D]; rw [left_distrib]
        _ = S.Dt + (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) := by ac_rfl
        _ = 0 := hD_cons
    have h2 := congrArg (· - S.D * (S.ux + S.vy)) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  rw [hmat_Dd, hmat_D]
  simp only [mul_neg, sub_eq_add_neg, neg_neg]
  have hp : S.D * (S.Dd * (S.ux + S.vy)) = S.Dd * (S.D * (S.ux + S.vy)) := by ac_rfl
  rw [hp, add_left_neg]

/-- Exact algebraic closure of the complementarity constraint (2)-(4) in the saturated regime:
    Given D_t q_v + ∇·(u D_v) = j (from Eq. 1) and the saturated chain rule
      j = D * (q_sat_b * (∂_t + u·∇)b + q_sat_D * (∂_t + u·∇)D),
    substituting (∂_t + u·∇)D = -D * (u_x + v_y) and Eq. (7) yields the exact linear
    relation (g*Theta - 2*L*q_sat_b) * j = -g * D^2 * Theta * q_sat_D * (u_x + v_y).
    When g*Theta - 2*L*q_sat_b ≠ 0, j is uniquely determined as jSaturated and the
    buoyancy equation closes to ∂_t b + u·∇b + Gamma_moist * D * (u_x + v_y) = 0. -/
theorem saturated_phase_change_closure {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) (q_sat_b q_sat_D : F)
    (h_sat_chain : S.j = S.D * (q_sat_b * (S.bt + S.u * S.bx + S.v * S.by_)
                              + q_sat_D * (S.Dt + S.u * S.Dx + S.v * S.Dy))) :
    let div_u := S.ux + S.vy
    let denom := P.g * thetaDenom P S.D S.H - (1 + 1) * P.L * q_sat_b
    (denom * S.j = -P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u) ∧
    (denom ≠ 0 →
      S.j = jSaturated P S.D S.H q_sat_b q_sat_D div_u ∧
      S.bt + S.u * S.bx + S.v * S.by_
        + gammaMoist P S.D S.H q_sat_b q_sat_D * S.D * div_u = 0) := by
  intro div_u denom
  have hD_ne : S.D ≠ 0 := ne_of_gt S.hD_pos
  have hg_ne : P.g ≠ 0 := ne_of_gt S.hg_pos
  have hD_cons := total_mass_conservation S
  have hmat_D : S.Dt + S.u * S.Dx + S.v * S.Dy = -(S.D * div_u) := by
    have h1 : S.Dt + S.u * S.Dx + S.v * S.Dy + S.D * div_u = 0 := by
      calc S.Dt + S.u * S.Dx + S.v * S.Dy + S.D * div_u
          = S.Dt + S.u * S.Dx + S.v * S.Dy + (S.D * S.ux + S.D * S.vy) := by
            dsimp [div_u]; rw [left_distrib]
        _ = S.Dt + (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) := by ac_rfl
        _ = 0 := hD_cons
    have h2 := congrArg (· - S.D * div_u) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  have h_lin : denom * S.j = -P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u := by
    -- Multiply h_sat_chain by P.g * thetaDenom P S.D S.H
    have h1 := congrArg ((P.g * thetaDenom P S.D S.H) * ·) h_sat_chain
    rw [S.eq_b, hmat_D] at h1
    have h_canc : P.g * thetaDenom P S.D S.H
        * (S.D * (q_sat_b * (((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H))
                + q_sat_D * -(S.D * div_u)))
        = (1 + 1) * P.L * q_sat_b * S.j
          + (-P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u) := by
      have h_split : P.g * thetaDenom P S.D S.H
            * (S.D * (q_sat_b * (((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H))
                    + q_sat_D * -(S.D * div_u)))
          = P.g * thetaDenom P S.D S.H
              * (S.D * (q_sat_b * (((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H))))
            + P.g * thetaDenom P S.D S.H * (S.D * (q_sat_D * -(S.D * div_u))) := by
        rw [left_distrib (S.D), left_distrib (P.g * thetaDenom P S.D S.H)]
      have h_first : P.g * thetaDenom P S.D S.H
            * (S.D * (q_sat_b * (((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H))))
          = (1 + 1) * P.L * q_sat_b * S.j := by
        rw [div_eq_mul_inv]
        have hgDTh_ne : P.g * S.D * thetaDenom P S.D S.H ≠ 0 :=
          mul_ne_zero (mul_ne_zero hg_ne hD_ne) S.hTheta_ne
        have : P.g * thetaDenom P S.D S.H
              * (S.D * (q_sat_b * ((1 + 1) * S.j * P.L * (1 / (P.g * S.D * thetaDenom P S.D S.H)))))
            = (1 + 1) * P.L * q_sat_b * S.j
              * ((P.g * S.D * thetaDenom P S.D S.H) * (1 / (P.g * S.D * thetaDenom P S.D S.H))) := by
          ac_rfl
        rw [this, mul_inv_cancel hgDTh_ne, mul_one]
      have h_second : P.g * thetaDenom P S.D S.H * (S.D * (q_sat_D * -(S.D * div_u)))
          = -P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u := by
        simp only [mul_neg, neg_mul]
        ac_rfl
      rw [h_split, h_first, h_second]
    rw [h_canc] at h1
    have h2 := congrArg (· - (1 + 1) * P.L * q_sat_b * S.j) h1
    have hl : P.g * thetaDenom P S.D S.H * S.j - (1 + 1) * P.L * q_sat_b * S.j = denom * S.j := by
      dsimp [denom]
      simp only [sub_eq_add_neg, right_distrib, neg_mul]
    have hr : (1 + 1) * P.L * q_sat_b * S.j + (-P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u)
          - (1 + 1) * P.L * q_sat_b * S.j
        = -P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u := by
      rw [add_comm ((1 + 1) * P.L * q_sat_b * S.j) _]
      exact add_sub_cancel' _ _
    rw [hl, hr] at h2
    exact h2
  refine ⟨h_lin, fun hden => ?_⟩
  have hj_eq : S.j = jSaturated P S.D S.H q_sat_b q_sat_D div_u := by
    unfold jSaturated
    have h1 := congrArg ((1 / denom) * ·) h_lin
    rw [← mul_assoc, mul_comm (1 / denom) denom, mul_inv_cancel hden, one_mul] at h1
    rw [h1, mul_comm (1 / denom) _, ← div_eq_mul_inv]
  refine ⟨hj_eq, ?_⟩
  rw [S.eq_b, hj_eq]
  unfold jSaturated gammaMoist
  have hgDTh_ne : P.g * S.D * thetaDenom P S.D S.H ≠ 0 :=
    mul_ne_zero (mul_ne_zero hg_ne hD_ne) S.hTheta_ne
  have h_term : ((1 + 1) * ((-P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u) / denom) * P.L)
        / (P.g * S.D * thetaDenom P S.D S.H)
      = -(((1 + 1) * P.L * q_sat_D) / denom * S.D * div_u) := by
    rw [div_eq_mul_inv, div_eq_mul_inv _ denom, div_eq_mul_inv ((1 + 1) * P.L * q_sat_D) denom]
    simp only [neg_mul]
    have hre : (1 + 1) * (-(P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * div_u * (1 / denom))) * P.L
          * (1 / (P.g * S.D * thetaDenom P S.D S.H))
        = -((1 + 1) * P.L * q_sat_D * (1 / denom) * S.D * div_u
            * ((P.g * S.D * thetaDenom P S.D S.H) * (1 / (P.g * S.D * thetaDenom P S.D S.H)))) := by
      simp only [mul_neg, neg_mul]
      ac_rfl
    rw [hre, mul_inv_cancel hgDTh_ne, mul_one]
  rw [h_term, add_left_neg]

/-- Thermodynamic Singularity Obstruction:
    If the moist-runaway denominator g * Theta - 2 * L * q_sat_b vanishes,
    then the complementarity closure relation admits NO finite phase-change rate j
    whenever Theta ≠ 0, q_sat_D ≠ 0, and div_u ≠ 0. -/
theorem thermodynamic_singularity_obstruction {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) (q_sat_b q_sat_D : F)
    (h_sat_chain : S.j = S.D * (q_sat_b * (S.bt + S.u * S.bx + S.v * S.by_)
                              + q_sat_D * (S.Dt + S.u * S.Dx + S.v * S.Dy)))
    (h_deg : P.g * thetaDenom P S.D S.H - (1 + 1) * P.L * q_sat_b = 0)
    (hqD : q_sat_D ≠ 0) (hdiv : S.ux + S.vy ≠ 0) : False := by
  have hlin := (saturated_phase_change_closure S q_sat_b q_sat_D h_sat_chain).1
  rw [h_deg, zero_mul] at hlin
  have hrhs_ne : -P.g * (S.D * S.D) * thetaDenom P S.D S.H * q_sat_D * (S.ux + S.vy) ≠ 0 := by
    have hg_ne : P.g ≠ 0 := ne_of_gt S.hg_pos
    have hD_ne : S.D ≠ 0 := ne_of_gt S.hD_pos
    have hng_ne : -P.g ≠ 0 := by
      intro h
      have h1 := congrArg (- ·) h
      rw [neg_neg, neg_zero] at h1
      exact hg_ne h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hng_ne (mul_ne_zero hD_ne hD_ne)) S.hTheta_ne) hqD) hdiv
  exact hrhs_ne hlin.symm

end MoistThermalSW

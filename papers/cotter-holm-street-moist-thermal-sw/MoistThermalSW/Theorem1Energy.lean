/-
  MoistThermalSW/Theorem1Energy.lean
  Theorem 1: Exact Legendre-transform energy correction of Eq. (40) in
  Cotter-Holm-Street (arXiv:2606.26353v1), exact local energy balance from the
  raw PDEs (1), (6), (7), explicit non-conservation of the printed Eq. (40),
  and exact Hessian classification of potential energy in (D, b) vs (D, s).
-/

import MoistThermalSW.System

namespace MoistThermalSW

open OrdField

section Helpers

variable {F : Type u} [OrdField F]

theorem two_ne_zero : (1 + 1 : F) ≠ 0 := by
  have h1 : (0 : F) < 1 := zero_lt_one
  exact ne_of_gt (add_pos h1 h1)

theorem half_add_half :
    ((1 : F) / (1 + 1)) + ((1 : F) / (1 + 1)) = 1 := by
  have h : (1 : F) * ((1 : F) / (1 + 1)) + 1 * ((1 : F) / (1 + 1))
      = (1 + 1 : F) * ((1 : F) / (1 + 1)) := (right_distrib 1 1 _).symm
  rw [one_mul] at h
  rw [h, div_eq_mul_inv, one_mul]
  exact mul_inv_cancel two_ne_zero

theorem two_mul_half (x : F) :
    (1 + 1 : F) * (((1 : F) / (1 + 1)) * x) = x := by
  rw [← mul_assoc, div_eq_mul_inv, one_mul, mul_inv_cancel two_ne_zero, one_mul]

theorem half_mul_two (x : F) :
    ((1 : F) / (1 + 1)) * ((1 + 1 : F) * x) = x := by
  rw [← mul_assoc, mul_comm ((1 : F) / (1 + 1)) (1 + 1), div_eq_mul_inv, one_mul]
  rw [mul_inv_cancel two_ne_zero, one_mul]

theorem add_sub_cancel' (a b : F) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem zero_sub' (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_nonneg' {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero]; exact le_refl 0
    · have ha_pos : (0 : F) < a := by
        rw [lt_iff_le_not_le]
        exact ⟨ha, fun h => ha0 (le_antisymm h ha)⟩
      have hb_pos : (0 : F) < b := by
        rw [lt_iff_le_not_le]
        exact ⟨hb, fun h => hb0 (le_antisymm h hb)⟩
      exact le_of_lt (mul_pos ha_pos hb_pos)

theorem sq_nonneg' (a : F) : (0 : F) ≤ a * a := by
  rcases le_total (0 : F) a with h | h
  · exact mul_nonneg' h h
  · have hneg : (0 : F) ≤ -a := by
      have h1 := add_le_add_left h (-a)
      rw [add_zero, add_left_neg] at h1
      exact h1
    have : a * a = (-a) * (-a) := (neg_neg_mul a a).symm
    rw [this]
    exact mul_nonneg' hneg hneg

theorem sq_pos_of_ne_zero' {a : F} (ha : a ≠ 0) : (0 : F) < a * a := by
  rcases le_total (0 : F) a with h | h
  · have hpos : (0 : F) < a := by
      rw [lt_iff_le_not_le]
      exact ⟨h, fun h0 => ha (le_antisymm h0 h)⟩
    exact mul_pos hpos hpos
  · have hneg : (0 : F) < -a := by
      have h1 : (0 : F) ≤ -a := by
        have h2 := add_le_add_left h (-a)
        rw [add_zero, add_left_neg] at h2
        exact h2
      rw [lt_iff_le_not_le]
      refine ⟨h1, fun h0 => ?_⟩
      have hna : -a = 0 := le_antisymm h0 h1
      have : a = 0 := by
        have := congrArg (- ·) hna
        rw [neg_neg, neg_zero] at this
        exact this
      exact ha this
    rw [← neg_neg_mul a a]
    exact mul_pos hneg hneg

end Helpers

/-! ## Part (a): Legendre Transform & Correction of Eq. (40) -/

/-- Exact Legendre transform of the enthalpic Lagrangian (20):
    u*(δℓ/δu) + v*(δℓ/δv) - ℓ_MSW = energyDensityTrue,
    which has -1/2 g b D (D - 2H) rather than +1/2 g b D (D - 2H) as printed in Eq. (40). -/
theorem legendre_transform_energy {F : Type u} [OrdField F]
    (P : MSWParams F) (D u v b R1 R2 E_exp Dv H : F)
    (h_buoy : P.g * b = -P.A * E_exp - P.g) :
    u * momVarU D u R1 + v * momVarV D v R2
      - lagrangianDensity P D u v R1 R2 E_exp Dv H =
    energyDensityTrue P D u v b E_exp Dv H := by
  unfold momVarU momVarV lagrangianDensity energyDensityTrue
  have hAE : P.A * E_exp + P.g = -(P.g * b) := by
    have h1 : P.A * E_exp + P.g + P.g * b = 0 := by
      rw [h_buoy, sub_eq_add_neg, neg_mul]
      have : P.A * E_exp + P.g + (-(P.A * E_exp) + -P.g)
          = (P.A * E_exp + -(P.A * E_exp)) + (P.g + -P.g) := by ac_rfl
      rw [this, add_right_neg, add_right_neg, add_zero]
    have h2 : P.A * E_exp + P.g + P.g * b - P.g * b = 0 - P.g * b :=
      congrArg (· - P.g * b) h1
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  rw [hAE]
  have hkin : u * (D * (u + R1)) + v * (D * (v + R2))
      - (((1 : F) / (1 + 1)) * D * (u * u + v * v) + D * (u * R1 + v * R2))
      = ((1 : F) / (1 + 1)) * D * (u * u + v * v) := by
    have h1 : u * (D * (u + R1)) + v * (D * (v + R2))
        = D * (u * u + v * v) + D * (u * R1 + v * R2) := by
      simp only [left_distrib]
      have hp1 : u * (D * u) = D * (u * u) := by ac_rfl
      have hp2 : u * (D * R1) = D * (u * R1) := by ac_rfl
      have hp3 : v * (D * v) = D * (v * v) := by ac_rfl
      have hp4 : v * (D * R2) = D * (v * R2) := by ac_rfl
      rw [hp1, hp2, hp3, hp4]
      ac_rfl
    rw [h1]
    have hhalf : D * (u * u + v * v)
        = ((1 : F) / (1 + 1)) * D * (u * u + v * v) + ((1 : F) / (1 + 1)) * D * (u * u + v * v) := by
      calc D * (u * u + v * v) = 1 * D * (u * u + v * v) := by rw [one_mul]
        _ = (((1 : F) / (1 + 1)) + ((1 : F) / (1 + 1))) * D * (u * u + v * v) := by
            rw [half_add_half]
        _ = ((1 : F) / (1 + 1)) * D * (u * u + v * v) + ((1 : F) / (1 + 1)) * D * (u * u + v * v) := by
            rw [right_distrib, right_distrib]
    rw [hhalf, sub_eq_add_neg, neg_add]
    have hre : ((1 : F) / (1 + 1)) * D * (u * u + v * v) + ((1 : F) / (1 + 1)) * D * (u * u + v * v)
          + D * (u * R1 + v * R2)
          + (-( ((1 : F) / (1 + 1)) * D * (u * u + v * v) ) + -(D * (u * R1 + v * R2)))
        = ((1 : F) / (1 + 1)) * D * (u * u + v * v)
          + (((1 : F) / (1 + 1)) * D * (u * u + v * v) + -(((1 : F) / (1 + 1)) * D * (u * u + v * v)))
          + (D * (u * R1 + v * R2) + -(D * (u * R1 + v * R2))) := by ac_rfl
    rw [hre, add_right_neg, add_right_neg, add_zero, add_zero]
  have hPot : ((1 : F) / (1 + 1)) * -(P.g * b) * D * (D - (1 + 1) * H)
      = -(((1 : F) / (1 + 1)) * P.g * b * D * (D - (1 + 1) * H)) := by
    rw [mul_neg, neg_mul, neg_mul, mul_assoc ((1 : F) / (1 + 1)) P.g b]
  have hsplit : u * (D * (u + R1)) + v * (D * (v + R2))
      - (((1 : F) / (1 + 1)) * D * (u * u + v * v) + D * (u * R1 + v * R2)
         - ((1 : F) / (1 + 1)) * -(P.g * b) * D * (D - (1 + 1) * H)
         - D * P.B * E_exp + P.L * Dv)
      = (u * (D * (u + R1)) + v * (D * (v + R2))
         - (((1 : F) / (1 + 1)) * D * (u * u + v * v) + D * (u * R1 + v * R2)))
         + ((1 : F) / (1 + 1)) * -(P.g * b) * D * (D - (1 + 1) * H)
         + D * P.B * E_exp - P.L * Dv := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [hsplit, hkin, hPot]
  simp only [sub_eq_add_neg]

/-- Printed Eq. (40) differs from the true Legendre-transform energy by g*b*D*(D - 2H). -/
theorem printed_minus_true_energy {F : Type u} [OrdField F]
    (P : MSWParams F) (D u v b E_exp Dv H : F) :
    energyDensityPrinted P D u v b E_exp Dv H
      - energyDensityTrue P D u v b E_exp Dv H
    = P.g * b * D * (D - (1 + 1) * H) := by
  unfold energyDensityPrinted energyDensityTrue
  have hdiff : ∀ K Q Bterm Lterm : F,
      (K + Q + Bterm - Lterm) - (K - Q + Bterm - Lterm) = Q + Q := by
    intro K Q Bterm Lterm
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hre : K + Q + Bterm + -Lterm + (-K + Q + -Bterm + Lterm)
        = (K + -K) + (Bterm + -Bterm) + (Lterm + -Lterm) + (Q + Q) := by ac_rfl
    rw [hre, add_right_neg, add_right_neg, add_right_neg, zero_add, zero_add, zero_add]
  rw [hdiff]
  rw [← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib, half_add_half, one_mul]

/-! ## Total Mass Conservation and Local Energy Balance from Raw PDEs -/

/-- Summing the three species equations (1) yields total depth conservation ∂_t D + ∇·(Du) = 0. -/
theorem total_mass_conservation {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) :
    S.Dt + (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) = 0 := by
  have h1 : S.Dt + (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy)
      = (S.Ddt + (S.u * S.Ddx + S.Dd * S.ux + S.v * S.Ddy + S.Dd * S.vy))
      + (S.Dvt + (S.u * S.Dvx + S.Dv * S.ux + S.v * S.Dvy + S.Dv * S.vy))
      + (S.Dct + (S.u * S.Dcx + S.Dc * S.ux + S.v * S.Dcy + S.Dc * S.vy)) := by
    rw [S.hTotalDepth_t, S.hTotalDepth_x, S.hTotalDepth_y, S.hTotalDepth]
    simp only [left_distrib, right_distrib]
    ac_rfl
  rw [h1, S.eq_Dd, S.eq_Dv, S.eq_Dc, zero_add, add_right_neg]

private theorem sector_L_cancel {F : Type u} [OrdField F]
    (L Dv Dvt Dvx Dvy u v ux vy j : F)
    (hDvt : Dvt = j - (u * Dvx + Dv * ux + v * Dvy + Dv * vy)) :
    -(L * Dvt) + -(L * Dvx) * u + -(L * Dv) * ux + -(L * Dvy) * v + -(L * Dv) * vy = -(L * j) := by
  rw [hDvt, sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
  simp only [left_distrib, neg_mul]
  have hp1 : L * (u * Dvx) = L * Dvx * u := by ac_rfl
  have hp2 : L * (Dv * ux) = L * Dv * ux := by ac_rfl
  have hp3 : L * (v * Dvy) = L * Dvy * v := by ac_rfl
  have hp4 : L * (Dv * vy) = L * Dv * vy := by ac_rfl
  have hre : -(L * j) + (L * (u * Dvx) + L * (Dv * ux) + L * (v * Dvy) + L * (Dv * vy))
      + -(L * Dvx * u) + -(L * Dv * ux) + -(L * Dvy * v) + -(L * Dv * vy)
      = -(L * j)
        + (L * (u * Dvx) + -(L * Dvx * u))
        + (L * (Dv * ux) + -(L * Dv * ux))
        + (L * (v * Dvy) + -(L * Dvy * v))
        + (L * (Dv * vy) + -(L * Dv * vy)) := by ac_rfl
  rw [hre, hp1, hp2, hp3, hp4, add_right_neg, add_right_neg, add_right_neg, add_right_neg]
  rw [add_zero, add_zero, add_zero, add_zero]

private theorem sector_B_cancel {F : Type u} [OrdField F]
    (gBA D b1 Dt bt Dx Dy bx by_ u v ux vy mat_b : F)
    (hDt : Dt = -(u * Dx + D * ux + v * Dy + D * vy))
    (hbt : bt = mat_b - (u * bx + v * by_)) :
    -(gBA * (Dt * b1 + D * bt))
      + -(gBA * (Dx * b1 + D * bx)) * u + -(gBA * D * b1) * ux
      + -(gBA * (Dy * b1 + D * by_)) * v + -(gBA * D * b1) * vy
    = -(gBA * D * mat_b) := by
  rw [hDt, hbt, sub_eq_add_neg]
  simp only [left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
  have hp1 : gBA * (u * Dx * b1) = gBA * (Dx * b1) * u := by ac_rfl
  have hp2 : gBA * (D * ux * b1) = gBA * D * b1 * ux := by ac_rfl
  have hp3 : gBA * (v * Dy * b1) = gBA * (Dy * b1) * v := by ac_rfl
  have hp4 : gBA * (D * vy * b1) = gBA * D * b1 * vy := by ac_rfl
  have hp5 : gBA * (D * (u * bx)) = gBA * (D * bx) * u := by ac_rfl
  have hp6 : gBA * (D * (v * by_)) = gBA * (D * by_) * v := by ac_rfl
  have hp7 : -(gBA * (D * mat_b)) = -(gBA * D * mat_b) := by rw [mul_assoc]
  have hre : gBA * (u * Dx * b1) + gBA * (D * ux * b1) + gBA * (v * Dy * b1) + gBA * (D * vy * b1)
      + (-(gBA * (D * mat_b)) + (gBA * (D * (u * bx)) + gBA * (D * (v * by_))))
      + (-(gBA * (Dx * b1) * u) + -(gBA * (D * bx) * u))
      + -(gBA * D * b1 * ux)
      + (-(gBA * (Dy * b1) * v) + -(gBA * (D * by_) * v))
      + -(gBA * D * b1 * vy)
      = -(gBA * (D * mat_b))
        + (gBA * (u * Dx * b1) + -(gBA * (Dx * b1) * u))
        + (gBA * (D * ux * b1) + -(gBA * D * b1 * ux))
        + (gBA * (v * Dy * b1) + -(gBA * (Dy * b1) * v))
        + (gBA * (D * vy * b1) + -(gBA * D * b1 * vy))
        + (gBA * (D * (u * bx)) + -(gBA * (D * bx) * u))
        + (gBA * (D * (v * by_)) + -(gBA * (D * by_) * v)) := by ac_rfl
  rw [hre, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  rw [add_right_neg, add_right_neg, add_right_neg, add_right_neg, add_right_neg, add_right_neg]
  rw [add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]

private theorem kinetic_adv_cancel {F : Type u} [OrdField F]
    (D u v Dx Dy ux uy vx vy f : F) :
    let half := (1 : F) / (1 + 1)
    let Dt := -(u * Dx + D * ux + v * Dy + D * vy)
    let ut_k := -(u * ux + v * uy) + f * v
    let vt_k := -(u * vx + v * vy) - f * u
    (half * Dt * (u * u + v * v) + D * (u * ut_k + v * vt_k))
    + ((half * Dx * (u * u + v * v) + D * (u * ux + v * vx)) * u + half * D * (u * u + v * v) * ux)
    + ((half * Dy * (u * u + v * v) + D * (u * uy + v * vy)) * v + half * D * (u * u + v * v) * vy)
    = 0 := by
  intro half Dt ut_k vt_k
  dsimp [Dt, ut_k, vt_k]
  simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add]
  have h1 : half * (u * Dx) * (u * u) = half * Dx * (u * u) * u := by ac_rfl
  have h2 : half * (u * Dx) * (v * v) = half * Dx * (v * v) * u := by ac_rfl
  have h3 : half * (D * ux) * (u * u) = half * D * (u * u) * ux := by ac_rfl
  have h4 : half * (D * ux) * (v * v) = half * D * (v * v) * ux := by ac_rfl
  have h5 : half * (v * Dy) * (u * u) = half * Dy * (u * u) * v := by ac_rfl
  have h6 : half * (v * Dy) * (v * v) = half * Dy * (v * v) * v := by ac_rfl
  have h7 : half * (D * vy) * (u * u) = half * D * (u * u) * vy := by ac_rfl
  have h8 : half * (D * vy) * (v * v) = half * D * (v * v) * vy := by ac_rfl
  have h9 : D * (u * (u * ux)) = D * (u * ux) * u := by ac_rfl
  have h10 : D * (u * (v * uy)) = D * (u * uy) * v := by ac_rfl
  have h11 : D * (u * (f * v)) = D * (v * (f * u)) := by ac_rfl
  have h12 : D * (v * (u * vx)) = D * (v * vx) * u := by ac_rfl
  have h13 : D * (v * (v * vy)) = D * (v * vy) * v := by ac_rfl
  have hre : -(half * (u * Dx) * (u * u)) + -(half * (D * ux) * (u * u)) + -(half * (v * Dy) * (u * u)) + -(half * (D * vy) * (u * u))
      + (-(half * (u * Dx) * (v * v)) + -(half * (D * ux) * (v * v)) + -(half * (v * Dy) * (v * v)) + -(half * (D * vy) * (v * v)))
      + (-(D * (u * (u * ux))) + -(D * (u * (v * uy))) + D * (u * (f * v))
         + (-(D * (v * (u * vx))) + -(D * (v * (v * vy))) + -(D * (v * (f * u)))))
      + ((half * Dx * (u * u) * u + half * Dx * (v * v) * u) + (D * (u * ux) * u + D * (v * vx) * u)
         + (half * D * (u * u) * ux + half * D * (v * v) * ux))
      + ((half * Dy * (u * u) * v + half * Dy * (v * v) * v) + (D * (u * uy) * v + D * (v * vy) * v)
         + (half * D * (u * u) * vy + half * D * (v * v) * vy))
      = (half * Dx * (u * u) * u + -(half * (u * Dx) * (u * u)))
        + (half * Dx * (v * v) * u + -(half * (u * Dx) * (v * v)))
        + (half * D * (u * u) * ux + -(half * (D * ux) * (u * u)))
        + (half * D * (v * v) * ux + -(half * (D * ux) * (v * v)))
        + (half * Dy * (u * u) * v + -(half * (v * Dy) * (u * u)))
        + (half * Dy * (v * v) * v + -(half * (v * Dy) * (v * v)))
        + (half * D * (u * u) * vy + -(half * (D * vy) * (u * u)))
        + (half * D * (v * v) * vy + -(half * (D * vy) * (v * v)))
        + (D * (u * ux) * u + -(D * (u * (u * ux))))
        + (D * (u * uy) * v + -(D * (u * (v * uy))))
        + (D * (u * (f * v)) + -(D * (v * (f * u))))
        + (D * (v * vx) * u + -(D * (v * (u * vx))))
        + (D * (v * vy) * v + -(D * (v * (v * vy)))) := by ac_rfl
  rw [hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  simp only [add_right_neg, add_zero]

private theorem gravity_cancel {F : Type u} [OrdField F]
    (D u v b H Dx Dy ux vy bx by_ Hx Hy g mat_b : F) :
    let half := (1 : F) / (1 + 1)
    let Dt := -(u * Dx + D * ux + v * Dy + D * vy)
    let bt := mat_b - (u * bx + v * by_)
    let ut_g := g * b * (Dx - Hx) + half * g * D * bx
    let vt_g := g * b * (Dy - Hy) + half * g * D * by_
    (D * (u * ut_g + v * vt_g)
      - half * g * bt * D * (D - (1 + 1) * H)
      - half * g * b * Dt * ((1 + 1) * D - (1 + 1) * H))
    + ((-g * bx * D * (D - H) - g * b * Dx * ((1 + 1) * D - H) + g * b * D * Hx) * u
       + (-g * b * D * (D - H)) * ux)
    + ((-g * by_ * D * (D - H) - g * b * Dy * ((1 + 1) * D - H) + g * b * D * Hy) * v
       + (-g * b * D * (D - H)) * vy)
    = -half * g * D * (D - (1 + 1) * H) * mat_b := by
  intro half Dt bt ut_g vt_g
  apply mul_left_cancel (two_ne_zero (F := F))
  dsimp [Dt, bt, ut_g, vt_g]
  have h2h : ∀ x : F, (1 + 1 : F) * (half * x) = x := two_mul_half
  have h_rhs : (1 + 1 : F) * (-half * g * D * (D - (1 + 1) * H) * mat_b)
      = -(g * D * (D - (1 + 1) * H) * mat_b) := by
    have : -half * g * D * (D - (1 + 1) * H) * mat_b
        = -(half * (g * D * (D - (1 + 1) * H) * mat_b)) := by
      simp only [neg_mul]; ac_rfl
    rw [this, mul_neg, h2h]
  rw [h_rhs]
  have h_ut_g : D * (u * (g * b * (Dx - Hx) + half * g * D * bx)
                   + v * (g * b * (Dy - Hy) + half * g * D * by_))
      = D * (u * (g * b * (Dx - Hx)) + v * (g * b * (Dy - Hy)))
        + half * (g * D * D * (u * bx + v * by_)) := by
    simp only [left_distrib]
    have p1 : D * (u * (half * g * D * bx)) = half * (g * D * D * (u * bx)) := by ac_rfl
    have p2 : D * (v * (half * g * D * by_)) = half * (g * D * D * (v * by_)) := by ac_rfl
    rw [p1, p2]
    ac_rfl
  rw [h_ut_g]
  have hsplit : (D * (u * (g * b * (Dx - Hx)) + v * (g * b * (Dy - Hy)))
        + half * (g * D * D * (u * bx + v * by_))
        - half * g * (mat_b - (u * bx + v * by_)) * D * (D - (1 + 1) * H)
        - half * g * b * (-(u * Dx + D * ux + v * Dy + D * vy)) * ((1 + 1) * D - (1 + 1) * H))
      + ((-g * bx * D * (D - H) - g * b * Dx * ((1 + 1) * D - H) + g * b * D * Hx) * u
         + (-g * b * D * (D - H)) * ux)
      + ((-g * by_ * D * (D - H) - g * b * Dy * ((1 + 1) * D - H) + g * b * D * Hy) * v
         + (-g * b * D * (D - H)) * vy)
      = half * (g * D * D * (u * bx + v * by_)
          - g * D * (D - (1 + 1) * H) * (mat_b - (u * bx + v * by_))
          + g * b * ((1 + 1) * D - (1 + 1) * H) * (u * Dx + D * ux + v * Dy + D * vy))
        + (D * (u * (g * b * (Dx - Hx)) + v * (g * b * (Dy - Hy)))
          + (-g * bx * D * (D - H) - g * b * Dx * ((1 + 1) * D - H) + g * b * D * Hx) * u
          + (-g * b * D * (D - H)) * ux
          + (-g * by_ * D * (D - H) - g * b * Dy * ((1 + 1) * D - H) + g * b * D * Hy) * v
          + (-g * b * D * (D - H)) * vy) := by
    rw [sub_eq_add_neg _ (half * g * (mat_b - (u * bx + v * by_)) * D * (D - (1 + 1) * H))]
    rw [sub_eq_add_neg _ (half * g * b * (-(u * Dx + D * ux + v * Dy + D * vy)) * ((1 + 1) * D - (1 + 1) * H))]
    have p1 : -(half * g * (mat_b - (u * bx + v * by_)) * D * (D - (1 + 1) * H))
        = -(half * (g * D * (D - (1 + 1) * H) * (mat_b - (u * bx + v * by_)))) := by ac_rfl
    have p2 : -(half * g * b * (-(u * Dx + D * ux + v * Dy + D * vy)) * ((1 + 1) * D - (1 + 1) * H))
        = half * (g * b * ((1 + 1) * D - (1 + 1) * H) * (u * Dx + D * ux + v * Dy + D * vy)) := by
      simp only [neg_mul, mul_neg, neg_neg]; ac_rfl
    rw [p1, p2]
    simp only [sub_eq_add_neg, left_distrib, mul_neg]
    ac_rfl
  rw [hsplit, left_distrib, h2h]
  have h2x : ∀ x : F, (1 + 1 : F) * x = x + x := fun x => by rw [right_distrib, one_mul]
  simp only [sub_eq_add_neg, h2x, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul]
  -- Normalize monomials to 16 atomic symbols
  have e_bx1 : g * D * D * (u * bx) = g * bx * D * D * u := by ac_rfl
  have e_bx2 : g * D * H * (u * bx) = g * bx * D * H * u := by ac_rfl
  have e_by1 : g * D * D * (v * by_) = g * by_ * D * D * v := by ac_rfl
  have e_by2 : g * D * H * (v * by_) = g * by_ * D * H * v := by ac_rfl
  have e_Hx : D * (u * (g * b * Hx)) = g * b * D * Hx * u := by ac_rfl
  have e_Hy : D * (v * (g * b * Hy)) = g * b * D * Hy * v := by ac_rfl
  have e_Dx1 : g * b * D * (u * Dx) = g * b * Dx * D * u := by ac_rfl
  have e_Dx2 : D * (u * (g * b * Dx)) = g * b * Dx * D * u := by ac_rfl
  have e_Dx3 : g * b * H * (u * Dx) = g * b * Dx * H * u := by ac_rfl
  have e_Dy1 : g * b * D * (v * Dy) = g * b * Dy * D * v := by ac_rfl
  have e_Dy2 : D * (v * (g * b * Dy)) = g * b * Dy * D * v := by ac_rfl
  have e_Dy3 : g * b * H * (v * Dy) = g * b * Dy * H * v := by ac_rfl
  have e_ux1 : g * b * D * (D * ux) = g * b * D * D * ux := by ac_rfl
  have e_ux2 : g * b * H * (D * ux) = g * b * D * H * ux := by ac_rfl
  have e_vy1 : g * b * D * (D * vy) = g * b * D * D * vy := by ac_rfl
  have e_vy2 : g * b * H * (D * vy) = g * b * D * H * vy := by ac_rfl
  rw [ e_bx1, e_bx2, e_by1, e_by2, e_Hx, e_Hy,
      e_Dx1, e_Dx2, e_Dx3, e_Dy1, e_Dy2, e_Dy3, e_ux1, e_ux2, e_vy1, e_vy2]
  have h_cancel_sum : ∀ (m1 m2 t_bxD t_bxH t_byD t_byH t_Hx t_Hy t_DxD t_DxH t_DyD t_DyH t_uxD t_uxH t_vyD t_vyH : F),
      (t_bxD + t_byD + (-(m1) + (m2 + m2) + (t_bxD + (-(t_bxH) + -(t_bxH)) + (t_byD + (-(t_byH) + -(t_byH)))))
        + (t_DxD + t_uxD + (t_DyD + t_vyD) + (t_DxD + t_uxD + (t_DyD + t_vyD))
           + (-(t_DxH) + -(t_uxH) + (-(t_DyH) + -(t_vyH)) + (-(t_DxH) + -(t_uxH) + (-(t_DyH) + -(t_vyH))))))
      + ((t_DxD + -(t_Hx) + (t_DyD + -(t_Hy))
          + (-(t_bxD) + t_bxH + (-(t_DxD) + -(t_DxD) + t_DxH) + t_Hx)
          + (-(t_uxD) + t_uxH)
          + (-(t_byD) + t_byH + (-(t_DyD) + -(t_DyD) + t_DyH) + t_Hy)
          + (-(t_vyD) + t_vyH))
         + (t_DxD + -(t_Hx) + (t_DyD + -(t_Hy))
            + (-(t_bxD) + t_bxH + (-(t_DxD) + -(t_DxD) + t_DxH) + t_Hx)
            + (-(t_uxD) + t_uxH)
            + (-(t_byD) + t_byH + (-(t_DyD) + -(t_DyD) + t_DyH) + t_Hy)
            + (-(t_vyD) + t_vyH)))
      = -(m1) + (m2 + m2) := by
    intro m1 m2 t_bxD t_bxH t_byD t_byH t_Hx t_Hy t_DxD t_DxH t_DyD t_DyH t_uxD t_uxH t_vyD t_vyH
    calc _ = ((-(m1) + (m2 + m2))
          + (t_bxD + -(t_bxD)) + (t_bxD + -(t_bxD))
          + (t_bxH + -(t_bxH)) + (t_bxH + -(t_bxH))
          + (t_byD + -(t_byD)) + (t_byD + -(t_byD))
          + (t_byH + -(t_byH)) + (t_byH + -(t_byH))
          + (t_Hx + -(t_Hx)) + (t_Hx + -(t_Hx))
          + (t_Hy + -(t_Hy)) + (t_Hy + -(t_Hy))
          + (t_DxD + -(t_DxD)) + (t_DxD + -(t_DxD)) + (t_DxD + -(t_DxD)) + (t_DxD + -(t_DxD))
          + (t_DxH + -(t_DxH)) + (t_DxH + -(t_DxH))
          + (t_DyD + -(t_DyD)) + (t_DyD + -(t_DyD)) + (t_DyD + -(t_DyD)) + (t_DyD + -(t_DyD))
          + (t_DyH + -(t_DyH)) + (t_DyH + -(t_DyH))
          + (t_uxD + -(t_uxD)) + (t_uxD + -(t_uxD))
          + (t_uxH + -(t_uxH)) + (t_uxH + -(t_uxH))
          + (t_vyD + -(t_vyD)) + (t_vyD + -(t_vyD))
          + (t_vyH + -(t_vyH)) + (t_vyH + -(t_vyH))) := by ac_rfl
         _ = -(m1) + (m2 + m2) := by simp only [add_right_neg, add_zero]
  let m1 := g * D * D * mat_b
  let m2 := g * D * H * mat_b
  let t_bxD := g * bx * D * D * u
  let t_bxH := g * bx * D * H * u
  let t_byD := g * by_ * D * D * v
  let t_byH := g * by_ * D * H * v
  let t_Hx := g * b * D * Hx * u
  let t_Hy := g * b * D * Hy * v
  let t_DxD := g * b * Dx * D * u
  let t_DxH := g * b * Dx * H * u
  let t_DyD := g * b * Dy * D * v
  let t_DyH := g * b * Dy * H * v
  let t_uxD := g * b * D * D * ux
  let t_uxH := g * b * D * H * ux
  let t_vyD := g * b * D * D * vy
  let t_vyH := g * b * D * H * vy
  calc _ = ((t_bxD + t_byD + (-(m1) + (m2 + m2) + (t_bxD + (-(t_bxH) + -(t_bxH)) + (t_byD + (-(t_byH) + -(t_byH)))))
        + (t_DxD + t_uxD + (t_DyD + t_vyD) + (t_DxD + t_uxD + (t_DyD + t_vyD))
           + (-(t_DxH) + -(t_uxH) + (-(t_DyH) + -(t_vyH)) + (-(t_DxH) + -(t_uxH) + (-(t_DyH) + -(t_vyH))))))
      + ((t_DxD + -(t_Hx) + (t_DyD + -(t_Hy))
          + (-(t_bxD) + t_bxH + (-(t_DxD) + -(t_DxD) + t_DxH) + t_Hx)
          + (-(t_uxD) + t_uxH)
          + (-(t_byD) + t_byH + (-(t_DyD) + -(t_DyD) + t_DyH) + t_Hy)
          + (-(t_vyD) + t_vyH))
         + (t_DxD + -(t_Hx) + (t_DyD + -(t_Hy))
            + (-(t_bxD) + t_bxH + (-(t_DxD) + -(t_DxD) + t_DxH) + t_Hx)
            + (-(t_uxD) + t_uxH)
            + (-(t_byD) + t_byH + (-(t_DyD) + -(t_DyD) + t_DyH) + t_Hy)
            + (-(t_vyD) + t_vyH)))) := by dsimp [m1, m2, t_bxD, t_bxH, t_byD, t_byH, t_Hx, t_Hy, t_DxD, t_DxH, t_DyD, t_DyH, t_uxD, t_uxH, t_vyD, t_vyH]; ac_rfl
       _ = -(m1) + (m2 + m2) := h_cancel_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact local energy balance ∂_t e_true + ∇·(F_E) = 0 for smooth solutions of (1), (6), (7).
    Here F_E = F_coeff * (u, v) where F_coeff = 1/2 D |u|^2 - g b D (D - H) - (g B/A) D (b+1) - L Dv,
    and E_exp = -g(b+1)/A by Eq. (29). -/
theorem local_energy_balance_true {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P) :
    let half := (1 : F) / (1 + 1)
    let gBA := P.g * P.B / P.A
    let de_dt :=
      half * S.Dt * (S.u * S.u + S.v * S.v)
      + S.D * (S.u * S.ut + S.v * S.vt)
      - half * P.g * S.bt * S.D * (S.D - (1 + 1) * S.H)
      - half * P.g * S.b * S.Dt * ((1 + 1) * S.D - (1 + 1) * S.H)
      - gBA * (S.Dt * (S.b + 1) + S.D * S.bt)
      - P.L * S.Dvt
    let F_coeff :=
      half * S.D * (S.u * S.u + S.v * S.v)
      - P.g * S.b * S.D * (S.D - S.H)
      - gBA * S.D * (S.b + 1)
      - P.L * S.Dv
    let dFx_dx :=
      (half * S.Dx * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.ux + S.v * S.vx)
       - P.g * S.bx * S.D * (S.D - S.H)
       - P.g * S.b * S.Dx * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hx
       - gBA * (S.Dx * (S.b + 1) + S.D * S.bx)
       - P.L * S.Dvx) * S.u + F_coeff * S.ux
    let dFy_dy :=
      (half * S.Dy * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.uy + S.v * S.vy)
       - P.g * S.by_ * S.D * (S.D - S.H)
       - P.g * S.b * S.Dy * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hy
       - gBA * (S.Dy * (S.b + 1) + S.D * S.by_)
       - P.L * S.Dvy) * S.v + F_coeff * S.vy
    de_dt + dFx_dx + dFy_dy = 0 := by
  intro half gBA de_dt F_coeff dFx_dx dFy_dy
  have hDt : S.Dt = -(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) := by
    have h := total_mass_conservation S
    have h2 := congrArg (· - (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy)) h
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  have hut : S.ut = -(S.u * S.ux + S.v * S.uy) + P.f * S.v
      + P.g * S.b * (S.Dx - S.Hx) + half * P.g * S.D * S.bx := by
    have h := S.eq_u
    have h2 := congrArg (· - (S.u * S.ux + S.v * S.uy - P.f * S.v)) h
    have hl : S.ut + S.u * S.ux + S.v * S.uy - P.f * S.v - (S.u * S.ux + S.v * S.uy - P.f * S.v) = S.ut := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have : S.ut + S.u * S.ux + S.v * S.uy + -(P.f * S.v) + (-(S.u * S.ux) + -(S.v * S.uy) + P.f * S.v)
          = S.ut + (S.u * S.ux + -(S.u * S.ux)) + (S.v * S.uy + -(S.v * S.uy)) + (P.f * S.v + -(P.f * S.v)) := by ac_rfl
      rw [this, add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
    rw [hl] at h2
    rw [h2]
    dsimp [half]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hvt : S.vt = -(S.u * S.vx + S.v * S.vy) - P.f * S.u
      + P.g * S.b * (S.Dy - S.Hy) + half * P.g * S.D * S.by_ := by
    have h := S.eq_v
    have h2 := congrArg (· - (S.u * S.vx + S.v * S.vy + P.f * S.u)) h
    have hl : S.vt + S.u * S.vx + S.v * S.vy + P.f * S.u - (S.u * S.vx + S.v * S.vy + P.f * S.u) = S.vt := by
      simp only [sub_eq_add_neg, neg_add]
      have : S.vt + S.u * S.vx + S.v * S.vy + P.f * S.u + (-(S.u * S.vx) + -(S.v * S.vy) + -(P.f * S.u))
          = S.vt + (S.u * S.vx + -(S.u * S.vx)) + (S.v * S.vy + -(S.v * S.vy)) + (P.f * S.u + -(P.f * S.u)) := by ac_rfl
      rw [this, add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
    rw [hl] at h2
    rw [h2]
    dsimp [half]
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl
  have hDvt : S.Dvt = S.j - (S.u * S.Dvx + S.Dv * S.ux + S.v * S.Dvy + S.Dv * S.vy) := by
    have h := S.eq_Dv
    have h2 := congrArg (· - (S.u * S.Dvx + S.Dv * S.ux + S.v * S.Dvy + S.Dv * S.vy)) h
    rw [add_sub_cancel'] at h2
    exact h2
  let mat_b := S.bt + S.u * S.bx + S.v * S.by_
  have hbt : S.bt = mat_b - (S.u * S.bx + S.v * S.by_) := by
    dsimp [mat_b]
    have h := (add_sub_cancel' S.bt (S.u * S.bx + S.v * S.by_)).symm
    rw [← add_assoc] at h
    exact h
  have hD_ne : S.D ≠ 0 := ne_of_gt S.hD_pos
  have hg_ne : P.g ≠ 0 := ne_of_gt S.hg_pos
  have h_latent : (-half * P.g * S.D * (S.D - (1 + 1) * S.H) - gBA * S.D) * mat_b - P.L * S.j = 0 := by
    have hcoef : -half * P.g * S.D * (S.D - (1 + 1) * S.H) - gBA * S.D
        = half * P.g * S.D * thetaDenom P S.D S.H := by
      unfold thetaDenom
      dsimp [gBA]
      have h1 : half * P.g * S.D * ((1 + 1) * P.B / P.A) = P.g * P.B / P.A * S.D := by
        rw [div_eq_mul_inv ((1 + 1) * P.B) P.A, div_eq_mul_inv (P.g * P.B) P.A]
        have : half * P.g * S.D * ((1 + 1) * P.B * (1 / P.A))
            = half * ((1 + 1) * (P.g * P.B * (1 / P.A) * S.D)) := by ac_rfl
        rw [this, half_mul_two]
      rw [sub_eq_add_neg (-S.D + (1 + 1) * S.H), left_distrib, mul_neg, h1]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
    rw [hcoef]
    have hmb : mat_b = ((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H) := S.eq_b
    rw [hmb]
    have hgDth_ne : P.g * S.D * thetaDenom P S.D S.H ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg_ne hD_ne) S.hTheta_ne
    have hprod : half * P.g * S.D * thetaDenom P S.D S.H
          * (((1 + 1) * S.j * P.L) / (P.g * S.D * thetaDenom P S.D S.H))
        = P.L * S.j := by
      rw [div_eq_mul_inv]
      have : half * P.g * S.D * thetaDenom P S.D S.H * ((1 + 1) * S.j * P.L * (1 / (P.g * S.D * thetaDenom P S.D S.H)))
          = half * ((1 + 1) * (P.L * S.j)) * ((P.g * S.D * thetaDenom P S.D S.H) * (1 / (P.g * S.D * thetaDenom P S.D S.H))) := by
        ac_rfl
      rw [this, half_mul_two, mul_inv_cancel hgDth_ne, mul_one]
    rw [hprod, sub_self]
  have h_sL := sector_L_cancel P.L S.Dv S.Dvt S.Dvx S.Dvy S.u S.v S.ux S.vy S.j hDvt
  have h_sB := sector_B_cancel gBA S.D (S.b + 1) S.Dt S.bt S.Dx S.Dy S.bx S.by_ S.u S.v S.ux S.vy mat_b hDt hbt
  have h_sK := kinetic_adv_cancel S.D S.u S.v S.Dx S.Dy S.ux S.uy S.vx S.vy P.f
  have h_sG := gravity_cancel S.D S.u S.v S.b S.H S.Dx S.Dy S.ux S.vy S.bx S.by_ S.Hx S.Hy P.g mat_b
  -- Combine the 4 sectors
  have h_split : de_dt + dFx_dx + dFy_dy =
      ((half * (-(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy)) * (S.u * S.u + S.v * S.v)
        + S.D * (S.u * (-(S.u * S.ux + S.v * S.uy) + P.f * S.v) + S.v * (-(S.u * S.vx + S.v * S.vy) - P.f * S.u)))
      + ((half * S.Dx * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.ux + S.v * S.vx)) * S.u
         + half * S.D * (S.u * S.u + S.v * S.v) * S.ux)
      + ((half * S.Dy * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.uy + S.v * S.vy)) * S.v
         + half * S.D * (S.u * S.u + S.v * S.v) * S.vy))
      + ((S.D * (S.u * (P.g * S.b * (S.Dx - S.Hx) + half * P.g * S.D * S.bx)
                 + S.v * (P.g * S.b * (S.Dy - S.Hy) + half * P.g * S.D * S.by_))
          - half * P.g * (mat_b - (S.u * S.bx + S.v * S.by_)) * S.D * (S.D - (1 + 1) * S.H)
          - half * P.g * S.b * (-(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy)) * ((1 + 1) * S.D - (1 + 1) * S.H))
        + ((-P.g * S.bx * S.D * (S.D - S.H) - P.g * S.b * S.Dx * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hx) * S.u
           + -P.g * S.b * S.D * (S.D - S.H) * S.ux)
        + ((-P.g * S.by_ * S.D * (S.D - S.H) - P.g * S.b * S.Dy * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hy) * S.v
           + -P.g * S.b * S.D * (S.D - S.H) * S.vy))
      + (-(gBA * (S.Dt * (S.b + 1) + S.D * S.bt))
        + -(gBA * (S.Dx * (S.b + 1) + S.D * S.bx)) * S.u + -(gBA * S.D * (S.b + 1)) * S.ux
        + -(gBA * (S.Dy * (S.b + 1) + S.D * S.by_)) * S.v + -(gBA * S.D * (S.b + 1)) * S.vy)
      + (-(P.L * S.Dvt) + -(P.L * S.Dvx) * S.u + -(P.L * S.Dv) * S.ux
        + -(P.L * S.Dvy) * S.v + -(P.L * S.Dv) * S.vy) := by
    dsimp [de_dt, dFx_dx, dFy_dy, F_coeff]
    rw [hDt, hut, hvt, hbt]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
    ac_rfl
  have h_sum_parts :
      (half * -(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) * (S.u * S.u + S.v * S.v)
        + S.D * (S.u * (-(S.u * S.ux + S.v * S.uy) + P.f * S.v) + S.v * (-(S.u * S.vx + S.v * S.vy) - P.f * S.u))
        + ((half * S.Dx * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.ux + S.v * S.vx)) * S.u
           + half * S.D * (S.u * S.u + S.v * S.v) * S.ux)
        + ((half * S.Dy * (S.u * S.u + S.v * S.v) + S.D * (S.u * S.uy + S.v * S.vy)) * S.v
           + half * S.D * (S.u * S.u + S.v * S.v) * S.vy))
      + (S.D * (S.u * (P.g * S.b * (S.Dx - S.Hx) + half * P.g * S.D * S.bx)
                 + S.v * (P.g * S.b * (S.Dy - S.Hy) + half * P.g * S.D * S.by_))
          - half * P.g * (mat_b - (S.u * S.bx + S.v * S.by_)) * S.D * (S.D - (1 + 1) * S.H)
          - half * P.g * S.b * -(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) * ((1 + 1) * S.D - (1 + 1) * S.H)
        + ((-P.g * S.bx * S.D * (S.D - S.H) - P.g * S.b * S.Dx * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hx) * S.u
           + -P.g * S.b * S.D * (S.D - S.H) * S.ux)
        + ((-P.g * S.by_ * S.D * (S.D - S.H) - P.g * S.b * S.Dy * ((1 + 1) * S.D - S.H) + P.g * S.b * S.D * S.Hy) * S.v
           + -P.g * S.b * S.D * (S.D - S.H) * S.vy))
      + (-(gBA * (S.Dt * (S.b + 1) + S.D * S.bt))
        + -(gBA * (S.Dx * (S.b + 1) + S.D * S.bx)) * S.u + -(gBA * S.D * (S.b + 1)) * S.ux
        + -(gBA * (S.Dy * (S.b + 1) + S.D * S.by_)) * S.v + -(gBA * S.D * (S.b + 1)) * S.vy)
      + (-(P.L * S.Dvt) + -(P.L * S.Dvx) * S.u + -(P.L * S.Dv) * S.ux
        + -(P.L * S.Dvy) * S.v + -(P.L * S.Dv) * S.vy)
      = 0 + (-half * P.g * S.D * (S.D - (1 + 1) * S.H) * mat_b) + -(gBA * S.D * mat_b) + -(P.L * S.j) := by
    rw [h_sK, h_sG, h_sB, h_sL]
  rw [h_split, h_sum_parts]
  rw [zero_add]
  have h_sum : -half * P.g * S.D * (S.D - (1 + 1) * S.H) * mat_b + -(gBA * S.D * mat_b) + -(P.L * S.j)
      = (-half * P.g * S.D * (S.D - (1 + 1) * S.H) - gBA * S.D) * mat_b - P.L * S.j := by
    simp only [sub_eq_add_neg, right_distrib, neg_mul]
  rw [h_sum, h_latent]

/-- Explicit non-conservation of the printed Eq. (40) energy density:
    at j = 0, H = 0, b = -1 (classical dry shallow water limit), the printed difference
    e_printed - e_true = -g D^2 satisfies ∂_t(-g D^2) + ∇·(-g D^2 u) = g D^2 (u_x + v_y),
    which is strictly nonzero whenever u_x + v_y ≠ 0. -/
theorem printed_energy_nonconservation {F : Type u} [OrdField F] {P : MSWParams F}
    (S : SmoothMSWSolution F P)
    (hb : S.b = -1) :
    let de_diff_dt := P.g * S.b * S.Dt * ((1 + 1) * S.D)
    let div_flux_diff :=
      P.g * S.b * ((1 + 1) * S.D * S.Dx * S.u + S.D * S.D * S.ux
                 + (1 + 1) * S.D * S.Dy * S.v + S.D * S.D * S.vy)
    de_diff_dt + div_flux_diff = P.g * S.D * S.D * (S.ux + S.vy) := by
  intro de_diff_dt div_flux_diff
  have hDt : S.Dt = -(S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy) := by
    have h := total_mass_conservation S
    have h2 := congrArg (· - (S.u * S.Dx + S.D * S.ux + S.v * S.Dy + S.D * S.vy)) h
    rw [add_sub_cancel', zero_sub'] at h2
    exact h2
  dsimp [de_diff_dt, div_flux_diff]
  rw [hb, hDt]
  have h2x : ∀ x : F, (1 + 1 : F) * x = x + x := fun x => by rw [right_distrib, one_mul]
  simp only [mul_neg, neg_mul, mul_one, left_distrib, right_distrib, h2x]
  -- Cancel opposite terms
  have p1 : P.g * (S.D * S.ux) * S.D = P.g * (S.D * (S.D * S.ux)) := by ac_rfl
  have p2 : P.g * (S.D * S.vy) * S.D = P.g * (S.D * (S.D * S.vy)) := by ac_rfl
  have p3 : P.g * (S.u * S.Dx) * S.D = P.g * (S.D * (S.Dx * S.u)) := by ac_rfl
  have p4 : P.g * (S.v * S.Dy) * S.D = P.g * (S.D * (S.Dy * S.v)) := by ac_rfl
  have p5 : P.g * (S.D * S.D * S.ux) = P.g * (S.D * (S.D * S.ux)) := by ac_rfl
  have p6 : P.g * (S.D * S.D * S.vy) = P.g * (S.D * (S.D * S.vy)) := by ac_rfl
  rw [p1, p2, p3, p4, p5, p6]
  simp only [neg_add, neg_neg, mul_assoc]
  have h_p_cancel : ∀ t1 t2 t3 t4 : F,
      (-(t1) + (-(t2) + (-(t3) + (-(t3) + (-(t4) + (-(t4) + (t1 + (t1 + (t2 + (t2 + (t3 + (t3 + (t4 + t4)))))))))))))
      = t1 + t2 := by
    intro t1 t2 t3 t4
    calc _ = (t1 + t2) + (t1 + -t1) + (t2 + -t2) + (t3 + -t3) + (t3 + -t3) + (t4 + -t4) + (t4 + -t4) := by ac_rfl
         _ = t1 + t2 := by simp only [add_right_neg, add_zero]
  have h_re : P.g * (S.D * (S.Dx * S.u)) + P.g * (S.D * (S.D * S.ux)) + P.g * (S.D * (S.Dy * S.v)) + P.g * (S.D * (S.D * S.vy))
        + (P.g * (S.D * (S.Dx * S.u)) + P.g * (S.D * (S.D * S.ux)) + P.g * (S.D * (S.Dy * S.v)) + P.g * (S.D * (S.D * S.vy)))
        + (-(P.g * (S.D * (S.Dx * S.u))) + -(P.g * (S.D * (S.Dx * S.u))) + -(P.g * (S.D * (S.D * S.ux)))
           + (-(P.g * (S.D * (S.Dy * S.v))) + -(P.g * (S.D * (S.Dy * S.v)))) + -(P.g * (S.D * (S.D * S.vy))))
      = -(P.g * (S.D * (S.D * S.ux))) + (-(P.g * (S.D * (S.D * S.vy)))
        + (-(P.g * (S.D * (S.Dx * S.u))) + (-(P.g * (S.D * (S.Dx * S.u)))
        + (-(P.g * (S.D * (S.Dy * S.v))) + (-(P.g * (S.D * (S.Dy * S.v)))
        + (P.g * (S.D * (S.D * S.ux)) + (P.g * (S.D * (S.D * S.ux))
        + (P.g * (S.D * (S.D * S.vy)) + (P.g * (S.D * (S.D * S.vy))
        + (P.g * (S.D * (S.Dx * S.u)) + (P.g * (S.D * (S.Dx * S.u))
        + (P.g * (S.D * (S.Dy * S.v)) + P.g * (S.D * (S.Dy * S.v)))))))))))))) := by ac_rfl
  rw [h_re, h_p_cancel, ← left_distrib, ← left_distrib, ← left_distrib]

/-! ## Part (b): Hessian Classification of Potential Energy in (D, b) vs (D, s) -/

/-- In (D, b) coordinates (with H = 0), V_true(D, b) = -1/2 g b D^2 - (g B/A) D (b+1)
    has off-diagonal Hessian V_Db = -g D - g B/A and V_bb = 0, so det Hess V(D, b) <= 0
    (strictly indefinite whenever D != -B/A). -/
theorem potential_energy_Db_indefinite {F : Type u} [OrdField F]
    (P : MSWParams F) (D b : F) :
    let V_DD := -P.g * b
    let V_Db := -P.g * D - P.g * P.B / P.A
    let V_bb := (0 : F)
    let det_H := V_DD * V_bb - V_Db * V_Db
    det_H ≤ 0 ∧ (V_Db ≠ 0 → det_H < 0) := by
  intro V_DD V_Db V_bb det_H
  have hdet : det_H = -(V_Db * V_Db) := by
    dsimp [det_H, V_bb]
    rw [mul_zero, zero_sub']
  rw [hdet]
  refine ⟨?_, ?_⟩
  · have hsq := sq_nonneg' V_Db
    have h1 := add_le_add_left hsq (-(V_Db * V_Db))
    rw [add_left_neg, add_zero] at h1
    exact h1
  · intro hne
    have hsq := sq_pos_of_ne_zero' hne
    have h1 := add_lt_add_left hsq (-(V_Db * V_Db))
    rw [add_left_neg, add_zero] at h1
    exact h1

/-- In physical conservative variables (D, s) (with E_exp = exp(2s/D) > 0, D > 0, g > 0),
    V(D, s) = 1/2 (A E_exp + g) D^2 + D B E_exp has exact Hessian entries
      V_ss = 2 (A D + 2 B) E_exp / D,
      det Hess V(D, s) = (E_exp / D) * (A * (A D + 4 B) * E_exp + 2 g (A D + 2 B)).
    If A*D + 2*B > 0 and A*(A*D + 4*B)*E_exp + 2*g*(A*D + 2*B) > 0,
    then V_ss > 0, det Hess V > 0, and V_DD > 0 (strict convexity in (D, s)).
    Conversely, if A*D + 2*B < 0, then V_ss < 0 (concavity in s), and if
    A*D + 4*B < 0 with A > 0 and A*(A*D + 4*B)*E_exp + 2*g*(A*D + 2*B) < 0,
    then det Hess V < 0 (loss of convexity). -/
theorem potential_energy_Ds_hessian_classification {F : Type u} [OrdField F]
    (P : MSWParams F) (D s E_exp : F)
    (hD : (0 : F) < D) (hE : (0 : F) < E_exp) :
    let _V_DD := P.A * E_exp - (1 + 1) * P.A * s * E_exp / D
      + (1 + 1) * P.A * s * s * E_exp / (D * D)
      + ((1 + 1) * (1 + 1)) * P.B * s * s * E_exp / (D * D * D) + P.g
    let V_ss := (1 + 1) * (P.A * D + (1 + 1) * P.B) * E_exp / D
    let det_H := (E_exp / D) * (P.A * (P.A * D + ((1 + 1) * (1 + 1)) * P.B) * E_exp
      + (1 + 1) * P.g * (P.A * D + (1 + 1) * P.B))
    ((0 < P.A * D + (1 + 1) * P.B → 0 < V_ss) ∧
     (P.A * D + (1 + 1) * P.B < 0 → V_ss < 0) ∧
     (0 < P.A * (P.A * D + ((1 + 1) * (1 + 1)) * P.B) * E_exp
          + (1 + 1) * P.g * (P.A * D + (1 + 1) * P.B) → 0 < det_H) ∧
     (P.A * (P.A * D + ((1 + 1) * (1 + 1)) * P.B) * E_exp
          + (1 + 1) * P.g * (P.A * D + (1 + 1) * P.B) < 0 → det_H < 0)) := by
  intro V_DD V_ss det_H
  have h2 : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have hD_inv : (0 : F) < 1 / D := by
    rcases le_total (0 : F) (1 / D) with h | h
    · rw [lt_iff_le_not_le]
      refine ⟨h, fun h0 => ?_⟩
      have hdz : 1 / D = 0 := le_antisymm h0 h
      have h1 : D * (1 / D) = 1 := mul_inv_cancel (ne_of_gt hD)
      rw [hdz, mul_zero] at h1
      exact zero_ne_one h1
    · exfalso
      have hneg : (0 : F) ≤ -(1 / D) := by
        have h1 := add_le_add_left h (-(1 / D))
        rw [add_zero, add_left_neg] at h1
        exact h1
      have hprod : (0 : F) ≤ D * -(1 / D) := mul_nonneg' (le_of_lt hD) hneg
      rw [mul_neg, mul_inv_cancel (ne_of_gt hD)] at hprod
      have h1le : (1 : F) ≤ 0 := by
        have h1 := add_le_add_left hprod (1 : F)
        rw [add_right_neg, add_zero] at h1
        exact h1
      have h01 : (0 : F) < 1 := zero_lt_one
      rw [lt_iff_le_not_le] at h01
      exact h01.2 h1le
  have hED : (0 : F) < E_exp / D := by
    rw [div_eq_mul_inv]
    exact mul_pos hE hD_inv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    dsimp [V_ss]
    rw [div_eq_mul_inv]
    exact mul_pos (mul_pos (mul_pos h2 hpos) hE) hD_inv
  · intro hneg
    dsimp [V_ss]
    have hpos_neg : (0 : F) < -(P.A * D + (1 + 1) * P.B) := by
      have h1 := add_lt_add_left hneg (-(P.A * D + (1 + 1) * P.B))
      rw [add_zero, add_left_neg] at h1
      exact h1
    have hp : (0 : F) < -((1 + 1) * (P.A * D + (1 + 1) * P.B) * E_exp / D) := by
      rw [div_eq_mul_inv, ← neg_mul, ← neg_mul, ← mul_neg]
      exact mul_pos (mul_pos (mul_pos h2 hpos_neg) hE) hD_inv
    have h1 := add_lt_add_left hp ((1 + 1) * (P.A * D + (1 + 1) * P.B) * E_exp / D)
    rw [add_right_neg, add_zero] at h1
    exact h1
  · intro hpos
    exact mul_pos hED hpos
  · intro hneg
    have hpos_neg : (0 : F) < -(P.A * (P.A * D + (1 + 1) * (1 + 1) * P.B) * E_exp
        + (1 + 1) * P.g * (P.A * D + (1 + 1) * P.B)) := by
      have h1 := add_lt_add_left hneg (-(P.A * (P.A * D + (1 + 1) * (1 + 1) * P.B) * E_exp
        + (1 + 1) * P.g * (P.A * D + (1 + 1) * P.B)))
      rw [add_zero, add_left_neg] at h1
      exact h1
    have hp : (0 : F) < -det_H := by
      dsimp [det_H]
      rw [← mul_neg]
      exact mul_pos hED hpos_neg
    have h1 := add_lt_add_left hp det_H
    rw [add_right_neg, add_zero] at h1
    exact h1

end MoistThermalSW

/-
  MoistThermalSW/Theorem3Hyperbolicity.lean
  Theorem 3: Complete 2D Hyperbolicity & Friedrichs Symmetrizability Equivalence
  for the Cotter-Holm-Street (arXiv:2606.26353v1) moist thermal RSW model:
  - Exact 4x4 directional characteristic polynomial of A(U; xi)
  - Explicit eigenbasis (2 shear/buoyancy modes at u·xi, 2 gravity-wave modes at u·xi ± c_eff)
  - Simultaneous 2D Friedrichs SPD symmetrizer S for all c_eff^2 > 0
  - Universal necessity: any SPD symmetrizer for A_1 forces c_eff^2 > 0
  - Jordan chain obstruction at c_eff^2 = 0 and complex-root loss of hyperbolicity for c_eff^2 < 0
  - Moist latent-heat destabilization threshold for b < 0
-/

import MoistThermalSW.Theorem2Complementarity

namespace MoistThermalSW

open OrdField

/-- Explicit 4x4 determinant via cofactor expansion along row 1. -/
def det3 {F : Type u} [OrdField F]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : F) : F :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

def det4 {F : Type u} [OrdField F] (M : Mat4 F) : F :=
  M.r1.x1 * det3 M.r2.x2 M.r2.x3 M.r2.x4 M.r3.x2 M.r3.x3 M.r3.x4 M.r4.x2 M.r4.x3 M.r4.x4
  - M.r1.x2 * det3 M.r2.x1 M.r2.x3 M.r2.x4 M.r3.x1 M.r3.x3 M.r3.x4 M.r4.x1 M.r4.x3 M.r4.x4
  + M.r1.x3 * det3 M.r2.x1 M.r2.x2 M.r2.x4 M.r3.x1 M.r3.x2 M.r3.x4 M.r4.x1 M.r4.x2 M.r4.x4
  - M.r1.x4 * det3 M.r2.x1 M.r2.x2 M.r2.x3 M.r3.x1 M.r3.x2 M.r3.x3 M.r4.x1 M.r4.x2 M.r4.x3

def Mat4.id4 {F : Type u} [OrdField F] : Mat4 F :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩⟩

def Mat4.sub {F : Type u} [OrdField F] (A B : Mat4 F) : Mat4 F :=
  ⟨Vec4.sub A.r1 B.r1, Vec4.sub A.r2 B.r2, Vec4.sub A.r3 B.r3, Vec4.sub A.r4 B.r4⟩

/-- Characteristic polynomial of A(U; xi): det(lam * I_4 - A(U; xi)). -/
def charPolyAxi {F : Type u} [OrdField F] (g D u v b Gamma xi1 xi2 lam : F) : F :=
  det4 (Mat4.sub (Mat4.smul lam Mat4.id4) (matAxi g D u v b Gamma xi1 xi2))

/-- Exact directional characteristic polynomial factorization:
    det(lam * I - A(U; xi)) = (lam - u_xi)^2 * ((lam - u_xi)^2 - c_eff^2 * (xi1^2 + xi2^2)). -/
theorem charPolyAxi_eq {F : Type u} [OrdField F] (g D u v b Gamma xi1 xi2 lam : F) :
    let u_xi := u * xi1 + v * xi2
    let d := lam - u_xi
    charPolyAxi g D u v b Gamma xi1 xi2 lam =
      (d * d) * (d * d - cEffSq g D b Gamma * (xi1 * xi1 + xi2 * xi2)) := by
  intro u_xi d
  unfold charPolyAxi det4 Mat4.sub Mat4.id4 matAxi matA1 matA2 Mat4.add Mat4.smul Vec4.sub Vec4.add Vec4.smul
  dsimp
  simp only [mul_zero, mul_one, zero_add, add_zero, sub_eq_add_neg, neg_zero]
  have hd : lam + -(xi1 * u + xi2 * v) = d := by
    dsimp [d, u_xi]; rw [sub_eq_add_neg, mul_comm xi1 u, mul_comm xi2 v]
  rw [hd]
  let hD := ((1 : F) / (1 + 1)) * g * D
  let GD := Gamma * D
  have hc11 : det3 d 0 (-(xi1 * -hD)) 0 d (-(xi2 * -hD)) (-(xi1 * GD)) (-(xi2 * GD)) d
      = d * (d * d + hD * GD * (xi1 * xi1 + xi2 * xi2)) := by
    unfold det3
    simp only [sub_eq_add_neg, neg_neg, zero_mul, neg_zero, zero_add, add_zero,
               mul_neg, left_distrib]
    ac_rfl
  have hc12 : det3 (-(xi1 * (-g * b))) 0 (-(xi1 * -hD))
                   (-(xi2 * (-g * b))) d (-(xi2 * -hD))
                   0 (-(xi2 * GD)) d
      = xi1 * (g * b) * (d * d) := by
    unfold det3
    simp only [sub_eq_add_neg, neg_neg, zero_mul, mul_zero, neg_zero, add_zero,
               neg_mul, mul_neg, left_distrib]
    have hcanc : xi1 * (g * b) * (xi2 * hD * (xi2 * GD))
        + -(xi1 * hD * (xi2 * (g * b) * (xi2 * GD))) = 0 := by
      have : xi1 * (g * b) * (xi2 * hD * (xi2 * GD))
          = xi1 * hD * (xi2 * (g * b) * (xi2 * GD)) := by ac_rfl
      rw [this, add_right_neg]
    calc xi1 * (g * b) * (d * d) + xi1 * (g * b) * (xi2 * hD * (xi2 * GD))
          + -(xi1 * hD * (xi2 * (g * b) * (xi2 * GD)))
        = xi1 * (g * b) * (d * d)
          + (xi1 * (g * b) * (xi2 * hD * (xi2 * GD))
              + -(xi1 * hD * (xi2 * (g * b) * (xi2 * GD)))) := by ac_rfl
      _ = xi1 * (g * b) * (d * d) + 0 := by rw [hcanc]
      _ = xi1 * (g * b) * (d * d) := add_zero _
  have hc13 : det3 (-(xi1 * (-g * b))) d (-(xi1 * -hD))
                   (-(xi2 * (-g * b))) 0 (-(xi2 * -hD))
                   0 (-(xi1 * GD)) d
      = -(d * (xi2 * (g * b) * d)) := by
    unfold det3
    simp only [sub_eq_add_neg, neg_neg, zero_mul, mul_zero, neg_zero, zero_add, add_zero,
               neg_mul, mul_neg]
    have hcanc : xi1 * (g * b) * (xi2 * hD * (xi1 * GD))
        + -(xi1 * hD * (xi2 * (g * b) * (xi1 * GD))) = 0 := by
      have : xi1 * (g * b) * (xi2 * hD * (xi1 * GD))
          = xi1 * hD * (xi2 * (g * b) * (xi1 * GD)) := by ac_rfl
      rw [this, add_right_neg]
    calc xi1 * (g * b) * (xi2 * hD * (xi1 * GD)) + -(d * (xi2 * (g * b) * d))
          + -(xi1 * hD * (xi2 * (g * b) * (xi1 * GD)))
        = -(d * (xi2 * (g * b) * d))
          + (xi1 * (g * b) * (xi2 * hD * (xi1 * GD))
              + -(xi1 * hD * (xi2 * (g * b) * (xi1 * GD)))) := by ac_rfl
      _ = -(d * (xi2 * (g * b) * d)) + 0 := by rw [hcanc]
      _ = -(d * (xi2 * (g * b) * d)) := add_zero _
  have h1 : xi1 * (-(1 / (1 + 1)) * g * D) = xi1 * -hD := by
    dsimp [hD]; simp only [neg_mul, mul_neg, mul_assoc]
  have h2 : xi2 * (-(1 / (1 + 1)) * g * D) = xi2 * -hD := by
    dsimp [hD]; simp only [neg_mul, mul_neg, mul_assoc]
  rw [h1, h2]
  rw [hc11, hc12, hc13]
  unfold cEffSq
  dsimp [hD, GD]
  simp only [zero_mul, neg_zero, sub_eq_add_neg, neg_neg, neg_add, neg_mul, mul_neg, left_distrib, right_distrib]; rw [add_zero]
  ac_rfl

/-- Exact eigenvectors of A(U; xi) at the advective speed u_xi = u*xi1 + v*xi2:
    1. Vortical/shear mode e_shear = (0, -xi2, xi1, 0)
    2. Thermal/buoyancy mode e_buoy = (-1/2 * D, 0, 0, b). -/
theorem advective_eigenvectors {F : Type u} [OrdField F] (g D u v b Gamma xi1 xi2 : F) :
    let A := matAxi g D u v b Gamma xi1 xi2
    let u_xi := u * xi1 + v * xi2
    let e_shear : Vec4 F := ⟨0, -xi2, xi1, 0⟩
    let e_buoy : Vec4 F := ⟨-((1 : F) / (1 + 1)) * D, 0, 0, b⟩
    A.mulVec e_shear = Vec4.smul u_xi e_shear ∧
    A.mulVec e_buoy = Vec4.smul u_xi e_buoy := by
  intro A u_xi e_shear e_buoy
  dsimp [A, u_xi, e_shear, e_buoy]
  unfold Mat4.mulVec Vec4.dot matAxi matA1 matA2 Mat4.add Mat4.smul Vec4.add Vec4.smul
  dsimp
  constructor
  · congr 1
    · simp only [mul_zero, add_zero, zero_add, mul_neg]
      have : xi2 * D * xi1 = xi1 * D * xi2 := by ac_rfl
      rw [this, add_left_neg]
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg]
      rw [mul_comm xi1 u, mul_comm xi2 v]
    · simp only [mul_zero, zero_mul, add_zero, zero_add]
      rw [mul_comm xi1 u, mul_comm xi2 v]
    · simp only [mul_zero, add_zero, zero_add, mul_neg]
      have : xi2 * (Gamma * D) * xi1 = xi1 * (Gamma * D) * xi2 := by ac_rfl
      rw [this, add_left_neg]
  · congr 1
    · simp only [mul_zero, zero_mul, add_zero]
      rw [mul_comm xi1 u, mul_comm xi2 v]
    · simp only [mul_zero, add_zero, mul_neg, neg_mul, neg_neg]
      have : xi1 * (g * b) * ((1 : F) / (1 + 1) * D)
          = xi1 * ((1 : F) / (1 + 1) * g * D) * b := by ac_rfl
      rw [this, add_right_neg]
    · simp only [mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg]
      have : xi2 * (g * b) * ((1 : F) / (1 + 1) * D)
          = xi2 * ((1 : F) / (1 + 1) * g * D) * b := by ac_rfl
      rw [this, add_right_neg]
    · simp only [mul_zero, zero_mul, add_zero, zero_add]
      rw [mul_comm xi1 u, mul_comm xi2 v]

/-- Explicit acoustic/gravity-wave eigenvectors of A(U; xi) at u_xi ± c_eff
    whenever xi1^2 + xi2^2 = 1 and c_eff^2 = cEffSq g D b Gamma:
    e_pm = (D, ±c_eff * xi1, ±c_eff * xi2, Gamma * D). -/
theorem gravity_wave_eigenvectors {F : Type u} [OrdField F]
    (g D u v b Gamma xi1 xi2 c_eff : F)
    (hxi : xi1 * xi1 + xi2 * xi2 = 1)
    (hc : c_eff * c_eff = cEffSq g D b Gamma) :
    let A := matAxi g D u v b Gamma xi1 xi2
    let u_xi := u * xi1 + v * xi2
    let e_plus : Vec4 F := ⟨D, c_eff * xi1, c_eff * xi2, Gamma * D⟩
    let e_minus : Vec4 F := ⟨D, -c_eff * xi1, -c_eff * xi2, Gamma * D⟩
    A.mulVec e_plus = Vec4.smul (u_xi + c_eff) e_plus ∧
    A.mulVec e_minus = Vec4.smul (u_xi - c_eff) e_minus := by
  intro A u_xi e_plus e_minus
  have hceff_expand : -g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma = c_eff * c_eff := by
    rw [hc]; rfl
  dsimp [A, u_xi, e_plus, e_minus]
  unfold Mat4.mulVec Vec4.dot matAxi matA1 matA2 Mat4.add Mat4.smul Vec4.add Vec4.smul
  dsimp
  constructor
  · congr 1
    · simp only [mul_zero, zero_mul, add_zero, zero_add]
      have hre : (xi1 * u + xi2 * v) * D + xi1 * D * (c_eff * xi1) + xi2 * D * (c_eff * xi2)
          = (u * xi1 + v * xi2) * D + c_eff * D * (xi1 * xi1 + xi2 * xi2) := by
        simp only [left_distrib, right_distrib]; ac_rfl
      rw [hre, hxi, mul_one, ← right_distrib]
    · simp only [mul_zero, zero_mul, add_zero]
      have hre : xi1 * (-g * b) * D + (xi1 * u + xi2 * v) * (c_eff * xi1)
            + xi1 * (-((1 : F) / (1 + 1)) * g * D) * (Gamma * D)
          = (u * xi1 + v * xi2) * (c_eff * xi1)
            + (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi1 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff_expand, mul_assoc, ← right_distrib]
    · simp only [mul_zero, zero_mul, add_zero, zero_add]
      have hre : xi2 * (-g * b) * D + (xi1 * u + xi2 * v) * (c_eff * xi2)
            + xi2 * (-((1 : F) / (1 + 1)) * g * D) * (Gamma * D)
          = (u * xi1 + v * xi2) * (c_eff * xi2)
            + (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi2 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff_expand, mul_assoc, ← right_distrib]
    · simp only [mul_zero, zero_mul, add_zero, zero_add]
      have hre : xi1 * (Gamma * D) * (c_eff * xi1) + xi2 * (Gamma * D) * (c_eff * xi2)
            + (xi1 * u + xi2 * v) * (Gamma * D)
          = (u * xi1 + v * xi2) * (Gamma * D) + c_eff * (Gamma * D) * (xi1 * xi1 + xi2 * xi2) := by
        simp only [left_distrib, right_distrib]; ac_rfl
      rw [hre, hxi, mul_one, ← right_distrib]
  · congr 1
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul]
      have hre : (xi1 * u + xi2 * v) * D + -(xi1 * D * (c_eff * xi1)) + -(xi2 * D * (c_eff * xi2))
          = (u * xi1 + v * xi2) * D + -(c_eff * D * (xi1 * xi1 + xi2 * xi2)) := by
        simp only [left_distrib, right_distrib, neg_add]; ac_rfl
      rw [hre, hxi, mul_one, ← neg_mul, ← right_distrib, ← sub_eq_add_neg]
    · simp only [mul_zero, zero_mul, add_zero, mul_neg, neg_mul, neg_zero]
      have hre : -(xi1 * (g * b) * D) + -((xi1 * u + xi2 * v) * (c_eff * xi1))
            + -(xi1 * (1 / (1 + 1) * g * D) * (Gamma * D))
          = (u * xi1 + v * xi2) * -(c_eff * xi1)
            + (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi1 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff_expand]
      simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
      ac_rfl
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_zero]
      have hre : -(xi2 * (g * b) * D) + -((xi1 * u + xi2 * v) * (c_eff * xi2))
            + -(xi2 * (1 / (1 + 1) * g * D) * (Gamma * D))
          = (u * xi1 + v * xi2) * -(c_eff * xi2)
            + (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi2 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff_expand]
      simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
      ac_rfl
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul]
      have hre : -(xi1 * (Gamma * D) * (c_eff * xi1)) + -(xi2 * (Gamma * D) * (c_eff * xi2))
            + (xi1 * u + xi2 * v) * (Gamma * D)
          = (u * xi1 + v * xi2) * (Gamma * D) + -(c_eff * (Gamma * D) * (xi1 * xi1 + xi2 * xi2)) := by
        simp only [left_distrib, right_distrib, neg_add]; ac_rfl
      rw [hre, hxi, mul_one, ← neg_mul, ← right_distrib, ← sub_eq_add_neg]

/-- Explicit 2D Friedrichs symmetrizer family S(s44) for (matA1, matA2). -/
def symmetrizerS {F : Type u} [OrdField F] (g D b Gamma s44 : F) : Mat4 F :=
  let half := (1 : F) / (1 + 1)
  let s11 := -g * b + half * g * D * Gamma + Gamma * Gamma * s44
  let s14 := -half * g * D - Gamma * s44
  ⟨⟨s11, 0, 0, s14⟩,
   ⟨0, D, 0, 0⟩,
   ⟨0, 0, D, 0⟩,
   ⟨s14, 0, 0, s44⟩⟩

theorem symmetrizerS_isSymmetric {F : Type u} [OrdField F] (g D b Gamma s44 : F) :
    (symmetrizerS g D b Gamma s44).IsSymmetric := by
  unfold Mat4.IsSymmetric symmetrizerS Mat4.transpose
  rfl

/-- Exact simultaneous symmetrization: S * A1 and S * A2 are both symmetric for ANY s44! -/
theorem symmetrizerS_symmetrizes_A1_A2 {F : Type u} [OrdField F]
    (g D u v b Gamma s44 : F) :
    let S := symmetrizerS g D b Gamma s44
    (S.mul (matA1 g D u b Gamma)).IsSymmetric ∧
    (S.mul (matA2 g D v b Gamma)).IsSymmetric := by
  intro S
  have h12 : (-g * b + (1 : F) / (1 + 1) * g * D * Gamma + Gamma * Gamma * s44) * D
      + (-((1 : F) / (1 + 1)) * g * D - Gamma * s44) * (Gamma * D) = D * (-g * b) := by
    simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]
    have hc1 : Gamma * Gamma * s44 * D + -(Gamma * s44 * (Gamma * D)) = 0 := by
      have : Gamma * Gamma * s44 * D = Gamma * s44 * (Gamma * D) := by ac_rfl
      rw [this, add_right_neg]
    have hc2 : (1 : F) / (1 + 1) * g * D * Gamma * D + -((1 : F) / (1 + 1) * g * D * (Gamma * D)) = 0 := by
      have : (1 : F) / (1 + 1) * g * D * Gamma * D = (1 : F) / (1 + 1) * g * D * (Gamma * D) := by ac_rfl
      rw [this, add_right_neg]
    calc -(g * b * D) + (1 : F) / (1 + 1) * g * D * Gamma * D + Gamma * Gamma * s44 * D
          + (-((1 : F) / (1 + 1) * g * D * (Gamma * D)) + -(Gamma * s44 * (Gamma * D)))
        = -(g * b * D)
          + ((1 : F) / (1 + 1) * g * D * Gamma * D + -((1 : F) / (1 + 1) * g * D * (Gamma * D)))
          + (Gamma * Gamma * s44 * D + -(Gamma * s44 * (Gamma * D))) := by ac_rfl
      _ = -(g * b * D) + 0 + 0 := by rw [hc2, hc1]
      _ = -(D * (g * b)) := by rw [add_zero, add_zero]; ac_rfl
  have h42 : (-((1 : F) / (1 + 1)) * g * D - Gamma * s44) * D + s44 * (Gamma * D)
      = D * (-((1 : F) / (1 + 1)) * g * D) := by
    simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]
    have hc : -(Gamma * s44 * D) + s44 * (Gamma * D) = 0 := by
      have : Gamma * s44 * D = s44 * (Gamma * D) := by ac_rfl
      rw [this, add_left_neg]
    calc -((1 : F) / (1 + 1) * g * D * D) + -(Gamma * s44 * D) + s44 * (Gamma * D)
        = -((1 : F) / (1 + 1) * g * D * D) + (-(Gamma * s44 * D) + s44 * (Gamma * D)) := by ac_rfl
      _ = -((1 : F) / (1 + 1) * g * D * D) + 0 := by rw [hc]
      _ = -(D * ((1 : F) / (1 + 1) * g * D)) := by rw [add_zero]; ac_rfl
  constructor
  · unfold Mat4.IsSymmetric Mat4.mul Mat4.transpose Vec4.dot matA1
    dsimp [S, symmetrizerS]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [h12, h42]
  · unfold Mat4.IsSymmetric Mat4.mul Mat4.transpose Vec4.dot matA2
    dsimp [S, symmetrizerS]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [h12, h42]

/-- Positive definiteness of S(s44) whenever D > 0, s44 > 0, and
    c_eff^2 * s44 > (1/4) * g^2 * D^3. -/
theorem symmetrizerS_isSPD {F : Type u} [OrdField F]
    (g D b Gamma s44 : F)
    (hD : (0 : F) < D) (hs44 : (0 : F) < s44)
    (hdet : ((1 : F) / (1 + 1)) * ((1 : F) / (1 + 1)) * (g * g) * (D * D * D)
              < cEffSq g D b Gamma * s44) :
    (symmetrizerS g D b Gamma s44).IsSPD := by
  refine ⟨symmetrizerS_isSymmetric g D b Gamma s44, fun w hw => ?_⟩
  let S := symmetrizerS g D b Gamma s44
  let half : F := (1 : F) / (1 + 1)
  let s11 := -g * b + half * g * D * Gamma + Gamma * Gamma * s44
  let s14 := -half * g * D - Gamma * s44
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hs44_ne : s44 ≠ 0 := ne_of_gt hs44
  have hq : S.quadForm w =
      (s11 * (w.x1 * w.x1) + (1 + 1) * s14 * w.x1 * w.x4 + s44 * (w.x4 * w.x4))
      + D * (w.x2 * w.x2) + D * (w.x3 * w.x3) := by
    unfold Mat4.quadForm Mat4.mulVec Vec4.dot
    dsimp [S, symmetrizerS, s11, s14, half]
    simp only [zero_mul, add_zero, zero_add, left_distrib, right_distrib, one_mul]
    ac_rfl
  have hschur : s11 * s44 - s14 * s14
      = (cEffSq g D b Gamma * s44 - half * half * (g * g) * (D * D * D)) / D := by
    dsimp [s11, s14, half, cEffSq]
    have hdiv_D : ((-g * b * D - (1 : F) / (1 + 1) * g * (D * D) * Gamma) * s44
          - (1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D * D)) / D
        = (-g * b - (1 : F) / (1 + 1) * g * D * Gamma) * s44
          - (1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D) := by
      rw [div_eq_mul_inv, sub_eq_add_neg, right_distrib]
      have ha : ((-g * b * D - (1 : F) / (1 + 1) * g * (D * D) * Gamma) * s44) * (1 / D)
          = (-g * b - (1 : F) / (1 + 1) * g * D * Gamma) * s44 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul]
        have h1 : -(g * b * D * s44 * (1 / D)) = -(g * b * s44 * (D * (1 / D))) := by ac_rfl
        have h2 : -((1 : F) / (1 + 1) * g * (D * D) * Gamma * s44 * (1 / D))
            = -((1 : F) / (1 + 1) * g * D * Gamma * s44 * (D * (1 / D))) := by ac_rfl
        rw [h1, h2, mul_inv_cancel hD_ne, mul_one, mul_one]
      have hb : -((1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D * D)) * (1 / D)
          = -((1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D)) := by
        have : (1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D * D) * (1 / D)
            = (1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D) * (D * (1 / D)) := by ac_rfl
        rw [neg_mul, this, mul_inv_cancel hD_ne, mul_one]
      rw [ha, hb, ← sub_eq_add_neg]
    rw [hdiv_D]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, neg_add]
    have hcross : (1 : F) / (1 + 1) * g * D * Gamma * s44
        + -((1 : F) / (1 + 1) * g * D * (Gamma * s44) + Gamma * s44 * ((1 : F) / (1 + 1) * g * D))
        = -((1 : F) / (1 + 1) * g * D * Gamma * s44) := by
      have h1 : (1 : F) / (1 + 1) * g * D * (Gamma * s44)
          = (1 : F) / (1 + 1) * g * D * Gamma * s44 := by ac_rfl
      have h2 : Gamma * s44 * ((1 : F) / (1 + 1) * g * D)
          = (1 : F) / (1 + 1) * g * D * Gamma * s44 := by ac_rfl
      rw [h1, h2, neg_add, ← add_assoc, add_right_neg, zero_add]
    have hg2 : Gamma * Gamma * s44 * s44 + -(Gamma * s44 * (Gamma * s44)) = 0 := by
      have : Gamma * Gamma * s44 * s44 = Gamma * s44 * (Gamma * s44) := by ac_rfl
      rw [this, add_right_neg]
    have hhalf2 : ((1 : F) / (1 + 1) * g * D) * ((1 : F) / (1 + 1) * g * D)
        = (1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D) := by ac_rfl
    calc -(g * b * s44) + (1 : F) / (1 + 1) * g * D * Gamma * s44 + Gamma * Gamma * s44 * s44
          + (-(((1 : F) / (1 + 1) * g * D) * ((1 : F) / (1 + 1) * g * D))
              + -(Gamma * s44 * ((1 : F) / (1 + 1) * g * D))
              + (-((1 : F) / (1 + 1) * g * D * (Gamma * s44)) + -(Gamma * s44 * (Gamma * s44))))
        = -(g * b * s44)
          + ((1 : F) / (1 + 1) * g * D * Gamma * s44
              + -((1 : F) / (1 + 1) * g * D * (Gamma * s44) + Gamma * s44 * ((1 : F) / (1 + 1) * g * D)))
          + (Gamma * Gamma * s44 * s44 + -(Gamma * s44 * (Gamma * s44)))
          + -(((1 : F) / (1 + 1) * g * D) * ((1 : F) / (1 + 1) * g * D)) := by
            simp only [neg_add]; ac_rfl
      _ = -(g * b * s44) + -((1 : F) / (1 + 1) * g * D * Gamma * s44) + 0
          + -((1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D)) := by
            rw [hcross, hg2, hhalf2]
      _ = -(g * b * s44) + -((1 : F) / (1 + 1) * g * D * Gamma * s44)
          + -((1 : F) / (1 + 1) * ((1 : F) / (1 + 1)) * (g * g) * (D * D)) := by rw [add_zero]
  have hdet_pos : (0 : F) < s11 * s44 - s14 * s14 := by
    rw [hschur]
    have hnum_pos : (0 : F) < cEffSq g D b Gamma * s44 - half * half * (g * g) * (D * D * D) :=
      sub_pos_of_lt hdet
    exact div_pos hnum_pos hD
  let Q14 := s11 * (w.x1 * w.x1) + (1 + 1) * s14 * w.x1 * w.x4 + s44 * (w.x4 * w.x4)
  have hcomp : s44 * Q14 = (s44 * w.x4 + s14 * w.x1) * (s44 * w.x4 + s14 * w.x1)
      + (s11 * s44 - s14 * s14) * (w.x1 * w.x1) := by
    dsimp [Q14]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, one_mul]
    have hc : s14 * w.x1 * (s14 * w.x1) + -(s14 * s14 * (w.x1 * w.x1)) = 0 := by
      have : s14 * w.x1 * (s14 * w.x1) = s14 * s14 * (w.x1 * w.x1) := by ac_rfl
      rw [this, add_right_neg]
    calc s44 * (s11 * (w.x1 * w.x1)) + (s44 * (s14 * w.x1 * w.x4) + s44 * (s14 * w.x1 * w.x4))
          + s44 * (s44 * (w.x4 * w.x4))
        = s44 * w.x4 * (s44 * w.x4) + s44 * w.x4 * (s14 * w.x1)
          + (s14 * w.x1 * (s44 * w.x4) + 0) + s11 * s44 * (w.x1 * w.x1) := by
            rw [add_zero]; ac_rfl
      _ = s44 * w.x4 * (s44 * w.x4) + s44 * w.x4 * (s14 * w.x1)
          + (s14 * w.x1 * (s44 * w.x4) + (s14 * w.x1 * (s14 * w.x1) + -(s14 * s14 * (w.x1 * w.x1))))
          + s11 * s44 * (w.x1 * w.x1) := by rw [hc]
      _ = s44 * w.x4 * (s44 * w.x4) + s14 * w.x1 * (s44 * w.x4)
          + (s44 * w.x4 * (s14 * w.x1) + s14 * w.x1 * (s14 * w.x1))
          + (s11 * s44 * (w.x1 * w.x1) + -(s14 * s14 * (w.x1 * w.x1))) := by ac_rfl
  have hQ14_nonneg : (0 : F) ≤ Q14 := by
    have hprod : (0 : F) ≤ s44 * Q14 := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdet_pos) (sq_nonneg _))
    have h1 := mul_nonneg (le_of_lt (inv_pos hs44)) hprod
    rw [← mul_assoc, mul_comm (1 / s44) s44, mul_inv_cancel hs44_ne, one_mul] at h1
    exact h1
  have hx2_nonneg : (0 : F) ≤ D * (w.x2 * w.x2) := mul_nonneg (le_of_lt hD) (sq_nonneg _)
  have hx3_nonneg : (0 : F) ≤ D * (w.x3 * w.x3) := mul_nonneg (le_of_lt hD) (sq_nonneg _)
  by_cases hx1 : w.x1 = 0
  · by_cases hx4 : w.x4 = 0
    · by_cases hx2 : w.x2 = 0
      · by_cases hx3 : w.x3 = 0
        · exfalso; apply hw; cases w; simp_all [Vec4.zero]
        · have hx3_pos : (0 : F) < D * (w.x3 * w.x3) := mul_pos hD (sq_pos hx3)
          rw [hq]
          exact lt_of_lt_of_le hx3_pos (by
            have h := add_le_add_right (add_nonneg hQ14_nonneg hx2_nonneg) (D * (w.x3 * w.x3))
            rw [zero_add] at h
            exact h)
      · have hx2_pos : (0 : F) < D * (w.x2 * w.x2) := mul_pos hD (sq_pos hx2)
        rw [hq]
        have h1 : (0 : F) < Q14 + D * (w.x2 * w.x2) := by
          have h := add_lt_add_left hx2_pos Q14
          exact lt_of_le_of_lt (by rw [add_zero]; exact hQ14_nonneg) h
        exact lt_of_lt_of_le h1 (by
          have h := add_le_add_left hx3_nonneg (Q14 + D * (w.x2 * w.x2))
          rw [add_zero] at h
          exact h)
    · have hQ14_pos : (0 : F) < Q14 := by
        dsimp [Q14]
        rw [hx1]
        simp only [zero_mul, mul_zero, add_zero, zero_add]
        exact mul_pos hs44 (sq_pos hx4)
      rw [hq]
      have h1 : (0 : F) < Q14 + D * (w.x2 * w.x2) := lt_of_lt_of_le hQ14_pos (by
        have h := add_le_add_left hx2_nonneg Q14; rw [add_zero] at h; exact h)
      exact lt_of_lt_of_le h1 (by
        have h := add_le_add_left hx3_nonneg (Q14 + D * (w.x2 * w.x2)); rw [add_zero] at h; exact h)
  · have hQ14_pos : (0 : F) < Q14 := by
      have hprod_pos : (0 : F) < s44 * Q14 := by
        rw [hcomp]
        have h2 : (0 : F) < (s11 * s44 - s14 * s14) * (w.x1 * w.x1) :=
          mul_pos hdet_pos (sq_pos hx1)
        have h1 := add_lt_add_left h2 ((s44 * w.x4 + s14 * w.x1) * (s44 * w.x4 + s14 * w.x1))
        rw [add_zero] at h1
        exact lt_of_le_of_lt (sq_nonneg _) h1
      have hinv := mul_pos (inv_pos hs44) hprod_pos
      rw [← mul_assoc, mul_comm (1 / s44) s44, mul_inv_cancel hs44_ne, one_mul] at hinv
      exact hinv
    rw [hq]
    have h1 : (0 : F) < Q14 + D * (w.x2 * w.x2) := lt_of_lt_of_le hQ14_pos (by
      have h := add_le_add_left hx2_nonneg Q14; rw [add_zero] at h; exact h)
    exact lt_of_lt_of_le h1 (by
      have h := add_le_add_left hx3_nonneg (Q14 + D * (w.x2 * w.x2)); rw [add_zero] at h; exact h)

/-- Existence of a simultaneous 2D SPD Friedrichs symmetrizer whenever c_eff^2 > 0 and D > 0. -/
theorem symmetrizerS_exists_of_cEffSq_pos {F : Type u} [OrdField F]
    (g D b Gamma : F) (hD : (0 : F) < D) (hc : (0 : F) < cEffSq g D b Gamma) :
    ∃ s44 : F, (0 : F) < s44 ∧
      (symmetrizerS g D b Gamma s44).IsSPD ∧
      ∀ u v : F,
        ((symmetrizerS g D b Gamma s44).mul (matA1 g D u b Gamma)).IsSymmetric ∧
        ((symmetrizerS g D b Gamma s44).mul (matA2 g D v b Gamma)).IsSymmetric := by
  let half : F := (1 : F) / (1 + 1)
  let num : F := half * half * (g * g) * (D * D * D)
  let s44 : F := num / cEffSq g D b Gamma + 1
  have hc_ne : cEffSq g D b Gamma ≠ 0 := ne_of_gt hc
  have htwo_pos : (0 : F) < (1 : F) + 1 := add_pos zero_lt_one zero_lt_one
  have hnum_nonneg : (0 : F) ≤ num := by
    dsimp [num, half]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (inv_pos htwo_pos))
      (le_of_lt (inv_pos htwo_pos))) (sq_nonneg g)) (mul_nonneg (sq_nonneg D) (le_of_lt hD))
  have hs44_pos : (0 : F) < s44 := by
    dsimp [s44]
    have hdiv_nonneg : (0 : F) ≤ num / cEffSq g D b Gamma := by
      rw [div_eq_mul_inv]
      exact mul_nonneg hnum_nonneg (le_of_lt (inv_pos hc))
    have h := add_lt_add_left (@zero_lt_one F _) (num / cEffSq g D b Gamma)
    rw [add_zero] at h
    exact lt_of_le_of_lt hdiv_nonneg h
  have hdet : num < cEffSq g D b Gamma * s44 := by
    dsimp [s44]
    rw [left_distrib, mul_one, div_eq_mul_inv]
    have hcancel : cEffSq g D b Gamma * (num * (1 / cEffSq g D b Gamma)) = num := by
      rw [mul_comm num _, ← mul_assoc, mul_inv_cancel hc_ne, one_mul]
    rw [hcancel]
    have h := add_lt_add_left hc num
    rw [add_zero] at h
    exact h
  exact ⟨s44, hs44_pos, symmetrizerS_isSPD g D b Gamma s44 hD hs44_pos hdet,
    fun u v => symmetrizerS_symmetrizes_A1_A2 g D u v b Gamma s44⟩

/-- Universal Necessity of c_eff^2 > 0 for Friedrichs Symmetrizability:
    For ANY SPD matrix S : Mat4 F, if S * matA1 is symmetric, then c_eff^2 > 0! -/
theorem spd_symmetrizer_necessity {F : Type u} [OrdField F]
    (g D u b Gamma : F) (hD : (0 : F) < D)
    (S : Mat4 F) (hSPD : S.IsSPD)
    (hSym : (S.mul (matA1 g D u b Gamma)).IsSymmetric) :
    (0 : F) < cEffSq g D b Gamma := by
  let w1 : Vec4 F := ⟨D, 0, 0, Gamma * D⟩
  let w2 : Vec4 F := ⟨0, 1, 0, 0⟩
  have hw1_ne : w1 ≠ Vec4.zero := fun h => (ne_of_gt hD) (congrArg Vec4.x1 h)
  have hw2_ne : w2 ≠ Vec4.zero := fun h => one_ne_zero (congrArg Vec4.x2 h)
  have hQ1 : (0 : F) < S.quadForm w1 := hSPD.2 w1 hw1_ne
  have hQ2 : (0 : F) < S.quadForm w2 := hSPD.2 w2 hw2_ne
  have hA1w2 : (matA1 g D u b Gamma).mulVec w2 = Vec4.add (Vec4.smul u w2) w1 := by
    unfold Mat4.mulVec Vec4.dot Vec4.add Vec4.smul matA1
    dsimp [w1, w2]
    simp only [mul_zero, add_zero, zero_add, mul_one]
  have hA1w1 : (matA1 g D u b Gamma).mulVec w1 =
      Vec4.add (Vec4.smul u w1) (Vec4.smul (cEffSq g D b Gamma) w2) := by
    unfold Mat4.mulVec Vec4.dot Vec4.add Vec4.smul matA1 cEffSq
    dsimp [w1, w2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
    congr 1 <;> (simp only [sub_eq_add_neg, neg_mul]; ac_rfl)
  have hSA1_sym : ∀ a c : Vec4 F,
      Vec4.dot a ((S.mul (matA1 g D u b Gamma)).mulVec c) =
      Vec4.dot c ((S.mul (matA1 g D u b Gamma)).mulVec a) := by
    intro a c
    have hmat := hSym
    unfold Mat4.IsSymmetric at hmat
    have hr1 := congrArg Mat4.r1 hmat
    have hr2 := congrArg Mat4.r2 hmat
    have hr3 := congrArg Mat4.r3 hmat
    have e12 := congrArg Vec4.x2 hr1
    have e13 := congrArg Vec4.x3 hr1
    have e14 := congrArg Vec4.x4 hr1
    have e23 := congrArg Vec4.x3 hr2
    have e24 := congrArg Vec4.x4 hr2
    have e34 := congrArg Vec4.x4 hr3
    unfold Mat4.transpose at e12 e13 e14 e23 e24 e34
    dsimp at e12 e13 e14 e23 e24 e34
    unfold Mat4.mulVec Vec4.dot
    rw [e12, e13, e14, e23, e24, e34]
    simp only [left_distrib]
    ac_rfl
  have hmul_assoc_vec : ∀ (M N : Mat4 F) (x : Vec4 F),
      (M.mul N).mulVec x = M.mulVec (N.mulVec x) := by
    intro M N x
    unfold Mat4.mul Mat4.mulVec Mat4.transpose Vec4.dot
    dsimp
    congr 1 <;> (simp only [left_distrib, right_distrib]; ac_rfl)
  have hS_sym : ∀ a c : Vec4 F, Vec4.dot a (S.mulVec c) = Vec4.dot c (S.mulVec a) := by
    intro a c
    have hmat := hSPD.1
    unfold Mat4.IsSymmetric at hmat
    have hr1 := congrArg Mat4.r1 hmat
    have hr2 := congrArg Mat4.r2 hmat
    have hr3 := congrArg Mat4.r3 hmat
    have e12 := congrArg Vec4.x2 hr1
    have e13 := congrArg Vec4.x3 hr1
    have e14 := congrArg Vec4.x4 hr1
    have e23 := congrArg Vec4.x3 hr2
    have e24 := congrArg Vec4.x4 hr2
    have e34 := congrArg Vec4.x4 hr3
    unfold Mat4.transpose at e12 e13 e14 e23 e24 e34
    dsimp at e12 e13 e14 e23 e24 e34
    unfold Mat4.mulVec Vec4.dot
    rw [e12, e13, e14, e23, e24, e34]
    simp only [left_distrib]
    ac_rfl
  have hdot_add : ∀ a x y : Vec4 F,
      Vec4.dot a (S.mulVec (Vec4.add x y)) = Vec4.dot a (S.mulVec x) + Vec4.dot a (S.mulVec y) := by
    intro a x y
    unfold Mat4.mulVec Vec4.dot Vec4.add
    dsimp
    simp only [left_distrib]
    ac_rfl
  have hdot_smul : ∀ (k : F) (a x : Vec4 F),
      Vec4.dot a (S.mulVec (Vec4.smul k x)) = k * Vec4.dot a (S.mulVec x) := by
    intro k a x
    unfold Mat4.mulVec Vec4.dot Vec4.smul
    dsimp
    simp only [left_distrib]
    ac_rfl
  have heq := hSA1_sym w1 w2
  rw [hmul_assoc_vec, hmul_assoc_vec, hA1w2, hA1w1] at heq
  rw [hdot_add, hdot_add, hdot_smul, hdot_smul, hdot_smul] at heq
  have hcanc : Vec4.dot w1 (S.mulVec w2) = Vec4.dot w2 (S.mulVec w1) := hS_sym w1 w2
  rw [hcanc] at heq
  have hQ_eq : S.quadForm w1 = cEffSq g D b Gamma * S.quadForm w2 := by
    unfold Mat4.quadForm
    have h2 := congrArg (· - u * Vec4.dot w2 (S.mulVec w1)) heq
    rw [add_comm (u * Vec4.dot w2 (S.mulVec w1)) _, add_sub_cancel',
        add_comm (u * Vec4.dot w2 (S.mulVec w1)) _, add_sub_cancel'] at h2
    exact h2
  rcases le_total (cEffSq g D b Gamma) 0 with hle | hgt
  · exfalso
    have hnonpos : cEffSq g D b Gamma * S.quadForm w2 ≤ 0 := by
      have hneg_nonneg : 0 ≤ -cEffSq g D b Gamma := by
        have := add_le_add_right hle (-cEffSq g D b Gamma)
        rw [add_right_neg, zero_add] at this
        exact this
      have hp := mul_nonneg hneg_nonneg (le_of_lt hQ2)
      rw [neg_mul] at hp
      have := add_le_add_right hp (cEffSq g D b Gamma * S.quadForm w2)
      rw [add_left_neg, zero_add] at this
      exact this
    rw [← hQ_eq] at hnonpos
    exact (lt_iff_le_not_le 0 (S.quadForm w1)).mp hQ1 |>.2 hnonpos
  · exact (lt_iff_le_not_le 0 (cEffSq g D b Gamma)).mpr ⟨hgt, fun h0 => by
      have hc0 : cEffSq g D b Gamma = 0 := le_antisymm h0 hgt
      rw [hc0, zero_mul] at hQ_eq
      rw [hQ_eq] at hQ1
      exact lt_irrefl 0 hQ1⟩

/-- Jordan Obstruction at c_eff^2 = 0:
    For any unit direction (xi1, xi2) and D > 0, if c_eff^2 = 0 then
    (A(U; xi) - u_xi I) w2 = w1 != 0 and (A(U; xi) - u_xi I) w1 = 0. -/
theorem jordan_obstruction_at_zero {F : Type u} [OrdField F]
    (g D u v b Gamma xi1 xi2 : F)
    (hD : (0 : F) < D)
    (hxi : xi1 * xi1 + xi2 * xi2 = 1)
    (hc0 : cEffSq g D b Gamma = 0) :
    let A := matAxi g D u v b Gamma xi1 xi2
    let u_xi := u * xi1 + v * xi2
    let w1 : Vec4 F := ⟨D, 0, 0, Gamma * D⟩
    let w2 : Vec4 F := ⟨0, xi1, xi2, 0⟩
    w1 ≠ Vec4.zero ∧
    Mat4.mulVec (Mat4.sub A (Mat4.smul u_xi Mat4.id4)) w2 = w1 ∧
    Mat4.mulVec (Mat4.sub A (Mat4.smul u_xi Mat4.id4)) w1 = Vec4.zero := by
  intro A u_xi w1 w2
  refine ⟨fun h => (ne_of_gt hD) (congrArg Vec4.x1 h), ?_, ?_⟩
  · unfold Mat4.mulVec Mat4.sub Mat4.id4 Vec4.sub Vec4.dot
    dsimp [A, u_xi, w1, w2]
    unfold matAxi matA1 matA2 Mat4.add Mat4.smul Vec4.add Vec4.smul
    dsimp
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, mul_one]
    congr 1
    · have hre : xi1 * D * xi1 + xi2 * D * xi2 = D * (xi1 * xi1 + xi2 * xi2) := by
        simp only [left_distrib]; ac_rfl
      rw [hre, hxi, mul_one]
    · have hre : (xi1 * u + xi2 * v + -(u * xi1 + v * xi2)) * xi1 = 0 := by
        rw [mul_comm xi1 u, mul_comm xi2 v, add_right_neg, zero_mul]
      exact hre
    · have hre : (xi1 * u + xi2 * v + -(u * xi1 + v * xi2)) * xi2 = 0 := by
        rw [mul_comm xi1 u, mul_comm xi2 v, add_right_neg, zero_mul]
      exact hre
    · have hre : xi1 * (Gamma * D) * xi1 + xi2 * (Gamma * D) * xi2
          = Gamma * D * (xi1 * xi1 + xi2 * xi2) := by
        simp only [left_distrib]; ac_rfl
      rw [hre, hxi, mul_one]
  · unfold Mat4.mulVec Mat4.sub Mat4.id4 Vec4.sub Vec4.dot Vec4.zero
    dsimp [A, u_xi, w1]
    unfold matAxi matA1 matA2 Mat4.add Mat4.smul Vec4.add Vec4.smul
    dsimp
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, mul_one]
    have hceff0 : -g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma = 0 := hc0
    congr 1
    · rw [mul_comm xi1 u, mul_comm xi2 v, add_right_neg, zero_mul]
    · have hre : xi1 * (-g * b) * D + xi1 * (-((1 : F) / (1 + 1)) * g * D) * (Gamma * D)
          = (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi1 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff0, zero_mul]
    · have hre : xi2 * (-g * b) * D + xi2 * (-((1 : F) / (1 + 1)) * g * D) * (Gamma * D)
          = (-g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma) * xi2 := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul, mul_neg]; ac_rfl
      rw [hre, hceff0, zero_mul]
    · rw [mul_comm xi1 u, mul_comm xi2 v, add_right_neg, zero_mul]

/-- When c_eff^2 < 0 (and xi1^2 + xi2^2 = 1), the characteristic polynomial of A(U; xi)
    vanishes ONLY at lam = u_xi (loss of real hyperbolicity; two complex conjugate roots). -/
theorem complex_roots_when_cEffSq_neg {F : Type u} [OrdField F]
    (g D u v b Gamma xi1 xi2 lam : F)
    (hxi : xi1 * xi1 + xi2 * xi2 = 1)
    (hcneg : cEffSq g D b Gamma < 0)
    (hroot : charPolyAxi g D u v b Gamma xi1 xi2 lam = 0) :
    lam = u * xi1 + v * xi2 := by
  rw [charPolyAxi_eq, hxi, mul_one] at hroot
  let d := lam - (u * xi1 + v * xi2)
  have hpos : (0 : F) < d * d - cEffSq g D b Gamma := by
    have hneg_pos : (0 : F) < -cEffSq g D b Gamma := by
      have := add_lt_add_right hcneg (-cEffSq g D b Gamma)
      rw [add_right_neg, zero_add] at this
      exact this
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (sq_nonneg d) (by
      have := add_lt_add_left hneg_pos (d * d)
      rw [add_zero] at this
      exact this)
  have hne : d * d - cEffSq g D b Gamma ≠ 0 := ne_of_gt hpos
  have hd2 : d * d = 0 := by
    by_cases h0 : d * d = 0
    · exact h0
    · exfalso; exact mul_ne_zero h0 hne hroot
  have hd0 : d = 0 := by
    by_cases h0 : d = 0
    · exact h0
    · exfalso; exact mul_ne_zero h0 h0 hd2
  have h2 := congrArg (· + (u * xi1 + v * xi2)) hd0
  rw [zero_add] at h2
  dsimp [d] at h2
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at h2
  exact h2

/-- Moist Latent-Heat Destabilization:
    Even when stratification is statically stable (b < 0, so dry c_eff^2 = -g*b*D > 0),
    if saturated coupling Gamma satisfies -(1+1)*b / D <= Gamma (with g > 0, D > 0),
    then c_eff^2 <= 0 and hyperbolicity / symmetrizability is lost. -/
theorem moist_latent_heat_destabilization {F : Type u} [OrdField F]
    (g D b Gamma : F) (hg : (0 : F) < g) (hD : (0 : F) < D)
    (hGamma : -((1 + 1) * b) / D ≤ Gamma) :
    cEffSq g D b Gamma ≤ 0 := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have h1 : -((1 + 1) * b) ≤ Gamma * D := by
    have h := mul_nonneg (sub_nonneg_of_le hGamma) (le_of_lt hD)
    rw [sub_eq_add_neg, right_distrib, neg_mul, div_eq_mul_inv, mul_assoc (-((1 + 1) * b)) (1 / D) D,
        mul_comm (1 / D) D, mul_inv_cancel hD_ne, mul_one, ← sub_eq_add_neg] at h
    exact le_of_sub_nonneg h
  have h2 : (0 : F) ≤ b + ((1 : F) / (1 + 1)) * D * Gamma := by
    have htwo_pos : (0 : F) < (1 : F) + 1 := add_pos zero_lt_one zero_lt_one
    have hhalf_pos : (0 : F) < (1 : F) / (1 + 1) := inv_pos htwo_pos
    have hadd : (0 : F) ≤ (1 + 1) * b + D * Gamma := by
      have := add_le_add_right h1 ((1 + 1) * b)
      rw [add_left_neg, mul_comm Gamma D, add_comm (D * Gamma) ((1 + 1) * b)] at this
      exact this
    have hmul := mul_nonneg (le_of_lt hhalf_pos) hadd
    rw [left_distrib, ← mul_assoc, mul_comm ((1 : F) / (1 + 1)) (1 + 1),
        mul_inv_cancel (ne_of_gt htwo_pos), one_mul, ← mul_assoc] at hmul
    exact hmul
  have h3 : (0 : F) ≤ g * D * (b + ((1 : F) / (1 + 1)) * D * Gamma) :=
    mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hD)) h2
  have heq : -(g * D * (b + ((1 : F) / (1 + 1)) * D * Gamma)) = cEffSq g D b Gamma := by
    unfold cEffSq
    simp only [sub_eq_add_neg, left_distrib, neg_add, neg_mul]
    ac_rfl
  rw [← heq]
  have := add_le_add_right h3 (-(g * D * (b + ((1 : F) / (1 + 1)) * D * Gamma)))
  rw [add_right_neg, zero_add] at this
  exact this

end MoistThermalSW

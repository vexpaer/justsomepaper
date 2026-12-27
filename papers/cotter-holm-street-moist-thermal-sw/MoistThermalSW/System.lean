/-
  MoistThermalSW/System.lean
  Raw governing equations (1), (6), (7), (20), (29), (32), (37), (40) of
  Cotter, Holm & Street (arXiv:2606.26353v1, 2026) for the moist thermal
  rotating shallow water (MSW) model, plus 4x4 matrix/vector algebra.
-/

import MoistThermalSW.OrdField

namespace MoistThermalSW

open OrdField

/-! ## Physical parameters and thermodynamic quantities -/

structure MSWParams (F : Type u) where
  g : F        -- gravitational acceleration (g > 0)
  f : F        -- Coriolis parameter
  A : F        -- background lapse-rate enthalpy slope (A ≠ 0)
  B : F        -- reference enthalpy at z = 0
  L : F        -- latent heat constant
  deriving Repr

/-- Thermodynamic enthalpy-depth factor Θ(D, H) = -D + 2H - 2B/A from Eq. (7)/(37). -/
def thetaDenom {F : Type u} [OrdField F] (P : MSWParams F) (D H : F) : F :=
  -D + (1 + 1) * H - (1 + 1) * P.B / P.A

/-- Enthalpic Lagrangian density (Eq. 20) evaluated at (D, u, v, s, E_exp, Dv, H, R1, R2),
    where E_exp = exp(2s/D). -/
def lagrangianDensity {F : Type u} [OrdField F]
    (P : MSWParams F) (D u v R1 R2 E_exp Dv H : F) : F :=
  let half := (1 : F) / (1 + 1)
  half * D * (u * u + v * v) + D * (u * R1 + v * R2)
    - half * (P.A * E_exp + P.g) * D * (D - (1 + 1) * H)
    - D * P.B * E_exp + P.L * Dv

/-- Momentum variational derivative δℓ/δu = D(u + R) from Eq. (22). -/
def momVarU {F : Type u} [OrdField F] (D u R1 : F) : F := D * (u + R1)
def momVarV {F : Type u} [OrdField F] (D v R2 : F) : F := D * (v + R2)

/-- True conserved energy density from Legendre transform ⟨δℓ/δu, u⟩ - ℓ (Eq. 107)
    with gb = -A * exp(2s/D) - g (Eq. 29), which has -1/2 g b D (D - 2H). -/
def energyDensityTrue {F : Type u} [OrdField F]
    (P : MSWParams F) (D u v b E_exp Dv H : F) : F :=
  let half := (1 : F) / (1 + 1)
  half * D * (u * u + v * v) - half * P.g * b * D * (D - (1 + 1) * H)
    + D * P.B * E_exp - P.L * Dv

/-- Printed energy density in Eq. (40) of Cotter-Holm-Street, which has +1/2 g b D (D - 2H). -/
def energyDensityPrinted {F : Type u} [OrdField F]
    (P : MSWParams F) (D u v b E_exp Dv H : F) : F :=
  let half := (1 : F) / (1 + 1)
  half * D * (u * u + v * v) + half * P.g * b * D * (D - (1 + 1) * H)
    + D * P.B * E_exp - P.L * Dv

/-- Pointwise state and first-order space-time derivatives of a smooth solution
    to Eqs. (1), (6), (7) of Cotter-Holm-Street (2026) with ∂_t H = 0. -/
structure SmoothMSWSolution (F : Type u) [OrdField F] (P : MSWParams F) where
  D : F
  Dd : F
  Dv : F
  Dc : F
  u : F
  v : F
  b : F
  H : F
  j : F
  -- Spatial derivatives
  Dx : F
  Dy : F
  Ddx : F
  Ddy : F
  Dvx : F
  Dvy : F
  Dcx : F
  Dcy : F
  ux : F
  uy : F
  vx : F
  vy : F
  bx : F
  by_ : F
  Hx : F
  Hy : F
  -- Time derivatives
  Dt : F
  Ddt : F
  Dvt : F
  Dct : F
  ut : F
  vt : F
  bt : F
  -- Structural constraints
  hD_pos : (0 : F) < D
  hg_pos : (0 : F) < P.g
  hA_ne : P.A ≠ 0
  hTheta_ne : thetaDenom P D H ≠ 0
  hTotalDepth : D = Dd + Dv + Dc
  hTotalDepth_x : Dx = Ddx + Dvx + Dcx
  hTotalDepth_y : Dy = Ddy + Dvy + Dcy
  hTotalDepth_t : Dt = Ddt + Dvt + Dct
  -- Eq. (1): Species advection & phase-change equations
  eq_Dd : Ddt + (u * Ddx + Dd * ux + v * Ddy + Dd * vy) = 0
  eq_Dv : Dvt + (u * Dvx + Dv * ux + v * Dvy + Dv * vy) = j
  eq_Dc : Dct + (u * Dcx + Dc * ux + v * Dcy + Dc * vy) = -j
  -- Eq. (6): Momentum equations (2D)
  eq_u : ut + u * ux + v * uy - P.f * v =
    P.g * b * (Dx - Hx) + ((1 : F) / (1 + 1)) * P.g * D * bx
  eq_v : vt + u * vx + v * vy + P.f * u =
    P.g * b * (Dy - Hy) + ((1 : F) / (1 + 1)) * P.g * D * by_
  -- Eq. (7): Buoyancy equation
  eq_b : bt + u * bx + v * by_ =
    ((1 + 1) * j * P.L) / (P.g * D * thetaDenom P D H)

/-! ## 4x4 Vectors and Matrices over an Ordered Field -/

structure Vec4 (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F
  deriving Repr, DecidableEq

structure Mat4 (F : Type u) where
  r1 : Vec4 F
  r2 : Vec4 F
  r3 : Vec4 F
  r4 : Vec4 F
  deriving Repr, DecidableEq

def Vec4.dot {F : Type u} [OrdField F] (a b : Vec4 F) : F :=
  a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3 + a.x4 * b.x4

def Vec4.smul {F : Type u} [OrdField F] (c : F) (a : Vec4 F) : Vec4 F :=
  ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4⟩

def Vec4.add {F : Type u} [OrdField F] (a b : Vec4 F) : Vec4 F :=
  ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4⟩

def Vec4.sub {F : Type u} [OrdField F] (a b : Vec4 F) : Vec4 F :=
  ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4⟩

def Vec4.zero {F : Type u} [OrdField F] : Vec4 F := ⟨0, 0, 0, 0⟩

def Mat4.mulVec {F : Type u} [OrdField F] (M : Mat4 F) (v : Vec4 F) : Vec4 F :=
  ⟨Vec4.dot M.r1 v, Vec4.dot M.r2 v, Vec4.dot M.r3 v, Vec4.dot M.r4 v⟩

def Mat4.transpose {F : Type u} (M : Mat4 F) : Mat4 F :=
  ⟨⟨M.r1.x1, M.r2.x1, M.r3.x1, M.r4.x1⟩,
   ⟨M.r1.x2, M.r2.x2, M.r3.x2, M.r4.x2⟩,
   ⟨M.r1.x3, M.r2.x3, M.r3.x3, M.r4.x3⟩,
   ⟨M.r1.x4, M.r2.x4, M.r3.x4, M.r4.x4⟩⟩

def Mat4.IsSymmetric {F : Type u} (M : Mat4 F) : Prop :=
  M = M.transpose

def Mat4.mul {F : Type u} [OrdField F] (A B : Mat4 F) : Mat4 F :=
  let Bt := B.transpose
  ⟨⟨Vec4.dot A.r1 Bt.r1, Vec4.dot A.r1 Bt.r2, Vec4.dot A.r1 Bt.r3, Vec4.dot A.r1 Bt.r4⟩,
   ⟨Vec4.dot A.r2 Bt.r1, Vec4.dot A.r2 Bt.r2, Vec4.dot A.r2 Bt.r3, Vec4.dot A.r2 Bt.r4⟩,
   ⟨Vec4.dot A.r3 Bt.r1, Vec4.dot A.r3 Bt.r2, Vec4.dot A.r3 Bt.r3, Vec4.dot A.r3 Bt.r4⟩,
   ⟨Vec4.dot A.r4 Bt.r1, Vec4.dot A.r4 Bt.r2, Vec4.dot A.r4 Bt.r3, Vec4.dot A.r4 Bt.r4⟩⟩

def Mat4.add {F : Type u} [OrdField F] (A B : Mat4 F) : Mat4 F :=
  ⟨Vec4.add A.r1 B.r1, Vec4.add A.r2 B.r2, Vec4.add A.r3 B.r3, Vec4.add A.r4 B.r4⟩

def Mat4.smul {F : Type u} [OrdField F] (c : F) (A : Mat4 F) : Mat4 F :=
  ⟨Vec4.smul c A.r1, Vec4.smul c A.r2, Vec4.smul c A.r3, Vec4.smul c A.r4⟩

def Mat4.quadForm {F : Type u} [OrdField F] (S : Mat4 F) (v : Vec4 F) : F :=
  Vec4.dot v (S.mulVec v)

def Mat4.IsSPD {F : Type u} [OrdField F] (S : Mat4 F) : Prop :=
  S.IsSymmetric ∧ ∀ v : Vec4 F, v ≠ Vec4.zero → (0 : F) < S.quadForm v

/-- 2D Quasilinear Jacobian matrices A_1, A_2 for state (D, u, v, b) with
    effective buoyancy-dilation coupling Gamma (0 in subsaturated, Gamma_moist in saturated). -/
def matA1 {F : Type u} [OrdField F] (g D u b Gamma : F) : Mat4 F :=
  let half := (1 : F) / (1 + 1)
  ⟨⟨u, D, 0, 0⟩,
   ⟨-g * b, u, 0, -half * g * D⟩,
   ⟨0, 0, u, 0⟩,
   ⟨0, Gamma * D, 0, u⟩⟩

def matA2 {F : Type u} [OrdField F] (g D v b Gamma : F) : Mat4 F :=
  let half := (1 : F) / (1 + 1)
  ⟨⟨v, 0, D, 0⟩,
   ⟨0, v, 0, 0⟩,
   ⟨-g * b, 0, v, -half * g * D⟩,
   ⟨0, 0, Gamma * D, v⟩⟩

/-- Directional symbol A(U; xi) = xi1 * A1 + xi2 * A2. -/
def matAxi {F : Type u} [OrdField F] (g D u v b Gamma xi1 xi2 : F) : Mat4 F :=
  Mat4.add (Mat4.smul xi1 (matA1 g D u b Gamma)) (Mat4.smul xi2 (matA2 g D v b Gamma))

/-- Effective squared gravity-wave speed c_eff^2 = -g*b*D - 1/2 * g * D^2 * Gamma. -/
def cEffSq {F : Type u} [OrdField F] (g D b Gamma : F) : F :=
  -g * b * D - ((1 : F) / (1 + 1)) * g * (D * D) * Gamma

end MoistThermalSW

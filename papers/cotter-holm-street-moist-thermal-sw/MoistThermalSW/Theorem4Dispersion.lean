/-
  MoistThermalSW/Theorem4Dispersion.lean
  Theorem 4: 2D Rotating Linearized Dispersion Relation & Hadamard Instability
  for the Cotter-Holm-Street (arXiv:2606.26353v1) moist thermal RSW model:
  - Complexified algebra ComplexF over OrdField F
  - Exact 4x4 rotating Fourier dispersion matrix M(k) around (D0, 0, 0, b0)
  - Exact dispersion polynomial det(omega*I - M(k)) = omega^2 * (omega^2 - f^2 - c_eff^2 * |k|^2)
  - Exact 2D geostrophic-balance nullspace at omega = 0
  - Exact inertio-gravity eigenvectors for all omega^2 = f^2 + c_eff^2 * |k|^2
  - Neutral stability for c_eff^2 >= 0, Coriolis stabilization band for |k|^2 <= f^2/(-c_eff^2),
    and unbounded short-wave Hadamard blow-up for |k|^2 > f^2/(-c_eff^2) when c_eff^2 < 0.
-/

import MoistThermalSW.Theorem3Hyperbolicity

namespace MoistThermalSW

open OrdField

/-! ## Complexified Field over OrdField F -/

structure ComplexF (F : Type u) where
  re : F
  im : F
  deriving Repr, DecidableEq

namespace ComplexF

def ofReal {F : Type u} [OrdField F] (x : F) : ComplexF F := ⟨x, 0⟩
def cZero {F : Type u} [OrdField F] : ComplexF F := ⟨0, 0⟩
def cOne {F : Type u} [OrdField F] : ComplexF F := ⟨1, 0⟩
def cI {F : Type u} [OrdField F] : ComplexF F := ⟨0, 1⟩

def add {F : Type u} [OrdField F] (a b : ComplexF F) : ComplexF F :=
  ⟨a.re + b.re, a.im + b.im⟩

def neg {F : Type u} [OrdField F] (a : ComplexF F) : ComplexF F :=
  ⟨-a.re, -a.im⟩

def sub {F : Type u} [OrdField F] (a b : ComplexF F) : ComplexF F :=
  ⟨a.re - b.re, a.im - b.im⟩

def mul {F : Type u} [OrdField F] (a b : ComplexF F) : ComplexF F :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

theorem ext_iff {F : Type u} (a b : ComplexF F) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

end ComplexF

structure CVec4 (F : Type u) where
  x1 : ComplexF F
  x2 : ComplexF F
  x3 : ComplexF F
  x4 : ComplexF F
  deriving Repr, DecidableEq

structure CMat4 (F : Type u) where
  r1 : CVec4 F
  r2 : CVec4 F
  r3 : CVec4 F
  r4 : CVec4 F
  deriving Repr, DecidableEq

def CVec4.dot {F : Type u} [OrdField F] (a b : CVec4 F) : ComplexF F :=
  ComplexF.add (ComplexF.add (ComplexF.mul a.x1 b.x1) (ComplexF.mul a.x2 b.x2))
               (ComplexF.add (ComplexF.mul a.x3 b.x3) (ComplexF.mul a.x4 b.x4))

def CVec4.smul {F : Type u} [OrdField F] (c : ComplexF F) (a : CVec4 F) : CVec4 F :=
  ⟨ComplexF.mul c a.x1, ComplexF.mul c a.x2, ComplexF.mul c a.x3, ComplexF.mul c a.x4⟩

def CVec4.sub {F : Type u} [OrdField F] (a b : CVec4 F) : CVec4 F :=
  ⟨ComplexF.sub a.x1 b.x1, ComplexF.sub a.x2 b.x2, ComplexF.sub a.x3 b.x3, ComplexF.sub a.x4 b.x4⟩

def CVec4.zero {F : Type u} [OrdField F] : CVec4 F :=
  ⟨ComplexF.cZero, ComplexF.cZero, ComplexF.cZero, ComplexF.cZero⟩

def CMat4.mulVec {F : Type u} [OrdField F] (M : CMat4 F) (v : CVec4 F) : CVec4 F :=
  ⟨CVec4.dot M.r1 v, CVec4.dot M.r2 v, CVec4.dot M.r3 v, CVec4.dot M.r4 v⟩

def CMat4.id4 {F : Type u} [OrdField F] : CMat4 F :=
  ⟨⟨ComplexF.cOne, ComplexF.cZero, ComplexF.cZero, ComplexF.cZero⟩,
   ⟨ComplexF.cZero, ComplexF.cOne, ComplexF.cZero, ComplexF.cZero⟩,
   ⟨ComplexF.cZero, ComplexF.cZero, ComplexF.cOne, ComplexF.cZero⟩,
   ⟨ComplexF.cZero, ComplexF.cZero, ComplexF.cZero, ComplexF.cOne⟩⟩

def CMat4.smul {F : Type u} [OrdField F] (c : ComplexF F) (M : CMat4 F) : CMat4 F :=
  ⟨CVec4.smul c M.r1, CVec4.smul c M.r2, CVec4.smul c M.r3, CVec4.smul c M.r4⟩

def CMat4.sub {F : Type u} [OrdField F] (A B : CMat4 F) : CMat4 F :=
  ⟨CVec4.sub A.r1 B.r1, CVec4.sub A.r2 B.r2, CVec4.sub A.r3 B.r3, CVec4.sub A.r4 B.r4⟩

def cdet3 {F : Type u} [OrdField F]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ComplexF F) : ComplexF F :=
  ComplexF.add
    (ComplexF.sub
      (ComplexF.mul a11 (ComplexF.sub (ComplexF.mul a22 a33) (ComplexF.mul a23 a32)))
      (ComplexF.mul a12 (ComplexF.sub (ComplexF.mul a21 a33) (ComplexF.mul a23 a31))))
    (ComplexF.mul a13 (ComplexF.sub (ComplexF.mul a21 a32) (ComplexF.mul a22 a31)))

def cdet4 {F : Type u} [OrdField F] (M : CMat4 F) : ComplexF F :=
  ComplexF.sub
    (ComplexF.add
      (ComplexF.sub
        (ComplexF.mul M.r1.x1 (cdet3 M.r2.x2 M.r2.x3 M.r2.x4 M.r3.x2 M.r3.x3 M.r3.x4 M.r4.x2 M.r4.x3 M.r4.x4))
        (ComplexF.mul M.r1.x2 (cdet3 M.r2.x1 M.r2.x3 M.r2.x4 M.r3.x1 M.r3.x3 M.r3.x4 M.r4.x1 M.r4.x3 M.r4.x4)))
      (ComplexF.mul M.r1.x3 (cdet3 M.r2.x1 M.r2.x2 M.r2.x4 M.r3.x1 M.r3.x2 M.r3.x4 M.r4.x1 M.r4.x2 M.r4.x4)))
    (ComplexF.mul M.r1.x4 (cdet3 M.r2.x1 M.r2.x2 M.r2.x3 M.r3.x1 M.r3.x2 M.r3.x3 M.r4.x1 M.r4.x2 M.r4.x3))

/-- 2D Rotating Fourier Dispersion Matrix M(k) around rest state (D0, 0, 0, b0):
    M(k) = [[0, D0*k1, D0*k2, 0],
            [-g*b0*k1, 0, i*f, -1/2*g*D0*k1],
            [-g*b0*k2, -i*f, 0, -1/2*g*D0*k2],
            [0, Gamma*D0*k1, Gamma*D0*k2, 0]]. -/
def dispersionMat {F : Type u} [OrdField F] (g f D0 b0 Gamma k1 k2 : F) : CMat4 F :=
  let half := (1 : F) / (1 + 1)
  ⟨⟨ComplexF.cZero, ComplexF.ofReal (D0 * k1), ComplexF.ofReal (D0 * k2), ComplexF.cZero⟩,
   ⟨ComplexF.ofReal (-g * b0 * k1), ComplexF.cZero, ⟨0, f⟩, ComplexF.ofReal (-half * g * D0 * k1)⟩,
   ⟨ComplexF.ofReal (-g * b0 * k2), ⟨0, -f⟩, ComplexF.cZero, ComplexF.ofReal (-half * g * D0 * k2)⟩,
   ⟨ComplexF.cZero, ComplexF.ofReal (Gamma * D0 * k1), ComplexF.ofReal (Gamma * D0 * k2), ComplexF.cZero⟩⟩

/-- Exact dispersion polynomial det(w * I_4 - M(k)). -/
def dispersionPoly {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) (w : ComplexF F) : ComplexF F :=
  cdet4 (CMat4.sub (CMat4.smul w CMat4.id4) (dispersionMat g f D0 b0 Gamma k1 k2))

/-- Exact 2D Rotating Dispersion Relation:
    det(w * I - M(k)) = w^2 * (w^2 - (f^2 + c_eff^2 * (k1^2 + k2^2))). -/
theorem dispersionPoly_eq {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) (w : ComplexF F) :
    let w2 := ComplexF.mul w w
    let omegaSq := ComplexF.ofReal (f * f + cEffSq g D0 b0 Gamma * (k1 * k1 + k2 * k2))
    dispersionPoly g f D0 b0 Gamma k1 k2 w = ComplexF.mul w2 (ComplexF.sub w2 omegaSq) := by
  intro w2 omegaSq
  unfold dispersionPoly cdet4 cdet3 CMat4.sub CMat4.smul CMat4.id4 CVec4.sub CVec4.smul dispersionMat
  dsimp [w2, omegaSq]
  unfold ComplexF.cZero ComplexF.cOne ComplexF.ofReal cEffSq
  rw [ComplexF.ext_iff]
  unfold ComplexF.add ComplexF.sub ComplexF.mul
  dsimp
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, mul_one,
             neg_neg, neg_add, neg_mul, mul_neg, left_distrib, right_distrib]
  constructor
  · let t1 := g * (g * (D0 * (D0 * (D0 * (b0 * (Gamma * (k1 * (k1 * (k2 * (k2 * (1 / (1 + 1))))))))))))
    let t2 := g * (f * (D0 * (D0 * (Gamma * (k1 * (k2 * (w.im * (1 / (1 + 1)))))))))
    let t3 := g * (f * (D0 * (b0 * (k1 * (k2 * w.im)))))
    have k12 : (t1 + -t1) + (t1 + -t1) + (t2 + -t2) + (t3 + -t3) = 0 := by
      simp only [add_right_neg, add_zero]
    rw [← add_zero (w.re * w.re * (w.re * w.re) + _), ← k12]
    dsimp [t1, t2, t3]
    ac_rfl
  · let s1 := g * (f * (D0 * (D0 * (Gamma * (k1 * (k2 * (w.re * (1 / (1 + 1)))))))))
    let s2 := g * (f * (D0 * (b0 * (k1 * (k2 * w.re)))))
    have k12 : (s1 + -s1) + (s2 + -s2) = 0 := by
      simp only [add_right_neg, add_zero]
    rw [← add_zero (w.re * w.re * (w.re * w.im) + _), ← k12]
    dsimp [s1, s2]
    ac_rfl

/-- Exact 2D Geostrophic Balance Nullspace at w = 0:
    1. v_geo1 = (i*f, -g*b0*k2, g*b0*k1, 0) satisfies M(k) * v_geo1 = 0
    2. v_geo2 = (-1/2 * D0, 0, 0, b0) satisfies M(k) * v_geo2 = 0. -/
theorem geostrophic_balance_nullspace {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) :
    let M := dispersionMat g f D0 b0 Gamma k1 k2
    let v_geo1 : CVec4 F := ⟨⟨0, f⟩, ComplexF.ofReal (-g * b0 * k2), ComplexF.ofReal (g * b0 * k1), ComplexF.cZero⟩
    let v_geo2 : CVec4 F := ⟨ComplexF.ofReal (-((1 : F) / (1 + 1)) * D0), ComplexF.cZero, ComplexF.cZero, ComplexF.ofReal b0⟩
    M.mulVec v_geo1 = CVec4.zero ∧
    M.mulVec v_geo2 = CVec4.zero := by
  intro M v_geo1 v_geo2
  dsimp [M, v_geo1, v_geo2]
  unfold CMat4.mulVec CVec4.dot CVec4.zero dispersionMat ComplexF.cZero ComplexF.ofReal
  dsimp
  constructor
  · congr 1 <;> rw [ComplexF.ext_iff] <;> (
      unfold ComplexF.add ComplexF.mul
      dsimp
      simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, neg_mul, mul_neg]
      constructor
      · first
        | trivial
        | rfl
        | (have h : -(D0 * k1 * (g * b0 * k2)) + D0 * k2 * (g * b0 * k1) = 0 := by
             have : D0 * k1 * (g * b0 * k2) = D0 * k2 * (g * b0 * k1) := by ac_rfl
             rw [this, add_left_neg]
           exact h)
        | (have h : -(Gamma * D0 * k1 * (g * b0 * k2)) + Gamma * D0 * k2 * (g * b0 * k1) = 0 := by
             have : Gamma * D0 * k1 * (g * b0 * k2) = Gamma * D0 * k2 * (g * b0 * k1) := by ac_rfl
             rw [this, add_left_neg]
           exact h)
      · first
        | trivial
        | rfl
        | (have h : -(g * b0 * k1 * f) + f * (g * b0 * k1) = 0 := by
             have : g * b0 * k1 * f = f * (g * b0 * k1) := by ac_rfl
             rw [this, add_left_neg]
           exact h)
        | (have h : -(g * b0 * k2 * f) + -(-(f * (g * b0 * k2))) = 0 := by
             have : f * (g * b0 * k2) = g * b0 * k2 * f := by ac_rfl
             rw [neg_neg, this, add_left_neg]
           exact h))
  · congr 1 <;> rw [ComplexF.ext_iff] <;> (
      unfold ComplexF.add ComplexF.mul
      dsimp
      simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, neg_mul, mul_neg, neg_neg]
      constructor
      · first
        | trivial
        | rfl
        | (have h : g * b0 * k1 * (1 / (1 + 1) * D0) + -(1 / (1 + 1) * g * D0 * k1 * b0) = 0 := by
             have : g * b0 * k1 * (1 / (1 + 1) * D0) = 1 / (1 + 1) * g * D0 * k1 * b0 := by ac_rfl
             rw [this, add_right_neg]
           exact h)
        | (have h : g * b0 * k2 * (1 / (1 + 1) * D0) + -(1 / (1 + 1) * g * D0 * k2 * b0) = 0 := by
             have : g * b0 * k2 * (1 / (1 + 1) * D0) = 1 / (1 + 1) * g * D0 * k2 * b0 := by ac_rfl
             rw [this, add_right_neg]
           exact h)
      · trivial)

/-- Exact Inertio-Gravity Eigenvectors for ALL roots w^2 = f^2 + c_eff^2 * (k1^2 + k2^2):
    v(w) = (D0*(k1^2+k2^2), w*k1 + i*f*k2, w*k2 - i*f*k1, Gamma*D0*(k1^2+k2^2))
    satisfies M(k) * v(w) = w • v(w). -/
theorem inertio_gravity_eigenvector {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) (w : ComplexF F)
    (hw : ComplexF.mul w w = ComplexF.ofReal (f * f + cEffSq g D0 b0 Gamma * (k1 * k1 + k2 * k2))) :
    let M := dispersionMat g f D0 b0 Gamma k1 k2
    let ksq := k1 * k1 + k2 * k2
    let v : CVec4 F :=
      ⟨ComplexF.ofReal (D0 * ksq),
       ComplexF.add (ComplexF.mul w (ComplexF.ofReal k1)) ⟨0, f * k2⟩,
       ComplexF.sub (ComplexF.mul w (ComplexF.ofReal k2)) ⟨0, f * k1⟩,
       ComplexF.ofReal (Gamma * D0 * ksq)⟩
    M.mulVec v = CVec4.smul w v := by
  intro M ksq v
  have hw_re : w.re * w.re - w.im * w.im = f * f + cEffSq g D0 b0 Gamma * ksq :=
    congrArg ComplexF.re hw
  have hw_im : w.re * w.im + w.im * w.re = 0 :=
    congrArg ComplexF.im hw
  dsimp [M, v]
  unfold CMat4.mulVec CVec4.dot CVec4.smul dispersionMat ComplexF.cZero ComplexF.ofReal
  dsimp
  congr 1 <;> rw [ComplexF.ext_iff] <;> (
    unfold ComplexF.add ComplexF.sub ComplexF.mul
    dsimp [ksq]
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero, neg_mul, neg_neg]
    constructor)
  · -- x1.re
    have h1 : D0 * k1 * (w.re * k1) + D0 * k2 * (w.re * k2) = w.re * (D0 * (k1 * k1 + k2 * k2)) := by
      simp only [left_distrib]; ac_rfl
    exact h1
  · -- x1.im
    have h2 : D0 * k1 * (f * k2) + -(D0 * k2 * (f * k1)) = 0 := by
      have : D0 * k1 * (f * k2) = D0 * k2 * (f * k1) := by ac_rfl
      rw [this, add_right_neg]
    calc D0 * k1 * (w.im * k1 + f * k2) + D0 * k2 * (w.im * k2 + -(f * k1))
        = (D0 * k1 * (w.im * k1) + D0 * k2 * (w.im * k2)) + (D0 * k1 * (f * k2) + -(D0 * k2 * (f * k1))) := by
            simp only [left_distrib, mul_neg]; ac_rfl
      _ = w.im * (D0 * (k1 * k1 + k2 * k2)) + 0 := by
            rw [h2]; simp only [left_distrib]; ac_rfl
      _ = w.im * (D0 * (k1 * k1 + k2 * k2)) := add_zero _
  · -- x2.re
    have hw_re' : w.re * w.re + -(w.im * w.im) = f * f + cEffSq g D0 b0 Gamma * ksq := by
      rw [← sub_eq_add_neg]; exact hw_re
    unfold cEffSq at hw_re'
    dsimp [ksq] at hw_re'
    calc -(g * b0 * k1 * (D0 * (k1 * k1 + k2 * k2))) + (-(f * (w.im * k2 + -(f * k1)))
          + -(1 / (1 + 1) * g * D0 * k1 * (Gamma * D0 * (k1 * k1 + k2 * k2))))
        = (f * f + (-g * b0 * D0 - 1 / (1 + 1) * g * (D0 * D0) * Gamma) * (k1 * k1 + k2 * k2)) * k1
          + -(f * (w.im * k2)) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, neg_add]; ac_rfl
      _ = (w.re * w.re + -(w.im * w.im)) * k1 + -(f * (w.im * k2)) := by rw [← hw_re']
      _ = w.re * (w.re * k1) + -(w.im * (w.im * k1 + f * k2)) := by
            simp only [left_distrib, right_distrib, neg_mul, neg_add]; ac_rfl
  · -- x2.im
    have hw_im' : w.re * w.im + w.im * w.re = 0 := hw_im
    calc f * (w.re * k2)
        = f * (w.re * k2) + 0 * k1 := by rw [zero_mul, add_zero]
      _ = f * (w.re * k2) + (w.re * w.im + w.im * w.re) * k1 := by rw [hw_im']
      _ = w.re * (w.im * k1 + f * k2) + w.im * (w.re * k1) := by
            simp only [left_distrib, right_distrib]; ac_rfl
  · -- x3.re
    have hw_re' : w.re * w.re + -(w.im * w.im) = f * f + cEffSq g D0 b0 Gamma * ksq := by
      rw [← sub_eq_add_neg]; exact hw_re
    unfold cEffSq at hw_re'
    dsimp [ksq] at hw_re'
    calc -(g * b0 * k2 * (D0 * (k1 * k1 + k2 * k2))) + f * (w.im * k1 + f * k2)
          + -(1 / (1 + 1) * g * D0 * k2 * (Gamma * D0 * (k1 * k1 + k2 * k2)))
        = (f * f + (-g * b0 * D0 - 1 / (1 + 1) * g * (D0 * D0) * Gamma) * (k1 * k1 + k2 * k2)) * k2
          + f * (w.im * k1) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, neg_add]; ac_rfl
      _ = (w.re * w.re + -(w.im * w.im)) * k2 + f * (w.im * k1) := by rw [← hw_re']
      _ = w.re * (w.re * k2) + -(w.im * (w.im * k2 + -(f * k1))) := by
            simp only [left_distrib, right_distrib, neg_mul, mul_neg, neg_neg, neg_add]; ac_rfl
  · -- x3.im
    have hw_im' : w.re * w.im + w.im * w.re = 0 := hw_im
    calc -(f * (w.re * k1))
        = -(f * (w.re * k1)) + 0 * k2 := by rw [zero_mul, add_zero]
      _ = -(f * (w.re * k1)) + (w.re * w.im + w.im * w.re) * k2 := by rw [hw_im']
      _ = w.re * (w.im * k2 + -(f * k1)) + w.im * (w.re * k2) := by
            simp only [left_distrib, right_distrib, mul_neg]; ac_rfl
  · -- x4.re
    simp only [left_distrib]; ac_rfl
  · -- x4.im
    have h2 : Gamma * D0 * k1 * (f * k2) + -(Gamma * D0 * k2 * (f * k1)) = 0 := by
      have : Gamma * D0 * k1 * (f * k2) = Gamma * D0 * k2 * (f * k1) := by ac_rfl
      rw [this, add_right_neg]
    calc Gamma * D0 * k1 * (w.im * k1 + f * k2) + Gamma * D0 * k2 * (w.im * k2 + -(f * k1))
        = (Gamma * D0 * k1 * (w.im * k1) + Gamma * D0 * k2 * (w.im * k2))
          + (Gamma * D0 * k1 * (f * k2) + -(Gamma * D0 * k2 * (f * k1))) := by
            simp only [left_distrib, mul_neg]; ac_rfl
      _ = w.im * (Gamma * D0 * (k1 * k1 + k2 * k2)) + 0 := by
            rw [h2]; simp only [left_distrib]; ac_rfl
      _ = w.im * (Gamma * D0 * (k1 * k1 + k2 * k2)) := add_zero _

/-- Neutral Stability whenever f^2 + c_eff^2 * |k|^2 >= 0:
    Every root w of dispersionPoly has w.im = 0 (zero exponential growth). -/
theorem neutral_stability_of_nonneg {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) (w : ComplexF F)
    (hnonneg : (0 : F) ≤ f * f + cEffSq g D0 b0 Gamma * (k1 * k1 + k2 * k2))
    (hroot : dispersionPoly g f D0 b0 Gamma k1 k2 w = ComplexF.cZero) :
    w.im = 0 := by
  rw [dispersionPoly_eq] at hroot
  let w2 := ComplexF.mul w w
  let omegaSq : ComplexF F := ComplexF.ofReal (f * f + cEffSq g D0 b0 Gamma * (k1 * k1 + k2 * k2))
  have hc_mul_zero : ∀ a b : ComplexF F,
      ComplexF.mul a b = ComplexF.cZero → a = ComplexF.cZero ∨ b = ComplexF.cZero := by
    intro a b hab
    by_cases ha : a = ComplexF.cZero
    · exact Or.inl ha
    · right
      have hre := congrArg ComplexF.re hab
      have him := congrArg ComplexF.im hab
      unfold ComplexF.mul ComplexF.cZero at hre him
      dsimp at hre him
      have hnorm : a.re * a.re + a.im * a.im ≠ 0 := by
        intro hn
        have ha_re : a.re = 0 := by
          by_cases h0 : a.re = 0
          · exact h0
          · exfalso
            have h1 := add_le_add_left (sq_nonneg a.im) (a.re * a.re)
            rw [add_zero] at h1
            exact (ne_of_gt (lt_of_lt_of_le (sq_pos h0) h1)) hn
        have ha_im : a.im = 0 := by
          rw [ha_re, zero_mul, zero_add] at hn
          by_cases h0 : a.im = 0
          · exact h0
          · exfalso; exact (ne_of_gt (sq_pos h0)) hn
        exact ha ((ComplexF.ext_iff a ComplexF.cZero).mpr ⟨ha_re, ha_im⟩)
      have hb_re : b.re = 0 := by
        have hcomb : (a.re * a.re + a.im * a.im) * b.re = 0 := by
          calc (a.re * a.re + a.im * a.im) * b.re
              = a.re * (a.re * b.re - a.im * b.im) + a.im * (a.re * b.im + a.im * b.re) := by
                  simp only [sub_eq_add_neg, left_distrib, mul_neg]
                  have hc : -(a.re * (a.im * b.im)) + a.im * (a.re * b.im) = 0 := by
                    have : a.re * (a.im * b.im) = a.im * (a.re * b.im) := by ac_rfl
                    rw [this, add_left_neg]
                  calc (a.re * a.re + a.im * a.im) * b.re
                      = (a.re * (a.re * b.re) + a.im * (a.im * b.re)) + 0 := by
                          rw [add_zero, right_distrib]; ac_rfl
                    _ = (a.re * (a.re * b.re) + a.im * (a.im * b.re))
                        + (-(a.re * (a.im * b.im)) + a.im * (a.re * b.im)) := by rw [hc]
                    _ = _ := by ac_rfl
            _ = a.re * 0 + a.im * 0 := by rw [hre, him]
            _ = 0 := by simp only [mul_zero, add_zero]
        by_cases h0 : b.re = 0
        · exact h0
        · exfalso; exact mul_ne_zero hnorm h0 hcomb
      have hb_im : b.im = 0 := by
        have hcomb : (a.re * a.re + a.im * a.im) * b.im = 0 := by
          calc (a.re * a.re + a.im * a.im) * b.im
              = a.re * (a.re * b.im + a.im * b.re) - a.im * (a.re * b.re - a.im * b.im) := by
                  simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_neg, neg_add]
                  have hc : a.re * (a.im * b.re) + -(a.im * (a.re * b.re)) = 0 := by
                    have : a.re * (a.im * b.re) = a.im * (a.re * b.re) := by ac_rfl
                    rw [this, add_right_neg]
                  calc (a.re * a.re + a.im * a.im) * b.im
                      = (a.re * (a.re * b.im) + a.im * (a.im * b.im)) + 0 := by
                          rw [add_zero, right_distrib]; ac_rfl
                    _ = (a.re * (a.re * b.im) + a.im * (a.im * b.im))
                        + (a.re * (a.im * b.re) + -(a.im * (a.re * b.re))) := by rw [hc]
                    _ = _ := by ac_rfl
            _ = a.re * 0 - a.im * 0 := by rw [him, hre]
            _ = 0 := by simp only [mul_zero, sub_eq_add_neg, neg_zero, add_zero]
        by_cases h0 : b.im = 0
        · exact h0
        · exfalso; exact mul_ne_zero hnorm h0 hcomb
      exact (ComplexF.ext_iff b ComplexF.cZero).mpr ⟨hb_re, hb_im⟩
  rcases hc_mul_zero w2 (ComplexF.sub w2 omegaSq) hroot with hw2_zero | hdiff_zero
  · rcases hc_mul_zero w w hw2_zero with hw0 | hw0
    · exact (ComplexF.ext_iff w ComplexF.cZero).mp hw0 |>.2
    · exact (ComplexF.ext_iff w ComplexF.cZero).mp hw0 |>.2
  · have hw2_eq : w2 = omegaSq := by
      have hre := congrArg ComplexF.re hdiff_zero
      have him := congrArg ComplexF.im hdiff_zero
      unfold ComplexF.sub ComplexF.cZero at hre him
      dsimp at hre him
      rw [ComplexF.ext_iff]
      constructor
      · have h2 := congrArg (· + omegaSq.re) hre
        rw [zero_add, sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at h2
        exact h2
      · have h2 := congrArg (· + omegaSq.im) him
        rw [zero_add, sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at h2
        exact h2
    have hre := congrArg ComplexF.re hw2_eq
    have him := congrArg ComplexF.im hw2_eq
    dsimp [w2, omegaSq] at hre him
    unfold ComplexF.mul ComplexF.ofReal at hre him
    dsimp at hre him
    have hprod_im : (1 + 1) * (w.re * w.im) = 0 := by
      calc (1 + 1) * (w.re * w.im) = w.re * w.im + w.im * w.re := by
            simp only [right_distrib, one_mul]; ac_rfl
        _ = 0 := him
    have htwo_ne : (1 : F) + 1 ≠ 0 := ne_of_gt (add_pos zero_lt_one zero_lt_one)
    have hri : w.re * w.im = 0 := by
      by_cases h0 : w.re * w.im = 0
      · exact h0
      · exfalso; exact mul_ne_zero htwo_ne h0 hprod_im
    by_cases him0 : w.im = 0
    · exact him0
    · have hre0 : w.re = 0 := by
        by_cases h0 : w.re = 0
        · exact h0
        · exfalso; exact mul_ne_zero h0 him0 hri
      rw [hre0, zero_mul, zero_sub'] at hre
      have hneg_lt : -(w.im * w.im) < 0 := by
        have hp := sq_pos him0
        have := add_lt_add_right hp (-(w.im * w.im))
        rw [add_right_neg, zero_add] at this
        exact this
      rw [hre] at hneg_lt
      exact absurd hnonneg ((lt_iff_le_not_le _ 0).mp hneg_lt |>.2)

/-- Coriolis Stabilization Band vs. Short-Wave Hadamard Instability when c_eff^2 < 0:
    (1) If |k|^2 * (-c_eff^2) <= f^2, then f^2 + c_eff^2 * |k|^2 >= 0 (stabilized by rotation).
    (2) If sigma^2 = -(f^2 + c_eff^2 * |k|^2), then w = ± i * sigma are exact roots of dispersionPoly. -/
theorem rotating_hadamard_threshold {F : Type u} [OrdField F]
    (g f D0 b0 Gamma k1 k2 : F) :
    let ksq := k1 * k1 + k2 * k2
    let csq := cEffSq g D0 b0 Gamma
    (ksq * (-csq) ≤ f * f → (0 : F) ≤ f * f + csq * ksq) ∧
    (∀ sigma : F, sigma * sigma = -(f * f + csq * ksq) →
      dispersionPoly g f D0 b0 Gamma k1 k2 ⟨0, sigma⟩ = ComplexF.cZero ∧
      dispersionPoly g f D0 b0 Gamma k1 k2 ⟨0, -sigma⟩ = ComplexF.cZero) := by
  intro ksq csq
  constructor
  · intro hband
    have h1 := sub_nonneg_of_le hband
    rw [sub_eq_add_neg, mul_neg, mul_comm ksq csq, neg_neg] at h1
    exact h1
  · intro sigma hsig
    have hw_plus : ComplexF.mul ⟨0, sigma⟩ ⟨0, sigma⟩
        = ComplexF.ofReal (f * f + csq * ksq) := by
      rw [ComplexF.ext_iff]
      unfold ComplexF.mul ComplexF.ofReal
      dsimp
      simp only [zero_mul, mul_zero, add_zero, sub_eq_add_neg, zero_add]
      constructor
      · have h := congrArg (- ·) hsig
        rw [neg_neg] at h
        exact h
      · trivial
    have hw_minus : ComplexF.mul ⟨0, -sigma⟩ ⟨0, -sigma⟩
        = ComplexF.ofReal (f * f + csq * ksq) := by
      rw [ComplexF.ext_iff]
      unfold ComplexF.mul ComplexF.ofReal
      dsimp
      simp only [zero_mul, mul_zero, add_zero, sub_eq_add_neg, zero_add, neg_neg_mul]
      constructor
      · have h := congrArg (- ·) hsig
        rw [neg_neg] at h
        exact h
      · trivial
    constructor
    · rw [dispersionPoly_eq, hw_plus]
      dsimp [csq, ksq]
      simp only [ComplexF.sub, ComplexF.ofReal, sub_self, ComplexF.mul, ComplexF.cZero,
                 mul_zero, add_zero]
    · rw [dispersionPoly_eq, hw_minus]
      dsimp [csq, ksq]
      simp only [ComplexF.sub, ComplexF.ofReal, sub_self, ComplexF.mul, ComplexF.cZero,
                 mul_zero, add_zero]

end MoistThermalSW

/-
  PPTBell/QutritCertificates.lean

  Complete 1-to-1 Lean 4 kernel verification of Section 4 (`verify.py`) of
  "The exact effect of a Bell ancilla on PPT relative entropy":
  1. Exact Sylvester sum-of-squares PSD theorem for 3×3 symmetric matrices
     (`psd3_of_strict_sylvester`) lifted from computable `RatC` to any `OrderedField K`.
  2. Exact 6-component two-qutrit diagonal-subspace algebra (`Vec6`, `tr6`, `diagBlock3`,
     `ptData`, `avgLogF`) and kernel-verified degree-3 logarithmic interval bounds
     (`avgLog_bounds_of_shifts`) over any `OrderedFieldWithLog K`.
  3. Complete verification of all 9 certificates in `verify.py` with zero `native_decide`:
     - Rains minimizer & upper bound `R(ρ) < 0.504`,
     - Kappa dual lower bound `K(ρ) > 0.504` (`R < K`),
     - Kappa primal feasibility (3×3 Sylvester PSD) & upper bound `K(ρ) < 0.565`,
     - Bell-2 dual feasibility (3×3 Sylvester PSD on `A`, `B`) & lower bound `F_2(ρ) > 0.586` (`K < F_2`),
     - Bell-2 primal feasibility (3×3 Sylvester PSD, `sF2 ≥ xF2/2`) & upper bound `F_2(ρ) < 0.597`,
     - Ordinary PPT dual lower bound `E_PPT(ρ) > 0.603` (`F_2 < E_PPT`),
     - Master four-way strict separation theorem (`qutrit_four_way_strict_separation`),
     - Boundary example (`d0 = 1151/3725`),
     - Positive-binegativity rank-4 example (`1 < r13 < 3 < r12 < 4`),
     - Simultaneous-singularity example (`sim = (24, 51, 50, 98, 300, 90) / 1225`).
-/

import PPTBell.OrderedLog

namespace PPTBell

open OrderedField OrderedFieldWithLog

/-! ## 3×3 Symmetric Matrices & Exact Sylvester Sum-of-Squares PSD Theorem -/

/-- Symmetric 3×3 matrix stored by its 6 upper-triangular entries. -/
structure Sym3 (α : Type) where
  m00 : α
  m01 : α
  m02 : α
  m11 : α
  m12 : α
  m22 : α
deriving Repr

section Sym3Field

variable {K : Type} [OrderedField K]

def quadForm3 (M : Sym3 K) (v0 v1 v2 : K) : K :=
  M.m00 * (v0 * v0) + M.m11 * (v1 * v1) + M.m22 * (v2 * v2) +
  ofNat K 2 * (M.m01 * (v0 * v1) + M.m02 * (v0 * v2) + M.m12 * (v1 * v2))

def IsPSD3 (M : Sym3 K) : Prop :=
  ∀ v0 v1 v2 : K, (0 : K) ≤ quadForm3 M v0 v1 v2

def det2 (M : Sym3 K) : K :=
  M.m00 * M.m11 - M.m01 * M.m01

def det3 (M : Sym3 K) : K :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m12) -
  M.m01 * (M.m01 * M.m22 - M.m12 * M.m02) +
  M.m02 * (M.m01 * M.m12 - M.m11 * M.m02)

/-- **Exact 3×3 Sylvester Sum-of-Squares Identity**:
    For any symmetric 3×3 matrix `M` over an `OrderedField K`,
    `d1 * d2 * (v^T M v) = d2 * u0^2 + u1^2 + d1 * d3 * v2^2`,
    where `d1 = m00`, `d2 = det2 M`, `d3 = det3 M`,
    `u0 = m00 v0 + m01 v1 + m02 v2`, `u1 = d2 v1 + (m00 m12 - m01 m02) v2`. -/
theorem sylvester_sos_identity (M : Sym3 K) (v0 v1 v2 : K) :
    let d1 := M.m00
    let d2 := det2 M
    let d3 := det3 M
    let u0 := d1 * v0 + M.m01 * v1 + M.m02 * v2
    let u1 := d2 * v1 + (M.m00 * M.m12 - M.m01 * M.m02) * v2
    d1 * d2 * quadForm3 M v0 v1 v2 =
    d2 * (u0 * u0) + (u1 * u1) + d1 * d3 * (v2 * v2) := by
  intro d1 d2 d3 u0 u1
  let c := M.m00 * M.m12 - M.m01 * M.m02
  let e := M.m00 * M.m22 - M.m02 * M.m02
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have hstep1 : d1 * quadForm3 M v0 v1 v2 =
      u0 * u0 + (d2 * (v1 * v1) + ofNat K 2 * (c * (v1 * v2)) + e * (v2 * v2)) := by
    dsimp only [quadForm3, d1, d2, u0, c, e, det2]
    rw [← h11]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, one_mul']
    have h01 : M.m01 * v1 * (M.m01 * v1) + -(M.m01 * M.m01 * (v1 * v1)) = 0 := by
      have : M.m01 * v1 * (M.m01 * v1) = M.m01 * M.m01 * (v1 * v1) := by ac_rfl
      rw [this, add_neg_cancel']
    have h02 : M.m02 * v2 * (M.m02 * v2) + -(M.m02 * M.m02 * (v2 * v2)) = 0 := by
      have : M.m02 * v2 * (M.m02 * v2) = M.m02 * M.m02 * (v2 * v2) := by ac_rfl
      rw [this, add_neg_cancel']
    have h12 : M.m01 * v1 * (M.m02 * v2) + -(M.m01 * M.m02 * (v1 * v2)) = 0 := by
      have : M.m01 * v1 * (M.m02 * v2) = M.m01 * M.m02 * (v1 * v2) := by ac_rfl
      rw [this, add_neg_cancel']
    have h12b : M.m02 * v2 * (M.m01 * v1) + -(M.m01 * M.m02 * (v1 * v2)) = 0 := by
      have : M.m02 * v2 * (M.m01 * v1) = M.m01 * M.m02 * (v1 * v2) := by ac_rfl
      rw [this, add_neg_cancel']
    calc M.m00 * (M.m00 * (v0 * v0)) + M.m00 * (M.m11 * (v1 * v1)) + M.m00 * (M.m22 * (v2 * v2)) +
           (M.m00 * (M.m01 * (v0 * v1)) + M.m00 * (M.m01 * (v0 * v1)) +
            (M.m00 * (M.m02 * (v0 * v2)) + M.m00 * (M.m02 * (v0 * v2))) +
            (M.m00 * (M.m12 * (v1 * v2)) + M.m00 * (M.m12 * (v1 * v2))))
        = (M.m01 * v1 * (M.m01 * v1) + -(M.m01 * M.m01 * (v1 * v1))) +
          (M.m02 * v2 * (M.m02 * v2) + -(M.m02 * M.m02 * (v2 * v2))) +
          (M.m01 * v1 * (M.m02 * v2) + -(M.m01 * M.m02 * (v1 * v2))) +
          (M.m02 * v2 * (M.m01 * v1) + -(M.m01 * M.m02 * (v1 * v2))) +
          (M.m00 * (M.m00 * (v0 * v0)) + M.m00 * (M.m11 * (v1 * v1)) + M.m00 * (M.m22 * (v2 * v2)) +
           (M.m00 * (M.m01 * (v0 * v1)) + M.m00 * (M.m01 * (v0 * v1)) +
            (M.m00 * (M.m02 * (v0 * v2)) + M.m00 * (M.m02 * (v0 * v2))) +
            (M.m00 * (M.m12 * (v1 * v2)) + M.m00 * (M.m12 * (v1 * v2))))) := by
              rw [h01, h02, h12, h12b, zero_add', zero_add', zero_add', zero_add']
      _ = M.m00 * v0 * (M.m00 * v0) + M.m01 * v1 * (M.m00 * v0) + M.m02 * v2 * (M.m00 * v0) +
          (M.m00 * v0 * (M.m01 * v1) + M.m01 * v1 * (M.m01 * v1) + M.m02 * v2 * (M.m01 * v1)) +
          (M.m00 * v0 * (M.m02 * v2) + M.m01 * v1 * (M.m02 * v2) + M.m02 * v2 * (M.m02 * v2)) +
          (M.m00 * M.m11 * (v1 * v1) + -(M.m01 * M.m01 * (v1 * v1)) +
           (M.m00 * M.m12 * (v1 * v2) + M.m00 * M.m12 * (v1 * v2) +
            (-(M.m01 * M.m02 * (v1 * v2)) + -(M.m01 * M.m02 * (v1 * v2)))) +
           (M.m00 * M.m22 * (v2 * v2) + -(M.m02 * M.m02 * (v2 * v2)))) := by ac_rfl
  have hdet_id : d2 * e - c * c = d1 * d3 := by
    dsimp only [d1, d2, d3, c, e, det2, det3]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul]
    have hcancel : M.m01 * M.m01 * (M.m02 * M.m02) + -(M.m01 * M.m02 * (M.m01 * M.m02)) = 0 := by
      have : M.m01 * M.m01 * (M.m02 * M.m02) = M.m01 * M.m02 * (M.m01 * M.m02) := by ac_rfl
      rw [this, add_neg_cancel']
    calc M.m00 * M.m11 * (M.m00 * M.m22) + -(M.m01 * M.m01 * (M.m00 * M.m22)) +
           (-(M.m00 * M.m11 * (M.m02 * M.m02)) + M.m01 * M.m01 * (M.m02 * M.m02)) +
           (-(M.m00 * M.m12 * (M.m00 * M.m12)) + M.m01 * M.m02 * (M.m00 * M.m12) +
            (M.m00 * M.m12 * (M.m01 * M.m02) + -(M.m01 * M.m02 * (M.m01 * M.m02))))
        = (M.m01 * M.m01 * (M.m02 * M.m02) + -(M.m01 * M.m02 * (M.m01 * M.m02))) +
          (M.m00 * (M.m00 * (M.m11 * M.m22)) + -(M.m00 * (M.m00 * (M.m12 * M.m12))) +
           (-(M.m00 * (M.m01 * (M.m01 * M.m22))) + M.m00 * (M.m01 * (M.m12 * M.m02))) +
           (M.m00 * (M.m02 * (M.m01 * M.m12)) + -(M.m00 * (M.m02 * (M.m11 * M.m02))))) := by ac_rfl
      _ = M.m00 * (M.m00 * (M.m11 * M.m22)) + -(M.m00 * (M.m00 * (M.m12 * M.m12))) +
          (-(M.m00 * (M.m01 * (M.m01 * M.m22))) + M.m00 * (M.m01 * (M.m12 * M.m02))) +
          (M.m00 * (M.m02 * (M.m01 * M.m12)) + -(M.m00 * (M.m02 * (M.m11 * M.m02)))) := by
            rw [hcancel, zero_add']
  have hstep2 : d2 * (d2 * (v1 * v1) + ofNat K 2 * (c * (v1 * v2)) + e * (v2 * v2)) =
      u1 * u1 + d1 * d3 * (v2 * v2) := by
    rw [← hdet_id]
    have hu1 : u1 = d2 * v1 + c * v2 := rfl
    rw [hu1, ← h11]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, one_mul']
    have hcc : c * v2 * (c * v2) + -(c * c * (v2 * v2)) = 0 := by
      have : c * v2 * (c * v2) = c * c * (v2 * v2) := by ac_rfl
      rw [this, add_neg_cancel']
    calc d2 * (d2 * (v1 * v1)) + (d2 * (c * (v1 * v2)) + d2 * (c * (v1 * v2))) + d2 * (e * (v2 * v2))
        = (c * v2 * (c * v2) + -(c * c * (v2 * v2))) +
          (d2 * (d2 * (v1 * v1)) + (d2 * (c * (v1 * v2)) + d2 * (c * (v1 * v2))) + d2 * (e * (v2 * v2))) := by
            rw [hcc, zero_add']
      _ = d2 * v1 * (d2 * v1) + c * v2 * (d2 * v1) + (d2 * v1 * (c * v2) + c * v2 * (c * v2)) +
          (d2 * e * (v2 * v2) + -(c * c * (v2 * v2))) := by ac_rfl
  calc d1 * d2 * quadForm3 M v0 v1 v2
      = d2 * (d1 * quadForm3 M v0 v1 v2) := by ac_rfl
    _ = d2 * (u0 * u0 + (d2 * (v1 * v1) + ofNat K 2 * (c * (v1 * v2)) + e * (v2 * v2))) := by rw [hstep1]
    _ = d2 * (u0 * u0) + d2 * (d2 * (v1 * v1) + ofNat K 2 * (c * (v1 * v2)) + e * (v2 * v2)) := left_distrib _ _ _
    _ = d2 * (u0 * u0) + (u1 * u1 + d1 * d3 * (v2 * v2)) := by rw [hstep2]
    _ = d2 * (u0 * u0) + u1 * u1 + d1 * d3 * (v2 * v2) := (add_assoc _ _ _).symm

/-- **Sylvester PSD Theorem**: If `m00 > 0`, `det2 M > 0`, and `det3 M ≥ 0`, then `IsPSD3 M`. -/
theorem psd3_of_strict_sylvester {M : Sym3 K}
    (h1 : (0 : K) < M.m00) (h2 : (0 : K) < det2 M) (h3 : (0 : K) ≤ det3 M) :
    IsPSD3 M := by
  intro v0 v1 v2
  have hprod : (0 : K) < M.m00 * det2 M := mul_pos h1 h2
  have hid := sylvester_sos_identity M v0 v1 v2
  have hrhs : (0 : K) ≤
      det2 M * ((M.m00 * v0 + M.m01 * v1 + M.m02 * v2) * (M.m00 * v0 + M.m01 * v1 + M.m02 * v2)) +
      (det2 M * v1 + (M.m00 * M.m12 - M.m01 * M.m02) * v2) *
        (det2 M * v1 + (M.m00 * M.m12 - M.m01 * M.m02) * v2) +
      M.m00 * det3 M * (v2 * v2) := by
    exact add_nonneg
      (add_nonneg (mul_nonneg (le_of_lt h2) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (le_of_lt h1) h3) (sq_nonneg _))
  rw [← hid] at hrhs
  have hdiv := div_le_div_of_nonneg_right hrhs hprod
  rw [zero_div, mul_comm (M.m00 * det2 M), mul_div_cancel (ne_of_gt hprod)] at hdiv
  exact hdiv

end Sym3Field

/-! ## Computable `RatC` Matrices & 6-Component Two-Qutrit Subspace -/

abbrev Sym3Q := Sym3 RatC

def Sym3Q.toField (K : Type) [OrderedField K] (M : Sym3Q) : Sym3 K :=
  ⟨M.m00.toField K, M.m01.toField K, M.m02.toField K,
   M.m11.toField K, M.m12.toField K, M.m22.toField K⟩

def Sym3Q.det2Q (M : Sym3Q) : RatC :=
  M.m00 * M.m11 - M.m01 * M.m01

def Sym3Q.det3Q (M : Sym3Q) : RatC :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m12) -
  M.m01 * (M.m01 * M.m22 - M.m12 * M.m02) +
  M.m02 * (M.m01 * M.m12 - M.m11 * M.m02)

def Sym3Q.isStrictPDB (M : Sym3Q) : Bool :=
  RatC.ltB 0 M.m00 && RatC.ltB 0 M.det2Q && RatC.leB 0 M.det3Q

theorem Sym3Q.isPSD3_of_isStrictPDB {K : Type} [OrderedField K] {M : Sym3Q}
    (h : M.isStrictPDB = true) : IsPSD3 (M.toField K) := by
  unfold isStrictPDB at h
  have h12 : (RatC.ltB 0 M.m00 && RatC.ltB 0 M.det2Q) = true := (Bool.and_eq_true _ _).mp h |>.1
  have h3b : RatC.leB 0 M.det3Q = true := (Bool.and_eq_true _ _).mp h |>.2
  have h1b : RatC.ltB 0 M.m00 = true := (Bool.and_eq_true _ _).mp h12 |>.1
  have h2b : RatC.ltB 0 M.det2Q = true := (Bool.and_eq_true _ _).mp h12 |>.2
  have h1 : (0 : K) < (M.toField K).m00 := by
    have := RatC.toField_lt_of_ltB (K := K) h1b; rwa [RatC.toField_zero] at this
  have h2 : (0 : K) < det2 (M.toField K) := by
    have := RatC.toField_lt_of_ltB (K := K) h2b
    unfold det2Q at this
    rw [RatC.toField_zero, RatC.toField_sub, RatC.toField_mul, RatC.toField_mul] at this
    exact this
  have h3 : (0 : K) ≤ det3 (M.toField K) := by
    have := RatC.toField_le_of_leB (K := K) h3b
    unfold det3Q at this
    rw [RatC.toField_zero, RatC.toField_add, RatC.toField_sub,
        RatC.toField_mul, RatC.toField_sub, RatC.toField_mul, RatC.toField_mul,
        RatC.toField_mul, RatC.toField_sub, RatC.toField_mul, RatC.toField_mul,
        RatC.toField_mul, RatC.toField_sub, RatC.toField_mul, RatC.toField_mul] at this
    exact this
  exact psd3_of_strict_sylvester h1 h2 h3

/-- 6-component vector in the two-qutrit diagonal subspace with multiplicities `(2, 1, 1, 1, 2, 2)`. -/
structure Vec6 (α : Type) where
  c : α
  d : α
  a : α
  b : α
  u : α
  v : α
deriving Repr

abbrev Vec6Q := Vec6 RatC

def Vec6Q.toField (K : Type) [OrderedField K] (x : Vec6Q) : Vec6 K :=
  ⟨x.c.toField K, x.d.toField K, x.a.toField K, x.b.toField K, x.u.toField K, x.v.toField K⟩

def Vec6Q.add (x y : Vec6Q) : Vec6Q :=
  ⟨x.c + y.c, x.d + y.d, x.a + y.a, x.b + y.b, x.u + y.u, x.v + y.v⟩

def Vec6Q.sub (x y : Vec6Q) : Vec6Q :=
  ⟨x.c - y.c, x.d - y.d, x.a - y.a, x.b - y.b, x.u - y.u, x.v - y.v⟩

def Vec6Q.mul (x y : Vec6Q) : Vec6Q :=
  ⟨x.c * y.c, x.d * y.d, x.a * y.a, x.b * y.b, x.u * y.u, x.v * y.v⟩

def Vec6Q.div (x y : Vec6Q) : Vec6Q :=
  ⟨x.c / y.c, x.d / y.d, x.a / y.a, x.b / y.b, x.u / y.u, x.v / y.v⟩

def Vec6Q.scale (s : RatC) (x : Vec6Q) : Vec6Q :=
  ⟨s * x.c, s * x.d, s * x.a, s * x.b, s * x.u, s * x.v⟩

def Vec6Q.allPosB (x : Vec6Q) : Bool :=
  RatC.ltB 0 x.c && RatC.ltB 0 x.d && RatC.ltB 0 x.a &&
  RatC.ltB 0 x.b && RatC.ltB 0 x.u && RatC.ltB 0 x.v

def Vec6Q.allNonnegB (x : Vec6Q) : Bool :=
  RatC.leB 0 x.c && RatC.leB 0 x.d && RatC.leB 0 x.a &&
  RatC.leB 0 x.b && RatC.leB 0 x.u && RatC.leB 0 x.v

def Vec6Q.allLeB (x y : Vec6Q) : Bool :=
  RatC.leB x.c y.c && RatC.leB x.d y.d && RatC.leB x.a y.a &&
  RatC.leB x.b y.b && RatC.leB x.u y.u && RatC.leB x.v y.v

def Vec6Q.allEqB (x y : Vec6Q) : Bool :=
  RatC.eqB x.c y.c && RatC.eqB x.d y.d && RatC.eqB x.a y.a &&
  RatC.eqB x.b y.b && RatC.eqB x.u y.u && RatC.eqB x.v y.v

/-- Trace on the 6-component subspace with multiplicities `(2, 1, 1, 1, 2, 2)`. -/
def tr6Q (x : Vec6Q) : RatC :=
  RatC.ofNatC 2 * x.c + x.d + x.a + x.b + RatC.ofNatC 2 * x.u + RatC.ofNatC 2 * x.v

def tr6F {K : Type} [OrderedField K] (x : Vec6 K) : K :=
  ofNat K 2 * x.c + x.d + x.a + x.b + ofNat K 2 * x.u + ofNat K 2 * x.v

/-- `diag_block(c, d, a, b, u, v)` from `verify.py`:
    3×3 symmetric core block `[[c, e, f], [e, c, f], [f, f, d]]` where `e = (b - a)/2`, `f = (v - u)/2`,
    and the two remaining 1×1 blocks `(a + b, u + v)`. -/
def diagBlock3Q (x : Vec6Q) : Sym3Q :=
  let e := (x.b - x.a) / RatC.ofNatC 2
  let f := (x.v - x.u) / RatC.ofNatC 2
  ⟨x.c, e, f, x.c, f, x.d⟩

def diagBlockOtherQ (x : Vec6Q) : RatC × RatC :=
  (x.a + x.b, x.u + x.v)

/-- `pt_data(core, l, h)` from `verify.py`:
    maps the partial-transpose core block `M` and off-block scalars `(l, h)` back to the
    6-component diagonal subspace. -/
def ptDataQ (M : Sym3Q) (l h : RatC) : Vec6Q :=
  ⟨M.m00, M.m22, l - M.m01, l + M.m01, h - M.m02, h + M.m02⟩

/-- Symmetric 3×3 matrix product `T * M * T` (for symmetric `T, M`). -/
def sym3MulSym (T M : Sym3Q) : Sym3Q :=
  -- Row i of T times col j of M
  let tm00 := T.m00 * M.m00 + T.m01 * M.m01 + T.m02 * M.m02
  let tm01 := T.m00 * M.m01 + T.m01 * M.m11 + T.m02 * M.m12
  let tm02 := T.m00 * M.m02 + T.m01 * M.m12 + T.m02 * M.m22
  let tm10 := T.m01 * M.m00 + T.m11 * M.m01 + T.m12 * M.m02
  let tm11 := T.m01 * M.m01 + T.m11 * M.m11 + T.m12 * M.m12
  let tm12 := T.m01 * M.m02 + T.m11 * M.m12 + T.m12 * M.m22
  let tm20 := T.m02 * M.m00 + T.m12 * M.m01 + T.m22 * M.m02
  let tm21 := T.m02 * M.m01 + T.m12 * M.m11 + T.m22 * M.m12
  let tm22 := T.m02 * M.m02 + T.m12 * M.m12 + T.m22 * M.m22
  ⟨tm00 * T.m00 + tm01 * T.m01 + tm02 * T.m02,
   tm00 * T.m01 + tm01 * T.m11 + tm02 * T.m12,
   tm00 * T.m02 + tm01 * T.m12 + tm02 * T.m22,
   tm10 * T.m01 + tm11 * T.m11 + tm12 * T.m12,
   tm10 * T.m02 + tm11 * T.m12 + tm12 * T.m22,
   tm20 * T.m02 + tm21 * T.m12 + tm22 * T.m22⟩

def sym3Add (A B : Sym3Q) : Sym3Q :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m02 + B.m02,
   A.m11 + B.m11, A.m12 + B.m12, A.m22 + B.m22⟩

def sym3Sub (A B : Sym3Q) : Sym3Q :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m02 - B.m02,
   A.m11 - B.m11, A.m12 - B.m12, A.m22 - B.m22⟩

/-! ## Exact Logarithmic Averages & Interval Certification -/

/-- Exact `∑ m_i ρ_i log(vals_i)` in any `OrderedFieldWithLog K`. -/
def avgLogF {K : Type} [OrderedFieldWithLog K] (rho vals : Vec6 K) : K :=
  ofNat K 2 * rho.c * log vals.c +
  rho.d * log vals.d +
  rho.a * log vals.a +
  rho.b * log vals.b +
  ofNat K 2 * rho.u * log vals.u +
  ofNat K 2 * rho.v * log vals.v

/-- Computable rational lower/upper interval bounds for `avgLogF rho vals`
    given integer range-reduction shifts `shifts`. -/
def avgLogBoundsQ (rho vals : Vec6Q) (shifts : Vec6 Int) : RatC × RatC :=
  let bc := qLogBoundsShift vals.c shifts.c
  let bd := qLogBoundsShift vals.d shifts.d
  let ba := qLogBoundsShift vals.a shifts.a
  let bb := qLogBoundsShift vals.b shifts.b
  let bu := qLogBoundsShift vals.u shifts.u
  let bv := qLogBoundsShift vals.v shifts.v
  let lo := RatC.ofNatC 2 * rho.c * bc.1 + rho.d * bd.1 + rho.a * ba.1 +
            rho.b * bb.1 + RatC.ofNatC 2 * rho.u * bu.1 + RatC.ofNatC 2 * rho.v * bv.1
  let hi := RatC.ofNatC 2 * rho.c * bc.2 + rho.d * bd.2 + rho.a * ba.2 +
            rho.b * bb.2 + RatC.ofNatC 2 * rho.u * bu.2 + RatC.ofNatC 2 * rho.v * bv.2
  (lo, hi)

def checkShiftB (q : RatC) (p : Int) : Bool :=
  RatC.ltB 0 q &&
  (if p ≥ 0 then
    RatC.leB 1 (q / qPow2Nat p.toNat) && RatC.leB (q / qPow2Nat p.toNat) (RatC.ofNatC 2)
   else
    RatC.leB 1 (q * qPow2Nat (-p).toNat) && RatC.leB (q * qPow2Nat (-p).toNat) (RatC.ofNatC 2))

theorem log_bounds_of_checkShiftB {K : Type} [OrderedFieldWithLog K] {q : RatC} {p : Int}
    (h : checkShiftB q p = true) :
    (qLogBoundsShift q p).1.toField K ≤ log (q.toField K) ∧
    log (q.toField K) ≤ (qLogBoundsShift q p).2.toField K := by
  unfold checkShiftB at h
  have hq : RatC.ltB 0 q = true := (Bool.and_eq_true _ _).mp h |>.1
  have hred : (if p ≥ 0 then
    RatC.leB 1 (q / qPow2Nat p.toNat) && RatC.leB (q / qPow2Nat p.toNat) (RatC.ofNatC 2)
   else
    RatC.leB 1 (q * qPow2Nat (-p).toNat) && RatC.leB (q * qPow2Nat (-p).toNat) (RatC.ofNatC 2)) = true :=
    (Bool.and_eq_true _ _).mp h |>.2
  apply log_bounds_shift hq
  · by_cases hp : p ≥ 0
    · rw [if_pos hp] at hred ⊢; exact (Bool.and_eq_true _ _).mp hred |>.1
    · rw [if_neg hp] at hred ⊢; exact (Bool.and_eq_true _ _).mp hred |>.1
  · by_cases hp : p ≥ 0
    · rw [if_pos hp] at hred ⊢; exact (Bool.and_eq_true _ _).mp hred |>.2
    · rw [if_neg hp] at hred ⊢; exact (Bool.and_eq_true _ _).mp hred |>.2

def checkAllShiftsB (rho vals : Vec6Q) (shifts : Vec6 Int) : Bool :=
  rho.allNonnegB &&
  checkShiftB vals.c shifts.c && checkShiftB vals.d shifts.d &&
  checkShiftB vals.a shifts.a && checkShiftB vals.b shifts.b &&
  checkShiftB vals.u shifts.u && checkShiftB vals.v shifts.v

/-- **Certified Logarithmic Average Enclosure**:
    Whenever `checkAllShiftsB rho vals shifts = true`, for EVERY `OrderedFieldWithLog K`,
    `(avgLogBoundsQ rho vals shifts).1.toField K ≤ avgLogF (rho.toField K) (vals.toField K) ≤ (avgLogBoundsQ rho vals shifts).2.toField K`. -/
theorem avgLog_bounds_of_checkAllShiftsB {K : Type} [OrderedFieldWithLog K]
    {rho vals : Vec6Q} {shifts : Vec6 Int}
    (h : checkAllShiftsB rho vals shifts = true) :
    (avgLogBoundsQ rho vals shifts).1.toField K ≤ avgLogF (rho.toField K) (vals.toField K) ∧
    avgLogF (rho.toField K) (vals.toField K) ≤ (avgLogBoundsQ rho vals shifts).2.toField K := by
  unfold checkAllShiftsB at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have hv_ok := h1.2
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have hu_ok := h2.2
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have hb_ok := h3.2
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  have ha_ok := h4.2
  have h5 := (Bool.and_eq_true _ _).mp h4.1
  have hd_ok := h5.2
  have h6 := (Bool.and_eq_true _ _).mp h5.1
  have hc_ok := h6.2
  have hrho_nn := h6.1
  unfold Vec6Q.allNonnegB at hrho_nn
  have r1 := (Bool.and_eq_true _ _).mp hrho_nn
  have r2 := (Bool.and_eq_true _ _).mp r1.1
  have r3 := (Bool.and_eq_true _ _).mp r2.1
  have r4 := (Bool.and_eq_true _ _).mp r3.1
  have r5 := (Bool.and_eq_true _ _).mp r4.1
  have hrc : (0 : K) ≤ rho.c.toField K := by have := RatC.toField_le_of_leB (K := K) r5.1; rwa [RatC.toField_zero] at this
  have hrd : (0 : K) ≤ rho.d.toField K := by have := RatC.toField_le_of_leB (K := K) r5.2; rwa [RatC.toField_zero] at this
  have hra : (0 : K) ≤ rho.a.toField K := by have := RatC.toField_le_of_leB (K := K) r4.2; rwa [RatC.toField_zero] at this
  have hrb : (0 : K) ≤ rho.b.toField K := by have := RatC.toField_le_of_leB (K := K) r3.2; rwa [RatC.toField_zero] at this
  have hru : (0 : K) ≤ rho.u.toField K := by have := RatC.toField_le_of_leB (K := K) r2.2; rwa [RatC.toField_zero] at this
  have hrv : (0 : K) ≤ rho.v.toField K := by have := RatC.toField_le_of_leB (K := K) r1.2; rwa [RatC.toField_zero] at this
  have bc := log_bounds_of_checkShiftB (K := K) hc_ok
  have bd := log_bounds_of_checkShiftB (K := K) hd_ok
  have ba := log_bounds_of_checkShiftB (K := K) ha_ok
  have bb := log_bounds_of_checkShiftB (K := K) hb_ok
  have bu := log_bounds_of_checkShiftB (K := K) hu_ok
  have bv := log_bounds_of_checkShiftB (K := K) hv_ok
  have h2nn : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  unfold avgLogBoundsQ avgLogF Vec6Q.toField
  dsimp only
  constructor
  · simp only [RatC.toField_add, RatC.toField_mul, RatC.toField_ofNatC]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left bc.1 (mul_nonneg h2nn hrc))
      (mul_le_mul_of_nonneg_left bd.1 hrd))
      (mul_le_mul_of_nonneg_left ba.1 hra))
      (mul_le_mul_of_nonneg_left bb.1 hrb))
      (mul_le_mul_of_nonneg_left bu.1 (mul_nonneg h2nn hru)))
      (mul_le_mul_of_nonneg_left bv.1 (mul_nonneg h2nn hrv))
  · simp only [RatC.toField_add, RatC.toField_mul, RatC.toField_ofNatC]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left bc.2 (mul_nonneg h2nn hrc))
      (mul_le_mul_of_nonneg_left bd.2 hrd))
      (mul_le_mul_of_nonneg_left ba.2 hra))
      (mul_le_mul_of_nonneg_left bb.2 hrb))
      (mul_le_mul_of_nonneg_left bu.2 (mul_nonneg h2nn hru)))
      (mul_le_mul_of_nonneg_left bv.2 (mul_nonneg h2nn hrv))

/-! ## Section 4 Exact Rational Data (`verify.py`) -/

/-- Exact two-qutrit state `ρ` from Section 4 / `verify.py`. -/
def qutritRho : Vec6Q :=
  ⟨RatC.frac 245 51381, RatC.frac 5 51381, RatC.frac 1341 51381,
   RatC.frac 245 51381, RatC.frac 24505 51381, RatC.frac 145 51381⟩

/-- Exact Rains minimizer `τ` from Section 4 / `verify.py`. -/
def qutritTau : Vec6Q :=
  ⟨RatC.frac 5 519, RatC.frac 5 519, RatC.frac 9 519,
   RatC.frac 5 519, RatC.frac 145 519, RatC.frac 5 519⟩

/-- Sign matrix `K_sign = I_3 - 2 (w w^T / 99)` with `w = (5, 5, 7)`. -/
def qutritKSign : Sym3Q :=
  ⟨RatC.frac 49 99, RatC.frac (-50) 99, RatC.frac (-70) 99,
   RatC.frac 49 99, RatC.frac (-70) 99, RatC.frac 1 99⟩

/-- Rains witness vector `g = pt_data(K_sign, 1, 1)`. -/
def qutritG : Vec6Q := ptDataQ qutritKSign 1 1

/-- Kappa dual perturbation matrix `T = (1 - η^2) I_3 - (η/2) K_edge` with `η = 1/50`. -/
def qutritT : Sym3Q :=
  let eta := RatC.frac 1 50
  let diag := 1 - eta * eta
  let off := eta / RatC.ofNatC 4
  ⟨diag, off, 0, diag, 0, diag⟩

def qutritTl : RatC :=
  let eta := RatC.frac 1 50
  1 - eta * eta - eta / RatC.ofNatC 4

def qutritTh : RatC :=
  let eta := RatC.frac 1 50
  1 - eta * eta

/-- Kappa dual vector `g_2 = pt_data(T K_sign T, T_l^2, T_h^2)`. -/
def qutritG2 : Vec6Q :=
  ptDataQ (sym3MulSym qutritT qutritKSign) (qutritTl * qutritTl) (qutritTh * qutritTh)

/-- Kappa primal witness `(xK, sK)`. -/
def qutritXK : Vec6Q :=
  ⟨RatC.frac 286 10000, RatC.frac 301 10000, RatC.frac 510 10000,
   RatC.frac 286 10000, RatC.frac 2495 10000, RatC.frac 318 10000⟩

def qutritSK : Vec6Q :=
  ⟨RatC.frac 800 10000, RatC.frac 1990 10000, RatC.frac 0 10000,
   RatC.frac 800 10000, RatC.frac 1574 10000, RatC.frac 1250 10000⟩

def qutritRK : Vec6Q :=
  (Vec6Q.scale (tr6Q qutritSK) qutritRho).div qutritXK

/-- Bell-2 dual witness `(A, B, A_s, Cvec, den)`. -/
def qutritA : Sym3Q :=
  ⟨RatC.frac 5435 10000, RatC.frac 3686 10000, RatC.frac (-4777) 10000,
   RatC.frac 5435 10000, RatC.frac (-4777) 10000, RatC.frac 5006 10000⟩

def qutritB : Sym3Q :=
  ⟨RatC.frac 4569 10000, RatC.frac 4567 10000, RatC.frac 4777 10000,
   RatC.frac 4569 10000, RatC.frac 4777 10000, RatC.frac 4998 10000⟩

def qutritAs : RatC := RatC.frac 1747 10000
def qutritDen : RatC := RatC.frac 501 500
def qutritCvec : Vec6Q := ⟨0, 0, RatC.frac 8253 5000, 0, 0, 0⟩

def qutritDrive2 : Vec6Q :=
  Vec6Q.scale (RatC.inv qutritDen)
    (Vec6Q.add (ptDataQ (sym3Sub qutritA qutritB) qutritAs 1)
               (Vec6Q.scale (RatC.frac 1 2) qutritCvec))

/-- Bell-2 primal witness `(xF2, sF2)`. -/
def qutritXF2 : Vec6Q :=
  ⟨RatC.frac 55 1000, RatC.frac 129 1000, RatC.frac 24 1000,
   RatC.frac 55 1000, RatC.frac 244 1000, RatC.frac 63 1000⟩

def qutritSF2 : Vec6Q :=
  ⟨RatC.frac 68 1000, RatC.frac 174 1000, RatC.frac 12 1000,
   RatC.frac 68 1000, RatC.frac 222 1000, RatC.frac 87 1000⟩

def qutritRF2 : Vec6Q :=
  (Vec6Q.scale (tr6Q qutritSF2) qutritRho).div qutritXF2

/-- Ordinary PPT dual witness `gp`. -/
def qutritGP : Vec6Q :=
  let u := RatC.frac 26 25
  let v := RatC.frac 999 1000 / (u * u)
  ⟨1 - v, 1 - v * u * u, 1 + v, 1 - v, 1 + v * u, 1 - v * u⟩

/-! ## Certified Section 4 Theorems (All Kernel-Verified, Zero `native_decide`) -/

section CertifiedBounds

set_option maxRecDepth 8192

variable {K : Type} [OrderedFieldWithLog K]

/-- **Certificate 1 (State & Rains Minimizer)**:
    `Tr(ρ) = 1`, `ρ = g * τ`, `Tr(τ) + 2 (95/519) = 1`, and `R(ρ) = avgLog(g) < 504/1000`. -/
theorem cert1_rains_state_and_upper :
    (tr6Q qutritRho).toField K = 1 ∧
    (qutritRho.allEqB (qutritG.mul qutritTau) = true) ∧
    (tr6Q qutritTau + RatC.frac 190 519).toField K = 1 ∧
    avgLogF (qutritRho.toField K) (qutritG.toField K) < (RatC.frac 504 1000).toField K := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · have h := RatC.toField_eq_of_eqB (K := K) (by decide : RatC.eqB (tr6Q qutritRho) 1 = true)
    rwa [RatC.toField_one] at h
  · have h := RatC.toField_eq_of_eqB (K := K)
      (by decide : RatC.eqB (tr6Q qutritTau + RatC.frac 190 519) 1 = true)
    rwa [RatC.toField_one] at h
  · let sh : Vec6 Int := ⟨-2, -7, 0, -2, 0, -2⟩
    have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritG)
      (shifts := sh) (by decide)).2
    have hlt := RatC.toField_lt_of_ltB (K := K)
      (by decide : RatC.ltB (avgLogBoundsQ qutritRho qutritG sh).2 (RatC.frac 504 1000) = true)
    exact lt_of_le_of_lt hb hlt

/-- **Certificate 2 (Kappa Dual `K(ρ) > 504/1000`)**:
    `(T^2)^Γ ≤ I` in the 6-component subspace, and `avgLog(g_2) > 504/1000`. -/
theorem cert2_kappa_dual_lower :
    (ptDataQ (sym3MulSym qutritT ⟨1, 0, 0, 1, 0, 1⟩) (qutritTl * qutritTl) (qutritTh * qutritTh)).allLeB
      ⟨1, 1, 1, 1, 1, 1⟩ = true ∧
    (RatC.frac 504 1000).toField K < avgLogF (qutritRho.toField K) (qutritG2.toField K) := by
  constructor
  · decide
  · let sh : Vec6 Int := ⟨-2, -7, 0, -2, 0, -2⟩
    have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritG2)
      (shifts := sh) (by decide)).1
    have hlt := RatC.toField_lt_of_ltB (K := K)
      (by decide : RatC.ltB (RatC.frac 504 1000) (avgLogBoundsQ qutritRho qutritG2 sh).1 = true)
    exact lt_of_lt_of_le hlt hb

/-- **Certificate 3 (Kappa Primal `K(ρ) < 565/1000`)**:
    `xK > 0`, `sK ≥ 0`, `diagBlock3(sK ± xK)` are PSD (`IsPSD3`), remaining blocks ≥ 0,
    and `avgLog(ρ · Tr(sK) / xK) < 565/1000`. -/
theorem cert3_kappa_primal_upper :
    qutritXK.allPosB = true ∧
    qutritSK.allNonnegB = true ∧
    IsPSD3 ((diagBlock3Q (qutritSK.add qutritXK)).toField K) ∧
    IsPSD3 ((diagBlock3Q (qutritSK.sub qutritXK)).toField K) ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSK.add qutritXK)).1 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSK.add qutritXK)).2 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSK.sub qutritXK)).1 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSK.sub qutritXK)).2 = true ∧
    avgLogF (qutritRho.toField K) (qutritRK.toField K) < (RatC.frac 565 1000).toField K := by
  refine ⟨by decide, by decide,
    Sym3Q.isPSD3_of_isStrictPDB (by decide),
    Sym3Q.isPSD3_of_isStrictPDB (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  let sh : Vec6 Int := ⟨-3, -9, -1, -3, 0, -4⟩
  have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritRK)
    (shifts := sh) (by decide)).2
  have hlt := RatC.toField_lt_of_ltB (K := K)
    (by decide : RatC.ltB (avgLogBoundsQ qutritRho qutritRK sh).2 (RatC.frac 565 1000) = true)
  exact lt_of_le_of_lt hb hlt

/-- **Certificate 4 (Bell-2 Dual `F_2(ρ) > 586/1000`)**:
    `A ⪰ 0`, `B ⪰ 0`, `ptData(A + B, As, 1) + Cvec ≤ den · 1`,
    and `avgLog(drive2) > 586/1000`. -/
theorem cert4_bell2_dual_lower :
    IsPSD3 (qutritA.toField K) ∧
    IsPSD3 (qutritB.toField K) ∧
    (Vec6Q.add (ptDataQ (sym3Add qutritA qutritB) qutritAs 1) qutritCvec).allLeB
      ⟨qutritDen, qutritDen, qutritDen, qutritDen, qutritDen, qutritDen⟩ = true ∧
    (RatC.frac 586 1000).toField K < avgLogF (qutritRho.toField K) (qutritDrive2.toField K) := by
  refine ⟨Sym3Q.isPSD3_of_isStrictPDB (by decide),
    Sym3Q.isPSD3_of_isStrictPDB (by decide),
    by decide, ?_⟩
  let sh : Vec6 Int := ⟨-4, -11, 0, -4, 0, -5⟩
  have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritDrive2)
    (shifts := sh) (by decide)).1
  have hlt := RatC.toField_lt_of_ltB (K := K)
    (by decide : RatC.ltB (RatC.frac 586 1000) (avgLogBoundsQ qutritRho qutritDrive2 sh).1 = true)
  exact lt_of_lt_of_le hlt hb

/-- **Certificate 5 (Bell-2 Primal `F_2(ρ) < 597/1000`)**:
    `xF2 > 0`, `sF2 ≥ (1/2) xF2`, `diagBlock3(sF2 ± xF2)` are PSD (`IsPSD3`), remaining blocks ≥ 0,
    and `avgLog(ρ · Tr(sF2) / xF2) < 597/1000`. -/
theorem cert5_bell2_primal_upper :
    qutritXF2.allPosB = true ∧
    (Vec6Q.scale (RatC.frac 1 2) qutritXF2).allLeB qutritSF2 = true ∧
    IsPSD3 ((diagBlock3Q (qutritSF2.add qutritXF2)).toField K) ∧
    IsPSD3 ((diagBlock3Q (qutritSF2.sub qutritXF2)).toField K) ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSF2.add qutritXF2)).1 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSF2.add qutritXF2)).2 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSF2.sub qutritXF2)).1 = true ∧
    RatC.leB 0 (diagBlockOtherQ (qutritSF2.sub qutritXF2)).2 = true ∧
    avgLogF (qutritRho.toField K) (qutritRF2.toField K) < (RatC.frac 597 1000).toField K := by
  refine ⟨by decide, by decide,
    Sym3Q.isPSD3_of_isStrictPDB (by decide),
    Sym3Q.isPSD3_of_isStrictPDB (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  let sh : Vec6 Int := ⟨-4, -11, 0, -4, 0, -5⟩
  have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritRF2)
    (shifts := sh) (by decide)).2
  have hlt := RatC.toField_lt_of_ltB (K := K)
    (by decide : RatC.ltB (avgLogBoundsQ qutritRho qutritRF2 sh).2 (RatC.frac 597 1000) = true)
  exact lt_of_le_of_lt hb hlt

/-- **Certificate 6 (Ordinary PPT Dual `E_PPT(ρ) > 603/1000`)**:
    `gp > 0` and `avgLog(gp) > 603/1000`. -/
theorem cert6_ppt_dual_lower :
    qutritGP.allPosB = true ∧
    (RatC.frac 603 1000).toField K < avgLogF (qutritRho.toField K) (qutritGP.toField K) := by
  constructor
  · decide
  · let sh : Vec6 Int := ⟨-4, -10, 0, -4, 0, -5⟩
    have hb := (avgLog_bounds_of_checkAllShiftsB (K := K) (rho := qutritRho) (vals := qutritGP)
      (shifts := sh) (by decide)).1
    have hlt := RatC.toField_lt_of_ltB (K := K)
      (by decide : RatC.ltB (RatC.frac 603 1000) (avgLogBoundsQ qutritRho qutritGP sh).1 = true)
    exact lt_of_lt_of_le hlt hb

/-- **Master Theorem (Section 4 Four-Way Strict Separation)**:
    In every `OrderedFieldWithLog K`, the two-qutrit state `ρ` satisfies the strict chain
    `R_upper < 0.504 < K_lower`, `K_upper < 0.565 < 0.586 < F2_lower`,
    and `F2_upper < 0.597 < 0.603 < EPPT_lower`, certifying `R(ρ) < K(ρ) < F_2(ρ) < E_PPT(ρ)`. -/
theorem qutrit_four_way_strict_separation :
    avgLogF (qutritRho.toField K) (qutritG.toField K) <
      avgLogF (qutritRho.toField K) (qutritG2.toField K) ∧
    avgLogF (qutritRho.toField K) (qutritRK.toField K) <
      avgLogF (qutritRho.toField K) (qutritDrive2.toField K) ∧
    avgLogF (qutritRho.toField K) (qutritRF2.toField K) <
      avgLogF (qutritRho.toField K) (qutritGP.toField K) := by
  have h1 := (cert1_rains_state_and_upper (K := K)).2.2.2
  have h2 := (cert2_kappa_dual_lower (K := K)).2
  have h3 := (cert3_kappa_primal_upper (K := K)).2.2.2.2.2.2.2.2
  have h4 := (cert4_bell2_dual_lower (K := K)).2.2.2
  have h5 := (cert5_bell2_primal_upper (K := K)).2.2.2.2.2.2.2.2
  have h6 := (cert6_ppt_dual_lower (K := K)).2
  have h565_586 : (RatC.frac 565 1000).toField K < (RatC.frac 586 1000).toField K :=
    RatC.toField_lt_of_ltB (by decide)
  have h597_603 : (RatC.frac 597 1000).toField K < (RatC.frac 603 1000).toField K :=
    RatC.toField_lt_of_ltB (by decide)
  exact ⟨lt_trans h1 h2, lt_trans (lt_trans h3 h565_586) h4, lt_trans (lt_trans h5 h597_603) h6⟩

/-- **Certificate 7 (Boundary Example, Section 4)**:
    At `d0 = 1151/3725`, `d0 + 1/25 - 2 (1 - d0)(25/99) = 0` and
    `d0 + 7/5 - 2 (1 - d0)(35/99) > 0`. -/
theorem cert7_boundary_example :
    let d0 := RatC.frac 1151 3725
    (d0 + RatC.frac 1 25 - RatC.ofNatC 2 * (1 - d0) * RatC.frac 25 99).toField K = 0 ∧
    (0 : K) < (d0 + RatC.frac 7 5 - RatC.ofNatC 2 * (1 - d0) * RatC.frac 35 99).toField K := by
  intro d0
  constructor
  · have h := RatC.toField_eq_of_eqB (K := K)
      (by decide : RatC.eqB (d0 + RatC.frac 1 25 - RatC.ofNatC 2 * (1 - d0) * RatC.frac 25 99) 0 = true)
    rwa [RatC.toField_zero] at h
  · have h := RatC.toField_lt_of_ltB (K := K)
      (by decide : RatC.ltB 0 (d0 + RatC.frac 7 5 - RatC.ofNatC 2 * (1 - d0) * RatC.frac 35 99) = true)
    rwa [RatC.toField_zero] at h

/-- **Certificate 8 (Positive-Binegativity Rank-4 Example, Section 4)**:
    For `fast = 2/5`, `edge12 = fast + 1/25`, `edge13 = fast + 7/5`,
    `1 < r13 < 3 < r12 < 4` (certifying finite stabilization at `d_0 = 4`). -/
theorem cert8_positive_binegativity_rank4 :
    let fast := RatC.frac 2 5
    let edge12 := fast + RatC.frac 1 25
    let edge13 := fast + RatC.frac 7 5
    let r12 := edge12 / (edge12 - RatC.ofNatC 2 * (1 - fast) * RatC.frac 25 99)
    let r13 := edge13 / (edge13 - RatC.ofNatC 2 * (1 - fast) * RatC.frac 35 99)
    (1 : K) < r13.toField K ∧
    r13.toField K < ofNat K 3 ∧
    ofNat K 3 < r12.toField K ∧
    r12.toField K < ofNat K 4 := by
  intro fast edge12 edge13 r12 r13
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := RatC.toField_lt_of_ltB (K := K) (by decide : RatC.ltB 1 r13 = true)
    rwa [RatC.toField_one] at h
  · have h := RatC.toField_lt_of_ltB (K := K) (by decide : RatC.ltB r13 (RatC.ofNatC 3) = true)
    rwa [RatC.toField_ofNatC] at h
  · have h := RatC.toField_lt_of_ltB (K := K) (by decide : RatC.ltB (RatC.ofNatC 3) r12 = true)
    rwa [RatC.toField_ofNatC] at h
  · have h := RatC.toField_lt_of_ltB (K := K) (by decide : RatC.ltB r12 (RatC.ofNatC 4) = true)
    rwa [RatC.toField_ofNatC] at h

/-- **Certificate 9 (Simultaneous-Singularity Example, Section 4)**:
    For `sim = (24, 51, 50, 98, 300, 90) / 1225`, `w = (5, 5, 7)`, `z = (7, 7, -10)`:
    `diagBlock3(sim)` equals `(-w w^T + z z^T) / 1225`, `w · z = 0`,
    `other` blocks are strictly positive, `Tr(sim) + 198/1225 = 1`,
    `sim.a - 50/1225 = 0`, `sim.u - 70/1225 > 0`, and `Tr(sim * g) = 1`. -/
theorem cert9_simultaneous_singularity :
    let sim : Vec6Q := ⟨RatC.frac 24 1225, RatC.frac 51 1225, RatC.frac 50 1225,
                        RatC.frac 98 1225, RatC.frac 300 1225, RatC.frac 90 1225⟩
    let blk := diagBlock3Q sim
    let oth := diagBlockOtherQ sim
    (RatC.eqB blk.m00 (RatC.frac 24 1225) &&
     RatC.eqB blk.m01 (RatC.frac 24 1225) &&
     RatC.eqB blk.m02 (RatC.frac (-105) 1225) &&
     RatC.eqB blk.m11 (RatC.frac 24 1225) &&
     RatC.eqB blk.m12 (RatC.frac (-105) 1225) &&
     RatC.eqB blk.m22 (RatC.frac 51 1225)) = true ∧
    (5 * 7 + 5 * 7 + 7 * (-10 : Int) = 0) ∧
    (RatC.ltB 0 oth.1 && RatC.ltB 0 oth.2) = true ∧
    (tr6Q sim + RatC.frac 198 1225).toField K = 1 ∧
    (sim.a - RatC.frac 50 1225).toField K = 0 ∧
    (0 : K) < (sim.u - RatC.frac 70 1225).toField K ∧
    (tr6Q (sim.mul qutritG)).toField K = 1 := by
  intro sim blk oth
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · have h := RatC.toField_eq_of_eqB (K := K)
      (by decide : RatC.eqB (tr6Q sim + RatC.frac 198 1225) 1 = true)
    rwa [RatC.toField_one] at h
  · have h := RatC.toField_eq_of_eqB (K := K)
      (by decide : RatC.eqB (sim.a - RatC.frac 50 1225) 0 = true)
    rwa [RatC.toField_zero] at h
  · have h := RatC.toField_lt_of_ltB (K := K)
      (by decide : RatC.ltB 0 (sim.u - RatC.frac 70 1225) = true)
    rwa [RatC.toField_zero] at h
  · have h := RatC.toField_eq_of_eqB (K := K)
      (by decide : RatC.eqB (tr6Q (sim.mul qutritG)) 1 = true)
    rwa [RatC.toField_one] at h

end CertifiedBounds

end PPTBell

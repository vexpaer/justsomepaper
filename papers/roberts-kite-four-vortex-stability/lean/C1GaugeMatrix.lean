module

public import VortexGauge
public import C1GlobalCore

@[expose] public section

namespace KiteDynamics
open C1Intervals Finset

noncomputable section

/-- The four components of the velocity on the fixed-impulse section, in
the order x, X, y, Y, at displacement `p` from the reference kite. -/
def c1SectionField (m k l : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  let x := p 0
  let X := p 1
  let y := -k+p 2
  let Y := l+p 3
  let q := c1FixedWidth m k l x X y Y
  let V := gaugeVelocity (fourCirculations m) q x X y Y
  ![(V 2).1, (V 3).1, (V 2).2, (V 3).2] i

def c1WidthSlope (m k l : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ((((m+2)/(m+3))*k-(-m/(m+3))*l)*p 2 +
    ((-m/(m+3))*k-(3*m/(m+3))*l)*p 3)/2

def c1VelocitySlope (m k l : ℝ) (p : Fin 4 → ℝ) (r : Fin 4) : ℝ × ℝ :=
  let w := gaugeChart (c1WidthSlope m k l p) (p 0) (p 1) (p 2) (p 3)
  (∑ j, fourCirculations m j * (pairDerivative (kite k l) w r j).1,
   ∑ j, fourCirculations m j * (pairDerivative (kite k l) w r j).2)

/-- Entrywise derivative obtained by differentiating the physical field. -/
def c1SectionSlope (m k l : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  let D := c1VelocitySlope m k l p
  let ω := kiteOmega m k l
  let dw := ((D 1).2-(D 0).2)/2 - ω*c1WidthSlope m k l p
  let xm := ((D 0).1+(D 1).1)/2
  let ym := ((D 0).2+(D 1).2)/2
  ![(D 2).1-xm+ω*p 2-k*dw, (D 3).1-xm+ω*p 3+l*dw,
    (D 2).2-ym-ω*p 0, (D 3).2-ym-ω*p 1] i

theorem c1_section_directional_derivative {m k l : ℝ}
    (hz : CollisionFree (kite k l)) (p : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun t => c1SectionField m k l (fun j => t*p j) i)
      (c1SectionSlope m k l p i) 0 := by
  have h2 := c1_fixed_section_hasDerivAt m k l (p 0) (p 1) (p 2) (p 3) hz 2
  have h3 := c1_fixed_section_hasDerivAt m k l (p 0) (p 1) (p 2) (p 3) hz 3
  fin_cases i
  · convert h2.1 using 1 <;> try rfl
    simp [c1SectionSlope, c1VelocitySlope, c1WidthSlope, kite, gaugeChart]; ring
  · convert h3.1 using 1 <;> try rfl
    simp [c1SectionSlope, c1VelocitySlope, c1WidthSlope, kite, gaugeChart]; ring
  · convert h2.2 using 1 <;> try rfl
    simp [c1SectionSlope, c1VelocitySlope, c1WidthSlope, kite, gaugeChart]
  · convert h3.2 using 1 <;> try rfl
    simp [c1SectionSlope, c1VelocitySlope, c1WidthSlope, kite, gaugeChart]

def c1Basis (j i : Fin 4) : ℝ := if j = i then 1 else 0

private def circE : Expr := c1CirculationExpr .k .l
private def basE (j i : Fin 4) : Expr := if j = i then 1 else 0
private def qE (j : Fin 4) : Expr :=
  let m := circE
  let a := (m+2)/(m+3)
  let b := -m/(m+3)
  let c := 3*m/(m+3)
  ((a*Expr.k-b*Expr.l)*basE j 2+(b*Expr.k-c*Expr.l)*basE j 3)/2
private def axE : Fin 4 → Expr := c1ExprVec4 (-1) 1 0 0
private def ayE : Fin 4 → Expr := c1ExprVec4 0 0 (-Expr.k) Expr.l
private def uxE (j : Fin 4) : Fin 4 → Expr := c1ExprVec4 (-(qE j)) (qE j) (basE j 0) (basE j 1)
private def uyE (j : Fin 4) : Fin 4 → Expr := c1ExprVec4 0 0 (basE j 2) (basE j 3)
private def gammaE : Fin 4 → Expr := c1ExprVec4 1 1 1 circE
private def omegaE : Expr := 1/2 + 1/(1+Expr.k*Expr.k) + circE/(1+Expr.l*Expr.l)
private def pairE (j r s : Fin 4) (isX : Bool) : Expr :=
  if r = s then 0 else
    let a := axE r-axE s
    let b := ayE r-ayE s
    let d := (a*a+b*b)^2
    let re := gammaE s*(a*a-b*b)/d
    let im := gammaE s*2*a*b/d
    if isX then im*(uxE j r-uxE j s)-re*(uyE j r-uyE j s)
    else -(re*(uxE j r-uxE j s)+im*(uyE j r-uyE j s))

private def sumE (j r : Fin 4) (x : Bool) : Expr :=
  c1ExprSum4 (fun s => pairE j r s x)

private theorem linearizationE (i j : Fin 4) :
    c1LinearizationExpr .k .l i j =
      let dx (r : Fin 4) := sumE j r true
      let dy (r : Fin 4) := sumE j r false
      let dw := (dy 1-dy 0)/2-omegaE*qE j
      let xm := (dx 0+dx 1)/2
      let ym := (dy 0+dy 1)/2
      c1ExprVec4 (dx 2-xm+omegaE*basE j 2-Expr.k*dw)
        (dx 3-xm+omegaE*basE j 3+Expr.l*dw)
        (dy 2-ym-omegaE*basE j 0) (dy 3-ym-omegaE*basE j 1) i := rfl

@[local simp] private theorem eval_div' (k l : ℝ) (a b : Expr) :
    (a/b : Expr).eval k l = a.eval k l / b.eval k l := by
  change a.eval k l * (b.eval k l)⁻¹ = a.eval k l / b.eval k l
  rw [div_eq_mul_inv]
@[local simp] private theorem eval_0 (k l : ℝ) : (0 : Expr).eval k l = 0 := by
  simpa only [Nat.cast_zero] using Expr.eval_ofNat k l 0
@[local simp] private theorem eval_1 (k l : ℝ) : (1 : Expr).eval k l = 1 := by
  simpa only [Nat.cast_one] using Expr.eval_ofNat k l 1
@[local simp] private theorem eval_2 (k l : ℝ) : (2 : Expr).eval k l = 2 := by
  simpa only [Nat.cast_ofNat] using Expr.eval_ofNat k l 2
@[local simp] private theorem eval_3 (k l : ℝ) : (3 : Expr).eval k l = 3 := by
  simpa only [Nat.cast_ofNat] using Expr.eval_ofNat k l 3
@[local simp] private theorem eval_k' (k l : ℝ) : Expr.k.eval k l = k := rfl
@[local simp] private theorem eval_l' (k l : ℝ) : Expr.l.eval k l = l := rfl

@[local simp] private theorem circE_eval (k l : ℝ) : circE.eval k l = kiteCirculation k l := by
  simp [circE, c1CirculationExpr, kiteCirculation]

@[local simp] private theorem basE_eval (k l : ℝ) (j i : Fin 4) :
    (basE j i).eval k l = c1Basis j i := by
  by_cases h : j = i <;> simp [basE, c1Basis, h]

@[local simp] private theorem qE_eval (k l : ℝ) (j : Fin 4) :
    (qE j).eval k l = c1WidthSlope (kiteCirculation k l) k l (c1Basis j) := by
  simp [qE, c1WidthSlope]

@[local simp] private theorem omegaE_eval (k l : ℝ) :
    omegaE.eval k l = kiteOmega (kiteCirculation k l) k l := by
  simp [omegaE, kiteOmega, pow_two]

@[local simp] private theorem axE_eval (k l : ℝ) (i : Fin 4) :
    (axE i).eval k l = (kite k l i).1 := by
  fin_cases i <;> simp [axE, c1ExprVec4, kite]
@[local simp] private theorem ayE_eval (k l : ℝ) (i : Fin 4) :
    (ayE i).eval k l = (kite k l i).2 := by
  fin_cases i <;> simp [ayE, c1ExprVec4, kite]

private def tang (k l : ℝ) (j : Fin 4) : Configuration 4 :=
  gaugeChart (c1WidthSlope (kiteCirculation k l) k l (c1Basis j))
    (c1Basis j 0) (c1Basis j 1) (c1Basis j 2) (c1Basis j 3)

@[local simp] private theorem uxE_eval (k l : ℝ) (j i : Fin 4) :
    (uxE j i).eval k l = (tang k l j i).1 := by
  fin_cases i <;> simp [uxE, c1ExprVec4, tang, gaugeChart]
@[local simp] private theorem uyE_eval (k l : ℝ) (j i : Fin 4) :
    (uyE j i).eval k l = (tang k l j i).2 := by
  fin_cases i <;> simp [uyE, c1ExprVec4, tang, gaugeChart]

@[local simp] private theorem gammaE_eval (k l : ℝ) (i : Fin 4) :
    (gammaE i).eval k l = fourCirculations (kiteCirculation k l) i := by
  fin_cases i <;> simp [gammaE, c1ExprVec4, fourCirculations]

private theorem pairE_eval (k l : ℝ) (j r s : Fin 4) (x : Bool) :
    (pairE j r s x).eval k l = fourCirculations (kiteCirculation k l) s *
    (if x then (pairDerivative (kite k l) (tang k l j) r s).1
          else (pairDerivative (kite k l) (tang k l j) r s).2) := by
  by_cases h : r = s
  · subst s
    cases x <;> simp [pairE, pairDerivative]
  · cases x <;> simp [pairE, h, pairDerivative] <;> ring

private theorem sumE_eval (k l : ℝ) (j r : Fin 4) (x : Bool) :
    (sumE j r x).eval k l =
      if x then (c1VelocitySlope (kiteCirculation k l) k l (c1Basis j) r).1
           else (c1VelocitySlope (kiteCirculation k l) k l (c1Basis j) r).2 := by
  cases x <;> simp [sumE, c1ExprSum4, pairE_eval, c1VelocitySlope, tang, Fin.sum_univ_succ, add_assoc]

/-- The interval certificate's expression is exactly the velocity derivative,
not a separately assumed matrix. -/
theorem c1_section_slope_eq_eval (k l : ℝ) (i j : Fin 4) :
    c1SectionSlope (kiteCirculation k l) k l (c1Basis j) i =
      (c1LinearizationExpr .k .l i j).eval k l := by
  rw [linearizationE]
  fin_cases i <;> simp [c1SectionSlope, c1ExprVec4, sumE_eval]

theorem c1_section_matrix_entry {k l : ℝ}
    (hz : CollisionFree (kite k l)) (i j : Fin 4) :
    HasDerivAt (fun t => c1SectionField (kiteCirculation k l) k l
      (fun a => t*c1Basis j a) i) ((c1LinearizationExpr .k .l i j).eval k l) 0 := by
  rw [← c1_section_slope_eq_eval]
  exact c1_section_directional_derivative hz _ _

/-- Actual coordinate partial derivatives on the fixed-impulse section. -/
def c1PhysicalMatrix (k l : ℝ) (i j : Fin 4) : ℝ :=
  deriv (fun t => c1SectionField (kiteCirculation k l) k l
    (fun a => t*c1Basis j a) i) 0

theorem c1_physical_matrix_eq (k l : ℝ) (hz : CollisionFree (kite k l)) (i j : Fin 4) :
    c1PhysicalMatrix k l i j = (c1LinearizationExpr .k .l i j).eval k l :=
  (c1_section_matrix_entry hz i j).deriv

/-- Product of the off-diagonal rectangular blocks, indexed by the first
two coordinates. -/
def c1PhysicalBlock (k l : ℝ) (i j : Fin 2) : ℝ :=
  let A := c1PhysicalMatrix k l
  A (Fin.castLE (by decide) i) 2 * A 2 (Fin.castLE (by decide) j) +
  A (Fin.castLE (by decide) i) 3 * A 3 (Fin.castLE (by decide) j)

/-- The certified trace, determinant and discriminant are computed from
the actual partial derivatives on the section. -/
theorem c1_physical_block_invariants {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L) :
    let B := c1PhysicalBlock k l
    c1ReducedTrace k l = -B 0 0-B 1 1 ∧
    c1ReducedDet k l = B 0 0*B 1 1-B 0 1*B 1 0 ∧
    c1ReducedDiscriminant k l = (B 0 0-B 1 1)^2+4*B 0 1*B 1 0 := by
  have h := c1_physical_matrix_eq k l (kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne'))
  have h4 : (4 : Expr).eval k l = 4 := by simpa only [Nat.cast_ofNat] using Expr.eval_ofNat k l 4
  have cast0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = (0 : Fin 4) := by decide
  have cast1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = (1 : Fin 4) := by decide
  dsimp only
  simp only [c1PhysicalBlock, cast0, cast1, c1ReducedTrace, c1TraceExpr, c1ReducedDet, c1DetExpr,
    c1ReducedDiscriminant, c1DiscriminantExpr, Expr.eval_sub, Expr.eval_add, Expr.eval_mul,
    Expr.eval_pow, eval_0, h4, h, zero_sub, and_self]


end
end KiteDynamics

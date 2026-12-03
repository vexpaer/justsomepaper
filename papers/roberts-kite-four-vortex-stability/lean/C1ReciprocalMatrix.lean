module

public import C1Reciprocal
public import C1PhysicalSpectrum

/-! Removing the singular powers of the reciprocal distance from the physical
C1 matrix by diagonal similarity. The limiting matrix is algebraic; only
positive reciprocal distances represent actual vortex configurations. -/

@[expose] public section

namespace KiteDynamics
open Matrix Finset
noncomputable section

structure C1MixedBlocks (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  j : R

def regularFromScalars {R : Type*} [OfNat R 1] [OfNat R 2] [OfNat R 3]
    [Add R] [Sub R] [Neg R] [Mul R] [Div R]
    (t l m M w0 r0 u0 s P S f1 F2 : R) : C1MixedBlocks R :=
  let t2 := t*t
  let w := t*w0
  let r := t2*r0
  let u := t2*u0
  let h := 1/2+r+m*P+w
  ⟨h*f1-s+t*((m*S-3*s)*f1-m*u-3*r+w),
   h*F2+t*m*S+t*(m*S-3*s)*F2+t2*(-m*P+m*u),
   -l*(h*f1-s)+((t*M)*S-s)*f1-r+u,
   -l*(h*F2+t*m*S)+((t*M)*S-s)*F2+t*(-(t*M)*P-u+w),
   -m*t*u0-3*t*r0-w0, -m*P+m*u, -r0+u0,
   -M*P-t*u0-w0⟩

/-- A single formula for both real specialization and interval evaluation. -/
def c1RegularBlocks {R : Type*} [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]
    [OfNat R 5] [OfNat R 9] [Add R] [Sub R] [Neg R] [Mul R] [Div R] [Pow R ℕ]
    (t l : R) : C1MixedBlocks R :=
  let t2 := t*t
  let D := (1+t2)*(1+2*l*t-t2)
  let Q := (1+l*t)*(1-3*t2)
  let H := ((5*l^3+l)+(3*l^4-3*l*l-2)*t)/(l+l*l*t)
  let m := -Q*(1+l*l)/(2*D)
  let M := (4*(l+t*(3-t2)+5*l*t2)+Q*t*H)/(2*D)
  let w0 := (l+t*(5-3*t2)+9*l*t2)/(2*D)
  let r0 := (t2-1)/(1+t2)^2
  let u0 := -1/(1+l*t)^2
  let s := 2*t^3/(1+t2)^2
  let P := (1-l*l)/(1+l*l)^2
  let S := 2*l/(1+l*l)^2
  let f1 := (M+m*l)/(2*(m+3))
  let F2 := (-m-3*m*l*t)/(2*(m+3))
  regularFromScalars t l m M w0 r0 u0 s P S f1 F2

def C1MixedBlocks.mat (b : C1MixedBlocks ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,b.a,b.b; 0,0,b.c,b.d; b.e,b.f,0,0; b.g,b.j,0,0]

def C1MixedBlocks.traceCoeff {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] (b : C1MixedBlocks R) : R :=
  -(b.a*b.e+b.b*b.g)-(b.c*b.f+b.d*b.j)

def C1MixedBlocks.detCoeff {R : Type*} [Sub R] [Mul R] (b : C1MixedBlocks R) : R :=
  (b.a*b.d-b.b*b.c)*(b.e*b.j-b.f*b.g)

def C1MixedBlocks.discriminant {R : Type*} [OfNat R 4] [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (b : C1MixedBlocks R) : R :=
  ((b.a*b.e+b.b*b.g)-(b.c*b.f+b.d*b.j))^2+4*(b.a*b.f+b.b*b.j)*(b.c*b.e+b.d*b.g)

theorem c1_mixed_discriminant (b : C1MixedBlocks ℝ) :
    b.discriminant = b.traceCoeff^2-4*b.detCoeff := by
  unfold C1MixedBlocks.discriminant C1MixedBlocks.traceCoeff C1MixedBlocks.detCoeff
  ring

/-- Pair derivatives on the symmetrical kite depend on just six scalar
weights. The imaginary parts for the reflected pairs have opposite signs. -/
private def kiteWeights (q r s P S u : ℝ) (i j : Fin 4) : ℝ × ℝ :=
  (!![(0,0),(q,0),(r,-s),(P,S);
      (q,0),(0,0),(r,s),(P,-S);
      (r,-s),(r,s),(0,0),(u,0);
      (P,S),(P,-S),(u,0),(0,0)] : Matrix (Fin 4) (Fin 4) (ℝ × ℝ)) i j

private def weightedPair (a : ℝ × ℝ) (v : Configuration 4) (i j : Fin 4) : ℝ × ℝ :=
  (a.2*((v i).1-(v j).1)-a.1*((v i).2-(v j).2),
    -(a.1*((v i).1-(v j).1)+a.2*((v i).2-(v j).2)))

private theorem kite_pair_weights (k l : ℝ) (v : Configuration 4) (i j : Fin 4) :
    pairDerivative (kite k l) v i j =
      weightedPair (kiteWeights (1/4) ((1-k^2)/(1+k^2)^2) (2*k/(1+k^2)^2)
        ((1-l^2)/(1+l^2)^2) (2*l/(1+l^2)^2) (-1/(k+l)^2) i j) v i j := by
  have hk : 1+k^2 ≠ 0 := by positivity
  have hl : 1+l^2 ≠ 0 := by positivity
  by_cases hp : k+l=0
  · have hkl : l = -k := by linarith
    subst l
    fin_cases i <;> fin_cases j <;> ext <;>
      norm_num [pairDerivative, weightedPair, kiteWeights, kite, Matrix.cons_val', pow_two] <;>
      ring_nf
  · have hK : k*l*2+k^2+l^2 ≠ 0 := by
      convert pow_ne_zero 2 hp using 1 <;> ring
    have hL : l*k*2+l^2+k^2 ≠ 0 := by
      convert pow_ne_zero 2 hp using 1 <;> ring
    have hstepK :
        -(k*l*2+k^2+l^2)*(k*l^3*4+k^2*l^2*6+k^3*l*4+k^4+l^4)⁻¹ =
          -(k*l*2+k^2+l^2)⁻¹ := by
      rw [show k*l^3*4+k^2*l^2*6+k^3*l*4+k^4+l^4 = (k*l*2+k^2+l^2)^2 by ring]
      field_simp [hK]
    have hstepL :
        -(l*k*2+l^2+k^2)*(l*k^3*4+l^2*k^2*6+l^3*k*4+l^4+k^4)⁻¹ =
          -(l*k*2+l^2+k^2)⁻¹ := by
      rw [show l*k^3*4+l^2*k^2*6+l^3*k*4+l^4+k^4 = (l*k*2+l^2+k^2)^2 by ring]
      field_simp [hL]
    fin_cases i <;> fin_cases j <;> ext <;>
      norm_num [pairDerivative, weightedPair, kiteWeights, kite, Matrix.cons_val'] <;>
      ring_nf <;> first | rfl | (left; first | solve | linear_combination hstepK | linear_combination hstepL)

/-- Compact, unscaled off-diagonal blocks, with pair and width weights
treated as independent variables to keep polynomial checks small. -/
private def compactBlocks (m N k l w q r s P S u f1 f2 : ℝ) : C1MixedBlocks ℝ :=
  let h := 2*q+r+m*P+w
  ⟨k*(h*f1-s)+(m*S-3*s)*f1-m*u-3*r+w,
    k*(h*f2+m*S)+(m*S-3*s)*f2-m*P+m*u,
    -l*(h*f1-s)+(N*S-s)*f1-r+u,
    -l*(h*f2+m*S)+(N*S-s)*f2-N*P-u+w,
    -m*u-3*r-w,-m*P+m*u,-r+u,-N*P-u-w⟩

private def weightedSection (m k l w q r s P S u f1 f2 : ℝ)
    (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  let f := f1*p 2+f2*p 3
  let v := gaugeChart f (p 0) (p 1) (p 2) (p 3)
  let F (a : Fin 4) (b : Fin 4) := weightedPair (kiteWeights q r s P S u a b) v a b
  let X (a : Fin 4) := ∑ b, fourCirculations m b * (F a b).1
  let Y (a : Fin 4) := ∑ b, fourCirculations m b * (F a b).2
  let z := (Y 1-Y 0)/2-w*f
  ![X 2-(X 0+X 1)/2+w*p 2-k*z, X 3-(X 0+X 1)/2+w*p 3+l*z,
    Y 2-(Y 0+Y 1)/2-w*p 0, Y 3-(Y 0+Y 1)/2-w*p 1] i

set_option maxHeartbeats 2500000 in
private theorem weightedSection_eq (m k l w q r s P S u f1 f2 : ℝ) (i j : Fin 4) :
    weightedSection m k l w q r s P S u f1 f2 (c1Basis j) i =
      (compactBlocks m (m+2) k l w q r s P S u f1 f2).mat i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [weightedSection, weightedPair, kiteWeights, compactBlocks, C1MixedBlocks.mat,
      gaugeChart, c1Basis, fourCirculations, Fin.sum_univ_succ, Matrix.cons_val'] <;> ring

private theorem physicalMatrix_compact {k l : ℝ} (hz : CollisionFree (kite k l)) :
    let m := kiteCirculation k l
    let f1 := (((m+2)/(m+3))*k-(-m/(m+3))*l)/2
    let f2 := ((-m/(m+3))*k-(3*m/(m+3))*l)/2
    (c1PhysicalMatrix k l : Matrix (Fin 4) (Fin 4) ℝ) =
      (compactBlocks m (m+2) k l (kiteOmega m k l)
        (1/4) ((1-k^2)/(1+k^2)^2) (2*k/(1+k^2)^2)
        ((1-l^2)/(1+l^2)^2) (2*l/(1+l^2)^2) (-1/(k+l)^2) f1 f2).mat := by
  dsimp only
  ext i j
  rw [c1_physical_matrix_eq k l hz, ← c1_section_slope_eq_eval]
  rw [← weightedSection_eq]
  unfold c1SectionSlope c1VelocitySlope weightedSection
  simp only [kite_pair_weights]
  have hf (p : Fin 4 → ℝ) :
      c1WidthSlope (kiteCirculation k l) k l p =
      (((kiteCirculation k l+2)/(kiteCirculation k l+3))*k-
        (-kiteCirculation k l/(kiteCirculation k l+3))*l)/2*p 2+
      ((-kiteCirculation k l/(kiteCirculation k l+3))*k-
        (3*kiteCirculation k l/(kiteCirculation k l+3))*l)/2*p 3 := by
    unfold c1WidthSlope
    ring
  rw [hf]

private def reciprocalScale (t : ℝ) : Fin 4 → ℝ := ![1,t,t,t*t]

set_option maxHeartbeats 1000000 in
private theorem scaled_compact (t l m M w r u s P S f F : ℝ) (ht : t ≠ 0) (i j : Fin 4) :
    let A := (compactBlocks m (t*M) (1/t) l (t*w) (1/4)
      (t*t*r) s P S (t*t*u) f (F/t)).mat
    let B := (regularFromScalars t l m M w r u s P S f F).mat
    reciprocalScale t i * B i j = A i j * reciprocalScale t j := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    norm_num [reciprocalScale, compactBlocks, regularFromScalars, C1MixedBlocks.mat,
      Matrix.cons_val'] <;> field_simp [ht] <;> ring

private theorem reciprocal_strength_cancel {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) :
    let D := (1+t*t)*(1+2*l*t-t*t)
    let Q := (1+l*t)*(1-3*(t*t))
    let H := ((5*l^3+l)+(3*l^4-3*l*l-2)*t)/(l+l*l*t)
    let M := (4*(l+t*(3-t*t)+5*l*(t*t))+Q*t*H)/(2*D)
    reciprocalCirculation t l+2 = t*M := by
  let D := (1+t*t)*(1+2*l*t-t*t)
  let Q := (1+l*t)*(1-3*(t*t))
  let H := ((5*l^3+l)+(3*l^4-3*l*l-2)*t)/(l+l*l*t)
  have hl0 : 0 < l := by linarith
  have hdPos : 0 < 1+2*l*t-t*t := by
    have ht2 : t^2 ≤ (527/1000 : ℝ)^2 := by gcongr
    nlinarith only [ht2, mul_nonneg hl0.le ht0.le]
  have hD : D ≠ 0 := by unfold D; positivity
  have hlq : l+l*l*t ≠ 0 := by positivity
  have hq : 3-l*l = t*t*H := by
    unfold H
    field_simp [hlq]
    unfold reciprocalCurve at hroot
    linear_combination -hroot
  have hd : D-Q = t*(l+t*(3-t*t)+5*l*(t*t)) := by
    unfold D Q
    ring
  change reciprocalCirculation t l+2 =
    t*((4*(l+t*(3-t*t)+5*l*(t*t))+Q*t*H)/(2*D))
  have hm : reciprocalCirculation t l = -Q*(1+l*l)/(2*D) := by
    unfold reciprocalCirculation D Q
    simp only [pow_two, neg_mul, mul_assoc]
  rw [hm]
  field_simp [hD]
  linear_combination 4*hd + Q*hq

set_option maxHeartbeats 1800000 in
private theorem reciprocal_regular_matrix_entries {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) (i j : Fin 4) :
    reciprocalScale t i * (c1RegularBlocks t l).mat i j =
      c1PhysicalMatrix (1/t) l i j * reciprocalScale t j := by
  have ht := ht0.ne'
  have hl0 : 0 < l := by linarith
  have hsep : 1/t+l ≠ 0 := by positivity
  have hnorm : 1+t*t ≠ 0 := by positivity
  have hpos : 1+l*t ≠ 0 := by positivity
  let t2 := t*t
  let D := (1+t2)*(1+2*l*t-t2)
  let Q := (1+l*t)*(1-3*t2)
  let H := ((5*l^3+l)+(3*l^4-3*l*l-2)*t)/(l+l*l*t)
  let m := -Q*(1+l*l)/(2*D)
  let M := (4*(l+t*(3-t2)+5*l*t2)+Q*t*H)/(2*D)
  let w0 := (l+t*(5-3*t2)+9*l*t2)/(2*D)
  let r0 := (t2-1)/(1+t2)^2
  let u0 := -1/(1+l*t)^2
  let s := 2*t^3/(1+t2)^2
  let P := (1-l*l)/(1+l*l)^2
  let S := 2*l/(1+l*l)^2
  let f := (M+m*l)/(2*(m+3))
  let F := (-m-3*m*l*t)/(2*(m+3))
  have hmR : reciprocalCirculation t l = m := by
    unfold reciprocalCirculation m D Q t2
    simp only [pow_two, neg_mul, mul_assoc]
  have hm : kiteCirculation (1/t) l = m := (reciprocalCirculation_eq ht).symm.trans hmR
  have hmc : m+2 = t*M := by
    rw [← hmR]
    exact reciprocal_strength_cancel ht0 ht1 hl hroot
  have hw : kiteOmega (kiteCirculation (1/t) l) (1/t) l = t*w0 := by
    rw [reciprocalOmega_eq ht0 ht1 hl]
    unfold w0 D t2
    simp only [pow_two]
    ring
  have hr : (1-(1/t)^2)/(1+(1/t)^2)^2 = t*t*r0 := by
    unfold r0 t2
    have hh : 1+(1/t)^2 = (1+t*t)/(t*t) := by field_simp [ht] <;> ring
    rw [hh]
    field_simp [ht, hnorm]
    <;> ring
  have hs : (2*(1/t))/(1+(1/t)^2)^2 = s := by
    unfold s t2
    have hh : 1+(1/t)^2 = (1+t*t)/(t*t) := by field_simp [ht] <;> ring
    rw [hh]
    field_simp [ht, hnorm]
  have hu : (-1 : ℝ)/(1/t+l)^2 = t*t*u0 := by
    unfold u0
    have hh : (1/t+l) = (1+l*t)/t := by field_simp [ht] <;> ring
    rw [hh]
    field_simp [ht, hpos]
  have hf1 : (((m+2)/(m+3))*(1/t)-(-m/(m+3))*l)/2 = f := by
    unfold f
    rw [hmc]
    have hn : m+3 ≠ 0 := by
      have h := (reciprocalCirculation_range ht0 ht1 hl hroot).1
      rw [hmR] at h
      linarith
    field_simp [ht,hn]
    <;> ring
  have hf2 : ((-m/(m+3))*(1/t)-(3*m/(m+3))*l)/2 = F/t := by
    unfold F
    have hn : m+3 ≠ 0 := by
      have h := (reciprocalCirculation_range ht0 ht1 hl hroot).1
      rw [hmR] at h
      linarith
    field_simp [ht,hn]
    <;> ring
  have hcomp := congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j)
    (physicalMatrix_compact (kite_collisionFree hsep))
  rw [hw, hm,hr,hs,hu,hf1,hf2,hmc] at hcomp
  have hhP : (1-l^2)/(1+l^2)^2 = P := by simp only [P, pow_two]
  have hhS : (2*l)/(1+l^2)^2 = S := by simp only [S, pow_two]
  rw [hhP,hhS] at hcomp
  rw [hcomp]
  exact scaled_compact t l m M w0 r0 u0 s P S f F ht i j

/-- The nonsingular reciprocal matrix has exactly the characteristic
polynomial of the actual fixed-impulse coordinate derivative. -/
theorem c1_reciprocal_charpoly {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    Matrix.charpoly (c1PhysicalMatrix (1/t) l : Matrix (Fin 4) (Fin 4) ℝ) =
      (c1RegularBlocks t l).mat.charpoly := by
  let D := diagonal (reciprocalScale t)
  let E := diagonal (fun i => (reciprocalScale t i)⁻¹)
  let A : Matrix (Fin 4) (Fin 4) ℝ := c1PhysicalMatrix (1/t) l
  let B := (c1RegularBlocks t l).mat
  have hscale (i : Fin 4) : reciprocalScale t i ≠ 0 := by
    fin_cases i <;> norm_num [reciprocalScale, ht0.ne']
  have hDE : D*E = 1 := by simp [D,E,diagonal_mul_diagonal,hscale]
  have hED : E*D = 1 := by simp [D,E,diagonal_mul_diagonal,hscale]
  have hAB : D*B = A*D := by
    ext i j
    change (diagonal (reciprocalScale t) * B) i j = (A * diagonal (reciprocalScale t)) i j
    rw [diagonal_mul, mul_diagonal]
    exact
      reciprocal_regular_matrix_entries ht0 ht1 hl hroot i j
  change A.charpoly = B.charpoly
  calc
    A.charpoly = (A*D*E).charpoly := by rw [mul_assoc,hDE,mul_one]
    _ = (E*(A*D)).charpoly := charpoly_mul_comm _ _
    _ = B.charpoly := by rw [← hAB,← mul_assoc,hED,one_mul]

theorem c1_reciprocal_quartic {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    let B := c1RegularBlocks t l
    Matrix.charpoly (c1PhysicalMatrix (1/t) l : Matrix (Fin 4) (Fin 4) ℝ) =
      Polynomial.X^4 + Polynomial.C B.traceCoeff*Polynomial.X^2 +
        Polynomial.C B.detCoeff := by
  dsimp only
  rw [c1_reciprocal_charpoly ht0 ht1 hl hroot]
  unfold C1MixedBlocks.mat C1MixedBlocks.traceCoeff C1MixedBlocks.detCoeff
  rw [c1_off_diagonal_quartic]
  simp only [map_sub, map_add, map_neg]
  ring

end
end KiteDynamics

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic

@[expose] public section

namespace KiteDynamics
open MvPolynomial

section
variable (R : Type*) [CommRing R]

/-- Unit-frequency angular derivative in two simultaneously rotating planes. -/
noncomputable def c1HopfRotationD : Derivation R (MvPolynomial (Fin 4) R) (MvPolynomial (Fin 4) R) :=
  mkDerivation R ![-X 1, X 0, -X 3, X 2]

/-- The unit kinetic term differentiates positions in the momentum directions. -/
noncomputable def c1HopfKineticD : Derivation R (MvPolynomial (Fin 4) R) (MvPolynomial (Fin 4) R) :=
  mkDerivation R ![X 2, X 3, 0, 0]

private theorem hopf_rotationD_X (i : Fin 4) :
    c1HopfRotationD R (X i) = ![-X 1, X 0, -X 3, X 2] i :=
  mkDerivation_X _ _ i

private theorem hopf_kineticD_X (i : Fin 4) :
    c1HopfKineticD R (X i) = ![X 2, X 3, 0, 0] i :=
  mkDerivation_X _ _ i

/-- The angular and kinetic parts commute on the entire polynomial algebra,
not merely on the four-dimensional space of linear polynomials. -/
theorem c1_hopf_rotation_kinetic_commute :
    Commute (c1HopfRotationD R : Module.End R (MvPolynomial (Fin 4) R))
      (c1HopfKineticD R : Module.End R (MvPolynomial (Fin 4) R)) := by
  let P := MvPolynomial (Fin 4) R
  let J : Module.End R P := c1HopfRotationD R
  let N : Module.End R P := c1HopfKineticD R
  let K : Derivation R P P := Derivation.mk' (J*N-N*J) (by
    intro a b
    change c1HopfRotationD R (c1HopfKineticD R (a*b)) -
      c1HopfKineticD R (c1HopfRotationD R (a*b)) =
      a * (c1HopfRotationD R (c1HopfKineticD R b) - c1HopfKineticD R (c1HopfRotationD R b)) +
      b * (c1HopfRotationD R (c1HopfKineticD R a) - c1HopfKineticD R (c1HopfRotationD R a))
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    ring)
  have hK : K = 0 := by
    apply derivation_ext
    intro i
    change c1HopfRotationD R (c1HopfKineticD R (X i)) -
      c1HopfKineticD R (c1HopfRotationD R (X i)) = 0
    fin_cases i <;> simp [hopf_rotationD_X,hopf_kineticD_X]
  have h : J*N-N*J = 0 := congrArg (fun D : Derivation R P P => (D : Module.End R P)) hK
  exact sub_eq_zero.mp h

/-- A derivation whose generator images are linear preserves each
positive-degree homogeneous submodule. -/
theorem c1_hopf_linear_derivation_homogeneous (f : Fin 4 → MvPolynomial (Fin 4) R)
    (hf : ∀ i, (f i).IsHomogeneous 1) {n : ℕ} (hn : 0 < n)
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous n) :
    (mkDerivation R f P).IsHomogeneous n := by
  classical
  let D : Derivation R (MvPolynomial (Fin 4) R) _ := ∑ i, f i • pderiv i
  have hD : mkDerivation R f = D := by
    apply derivation_ext
    intro i
    rw [mkDerivation_X]
    change f i = (D : Module.End R _) (X i)
    simp only [D, Derivation.coe_sum_linearMap, LinearMap.sum_apply,Derivation.coe_smul_linearMap,
      LinearMap.smul_apply,Derivation.coeFn_coe,smul_eq_mul]
    symm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj),mul_zero]
  rw [hD]
  change ((D : Module.End R _) P).IsHomogeneous n
  simp only [D,Derivation.coe_sum_linearMap,LinearMap.sum_apply,Derivation.coe_smul_linearMap,
    LinearMap.smul_apply,Derivation.coeFn_coe,smul_eq_mul]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hn' : 1+(n-1) = n := by omega
  simpa only [hn'] using (hf i).mul (hP.pderiv (i := i))

end

section
variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- If the derivative of one factor is constant along the derivation,
the iterated Leibniz formula has only two surviving terms. -/
theorem c1_hopf_iterate_mul_squarezero (D : Derivation R A A)
    (a b : A) (ha : D (D a) = 0) (n : ℕ) :
    ((D : Module.End R A)^(n+1)) (a*b) =
      a*((D : Module.End R A)^(n+1)) b + ((n+1:ℕ):A)*D a*((D : Module.End R A)^n) b := by
  let L : Module.End R A := D
  have hs (k : ℕ) (x : A) : (L^(k+1)) x = D ((L^k) x) := by
    rw [pow_succ']
    rfl
  change (L^(n+1)) (a*b) = a*(L^(n+1)) b + ((n+1:ℕ):A)*D a*(L^n) b
  induction n with
  | zero =>
    rw [hs,hs]
    simp [Derivation.leibniz,smul_eq_mul,mul_comm]
  | succ n ih =>
    rw [hs (n+1) (a*b),ih]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,ha,Derivation.map_natCast,Derivation.map_one_eq_zero,
      mul_zero,add_zero,Nat.cast_succ]
    rw [hs (n+1) b,hs n b]
    ring

/-- A product of k generators killed by the square of a derivation
is killed by its (k+1)-st power. -/
theorem c1_hopf_iterate_list_squarezero (D : Derivation R A A) (l : List A)
    (h : ∀ a ∈ l, D (D a) = 0) :
    ((D : Module.End R A)^(l.length+1)) l.prod = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    let L : Module.End R A := D
    have hsucc : (L^(l.length+2)) l.prod = 0 := by
      calc
        _ = D ((L^(l.length+1)) l.prod) := by
          rw [show l.length+2 = (l.length+1)+1 by rfl,pow_succ']; rfl
        _ = 0 := by rw [hl,map_zero]
    change ((D : Module.End R A)^(l.length+1+1)) l.prod = 0 at hsucc
    simp only [List.length_cons,List.prod_cons,c1_hopf_iterate_mul_squarezero D a l.prod ha,
      hl,hsucc,mul_zero,add_zero]


end

noncomputable section

/-- Diagonal coordinates for the angular action on the complexified section. -/
def c1HopfComplexCoordinates : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 + C Complex.I * X 1, X 2 + C Complex.I * X 3,
    X 0 - C Complex.I * X 1, X 2 - C Complex.I * X 3]

def c1HopfComplexWeight (i : Fin 4) : ℂ := if i.val < 2 then Complex.I else -Complex.I

/-- Each member of the complex coordinate basis is a true eigenpolynomial
of the rotation derivation, with one of the two weights ±i. -/
theorem c1_hopf_complex_coordinate_eigen (i : Fin 4) :
    c1HopfRotationD ℂ (c1HopfComplexCoordinates i) =
      C (c1HopfComplexWeight i) * c1HopfComplexCoordinates i := by
  have hI : C Complex.I * C Complex.I = (-1 : MvPolynomial (Fin 4) ℂ) := by
    rw [←map_mul,Complex.I_mul_I,map_neg,map_one]
  fin_cases i <;>
    norm_num [c1HopfComplexCoordinates,c1HopfComplexWeight,Derivation.map_add,
      Derivation.map_sub,derivation_C_mul,Algebra.smul_def,hopf_rotationD_X,
      mul_add,mul_sub,←mul_assoc,hI] <;> ring

private theorem hopf_eigen_pow (P : MvPolynomial (Fin 4) ℂ) (μ : ℂ)
    (hP : c1HopfRotationD ℂ P = C μ * P) (n : ℕ) :
    c1HopfRotationD ℂ (P^n) = C ((n:ℂ)*μ) * P^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,hP,ih, Nat.cast_succ,add_mul,map_add]
    simp only [smul_eq_mul,one_mul]
    ring

private theorem hopf_eigen_product {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin 4) ℂ) (μ : ι → ℂ)
    (h : ∀ i ∈ s, c1HopfRotationD ℂ (P i) = C (μ i) * P i) :
    c1HopfRotationD ℂ (∏ i ∈ s, P i) = C (∑ i ∈ s, μ i) * ∏ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Derivation.leibniz,
      h i (Finset.mem_insert_self i s),ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),map_add]
    simp only [smul_eq_mul]
    ring

/-- A monomial in the complex angular coordinates has the sum of the
individual signed weights, counted with its exact exponents. -/
theorem c1_hopf_rotation_monomial_eigen (e : Fin 4 → ℕ) :
    c1HopfRotationD ℂ (∏ i, (c1HopfComplexCoordinates i)^(e i)) =
      C (∑ i, (e i:ℂ)*c1HopfComplexWeight i) * ∏ i, (c1HopfComplexCoordinates i)^(e i) :=
  hopf_eigen_product _ _ _ (fun i _ =>
    hopf_eigen_pow _ _ (c1_hopf_complex_coordinate_eigen i) (e i))

/-- Explicit inverse linear change from the four signed angular coordinates
to the original real-coordinate generators after complexification. -/
def c1HopfInverseComplexCoordinates : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![C ((2:ℂ)⁻¹) * (X 0 + X 2), C (-Complex.I/2) * (X 0 - X 2),
    C ((2:ℂ)⁻¹) * (X 1 + X 3), C (-Complex.I/2) * (X 1 - X 3)]

theorem c1_hopf_angular_substitution_left_inverse (P : MvPolynomial (Fin 4) ℂ) :
    aeval c1HopfComplexCoordinates (aeval c1HopfInverseComplexCoordinates P) = P := by
  have h : (aeval c1HopfComplexCoordinates).comp (aeval c1HopfInverseComplexCoordinates) =
      AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hHalf : C ((2:ℂ)⁻¹) * (2 : MvPolynomial (Fin 4) ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin 4) ℂ) = C (2:ℂ) by rw [map_ofNat],←map_mul]
      norm_num
    have hI : C (-Complex.I/2) * C Complex.I * (2 : MvPolynomial (Fin 4) ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin 4) ℂ) = C (2:ℂ) by rw [map_ofNat],←map_mul,←map_mul]
      rw [show (-Complex.I/2)*Complex.I*2 = (1:ℂ) by
        calc
          _ = -(Complex.I*Complex.I) := by ring
          _ = _ := by rw [Complex.I_mul_I,neg_neg]]
      exact map_one C
    simp only [AlgHom.comp_apply,AlgHom.id_apply,aeval_X]
    fin_cases i <;> simp [c1HopfInverseComplexCoordinates,c1HopfComplexCoordinates]
    · linear_combination (X (0:Fin 4)) * hHalf
    · linear_combination (X (1:Fin 4)) * hI
    · linear_combination (X (2:Fin 4)) * hHalf
    · linear_combination (X (3:Fin 4)) * hI
  exact DFunLike.congr_fun h P

def c1HopfComplexAngularAnnihilator : Module.End ℂ (MvPolynomial (Fin 4) ℂ) :=
  let D : Module.End ℂ (MvPolynomial (Fin 4) ℂ) := c1HopfRotationD ℂ
  D*(D^2+4)*(D^2+16)

private theorem hopf_eigen_annihilated (P : MvPolynomial (Fin 4) ℂ) (μ : ℂ)
    (hP : c1HopfRotationD ℂ P = C μ * P) (hμ : μ*(μ^2+4)*(μ^2+16)=0) :
    c1HopfComplexAngularAnnihilator P = 0 := by
  let D : Module.End ℂ (MvPolynomial (Fin 4) ℂ) := c1HopfRotationD ℂ
  have step (F : Module.End ℂ (MvPolynomial (Fin 4) ℂ)) (u : MvPolynomial (Fin 4) ℂ) :
      (D*F) u = c1HopfRotationD ℂ (F u) := rfl
  have hD (a : ℂ) : D (C a*P) = C (a*μ)*P := by
    change c1HopfRotationD ℂ (C a*P) = _
    simp only [Derivation.leibniz,derivation_C,smul_eq_mul,mul_zero,add_zero,hP]
    rw [←mul_assoc,←map_mul]
  have hE (a : ℂ) : (D^2) (C a*P) = C (a*μ^2)*P := by
    rw [pow_two,step,hD]
    change D (C (a*μ) * P) = _
    rw [hD,show a*μ*μ=a*μ^2 by ring]
  have hF (n : ℕ) (a : ℂ) : (D^2+(n:Module.End ℂ (MvPolynomial (Fin 4) ℂ))) (C a*P) =
      C ((μ^2+n)*a)*P := by
    rw [LinearMap.add_apply,hE]
    simp only [natCast_apply_eq_smul,←Nat.cast_smul_eq_nsmul (MvPolynomial (Fin 4) ℂ)]
    simp only [smul_eq_mul,←map_natCast C n,←mul_assoc,←map_mul,←add_mul,←map_add]
    congr 2
    ring
  change ((D*(D^2+4)*(D^2+16)) : Module.End ℂ (MvPolynomial (Fin 4) ℂ)) P = 0
  rw [show P = C (1:ℂ)*P by simp] -- specialize coefficients, not the hypotheses
  change D ((D^2+((4:ℕ):Module.End ℂ (MvPolynomial (Fin 4) ℂ)))
    ((D^2+((16:ℕ):Module.End ℂ (MvPolynomial (Fin 4) ℂ))) (C 1*P))) = 0
  rw [hF,hF,hD]
  have h0 : (μ^2+(4:ℕ)) * ((μ^2+(16:ℕ))*1)*μ = 0 := by linear_combination hμ
  rw [h0,map_zero,zero_mul]

/-- All complex quartic monomials are annihilated by the degree-five
spectral polynomial of the angular derivative. -/
theorem c1_hopf_quartic_angular_word (e : Fin 4 → ℕ) (he : ∑ i, e i = 4) :
    c1HopfComplexAngularAnnihilator (∏ i, (c1HopfComplexCoordinates i)^(e i)) = 0 := by
  refine hopf_eigen_annihilated _ _ (c1_hopf_rotation_monomial_eigen e) ?_
  let z : ℤ := (e 0:ℤ)+e 1-e 2-e 3
  have hsum : (∑ i, (e i:ℂ)*c1HopfComplexWeight i) = (z:ℂ)*Complex.I := by
    simp [Fin.sum_univ_four, c1HopfComplexWeight,z]
    ring
  have hz : z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 4 := by
    simp only [Fin.sum_univ_four] at he
    dsimp [z]
    omega
  rw [hsum,show ((z:ℂ)*Complex.I)^2 = -(z:ℂ)^2 by rw [mul_pow,Complex.I_sq]; ring]
  rcases hz with h|h|h|h|h <;> rw [h] <;> norm_num

/-- The full homogeneous quartic component has no angular weights except
zero, ±2 and ±4. This is an identity of the actual rotation operator. -/
theorem c1_hopf_quartic_angular_annihilator {P : MvPolynomial (Fin 4) ℂ}
    (hP : P.IsHomogeneous 4) : c1HopfComplexAngularAnnihilator P = 0 := by
  let S := aeval c1HopfInverseComplexCoordinates P
  have hlin (i : Fin 4) : (c1HopfInverseComplexCoordinates i).IsHomogeneous 1 := by
    have hx (j : Fin 4) : (X (R := ℂ) j).IsHomogeneous 1 := isHomogeneous_X ℂ j
    have ha (a : ℂ) (Q : MvPolynomial (Fin 4) ℂ) (h : Q.IsHomogeneous 1) :
        (C a * Q).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (σ := Fin 4) a).mul h
    fin_cases i
    · exact ha _ _ ((hx 0).add (hx 2))
    · exact ha _ _ ((hx 0).sub (hx 2))
    · exact ha _ _ ((hx 1).add (hx 3))
    · exact ha _ _ ((hx 1).sub (hx 3))
  have hS : S.IsHomogeneous 4 := by
    simpa [S] using hP.aeval c1HopfInverseComplexCoordinates hlin
  calc
    c1HopfComplexAngularAnnihilator P =
        c1HopfComplexAngularAnnihilator ((aeval c1HopfComplexCoordinates) S) :=
      congrArg c1HopfComplexAngularAnnihilator (c1_hopf_angular_substitution_left_inverse P).symm
    _ = ∑ v ∈ S.support, c1HopfComplexAngularAnnihilator
          (aeval c1HopfComplexCoordinates (monomial v (S.coeff v))) := by
      conv_lhs => rw [S.as_sum]
      simp only [map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hdegree := hS.degree_eq_sum_deg_support hv
      change 4 = Finsupp.sum v (fun _ n => n) at hdegree
      rw [Finsupp.sum_fintype _ _ (by simp)] at hdegree
      rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
      rw [←Algebra.smul_def,map_smul,c1_hopf_quartic_angular_word _ hdegree.symm,smul_zero]

/-- The kinetic part lowers position degree by one and is nilpotent of
order at most five on the full space of homogeneous quartics. -/
theorem c1_hopf_quartic_kinetic_nilpotent {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous 4) :
    ((c1HopfKineticD R : Module.End R (MvPolynomial (Fin 4) R))^5) P = 0 := by
  let D := c1HopfKineticD R
  let L : Module.End R (MvPolynomial (Fin 4) R) := D
  have hx (i : Fin 4) : D (D (X i)) = 0 := by
    change c1HopfKineticD R (c1HopfKineticD R (X i)) = 0
    fin_cases i <;> simp [hopf_kineticD_X]
  change (L^5) P = 0
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have hd := hP.degree_eq_sum_deg_support hv
  change 4 = Finsupp.sum v (fun _ n => n) at hd
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at hd
  let l : List (MvPolynomial (Fin 4) R) :=
      List.replicate (v 0) (X 0) ++ List.replicate (v 1) (X 1) ++
      List.replicate (v 2) (X 2) ++ List.replicate (v 3) (X 3)
  have hlen : l.length = 4 := by simp [l]; omega
  have hl : ∀ a ∈ l, D (D a) = 0 := by
    intro a ha
    have ha' : a = X 0 ∨ a = X 1 ∨ a = X 2 ∨ a = X 3 := by
      simp only [l,List.mem_append,List.mem_replicate] at ha
      tauto
    rcases ha' with h|h|h|h <;> rw [h] <;> exact hx _
  have hz := c1_hopf_iterate_list_squarezero D l hl
  change (L^(l.length+1)) l.prod = 0 at hz
  rw [hlen] at hz
  have hlprod : l.prod = v.prod (fun i k => (X i : MvPolynomial (Fin 4) R)^k) := by
    rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
    simp [l,mul_assoc]
  have hmon : monomial v (P.coeff v) = P.coeff v • l.prod := by
    rw [hlprod, monomial_eq, Algebra.smul_def, algebraMap_eq]
  rw [hmon,map_smul,hz,smul_zero]

/-- Coefficient extension to the complex numbers intertwines the true
real rotation derivation with its complexification. -/
theorem c1_hopf_rotation_map_complex (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.map Complex.ofRealHom (c1HopfRotationD ℝ P) =
      c1HopfRotationD ℂ (MvPolynomial.map Complex.ofRealHom P) := by
  have hx (i : Fin 4) :
      MvPolynomial.map Complex.ofRealHom (c1HopfRotationD ℝ (X i)) =
        c1HopfRotationD ℂ (X i) := by
    fin_cases i <;> simp [hopf_rotationD_X]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add,map_X,hx,ha]

/-- The degree-five angular annihilator is valid over the real
homogeneous quartics, not only after complexification. -/
theorem c1_hopf_real_quartic_angular_annihilator {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous 4) :
    let D : Module.End ℝ (MvPolynomial (Fin 4) ℝ) := c1HopfRotationD ℝ
    ((D*(D^2+4)*(D^2+16)):Module.End ℝ (MvPolynomial (Fin 4) ℝ)) P = 0 := by
  let DR : Module.End ℝ (MvPolynomial (Fin 4) ℝ) := c1HopfRotationD ℝ
  let DC : Module.End ℂ (MvPolynomial (Fin 4) ℂ) := c1HopfRotationD ℂ
  let F := MvPolynomial.map (σ := Fin 4) Complex.ofRealHom
  have hF (n : ℕ) (Q : MvPolynomial (Fin 4) ℝ) : F ((DR^n) Q) = (DC^n) (F Q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change F (c1HopfRotationD ℝ ((DR^n) Q)) = c1HopfRotationD ℂ ((DC^n) (F Q))
      rw [c1_hopf_rotation_map_complex,ih]
  have hc := c1_hopf_quartic_angular_annihilator (hP.map Complex.ofRealHom)
  change ((DC*(DC^2+4)*(DC^2+16)):Module.End ℂ (MvPolynomial (Fin 4) ℂ)) (F P) = 0 at hc
  change ((DR*(DR^2+4)*(DR^2+16)):Module.End ℝ (MvPolynomial (Fin 4) ℝ)) P = 0
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [show DR*(DR^2+4)*(DR^2+16) = DR^5 + 20*DR^3 + 64*DR by noncomm_ring]
  rw [show DC*(DC^2+4)*(DC^2+16) = DC^5 + 20*DC^3 + 64*DC by noncomm_ring] at hc
  simp only [LinearMap.add_apply,mul_apply_eq_comp,OfNat.ofNat,
    natCast_apply_eq_smul] at hc ⊢
  have h₁ : F (DR P) = DC (F P) := by simpa only [pow_one] using hF 1 P
  simp only [map_add,map_nsmul]
  change F ((DR^5) P) + 20 • F ((DR^3) P) + 64 • F (DR P) = F 0
  rw [hF,hF,h₁,map_zero]
  exact hc

end

end KiteDynamics

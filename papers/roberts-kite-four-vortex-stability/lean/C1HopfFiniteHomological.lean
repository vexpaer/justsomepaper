module

public import C1HopfQuarticDerivation
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.Lemmas

@[expose] public section

namespace KiteDynamics

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- Angular mean polynomial for weights bounded in magnitude by the degree.
Extra factors for weights of the other parity do not change the projection. -/
def c1HopfMeanPoly (R : Type*) [Field R] : ℕ → Polynomial R
  | 0 => 1
  | n+1 => (1 + Polynomial.C (((n+1 : ℕ) : R)^2)⁻¹ * Polynomial.X^2) * c1HopfMeanPoly R n

/-- A polynomial angular inverse, prior to the nilpotent shear correction. -/
def c1HopfInvPoly (R : Type*) [Field R] : ℕ → Polynomial R
  | 0 => 0
  | n+1 => c1HopfInvPoly R n -
      Polynomial.C (((n+1 : ℕ) : R)^2)⁻¹ * Polynomial.X * c1HopfMeanPoly R n

theorem c1_hopf_inverse_poly_identity (R : Type*) [Field R] (m : ℕ) :
    Polynomial.X * c1HopfInvPoly R m = 1 - c1HopfMeanPoly R m := by
  induction m with
  | zero => simp [c1HopfMeanPoly,c1HopfInvPoly]
  | succ m ih =>
    rw [c1HopfInvPoly,c1HopfMeanPoly,mul_sub,ih]
    ring

private theorem c1_hopf_evalMeanRec {R A : Type*} [Field R] [Ring A] [Algebra R A]
    (D : A) (m : ℕ) :
    Polynomial.aeval D (c1HopfMeanPoly R (m+1)) =
      (1 + (((m+1 : ℕ) : R)^2)⁻¹ • D^2) * Polynomial.aeval D (c1HopfMeanPoly R m) := by
  simp only [c1HopfMeanPoly,map_mul,map_pow,map_add,map_one,Polynomial.aeval_C,
    Polynomial.aeval_X,Algebra.smul_def]

private theorem c1_hopf_aeval_commutes {R A : Type*} [Field R] [Ring A] [Algebra R A]
    {D N : A} (h : Commute D N) (p : Polynomial R) : Commute (Polynomial.aeval D p) N := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add_left hg
  | monomial k r =>
    rw [Polynomial.aeval_monomial]
    exact (show Commute (algebraMap R A r) N from Algebra.commutes r N).mul_left (h.pow_left k)

/-- A commuting angular inverse can be corrected by a finite geometric
sum for arbitrary nilpotence order. Here nilpotence and the projection
equation are needed only on the given state, not on a larger space. -/
theorem c1_hopf_finite_shear_inverse {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (D N B P : Module.End F V) (k : ℕ) (x : V)
    (hDB : D*B = 1-P) (hBN : Commute B N) (hPB : Commute P B) (hPN : Commute P N)
    (hpx : P (P x) = P x) (hn : (N^k) x = 0) (hnp : (N^k) (P x) = 0) :
    let G := ∑ r ∈ Finset.range k, (-(B*N))^r
    (D+N) ((B*G) ((1-P) x)) = (1-P) x := by
  let X := -(B*N)
  let G := ∑ r ∈ Finset.range k, X^r
  let y := (1-P) x
  change (D+N) ((B*G) y) = y
  have hPy : P y = 0 := by
    change P (x-P x) = 0
    rw [map_sub,hpx,sub_self]
  have hNy : (N^k) y = 0 := by
    change (N^k) (x-P x) = 0
    rw [map_sub,hn,hnp,sub_zero]
  have hPG : Commute P G :=
    Commute.sum_right _ _ _ fun r _ => ((hPB.mul_right hPN).neg_right).pow_right r
  have hGX : (1+B*N)*G = 1-X^k := by
    unfold G
    rw [show (1+B*N) = 1-X by simp [X]]
    exact mul_neg_geom_sum X k
  have hXX : (X^k) y = 0 := by
    unfold X
    rw [neg_pow,hBN.mul_pow]
    change ((-1 : Module.End F V)^k) ((B^k) ((N^k) y)) = 0
    rw [hNy,map_zero,map_zero]
  have hL : (D+N)*B = (1+B*N)-P := by rw [add_mul,hDB,←hBN.eq]; abel
  change (((D+N)*B)*G) y = y
  rw [hL,sub_mul,hGX,hPG.eq]
  change (y-(X^k) y) - G (P y) = y
  simp [hXX,hPy]

/-- The actual kinetic derivation is nilpotent on every homogeneous degree:
the m+1 iterate kills all m-fold products of generators. -/
theorem c1_hopf_homogeneous_kinetic_nilpotent {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous m) :
    ((c1HopfKineticD R : Module.End R (MvPolynomial (Fin 4) R))^(m+1)) P = 0 := by
  let D := c1HopfKineticD R
  let L : Module.End R (MvPolynomial (Fin 4) R) := D
  have hX (i : Fin 4) : D (D (X i)) = 0 := by
    have hg (j : Fin 4) : c1HopfKineticD R (X j) = ![X 2, X 3, 0, 0] j :=
      mkDerivation_X _ _ j
    change c1HopfKineticD R (c1HopfKineticD R (X i)) = 0
    fin_cases i <;> simp [hg]
  change (L^(m+1)) P = 0
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have hd := hP.degree_eq_sum_deg_support hv
  change m = Finsupp.sum v (fun _ n => n) at hd
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at hd
  let l : List (MvPolynomial (Fin 4) R) :=
    List.replicate (v 0) (X 0) ++ List.replicate (v 1) (X 1) ++
    List.replicate (v 2) (X 2) ++ List.replicate (v 3) (X 3)
  have hlm : l.length = m := by simp [l]; omega
  have hl : ∀ a ∈ l, D (D a) = 0 := by
    intro a ha
    have h : a = X 0 ∨ a = X 1 ∨ a = X 2 ∨ a = X 3 := by
      simp only [l,List.mem_append,List.mem_replicate] at ha
      tauto
    rcases h with h|h|h|h <;> rw [h] <;> exact hX _
  have hz := c1_hopf_iterate_list_squarezero D l hl
  change (L^(l.length+1)) l.prod = 0 at hz
  rw [hlm] at hz
  have hlprod : l.prod = v.prod (fun i k => (X i : MvPolynomial (Fin 4) R)^k) := by
    rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
    simp [l,mul_assoc]
  have hmon : monomial v (P.coeff v) = P.coeff v • l.prod := by
    rw [hlprod,monomial_eq,Algebra.smul_def,algebraMap_eq]
  rw [hmon,map_smul,hz,smul_zero]


local notation "CP" => MvPolynomial (Fin 4) ℂ
local notation "RP" => MvPolynomial (Fin 4) ℝ

private theorem c1_hopf_poly_on_eigen (p : Polynomial ℝ)
    (D : Module.End ℂ CP) (x : CP) (μ : ℂ) (h : D x = μ • x) :
    Polynomial.aeval D p x = Polynomial.aeval μ p • x := by
  have hp (k : ℕ) : (D^k) x = μ^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp,ih,map_smul,h,pow_succ, mul_smul]
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,LinearMap.add_apply,hf,hg,add_smul]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply,hp]
    exact (smul_assoc r (μ^k) x).symm.trans
      (congrArg (fun a : ℂ => a • x) (Algebra.smul_def r (μ^k)))

/-- The mean vanishes at every nonzero integral angular weight within
the chosen degree bound. Both signs are covered by the same real factor. -/
theorem c1_hopf_mean_zeros (m : ℕ) (z : ℤ) (hz : z ≠ 0) (hb : z.natAbs ≤ m) :
    Polynomial.aeval ((z:ℂ)*Complex.I) (c1HopfMeanPoly ℝ m) = 0 := by
  induction m with
  | zero => have := Int.natAbs_pos.mpr hz; omega
  | succ m ih =>
    rw [c1_hopf_evalMeanRec]
    by_cases h : z.natAbs ≤ m
    · rw [ih h,mul_zero]
    · have he : z.natAbs = m+1 := by omega
      have hs : (z:ℂ)^2 = ((m+1:ℕ):ℂ)^2 := by
        exact_mod_cast (Int.natAbs_eq_iff_sq_eq.mp
          (show z.natAbs = ((m+1:ℕ):ℤ).natAbs from he))
      have hμ : ((z:ℂ)*Complex.I)^2 = -(((m+1:ℕ):ℂ)^2) := by
        rw [mul_pow,Complex.I_sq,hs,mul_neg_one]
      rw [hμ, Algebra.smul_def, map_inv₀, map_pow, map_natCast]
      have hn : ((m+1:ℕ):ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.succ_ne_zero m))
      simp only [mul_neg, inv_mul_cancel₀ hn, add_neg_cancel, zero_mul]

private theorem c1_hopf_meanPreservesDzero {R : Type*} [Field R]
    {V : Type*} [AddCommGroup V] [Module R V]
    (D : Module.End R V) (m : ℕ) (x : V) (h : D x = 0) :
    Polynomial.aeval D (c1HopfMeanPoly R m) x = x := by
  induction m with
  | zero => simp [c1HopfMeanPoly]
  | succ m ih =>
    rw [c1_hopf_evalMeanRec, mul_apply_eq_comp,ih,
      LinearMap.add_apply, LinearMap.smul_apply, pow_two D, mul_apply_eq_comp,h,map_zero,smul_zero]
    simp

private theorem c1_hopf_mean_poly_intertwines (p : Polynomial ℝ) (x : RP) :
    MvPolynomial.map Complex.ofRealHom
      (Polynomial.aeval (c1HopfRotationD ℝ : Module.End ℝ RP) p x) =
    Polynomial.aeval (c1HopfRotationD ℂ : Module.End ℂ CP) p
      (MvPolynomial.map Complex.ofRealHom x) := by
  let D : Module.End ℝ RP := c1HopfRotationD ℝ
  let E : Module.End ℂ CP := c1HopfRotationD ℂ
  let F := MvPolynomial.map (σ := Fin 4) Complex.ofRealHom
  have hPow (n : ℕ) : F ((D^n) x) = (E^n) (F x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      change F (c1HopfRotationD ℝ ((D^n) x)) = c1HopfRotationD ℂ ((E^n) (F x))
      rw [c1_hopf_rotation_map_complex,ih]
  change F (Polynomial.aeval D p x) = Polynomial.aeval E p (F x)
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,LinearMap.add_apply,hf,hg]
  | monomial n r =>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,
      mul_apply_eq_comp,mul_apply_eq_comp,
      Module.algebraMap_end_apply,Module.algebraMap_end_apply,← hPow]
    rw [← IsScalarTower.algebraMap_smul ℂ r (F ((D^n) x))]
    simp [F, Algebra.smul_def, algebraMap_eq]

/-- The spectral polynomial has exactly the needed action on the actual
homogeneous polynomial space. For odd degree the mean itself is zero. -/
theorem c1_hopf_complex_mean_on_homogeneous {m : ℕ} {x : CP}
    (hx : x.IsHomogeneous m) :
    let D : Module.End ℂ CP := c1HopfRotationD ℂ
    let M := Polynomial.aeval D (c1HopfMeanPoly ℝ m)
    D (M x) = 0 ∧ (m % 2 = 1 → M x = 0) := by
  let D : Module.End ℂ CP := c1HopfRotationD ℂ
  let M := Polynomial.aeval D (c1HopfMeanPoly ℝ m)
  let S := aeval c1HopfInverseComplexCoordinates x
  have hlin (i : Fin 4) : (c1HopfInverseComplexCoordinates i).IsHomogeneous 1 := by
    have hX (i : Fin 4) := isHomogeneous_X ℂ i
    have ha (a : ℂ) (Q : CP) (h : Q.IsHomogeneous 1) : (C a*Q).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (σ := Fin 4) a).mul h
    fin_cases i
    · exact ha _ _ ((hX 0).add (hX 2))
    · exact ha _ _ ((hX 0).sub (hX 2))
    · exact ha _ _ ((hX 1).add (hX 3))
    · exact ha _ _ ((hX 1).sub (hX 3))
  have hS : S.IsHomogeneous m := by simpa [S] using hx.aeval c1HopfInverseComplexCoordinates hlin
  have basisN (v : Fin 4 →₀ ℕ) (hv : v ∈ S.support) :
      let w := ∏ i, (c1HopfComplexCoordinates i)^(v i)
      D (M w) = 0 ∧ (m % 2 = 1 → M w = 0) := by
    let w := ∏ i, (c1HopfComplexCoordinates i)^(v i)
    let z : ℤ := (v 0:ℤ)+v 1-v 2-v 3
    have hdegree := hS.degree_eq_sum_deg_support hv
    change m = Finsupp.sum v (fun _ n => n) at hdegree
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at hdegree
    have hsum : (∑ i, (v i:ℂ)*c1HopfComplexWeight i) = (z:ℂ)*Complex.I := by
      simp [Fin.sum_univ_four,c1HopfComplexWeight,z]
      ring
    have hE : D w = ((z:ℂ)*Complex.I) • w := by
      rw [Algebra.smul_def,algebraMap_eq,← hsum]
      exact c1_hopf_rotation_monomial_eigen v
    have he := c1_hopf_poly_on_eigen (c1HopfMeanPoly ℝ m) D w ((z:ℂ)*Complex.I) hE
    change M w = _ at he
    by_cases hz : z = 0
    · have hd : D w = 0 := by rw [hE,hz]; simp
      refine ⟨?_,?_⟩
      · rw [he,map_smul,hd,smul_zero]
      · intro ho
        dsimp [z] at hz
        omega
    · have hb : z.natAbs ≤ m := by
        dsimp [z]
        omega
      rw [c1_hopf_mean_zeros m z hz hb,zero_smul] at he
      exact ⟨by rw [he,map_zero],fun _ => he⟩
  change D (M x) = 0 ∧ (m % 2 = 1 → M x = 0)
  have hrewrite : M x = ∑ v ∈ S.support,
      S.coeff v • M (∏ i, (c1HopfComplexCoordinates i)^(v i)) := by
    rw [← c1_hopf_angular_substitution_left_inverse x]
    change M (aeval c1HopfComplexCoordinates S) = _
    conv_lhs => rw [S.as_sum]
    simp only [map_sum,aeval_monomial,← Algebra.smul_def,map_smul]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finsupp.prod_fintype _ _ (by simp)]
  rw [hrewrite]
  constructor
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    rw [map_smul,(basisN v hv).1,smul_zero]
  · intro hm
    apply Finset.sum_eq_zero
    intro v hv
    rw [(basisN v hv).2 hm,smul_zero]

/-- The actual real mean has invariant range and vanishes on every odd
homogeneous component. No spectral hypothesis is assumed. -/
theorem c1_hopf_real_mean_on_homogeneous {m : ℕ} {x : RP} (hx : x.IsHomogeneous m) :
    let D : Module.End ℝ RP := c1HopfRotationD ℝ
    let M := Polynomial.aeval D (c1HopfMeanPoly ℝ m)
    D (M x) = 0 ∧ (m % 2 = 1 → M x = 0) := by
  let F := MvPolynomial.map (σ := Fin 4) Complex.ofRealHom
  have hFi : Function.Injective F := MvPolynomial.map_injective _ Complex.ofReal_injective
  have h := c1_hopf_complex_mean_on_homogeneous (hx.map Complex.ofRealHom)
  dsimp only at h
  constructor
  · apply hFi
    change F (c1HopfRotationD ℝ _) = F 0
    rw [c1_hopf_rotation_map_complex,c1_hopf_mean_poly_intertwines,map_zero]
    exact h.1
  · intro hm
    apply hFi
    change F (Polynomial.aeval (c1HopfRotationD ℝ : Module.End ℝ RP)
      (c1HopfMeanPoly ℝ m) x) = F 0
    rw [c1_hopf_mean_poly_intertwines,map_zero]
    exact h.2 hm


private theorem c1_hopf_real_poly_homogeneous (f : Polynomial ℝ)
    (D : Module.End ℝ RP) {m : ℕ} (hD : ∀ x : RP, x.IsHomogeneous m → (D x).IsHomogeneous m)
    {x : RP} (hx : x.IsHomogeneous m) : (Polynomial.aeval D f x).IsHomogeneous m := by
  let V := homogeneousSubmodule (Fin 4) ℝ m
  have hp (n : ℕ) : ((D^n) x).IsHomogeneous m := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hD _ ih
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,LinearMap.add_apply]; exact hp.add hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial,mul_apply_eq_comp,Module.algebraMap_end_apply]
    exact V.smul_mem r (hp n)

private theorem c1_hopf_real_rotation_degree (m : ℕ) (hm : 0 < m) (x : RP)
    (hx : x.IsHomogeneous m) : (c1HopfRotationD ℝ x).IsHomogeneous m := by
  apply c1_hopf_linear_derivation_homogeneous _ _ _ hm hx
  intro i
  fin_cases i <;> first | exact (isHomogeneous_X ℝ _).neg | exact isHomogeneous_X ℝ _

private theorem c1_hopf_real_kinetic_degree (m : ℕ) (hm : 0 < m) (x : RP)
    (hx : x.IsHomogeneous m) : (c1HopfKineticD ℝ x).IsHomogeneous m := by
  apply c1_hopf_linear_derivation_homogeneous _ _ _ hm hx
  intro i
  fin_cases i <;> first | exact isHomogeneous_X ℝ _ | exact isHomogeneous_zero _ _ _

/-- Solve the actual real rotation-plus-shear homological equation at
any positive homogeneous degree and nonzero rotation frequency. The
solution and the angular invariant keep the input degree. In odd degree
the invariant part vanishes, so the entire component is removable. -/
theorem c1_hopf_real_finite_homological {m : ℕ} (hm : 0 < m) {omega : ℝ} (hω : omega ≠ 0)
    {x : RP} (hx : x.IsHomogeneous m) :
    ∃ invariant generator : RP, invariant.IsHomogeneous m ∧ generator.IsHomogeneous m ∧
      c1HopfRotationD ℝ invariant = 0 ∧
      (omega • (c1HopfRotationD ℝ : Module.End ℝ RP) + c1HopfKineticD ℝ) generator =
        x-invariant ∧
      (m % 2 = 1 → invariant = 0) := by
  let D : Module.End ℝ RP := c1HopfRotationD ℝ
  let N : Module.End ℝ RP := c1HopfKineticD ℝ
  let M : Module.End ℝ RP := Polynomial.aeval D (c1HopfMeanPoly ℝ m)
  let B₀ : Module.End ℝ RP := Polynomial.aeval D (c1HopfInvPoly ℝ m)
  let B : Module.End ℝ RP := omega⁻¹ • B₀
  let G : Module.End ℝ RP := ∑ k ∈ Finset.range (m+1), (-(B*N))^k
  let V := homogeneousSubmodule (Fin 4) ℝ m
  have hD : ∀ v : RP, v.IsHomogeneous m → (D v).IsHomogeneous m :=
    c1_hopf_real_rotation_degree m hm
  have hN : ∀ v : RP, v.IsHomogeneous m → (N v).IsHomogeneous m :=
    c1_hopf_real_kinetic_degree m hm
  have Mh : (M x).IsHomogeneous m := c1_hopf_real_poly_homogeneous _ D hD hx
  have hMean := c1_hopf_real_mean_on_homogeneous hx
  have hzero : D (M x) = 0 := hMean.1
  have hhM : M (M x) = M x := c1_hopf_meanPreservesDzero D m (M x) hzero
  have hDNB : D*B₀ = 1-M := by
    have he := congrArg (Polynomial.aeval D : Polynomial ℝ →ₐ[ℝ] Module.End ℝ RP)
      (c1_hopf_inverse_poly_identity ℝ m)
    simpa only [map_mul,map_sub,map_one,Polynomial.aeval_X,B₀,M] using he
  have hDB : (omega • D)*B = 1-M := by
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hω,one_smul,hDNB]
  have hDN : Commute D N := c1_hopf_rotation_kinetic_commute ℝ
  have hBN : Commute B N := (c1_hopf_aeval_commutes hDN (c1HopfInvPoly ℝ m)).smul_left _
  have hMN : Commute M N := c1_hopf_aeval_commutes hDN _
  have hMD : Commute M D := c1_hopf_aeval_commutes (Commute.refl D) _
  have hMB : Commute M B := (c1_hopf_aeval_commutes hMD.symm (c1HopfInvPoly ℝ m)).symm.smul_right _
  have hBh (v : RP) (hv : v.IsHomogeneous m) : (B v).IsHomogeneous m :=
    V.smul_mem _ (c1_hopf_real_poly_homogeneous (c1HopfInvPoly ℝ m) D hD hv)
  have hnh (v : RP) (hv : v.IsHomogeneous m) : ((-(B*N)) v).IsHomogeneous m :=
    (hBh _ (hN _ hv)).neg
  let y := (1-M) x
  have hy : y.IsHomogeneous m := hx.sub Mh
  have hp (n : ℕ) : (((-(B*N))^n) y).IsHomogeneous m := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hnh _ ih
  have hg : (G y).IsHomogeneous m := by
    unfold G
    rw [LinearMap.sum_apply]
    exact IsHomogeneous.sum _ _ m fun k _ => hp k
  have hsolve := c1_hopf_finite_shear_inverse (omega • D) N B M (m+1) x
    hDB hBN hMB hMN hhM (c1_hopf_homogeneous_kinetic_nilpotent hx)
    (c1_hopf_homogeneous_kinetic_nilpotent Mh)
  exact ⟨M x,B (G y),Mh,hBh _ hg,hzero,hsolve,hMean.2⟩


/-- There is no invariant obstruction at degree five for the actual
rotation-plus-shear operator. This concerns the homogeneous jet, not the
existence or remainder bound of a nonlinear canonical change. -/
theorem c1_hopf_quintic_homological {omega : ℝ} (hω : omega ≠ 0)
    {x : RP} (hx : x.IsHomogeneous 5) :
    ∃ generator : RP, generator.IsHomogeneous 5 ∧
      (omega • (c1HopfRotationD ℝ : Module.End ℝ RP) + c1HopfKineticD ℝ) generator = x := by
  obtain ⟨z,g,_,hg,_,he,hz⟩ := c1_hopf_real_finite_homological (by decide) hω hx
  rw [hz (by decide),sub_zero] at he
  exact ⟨g,hg,he⟩

end
end KiteDynamics

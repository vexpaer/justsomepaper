import QutritParity
import QutritBanach

open scoped BigOperators Matrix InnerProductSpace
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem determinantTri_add1 (n : ℕ) (x x' y z : QWord n → ℂ) :
    determinantTri n (x+x') y z=determinantTri n x y z+determinantTri n x' y z := by
  simp only [determinantTri,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem determinantTri_add2 (n : ℕ) (x y y' z : QWord n → ℂ) :
    determinantTri n x (y+y') z=determinantTri n x y z+determinantTri n x y' z := by
  simp only [determinantTri,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem determinantTri_add3 (n : ℕ) (x y z z' : QWord n → ℂ) :
    determinantTri n x y (z+z')=determinantTri n x y z+determinantTri n x y z' := by
  simp only [determinantTri,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem determinantTri_scale1 (n : ℕ) (x y z : QWord n → ℂ) (r : ℂ) :
    determinantTri n (r • x) y z=r*determinantTri n x y z := by
  have h := determinantTri_scale n x y z r 1 1
  simpa only [Pi.smul_def,smul_eq_mul,one_mul,mul_one] using h

theorem determinantTri_scale2 (n : ℕ) (x y z : QWord n → ℂ) (r : ℂ) :
    determinantTri n x (r • y) z=r*determinantTri n x y z := by
  have h := determinantTri_scale n x y z 1 r 1
  simpa only [Pi.smul_def,smul_eq_mul,one_mul,mul_one] using h

theorem determinantTri_scale3 (n : ℕ) (x y z : QWord n → ℂ) (r : ℂ) :
    determinantTri n x y (r • z)=r*determinantTri n x y z := by
  have h := determinantTri_scale n x y z 1 1 r
  simpa only [Pi.smul_def,smul_eq_mul,one_mul,mul_one] using h

abbrev QHilbert (n : ℕ) := EuclideanSpace ℂ (QWord n)

/-- The concrete grouped determinant form realized as a complex trilinear map
on the finite-dimensional Euclidean Hilbert space. -/
noncomputable def determinantTriLinear (n : ℕ) : ComplexTri (QHilbert n) where
  toFun x := {
    toFun y := {
      toFun z := determinantTri n (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)
      map_add' z w := by
        change determinantTri n (WithLp.ofLp x) (WithLp.ofLp y)
          (WithLp.ofLp z+WithLp.ofLp w)=_
        exact determinantTri_add3 n _ _ _ _
      map_smul' r z := by
        change determinantTri n (WithLp.ofLp x) (WithLp.ofLp y)
          (r • WithLp.ofLp z)=r*determinantTri n _ _ _
        exact determinantTri_scale3 n _ _ _ r }
    map_add' y w := by
      apply LinearMap.ext
      intro z
      change determinantTri n (WithLp.ofLp x) (WithLp.ofLp y+WithLp.ofLp w)
        (WithLp.ofLp z)=_
      exact determinantTri_add2 n _ _ _ _
    map_smul' r y := by
      apply LinearMap.ext
      intro z
      change determinantTri n (WithLp.ofLp x) (r • WithLp.ofLp y)
        (WithLp.ofLp z)=r*determinantTri n _ _ _
      exact determinantTri_scale2 n _ _ _ r }
  map_add' x w := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change determinantTri n (WithLp.ofLp x+WithLp.ofLp w) (WithLp.ofLp y)
      (WithLp.ofLp z)=_
    exact determinantTri_add1 n _ _ _ _
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change determinantTri n (r • WithLp.ofLp x) (WithLp.ofLp y)
      (WithLp.ofLp z)=r*determinantTri n _ _ _
    exact determinantTri_scale1 n _ _ _ r

theorem determinantTriLinear_apply (n : ℕ) (x y z : QHilbert n) :
    determinantTriLinear n x y z =
      determinantTri n (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z) := rfl

theorem determinantTriLinear_continuous (n : ℕ) :
    Continuous (fun p : QHilbert n × QHilbert n × QHilbert n =>
      ‖determinantTriLinear n p.1 p.2.1 p.2.2‖) := by
  have hc (i : QWord n) : Continuous (fun x : QHilbert n => WithLp.ofLp x i) :=
    PiLp.continuous_apply 2 (fun _ : QWord n => ℂ) i
  have hc1 (i : QWord n) : Continuous (fun p : QHilbert n × QHilbert n × QHilbert n =>
      WithLp.ofLp p.1 i) := (hc i).comp continuous_fst
  have hc2 (i : QWord n) : Continuous (fun p : QHilbert n × QHilbert n × QHilbert n =>
      WithLp.ofLp p.2.1 i) := (hc i).comp (continuous_fst.comp continuous_snd)
  have hc3 (i : QWord n) : Continuous (fun p : QHilbert n × QHilbert n × QHilbert n =>
      WithLp.ofLp p.2.2 i) := (hc i).comp (continuous_snd.comp continuous_snd)
  simp only [determinantTriLinear_apply,determinantTri]
  fun_prop

theorem vecSq_ofLp_unit (n : ℕ) (x : QHilbert n) (hx : ‖x‖=1) :
    vecSq (WithLp.ofLp x)=1 := by
  rw [vecSq_l2]
  change ‖x‖^2=1
  simp [hx]

theorem norm_toLp_unit (n : ℕ) (x : QWord n → ℂ) (hx : vecSq x=1) :
    ‖(WithLp.toLp 2 x : QHilbert n)‖=1 := by
  have h := vecSq_l2 x
  rw [hx] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 x : QHilbert n)]

/-- Banach's theorem applied to the actual even-copy determinant tensor. -/
theorem even_norming_diagonal (m : ℕ) :
    ∃ x : QWord (2*m) → ℂ, vecSq x=1 ∧
      tSq (2*m)=‖determinantTri (2*m) x x x‖^2 := by
  let n := 2*m
  let T := determinantTriLinear n
  let M := Real.sqrt (tSq n)
  have hM : M^2=tSq n := Real.sq_sqrt (tSq_nonneg n)
  have hMnon : 0≤M := Real.sqrt_nonneg _
  have h12 : ∀ x y z : QHilbert n, T x y z=T y x z := by
    intro x y z
    exact (determinantTri_even_symmetric m (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).1.symm
  have h23 : ∀ x y z : QHilbert n, T x y z=T x z y := by
    intro x y z
    exact (determinantTri_even_symmetric m (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).2.symm
  have hBound : ∀ x y z : QHilbert n, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → ‖T x y z‖≤M := by
    intro x y z hx hy hz
    have h := (tSq_greatest n).2
      ⟨WithLp.ofLp x,WithLp.ofLp y,WithLp.ofLp z,
        vecSq_ofLp_unit n x hx,vecSq_ofLp_unit n y hy,vecSq_ofLp_unit n z hz,rfl⟩
    change ‖T x y z‖^2≤tSq n at h
    nlinarith [norm_nonneg (T x y z)]
  have hExists : ∃ x y z : QHilbert n, ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧ ‖T x y z‖=M := by
    obtain ⟨x,y,z,hx,hy,hz,ht⟩ := (tSq_greatest n).1
    refine ⟨WithLp.toLp 2 x,WithLp.toLp 2 y,WithLp.toLp 2 z,
      norm_toLp_unit n x hx,norm_toLp_unit n y hy,norm_toLp_unit n z hz,?_⟩
    change ‖determinantTri n x y z‖=M
    nlinarith [norm_nonneg (determinantTri n x y z)]
  obtain ⟨x,hx,hm⟩ := banach_cubic_diagonal T
    (determinantTriLinear_continuous n) h12 h23 M hBound hExists
  refine ⟨WithLp.ofLp x,vecSq_ofLp_unit n x hx,?_⟩
  change tSq n=‖T x x x‖^2
  rw [hm,hM]

theorem odd_even_exact (m : ℕ) :
    tSq (2*m+2)=(4/3)*tSq (2*m+1) := by
  apply odd_even_exact_of_diagonal
  have h := even_norming_diagonal (m+1)
  rw [show 2*(m+1)=2*m+2 by omega] at h
  exact h

end QutritWernerHolevo

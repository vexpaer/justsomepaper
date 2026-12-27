import QutritTensor
import QutritMonogamy

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def qwordOneEquiv : QWord 1 ≃ Fin 3 where
  toFun a := a 0
  invFun i := fun _ => i
  left_inv a := by funext i; fin_cases i; rfl
  right_inv i := rfl

def splitLast (n : ℕ) : QWord (n+1) ≃ QWord n × Fin 3 :=
  (splitWord n 1).trans (Equiv.prodCongr (Equiv.refl _) qwordOneEquiv)

def lastCol (n : ℕ) (x : QWord (n+1) → ℂ) (i : Fin 3) : QWord n → ℂ :=
  fun a => x ((splitLast n).symm (a,i))

theorem sum_splitLast {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : QWord (n+1) → R) :
    (∑ a : QWord (n+1), f a) =
      ∑ a : QWord n, ∑ i : Fin 3, f ((splitLast n).symm (a,i)) := by
  calc
    _ = ∑ p : QWord n × Fin 3, f ((splitLast n).symm p) :=
      Fintype.sum_equiv (splitLast n) f (fun p => f ((splitLast n).symm p))
        (fun a => by simp)
    _ = _ := Fintype.sum_prod_type _

theorem eTensor_splitLast (n : ℕ) (a b c : QWord n) (i j k : Fin 3) :
    eTensor ((splitLast n).symm (a,i)) ((splitLast n).symm (b,j))
      ((splitLast n).symm (c,k)) = eTensor a b c*eps i.val j.val k.val := by
  rw [eTensor_split n 1]
  change eTensor ((splitWord n 1) ((splitWord n 1).symm (a,fun _ => i))).1
      ((splitWord n 1) ((splitWord n 1).symm (b,fun _ => j))).1
      ((splitWord n 1) ((splitWord n 1).symm (c,fun _ => k))).1 *
    eTensor ((splitWord n 1) ((splitWord n 1).symm (a,fun _ => i))).2
      ((splitWord n 1) ((splitWord n 1).symm (b,fun _ => j))).2
      ((splitWord n 1) ((splitWord n 1).symm (c,fun _ => k))).2 = _
  simp [eTensor]

theorem vecSq_lastCol (n : ℕ) (x : QWord (n+1) → ℂ) :
    vecSq x=∑ i : Fin 3, vecSq (lastCol n x i) := by
  unfold vecSq lastCol
  rw [sum_splitLast n,Finset.sum_comm]

theorem sum_reorder_last {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (F : A → B → A → B → A → B → R) :
    (∑ a : A, ∑ i : B, ∑ b : A, ∑ j : B, ∑ c : A, ∑ k : B, F a i b j c k) =
    ∑ i : B, ∑ j : B, ∑ k : B, ∑ a : A, ∑ b : A, ∑ c : A, F a i b j c k := by
  calc
    _ = ∑ i : B, ∑ a : A, ∑ b : A, ∑ j : B, ∑ c : A, ∑ k : B, F a i b j c k := by
      rw [Finset.sum_comm]
    _ = ∑ i : B, ∑ a : A, ∑ j : B, ∑ b : A, ∑ c : A, ∑ k : B, F a i b j c k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i : B, ∑ j : B, ∑ a : A, ∑ b : A, ∑ c : A, ∑ k : B, F a i b j c k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : B, ∑ j : B, ∑ a : A, ∑ b : A, ∑ k : B, ∑ c : A, F a i b j c k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ i : B, ∑ j : B, ∑ a : A, ∑ k : B, ∑ b : A, ∑ c : A, F a i b j c k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]

theorem determinantTri_last (n : ℕ) (x y z : QWord (n+1) → ℂ) :
    determinantTri (n+1) x y z =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps i.val j.val k.val:ℂ)*
        determinantTri n (lastCol n x i) (lastCol n y j) (lastCol n z k) := by
  unfold determinantTri
  simp_rw [sum_splitLast n]
  simp only [eTensor_splitLast,Int.cast_mul,lastCol]
  rw [sum_reorder_last]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem determinantTri_odd_swap12 (m : ℕ) (x y z : QWord (2*m+1) → ℂ) :
    determinantTri (2*m+1) y x z = -determinantTri (2*m+1) x y z := by
  simpa [pow_succ,pow_mul] using determinantTri_swap12 (2*m+1) x y z

theorem determinantTri_odd_swap23 (m : ℕ) (x y z : QWord (2*m+1) → ℂ) :
    determinantTri (2*m+1) x z y = -determinantTri (2*m+1) x y z := by
  simpa [pow_succ,pow_mul] using determinantTri_swap23 (2*m+1) x y z

/-- All six nonzero determinant terms agree because the first tensor
factor is alternating. No Schmidt decomposition is necessary. -/
theorem determinantTri_even_diagonal (m : ℕ) (x : QWord (2*m+2) → ℂ) :
    determinantTri (2*m+2) x x x =
      6*determinantTri (2*m+1) (lastCol (2*m+1) x 0)
        (lastCol (2*m+1) x 1) (lastCol (2*m+1) x 2) := by
  let n := 2*m+1
  change determinantTri (n+1) x x x=_
  rw [determinantTri_last]
  norm_num [Fin.sum_univ_three,eps]
  let a := lastCol n x 0
  let b := lastCol n x 1
  let c := lastCol n x 2
  have h1 := determinantTri_odd_swap23 m a b c
  have h2 := determinantTri_odd_swap12 m a b c
  have h3 := determinantTri_odd_swap12 m a c b
  have h4 := determinantTri_odd_swap23 m b a c
  have h5 := determinantTri_odd_swap12 m b c a
  dsimp [a,b,c,n] at *
  linear_combination -2*h1-3*h2+h3+2*h4-h5

theorem determinantTri_scale (n : ℕ) (x y z : QWord n → ℂ) (r s t : ℂ) :
    determinantTri n (fun i => r*x i) (fun i => s*y i) (fun i => t*z i) =
      (r*s*t)*determinantTri n x y z := by
  unfold determinantTri
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem determinantTri_general_bound (n : ℕ) (x y z : QWord n → ℂ) :
    ‖determinantTri n x y z‖^2 ≤ tSq n*vecSq x*vecSq y*vecSq z := by
  by_cases hx : vecSq x=0
  · have he := (vecSq_zero_iff x).1 hx
    simp [he,determinantTri,vecSq]
  by_cases hy : vecSq y=0
  · have he := (vecSq_zero_iff y).1 hy
    simp [he,determinantTri,vecSq]
  by_cases hz : vecSq z=0
  · have he := (vecSq_zero_iff z).1 hz
    simp [he,determinantTri,vecSq]
  let a := Real.sqrt (vecSq x)
  let b := Real.sqrt (vecSq y)
  let c := Real.sqrt (vecSq z)
  have ha : 0<a := Real.sqrt_pos.2 (lt_of_le_of_ne (vecSq_nonneg x) (Ne.symm hx))
  have hb : 0<b := Real.sqrt_pos.2 (lt_of_le_of_ne (vecSq_nonneg y) (Ne.symm hy))
  have hc : 0<c := Real.sqrt_pos.2 (lt_of_le_of_ne (vecSq_nonneg z) (Ne.symm hz))
  have ha2 : a^2=vecSq x := Real.sq_sqrt (vecSq_nonneg x)
  have hb2 : b^2=vecSq y := Real.sq_sqrt (vecSq_nonneg y)
  have hc2 : c^2=vecSq z := Real.sq_sqrt (vecSq_nonneg z)
  let u : QWord n → ℂ := fun i => ((a⁻¹:ℝ):ℂ)*x i
  let v : QWord n → ℂ := fun i => ((b⁻¹:ℝ):ℂ)*y i
  let w : QWord n → ℂ := fun i => ((c⁻¹:ℝ):ℂ)*z i
  have hu : vecSq u=1 := by
    change vecSq (fun i => ((a⁻¹:ℝ):ℂ)*x i)=1
    rw [vecSq_scale_real,← ha2,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt ha))]
  have hv : vecSq v=1 := by
    change vecSq (fun i => ((b⁻¹:ℝ):ℂ)*y i)=1
    rw [vecSq_scale_real,← hb2,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hb))]
  have hw : vecSq w=1 := by
    change vecSq (fun i => ((c⁻¹:ℝ):ℂ)*z i)=1
    rw [vecSq_scale_real,← hc2,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hc))]
  have he := (tSq_greatest n).2 ⟨u,v,w,hu,hv,hw,rfl⟩
  have hxu : (fun i => (a:ℂ)*u i)=x := by
    funext i
    dsimp [u]
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt ha),Complex.ofReal_one,one_mul]
  have hyv : (fun i => (b:ℂ)*v i)=y := by
    funext i
    dsimp [v]
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt hb),Complex.ofReal_one,one_mul]
  have hzw : (fun i => (c:ℂ)*w i)=z := by
    funext i
    dsimp [w]
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt hc),Complex.ofReal_one,one_mul]
  have hscale := determinantTri_scale n u v w (a:ℂ) (b:ℂ) (c:ℂ)
  rw [hxu,hyv,hzw] at hscale
  rw [hscale,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha.le,abs_of_nonneg hb.le,abs_of_nonneg hc.le,mul_pow,mul_pow,mul_pow,
    ha2,hb2,hc2]
  calc
    _ ≤ (vecSq x*vecSq y*vecSq z)*tSq n :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg (vecSq_nonneg x) (vecSq_nonneg y)) (vecSq_nonneg z))
    _ = _ := by ring

theorem three_nonneg_product_bound (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : a+b+c=1) : a*b*c≤1/27 := by
  have h1 : a*b≤(1-c)^2/4 := by nlinarith [sq_nonneg (a-b)]
  have h2 := mul_le_mul_of_nonneg_right h1 hc
  have h3 : 0≤(c-1/3)^2*(4/3-c) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [h2,h3]

theorem even_diagonal_bound (m : ℕ) (x : QWord (2*m+2) → ℂ) (hx : vecSq x=1) :
    ‖determinantTri (2*m+2) x x x‖^2 ≤ (4/3)*tSq (2*m+1) := by
  let a := lastCol (2*m+1) x 0
  let b := lastCol (2*m+1) x 1
  let c := lastCol (2*m+1) x 2
  have hs := vecSq_lastCol (2*m+1) x
  rw [hx,Fin.sum_univ_three] at hs
  change 1=vecSq a+vecSq b+vecSq c at hs
  have hp := three_nonneg_product_bound (vecSq a) (vecSq b) (vecSq c)
    (vecSq_nonneg _) (vecSq_nonneg _) (vecSq_nonneg _) hs.symm
  have h := determinantTri_general_bound (2*m+1) a b c
  rw [determinantTri_even_diagonal,norm_mul,mul_pow]
  change ‖(6:ℂ)‖^2*‖determinantTri (2*m+1) a b c‖^2≤_
  norm_num
  have h' := mul_le_mul_of_nonneg_left hp (tSq_nonneg (2*m+1))
  nlinarith only [h,h']

def joinLast (n : ℕ) (v : Fin 3 → QWord n → ℂ) : QWord (n+1) → ℂ :=
  fun w => v (splitLast n w).2 (splitLast n w).1

theorem lastCol_joinLast (n : ℕ) (v : Fin 3 → QWord n → ℂ) (i : Fin 3) :
    lastCol n (joinLast n v) i=v i := by
  funext a
  simp [lastCol,joinLast]

theorem odd_even_lower (m : ℕ) : (4/3)*tSq (2*m+1) ≤ tSq (2*m+2) := by
  let n := 2*m+1
  obtain ⟨x,y,z,hx,hy,hz,ht⟩ := (tSq_greatest n).1
  let r : ℝ := (Real.sqrt 3)⁻¹
  have hr : r^2=1/3 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  let v : Fin 3 → QWord n → ℂ := ![fun i => (r:ℂ)*x i,
    fun i => (r:ℂ)*y i,fun i => (r:ℂ)*z i]
  have hv0 : v 0=fun i => (r:ℂ)*x i := rfl
  have hv1 : v 1=fun i => (r:ℂ)*y i := rfl
  have hv2 : v 2=fun i => (r:ℂ)*z i := rfl
  let u := joinLast n v
  have hu : vecSq u=1 := by
    rw [vecSq_lastCol n,Fin.sum_univ_three]
    simp only [u,lastCol_joinLast,hv0,hv1,hv2,vecSq_scale_real,hx,hy,hz,mul_one,hr]
    norm_num
  have h := (tSq_greatest (n+1)).2 ⟨u,u,u,hu,hu,hu,rfl⟩
  change ‖determinantTri (2*m+2) u u u‖^2≤_ at h
  rw [determinantTri_even_diagonal] at h
  change ‖6*determinantTri n (lastCol n u 0) (lastCol n u 1) (lastCol n u 2)‖^2≤_ at h
  simp only [u,lastCol_joinLast,hv0,hv1,hv2,determinantTri_scale,norm_mul,mul_pow] at h
  have hrnorm : ‖(r:ℂ)‖^2=1/3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,hr]
  rw [hrnorm,← ht] at h
  norm_num at h
  linarith

theorem odd_even_exact_of_diagonal (m : ℕ)
    (h : ∃ x : QWord (2*m+2) → ℂ, vecSq x=1 ∧
      tSq (2*m+2)=‖determinantTri (2*m+2) x x x‖^2) :
    tSq (2*m+2)=(4/3)*tSq (2*m+1) := by
  obtain ⟨x,hx,hxmax⟩ := h
  apply le_antisymm _ (odd_even_lower m)
  rw [hxmax]
  exact even_diagonal_bound m x hx

end QutritWernerHolevo

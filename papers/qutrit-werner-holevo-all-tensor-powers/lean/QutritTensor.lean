import QutritCore

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

noncomputable def determinantTri (n : ℕ) (x y z : QWord n → ℂ) : ℂ :=
  ∑ a : QWord n, ∑ b : QWord n, ∑ c : QWord n,
    (eTensor a b c:ℂ)*x a*y b*z c

theorem determinantTester_eq_tri (n : ℕ) (x y z : QWord n → ℂ) :
    determinantTester n x y z=determinantTri n (star x) (star y) z := by
  unfold determinantTester determinantTri
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Matrix.conjTranspose_apply,
    tensorMap,qProduct,star_sum,star_mul,star_star,star_intCast,Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

noncomputable def triValuesSq (n : ℕ) : Set ℝ :=
  {r | ∃ x y z : QWord n → ℂ, vecSq x=1 ∧ vecSq y=1 ∧ vecSq z=1 ∧
    r = ‖determinantTri n x y z‖^2}

theorem triValues_eq (n : ℕ) : triValuesSq n = determinantValuesSq n := by
  ext r
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hr⟩
    refine ⟨star x,star y,z,by rwa [vecSq_star],by rwa [vecSq_star],hz,?_⟩
    rw [determinantTester_eq_tri,star_star,star_star]
    exact hr
  · rintro ⟨x,y,z,hx,hy,hz,hr⟩
    refine ⟨star x,star y,z,by rwa [vecSq_star],by rwa [vecSq_star],hz,?_⟩
    rwa [determinantTester_eq_tri] at hr

noncomputable def tSq (n : ℕ) : ℝ := sSup (triValuesSq n)

theorem tSq_greatest (n : ℕ) : IsGreatest (triValuesSq n) (tSq n) := by
  unfold tSq
  rw [triValues_eq]
  exact (determinantValues_compact n).isGreatest_sSup
    ((gramValues_nonempty n).mono (gramValues_subset_determinant n))

theorem tSq_nonneg (n : ℕ) : 0 ≤ tSq n := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := (tSq_greatest n).1
  rw [he]
  positivity

theorem tSq_eq_gram (n : ℕ) : tSq n=sSup (gramValues n) := by
  unfold tSq
  rw [triValues_eq,determinant_gram_max_eq]

def splitWord (n k : ℕ) : QWord (n+k) ≃ QWord n × QWord k where
  toFun a := (fun i => a (Fin.castAdd k i),fun j => a (Fin.natAdd n j))
  invFun p := fun i => Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  left_inv a := by
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  right_inv p := by
    rcases p with ⟨a,b⟩
    apply Prod.ext
    · funext i
      simp
    · funext i
      simp

noncomputable def joinedVec (n k : ℕ) (x : QWord n → ℂ) (y : QWord k → ℂ) :
    QWord (n+k) → ℂ :=
  fun a => x (splitWord n k a).1*y (splitWord n k a).2

theorem joinedVec_sq (n k : ℕ) (x : QWord n → ℂ) (y : QWord k → ℂ) :
    vecSq (joinedVec n k x y)=vecSq x*vecSq y := by
  unfold vecSq joinedVec
  rw [Fintype.sum_equiv (splitWord n k) _
    (fun p => Complex.normSq (x p.1*y p.2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact Complex.normSq_mul _ _

theorem eTensor_split (n k : ℕ) (a b c : QWord (n+k)) :
    eTensor a b c =
      eTensor (splitWord n k a).1 (splitWord n k b).1 (splitWord n k c).1 *
      eTensor (splitWord n k a).2 (splitWord n k b).2 (splitWord n k c).2 := by
  unfold eTensor
  rw [Fin.prod_univ_add]
  rfl

theorem splitWord_inv_castAdd (n k : ℕ) (p : QWord n × QWord k) (i : Fin n) :
    (splitWord n k).symm p (Fin.castAdd k i)=p.1 i := by
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd k i))=_
  simp

theorem splitWord_inv_natAdd (n k : ℕ) (p : QWord n × QWord k) (i : Fin k) :
    (splitWord n k).symm p (Fin.natAdd n i)=p.2 i := by
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd n i))=_
  simp

theorem sum_splitWord (n k : ℕ) (f : QWord (n+k) → ℂ) :
    (∑ a : QWord (n+k), f a) =
      ∑ a : QWord n, ∑ b : QWord k, f ((splitWord n k).symm (a,b)) := by
  calc
    _ = ∑ p : QWord n × QWord k, f ((splitWord n k).symm p) :=
      Fintype.sum_equiv (splitWord n k) f
        (fun p => f ((splitWord n k).symm p)) (fun a => by simp)
    _ = _ := Fintype.sum_prod_type _

/-- Separate the six independent sums after the regrouping of sites. -/
theorem sum_factor_six {A B : Type*} [Fintype A] [Fintype B]
    (f : A → A → A → ℂ) (g : B → B → B → ℂ) :
    (∑ a : A, ∑ a' : B, ∑ b : A, ∑ b' : B, ∑ c : A, ∑ c' : B,
      f a b c*g a' b' c') =
      (∑ a : A, ∑ b : A, ∑ c : A, f a b c) *
      (∑ a' : B, ∑ b' : B, ∑ c' : B, g a' b' c') := by
  calc
    _ = ∑ a : A, ∑ b : A, ∑ a' : B, ∑ b' : B, ∑ c : A, ∑ c' : B,
        f a b c*g a' b' c' := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : A, ∑ b : A, ∑ a' : B, ∑ c : A, ∑ b' : B, ∑ c' : B,
        f a b c*g a' b' c' := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a' _
      rw [Finset.sum_comm]
    _ = ∑ a : A, ∑ b : A, ∑ c : A, ∑ a' : B, ∑ b' : B, ∑ c' : B,
        f a b c*g a' b' c' := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Exact tensor product of the actual complex determinant form, for
arbitrary vectors inside each grouped party. -/
theorem determinantTri_joined (n k : ℕ) (x y z : QWord n → ℂ)
    (x' y' z' : QWord k → ℂ) :
    determinantTri (n+k) (joinedVec n k x x') (joinedVec n k y y') (joinedVec n k z z') =
      determinantTri n x y z * determinantTri k x' y' z' := by
  unfold determinantTri
  simp_rw [sum_splitWord n k]
  simp only [eTensor_split n k,Int.cast_mul,joinedVec,Equiv.apply_symm_apply]
  rw [← sum_factor_six]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro c' _
  ring

/-- Actual supermultiplicativity of the squared injective norm. -/
theorem tSq_supermultiplicative (n k : ℕ) :
    tSq n*tSq k ≤ tSq (n+k) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := (tSq_greatest n).1
  obtain ⟨x',y',z',hx',hy',hz',he'⟩ := (tSq_greatest k).1
  apply (tSq_greatest (n+k)).2
  refine ⟨joinedVec n k x x',joinedVec n k y y',joinedVec n k z z',
    by rw [joinedVec_sq,hx,hx',mul_one],by rw [joinedVec_sq,hy,hy',mul_one],
    by rw [joinedVec_sq,hz,hz',mul_one],?_⟩
  rw [determinantTri_joined,he,he',norm_mul,mul_pow]


theorem eps_swap12 (a b c : Fin 3) :
    eps b.val a.val c.val = -eps a.val b.val c.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem eps_swap23 (a b c : Fin 3) :
    eps a.val c.val b.val = -eps a.val b.val c.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem eTensor_swap12 (n : ℕ) (a b c : QWord n) :
    eTensor b a c = (-1:ℤ)^n*eTensor a b c := by
  unfold eTensor
  calc
    _ = ∏ i : Fin n, (-1:ℤ)*eps (a i).val (b i).val (c i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [eps_swap12 (a i) (b i) (c i),neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp


theorem eTensor_swap23 (n : ℕ) (a b c : QWord n) :
    eTensor a c b = (-1:ℤ)^n*eTensor a b c := by
  unfold eTensor
  calc
    _ = ∏ i : Fin n, (-1:ℤ)*eps (a i).val (b i).val (c i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [eps_swap23 (a i) (b i) (c i),neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp


theorem determinantTri_swap12 (n : ℕ) (x y z : QWord n → ℂ) :
    determinantTri n y x z = (-1:ℂ)^n*determinantTri n x y z := by
  unfold determinantTri
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [eTensor_swap12]
  push_cast
  ring

theorem determinantTri_swap23 (n : ℕ) (x y z : QWord n → ℂ) :
    determinantTri n x z y = (-1:ℂ)^n*determinantTri n x y z := by
  unfold determinantTri
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [eTensor_swap23]
  push_cast
  ring

theorem determinantTri_odd_repeat (m : ℕ) (x z : QWord (2*m+1) → ℂ) :
    determinantTri (2*m+1) x x z=0 := by
  have h := determinantTri_swap12 (2*m+1) x x z
  rw [pow_succ,pow_mul] at h
  norm_num at h
  linear_combination h/2

theorem determinantTri_even_symmetric (m : ℕ) (x y z : QWord (2*m) → ℂ) :
    determinantTri (2*m) y x z=determinantTri (2*m) x y z ∧
    determinantTri (2*m) x z y=determinantTri (2*m) x y z := by
  constructor
  · have h := determinantTri_swap12 (2*m) x y z
    simpa [pow_mul] using h
  · have h := determinantTri_swap23 (2*m) x y z
    simpa [pow_mul] using h

def qSwap {ι : Type*} [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => if q=(p.2,p.1) then 1 else 0

theorem qSwap_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι × ι → ℂ) :
    qSwap *ᵥ v = fun p => v (p.2,p.1) := by
  classical
  ext p
  simp [Matrix.mulVec,dotProduct,qSwap,ite_mul]

theorem qProduct_vecSq (n : ℕ) (x y : QWord n → ℂ) :
    vecSq (qProduct n x y)=vecSq x*vecSq y := by
  unfold vecSq qProduct
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact Complex.normSq_mul _ _

theorem qSwap_product_nonneg (n : ℕ) (x y : QWord n → ℂ) :
    0 ≤ (star (qProduct n x y) ⬝ᵥ (qSwap *ᵥ qProduct n x y)).re := by
  rw [qSwap_mulVec]
  have h :
      star (qProduct n x y) ⬝ᵥ (fun p : QWord n × QWord n =>
        qProduct n x y (p.2,p.1)) =
      star (∑ i, x i*star (y i))*(∑ j, x j*star (y j)) := by
    simp only [dotProduct,qProduct,Pi.star_apply,star_mul,star_star,
      Fintype.sum_prod_type,star_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  let u := ∑ i : QWord n, x i*star (y i)
  change 0 ≤ (star u*u).re
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg u.re,sq_nonneg u.im]

theorem qword_one_eq (a b : QWord 1) : a 0=b 0 ↔ a=b := by
  constructor
  · intro h
    funext i
    fin_cases i
    exact h
  · rintro rfl
    rfl

theorem tensorGram_one : tensorGramKernel 1 = 1-qSwap := by
  classical
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [tensorGramKernel,Fintype.prod_unique,oneCopyKernel,Matrix.sub_apply,
    Matrix.one_apply,qSwap,Prod.mk.injEq]
  rw [show (default:Fin 1)=0 by decide]
  simp only [qword_one_eq,Int.cast_sub,Int.cast_one,Int.cast_zero]
  have hs : (c=b ∧ d=a) ↔ (a=d ∧ b=c) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂.symm,h₁.symm⟩
  by_cases h₁ : a=c ∧ b=d <;> by_cases h₂ : a=d ∧ b=c <;>
    by_cases h₃ : c=b ∧ d=a <;>
    (first | simp only [if_pos h₁] | simp only [if_neg h₁]) <;>
    (first | simp only [if_pos h₂] | simp only [if_neg h₂]) <;>
    (first | simp only [if_pos h₃] | simp only [if_neg h₃]) <;>
    norm_num <;> tauto

theorem one_copy_product_bound (x y : QWord 1 → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) :
    (star (qProduct 1 x y) ⬝ᵥ (tensorGramKernel 1 *ᵥ qProduct 1 x y)).re ≤ 1 := by
  rw [tensorGram_one,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re,
    vecSq_dot,qProduct_vecSq,hx,hy,mul_one]
  linarith [qSwap_product_nonneg 1 x y]

theorem determinantTri_basis_eval (n : ℕ) (a b c : QWord n) :
    determinantTri n
      (fun i => if i=a then 1 else 0)
      (fun i => if i=b then 1 else 0)
      (fun i => if i=c then 1 else 0) = (eTensor a b c:ℂ) := by
  classical
  simp [determinantTri,mul_ite,ite_mul]

theorem tSq_one : tSq 1=1 := by
  apply le_antisymm
  · rw [tSq_eq_gram]
    obtain ⟨x,y,hx,hy,h⟩ := ((gramValues_compact 1).isGreatest_sSup
      (gramValues_nonempty 1)).1
    rw [h]
    exact one_copy_product_bound x y hx hy
  · let a : QWord 1 := fun _ => 0
    let b : QWord 1 := fun _ => 1
    let c : QWord 1 := fun _ => 2
    apply (tSq_greatest 1).2
    refine ⟨_,_,_,vecSq_basis a,vecSq_basis b,vecSq_basis c,?_⟩
    rw [determinantTri_basis_eval]
    have he : eTensor a b c=1 := by decide
    simp [he]

theorem tSq_positive (n : ℕ) : 1 ≤ tSq n := by
  let a : QWord n := fun _ => 0
  let b : QWord n := fun _ => 1
  let c : QWord n := fun _ => 2
  apply (tSq_greatest n).2
  refine ⟨_,_,_,vecSq_basis a,vecSq_basis b,vecSq_basis c,?_⟩
  rw [determinantTri_basis_eval]
  have he : eTensor a b c=1 := by
    unfold eTensor
    simp [a,b,c,eps]
  simp [he]

end QutritWernerHolevo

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

end QutritWernerHolevo

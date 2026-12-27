import QutritActualCalibration
import QutritCalEval

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Remove the selected physical site by an actual bijection of words. -/
def restWordEquiv {n : ℕ} (j : Fin (n+1)) : BellRest j ≃ QWord n where
  toFun a i := a.val (j.succAbove i)
  invFun a := ⟨fun i => if h : i=j then 0 else a ((finSuccAboveEquiv j).symm ⟨i,h⟩), by simp⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    by_cases h : i=j
    · subst i
      simpa using a.property.symm
    · simp only [dite_eq_right h]
      have he := congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨i,h⟩)
      change j.succAbove ((finSuccAboveEquiv j).symm ⟨i,h⟩)=i at he
      rw [he]
  right_inv a := by
    funext i
    simp only [dite_eq_right (j.succAbove_ne i)]
    exact congrArg a ((finSuccAboveEquiv j).symm_apply_apply i)

theorem restTensor_reindex {n : ℕ} (j : Fin (n+1)) (a b c : BellRest j) :
    restTensor j a b c=eTensor (restWordEquiv j a) (restWordEquiv j b) (restWordEquiv j c) := by
  unfold restTensor eTensor
  symm
  refine Finset.prod_nbij (fun i => j.succAbove i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨j.succAbove_ne i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact j.succAbove_right_injective h
  · intro k hk
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    exact ⟨(finSuccAboveEquiv j).symm ⟨k, hne⟩, Finset.mem_univ _,
      congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k, hne⟩)⟩
  · intro i _; rfl

theorem restTri_reindex {n : ℕ} (j : Fin (n+1)) (x y z : BellRest j → ℂ) :
    restTri j x y z=determinantTri n
      (x ∘ (restWordEquiv j).symm) (y ∘ (restWordEquiv j).symm)
      (z ∘ (restWordEquiv j).symm) := by
  unfold restTri determinantTri
  apply Fintype.sum_equiv (restWordEquiv j)
  intro a
  apply Fintype.sum_equiv (restWordEquiv j)
  intro b
  apply Fintype.sum_equiv (restWordEquiv j)
  intro c
  simp only [restTensor_reindex,Function.comp_apply,Equiv.symm_apply_apply]

theorem restVecSq_reindex {n : ℕ} (j : Fin (n+1)) (x : BellRest j → ℂ) :
    vecSq (x ∘ (restWordEquiv j).symm)=vecSq x := by
  unfold vecSq
  symm
  exact Fintype.sum_equiv (restWordEquiv j) _ _ (fun a => by simp)

theorem restTri_general_bound {n : ℕ} (j : Fin (n+1)) (x y z : BellRest j → ℂ) :
    ‖restTri j x y z‖^2≤tSq n*vecSq x*vecSq y*vecSq z := by
  rw [restTri_reindex]
  have h := determinantTri_general_bound n (x ∘ (restWordEquiv j).symm)
    (y ∘ (restWordEquiv j).symm) (z ∘ (restWordEquiv j).symm)
  simpa only [restVecSq_reindex] using h

noncomputable def siteCombination {n : ℕ} (U : Matrix (Fin 3) (QWord n) ℂ)
    (j : Fin n) (V : U3Matrix) : BellRest j → ℂ :=
  fun a => ∑ p : Coord, calVec V p*siteMap U j p a

theorem siteCubic_eval {n : ℕ} (U : Matrix (Fin 3) (QWord n) ℂ)
    (j : Fin n) (V : U3Matrix) :
    calEval (siteCubic U j) V=
      restTri j (siteCombination U j V) (siteCombination U j V) (siteCombination U j V) := by
  unfold calEval siteCubic restTri siteCombination
  -- Interleaved independent coordinates can be exchanged by Fubini.
  let F := fun (r s t : Coord) (a b c : BellRest j) =>
    (restTensor j a b c:ℂ)*siteMap U j r a*siteMap U j s b*siteMap U j t c*
      calVec V r*calVec V s*calVec V t
  calc
    _ = ∑ r : Coord,∑ s : Coord,∑ t : Coord,∑ a : BellRest j,∑ b : BellRest j,∑ c : BellRest j,F r s t a b c := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.sum_mul]
      rfl
    _ = ∑ a : BellRest j,∑ b : BellRest j,∑ c : BellRest j,∑ r : Coord,∑ s : Coord,∑ t : Coord,F r s t a b c := by
      calc
        _ = ∑ p : Coord × Coord × Coord, ∑ q : BellRest j × BellRest j × BellRest j,
              F p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ q : BellRest j × BellRest j × BellRest j, ∑ p : Coord × Coord × Coord,
              F p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := Finset.sum_comm
        _ = _ := by
          simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      calc
        ∑ r : Coord,∑ s : Coord,∑ t : Coord,F r s t a b c
          = ∑ r : Coord,∑ s : Coord,
              ((restTensor j a b c:ℂ)*(calVec V r*siteMap U j r a)*(calVec V s*siteMap U j s b))*
              (∑ t : Coord,calVec V t*siteMap U j t c) := by
            apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            dsimp [F]
            ring
        _ = ∑ r : Coord,
              ((restTensor j a b c:ℂ)*(calVec V r*siteMap U j r a))*
              (∑ s : Coord,calVec V s*siteMap U j s b)*
              (∑ t : Coord,calVec V t*siteMap U j t c) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.sum_mul,← Finset.mul_sum]
        _ = _ := by
            rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]

theorem siteCombination_quad {n : ℕ} (U : Matrix (Fin 3) (QWord n) ℂ)
    (j : Fin n) (V : U3Matrix) :
    calQuadratic (actualSiteGram U j) V=(vecSq (siteCombination U j V):ℂ) := by
  rw [← vecSq_dot_complex]
  unfold calQuadratic actualSiteGram dotProduct siteCombination
  simp only [Pi.star_apply,star_sum,star_mul]
  let F := fun (p q : Coord) (a : BellRest j) =>
    star (calVec V p)*star (siteMap U j p a)*siteMap U j q a*calVec V q
  calc
    _ = ∑ p : Coord,∑ q : Coord,∑ a : BellRest j,F p q a := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      ring
    _ = ∑ a : BellRest j,∑ p : Coord,∑ q : Coord,F p q a := by
      calc
        _ = ∑ p : Coord,∑ a : BellRest j,∑ q : Coord,F p q a := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [F]
      ring

theorem calQuadratic_one (V : U3) :
    calQuadratic (((1:ℂ)/3) • (1:CoordMatrix)) V=1 := by
  have hU := u3_left_unitary V
  have hnorm (i : Fin 3) :
      (∑ a : Fin 3,star ((V:U3Matrix) i a)*(V:U3Matrix) i a)=1 := by
    have h := congrArg (fun M : U3Matrix => M i i) hU
    change (∑ a : Fin 3,(V:U3Matrix) i a*star ((V:U3Matrix) i a))=(1:U3Matrix) i i at h
    rw [Matrix.one_apply_eq] at h
    simpa only [mul_comm] using h
  unfold calQuadratic calVec
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Fintype.sum_prod_type]
  have hrow (i : Fin 3) : (∑ a : Fin 3,star ((V:U3Matrix) i a)*((1:ℂ)/3)*(V:U3Matrix) i a)=1/3 := by
    calc
      _ = (1/3:ℂ)*∑ a : Fin 3,star ((V:U3Matrix) i a)*(V:U3Matrix) i a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [hnorm,mul_one]
  simp_rw [hrow]
  norm_num [Fin.sum_univ_three]

theorem calQuadratic_add (H G : CoordMatrix) (V : U3Matrix) :
    calQuadratic (H+G) V=calQuadratic H V+calQuadratic G V := by
  simp only [calQuadratic,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

/-- The actual nonnegative scalar X=1+Y appearing in the manuscript
is the squared norm of the site-combined vector, not an extra assumption. -/
theorem actual_calibration_X (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (j : Fin (2*m+1)) (V : U3) :
    let U := normingRows m x y z
    let H := centeredGram (actualSiteGram U j)
    (vecSq (siteCombination U j V):ℂ)=1+calQuadratic H V := by
  dsimp only
  let U := normingRows m x y z
  let G := actualSiteGram U j
  obtain ⟨_,hs⟩ := actualSiteGram_marginals m x y z hx hy hz hmax j
  have he : liftSecond (1:U3Matrix)=(1:CoordMatrix) := by
    ext a b
    rcases a with ⟨i,p⟩
    rcases b with ⟨k,q⟩
    simp only [liftSecond,Matrix.one_apply,Prod.mk.injEq]
    by_cases hi : i=k <;> by_cases hp : p=q <;> simp [hi,hp]
  have hG : G=centeredGram G+((1:ℂ)/3) • (1:CoordMatrix) := by
    unfold centeredGram
    rw [hs,he]
    abel
  dsimp only [U, G] at hG
  conv_lhs => rw [← siteCombination_quad,hG,calQuadratic_add,calQuadratic_one,add_comm]

/-- Unconditional pointwise cubic estimate for a genuine odd-copy
norming triple. No Haar moment assumptions enter this theorem. -/
theorem actual_calibration_pointwise (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (j : Fin (2*m+1)) (V : U3) :
    let U := normingRows m x y z
    let H := centeredGram (actualSiteGram U j)
    ‖calEval (siteCubic U j) V‖^2≤
      tSq (2*m)*(1+(calQuadratic H V).re)^3 := by
  dsimp only
  let U := normingRows m x y z
  let H := centeredGram (actualSiteGram U j)
  rw [siteCubic_eval]
  have h := restTri_general_bound j (siteCombination U j V)
    (siteCombination U j V) (siteCombination U j V)
  have he := congrArg Complex.re (actual_calibration_X m x y z hx hy hz hmax j V)
  change ((vecSq (siteCombination U j V):ℝ):ℂ).re=(1+calQuadratic H V).re at he
  simp only [Complex.ofReal_re,Complex.add_re,Complex.one_re] at he
  rw [he] at h
  convert h using 1; ring

end QutritWernerHolevo

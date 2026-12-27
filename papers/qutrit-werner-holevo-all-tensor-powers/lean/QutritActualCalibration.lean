import QutritStationarity
import QutritCubicSplit
import QutritUnitary

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem restTensor_even_swap12 (m : ℕ) (j : Fin (2*m+1)) (a b c : BellRest j) :
    restTensor j b a c=restTensor j a b c := by
  unfold restTensor
  calc
    _ = ∏ i ∈ Finset.univ.erase j, (-1:ℤ)*eps (a.val i).val (b.val i).val (c.val i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [eps_swap12 (a.val i) (b.val i) (c.val i),neg_one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j),pow_mul]

theorem restTensor_even_swap23 (m : ℕ) (j : Fin (2*m+1)) (a b c : BellRest j) :
    restTensor j a c b=restTensor j a b c := by
  unfold restTensor
  calc
    _ = ∏ i ∈ Finset.univ.erase j, (-1:ℤ)*eps (a.val i).val (b.val i).val (c.val i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [eps_swap23 (a.val i) (b.val i) (c.val i),neg_one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j),pow_mul]

theorem restTri_even_swap12 (m : ℕ) (j : Fin (2*m+1))
    (x y z : BellRest j → ℂ) : restTri j y x z=restTri j x y z := by
  unfold restTri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [restTensor_even_swap12 m j]
  ring

theorem restTri_even_swap23 (m : ℕ) (j : Fin (2*m+1))
    (x y z : BellRest j → ℂ) : restTri j x z y=restTri j x y z := by
  unfold restTri
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [restTensor_even_swap23 m j]
  ring

theorem siteCubic_symmetric (m : ℕ) (U : Matrix (Fin 3) (QWord (2*m+1)) ℂ)
    (j : Fin (2*m+1)) : CubicSymmetric (siteCubic U j) := by
  constructor
  · intro r s l
    exact (restTri_even_swap12 m j _ _ _).symm
  · intro r s l
    exact (restTri_even_swap23 m j _ _ _).symm

theorem ePair_swap23 (r s l : Coord) : ePair r s l=ePair r l s := by
  unfold ePair
  rw [eps_swap23 r.1 s.1 l.1,eps_swap23 r.2 s.2 l.2]
  ring

theorem detCoeffs_symmetric : CubicSymmetric detCoeffs := by
  constructor
  · intro r s l
    simp only [detCoeffs,ePair_swap r s l]
  · intro r s l
    simp only [detCoeffs,ePair_swap23 r s l]

theorem detDerivativeCoeffs_symmetric (H : CoordMatrix) :
    CubicSymmetric (detDerivativeCoeffs H) := by
  constructor
  · intro r s l
    unfold detDerivativeCoeffs
    have h1 : (∑ a : Coord, (ePair a s l:ℂ)*H a r)=
        ∑ a : Coord, (ePair s a l:ℂ)*H a r := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap a s l]
    have h2 : (∑ a : Coord, (ePair r a l:ℂ)*H a s)=
        ∑ a : Coord, (ePair a r l:ℂ)*H a s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap r a l]
    have h3 : (∑ a : Coord, (ePair r s a:ℂ)*H a l)=
        ∑ a : Coord, (ePair s r a:ℂ)*H a l := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap r s a]
    rw [h1,h2,h3]
    ring
  · intro r s l
    unfold detDerivativeCoeffs
    have h1 : (∑ a : Coord, (ePair a s l:ℂ)*H a r)=
        ∑ a : Coord, (ePair a l s:ℂ)*H a r := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap23 a s l]
    have h2 : (∑ a : Coord, (ePair r a l:ℂ)*H a s)=
        ∑ a : Coord, (ePair r l a:ℂ)*H a s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap23 r a l]
    have h3 : (∑ a : Coord, (ePair r s a:ℂ)*H a l)=
        ∑ a : Coord, (ePair r a s:ℂ)*H a l := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap23 r s a]
    rw [h1,h2,h3]
    ring

theorem calibrationResidual_symmetric (T : CubicCoeffs) (hT : CubicSymmetric T)
    (P : ℂ) (H : CoordMatrix) : CubicSymmetric (calibrationResidual T P H) := by
  constructor
  · intro r s l
    unfold calibrationResidual
    rw [hT.1 r s l,detCoeffs_symmetric.1 r s l,(detDerivativeCoeffs_symmetric H).1 r s l]
  · intro r s l
    unfold calibrationResidual
    rw [hT.2 r s l,detCoeffs_symmetric.2 r s l,(detDerivativeCoeffs_symmetric H).2 r s l]

/-- Both one-factor marginals of the actual stationary Gram matrix
are identities. The scalar second marginal follows from the verified
epsilon contraction of the symmetric even-copy tensor. -/
theorem actualSiteGram_marginals (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (j : Fin (2*m+1)) :
    let U := normingRows m x y z
    firstMarginal (actualSiteGram U j)=1 ∧ secondMarginal (actualSiteGram U j)=1 := by
  dsimp only
  let U := normingRows m x y z
  let G := actualSiteGram U j
  let T := siteCubic U j
  let P := determinantTri (2*m+1) x y z
  have hP : P≠0 := by
    intro h
    have hp := tSq_positive (2*m+1)
    change ‖P‖^2=tSq (2*m+1) at hmax
    rw [h,norm_zero,zero_pow (by decide)] at hmax
    linarith
  have hU : U*Uᴴ=1 := by
    have h := odd_norming_reference_marginal m x y z hx hy hz hmax
    let r := (Real.sqrt 3)⁻¹
    change ((r:ℂ) • U)*((r:ℂ) • U)ᴴ=(1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) at h
    have hr : r^2=1/3 := by
      unfold r
      rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      norm_num
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
    have he : (r:ℂ)*star (r:ℂ)=(1/3:ℂ) := by
      rw [Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,hr]
      norm_num
    rw [he] at h
    ext a b
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) h
    change (1/3:ℂ)*(U*Uᴴ) a b=(1/3:ℂ)*(1:Matrix (Fin 3) (Fin 3) ℂ) a b at hh
    linear_combination 3*hh
  have hfirst : firstMarginal G=1 := actualSiteGram_first U j hU
  have htrace : Matrix.trace G=3 := by
    rw [← firstMarginal_trace,hfirst,Matrix.trace_one]
    norm_num
  have hM : cubicContract T=(2*P) • G :=
    actual_cubic_stationary_contract m x y z hx hy hz hmax j
  have hscalar (a b : Fin 3) : secondMarginal G a b =
      if a=b then secondMarginal G 0 0 else 0 := by
    have h := cubicContract_col_scalar T (siteCubic_symmetric m U j) a b
    rw [hM] at h
    simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum] at h
    change (2*P)*secondMarginal G a b =
      (if a=b then (2*P)*secondMarginal G 0 0 else 0) at h
    by_cases he : a=b
    · simp only [he, ↓reduceIte] at h ⊢
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hP) h
    · simp only [he, ↓reduceIte] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hP)
  have hdiag : secondMarginal G 0 0=1 := by
    have h := secondMarginal_trace G
    rw [htrace] at h
    change (∑ a : Fin 3,secondMarginal G a a)=3 at h
    have hd (a : Fin 3) : secondMarginal G a a=secondMarginal G 0 0 := by
      simpa using hscalar a a
    rw [show (∑ a : Fin 3,secondMarginal G a a)=∑ _ : Fin 3,secondMarginal G 0 0 from Finset.sum_congr rfl (fun a _ => hd a)] at h
    norm_num [Fin.sum_univ_three] at h
    exact h
  refine ⟨hfirst,?_⟩
  ext a b
  rw [hscalar,hdiag]
  simp [Matrix.one_apply]

theorem actual_calibrationResidual_kernel (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (j : Fin (2*m+1)) :
    let U := normingRows m x y z
    let G := actualSiteGram U j
    let H := centeredGram G
    let P := determinantTri (2*m+1) x y z
    CubicSymmetric (calibrationResidual (siteCubic U j) P H) ∧
      cubicContract (calibrationResidual (siteCubic U j) P H)=0 := by
  dsimp only
  let U := normingRows m x y z
  let G := actualSiteGram U j
  let H := centeredGram G
  let P := determinantTri (2*m+1) x y z
  obtain ⟨hf,hs⟩ := actualSiteGram_marginals m x y z hx hy hz hmax j
  have hfirst : firstMarginal H=0 := centeredGram_first G hf
  have hsecond : secondMarginal H=0 := centeredGram_second G
  have hL (a b : Fin 3) : (∑ i : Fin 3,H (i,a) (i,b))=0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) hsecond
  have hR (a b : Fin 3) : (∑ i : Fin 3,H (a,i) (b,i))=0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) hfirst
  have hG : G=H+(1/3:ℂ) • (1:CoordMatrix) := by
    unfold H centeredGram
    rw [hs]
    have he : liftSecond (1 : Matrix (Fin 3) (Fin 3) ℂ)=(1:CoordMatrix) := by
      ext a b
      rcases a with ⟨i,p⟩
      rcases b with ⟨j,q⟩
      simp only [liftSecond,Matrix.one_apply,Prod.mk.injEq]
      by_cases h : i=j <;> by_cases h' : p=q <;> simp [h,h']
    rw [he]
    abel
  refine ⟨calibrationResidual_symmetric _ (siteCubic_symmetric m U j) P H,?_⟩
  apply calibrationResidual_kernel _ P H hL hR
  rw [← hG]
  exact actual_cubic_stationary_contract m x y z hx hy hz hmax j

end QutritWernerHolevo

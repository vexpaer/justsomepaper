import QutritExtremal
import QutritCalibration

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def firstMarginal (G : CoordMatrix) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => ∑ a : Fin 3, G (i,a) (j,a)

def liftSecond (B : Matrix (Fin 3) (Fin 3) ℂ) : CoordMatrix :=
  fun p q => if p.1=q.1 then B p.2 q.2 else 0

noncomputable def centeredGram (G : CoordMatrix) : CoordMatrix :=
  G - (1/3:ℂ) • liftSecond (secondMarginal G)

theorem firstMarginal_trace (G : CoordMatrix) :
    Matrix.trace (firstMarginal G)=Matrix.trace G := by
  simp only [Matrix.trace,Matrix.diag,firstMarginal,Fintype.sum_prod_type]

theorem secondMarginal_lift (B : Matrix (Fin 3) (Fin 3) ℂ) :
    secondMarginal (liftSecond B)=3 • B := by
  ext i j
  simp [secondMarginal,liftSecond]

theorem firstMarginal_lift (B : Matrix (Fin 3) (Fin 3) ℂ) :
    firstMarginal (liftSecond B)=Matrix.trace B • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  by_cases h : i=j <;> simp [firstMarginal,liftSecond,Matrix.one_apply,h,Matrix.trace,Matrix.diag]

theorem liftSecond_adjoint (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (liftSecond B)ᴴ=liftSecond Bᴴ := by
  ext p q
  by_cases h : p.1=q.1
  · simp only [liftSecond,Matrix.conjTranspose_apply,if_pos h,if_pos h.symm]
  · have h' : q.1≠p.1 := Ne.symm h
    simp only [liftSecond,Matrix.conjTranspose_apply,if_neg h,if_neg h',star_zero]

theorem centeredGram_entry (G : CoordMatrix) (p q : Coord) :
    centeredGram G p q=G p q-(1/3:ℂ)*liftSecond (secondMarginal G) p q := rfl

theorem centeredGram_second (G : CoordMatrix) :
    secondMarginal (centeredGram G)=0 := by
  ext i j
  change (∑ a : Fin 3, centeredGram G (a,i) (a,j))=0
  simp only [centeredGram_entry,liftSecond,if_pos rfl,Finset.sum_sub_distrib,← Finset.mul_sum]
  change secondMarginal G i j-(1/3:ℂ)*(∑ a : Fin 3, secondMarginal G i j)=0
  simp [Fin.sum_univ_three]
  ring

theorem centeredGram_first (G : CoordMatrix)
    (hG : firstMarginal G=1) :
    firstMarginal (centeredGram G)=0 := by
  have ht : Matrix.trace G=3 := by
    rw [← firstMarginal_trace,hG,Matrix.trace_one]
    norm_num
  ext i j
  change (∑ a : Fin 3, centeredGram G (i,a) (j,a))=0
  simp only [centeredGram_entry,Finset.sum_sub_distrib,← Finset.mul_sum]
  change firstMarginal G i j-(1/3:ℂ)*(∑ a : Fin 3, liftSecond (secondMarginal G) (i,a) (j,a))=0
  change firstMarginal G i j-(1/3:ℂ)*firstMarginal (liftSecond (secondMarginal G)) i j=0
  rw [hG,firstMarginal_lift,secondMarginal_trace,ht]
  change (1 : Matrix (Fin 3) (Fin 3) ℂ) i j-(1/3:ℂ)*(3*(1 : Matrix (Fin 3) (Fin 3) ℂ) i j)=0
  ring

theorem centeredGram_hermitian (G : CoordMatrix) (hG : Gᴴ=G) :
    (centeredGram G)ᴴ=centeredGram G := by
  unfold centeredGram
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,liftSecond_adjoint,
    secondMarginal_adjoint G hG,hG]
  norm_num [Complex.star_def]

theorem liftSecond_mul (B C : Matrix (Fin 3) (Fin 3) ℂ) :
    liftSecond B*liftSecond C=liftSecond (B*C) := by
  ext p q
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  simp only [Matrix.mul_apply,liftSecond,Fintype.sum_prod_type]
  by_cases h : i=j
  · subst j
    have he (k : Fin 3) (c : Fin 3) :
        (if i=k then B a c else 0)*(if k=i then C c b else 0) =
          if i=k then B a c*C c b else 0 := by
      by_cases hk : i=k <;> simp [hk,eq_comm]
    simp_rw [he]
    simp [Finset.sum_ite_irrel]
  · have he (k : Fin 3) (c : Fin 3) :
        (if i=k then B a c else 0)*(if k=j then C c b else 0)=0 := by
      by_cases hk : i=k
      · subst k
        simp [h]
      · simp [hk]
    simp [h,he]

theorem liftSecond_trace (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (liftSecond B)=3*Matrix.trace B := by
  simp [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,liftSecond,nsmul_eq_mul]

theorem trace_mul_liftSecond (G : CoordMatrix) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (G*liftSecond B)=Matrix.trace (secondMarginal G*B) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,liftSecond,Fintype.sum_prod_type,
    secondMarginal,Finset.sum_mul]
  have he (i a b : Fin 3) :
      (∑ j : Fin 3, G (i,a) (j,b)*(if j=i then B b a else 0)) =
        G (i,a) (i,b)*B b a := by
    simp [mul_ite]
  -- The reordering is made explicit to avoid relying on trace cyclicity.
  calc
    _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, G (i,a) (i,b)*B b a := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => he i a b)
    _ = ∑ a : Fin 3, ∑ i : Fin 3, ∑ b : Fin 3, G (i,a) (i,b)*B b a := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

theorem centeredGram_trace_sq (G : CoordMatrix) :
    Matrix.trace (centeredGram G*centeredGram G) =
      Matrix.trace (G*G)-(1/3:ℂ)*Matrix.trace (secondMarginal G*secondMarginal G) := by
  unfold centeredGram
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm (liftSecond (secondMarginal G)) G,
    trace_mul_liftSecond,liftSecond_mul,liftSecond_trace]
  ring

theorem centeredGram_variance_nonneg (G : CoordMatrix) (hG : Gᴴ=G) :
    0≤(Matrix.trace (centeredGram G*centeredGram G)).re/8 := by
  have hh := centeredGram_hermitian G hG
  have he : (Matrix.trace (centeredGram G*centeredGram G)).re =
      ∑ i : Coord, ∑ j : Coord, ‖centeredGram G i j‖^2 := by
    have h := frob_trace_complex (centeredGram G)
    rwa [hh] at h
  rw [he]
  positivity

def actualSiteGram {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) : CoordMatrix :=
  fun p q => ∑ b : BellRest j, star (siteMap U j p b)*siteMap U j q b

theorem actualSiteGram_transpose {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) :
    actualSiteGram U j=(siteDensity U j)ᵀ := by
  ext p q
  simp only [actualSiteGram,siteDensity,Matrix.transpose_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actualSiteGram_hermitian {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) :
    (actualSiteGram U j)ᴴ=actualSiteGram U j := by
  ext p q
  simp only [actualSiteGram,Matrix.conjTranspose_apply,star_sum,star_mul,star_star]

theorem actualSiteGram_first {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k)
    (hU : U*Uᴴ=1) : firstMarginal (actualSiteGram U j)=1 := by
  ext i l
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M l i) hU
  change (∑ b : QWord k, U l b*star (U i b))=(1 : Matrix (Fin 3) (Fin 3) ℂ) l i at h
  have hr (a : Fin 3) : (∑ b : BellRest j,
      star (U i (Function.update b.val j a))*U l (Function.update b.val j a)) =
      ∑ b : QWord k, if b j=a then star (U i b)*U l b else 0 := by
    classical
    calc
      _ = ∑ b : {b : QWord k // b j=a}, star (U i b.val)*U l b.val :=
        Fintype.sum_equiv (bellRestEquiv j a) _ _ (fun _ => rfl)
      _ = ∑ b ∈ (Finset.univ.filter fun b : QWord k => b j=a), star (U i b)*U l b := by
        symm
        apply Finset.sum_subtype
        intro b
        simp
      _ = _ := by rw [Finset.sum_filter]
  unfold firstMarginal actualSiteGram siteMap
  simp_rw [hr]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have he : (∑ b : QWord k, star (U i b)*U l b) = ∑ b : QWord k, U l b*star (U i b) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,h]
  simp [Matrix.one_apply,eq_comm]

theorem secondMarginal_transpose (G : CoordMatrix) :
    secondMarginal Gᵀ=(secondMarginal G)ᵀ := rfl

theorem trace_square_transpose {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ) :
    Matrix.trace (Gᵀ*Gᵀ)=Matrix.trace (G*G) := by
  rw [← Matrix.transpose_mul,Matrix.trace_transpose]

theorem siteDensity_scale {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k)
    (r : ℝ) : siteDensity ((r:ℂ) • U) j=((r^2:ℝ):ℂ) • siteDensity U j := by
  have hmap : siteMap ((r:ℂ) • U) j=(r:ℂ) • siteMap U j := rfl
  unfold siteDensity
  rw [hmap,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  rw [Complex.star_def,Complex.conj_ofReal,← pow_two,Complex.ofReal_pow]

theorem secondMarginal_scale (r : ℂ) (G : CoordMatrix) :
    secondMarginal (r • G)=r • secondMarginal G := by
  ext i j
  simp only [secondMarginal,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- Exact match of the manuscript's centered Gram Hilbert-Schmidt
variance and the already verified reference-site variance. -/
theorem actualSiteGram_variance {k : ℕ} (U : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) :
    (Matrix.trace (centeredGram (actualSiteGram U j)*centeredGram (actualSiteGram U j))).re/8 =
      siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • U) j := by
  let r := (Real.sqrt 3)⁻¹
  have hr : r^2=1/3 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hscale : siteDensity ((r:ℂ) • U) j=(1/3:ℂ) • siteDensity U j := by
    rw [siteDensity_scale,hr]
    norm_num
  unfold siteVariance
  change _=(9*(Matrix.trace (siteDensity ((r:ℂ) • U) j*siteDensity ((r:ℂ) • U) j)).re-
    3*(Matrix.trace (secondMarginal (siteDensity ((r:ℂ) • U) j)*
      secondMarginal (siteDensity ((r:ℂ) • U) j))).re)/8
  rw [centeredGram_trace_sq,actualSiteGram_transpose,secondMarginal_transpose,
    trace_square_transpose,trace_square_transpose,hscale,secondMarginal_scale]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re]
  norm_num
  ring

end QutritWernerHolevo

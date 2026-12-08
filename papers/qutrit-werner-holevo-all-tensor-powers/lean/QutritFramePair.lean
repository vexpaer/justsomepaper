import QutritHermitian

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Completeness is stated on the actual complexified traceless
matrix space. It will be proved for every orthogonal rotation. -/
structure HermFrame where
  e : Fin 8 → H3
  herm : ∀ i, (e i)ᴴ=e i
  traceless : ∀ i, Matrix.trace (e i)=0
  ortho : ∀ i j, Matrix.trace (e i*e j)=if i=j then 1 else 0
  reconstruct : ∀ A : H3, Matrix.trace A=0 →
    A=∑ i : Fin 8, Matrix.trace (e i*A) • e i

noncomputable def standardHermFrame : HermFrame where
  e := orthoHerm
  herm := orthoHerm_hermitian
  traceless := orthoHerm_traceless
  ortho := orthoHerm_trace_pair
  reconstruct := orthoHerm_reconstruct

/-- A basis-independent trace-pair Parseval identity, including
the trace component on the identity matrix. -/
theorem frame_trace_parseval (E : HermFrame) (Z W : H3) :
    (∑ k : Fin 8, Matrix.trace (E.e k*Z)*Matrix.trace (E.e k*W)) =
      Matrix.trace (Z*W)-Matrix.trace Z*Matrix.trace W/3 := by
  let Z0 := Z-(Matrix.trace Z/3) • (1:H3)
  have ht : Matrix.trace Z0=0 := by
    unfold Z0
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
    norm_num
  have hcoord (k : Fin 8) : Matrix.trace (E.e k*Z0)=Matrix.trace (E.e k*Z) := by
    unfold Z0
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,
      Matrix.trace_smul,E.traceless,smul_zero,sub_zero]
  have hr := E.reconstruct Z0 ht
  have he := congrArg (fun A : H3 => Matrix.trace (A*W)) hr
  simp only [Matrix.sum_mul,Matrix.trace_sum,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,hcoord] at he
  rw [← he]
  unfold Z0
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul]
  ring

theorem frame_trace_star (E : HermFrame) (Z : H3) (k : Fin 8) :
    star (Matrix.trace (E.e k*Z))=Matrix.trace (E.e k*Zᴴ) := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,E.herm,Matrix.trace_mul_comm]

theorem frame_trace_normSq (E : HermFrame) (Z : H3) :
    (∑ k : Fin 8, Complex.normSq (Matrix.trace (E.e k*Z))) =
      (Matrix.trace (Z*Zᴴ)).re-Complex.normSq (Matrix.trace Z)/3 := by
  have h := frame_trace_parseval E Z Zᴴ
  simp_rw [← frame_trace_star E Z] at h
  rw [Matrix.trace_conjTranspose] at h
  have hmul (z : ℂ) : (z*star z).re=Complex.normSq z := by
    simp [Complex.star_def,Complex.mul_re,Complex.normSq_apply]
  -- The real part of division by the real scalar three is exact.
  have hd (z : ℂ) : (z/3).re=z.re/3 := by
    norm_num [Complex.div_re,Complex.normSq_apply]
  have h' := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.sub_re,hd,hmul] at h'
  exact h'

noncomputable def frameD (E : HermFrame) (i j k : Fin 8) : ℝ :=
  (Matrix.trace (E.e i*E.e j*E.e k)).re
noncomputable def frameF (E : HermFrame) (i j k : Fin 8) : ℝ :=
  (Matrix.trace (E.e i*E.e j*E.e k)).im

theorem frame_trace_cycle (E : HermFrame) (i j k : Fin 8) :
    Matrix.trace (E.e k*(E.e i*E.e j))=Matrix.trace (E.e i*E.e j*E.e k) := by
  rw [Matrix.trace_mul_comm]

theorem frame_trace_reverse (E : HermFrame) (i j k : Fin 8) :
    Matrix.trace (E.e i*E.e k*E.e j)=star (Matrix.trace (E.e i*E.e j*E.e k)) := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    E.herm,E.herm,E.herm]
  -- Use cyclicity twice with explicit factors.
  calc
    _ = Matrix.trace (E.e j*(E.e i*E.e k)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((E.e j*E.e i)*E.e k) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (E.e k*(E.e j*E.e i)) := Matrix.trace_mul_comm _ _

theorem frameD_swap12 (E : HermFrame) (i j k : Fin 8) :
    frameD E i j k=frameD E j i k := by
  unfold frameD
  have h := congrArg Complex.re (frame_trace_reverse E i j k)
  have hc : Matrix.trace (E.e i*E.e k*E.e j)=Matrix.trace (E.e j*E.e i*E.e k) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hc] at h
  simpa [Complex.star_def] using h.symm

theorem frameD_swap23 (E : HermFrame) (i j k : Fin 8) :
    frameD E i j k=frameD E i k j := by
  unfold frameD
  have h := congrArg Complex.re (frame_trace_reverse E i j k)
  simpa [Complex.star_def] using h.symm

theorem frameF_swap23 (E : HermFrame) (i j k : Fin 8) :
    frameF E i j k= -frameF E i k j := by
  unfold frameF
  have h := congrArg Complex.im (frame_trace_reverse E i j k)
  simp only [Complex.star_def,Complex.conj_im] at h
  linarith

/-- Pair marginals of the real and imaginary trace tensors, for
every complete orthonormal traceless Hermitian frame. -/
theorem frameDF_pair_relation (E : HermFrame) (i j : Fin 8) :
    3*(∑ k : Fin 8,frameD E i j k^2)+(∑ k : Fin 8,frameF E i j k^2)=1/2 := by
  let X := E.e i
  let Y := E.e j
  let Z := X*Y
  let p := (Matrix.trace ((X*X)*(Y*Y))).re
  let q := (Matrix.trace ((X*Y)*(X*Y))).re
  let r := if i=j then (1:ℝ) else 0
  have hr : Matrix.trace (X*Y)=(r:ℂ) := by
    dsimp [X,Y,r]
    rw [E.ortho]
    split <;> norm_num
  have hxx : Matrix.trace (X*X)=1 := by simp [X,E.ortho]
  have hyy : Matrix.trace (Y*Y)=1 := by simp [Y,E.ortho]
  have ht : Matrix.trace (Z*Zᴴ)=Matrix.trace ((X*X)*(Y*Y)) := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul,show Xᴴ=X from E.herm i,show Yᴴ=Y from E.herm j]
    rw [Matrix.mul_assoc X Y (Y*X),← Matrix.mul_assoc Y Y X,← Matrix.mul_assoc X (Y*Y) X,
      Matrix.trace_mul_comm (X*(Y*Y)) X,← Matrix.mul_assoc]
  have hn := frame_trace_normSq E Z
  have he (k : Fin 8) : Matrix.trace (E.e k*Z)=Matrix.trace (X*Y*E.e k) := by
    exact frame_trace_cycle E i j k
  simp_rw [he,Complex.normSq_apply] at hn
  rw [ht,show Matrix.trace Z=(r:ℂ) from hr] at hn
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,add_zero] at hn
  change (∑ k : Fin 8,(frameD E i j k*frameD E i j k+frameF E i j k*frameF E i j k))=p-r*r/3 at hn
  have hq := frame_trace_parseval E Z Z
  simp_rw [he] at hq
  rw [show Matrix.trace Z=(r:ℂ) from hr] at hq
  have hdiv : (((r:ℂ)*(r:ℂ))/3).re=r*r/3 := by
    norm_num [Complex.div_re,Complex.normSq_apply]
  -- Re-express the real part before splitting complex division.
  have hqr' := congrArg Complex.re hq
  simp only [Complex.re_sum,Complex.sub_re,hdiv,Complex.mul_re] at hqr'
  change (∑ k : Fin 8,(frameD E i j k*frameD E i j k-frameF E i j k*frameF E i j k))=q-r*r/3 at hqr'
  have hpol := polarized_quartic_trace X Y (E.traceless i) (E.traceless j)
  rw [hxx,hyy,hr] at hpol
  have hpolR := congrArg Complex.re hpol
  have hpq : 4*p+2*q=1+2*r^2 := by
    simpa [p,q,Complex.add_re,Complex.mul_re,← Complex.ofReal_pow,Complex.ofReal_re,
      Complex.ofReal_im] using hpolR
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← pow_two] at hn hqr'
  linarith only [hn,hqr',hpq]

end QutritWernerHolevo

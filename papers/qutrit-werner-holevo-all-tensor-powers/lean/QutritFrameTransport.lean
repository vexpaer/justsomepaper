import QutritFramePair
import QutritSymmetricSum
import QutritAdjoint

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def frameCoord (E : HermFrame) (a i : Fin 8) : ℝ :=
  (Matrix.trace (orthoHerm a*E.e i)).re

theorem frameCoord_complex (E : HermFrame) (a i : Fin 8) :
    (frameCoord E a i:ℂ)=Matrix.trace (orthoHerm a*E.e i) := by
  let z := Matrix.trace (orthoHerm a*E.e i)
  have h := herm_trace_real (orthoHerm a) (E.e i) (orthoHerm_hermitian a) (E.herm i)
  change star z=z at h
  have hi := congrArg Complex.im h
  simp [Complex.star_def] at hi
  change (z.re:ℂ)=z
  apply Complex.ext <;> simp <;> linarith

theorem frame_expand (E : HermFrame) (i : Fin 8) :
    E.e i=∑ a : Fin 8,(frameCoord E a i:ℂ) • orthoHerm a := by
  simpa only [frameCoord_complex] using orthoHerm_reconstruct (E.e i) (E.traceless i)

theorem frameCoord_cols (E : HermFrame) (i j : Fin 8) :
    (∑ a : Fin 8,frameCoord E a i*frameCoord E a j)=if i=j then 1 else 0 := by
  have h := E.ortho i j
  rw [frame_expand E i,frame_expand E j,trace_ortho_expansion] at h
  by_cases hij : i=j
  · simp [hij] at h ⊢
    exact_mod_cast h
  · simp [hij] at h ⊢
    exact_mod_cast h

theorem frameCoord_rows (E : HermFrame) (a b : Fin 8) :
    (∑ i : Fin 8,frameCoord E a i*frameCoord E b i)=if a=b then 1 else 0 := by
  have h := frame_trace_parseval E (orthoHerm a) (orthoHerm b)
  rw [orthoHerm_traceless a,orthoHerm_traceless b,orthoHerm_trace_pair,zero_mul,zero_div,sub_zero] at h
  have he (i k : Fin 8) : Matrix.trace (E.e i*orthoHerm k)=(frameCoord E k i:ℂ) := by
    rw [Matrix.trace_mul_comm,frameCoord_complex]
  simp_rw [he] at h
  by_cases hab : a=b
  · simp [hab] at h ⊢
    exact_mod_cast h
  · simp [hab] at h ⊢
    exact_mod_cast h

noncomputable def frameRawCoord (E : HermFrame) (a i : Fin 8) : ℝ :=
  normWeight a*frameCoord E a i

theorem frame_expand_raw (E : HermFrame) (i : Fin 8) :
    E.e i=∑ a : Fin 8,(frameRawCoord E a i:ℂ) • hermBasis a := by
  rw [frame_expand E i]
  apply Finset.sum_congr rfl
  intro a _
  simp only [frameRawCoord,orthoHerm,normWeight,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    smul_smul,Complex.ofReal_mul,mul_comm]
  rfl

theorem frameRawCoord_cols (E : HermFrame) (i j : Fin 8) :
    (∑ a : Fin 8,(g a.val:ℝ)*frameRawCoord E a i*frameRawCoord E a j)=
      if i=j then 1 else 0 := by
  rw [← frameCoord_cols E i j]
  apply Finset.sum_congr rfl
  intro a _
  have h : (g a.val:ℝ)*normWeight a^2=1 := by
    rw [normWeight_sq,mul_inv_cancel₀ (ne_of_gt (hermWeight_pos a))]
  unfold frameRawCoord
  calc
    _ = ((g a.val:ℝ)*normWeight a^2)*(frameCoord E a i*frameCoord E a j) := by ring
    _ = _ := by rw [h,one_mul]

noncomputable def frameRawSym (E : HermFrame) (w : Fin 8 → ℝ) (a c : Fin 8) : ℝ :=
  ∑ i : Fin 8,w i*frameRawCoord E a i*frameRawCoord E c i

theorem frameRawSym_symmetric (E : HermFrame) (w : Fin 8 → ℝ) (a c : Fin 8) :
    frameRawSym E w a c=frameRawSym E w c a := by
  unfold frameRawSym
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem frameRawSym_trace (E : HermFrame) (w : Fin 8 → ℝ) :
    (∑ a : Fin 8,(g a.val:ℝ)*frameRawSym E w a a)=∑ i : Fin 8,w i := by
  unfold frameRawSym
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = w i*∑ a : Fin 8,(g a.val:ℝ)*frameRawCoord E a i*frameRawCoord E a i := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [frameRawCoord_cols,if_pos rfl,mul_one]

/-- Finite weighted Frobenius norm of the transported diagonal form. -/
theorem frameRawSym_norm (E : HermFrame) (w : Fin 8 → ℝ) :
    (∑ a : Fin 8,∑ c : Fin 8,(g a.val:ℝ)*(g c.val:ℝ)*frameRawSym E w a c^2)=
      ∑ i : Fin 8,w i^2 := by
  let A := frameRawCoord E
  let G := fun a : Fin 8 => (g a.val:ℝ)
  let F := fun a c i j : Fin 8 => G a*G c*(w i*A a i*A c i)*(w j*A a j*A c j)
  calc
    _ = ∑ a : Fin 8,∑ c : Fin 8,∑ i : Fin 8,∑ j : Fin 8,F a c i j := by
      unfold frameRawSym
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      dsimp [F]
      ring
    _ = ∑ i : Fin 8,∑ j : Fin 8,∑ a : Fin 8,∑ c : Fin 8,F a c i j := by
      calc
        _ = ∑ a : Fin 8,∑ i : Fin 8,∑ c : Fin 8,∑ j : Fin 8,F a c i j := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
        _ = ∑ i : Fin 8,∑ a : Fin 8,∑ c : Fin 8,∑ j : Fin 8,F a c i j := Finset.sum_comm
        _ = ∑ i : Fin 8,∑ a : Fin 8,∑ j : Fin 8,∑ c : Fin 8,F a c i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ i : Fin 8,∑ j : Fin 8,w i*w j*
        (∑ a : Fin 8,G a*A a i*A a j)*(∑ c : Fin 8,G c*A c i*A c j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      dsimp [F]
      ring
    _ = _ := by
      dsimp only [A,G]
      simp_rw [frameRawCoord_cols]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_ite,pow_two]

/-- Contraction of imaginary trace coefficients against a complete
Hermitian basis is independent of which orthonormal basis is used. -/
theorem frame_imag_pair_independent (E : HermFrame) (Z W : H3) :
    (∑ k : Fin 8,(Matrix.trace (E.e k*Z)).im*(Matrix.trace (E.e k*W)).im)=
      ∑ k : Fin 8,(Matrix.trace (orthoHerm k*Z)).im*(Matrix.trace (orthoHerm k*W)).im := by
  have hp := frame_trace_parseval E Z W
  have hq := frame_trace_parseval standardHermFrame Z W
  have hp' := frame_trace_parseval E Z Wᴴ
  have hq' := frame_trace_parseval standardHermFrame Z Wᴴ
  have h1 := congrArg Complex.re (hp.trans hq.symm)
  have h2 := congrArg Complex.re (hp'.trans hq'.symm)
  simp only [Complex.re_sum,Complex.mul_re,standardHermFrame] at h1
  simp_rw [← frame_trace_star E W,← frame_trace_star standardHermFrame W] at h2
  simp only [Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.conj_re,
    Complex.conj_im,mul_neg,sub_neg_eq_add,standardHermFrame] at h2
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at h1 h2
  linarith only [h1,h2]

theorem frameF_pair_raw (E : HermFrame) (i j : Fin 8) :
    (∑ k : Fin 8,frameF E i j k^2)=
      ∑ k : Fin 8,(Matrix.trace (hermBasis k*(E.e i*E.e j))).im^2/(g k.val:ℝ) := by
  unfold frameF
  have h := frame_imag_pair_independent E (E.e i*E.e j) (E.e i*E.e j)
  have h' : (∑ k : Fin 8,(Matrix.trace (E.e i*E.e j*E.e k)).im^2)=
      ∑ k : Fin 8,(Matrix.trace (orthoHerm k*(E.e i*E.e j))).im^2 := by
    calc
      _ = ∑ k : Fin 8,(Matrix.trace (E.e k*(E.e i*E.e j))).im*
            (Matrix.trace (E.e k*(E.e i*E.e j))).im := by
        apply Finset.sum_congr rfl; intro k _
        rw [pow_two,Matrix.trace_mul_comm (E.e i*E.e j) (E.e k)]
      _ = _ := by
        rw [h]
        apply Finset.sum_congr rfl; intro k _
        rw [pow_two]
  rw [h']
  apply Finset.sum_congr rfl
  intro k _
  unfold orthoHerm
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [mul_pow, inv_pow, Real.sq_sqrt (hermWeight_pos k).le, div_eq_mul_inv]
  ring

end QutritWernerHolevo

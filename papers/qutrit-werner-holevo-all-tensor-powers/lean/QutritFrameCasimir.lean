import QutritFrameTransport
import QutritMoment
import QutritParity

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem frameF_raw_expand (E : HermFrame) (i j k : Fin 8) :
    (Matrix.trace (hermBasis k*(E.e i*E.e j))).im=
      ∑ a : Fin 8,∑ b : Fin 8,frameRawCoord E a i*frameRawCoord E b j*
        (Matrix.trace (hermBasis a*hermBasis b*hermBasis k)).im := by
  rw [Matrix.trace_mul_comm,frame_expand_raw E i,frame_expand_raw E j]
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

noncomputable def framePairP (E : HermFrame) : MomMatrix :=
  fun i j => ∑ k : Fin 8,frameF E i j k^2

/-- Exchange two blocks of finite sums without changing index order inside
either block. This avoids any numerical expansion of the unknown entries. -/
theorem sum_pair_blocks {A B C R : Type*} [Fintype A] [Fintype B]
    [Fintype C] [AddCommMonoid R] (F : A → A → B → B → C → R) :
    (∑ i : A,∑ j : A,∑ a : B,∑ b : B,∑ k : C,F i j a b k)=
      ∑ a : B,∑ b : B,∑ k : C,∑ i : A,∑ j : A,F i j a b k := by
  have h : (∑ p : A × A,∑ q : B × B × C,F p.1 p.2 q.1 q.2.1 q.2.2)=
    ∑ q : B × B × C,∑ p : A × A,F p.1 p.2 q.1 q.2.1 q.2.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- Pull back the imaginary trace quadratic form under a general real
orthonormal frame, using genuine matrix trace coefficients. -/
theorem framePairP_transport (E : HermFrame) (w : MomVec) :
    momPair (framePairP E) w w=
      ∑ a : Fin 8,∑ c : Fin 8,∑ b : Fin 8,∑ d : Fin 8,
        frameRawSym E w a c*frameRawSym E w b d*traceKernel a b c d := by
  let A := frameRawCoord E
  let J := fun a b k : Fin 8 => (Matrix.trace (hermBasis a*hermBasis b*hermBasis k)).im
  let Q := fun (i j : Fin 8) (p q : Fin 8 × Fin 8) (k : Fin 8) =>
    w i*w j*A p.1 i*A p.2 j*A q.1 i*A q.2 j*J p.1 p.2 k*J q.1 q.2 k/(g k.val:ℝ)
  have hL : momPair (framePairP E) w w=
      ∑ i : Fin 8,∑ j : Fin 8,∑ p : Fin 8 × Fin 8,∑ q : Fin 8 × Fin 8,∑ k : Fin 8,Q i j p q k := by
    unfold momPair framePairP
    simp_rw [frameF_pair_raw,frameF_raw_expand]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ k : Fin 8,∑ p : Fin 8 × Fin 8,∑ q : Fin 8 × Fin 8,Q i j p q k := by
        simp only [Fintype.sum_prod_type,pow_two,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        dsimp [Q,A,J]
        ring
      _ = ∑ p : Fin 8 × Fin 8,∑ q : Fin 8 × Fin 8,∑ k : Fin 8,Q i j p q k := by
        calc
          _ = ∑ p : Fin 8 × Fin 8,∑ k : Fin 8,∑ q : Fin 8 × Fin 8,Q i j p q k := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro p _
            exact Finset.sum_comm
  rw [hL,sum_pair_blocks]
  have hfac (p q : Fin 8 × Fin 8) (k : Fin 8) :
      (∑ i : Fin 8,∑ j : Fin 8,Q i j p q k)=
        frameRawSym E w p.1 q.1*frameRawSym E w p.2 q.2*
          (J p.1 p.2 k*J q.1 q.2 k/(g k.val:ℝ)) := by
    unfold frameRawSym
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Q,A,J]
    ring
  simp_rw [hfac,← Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  let F := fun a b c d : Fin 8 =>
    frameRawSym E w a c*frameRawSym E w b d*
      (∑ k : Fin 8,J a b k*J c d k/(g k.val:ℝ))
  change (∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,∑ d : Fin 8,F a b c d)=_
  calc
    _ = ∑ a : Fin 8,∑ c : Fin 8,∑ b : Fin 8,∑ d : Fin 8,F a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := rfl

/-- The actual zero-sum pair marginal bound in every Hermitian frame. -/
theorem framePairP_casimir (E : HermFrame) (w : MomVec)
    (hw : ∑ i : Fin 8,w i=0) :
    momPair (framePairP E) w w≤(3/4)*∑ i : Fin 8,w i^2 := by
  rw [framePairP_transport,← frameRawSym_norm E w]
  exact trace_casimir_full_matrix (frameRawSym E w) (frameRawSym_symmetric E w)
    (by rw [frameRawSym_trace,hw])

noncomputable def frameDWeight (E : HermFrame) : MomTensor :=
  fun i j k => frameD E i j k^2/(20/3)
noncomputable def frameFWeight (E : HermFrame) : MomTensor :=
  fun i j k => frameF E i j k^2/12

theorem frameDWeight_pair (E : HermFrame) (i j : Fin 8) :
    (∑ k : Fin 8,frameDWeight E i j k)=1/40-framePairP E i j/20 := by
  have h := frameDF_pair_relation E i j
  unfold frameDWeight framePairP
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  norm_num
  linarith only [h]

theorem frameFWeight_pair (E : HermFrame) (i j : Fin 8) :
    (∑ k : Fin 8,frameFWeight E i j k)=framePairP E i j/12 := by
  unfold frameFWeight framePairP
  simp only [div_eq_mul_inv,Finset.sum_mul]

end QutritWernerHolevo

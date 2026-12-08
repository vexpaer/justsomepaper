import QutritLie
import QutritInvariant
import QutritUnitary

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev LieBilinear := LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] ℂ

def bracketLin : LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] LieMatrix where
  toFun A := {
    toFun B := A*B-B*A
    map_add' B C := by simp only [Matrix.mul_add,Matrix.add_mul]; abel
    map_smul' r B := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,smul_sub] }
  map_add' A B := by
    ext C i j
    simp only [LinearMap.add_apply,Matrix.add_apply]
    change ((A+B)*C-C*(A+B)) i j=(A*C-C*A) i j+(B*C-C*B) i j
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.add_apply,Matrix.sub_apply]
    ring
  map_smul' r A := by
    ext B i j
    change ((r • A)*B-B*(r • A)) i j=(r • (A*B-B*A)) i j
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem bracketLin_apply (A B : LieMatrix) : bracketLin A B=A*B-B*A := rfl

theorem bracketLin_antisymmetric (A B : LieMatrix) :
    bracketLin A B= -bracketLin B A := by simp [bracketLin_apply,neg_sub]

theorem bracketLin_trace (A B : LieMatrix) : Matrix.trace (bracketLin A B)=0 := by
  rw [bracketLin_apply,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem bracketLin_conj (U : U3) (A B : LieMatrix) :
    bracketLin (u3Conj U A) (u3Conj U B)=u3Conj U (bracketLin A B) := by
  rw [bracketLin_apply,bracketLin_apply,← u3Conj_mul,← u3Conj_mul]
  simp only [u3Conj,Matrix.mul_sub,Matrix.sub_mul]

def bracketLeftIndex (i : Fin 8) : Fin 8 := ![4,2,1,5,0,3,0,2] i
def bracketRightIndex (i : Fin 8) : Fin 8 := ![3,5,4,0,2,1,1,3] i

theorem slBasisC_traceless (i : Fin 8) : Matrix.trace (slBasisC i)=0 := by
  fin_cases i <;> norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_three,slBasisC,slBasisEntry]

/-- Explicit commutator spanning certificate for all eight traceless
basis elements. -/
theorem slBasisC_bracket (i : Fin 8) :
    bracketLin (slBasisC (bracketLeftIndex i)) (slBasisC (bracketRightIndex i))=slBasisC i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [bracketLeftIndex,bracketRightIndex,bracketLin_apply,slBasisC,slBasisEntry,
      Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_three]

def BilinConjInvariant (L : LieBilinear) : Prop :=
  ∀ U : U3, ∀ A B : LieMatrix, L (u3Conj U A) (u3Conj U B)=L A B

def bracketCubic (L : LieBilinear) : LieCubic where
  toFun A := {
    toFun B := (L A).comp (bracketLin B)
    map_add' B C := by
      ext D
      change L A (bracketLin (B+C) D)=L A (bracketLin B D)+L A (bracketLin C D)
      simp
    map_smul' r B := by
      ext D
      change L A (bracketLin (r • B) D)=r • L A (bracketLin B D)
      simp }
  map_add' A B := by
    ext C D
    change L (A+B) (bracketLin C D)=L A (bracketLin C D)+L B (bracketLin C D)
    simp
  map_smul' r A := by
    ext C D
    change L (r • A) (bracketLin C D)=r • L A (bracketLin C D)
    simp

theorem bracketCubic_apply (L : LieBilinear) (A B C : LieMatrix) :
    bracketCubic L A B C=L A (bracketLin B C) := rfl

theorem bracketCubic_invariant (L : LieBilinear) (hL : BilinConjInvariant L) :
    UnitConjInvariant (bracketCubic L) := by
  intro U A B C
  change L (u3Conj U A) (bracketLin (u3Conj U B) (u3Conj U C))=L A (bracketLin B C)
  rw [bracketLin_conj,hL]

/-- Invariant bilinear forms on the actual traceless matrix space are
scalar multiples of the trace pairing. Derive this from the already
proved cubic classification and the explicit commutator spanning set. -/
theorem unitConj_bilinear_traceless (L : LieBilinear) (hL : BilinConjInvariant L) :
    ∃ c : ℂ, ∀ A B : LieMatrix, Matrix.trace A=0 → Matrix.trace B=0 →
      L A B=c*Matrix.trace (A*B) := by
  let T := bracketCubic L
  let c := T (slBasisC 0) (slBasisC 2) (slBasisC 5)
  let d := T (slBasisC 0) (slBasisC 5) (slBasisC 2)
  have hcd : d= -c := by
    dsimp [d,c,T]
    rw [bracketCubic_apply,bracketCubic_apply,bracketLin_antisymmetric (slBasisC 5) (slBasisC 2),map_neg]
  have hinv := unitConj_infinitesimal T (bracketCubic_invariant L hL)
  refine ⟨c,?_⟩
  intro A B hA hB
  have hbr (X Y : LieMatrix) (hX : Matrix.trace X=0) (hY : Matrix.trace Y=0) :
      L A (bracketLin X Y)=c*Matrix.trace (A*bracketLin X Y) := by
    have h := sl_matrix_invariant_traceless T hinv A X Y hA hX hY
    change L A (bracketLin X Y)=Matrix.trace (A*X*Y)*c+Matrix.trace (A*Y*X)*d at h
    rw [hcd] at h
    rw [h,bracketLin_apply,Matrix.mul_sub,Matrix.trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
    ring
  have hb (i : Fin 8) : L A (slBasisC i)=c*Matrix.trace (A*slBasisC i) := by
    have h := hbr (slBasisC (bracketLeftIndex i)) (slBasisC (bracketRightIndex i))
      (slBasisC_traceless _) (slBasisC_traceless _)
    rwa [slBasisC_bracket i] at h
  rw [sl_basis_reconstruct B hB]
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.mul_sum,Matrix.trace_sum,
    Matrix.mul_smul,Matrix.trace_smul,Finset.mul_sum,hb]
  apply Finset.sum_congr rfl
  intro i _
  ring

def LinConjInvariant (L : LieMatrix →ₗ[ℂ] ℂ) : Prop :=
  ∀ U : U3, ∀ A : LieMatrix, L (u3Conj U A)=L A

def bracketBilinear (L : LieMatrix →ₗ[ℂ] ℂ) : LieBilinear where
  toFun A := L.comp (bracketLin A)
  map_add' A B := by
    ext C
    change L (bracketLin (A+B) C)=L (bracketLin A C)+L (bracketLin B C)
    simp
  map_smul' r A := by
    ext C
    change L (bracketLin (r • A) C)=r • L (bracketLin A C)
    simp

theorem bracketBilinear_apply (L : LieMatrix →ₗ[ℂ] ℂ) (A B : LieMatrix) :
    bracketBilinear L A B=L (bracketLin A B) := rfl

theorem unitConj_linear_traceless (L : LieMatrix →ₗ[ℂ] ℂ) (hL : LinConjInvariant L)
    (A : LieMatrix) (hA : Matrix.trace A=0) : L A=0 := by
  have hInv : BilinConjInvariant (bracketBilinear L) := by
    intro U X Y
    simp only [bracketBilinear_apply,bracketLin_conj]
    exact hL U _
  obtain ⟨c,hc⟩ := unitConj_bilinear_traceless (bracketBilinear L) hInv
  have hzero : c=0 := by
    have h := hc (slBasisC 6) (slBasisC 6) (slBasisC_traceless _) (slBasisC_traceless _)
    change L (bracketLin (slBasisC 6) (slBasisC 6))=c*Matrix.trace (slBasisC 6*slBasisC 6) at h
    have htr : Matrix.trace (slBasisC 6*slBasisC 6)=2 := by
      norm_num [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,slBasisC,slBasisEntry]
    rw [bracketLin_apply,sub_self,map_zero,htr] at h
    linear_combination -h/2
  have hb (i : Fin 8) : L (slBasisC i)=0 := by
    have h := hc (slBasisC (bracketLeftIndex i)) (slBasisC (bracketRightIndex i))
      (slBasisC_traceless _) (slBasisC_traceless _)
    rw [bracketBilinear_apply,slBasisC_bracket i,hzero,zero_mul] at h
    exact h
  rw [sl_basis_reconstruct A hA,map_sum]
  simp [map_smul,hb]

end QutritWernerHolevo

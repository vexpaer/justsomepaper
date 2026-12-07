import QutritHaar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

abbrev U3Matrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev U3 := Matrix.unitaryGroup (Fin 3) ℂ

/-- The actual compact qutrit unitary group. We use its conjugation action
rather than the special unitary group; scalar phases cancel in conjugation. -/
theorem u3_isCompact : IsCompact (unitary U3Matrix : Set U3Matrix) := by
  apply (isCompact_closedBall (0:U3Matrix) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary hU]

noncomputable instance u3Compact : CompactSpace U3 :=
  isCompact_iff_compactSpace.mp u3_isCompact

instance u3Measurable : MeasurableSpace U3 := borel U3
instance u3Borel : BorelSpace U3 := ⟨rfl⟩

noncomputable def u3Haar : Measure U3 :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U3)

instance u3HaarProbability : IsProbabilityMeasure u3Haar where
  measure_univ := by
    unfold u3Haar
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts U3)))

instance u3HaarRegular : u3Haar.Regular := by unfold u3Haar; infer_instance
instance u3HaarIsHaar : u3Haar.IsHaarMeasure := by unfold u3Haar; infer_instance
instance u3HaarLeft : u3Haar.IsMulLeftInvariant := by unfold u3Haar; infer_instance
instance u3HaarInv : u3Haar.IsInvInvariant := by infer_instance

theorem u3Haar_integral_one : (∫ _ : U3, (1:ℝ) ∂u3Haar)=1 := by simp

theorem u3Haar_integrable_continuous (f : U3 → ℝ) (hf : Continuous f) :
    Integrable f u3Haar := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem u3_left_unitary (U : U3) : (U:U3Matrix)*(U:U3Matrix)ᴴ=1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

theorem u3_right_unitary (U : U3) : (U:U3Matrix)ᴴ*(U:U3Matrix)=1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

def u3Conj (U : U3) (A : U3Matrix) : U3Matrix :=
  (U:U3Matrix)*A*(U:U3Matrix)ᴴ

theorem u3Conj_trace (U : U3) (A : U3Matrix) :
    Matrix.trace (u3Conj U A)=Matrix.trace A := by
  unfold u3Conj
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,u3_right_unitary,Matrix.one_mul]

theorem u3Conj_mul (U : U3) (A B : U3Matrix) :
    u3Conj U (A*B)=u3Conj U A*u3Conj U B := by
  unfold u3Conj
  calc
    _ = (U:U3Matrix)*A*B*(U:U3Matrix)ᴴ := by rw [Matrix.mul_assoc]
    _ = (U:U3Matrix)*A*((U:U3Matrix)ᴴ*(U:U3Matrix))*B*(U:U3Matrix)ᴴ := by
      rw [u3_right_unitary,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem u3Conj_adjoint (U : U3) (A : U3Matrix) :
    (u3Conj U A)ᴴ=u3Conj U Aᴴ := by
  unfold u3Conj
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem u3Conj_comp (U V : U3) (A : U3Matrix) :
    u3Conj (U*V) A=u3Conj U (u3Conj V A) := by
  unfold u3Conj
  change ((U:U3Matrix)*(V:U3Matrix))*A*((U:U3Matrix)*(V:U3Matrix))ᴴ=_
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem u3Conj_one (A : U3Matrix) : u3Conj 1 A=A := by simp [u3Conj]

theorem u3Conj_add (U : U3) (A B : U3Matrix) :
    u3Conj U (A+B)=u3Conj U A+u3Conj U B := by
  simp [u3Conj,Matrix.mul_add,Matrix.add_mul]

theorem u3Conj_smul (U : U3) (r : ℂ) (A : U3Matrix) :
    u3Conj U (r • A)=r • u3Conj U A := by
  simp [u3Conj,Matrix.mul_smul,Matrix.smul_mul]

theorem u3Conj_continuous (A : U3Matrix) :
    Continuous (fun U : U3 => u3Conj U A) := by
  unfold u3Conj
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star

theorem u3Conj_trace_pair (U : U3) (A B : U3Matrix) :
    Matrix.trace (u3Conj U A*u3Conj U B)=Matrix.trace (A*B) := by
  rw [← u3Conj_mul,u3Conj_trace]

theorem u3Conj_trace_triple (U : U3) (A B C : U3Matrix) :
    Matrix.trace (u3Conj U A*u3Conj U B*u3Conj U C)=Matrix.trace (A*B*C) := by
  rw [← u3Conj_mul,← u3Conj_mul,u3Conj_trace]

end QutritWernerHolevo

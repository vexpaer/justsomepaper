import QutritCore

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

section HaarProjection

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [MeasurableInv G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure G) [IsProbabilityMeasure μ]
variable [Measure.IsMulLeftInvariant μ] [Measure.IsInvInvariant μ]

theorem integrable_real_finSum {κ : Type*} (s : Finset κ) (f : κ → G → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun g => ∑ k ∈ s, f k g) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem integral_real_finSum {κ : Type*} (s : Finset κ) (f : κ → G → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ g, ∑ k ∈ s, f k g ∂μ) = ∑ k ∈ s, ∫ g, f k g ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hkint := hf k (Finset.mem_insert_self _ _)
    have hsint := integrable_real_finSum μ s f
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [integral_add hkint hsint,ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

noncomputable def haarAverage (ρ : G →* Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ g, ρ g i j ∂μ

def RepFixed (ρ : G →* Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  ∀ g : G, ρ g *ᵥ v=v

/-- Haar averaging is fixed under left multiplication by the actual
matrix representation, proved by entrywise integration. -/
theorem haarAverage_left (ρ : G →* Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun g => ρ g i j) μ) (h : G) :
    ρ h * haarAverage μ ρ=haarAverage μ ρ := by
  ext i j
  change (∑ k : ι, ρ h i k * ∫ g, ρ g k j ∂μ) = ∫ g, ρ g i j ∂μ
  simp_rw [← integral_const_mul]
  rw [← integral_real_finSum μ Finset.univ
    (fun k g => ρ h i k*ρ g k j) (fun k _ => (hInt k j).const_mul _)]
  change (∫ g, (ρ h * ρ g) i j ∂μ)=_
  simp only [← map_mul]
  exact integral_mul_left_eq_self (fun g => ρ g i j) h

theorem haarAverage_fixed (ρ : G →* Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun g => ρ g i j) μ)
    (v : ι → ℝ) (hv : RepFixed ρ v) :
    haarAverage μ ρ *ᵥ v=v := by
  funext i
  change (∑ j : ι, (∫ g, ρ g i j ∂μ)*v j)=v i
  simp_rw [← integral_mul_const]
  rw [← integral_real_finSum μ Finset.univ
    (fun j g => ρ g i j*v j) (fun j _ => (hInt i j).mul_const _)]
  have he : (fun g : G => ∑ j : ι, ρ g i j*v j)=fun _ => v i := by
    funext g
    exact congrFun (hv g) i
  rw [he]
  simp

theorem haarAverage_column_fixed (ρ : G →* Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun g => ρ g i j) μ) (j : ι) :
    RepFixed ρ (fun i => haarAverage μ ρ i j) := by
  intro h
  funext i
  exact congrArg (fun A : Matrix ι ι ℝ => A i j) (haarAverage_left μ ρ hInt h)

/-- Orthogonal representations make the Haar average symmetric, using
inversion invariance of Haar measure. -/
theorem haarAverage_symmetric (ρ : G →* Matrix ι ι ℝ)
    (hInv : ∀ g, ρ g⁻¹=(ρ g)ᵀ) :
    (haarAverage μ ρ)ᵀ=haarAverage μ ρ := by
  ext i j
  change (∫ g, ρ g j i ∂μ)=∫ g, ρ g i j ∂μ
  calc
    _ = ∫ g, ρ g⁻¹ i j ∂μ := by simp only [hInv,Matrix.transpose_apply]
    _ = _ := integral_inv_eq_self (fun g => ρ g i j) μ

/-- Entrywise orthogonal projection formula for a two-dimensional fixed
space, with no assumption about irreducibility of other summands. -/
theorem haarAverage_two_invariants (ρ : G →* Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun g => ρ g i j) μ)
    (hInv : ∀ g, ρ g⁻¹=(ρ g)ᵀ)
    (d f : ι → ℝ) (hd : RepFixed ρ d) (hf : RepFixed ρ f)
    (hdd : d ⬝ᵥ d=1) (hff : f ⬝ᵥ f=1) (hdf : d ⬝ᵥ f=0)
    (hspan : ∀ v : ι → ℝ, RepFixed ρ v →
      ∃ a b : ℝ, ∀ i, v i=a*d i+b*f i) :
    ∀ i j, haarAverage μ ρ i j=d i*d j+f i*f j := by
  intro i j
  let A := haarAverage μ ρ
  have hA : Aᵀ=A := haarAverage_symmetric μ ρ hInv
  have hAd : A *ᵥ d=d := haarAverage_fixed μ ρ hInt d hd
  have hAf : A *ᵥ f=f := haarAverage_fixed μ ρ hInt f hf
  obtain ⟨a,b,hab⟩ := hspan (fun i => A i j) (haarAverage_column_fixed μ ρ hInt j)
  have hfd : f ⬝ᵥ d=0 := by rw [dotProduct_comm,hdf]
  have hsym (i j : ι) : A i j=A j i := by
    exact (congrArg (fun B : Matrix ι ι ℝ => B j i) hA)
  have hdot (w : ι → ℝ) (hw : A *ᵥ w=w) :
      ∑ k : ι, w k * A k j=w j := by
    have h := congrFun hw j
    change (∑ k : ι, A j k*w k)=w j at h
    calc
      _ = ∑ k : ι, A j k*w k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hsym k j,mul_comm]
      _ = _ := h
  have he (w : ι → ℝ) :
      (∑ k : ι, w k*A k j)=a*(w ⬝ᵥ d)+b*(w ⬝ᵥ f) := by
    simp_rw [hab]
    simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have ha := hdot d hAd
  have hb := hdot f hAf
  rw [he,hdd,hdf,mul_one,mul_zero,add_zero] at ha
  rw [he,hfd,hff,mul_zero,mul_one,zero_add] at hb
  change A i j=_
  rw [hab,ha,hb]
  ring

end HaarProjection

end QutritWernerHolevo

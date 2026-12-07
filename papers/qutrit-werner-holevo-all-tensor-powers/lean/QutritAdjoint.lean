import QutritUnitary
import QutritHermitian

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

noncomputable def adjEntry (U : U3) (i j : Fin 8) : ℝ :=
  (Matrix.trace (orthoHerm i*u3Conj U (orthoHerm j))).re

theorem adjEntry_complex (U : U3) (i j : Fin 8) :
    (adjEntry U i j:ℂ)=Matrix.trace (orthoHerm i*u3Conj U (orthoHerm j)) := by
  let z := Matrix.trace (orthoHerm i*u3Conj U (orthoHerm j))
  have h := herm_trace_real (orthoHerm i) (u3Conj U (orthoHerm j))
    (orthoHerm_hermitian i) (by rw [u3Conj_adjoint,orthoHerm_hermitian])
  change star z=z at h
  have hi := congrArg Complex.im h
  simp [Complex.star_def] at hi
  change (z.re:ℂ)=z
  apply Complex.ext <;> simp <;> linarith

theorem adjEntry_expand (U : U3) (j : Fin 8) :
    u3Conj U (orthoHerm j)=∑ i : Fin 8, (adjEntry U i j:ℂ) • orthoHerm i := by
  have ht : Matrix.trace (u3Conj U (orthoHerm j))=0 := by
    rw [u3Conj_trace,orthoHerm_traceless]
  have h := orthoHerm_reconstruct _ ht
  simpa only [adjEntry_complex] using h

theorem u3Conj_sum {ι : Type*} (s : Finset ι) (U : U3) (f : ι → U3Matrix) :
    u3Conj U (∑ i ∈ s, f i)=∑ i ∈ s, u3Conj U (f i) := by
  simp only [u3Conj,Matrix.mul_sum,Matrix.sum_mul]

theorem trace_mul_ortho_sum {ι : Type*} (s : Finset ι) (A : H3) (f : ι → H3) :
    Matrix.trace (A*(∑ i ∈ s, f i))=∑ i ∈ s, Matrix.trace (A*f i) := by
  rw [Matrix.mul_sum,Matrix.trace_sum]

theorem adjEntry_one (i j : Fin 8) :
    adjEntry 1 i j=if i=j then 1 else 0 := by
  rw [adjEntry,u3Conj_one,orthoHerm_trace_pair]
  split <;> simp

theorem adjEntry_mul (U V : U3) (i j : Fin 8) :
    adjEntry (U*V) i j=∑ k : Fin 8, adjEntry U i k*adjEntry V k j := by
  have h : (adjEntry (U*V) i j:ℂ)=
      ∑ k : Fin 8, (adjEntry U i k:ℂ)*(adjEntry V k j:ℂ) := by
    rw [adjEntry_complex,u3Conj_comp,adjEntry_expand V j,u3Conj_sum]
    simp only [u3Conj_smul,trace_mul_ortho_sum,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,← adjEntry_complex]
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact_mod_cast h

/-- Genuine real adjoint representation of the compact qutrit group,
in the explicit orthonormal traceless Hermitian basis. -/
noncomputable def adjRep : U3 →* Matrix (Fin 8) (Fin 8) ℝ where
  toFun U := adjEntry U
  map_one' := by ext i j; exact adjEntry_one i j
  map_mul' U V := by ext i j; exact adjEntry_mul U V i j

theorem adjRep_apply (U : U3) (i j : Fin 8) : adjRep U i j=adjEntry U i j := rfl

theorem trace_ortho_expansion (a b : Fin 8 → ℂ) :
    Matrix.trace ((∑ i : Fin 8, a i • orthoHerm i)*
      (∑ j : Fin 8, b j • orthoHerm j))=∑ i : Fin 8, a i*b i := by
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,orthoHerm_trace_pair]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  have he (j : Fin 8) : a i*(b j*(if i=j then (1:ℂ) else 0)) =
      if i=j then a i*b j else 0 := by
    by_cases h : i=j <;> simp [h]
  simp_rw [he]
  simp

theorem adjRep_transpose_mul (U : U3) : (adjRep U)ᵀ*adjRep U=1 := by
  ext i j
  have h := u3Conj_trace_pair U (orthoHerm i) (orthoHerm j)
  rw [adjEntry_expand U i,adjEntry_expand U j,trace_ortho_expansion,orthoHerm_trace_pair] at h
  change (∑ k : Fin 8, adjEntry U k i*adjEntry U k j)= (1 : Matrix (Fin 8) (Fin 8) ℝ) i j
  by_cases he : i=j
  · subst j
    simp only [if_pos rfl] at h
    rw [Matrix.one_apply_eq]
    exact_mod_cast h
  · simp [he] at h
    rw [Matrix.one_apply_ne he]
    exact_mod_cast h

theorem adjRep_inv (U : U3) : adjRep U⁻¹=(adjRep U)ᵀ := by
  calc
    _ = ((adjRep U)ᵀ*adjRep U)*adjRep U⁻¹ := by
      rw [adjRep_transpose_mul,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]

theorem adjEntry_continuous (i j : Fin 8) : Continuous (fun U : U3 => adjEntry U i j) := by
  unfold adjEntry
  have h := u3Conj_continuous (orthoHerm j)
  have hc : Continuous (fun U : U3 => orthoHerm i*u3Conj U (orthoHerm j)) :=
    continuous_const.mul h
  exact Complex.continuous_re.comp (by
    simp only [Matrix.trace,Matrix.diag]
    fun_prop)

theorem adjRep_integrable (i j : Fin 8) : Integrable (fun U : U3 => adjRep U i j) u3Haar :=
  u3Haar_integrable_continuous _ (adjEntry_continuous i j)

section TensorRep
variable {G : Type*} [Group G] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Tensoring matrix representations on genuine product coordinates. -/
noncomputable def productRep (ρ : G →* Matrix ι ι ℝ)
    (σ : G →* Matrix κ κ ℝ) : G →* Matrix (ι × κ) (ι × κ) ℝ where
  toFun g p q := ρ g p.1 q.1*σ g p.2 q.2
  map_one' := by
    ext p q
    rcases p with ⟨i,j⟩
    rcases q with ⟨a,b⟩
    simp only [map_one,Matrix.one_apply,Prod.mk.injEq]
    by_cases h : i=a <;> by_cases k : j=b <;> simp [h,k]
  map_mul' g h := by
    ext p q
    rcases p with ⟨i,j⟩
    rcases q with ⟨a,b⟩
    change (ρ (g*h) i a)*(σ (g*h) j b)=
      ∑ p : ι × κ, (ρ g i p.1*σ g j p.2)*(ρ h p.1 a*σ h p.2 b)
    simp only [map_mul,Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem productRep_apply (ρ : G →* Matrix ι ι ℝ) (σ : G →* Matrix κ κ ℝ)
    (g : G) (p q : ι × κ) :
    productRep ρ σ g p q=ρ g p.1 q.1*σ g p.2 q.2 := rfl

theorem productRep_inv (ρ : G →* Matrix ι ι ℝ) (σ : G →* Matrix κ κ ℝ)
    (hρ : ∀ g, ρ g⁻¹=(ρ g)ᵀ) (hσ : ∀ g, σ g⁻¹=(σ g)ᵀ) (g : G) :
    productRep ρ σ g⁻¹=(productRep ρ σ g)ᵀ := by
  ext p q
  simp only [productRep_apply,hρ,hσ,Matrix.transpose_apply]
end TensorRep

abbrev AdjPair := Fin 8 × Fin 8
abbrev AdjTriple := Fin 8 × (Fin 8 × Fin 8)
noncomputable def adjRep2 : U3 →* Matrix AdjPair AdjPair ℝ := productRep adjRep adjRep
noncomputable def adjRep3 : U3 →* Matrix AdjTriple AdjTriple ℝ := productRep adjRep adjRep2

theorem adjRep2_inv (U : U3) : adjRep2 U⁻¹=(adjRep2 U)ᵀ :=
  productRep_inv adjRep adjRep adjRep_inv adjRep_inv U

theorem adjRep3_inv (U : U3) : adjRep3 U⁻¹=(adjRep3 U)ᵀ :=
  productRep_inv adjRep adjRep2 adjRep_inv adjRep2_inv U

theorem adjRep2_integrable (p q : AdjPair) :
    Integrable (fun U : U3 => adjRep2 U p q) u3Haar := by
  apply u3Haar_integrable_continuous
  exact (adjEntry_continuous p.1 q.1).mul (adjEntry_continuous p.2 q.2)

theorem adjRep3_integrable (p q : AdjTriple) :
    Integrable (fun U : U3 => adjRep3 U p q) u3Haar := by
  apply u3Haar_integrable_continuous
  exact (adjEntry_continuous p.1 q.1).mul
    ((adjEntry_continuous p.2.1 q.2.1).mul (adjEntry_continuous p.2.2 q.2.2))

end QutritWernerHolevo

import ResidueGraph

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact square Cauchy equality for either the scale mode or the
quadratic-coordinate mode, with positive interlacing residues. -/
theorem even_cauchy_equality_modes {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j) :
    residueEnergy a d b c a b=chargeHessianForm a b a b ∧
    residueEnergy a d b c (fun i => (a i)^2) (fun j => (b j)^2)=
      chargeHessianForm a b (fun i => (a i)^2) (fun j => (b j)^2) := by
  let U := normalizedCauchy a d b c
  let C := evenCauchyDerivative a d b c
  have hu : Uᵀ*U=1 := normalizedCauchy_column_gram a d b c hd hc hb hdis 1 hcol hnorm
  have hv : U*Uᵀ=1 := normalizedCauchy_row_gram a d b c hd hc hb hdis 1 hcol hnorm
  have hC (i j : Fin n) : C i j*(a i-b j)= -U i j := by
    change normalizedCauchy a d b c i j/(b j-a i)*(a i-b j)= -normalizedCauchy a d b c i j
    field_simp [sub_ne_zero.mpr (hdis j i)] <;> ring
  have he (v w : Fin n → ℝ)
      (hK : (Uᵀ*displacementMatrix C v w)ᵀ=Uᵀ*displacementMatrix C v w) :
      residueEnergy a d b c v w=chargeHessianForm a b v w := by
    rw [even_charge_hessian_sos a d b c v w hd hc ha hb hdis hcol hnorm]
    rw [show 2*frobeniusSq (displacementMatrix C v w)-
      ((Uᵀ*displacementMatrix C v w)*(Uᵀ*displacementMatrix C v w)).trace=
      frobeniusSq (displacementMatrix C v w) from
        cauchy_matrix_equality_of_symmetric U (displacementMatrix C v w) hv hK]
    unfold residueEnergy
    rw [displacement_frobenius]
    simp_rw [show ∀ i j, (C i j)^2=d i*c j/(b j-a i)^4 from
      evenCauchyDerivative_sq a d b c hd hc]
  refine ⟨he a b ?_,he (fun i => (a i)^2) (fun j => (b j)^2) ?_⟩
  · apply scale_displacement_symmetric U C a b (fun _ => 1) hu
    intro i j
    simpa using hC i j
  · exact square_displacement_symmetric U C a b hu hC

/-- Rectangular odd charge data require a zero mask at the augmented
column; the scale vector is still an exact Cauchy equality mode. -/
theorem odd_cauchy_scale_equality {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) :
    oddResidueEnergy a d a b c b=oddChargeHessianForm a a b b := by
  let U := augmentedCauchy a d b c
  let C := oddCauchyDerivative a d b c
  let w := padDisplacement b
  let mask : Fin (n+1) → ℝ := Fin.lastCases 0 (fun _ => 1)
  have hu : Uᵀ*U=1 := augmentedCauchy_column_gram a d b c hd hc hb hdis hcol hnorm hsum
  have hv : U*Uᵀ=1 := augmentedCauchy_row_gram a d b c hd hc hb hdis hcol hnorm hsum
  have hC (i j : Fin (n+1)) : C i j*(a i-w j)= -U i j*mask j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [C,w,mask]
    · simp only [C,w,mask,U,oddDerivative_actual,padDisplacement_actual,
        Fin.lastCases_castSucc,augmentedCauchy_column_actual,mul_one]
      unfold rectangularDerivative
      field_simp [sub_ne_zero.mpr (hdis k i)] <;> ring
  have hK := scale_displacement_symmetric U C a w mask hu hC
  rw [odd_charge_hessian_sos a d a b c b hd hc ha hb hdis hcol hnorm hsum]
  rw [show 2*frobeniusSq (displacementMatrix C a w)-
      ((Uᵀ*displacementMatrix C a w)*(Uᵀ*displacementMatrix C a w)).trace=
      frobeniusSq (displacementMatrix C a w) from
        cauchy_matrix_equality_of_symmetric U (displacementMatrix C a w) hv hK]
  rw [displacement_frobenius]
  unfold oddResidueEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [C,w,oddDerivative_last,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,add_zero,
    oddDerivative_actual,padDisplacement_actual]
  simp_rw [rectangularDerivative_sq a d b c hd hc]

/-- The actual even equilibrium's scale and coordinate-square modes
saturate the graph-vs-Hessian comparison. -/
theorem actual_even_energy_modes {m : ℕ} (x : Fin (m+m) → ℝ) (hx : StrictMono x) :
    residueGraphEnergy x x=physicalQuadratic x x ∧
    residueGraphEnergy x (fun i => (x i)^2)=physicalQuadratic x (fun i => (x i)^2) := by
  let h : m=m ∨ m=m+1 := Or.inl rfl
  let a := firstCharge h x
  let b := secondCharge h x
  let d := evenFirstResidue a b
  let c := evenSecondResidue a b
  have ha := firstCharge_strict h x hx
  have hb := secondCharge_strict h x hx
  have hab (i : Fin m) : a i < b i := first_second_order h x hx i i le_rfl
  have hba (i j : Fin m) (hij : i<j) : b i < a j := second_first_order h x hx i j hij
  have hd (i : Fin m) : 0 < d i := neg_pos.mpr (even_a_residue_neg a b ha hab hba i)
  have hc (j : Fin m) : 0 < c j := even_b_residue_pos a b hb hab hba j
  have he := even_cauchy_equality_modes a d b c hd hc ha.injective hb.injective
    (even_interlaced_disjoint a b ha hab hba)
    (even_interlaced_column_sum a b ha hab hba)
    (even_interlaced_column_norm a b ha hab hba)
  constructor
  · rw [even_graph_eq_residue x x hx,physicalQuadratic_charge_partition h]
    exact he.1
  · rw [even_graph_eq_residue x _ hx,physicalQuadratic_charge_partition h]
    exact he.2

theorem actual_odd_scale_energy {m : ℕ} (x : Fin (m+1+m) → ℝ) (hx : StrictMono x) :
    residueGraphEnergy x x=physicalQuadratic x x := by
  let h : m+1=m ∨ m+1=m+1 := Or.inr rfl
  let a := firstCharge h x
  let b := secondCharge h x
  let d := oddFirstResidue a b
  let c := oddSecondResidue a b
  have ha := firstCharge_strict h x hx
  have hb := secondCharge_strict h x hx
  have hl (j : Fin m) : a j.castSucc < b j :=
    first_second_order h x hx j.castSucc j (by simp)
  have hr (j : Fin m) : b j < a j.succ :=
    second_first_order h x hx j j.succ (by simp)
  have hd (i : Fin (m+1)) : 0 < d i := odd_a_residue_pos a b ha hl hr i
  have hc (j : Fin m) : 0 < c j := neg_pos.mpr (odd_b_residue_neg a b ha hb hl hr j)
  have hdis := odd_interlaced_disjoint a b ha hl hr
  have hcol (j : Fin m) : (∑ i, d i/(b j-a i))=0 :=
    odd_root_partialFraction a b ha.injective j (hdis j)
  have hnorm (j : Fin m) : (∑ i, d i/(b j-a i)^2)=1/c j := by
    unfold d c oddFirstResidue oddSecondResidue
    rw [odd_root_squared_sum a b ha.injective hb.injective j (hdis j)]
    ring
  have hsum : ∑ i, d i=1 := odd_residue_sum_one a b ha.injective
  rw [odd_graph_eq_residue x x hx,physicalQuadratic_charge_partition h]
  exact odd_cauchy_scale_equality a d b c hd hc ha.injective hb.injective hdis hcol hnorm hsum

/-- Transfer the exact physical equilibrium mode to its positive graph. -/
theorem even_graph_equilibrium_mode {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) : residueGraph x *ᵥ x=x := by
  have he := graph_mode_of_energy_equality x x
    (fun v => even_graph_hessian_comparison x v hx.1) (by
      rw [residueGraph_quadratic,physicalHessian_quadratic]
      exact (actual_even_energy_modes x hx.1).1)
  rw [he,physicalHessian_equilibrium_mode x hx]

theorem odd_graph_equilibrium_mode {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : RealModel.Equilibrium x) : residueGraph x *ᵥ x=x := by
  have he := graph_mode_of_energy_equality x x
    (fun v => odd_graph_hessian_comparison x v hx.1) (by
      rw [residueGraph_quadratic,physicalHessian_quadratic]
      exact actual_odd_scale_energy x hx.1)
  rw [he,physicalHessian_equilibrium_mode x hx]

end
end BarryKevrekidis.Spectral

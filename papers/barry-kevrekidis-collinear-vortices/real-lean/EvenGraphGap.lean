import ResidueGraph
import PathQuadratic

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 6000000

/-- Sum a reflection-even function using only its upper half. -/
theorem even_reflected_sum {m : ℕ} (f : Fin (m+m) → ℝ)
    (hf : ∀ i, f i.rev=f i) :
    (∑ i, f i)=2*(∑ i : Fin m, f (upperIndex i)) := by
  have h : (∑ i : Fin m, f (Fin.castAdd m i))=∑ i : Fin m, f (upperIndex i) := by
    calc
      _ = ∑ i : Fin m, f (upperIndex i.rev).rev := by
        apply Finset.sum_congr rfl
        intro i _
        rw [upperIndex_rev,Fin.rev_rev]
      _ = ∑ i : Fin m, f (upperIndex i.rev) := by simp_rw [hf]
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin m => f (upperIndex i))
  rw [Fin.sum_univ_add,h]
  change (∑ i : Fin m, f (upperIndex i))+(∑ i : Fin m, f (upperIndex i))=_
  ring

/-- A symmetric, nonnegative zero-diagonal double sum dominates both
directions of every nearest-neighbour edge. -/
theorem adjacent_double_sum_lower {n : ℕ} (F : Fin (n+1) → Fin (n+1) → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j=F j i)
    (hd : ∀ i, F i i=0) :
    2*(∑ i : Fin n, F i.castSucc i.succ) ≤ ∑ i, ∑ j, F i j := by
  let G : Fin (n+1) → Fin (n+1) → ℝ := fun i j => if i<j then F i j else 0
  have hG (i j : Fin (n+1)) : 0 ≤ G i j := by
    unfold G
    split
    · exact hF i j
    · exact le_rfl
  have htri : (∑ i : Fin n, F i.castSucc i.succ) ≤ ∑ i, ∑ j, G i j := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j, G i.castSucc j := by
        apply Finset.sum_le_sum
        intro i _
        have hi : i.castSucc < i.succ := by
          change i.val < i.val+1
          omega
        rw [← show G i.castSucc i.succ=F i.castSucc i.succ from if_pos hi]
        exact Finset.single_le_sum (fun j _ => hG i.castSucc j) (Finset.mem_univ i.succ)
      _ ≤ _ := by
        rw [Fin.sum_univ_castSucc]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hG (Fin.last n) j))
  have he := RealModel.symmetric_double_upper F hs hd
  change (∑ i, ∑ j, F i j)=2*(∑ i, ∑ j, G i j) at he
  rw [he]
  linarith only [htri]

/-- For reflection-even displacements, the full physical graph energy
dominates twice the upper-half adjacent energy. -/
theorem even_graph_adjacent_energy {n : ℕ}
    (x v : Fin ((n+1)+(n+1)) → ℝ) (hx : StrictMono x)
    (hs : RealModel.ReflectionSymmetric x) (hv : ∀ i, v i.rev=v i) :
    2*(∑ i : Fin n, residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ)*
      (v (upperIndex i.succ)-v (upperIndex i.castSucc))^2) ≤ residueGraphEnergy x v := by
  let F := fun i j : Fin ((n+1)+(n+1)) =>
    residueGraphWeight x i j*(v i-v j)^2
  let U := fun i j : Fin (n+1) => F (upperIndex i) (upperIndex j)
  have hF (i j : Fin ((n+1)+(n+1))) : 0 ≤ F i j :=
    mul_nonneg (residueGraphWeight_nonneg x hx i j) (sq_nonneg _)
  have hsym (i j : Fin (n+1)) : U i j=U j i := by
    unfold U F
    rw [residueGraphWeight_symm x (upperIndex i) (upperIndex j)]
    ring
  have hdiag (i : Fin (n+1)) : U i i=0 := by simp [U,F]
  have href (i j : Fin ((n+1)+(n+1))) : F i.rev j.rev=F i j := by
    unfold F
    rw [residueGraphWeight_reflect x hs i j,hv i,hv j]
  have hrow (i : Fin ((n+1)+(n+1))) :
      (∑ j, F i.rev j)=∑ j, F i j := by
    calc
      _ = ∑ j, F i.rev j.rev :=
        (Equiv.sum_comp Fin.revPerm (fun j => F i.rev j)).symm
      _ = _ := by simp_rw [href]
  have hfull := even_reflected_sum (fun i => ∑ j, F i j) hrow
  have hcmp : (∑ i : Fin (n+1), ∑ j : Fin (n+1), U i j) ≤
      ∑ i : Fin (n+1), ∑ j, F (upperIndex i) j := by
    apply Finset.sum_le_sum
    intro i _
    rw [Fin.sum_univ_add]
    change (∑ j : Fin (n+1), F (upperIndex i) (upperIndex j)) ≤
      (∑ j : Fin (n+1), F (upperIndex i) (Fin.castAdd (n+1) j))+
      ∑ j : Fin (n+1), F (upperIndex i) (upperIndex j)
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => hF _ _))
  have hnear := adjacent_double_sum_lower U (fun i j => hF _ _) hsym hdiag
  have hsign (i : Fin n) : U i.castSucc i.succ=
      residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ)*
        (v (upperIndex i.succ)-v (upperIndex i.castSucc))^2 := by
    unfold U F
    ring
  simp_rw [hsign] at hnear
  unfold residueGraphEnergy
  change _ ≤ (1/2:ℝ)*(∑ i, ∑ j, F i j)
  rw [hfull]
  linarith only [hnear,hcmp]

theorem actual_upper_adjacent_graph_weight {n : ℕ}
    (x : Fin ((n+1)+(n+1)) → ℝ) (hx : RealModel.Equilibrium x) (i : Fin n) :
    residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ)=
      adjacentResidueWeight (n+1) (naturalRadius x) i.val := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone ((n+1)+(n+1))) hx
  have hsign : (-1:ℝ)^(i.castSucc.val+i.succ.val)= -1 := by
    change (-1:ℝ)^(i.val+(i.val+1))= -1
    rw [show i.val+(i.val+1)=2*i.val+1 by omega,pow_succ,pow_mul]
    norm_num
  unfold residueGraphWeight
  rw [upper_charge,if_pos hsign,physicalResidue_even_eq_rational x hx.1 hs,
    physicalResidue_even_eq_rational x hx.1 hs]
  unfold adjacentResidueWeight
  rw [show i.castSucc.val=i.val from rfl,show i.succ.val=i.val+1 from rfl]
  rw [naturalRadius_apply x i.castSucc,naturalRadius_apply x i.succ]
  rfl

/-- The physical even-reflection subspace has strict gap above one
at every even equilibrium, using the verified uniform cut bound. -/
theorem actual_even_reflection_gap {n : ℕ}
    (x v : Fin ((n+1)+(n+1)) → ℝ) (hx : RealModel.Equilibrium x)
    (he : ∀ i, v i.rev=v i) (hv : v≠0) (hz : ∑ i, v i=0) :
    v ⬝ᵥ v < v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  let u : Fin (n+1) → ℝ := fun i => v (upperIndex i)
  let gamma : ℝ := Real.exp (-(11/16:ℝ))
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone ((n+1)+(n+1))) hx
  have hsum := even_reflected_sum v he
  change (∑ i, v i)=2*(∑ i, u i) at hsum
  have huz : ∑ i, u i=0 := by linarith only [hsum,hz]
  have hnorm := even_reflected_sum (fun i => v i*v i) (fun i => by rw [he i])
  change v ⬝ᵥ v=2*(u ⬝ᵥ u) at hnorm
  have hup : 0 < u ⬝ᵥ u := by
    have h := real_dot_self_pos v hv
    linarith only [hnorm,h]
  have hpath := actual_path_quadratic_gap x hx u huz
  rw [path_quadratic_edges _ (fun i => (actual_path_weights_pos x hx i).le)] at hpath
  have hweight (i : Fin n) :
      gamma*actualPathWeights x i <
        residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ) := by
    rw [actual_upper_adjacent_graph_weight x hx]
    exact actual_even_adjacent_comparison x hx i.val (by have h := i.isLt; omega)
  have hcut : gamma*(∑ i : Fin n, actualPathWeights x i*(u i.succ-u i.castSucc)^2) ≤
      ∑ i : Fin n, residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ)*
        (u i.succ-u i.castSucc)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hweight i).le (sq_nonneg _)
  have hgraph := even_graph_adjacent_energy x v hx.1 hs he
  change 2*(∑ i : Fin n, residueGraphWeight x (upperIndex i.castSucc) (upperIndex i.succ)*
    (u i.succ-u i.castSucc)^2) ≤ residueGraphEnergy x v at hgraph
  have hH := even_graph_hessian_comparison x v hx.1
  rw [residueGraph_quadratic] at hH
  have hmul := mul_le_mul_of_nonneg_left hpath (Real.exp_pos (-(11/16:ℝ))).le
  change gamma*(2*(u ⬝ᵥ u)) ≤ _ at hmul
  have hg : (1/2:ℝ)<gamma := gamma_gt_half
  have hstrict : u ⬝ᵥ u < gamma*(2*(u ⬝ᵥ u)) := by
    nlinarith [mul_pos (sub_pos.mpr hg) hup]
  linarith only [hnorm,hgraph,hH,hcut,hmul,hstrict]

end
end BarryKevrekidis.Spectral

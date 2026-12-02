import PhysicalSpectrum
import PhysicalCauchy
import FullResidue

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 6000000

/-- Positive opposite-charge weights in the original coordinate indexing. -/
def residueGraphWeight {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if (-1:ℝ)^(i.val+j.val) = -1 then
    physicalResidue x i*physicalResidue x j/(x j-x i)^4 else 0

theorem residueGraphWeight_nonneg {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (i j : Fin n) : 0 ≤ residueGraphWeight x i j := by
  unfold residueGraphWeight
  split
  · exact div_nonneg (mul_nonneg (physicalResidue_pos x hx i).le
      (physicalResidue_pos x hx j).le) (by positivity)
  · exact le_rfl

theorem residueGraphWeight_symm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    residueGraphWeight x i j=residueGraphWeight x j i := by
  unfold residueGraphWeight
  rw [Nat.add_comm i.val j.val,show (x j-x i)^4=(x i-x j)^4 by ring,
    mul_comm (physicalResidue x i) (physicalResidue x j)]

theorem residueGraphWeight_reflect {n : ℕ} (x : Fin n → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i j : Fin n) :
    residueGraphWeight x i.rev j.rev=residueGraphWeight x i j := by
  have hr (k : Fin n) : x k.rev = -x k := by simpa using hs k.rev
  unfold residueGraphWeight
  rw [reflection_charge_product,physicalResidue_reflect x hs i,
    physicalResidue_reflect x hs j,hr i,hr j,
    show (-x j- -x i)^4=(x j-x i)^4 by ring]

def residueGraph {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, residueGraphWeight x i j) -
    Matrix.of (residueGraphWeight x)

def residueGraphEnergy {n : ℕ} (x v : Fin n → ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, residueGraphWeight x i j*(v i-v j)^2

theorem residueGraph_symmetric {n : ℕ} (x : Fin n → ℝ) :
    (residueGraph x)ᵀ=residueGraph x := by
  have h : (Matrix.of (residueGraphWeight x))ᵀ=Matrix.of (residueGraphWeight x) := by
    ext i j
    exact residueGraphWeight_symm x j i
  unfold residueGraph
  rw [Matrix.transpose_sub,Matrix.diagonal_transpose,h]

theorem residueGraph_action {n : ℕ} (x v : Fin n → ℝ) :
    residueGraph x *ᵥ v=fun i => ∑ j, residueGraphWeight x i j*(v i-v j) := by
  unfold residueGraph
  rw [Matrix.sub_mulVec]
  funext i
  simp only [Pi.sub_apply,Matrix.mulVec_diagonal]
  change (∑ j, residueGraphWeight x i j)*v i-
    (∑ j, residueGraphWeight x i j*v j)=_
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem residueGraph_constant {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    residueGraph x *ᵥ (fun _ => c)=0 := by
  rw [residueGraph_action]
  funext i
  simp

theorem residueGraph_quadratic {n : ℕ} (x v : Fin n → ℝ) :
    v ⬝ᵥ (residueGraph x *ᵥ v)=residueGraphEnergy x v := by
  let Q := fun i j : Fin n => residueGraphWeight x i j*v i*(v i-v j)
  have hQ : v ⬝ᵥ (residueGraph x *ᵥ v)=∑ i, ∑ j, Q i j := by
    rw [residueGraph_action]
    unfold dotProduct Q
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsym : (∑ i, ∑ j, Q j i)=∑ i, ∑ j, Q i j := Finset.sum_comm
  have hterm (i j : Fin n) :
      Q i j+Q j i=residueGraphWeight x i j*(v i-v j)^2 := by
    unfold Q
    rw [residueGraphWeight_symm x j i]
    ring
  have hsum : (∑ i, ∑ j, Q i j)+(∑ i, ∑ j, Q j i)=
      ∑ i, ∑ j, residueGraphWeight x i j*(v i-v j)^2 := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  rw [hsym,← hQ] at hsum
  unfold residueGraphEnergy
  linarith only [hsum]

private theorem graph_first_first {p q : ℕ} (h : p=q ∨ p=q+1)
    (x : Fin (p+q) → ℝ) (i j : Fin p) :
    residueGraphWeight x (firstChargeIndex h i) (firstChargeIndex h j)=0 := by
  unfold residueGraphWeight
  have he : (-1:ℝ)^((firstChargeIndex h i).val+(firstChargeIndex h j).val)=1 := by
    change (-1:ℝ)^(2*i.val+2*j.val)=1
    rw [show 2*i.val+2*j.val=2*(i.val+j.val) by omega,pow_mul]
    norm_num
  rw [he]
  norm_num

private theorem graph_second_second {p q : ℕ} (h : p=q ∨ p=q+1)
    (x : Fin (p+q) → ℝ) (i j : Fin q) :
    residueGraphWeight x (secondChargeIndex h i) (secondChargeIndex h j)=0 := by
  unfold residueGraphWeight
  have he : (-1:ℝ)^((secondChargeIndex h i).val+(secondChargeIndex h j).val)=1 := by
    change (-1:ℝ)^(2*i.val+1+(2*j.val+1))=1
    rw [show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,pow_mul]
    norm_num
  rw [he]
  norm_num

private theorem graph_first_second {p q : ℕ} (h : p=q ∨ p=q+1)
    (x : Fin (p+q) → ℝ) (i : Fin p) (j : Fin q) :
    residueGraphWeight x (firstChargeIndex h i) (secondChargeIndex h j)=
      physicalResidue x (firstChargeIndex h i)*physicalResidue x (secondChargeIndex h j)/
        (secondCharge h x j-firstCharge h x i)^4 := by
  unfold residueGraphWeight
  have he : (-1:ℝ)^((firstChargeIndex h i).val+(secondChargeIndex h j).val)= -1 := by
    change (-1:ℝ)^(2*i.val+(2*j.val+1))= -1
    rw [show 2*i.val+(2*j.val+1)=2*(i.val+j.val)+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [if_pos he]
  rfl

/-- Exact bipartite energy, including the factor of two for directed edges. -/
theorem residueGraph_charge_partition {p q : ℕ} (h : p=q ∨ p=q+1)
    (x v : Fin (p+q) → ℝ) :
    residueGraphEnergy x v=∑ i : Fin p, ∑ j : Fin q,
      physicalResidue x (firstChargeIndex h i)*physicalResidue x (secondChargeIndex h j)/
      (secondCharge h x j-firstCharge h x i)^4*
        (firstCharge h v i-secondCharge h v j)^2 := by
  let F := fun i j : Fin (p+q) => residueGraphWeight x i j*(v i-v j)^2
  let A := fun i : Fin p => firstChargeIndex h i
  let B := fun j : Fin q => secondChargeIndex h j
  have hsplit : (∑ i, ∑ j, F i j)=
      (∑ i : Fin p, ∑ j : Fin p, F (A i) (A j))+
      (∑ i : Fin p, ∑ j : Fin q, F (A i) (B j))+
      (∑ i : Fin q, ∑ j : Fin p, F (B i) (A j))+
      (∑ i : Fin q, ∑ j : Fin q, F (B i) (B j)) := by
    rw [sum_charge_partition h]
    simp_rw [sum_charge_partition h (fun j => F _ j),Finset.sum_add_distrib]
    ring
  have hAA (i j : Fin p) : F (A i) (A j)=0 := by
    unfold F A
    rw [graph_first_first h]
    ring
  have hBB (i j : Fin q) : F (B i) (B j)=0 := by
    unfold F B
    rw [graph_second_second h]
    ring
  have hBA (i : Fin q) (j : Fin p) : F (B i) (A j)=F (A j) (B i) := by
    unfold F
    rw [residueGraphWeight_symm x (B i) (A j)]
    ring
  have hswap : (∑ i : Fin q, ∑ j : Fin p, F (A j) (B i))=
      ∑ i : Fin p, ∑ j : Fin q, F (A i) (B j) := Finset.sum_comm
  unfold residueGraphEnergy
  change (1/2:ℝ)*(∑ i, ∑ j, F i j)=_
  rw [hsplit]
  simp_rw [hAA,hBB,hBA,Finset.sum_const_zero,zero_add,add_zero,hswap]
  have he (i : Fin p) (j : Fin q) : F (A i) (B j)=
      physicalResidue x (A i)*physicalResidue x (B j)/
      (secondCharge h x j-firstCharge h x i)^4*
        (firstCharge h v i-secondCharge h v j)^2 := by
    unfold F A B
    rw [graph_first_second h]
    rfl
  simp_rw [he]
  ring

theorem even_graph_eq_residue {m : ℕ} (x v : Fin (m+m) → ℝ)
    (hx : StrictMono x) : residueGraphEnergy x v=actualEvenResidueEnergy x v := by
  let h : m=m ∨ m=m+1 := Or.inl rfl
  let a := firstCharge h x
  let b := secondCharge h x
  have ha := firstCharge_strict h x hx
  have hb := secondCharge_strict h x hx
  have hab (i : Fin m) : a i < b i := first_second_order h x hx i i le_rfl
  have hba (i j : Fin m) (hij : i<j) : b i < a j := second_first_order h x hx i j hij
  have hA (i : Fin m) : physicalResidue x (firstChargeIndex h i)=evenFirstResidue a b i := by
    rw [physicalResidue_first h]
    exact abs_of_neg (even_a_residue_neg a b ha hab hba i)
  have hB (j : Fin m) : physicalResidue x (secondChargeIndex h j)=evenSecondResidue a b j := by
    rw [physicalResidue_second h]
    exact abs_of_pos (even_b_residue_pos a b hb hab hba j)
  rw [residueGraph_charge_partition h]
  simp_rw [hA,hB]
  rfl

theorem odd_graph_eq_residue {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) : residueGraphEnergy x v=actualOddResidueEnergy x v := by
  let h : m+1=m ∨ m+1=m+1 := Or.inr rfl
  let a := firstCharge h x
  let b := secondCharge h x
  have ha := firstCharge_strict h x hx
  have hb := secondCharge_strict h x hx
  have hl (j : Fin m) : a j.castSucc < b j :=
    first_second_order h x hx j.castSucc j (by simp)
  have hr (j : Fin m) : b j < a j.succ :=
    second_first_order h x hx j j.succ (by simp)
  have hA (i : Fin (m+1)) : physicalResidue x (firstChargeIndex h i)=oddFirstResidue a b i := by
    rw [physicalResidue_first h]
    exact abs_of_pos (odd_a_residue_pos a b ha hl hr i)
  have hB (j : Fin m) : physicalResidue x (secondChargeIndex h j)=oddSecondResidue a b j := by
    rw [physicalResidue_second h]
    exact abs_of_neg (odd_b_residue_neg a b ha hb hl hr j)
  rw [residueGraph_charge_partition h]
  simp_rw [hA,hB]
  rfl

theorem physicalHessian_quadratic {n : ℕ} (x v : Fin n → ℝ) :
    v ⬝ᵥ (physicalHessian x *ᵥ v)=physicalQuadratic x v := by
  rw [physicalHessian_action]
  rfl

theorem even_graph_hessian_comparison {m : ℕ} (x v : Fin (m+m) → ℝ)
    (hx : StrictMono x) :
    v ⬝ᵥ (residueGraph x *ᵥ v) ≤ v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  rw [residueGraph_quadratic,even_graph_eq_residue x v hx,physicalHessian_quadratic]
  exact actual_even_hessian_comparison x v hx

theorem odd_graph_hessian_comparison {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) :
    v ⬝ᵥ (residueGraph x *ᵥ v) ≤ v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  rw [residueGraph_quadratic,odd_graph_eq_residue x v hx,physicalHessian_quadratic]
  exact actual_odd_hessian_comparison x v hx

/-- A comparison of all quadratic forms together with equality on one
vector transfers the exact Hessian mode to the graph operator. -/
theorem graph_mode_of_energy_equality {n : ℕ} (x u : Fin n → ℝ)
    (hcmp : ∀ v : Fin n → ℝ, v ⬝ᵥ (residueGraph x *ᵥ v) ≤
      v ⬝ᵥ (physicalHessian x *ᵥ v))
    (heq : u ⬝ᵥ (residueGraph x *ᵥ u)=u ⬝ᵥ (physicalHessian x *ᵥ u)) :
    residueGraph x *ᵥ u=physicalHessian x *ᵥ u := by
  let M := physicalHessian x-residueGraph x
  have hM : M.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · apply Matrix.isHermitian_iff_isSymm.mpr
      change Mᵀ=M
      unfold M
      rw [Matrix.transpose_sub,physicalHessian_symmetric,residueGraph_symmetric]
    · intro v
      have hstar : star v=v := by funext i; simp
      rw [hstar]
      unfold M
      rw [Matrix.sub_mulVec,dotProduct_sub]
      exact sub_nonneg.mpr (hcmp v)
  have hu : star u ⬝ᵥ (M *ᵥ u)=0 := by
    have hstar : star u=u := by funext i; simp
    rw [hstar]
    unfold M
    rw [Matrix.sub_mulVec,dotProduct_sub,heq,sub_self]
  have hz := (hM.dotProduct_mulVec_zero_iff (x := u)).mp hu
  change (physicalHessian x-residueGraph x) *ᵥ u=0 at hz
  rw [Matrix.sub_mulVec] at hz
  exact (sub_eq_zero.mp hz).symm

end
end BarryKevrekidis.Spectral

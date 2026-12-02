import ParityGeometry
import ResidueModes

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 8000000

/-- The actual graph compression to the odd reflection subspace. -/
def oddGraphCompression {m : ℕ} (x : Fin (m+1+m) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => ∑ j, residueGraphWeight x (oddUpperIndex i) j) -
    Matrix.of (fun i j => residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j)-
      residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j).rev)

theorem oddGraphCompression_action {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hv : ∀ i, v i.rev= -v i) (i : Fin m) :
    (oddGraphCompression x *ᵥ (fun j => v (oddUpperIndex j))) i =
      (residueGraph x *ᵥ v) (oddUpperIndex i) := by
  have hc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  let W := residueGraphWeight x
  let u := fun j : Fin m => v (oddUpperIndex j)
  have hsum : (∑ j, W (oddUpperIndex i) j*v j)=
      ∑ j : Fin m, (W (oddUpperIndex i) (oddUpperIndex j)-
        W (oddUpperIndex i) (oddUpperIndex j).rev)*u j := by
    rw [odd_pair_sum (fun j : Fin (m+1+m) => W (oddUpperIndex i) j*v j)]
    simp only [hc,mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv]
    change W (oddUpperIndex i) (oddUpperIndex j)*u j+
      W (oddUpperIndex i) (oddUpperIndex j).rev* -u j=_
    ring
  unfold oddGraphCompression
  rw [Matrix.sub_mulVec]
  simp only [Pi.sub_apply,Matrix.mulVec_diagonal]
  change (∑ j, W (oddUpperIndex i) j)*u i-
      (∑ j : Fin m, (W (oddUpperIndex i) (oddUpperIndex j)-
        W (oddUpperIndex i) (oddUpperIndex j).rev)*u j)=_
  rw [← hsum,residueGraph_action]
  change (∑ j, W (oddUpperIndex i) j)*u i-
      (∑ j, W (oddUpperIndex i) j*v j)=
    ∑ j, W (oddUpperIndex i) j*(u i-v j)
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem oddGraphCompression_symm {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i j : Fin m) :
    oddGraphCompression x i j=oddGraphCompression x j i := by
  have hcross : residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j).rev=
      residueGraphWeight x (oddUpperIndex j) (oddUpperIndex i).rev := by
    calc
      _ = residueGraphWeight x (oddUpperIndex j).rev (oddUpperIndex i) :=
        residueGraphWeight_symm x _ _
      _ = _ := by
        simpa using (residueGraphWeight_reflect x hs (oddUpperIndex j) (oddUpperIndex i).rev)
  -- The same equality is also obtained by reflecting the transposed edge.
  unfold oddGraphCompression
  simp only [Matrix.sub_apply,Matrix.of_apply]
  rw [residueGraphWeight_symm x (oddUpperIndex i) (oddUpperIndex j),hcross]
  by_cases hij : i=j
  · subst j; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp [Matrix.diagonal_apply,hij,hji] <;> ring

/-- Same-charge direct and reflected weights vanish. For opposite
charges, the direct distance is strictly shorter than the reflected one. -/
theorem oddGraph_direct_gt_cross {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x)
    (i j : Fin m) (hij : i≠j) (hsign : (-1:ℝ)^(i.val+j.val)= -1) :
    residueGraphWeight x (oddUpperIndex j) (oddUpperIndex i).rev <
      residueGraphWeight x (oddUpperIndex j) (oddUpperIndex i) := by
  let p := oddRadius x j
  let q := oddRadius x i
  have hp : 0 < p := oddRadius_pos x hx hs j
  have hq : 0 < q := oddRadius_pos x hx hs i
  have hne : q-p≠0 := sub_ne_zero.mpr (fun h => hij ((oddRadius_strict x hx).injective h))
  have hd : 0 < (q-p)^4 := by
    rw [show (q-p)^4=((q-p)^2)^2 by ring]
    exact pow_pos (sq_pos_of_ne_zero hne) 2
  have hsum : 0 < p+q := add_pos hp hq
  have hden : (q-p)^4 < (p+q)^4 := by
    have he : (q-p)^2 < (p+q)^2 := by nlinarith [mul_pos hp hq]
    rw [show (q-p)^4=((q-p)^2)^2 by ring,
      show (p+q)^4=((p+q)^2)^2 by ring]
    nlinarith [mul_pos (sub_pos.mpr he)
      (add_pos_of_nonneg_of_pos (sq_nonneg (q-p)) (pow_pos hsum 2))]
  have hr : x (oddUpperIndex i).rev= -x (oddUpperIndex i) := by
    simpa using hs (oddUpperIndex i).rev
  have hsign' : (-1:ℝ)^(j.val+i.val)= -1 := by simpa [Nat.add_comm] using hsign
  unfold residueGraphWeight
  simp only [odd_upper_cross_charge,odd_upper_charge,hsign',ite_true,
    physicalResidue_reflect x hs,hr]
  change physicalResidue x (oddUpperIndex j)*physicalResidue x (oddUpperIndex i)/(-q-p)^4 <
    physicalResidue x (oddUpperIndex j)*physicalResidue x (oddUpperIndex i)/(q-p)^4
  rw [show (-q-p)^4=(p+q)^4 by ring]
  apply (div_lt_div_iff₀ (pow_pos hsum 4) hd).2
  nlinarith [mul_pos (mul_pos (physicalResidue_pos x hx (oddUpperIndex j))
    (physicalResidue_pos x hx (oddUpperIndex i))) (sub_pos.mpr hden)]

theorem oddGraphCompression_offdiag {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x)
    (i j : Fin m) (hij : i≠j) : oddGraphCompression x i j ≤ 0 := by
  have hentry : oddGraphCompression x i j =
      residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j).rev-
      residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j) := by
    unfold oddGraphCompression
    simp [Matrix.diagonal_apply,hij]
    <;> ring
  rw [hentry]
  rcases neg_one_pow_eq_or ℝ (i.val+j.val) with h | h
  · unfold residueGraphWeight
    rw [odd_upper_cross_charge,odd_upper_charge,h]
    norm_num
  · exact sub_nonpos.mpr (oddGraph_direct_gt_cross x hx hs j i hij.symm
      (by simpa [Nat.add_comm] using h)).le

theorem oddGraphCompression_adjacent_strict {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x)
    (i j : Fin m) (hij : j.val=i.val+1) : oddGraphCompression x i j < 0 := by
  have hne : i≠j := by
    intro h
    subst j
    omega
  have hentry : oddGraphCompression x i j =
      residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j).rev-
      residueGraphWeight x (oddUpperIndex i) (oddUpperIndex j) := by
    unfold oddGraphCompression
    simp [Matrix.diagonal_apply,hne]
    <;> ring
  have hsign : (-1:ℝ)^(i.val+j.val)= -1 := by
    rw [hij,show i.val+(i.val+1)=2*i.val+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [hentry]
  exact sub_neg.mpr (oddGraph_direct_gt_cross x hx hs j i hne.symm
    (by simpa [Nat.add_comm] using hsign))

theorem residueGraph_odd_action_reflect {n : ℕ} (x v : Fin n → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (hv : ∀ i, v i.rev= -v i)
    (i : Fin n) : (residueGraph x *ᵥ v) i.rev= -(residueGraph x *ᵥ v) i := by
  rw [residueGraph_action]
  change (∑ j, residueGraphWeight x i.rev j*(v i.rev-v j))=
    -(∑ j, residueGraphWeight x i j*(v i-v j))
  calc
    _ = ∑ j : Fin n, residueGraphWeight x i.rev j.rev*(v i.rev-v j.rev) :=
      (Equiv.sum_comp Fin.revPerm (fun j : Fin n => residueGraphWeight x i.rev j*(v i.rev-v j))).symm
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [residueGraphWeight_reflect x hs,hv i,hv j]
      ring

theorem oddGraphCompression_quadratic {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (hv : ∀ i, v i.rev= -v i) :
    v ⬝ᵥ (residueGraph x *ᵥ v)=2*(∑ i : Fin m, ∑ j : Fin m,
      oddGraphCompression x i j*v (oddUpperIndex i)*v (oddUpperIndex j)) := by
  have hc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  unfold dotProduct
  rw [odd_reflected_sum (fun i => v i*(residueGraph x *ᵥ v) i)
    (fun i => by rw [hv,residueGraph_odd_action_reflect x v hs hv]; ring),
    hc,zero_mul,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← oddGraphCompression_action x v hv i]
  change v (oddUpperIndex i)*(∑ j : Fin m, oddGraphCompression x i j*v (oddUpperIndex j))=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem odd_reflection_norm {m : ℕ} (v : Fin (m+1+m) → ℝ)
    (hv : ∀ i, v i.rev= -v i) :
    v ⬝ᵥ v=2*(∑ i : Fin m, (v (oddUpperIndex i))^2) := by
  have hc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  unfold dotProduct
  rw [odd_reflected_sum (fun i => v i*v i) (fun i => by rw [hv]; ring),
    hc,zero_mul,zero_add]
  simp only [pow_two]

theorem oddGraphCompression_mode {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin m) :
    (∑ j, oddGraphCompression x i j*oddRadius x j)=1*oddRadius x i := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+1+m)) hx
  have hodd (i : Fin (m+1+m)) : x i.rev= -x i := by simpa using hs i.rev
  have he := oddGraphCompression_action x x hodd i
  rw [odd_graph_equilibrium_mode x hx] at he
  simpa [oddRadius, Matrix.mulVec, dotProduct] using he

theorem odd_graph_reflection_bound {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hx : RealModel.Equilibrium x) (hv : ∀ i, v i.rev= -v i) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (residueGraph x *ᵥ v) := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+1+m)) hx
  have h := ground_state_lower_bound (oddGraphCompression x) (oddRadius x)
    (fun i => v (oddUpperIndex i)) 1
    (oddGraphCompression_symm x hs) (oddRadius_pos x hx.1 hs)
    (oddGraphCompression_mode x hx) (oddGraphCompression_offdiag x hx.1 hs)
  rw [odd_reflection_norm v hv,oddGraphCompression_quadratic x v hs hv]
  linarith only [h]

theorem fin_adjacent_constant {n : ℕ} (f : Fin (n+1) → ℝ)
    (h : ∀ i j, j.val=i.val+1 → f i=f j) (i : Fin (n+1)) : f i=f 0 := by
  refine Fin.strong_induction_on (motive := fun k => f k = f 0) ?_ i
  intro k ih
  by_cases hz : k.val=0
  · rw [show k=0 from Fin.ext hz]
  · let j : Fin (n+1) := ⟨k.val-1,by have hk:=k.isLt; omega⟩
    have hj : j<k := by change k.val-1<k.val; omega
    have hstep : k.val=j.val+1 := by dsimp [j]; omega
    exact (h j k hstep).symm.trans (ih j hj)

/-- Strict odd-reflection graph gap after removing the true scale mode. -/
theorem odd_graph_reflection_strict {n : ℕ} (x v : Fin (n+1+1+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (hv : ∀ i, v i.rev= -v i)
    (hne : v≠0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v < v ⬝ᵥ (residueGraph x *ᵥ v) := by
  let m := n+1
  let u : Fin m → ℝ := fun i => v (oddUpperIndex i)
  let r := oddRadius x
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+1+m)) hx
  have hxodd (i : Fin (m+1+m)) : x i.rev= -x i := by simpa using hs i.rev
  have hr (i : Fin m) : 0 < r i := oddRadius_pos x hx.1 hs i
  have hc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  have hnorm := odd_reflection_norm v hv
  change v ⬝ᵥ v=2*(∑ i, (u i)^2) at hnorm
  have hu : u≠0 := by
    intro h
    have hp := real_dot_self_pos v hne
    rw [hnorm,h] at hp
    simp at hp
  have hsum := odd_reflected_sum (fun i => x i*v i)
    (fun i => by rw [hxodd,hv]; ring)
  rw [hc,mul_zero,zero_add] at hsum
  change x ⬝ᵥ v=2*(∑ i, r i*u i) at hsum
  have huz : ∑ i, r i*u i=0 := by linarith only [hsum,horth]
  have hbad : ¬ ∀ i j : Fin m, j.val=i.val+1 → u i/r i=u j/r j := by
    intro h
    let a := u 0/r 0
    have he (i : Fin m) : u i=a*r i := by
      have h' := fin_adjacent_constant (fun i : Fin (n+1) => u i/r i) h i
      exact (div_eq_iff (hr i).ne').mp h'
    have hsum' : (∑ i, r i*u i)=a*(∑ i, (r i)^2) := by
      simp_rw [he]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hrne : r≠0 := by
      intro h0
      have h' := hr (0:Fin m)
      rw [h0] at h'
      exact (lt_irrefl (0:ℝ)) h'
    have hpos : 0 < ∑ i, (r i)^2 := by
      simpa [dotProduct, pow_two] using real_dot_self_pos r hrne
    rw [huz] at hsum'
    have ha : a=0 := (mul_eq_zero.mp hsum'.symm).resolve_right hpos.ne'
    apply hu
    funext i
    rw [he,ha,zero_mul]
    rfl
  push_neg at hbad
  obtain ⟨i,j,hij,hneq⟩ := hbad
  have h := ground_state_strict_of_edge (oddGraphCompression x) r u 1
    (oddGraphCompression_symm x hs) hr (oddGraphCompression_mode x hx)
    (oddGraphCompression_offdiag x hx.1 hs) i j
    (oddGraphCompression_adjacent_strict x hx.1 hs i j hij) hneq
  rw [hnorm,oddGraphCompression_quadratic x v hs hv]
  change 2*(∑ i, (u i)^2)<2*(∑ i, ∑ j, oddGraphCompression x i j*u i*u j)
  linarith only [h]

end
end BarryKevrekidis.Spectral

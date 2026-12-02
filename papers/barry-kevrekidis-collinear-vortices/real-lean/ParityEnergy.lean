import ParityGeometry

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 12000000

/-- Actual even-N odd/even compression difference on identical upper
coordinates. The signed Cauchy kernel appears with the positive sign. -/
theorem even_parity_energy_difference {m : ℕ} (x v w : Fin (m+m) → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (hv : ∀ i, v i.rev= -v i)
    (hw : ∀ i, w i.rev=w i) (hup : ∀ i : Fin m, w (upperIndex i)=v (upperIndex i)) :
    physicalQuadratic x v-physicalQuadratic x w=
      4*(∑ i : Fin m, ∑ j : Fin m,
        (-1:ℝ)^i.val*(-1:ℝ)^j.val*v (upperIndex i)*v (upperIndex j)/
          (radiusAt x i+radiusAt x j)^2) := by
  let D : Fin (m+m) → Fin (m+m) → ℝ := fun i j => signedInteraction x i j*
    ((v i-v j)^2-(w i-w j)^2)
  have href (i j : Fin (m+m)) : D i.rev j.rev=D i j := by
    unfold D
    rw [signedInteraction_reflect x hs,hv i,hv j,hw i,hw j]
    ring
  have hrow (i : Fin (m+m)) : (∑ j : Fin (m+m), D i.rev j)=∑ j : Fin (m+m), D i j := by
    calc
      _ = ∑ j : Fin (m+m), D i.rev j.rev := by
        have h := Equiv.sum_comp (Fin.revPerm : Equiv (Fin (m+m)) (Fin (m+m))) (fun j => D i.rev j)
        exact h.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact href i j
  have hdir (i j : Fin m) : D (upperIndex i) (upperIndex j)=0 := by
    unfold D
    rw [hup i,hup j,sub_self,mul_zero]
  let K : Fin m → Fin m → ℝ := fun i j =>
    (-1:ℝ)^i.val*(-1:ℝ)^j.val*v (upperIndex i)*v (upperIndex j)/
      (radiusAt x i+radiusAt x j)^2
  have hcross (i j : Fin m) : D (upperIndex i) (upperIndex j).rev = -4*K i j := by
    have hr : x (upperIndex j).rev= -x (upperIndex j) := by
      simpa using hs (upperIndex j).rev
    unfold D K signedInteraction
    rw [hv (upperIndex j),hw (upperIndex j),hup i,hup j,upper_cross_charge i j,pow_add,hr]
    unfold radiusAt
    rw [show (-x (upperIndex j)-x (upperIndex i))^2=
      (x (upperIndex i)+x (upperIndex j))^2 by ring]
    simp only [div_eq_mul_inv]
    ring
  have hupper (i : Fin m) : (∑ j, D (upperIndex i) j) = -4*(∑ j, K i j) := by
    rw [even_pair_sum (fun j : Fin (m+m) => D (upperIndex i) j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdir i j,zero_add,hcross i j]
  rw [physicalQuadratic_sub_difference]
  change -(1/2:ℝ)*(∑ i, ∑ j, D i j)=4*(∑ i, ∑ j, K i j)
  rw [even_reflected_sum (fun i : Fin (m+m) => ∑ j, D i j) hrow]
  simp_rw [hupper,← Finset.mul_sum]
  ring

/-- Actual odd-N compression difference, restricted to zero center
coordinate. Here reflection preserves the signs of the charges. -/
theorem odd_parity_energy_difference {m : ℕ} (x v w : Fin (m+1+m) → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (hv : ∀ i, v i.rev= -v i)
    (hw : ∀ i, w i.rev=w i) (hzero : w (oddCenter m)=0)
    (hup : ∀ i : Fin m, w (oddUpperIndex i)=v (oddUpperIndex i)) :
    physicalQuadratic x w-physicalQuadratic x v=
      4*(∑ i : Fin m, ∑ j : Fin m,
        (-1:ℝ)^i.val*(-1:ℝ)^j.val*v (oddUpperIndex i)*v (oddUpperIndex j)/
          (oddRadius x i+oddRadius x j)^2) := by
  let D : Fin (m+1+m) → Fin (m+1+m) → ℝ := fun i j => signedInteraction x i j*
    ((w i-w j)^2-(v i-v j)^2)
  have hvc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  have href (i j : Fin (m+1+m)) : D i.rev j.rev=D i j := by
    unfold D
    rw [signedInteraction_reflect x hs,hw i,hw j,hv i,hv j]
    ring
  have hrow (i : Fin (m+1+m)) : (∑ j : Fin (m+1+m), D i.rev j)=∑ j : Fin (m+1+m), D i j := by
    calc
      _ = ∑ j : Fin (m+1+m), D i.rev j.rev := by
        have h := Equiv.sum_comp (Fin.revPerm : Equiv (Fin (m+1+m)) (Fin (m+1+m))) (fun j => D i.rev j)
        exact h.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact href i j
  have hdir (i j : Fin m) : D (oddUpperIndex i) (oddUpperIndex j)=0 := by
    unfold D
    rw [hup i,hup j,sub_self,mul_zero]
  have hcenter (i : Fin m) : D (oddUpperIndex i) (oddCenter m)=0 := by
    unfold D
    rw [hzero,hvc,hup i,sub_self,mul_zero]
  have hcenterr : (∑ j, D (oddCenter m) j)=0 := by
    rw [odd_pair_sum]
    have hd : D (oddCenter m) (oddCenter m)=0 := by simp [D]
    have hu (i : Fin m) : D (oddCenter m) (oddUpperIndex i)=0 := by
      unfold D
      rw [hzero,hvc,hup i,sub_self,mul_zero]
    have hl (i : Fin m) : D (oddCenter m) (oddUpperIndex i).rev=0 := by
      unfold D
      rw [hzero,hvc,hw,hv,hup i]
      ring
    simp_rw [hd,hu,hl,add_zero,Finset.sum_const_zero]
    exact zero_add 0
  let K : Fin m → Fin m → ℝ := fun i j =>
    (-1:ℝ)^i.val*(-1:ℝ)^j.val*v (oddUpperIndex i)*v (oddUpperIndex j)/
      (oddRadius x i+oddRadius x j)^2
  have hcross (i j : Fin m) : D (oddUpperIndex i) (oddUpperIndex j).rev = -4*K i j := by
    have hr : x (oddUpperIndex j).rev= -x (oddUpperIndex j) := by
      simpa using hs (oddUpperIndex j).rev
    unfold D K signedInteraction
    rw [hv (oddUpperIndex j),hw (oddUpperIndex j),hup i,hup j,odd_upper_cross_charge i j,pow_add,hr]
    unfold oddRadius
    rw [show (-x (oddUpperIndex j)-x (oddUpperIndex i))^2=
      (x (oddUpperIndex i)+x (oddUpperIndex j))^2 by ring]
    simp only [div_eq_mul_inv]
    ring
  have hupper (i : Fin m) : (∑ j, D (oddUpperIndex i) j) = -4*(∑ j, K i j) := by
    rw [odd_pair_sum (fun j : Fin (m+1+m) => D (oddUpperIndex i) j),hcenter i,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdir i j,zero_add,hcross i j]
  rw [physicalQuadratic_sub_difference]
  change -(1/2:ℝ)*(∑ i, ∑ j, D i j)=4*(∑ i, ∑ j, K i j)
  rw [odd_reflected_sum (fun i : Fin (m+1+m) => ∑ j, D i j) hrow,hcenterr,zero_add]
  simp_rw [hupper,← Finset.mul_sum]
  ring

end
end BarryKevrekidis.Spectral

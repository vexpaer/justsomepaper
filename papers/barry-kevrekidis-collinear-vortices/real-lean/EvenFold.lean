import SpectralBridge

namespace BarryKevrekidis.Spectral
open BigOperators Set
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual positive half of the 2m ordered coordinates. -/
def upperIndex {m : ℕ} (i : Fin m) : Fin (m+m) := Fin.natAdd m i

def radiusAt {m : ℕ} (x : Fin (m+m) → ℝ) (i : Fin m) : ℝ := x (upperIndex i)

theorem upperIndex_val {m : ℕ} (i : Fin m) : (upperIndex i).val = m+i.val := by
  rfl

theorem upperIndex_rev_val {m : ℕ} (i : Fin m) : (upperIndex i).rev.val = m-1-i.val := by
  rw [Fin.val_rev, upperIndex_val]
  omega

theorem upperIndex_rev {m : ℕ} (i : Fin m) :
    (upperIndex i).rev = Fin.castAdd m i.rev := by
  apply Fin.ext
  rw [upperIndex_rev_val, Fin.val_castAdd, Fin.val_rev]
  omega

theorem radiusAt_strictMono {m : ℕ} (x : Fin (m+m) → ℝ) (hx : StrictMono x) :
    StrictMono (radiusAt x) := by
  intro i j hij
  apply hx
  change (upperIndex i).val < (upperIndex j).val
  rw [upperIndex_val,upperIndex_val]
  exact Nat.add_lt_add_left (show i.val < j.val from hij) m

theorem radiusAt_pos {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x) (i : Fin m) :
    0 < radiusAt x i := by
  have hlt : (upperIndex i).rev < upperIndex i := by
    change (upperIndex i).rev.val < (upperIndex i).val
    rw [upperIndex_rev_val,upperIndex_val]
    omega
  have h := hx hlt
  have hsym := hs (upperIndex i)
  change 0 < x (upperIndex i)
  linarith

theorem upper_charge {m : ℕ} (i j : Fin m) :
    (-1:ℝ)^((upperIndex i).val+(upperIndex j).val) = (-1:ℝ)^(i.val+j.val) := by
  rw [upperIndex_val,upperIndex_val,
    show (m+i.val)+(m+j.val)=i.val+j.val+2*m by omega,pow_add,pow_mul]
  norm_num

theorem upper_cross_charge {m : ℕ} (i j : Fin m) :
    (-1:ℝ)^((upperIndex i).val+(upperIndex j).rev.val) = -((-1:ℝ)^(i.val+j.val)) := by
  have h : (upperIndex i).val+(upperIndex j).rev.val+
      (2*(upperIndex j).val+1) = (upperIndex i).val+(upperIndex j).val+2*m := by
    rw [upperIndex_rev_val,upperIndex_val,upperIndex_val]
    omega
  have hp : (-1:ℝ)^(2*(upperIndex j).val+1) = -1 := by
    rw [pow_add,pow_mul]
    norm_num
  calc
    _ = -((-1:ℝ)^((upperIndex i).val+(upperIndex j).rev.val)*
        (-1:ℝ)^(2*(upperIndex j).val+1)) := by rw [hp]; ring
    _ = -((-1:ℝ)^((upperIndex i).val+(upperIndex j).rev.val+
        (2*(upperIndex j).val+1))) := by simp only [pow_add]
    _ = _ := by rw [h,pow_add,pow_mul]; norm_num [upper_charge]

theorem force_reflected_sum {m : ℕ} (x : Fin (m+m) → ℝ) (i : Fin m) :
    RealModel.force x (upperIndex i) =
      ∑ j : Fin m, (RealModel.pairTerm x (upperIndex i) (upperIndex j)+
        RealModel.pairTerm x (upperIndex i) (upperIndex j).rev) := by
  unfold RealModel.force
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  have h : (∑ j : Fin m, RealModel.pairTerm x (upperIndex i) (Fin.castAdd m j)) =
      ∑ j : Fin m, RealModel.pairTerm x (upperIndex i) (upperIndex j).rev := by
    simp_rw [upperIndex_rev]
    exact (Equiv.sum_comp Fin.revPerm (fun j : Fin m =>
      RealModel.pairTerm x (upperIndex i) (Fin.castAdd m j))).symm
  rw [h]
  unfold upperIndex
  ring

theorem reflected_pair_rational {m : ℕ} (x : Fin (m+m) → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i j : Fin m) :
    RealModel.pairTerm x (upperIndex i) (upperIndex j)+
      RealModel.pairTerm x (upperIndex i) (upperIndex j).rev =
        (-1:ℝ)^(i.val+j.val)*(1/(radiusAt x j-radiusAt x i)+
          1/(radiusAt x j+radiusAt x i)) := by
  have h : x (upperIndex j).rev = -x (upperIndex j) := by
    have hh := hs (upperIndex j)
    linarith
  unfold RealModel.pairTerm
  rw [upper_charge,upper_cross_charge,h]
  unfold radiusAt
  rw [show -x (upperIndex j)-x (upperIndex i) =
    -(x (upperIndex j)+x (upperIndex i)) by ring,div_neg,neg_div,neg_neg]
  ring

/-- Reflection is derived from actual equilibrium uniqueness, not assumed. -/
theorem folded_equilibrium_rational {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin m) :
    radiusAt x i = ∑ j : Fin m, (-1:ℝ)^(i.val+j.val)*
      (1/(radiusAt x j-radiusAt x i)+1/(radiusAt x j+radiusAt x i)) := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+m)) hx
  calc
    radiusAt x i = RealModel.force x (upperIndex i) := hx.2 (upperIndex i)
    _ = ∑ j : Fin m, (RealModel.pairTerm x (upperIndex i) (upperIndex j)+
        RealModel.pairTerm x (upperIndex i) (upperIndex j).rev) := force_reflected_sum x i
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact reflected_pair_rational x hs i j

/-- Equation (F) of the manuscript, for every actual even equilibrium.
The diagonal reciprocal interaction is exactly the 1/2 term. -/
theorem folded_equilibrium_hyperbolic {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin m) :
    (radiusAt x i)^2 = 1/2+
      ∑ j : Fin m, (-1:ℝ)^(i.val+j.val)/
        Real.sinh (Real.log (radiusAt x j)-Real.log (radiusAt x i)) := by
  let r := radiusAt x
  change (r i)^2=1/2+∑ j : Fin m, (-1:ℝ)^(i.val+j.val)/
    Real.sinh (Real.log (r j)-Real.log (r i))
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+m)) hx
  have hp (j : Fin m) : 0 < r j := radiusAt_pos x hx.1 hs j
  have hmono : StrictMono r := radiusAt_strictMono x hx.1
  have hpow : (-1:ℝ)^(i.val+i.val)=1 := by
    rw [show i.val+i.val=2*i.val by omega,pow_mul]
    norm_num
  calc
    (r i)^2 = r i * r i := by ring
    _ = r i * (∑ j : Fin m, (-1:ℝ)^(i.val+j.val)*
          (1/(r j-r i)+1/(r j+r i))) :=
      congrArg (fun y : ℝ => r i*y) (folded_equilibrium_rational x hx i)
    _ = ∑ j : Fin m, ((if j=i then (1/2:ℝ) else 0)+
        (-1:ℝ)^(i.val+j.val)/Real.sinh (Real.log (r j)-Real.log (r i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : j=i
      · subst j
        simp [hpow]
        field_simp [(hp i).ne'] <;> ring
      · have hne : r i ≠ r j := fun he => hij (hmono.injective he).symm
        simp only [hij,if_false,zero_add]
        calc
          _ = (-1:ℝ)^(i.val+j.val)*(r i*(1/(r j-r i)+1/(r j+r i))) := by ring
          _ = _ := by rw [folded_pair_hyperbolic _ _ (hp i) (hp j) hne]; ring
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end
end BarryKevrekidis.Spectral

import PhysicalCharge
import CauchyRoots
import ResidueCut

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Positive residue in the original ordering, without a choice of
charge-set permutation. Same-charge distances occur in the denominator. -/
def physicalResidueFactor {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i=j then 1 else if (-1:ℝ)^(i.val+j.val)=1 then |x i-x j|⁻¹ else |x i-x j|

def physicalResidue {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j, physicalResidueFactor x i j

theorem physicalResidue_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (i : Fin n) :
    0 < physicalResidue x i := by
  unfold physicalResidue
  apply Finset.prod_pos
  intro j _
  unfold physicalResidueFactor
  by_cases hij : i=j
  · simp [hij]
  · have hp : 0 < |x i-x j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hx.injective h)))
    simp only [if_neg hij]
    split
    · exact inv_pos.mpr hp
    · exact hp

theorem prod_charge_partition {p q : ℕ} (h : p=q ∨ p=q+1) (f : Fin (p+q) → ℝ) :
    (∏ i, f i)=(∏ i : Fin p, f (firstChargeIndex h i))*
      ∏ j : Fin q, f (secondChargeIndex h j) := by
  calc
    _ = ∏ i : Fin p ⊕ Fin q, f (chargeEquiv h i) :=
      (Equiv.prod_comp (chargeEquiv h) f).symm
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

private theorem first_first_sign {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin p) :
    (-1:ℝ)^((firstChargeIndex h i).val+(firstChargeIndex h j).val)=1 := by
  change (-1:ℝ)^(2*i.val+2*j.val)=1
  rw [show 2*i.val+2*j.val=2*(i.val+j.val) by omega,pow_mul]
  norm_num

private theorem second_second_sign {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin q) :
    (-1:ℝ)^((secondChargeIndex h i).val+(secondChargeIndex h j).val)=1 := by
  change (-1:ℝ)^(2*i.val+1+(2*j.val+1))=1
  rw [show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,pow_mul]
  norm_num

private theorem first_second_sign {p q : ℕ} (h : p=q ∨ p=q+1) (i : Fin p) (j : Fin q) :
    (-1:ℝ)^((firstChargeIndex h i).val+(secondChargeIndex h j).val)= -1 := by
  change (-1:ℝ)^(2*i.val+(2*j.val+1))= -1
  rw [show 2*i.val+(2*j.val+1)=2*(i.val+j.val)+1 by omega,pow_succ,pow_mul]
  norm_num

private theorem first_index_eq {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin p) :
    firstChargeIndex h i=firstChargeIndex h j ↔ i=j := by
  constructor
  · intro he
    have hh := congrArg Fin.val he
    change 2*i.val=2*j.val at hh
    exact Fin.ext (by omega)
  · exact congrArg (firstChargeIndex h)

private theorem second_index_eq {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin q) :
    secondChargeIndex h i=secondChargeIndex h j ↔ i=j := by
  constructor
  · intro he
    have hh := congrArg Fin.val he
    change 2*i.val+1=2*j.val+1 at hh
    exact Fin.ext (by omega)
  · exact congrArg (secondChargeIndex h)

private theorem first_second_ne {p q : ℕ} (h : p=q ∨ p=q+1) (i : Fin p) (j : Fin q) :
    firstChargeIndex h i≠secondChargeIndex h j := by
  intro he
  have hh := congrArg Fin.val he
  change 2*i.val=2*j.val+1 at hh
  omega

private theorem prod_except_self {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    (∏ j, if i=j then 1 else f j)=∏ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1.symm]

/-- The actual residue equals the absolute polynomial pole residue on
the first charge set, with no choice of parity convention. -/
theorem physicalResidue_first {p q : ℕ} (h : p=q ∨ p=q+1)
    (x : Fin (p+q) → ℝ) (i : Fin p) :
    physicalResidue x (firstChargeIndex h i)=
      |poleResidue (firstCharge h x) (rootPolynomial (secondCharge h x)) i| := by
  let a := firstCharge h x
  let b := secondCharge h x
  unfold physicalResidue
  rw [prod_charge_partition h]
  have h1 (j : Fin p) : physicalResidueFactor x (firstChargeIndex h i) (firstChargeIndex h j)=
      if i=j then 1 else |a i-a j|⁻¹ := by
    unfold physicalResidueFactor
    by_cases hij : i = j
    · subst j; simp
    · rw [if_neg (fun h' => hij ((first_index_eq h i j).mp h')),first_first_sign,if_neg hij]
      simp [a,firstCharge]
  have h2 (j : Fin q) : physicalResidueFactor x (firstChargeIndex h i) (secondChargeIndex h j)=
      |a i-b j| := by
    unfold physicalResidueFactor
    rw [if_neg (first_second_ne h i j),first_second_sign]
    norm_num [a,b,firstCharge,secondCharge]
  simp_rw [h1,h2]
  rw [prod_except_self,poleResidue_prod_formula,abs_div,Finset.abs_prod,Finset.abs_prod]
  change (∏ j ∈ Finset.univ.erase i, |a i-a j|⁻¹)*(∏ j, |a i-b j|)=_
  rw [Finset.prod_inv_distrib,div_eq_mul_inv]
  ring

theorem physicalResidue_second {p q : ℕ} (h : p=q ∨ p=q+1)
    (x : Fin (p+q) → ℝ) (i : Fin q) :
    physicalResidue x (secondChargeIndex h i)=
      |poleResidue (secondCharge h x) (rootPolynomial (firstCharge h x)) i| := by
  let a := firstCharge h x
  let b := secondCharge h x
  unfold physicalResidue
  rw [prod_charge_partition h]
  have h1 (j : Fin p) : physicalResidueFactor x (secondChargeIndex h i) (firstChargeIndex h j)=
      |b i-a j| := by
    unfold physicalResidueFactor
    rw [if_neg (first_second_ne h j i).symm,Nat.add_comm,first_second_sign]
    norm_num [a,b,firstCharge,secondCharge]
  have h2 (j : Fin q) : physicalResidueFactor x (secondChargeIndex h i) (secondChargeIndex h j)=
      if i=j then 1 else |b i-b j|⁻¹ := by
    unfold physicalResidueFactor
    by_cases hij : i = j
    · subst j; simp
    · rw [if_neg (fun h' => hij ((second_index_eq h i j).mp h')),second_second_sign,if_neg hij]
      simp [b,secondCharge]
  simp_rw [h1,h2]
  rw [prod_except_self,poleResidue_prod_formula,abs_div,Finset.abs_prod,Finset.abs_prod]
  change (∏ j, |b i-a j|)*(∏ j ∈ Finset.univ.erase i, |b i-b j|⁻¹)=_
  rw [Finset.prod_inv_distrib,div_eq_mul_inv]

theorem reflection_charge_product {n : ℕ} (i j : Fin n) :
    (-1:ℝ)^(i.rev.val+j.rev.val)=(-1:ℝ)^(i.val+j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have he : i.rev.val+j.rev.val+(i.val+j.val)=2*(n-1) := by
    rw [Fin.val_rev,Fin.val_rev]
    omega
  have hh : (-1:ℝ)^(i.rev.val+j.rev.val)*(-1:ℝ)^(i.val+j.val)=1 := by
    rw [← pow_add,he,pow_mul]
    norm_num
  rcases neg_one_pow_eq_or ℝ (i.val+j.val) with h | h <;> rw [h] at hh ⊢ <;> linarith

theorem physicalResidueFactor_reflect {n : ℕ} (x : Fin n → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i j : Fin n) :
    physicalResidueFactor x i.rev j.rev=physicalResidueFactor x i j := by
  unfold physicalResidueFactor
  have he : i.rev=j.rev ↔ i=j := by
    constructor
    · intro h
      have hh := congrArg Fin.rev h
      simpa using hh
    · exact congrArg Fin.rev
  by_cases hij : i = j
  · subst j; simp
  · have hr (k : Fin n) : x k.rev = -x k := by
      simpa using hs k.rev
    rw [if_neg (fun h => hij (he.mp h)),if_neg hij,reflection_charge_product,hr i,hr j,
      show -x i- -x j= -(x i-x j) by ring,abs_neg]

/-- Reflection preserves positive residue weights for either parity. -/
theorem physicalResidue_reflect {n : ℕ} (x : Fin n → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i : Fin n) :
    physicalResidue x i.rev=physicalResidue x i := by
  unfold physicalResidue
  rw [← Equiv.prod_comp Fin.revPerm (fun j => physicalResidueFactor x i.rev j)]
  apply Finset.prod_congr rfl
  intro j _
  exact physicalResidueFactor_reflect x hs i j

/-- Fold the actual full residue product into pairs of positive radii. -/
theorem physicalResidue_even_pairs {m : ℕ} (x : Fin (m+m) → ℝ) (i : Fin m) :
    physicalResidue x (upperIndex i)=∏ j : Fin m,
      physicalResidueFactor x (upperIndex i) (upperIndex j)*
      physicalResidueFactor x (upperIndex i) (upperIndex j).rev := by
  unfold physicalResidue
  rw [Fin.prod_univ_add,Finset.prod_mul_distrib]
  have h : (∏ j : Fin m, physicalResidueFactor x (upperIndex i) (Fin.castAdd m j)) =
      ∏ j : Fin m, physicalResidueFactor x (upperIndex i) (upperIndex j).rev := by
    simp_rw [upperIndex_rev]
    exact (Equiv.prod_comp Fin.revPerm (fun j : Fin m =>
      physicalResidueFactor x (upperIndex i) (Fin.castAdd m j))).symm
  rw [h]
  unfold upperIndex
  ring

private theorem upper_rev_distinct {m : ℕ} (i j : Fin m) :
    upperIndex i≠(upperIndex j).rev := by
  intro he
  have hh := congrArg Fin.val he
  rw [upperIndex_val,upperIndex_rev_val] at hh
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem upper_eq_iff {m : ℕ} (i j : Fin m) :
    upperIndex i=upperIndex j ↔ i=j := by
  constructor
  · intro he
    have hh := congrArg Fin.val he
    rw [upperIndex_val,upperIndex_val] at hh
    exact Fin.ext (by omega)
  · exact congrArg upperIndex

theorem physicalResidue_even_self_pair {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x) (i : Fin m) :
    physicalResidueFactor x (upperIndex i) (upperIndex i)*
      physicalResidueFactor x (upperIndex i) (upperIndex i).rev=2*radiusAt x i := by
  have hp := radiusAt_pos x hx hs i
  have hsign : (-1:ℝ)^(i.val+i.val)=1 := by
    rw [show i.val+i.val=2*i.val by omega,pow_mul]; norm_num
  unfold physicalResidueFactor
  rw [if_pos rfl,if_neg (upper_rev_distinct i i),upper_cross_charge,hsign]
  have he : x (upperIndex i)-x (upperIndex i).rev=2*radiusAt x i := by
    have hr : x (upperIndex i).rev = -x (upperIndex i) := by
      simpa using hs (upperIndex i).rev
    rw [hr]
    unfold radiusAt
    ring
  rw [he]
  norm_num [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hp)]

/-- The folded factor matches the signed-radius rational factor used in
the already verified cut inequality. -/
theorem physicalResidue_even_offdiag_pair {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x)
    (i j : Fin m) (hij : i≠j) :
    physicalResidueFactor x (upperIndex i) (upperIndex j)*
      physicalResidueFactor x (upperIndex i) (upperIndex j).rev =
      |(signedRadius (naturalRadius x) i.val+signedRadius (naturalRadius x) j.val)/
        (signedRadius (naturalRadius x) i.val-signedRadius (naturalRadius x) j.val)| := by
  let p := radiusAt x i
  let q := radiusAt x j
  have hp : 0 < p := radiusAt_pos x hx hs i
  have hq : 0 < q := radiusAt_pos x hx hs j
  have hsum : 0 < p+q := add_pos hp hq
  have hr : x (upperIndex j).rev = -x (upperIndex j) := by
    simpa using hs (upperIndex j).rev
  unfold physicalResidueFactor
  rw [if_neg (fun he => hij ((upper_eq_iff i j).mp he)),
    if_neg (upper_rev_distinct i j),upper_charge,upper_cross_charge,hr]
  unfold signedRadius
  rw [naturalRadius_apply x i,naturalRadius_apply x j,pow_add]
  change (if (-1:ℝ)^i.val*(-1:ℝ)^j.val=1 then |p-q|⁻¹ else |p-q|)*
    (if -((-1:ℝ)^i.val*(-1:ℝ)^j.val)=1 then |p- -q|⁻¹ else |p- -q|)=_
  rcases neg_one_pow_eq_or ℝ i.val with hi | hi <;>
    rcases neg_one_pow_eq_or ℝ j.val with hj | hj
  · rw [hi,hj]
    norm_num only [one_mul,ite_true,neg_eq_iff_eq_neg,(by norm_num : (-1:ℝ) ≠ 1),if_false]
    rw [abs_div,show p- -q=p+q by ring]
    simp only [div_eq_mul_inv]
    ring
  · rw [hi,hj]
    norm_num only [one_mul,neg_one_mul,neg_neg,if_pos rfl,(by norm_num : (-1:ℝ) ≠ 1),if_false]
    rw [abs_div,show p- -q=p+q by ring,show p+ -q=p-q by ring]
    rfl
  · rw [hi,hj]
    norm_num only [mul_one,one_mul,neg_one_mul,neg_neg,if_pos rfl,(by norm_num : (-1:ℝ) ≠ 1),if_false]
    rw [abs_div,show p- -q=p+q by ring,show -p+q= -(p-q) by ring,
      show -p-q= -(p+q) by ring,abs_neg,abs_neg]
    rfl
  · rw [hi,hj]
    norm_num only [neg_mul_neg,one_mul,neg_one_mul,ite_true,(by norm_num : (-1:ℝ) ≠ 1),if_false]
    rw [abs_div,show p- -q=p+q by ring,show -p+ -q= -(p+q) by ring,
      show -p- -q= -(p-q) by ring,abs_neg,abs_neg]
    simp only [div_eq_mul_inv]
    ring

/-- The exact rational residue from the scalar cut analysis is the
original full physical residue at the positive vortex. -/
theorem physicalResidue_even_eq_rational {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x) (i : Fin m) :
    physicalResidue x (upperIndex i)=rationalResidue m (naturalRadius x) i.val := by
  let f := fun j : Fin m =>
    physicalResidueFactor x (upperIndex i) (upperIndex j)*
      physicalResidueFactor x (upperIndex i) (upperIndex j).rev
  rw [physicalResidue_even_pairs]
  change (∏ j, f j)=_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hi : f i=2*radiusAt x i := physicalResidue_even_self_pair x hx hs i
  rw [hi,mul_comm]
  unfold rationalResidue
  rw [naturalRadius_apply x i,← Fin.prod_univ_eq_prod_range]
  congr 1
  let g := fun j : Fin m =>
    |(signedRadius (naturalRadius x) i.val+signedRadius (naturalRadius x) j.val)/
      (signedRadius (naturalRadius x) i.val-signedRadius (naturalRadius x) j.val)|
  have he (j : Fin m) : (if i.val=j.val then 1 else g j)=if i=j then 1 else g j := by
    by_cases h : i=j
    · subst j; simp
    · have hn : i.val≠j.val := fun he => h (Fin.ext he)
      simp [h,hn]
  change (∏ j ∈ Finset.univ.erase i, f j)=∏ j, if i.val=j.val then 1 else g j
  simp_rw [he]
  rw [prod_except_self]
  apply Finset.prod_congr rfl
  intro j hj
  exact physicalResidue_even_offdiag_pair x hx hs i j (Finset.mem_erase.mp hj).1.symm

end
end BarryKevrekidis.Spectral

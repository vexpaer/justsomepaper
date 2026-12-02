import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Both parities use the same concrete index partition. p=q or p=q+1. -/
def firstChargeIndex {p q : ℕ} (h : p=q ∨ p=q+1) (i : Fin p) : Fin (p+q) :=
  ⟨2*i.val,by have hi:=i.isLt; rcases h with h | h <;> omega⟩

def secondChargeIndex {p q : ℕ} (h : p=q ∨ p=q+1) (j : Fin q) : Fin (p+q) :=
  ⟨2*j.val+1,by have hj:=j.isLt; rcases h with h | h <;> omega⟩

def chargeIndex {p q : ℕ} (h : p=q ∨ p=q+1) : Fin p ⊕ Fin q → Fin (p+q) :=
  Sum.elim (firstChargeIndex h) (secondChargeIndex h)

theorem chargeIndex_bijective {p q : ℕ} (h : p=q ∨ p=q+1) :
    Function.Bijective (chargeIndex h) := by
  constructor
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have he := congrArg Fin.val hij
        change 2*i.val=2*j.val at he
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
        have he := congrArg Fin.val hij
        change 2*i.val=2*j.val+1 at he
        omega
    | inr i =>
      cases j with
      | inl j =>
        have he := congrArg Fin.val hij
        change 2*i.val+1=2*j.val at he
        omega
      | inr j =>
        have he := congrArg Fin.val hij
        change 2*i.val+1=2*j.val+1 at he
        exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i
    have hi := i.isLt
    by_cases he : i.val%2=0
    · let j : Fin p := ⟨i.val/2,by rcases h with h | h <;> omega⟩
      refine ⟨Sum.inl j,Fin.ext ?_⟩
      change 2*(i.val/2)=i.val
      omega
    · let j : Fin q := ⟨i.val/2,by rcases h with h | h <;> omega⟩
      refine ⟨Sum.inr j,Fin.ext ?_⟩
      change 2*(i.val/2)+1=i.val
      omega

def chargeEquiv {p q : ℕ} (h : p=q ∨ p=q+1) : Fin p ⊕ Fin q ≃ Fin (p+q) :=
  Equiv.ofBijective (chargeIndex h) (chargeIndex_bijective h)

theorem sum_charge_partition {p q : ℕ} (h : p=q ∨ p=q+1) (f : Fin (p+q) → ℝ) :
    (∑ i, f i)=(∑ i : Fin p, f (firstChargeIndex h i))+
      ∑ j : Fin q, f (secondChargeIndex h j) := by
  calc
    _ = ∑ i : Fin p ⊕ Fin q, f (chargeEquiv h i) :=
      (Equiv.sum_comp (chargeEquiv h) f).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

def firstCharge {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ) : Fin p → ℝ :=
  fun i => x (firstChargeIndex h i)

def secondCharge {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ) : Fin q → ℝ :=
  fun j => x (secondChargeIndex h j)

theorem firstCharge_strict {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ)
    (hx : StrictMono x) : StrictMono (firstCharge h x) := by
  intro i j hij
  apply hx
  change 2*i.val < 2*j.val
  exact Nat.mul_lt_mul_of_pos_left (show i.val < j.val from hij) (by decide)

theorem secondCharge_strict {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ)
    (hx : StrictMono x) : StrictMono (secondCharge h x) := by
  intro i j hij
  apply hx
  change 2*i.val+1 < 2*j.val+1
  change i.val < j.val at hij
  omega

theorem first_second_order {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ)
    (hx : StrictMono x) (i : Fin p) (j : Fin q) (hij : i.val ≤ j.val) :
    firstCharge h x i < secondCharge h x j := by
  apply hx
  change 2*i.val < 2*j.val+1
  omega

theorem second_first_order {p q : ℕ} (h : p=q ∨ p=q+1) (x : Fin (p+q) → ℝ)
    (hx : StrictMono x) (j : Fin q) (i : Fin p) (hji : j.val < i.val) :
    secondCharge h x j < firstCharge h x i := by
  apply hx
  change 2*j.val+1 < 2*i.val
  omega

private theorem charge_first_first {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin p) :
    (-1:ℝ)^((firstChargeIndex h i).val+(firstChargeIndex h j).val)=1 := by
  change (-1:ℝ)^(2*i.val+2*j.val)=1
  rw [show 2*i.val+2*j.val=2*(i.val+j.val) by omega,pow_mul]
  norm_num

private theorem charge_second_second {p q : ℕ} (h : p=q ∨ p=q+1) (i j : Fin q) :
    (-1:ℝ)^((secondChargeIndex h i).val+(secondChargeIndex h j).val)=1 := by
  change (-1:ℝ)^(2*i.val+1+(2*j.val+1))=1
  rw [show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,pow_mul]
  norm_num

private theorem charge_first_second {p q : ℕ} (h : p=q ∨ p=q+1) (i : Fin p) (j : Fin q) :
    (-1:ℝ)^((firstChargeIndex h i).val+(secondChargeIndex h j).val)= -1 := by
  change (-1:ℝ)^(2*i.val+(2*j.val+1))= -1
  rw [show 2*i.val+(2*j.val+1)=2*(i.val+j.val)+1 by omega,pow_succ,pow_mul]
  norm_num

def physicalQuadratic {n : ℕ} (x v : Fin n → ℝ) : ℝ :=
  ∑ i, v i*hessianAction x v i

def signedInteraction {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (-1:ℝ)^(i.val+j.val)/(x j-x i)^2

theorem signedInteraction_symm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    signedInteraction x i j=signedInteraction x j i := by
  unfold signedInteraction
  rw [Nat.add_comm i.val j.val,show x j-x i= -(x i-x j) by ring]
  simp

theorem physicalQuadratic_difference {n : ℕ} (x v : Fin n → ℝ) :
    physicalQuadratic x v =
      -(1/2:ℝ)*(∑ i, ∑ j, signedInteraction x i j*(v i-v j)^2) := by
  let Q := fun i j : Fin n => signedInteraction x i j*v i*(v j-v i)
  have hQ : physicalQuadratic x v=∑ i, ∑ j, Q i j := by
    unfold physicalQuadratic hessianAction Q signedInteraction
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsym : (∑ i, ∑ j, Q j i)=∑ i, ∑ j, Q i j := Finset.sum_comm
  have hterm (i j : Fin n) :
      Q i j+Q j i= -signedInteraction x i j*(v i-v j)^2 := by
    unfold Q
    rw [signedInteraction_symm x j i]
    ring
  have hsum : (∑ i, ∑ j, Q i j)+(∑ i, ∑ j, Q j i)=
      -(∑ i, ∑ j, signedInteraction x i j*(v i-v j)^2) := by
    simp_rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hterm]
    ring
  rw [hsym,← hQ] at hsum
  linarith only [hsum]

def rectChargeForm {p q : ℕ} (a v : Fin p → ℝ) (b w : Fin q → ℝ) : ℝ :=
  -(1/2:ℝ)*(∑ i, ∑ j, (v i-v j)^2/(a i-a j)^2)-
  (1/2:ℝ)*(∑ i, ∑ j, (w i-w j)^2/(b i-b j)^2)+
  ∑ i, ∑ j, (v i-w j)^2/(b j-a i)^2

/-- The two-charge difference form is exactly the original full-coordinate
Hessian quadratic form, with no equilibrium or spectral hypothesis. -/
theorem physicalQuadratic_charge_partition {p q : ℕ} (h : p=q ∨ p=q+1)
    (x v : Fin (p+q) → ℝ) :
    physicalQuadratic x v =
      rectChargeForm (firstCharge h x) (firstCharge h v)
        (secondCharge h x) (secondCharge h v) := by
  let F := fun i j : Fin (p+q) => signedInteraction x i j*(v i-v j)^2
  let a := firstCharge h x
  let b := secondCharge h x
  let u := firstCharge h v
  let w := secondCharge h v
  have hsplit : (∑ i, ∑ j, F i j)=
      (∑ i : Fin p, ∑ j : Fin p, F (firstChargeIndex h i) (firstChargeIndex h j))+
      (∑ i : Fin p, ∑ j : Fin q, F (firstChargeIndex h i) (secondChargeIndex h j))+
      (∑ i : Fin q, ∑ j : Fin p, F (secondChargeIndex h i) (firstChargeIndex h j))+
      (∑ i : Fin q, ∑ j : Fin q, F (secondChargeIndex h i) (secondChargeIndex h j)) := by
    rw [sum_charge_partition h]
    simp_rw [sum_charge_partition h (fun j => F _ j),Finset.sum_add_distrib]
    ring
  have hAA (i j : Fin p) :
      F (firstChargeIndex h i) (firstChargeIndex h j)=(u i-u j)^2/(a i-a j)^2 := by
    unfold F signedInteraction
    rw [charge_first_first h]
    change 1/(a j-a i)^2*(u i-u j)^2=_
    rw [show a j-a i= -(a i-a j) by ring]
    simp only [neg_sq,div_eq_mul_inv,one_mul]
    ring
  have hBB (i j : Fin q) :
      F (secondChargeIndex h i) (secondChargeIndex h j)=(w i-w j)^2/(b i-b j)^2 := by
    unfold F signedInteraction
    rw [charge_second_second h]
    change 1/(b j-b i)^2*(w i-w j)^2=_
    rw [show b j-b i= -(b i-b j) by ring]
    simp only [neg_sq,div_eq_mul_inv,one_mul]
    ring
  have hAB (i : Fin p) (j : Fin q) :
      F (firstChargeIndex h i) (secondChargeIndex h j)=
        -((u i-w j)^2/(b j-a i)^2) := by
    unfold F signedInteraction
    rw [charge_first_second h]
    change -1/(b j-a i)^2*(u i-w j)^2=_
    ring
  have hBA (i : Fin q) (j : Fin p) :
      F (secondChargeIndex h i) (firstChargeIndex h j)=
        -((u j-w i)^2/(b i-a j)^2) := by
    have he : F (secondChargeIndex h i) (firstChargeIndex h j)=
        F (firstChargeIndex h j) (secondChargeIndex h i) := by
      unfold F
      rw [signedInteraction_symm x (secondChargeIndex h i)]
      ring
    rw [he,hAB]
  rw [physicalQuadratic_difference]
  change -(1/2:ℝ)*(∑ i, ∑ j, F i j)=_
  rw [hsplit]
  simp_rw [hAA,hBB,hAB,hBA,Finset.sum_neg_distrib]
  have hswap : (∑ i : Fin q, ∑ j : Fin p, (u j-w i)^2/(b i-a j)^2)=
      ∑ i : Fin p, ∑ j : Fin q, (u i-w j)^2/(b j-a i)^2 := Finset.sum_comm
  rw [hswap]
  unfold rectChargeForm
  change _=-(1/2:ℝ)*(∑ i, ∑ j, (u i-u j)^2/(a i-a j)^2)-
      (1/2:ℝ)*(∑ i, ∑ j, (w i-w j)^2/(b i-b j)^2)+
      ∑ i, ∑ j, (u i-w j)^2/(b j-a i)^2
  ring

end
end BarryKevrekidis.Spectral

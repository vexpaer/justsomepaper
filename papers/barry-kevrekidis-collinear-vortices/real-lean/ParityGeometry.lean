import ResidueGraph
import CauchyGram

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

def oddUpperIndex {m : ℕ} (i : Fin m) : Fin (m+1+m) := Fin.natAdd (m+1) i
def oddCenter (m : ℕ) : Fin (m+1+m) := Fin.castAdd m (Fin.last m)
def oddRadius {m : ℕ} (x : Fin (m+1+m) → ℝ) (i : Fin m) : ℝ :=
  x (oddUpperIndex i)

theorem oddUpperIndex_rev {m : ℕ} (i : Fin m) :
    (oddUpperIndex i).rev=Fin.castAdd m i.rev.castSucc := by
  apply Fin.ext
  change (oddUpperIndex i).rev.val=i.rev.val
  rw [Fin.val_rev,Fin.val_rev]
  change m+1+m-(m+1+i.val+1)=m-(i.val+1)
  omega

theorem oddCenter_rev (m : ℕ) : (oddCenter m).rev=oddCenter m := by
  apply Fin.ext
  rw [Fin.val_rev]
  change m+1+m-(m+1)=m
  omega

theorem oddRadius_pos {m : ℕ} (x : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) (hs : RealModel.ReflectionSymmetric x) (i : Fin m) :
    0 < oddRadius x i := by
  have hlt : (oddUpperIndex i).rev<oddUpperIndex i := by
    rw [oddUpperIndex_rev]
    change i.rev.val < m+1+i.val
    have hi := i.rev.isLt
    omega
  have h := hx hlt
  have he : x (oddUpperIndex i).rev= -x (oddUpperIndex i) := by
    simpa using hs (oddUpperIndex i).rev
  rw [he] at h
  unfold oddRadius
  linarith

theorem oddRadius_strict {m : ℕ} (x : Fin (m+1+m) → ℝ) (hx : StrictMono x) :
    StrictMono (oddRadius x) := by
  intro i j hij
  apply hx
  change m+1+i.val < m+1+j.val
  exact Nat.add_lt_add_left (show i.val < j.val from hij) _

theorem odd_upper_charge {m : ℕ} (i j : Fin m) :
    (-1:ℝ)^((oddUpperIndex i).val+(oddUpperIndex j).val)=(-1:ℝ)^(i.val+j.val) := by
  change (-1:ℝ)^(m+1+i.val+(m+1+j.val))=(-1:ℝ)^(i.val+j.val)
  rw [show m+1+i.val+(m+1+j.val)=2*(m+1)+(i.val+j.val) by omega,pow_add,pow_mul]
  norm_num

theorem odd_upper_cross_charge {m : ℕ} (i j : Fin m) :
    (-1:ℝ)^((oddUpperIndex i).val+(oddUpperIndex j).rev.val)=(-1:ℝ)^(i.val+j.val) := by
  have h : (oddUpperIndex i).val+(oddUpperIndex j).rev.val+2*j.val=
      2*m+(i.val+j.val) := by
    rw [Fin.val_rev]
    change m+1+i.val+(m+1+m-(m+1+j.val+1))+2*j.val=_
    have hj := j.isLt
    omega
  have he : (-1:ℝ)^((oddUpperIndex i).val+(oddUpperIndex j).rev.val+2*j.val) =
      (-1:ℝ)^(2*m+(i.val+j.val)) := congrArg (fun k : ℕ => (-1:ℝ)^k) h
  calc
    _ = (-1:ℝ)^((oddUpperIndex i).val+(oddUpperIndex j).rev.val+2*j.val) := by
      rw [pow_add (-1:ℝ) ((oddUpperIndex i).val+(oddUpperIndex j).rev.val) (2*j.val), pow_mul (-1:ℝ) 2 j.val]
      norm_num
    _ = _ := he
    _ = _ := by rw [pow_add (-1:ℝ) (2*m) (i.val+j.val), pow_mul (-1:ℝ) 2 m]; norm_num

/-- The exact two-half sum for arbitrary functions, with lower
coordinates indexed by the reflected upper half. -/
theorem even_pair_sum {m : ℕ} (f : Fin (m+m) → ℝ) :
    (∑ i, f i)=∑ i : Fin m, (f (upperIndex i)+f (upperIndex i).rev) := by
  have h : (∑ i : Fin m, f (Fin.castAdd m i))=∑ i : Fin m, f (upperIndex i).rev := by
    calc
      _ = ∑ i : Fin m, f (upperIndex i.rev).rev := by
        apply Finset.sum_congr rfl
        intro i _
        rw [upperIndex_rev,Fin.rev_rev]
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin m => f (upperIndex i).rev)
  rw [Fin.sum_univ_add,h,Finset.sum_add_distrib]
  change (∑ i : Fin m, f (upperIndex i).rev)+(∑ i : Fin m, f (upperIndex i))=_
  ring

theorem odd_pair_sum {m : ℕ} (f : Fin (m+1+m) → ℝ) :
    (∑ i, f i)=f (oddCenter m)+∑ i : Fin m,
      (f (oddUpperIndex i)+f (oddUpperIndex i).rev) := by
  have h : (∑ i : Fin m, f (Fin.castAdd m i.castSucc))=
      ∑ i : Fin m, f (oddUpperIndex i).rev := by
    calc
      _ = ∑ i : Fin m, f (oddUpperIndex i.rev).rev := by
        apply Finset.sum_congr rfl
        intro i _
        rw [oddUpperIndex_rev,Fin.rev_rev]
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin m => f (oddUpperIndex i).rev)
  rw [Fin.sum_univ_add f,Fin.sum_univ_castSucc (fun j : Fin (m+1) => f (Fin.castAdd m j)),h,Finset.sum_add_distrib]
  change ((∑ i : Fin m, f (oddUpperIndex i).rev)+f (oddCenter m))+
    (∑ i : Fin m, f (oddUpperIndex i))=_
  ring

theorem odd_reflected_sum {m : ℕ} (f : Fin (m+1+m) → ℝ)
    (hf : ∀ i, f i.rev=f i) :
    (∑ i, f i)=f (oddCenter m)+2*(∑ i : Fin m, f (oddUpperIndex i)) := by
  rw [odd_pair_sum]
  simp_rw [hf,Finset.sum_add_distrib]
  ring

def evenHalfLift {m : ℕ} (s : ℝ) (u : Fin m → ℝ) : Fin (m+m) → ℝ :=
  Fin.addCases (fun i => s*u i.rev) u

def oddHalfLift {m : ℕ} (s a : ℝ) (u : Fin m → ℝ) : Fin (m+1+m) → ℝ :=
  Fin.addCases (Fin.lastCases a (fun i => s*u i.rev)) u

@[simp] theorem evenHalfLift_upper {m : ℕ} (s : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    evenHalfLift s u (upperIndex i)=u i := by
  exact Fin.addCases_right i

@[simp] theorem evenHalfLift_lower {m : ℕ} (s : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    evenHalfLift s u (upperIndex i).rev=s*u i := by
  simp [evenHalfLift,upperIndex_rev]

@[simp] theorem oddHalfLift_upper {m : ℕ} (s a : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    oddHalfLift s a u (oddUpperIndex i)=u i := by simp [oddHalfLift,oddUpperIndex]

@[simp] theorem oddHalfLift_lower {m : ℕ} (s a : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    oddHalfLift s a u (oddUpperIndex i).rev=s*u i := by
  simp [oddHalfLift,oddUpperIndex_rev]

@[simp] theorem oddHalfLift_center {m : ℕ} (s a : ℝ) (u : Fin m → ℝ) :
    oddHalfLift s a u (oddCenter m)=a := by simp [oddHalfLift,oddCenter]

theorem evenHalfLift_parity {m : ℕ} (s : ℝ) (hs : s*s=1) (u : Fin m → ℝ)
    (i : Fin (m+m)) : evenHalfLift s u i.rev=s*evenHalfLift s u i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he : Fin.castAdd m j=(upperIndex j.rev).rev := by rw [upperIndex_rev,Fin.rev_rev]
    rw [he,Fin.rev_rev,evenHalfLift_upper,evenHalfLift_lower,← mul_assoc,hs,one_mul]
  · change evenHalfLift s u (upperIndex j).rev=s*evenHalfLift s u (upperIndex j)
    rw [evenHalfLift_lower,evenHalfLift_upper]

theorem oddHalfLift_parity {m : ℕ} (s a : ℝ) (hs : s*s=1) (ha : s*a=a)
    (u : Fin m → ℝ) (i : Fin (m+1+m)) :
    oddHalfLift s a u i.rev=s*oddHalfLift s a u i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · change oddHalfLift s a u (oddCenter m).rev=s*oddHalfLift s a u (oddCenter m)
      rw [oddCenter_rev,oddHalfLift_center,ha]
    · have he : Fin.castAdd m j.castSucc=(oddUpperIndex j.rev).rev := by
        rw [oddUpperIndex_rev,Fin.rev_rev]
      rw [he,Fin.rev_rev,oddHalfLift_upper,oddHalfLift_lower,← mul_assoc,hs,one_mul]
  · change oddHalfLift s a u (oddUpperIndex j).rev=s*oddHalfLift s a u (oddUpperIndex j)
    rw [oddHalfLift_lower,oddHalfLift_upper]

/-- The physical interaction is invariant under simultaneous reflection. -/
theorem signedInteraction_reflect {n : ℕ} (x : Fin n → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (i j : Fin n) :
    signedInteraction x i.rev j.rev=signedInteraction x i j := by
  have hr (k : Fin n) : x k.rev= -x k := by simpa using hs k.rev
  unfold signedInteraction
  rw [reflection_charge_product,hr i,hr j,show (-x j- -x i)^2=(x j-x i)^2 by ring]

theorem physicalQuadratic_sub_difference {n : ℕ} (x v w : Fin n → ℝ) :
    physicalQuadratic x v-physicalQuadratic x w=
      -(1/2:ℝ)*(∑ i, ∑ j, signedInteraction x i j*
        ((v i-v j)^2-(w i-w j)^2)) := by
  rw [physicalQuadratic_difference,physicalQuadratic_difference]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

end
end BarryKevrekidis.Spectral

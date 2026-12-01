import Mathlib

/-! Integer alternating directed cuts, the combinatorial core of the
finite hinge proof of force antimonotonicity. -/
namespace BarryKevrekidis.Cuts

def altZero : List Bool → ℤ
  | [] => 0
  | b::bs => (if b then 0 else 1) - altZero bs

def altOne : List Bool → ℤ
  | [] => 0
  | b::bs => (if b then 1 else 0) - altOne bs

/-- Sum of (-1)^(j-i+1) over pairs i<j with bit i false, bit j true. -/
def directedCut : List Bool → ℤ
  | [] => 0
  | b::bs => directedCut bs + (if b then 0 else altOne bs)

theorem alt_total (bs : List Bool) :
    altZero bs + altOne bs = if bs.length % 2 = 0 then 0 else 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : bs.length % 2 = 0
    · have h' : (bs.length+1)%2 ≠ 0 := by omega
      cases b <;> simp [altZero, altOne, List.length_cons, h, h'] at * <;> omega
    · have h' : (bs.length+1)%2 = 0 := by omega
      cases b <;> simp [altZero, altOne, List.length_cons, h, h'] at * <;> omega

/-- Exact triangular-number formula, including odd blocks. -/
theorem directedCut_formula (bs : List Bool) :
    2*directedCut bs = (altZero bs)^2 +
      (if bs.length%2=0 then altZero bs else -altZero bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have ht := alt_total bs
    by_cases h : bs.length%2=0
    · have h' : (bs.length+1)%2 ≠ 0 := by omega
      cases b <;> simp [altZero, altOne, directedCut, List.length_cons, h, h'] at * <;> nlinarith
    · have h' : (bs.length+1)%2=0 := by omega
      cases b <;> simp [altZero, altOne, directedCut, List.length_cons, h, h'] at * <;> nlinarith

theorem directedCut_nonneg (bs : List Bool) : 0 ≤ directedCut bs := by
  have h := directedCut_formula bs
  let z := altZero bs
  have hp : 0 ≤ z*(z+1) := by
    by_cases hz : 0 ≤ z
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hm : 0 ≤ z*(z-1) := by
    by_cases hz : 1 ≤ z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  change 2*directedCut bs = z^2 + (if bs.length%2=0 then z else -z) at h
  by_cases he : bs.length%2=0 <;> simp [he] at h <;> nlinarith

/-- Positive discrete mixed difference of the reciprocal kernel. -/
theorem reciprocal_mixed_nonneg (d p q : ℝ) (hd : 0 < d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ 1/d - 1/(d+p) - 1/(d+q) + 1/(d+p+q) := by
  have hdp : 0 < d+p := by linarith
  have hdq : 0 < d+q := by linarith
  have hdpq : 0 < d+p+q := by linarith
  have h1 : 0 < d*(d+p) := mul_pos hd hdp
  have h2 : d*(d+p) ≤ (d+q)*(d+p+q) :=
    mul_le_mul (by linarith) (by linarith) hdp.le (by linarith)
  have h3 : 1/((d+q)*(d+p+q)) ≤ 1/(d*(d+p)) :=
    one_div_le_one_div_of_le h1 h2
  have hid : 1/d - 1/(d+p) - 1/(d+q) + 1/(d+p+q) =
      p*(1/(d*(d+p)) - 1/((d+q)*(d+p+q))) := by
    field_simp [hd.ne', hdp.ne', hdq.ne', hdpq.ne']
    <;> ring
  rw [hid]
  exact mul_nonneg hp (sub_nonneg.mpr h3)

end BarryKevrekidis.Cuts

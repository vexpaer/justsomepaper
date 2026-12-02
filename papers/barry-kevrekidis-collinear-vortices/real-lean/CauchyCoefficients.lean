import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Rational row coefficients of the Cauchy orthogonal transform, with
the square-root normalization removed. -/
def rowMoment {p q : ℕ} (a : Fin p → ℝ) (b c : Fin q → ℝ)
    (r t : Fin p) : ℝ :=
  ∑ s, c s/((b s-a r)^2*(b s-a t))

/-- The row inner products of the normalized Cauchy matrix imply the
off-diagonal coefficient identity by elementary partial fractions. -/
theorem rowMoment_offdiag {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hdis : ∀ s r, b s ≠ a r) (ha : Function.Injective a)
    (e : ℝ) (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-e)
    (r t : Fin p) (hrt : r ≠ t) :
    rowMoment a b c r t = 1/(d r*(a r-a t)) := by
  have hdiff : a r-a t ≠ 0 := sub_ne_zero.mpr (fun h => hrt (ha h))
  have hdiag := hrow r r
  simp only [ite_true,← pow_two] at hdiag
  have hcross := hrow r t
  simp only [if_neg hrt,zero_sub] at hcross
  have h : (a r-a t)*rowMoment a b c r t =
      (∑ s, c s/(b s-a r)^2)-
        ∑ s, c s/((b s-a r)*(b s-a t)) := by
    unfold rowMoment
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    field_simp [sub_ne_zero.mpr (hdis s r),sub_ne_zero.mpr (hdis s t)] <;> ring
  rw [hdiag,hcross] at h
  have h' : (a r-a t)*rowMoment a b c r t=1/d r := by linarith
  calc
    rowMoment a b c r t =
      ((a r-a t)*rowMoment a b c r t)/(a r-a t) := by field_simp [hdiff]
    _ = _ := by rw [h']; simp only [div_eq_mul_inv,mul_inv_rev,one_mul]; ring

/-- The row moment weighted by the first residues is obtained directly
from the column partial-fraction sum, without differentiation. -/
theorem rowMoment_weighted_sum {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (eps : ℝ) (hcol : ∀ s, (∑ t, d t/(b s-a t))=eps) (r : Fin p) :
    (∑ t, d t*rowMoment a b c r t) = eps*(∑ s, c s/(b s-a r)^2) := by
  unfold rowMoment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = (c s/(b s-a r)^2)*(∑ t, d t/(b s-a t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [hcol]; ring

/-- The diagonal coefficient follows from the weighted row sum and
off-diagonal coefficients. eps=1 in the square case and 0 in the
Cauchy-Vandermonde case. -/
theorem rowMoment_diagonal {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hdis : ∀ s r, b s ≠ a r) (ha : Function.Injective a)
    (hd : ∀ r, d r ≠ 0) (eps : ℝ) (heps : eps=0 ∨ eps=1)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-(1-eps))
    (hcol : ∀ s, (∑ t, d t/(b s-a t))=eps) (r : Fin p) :
    d r*rowMoment a b c r r =
      (eps-∑ t ∈ Finset.univ.erase r, d t/(a r-a t))/d r := by
  have h := rowMoment_weighted_sum a d b c eps hcol r
  have hdiag := hrow r r
  simp only [ite_true,← pow_two] at hdiag
  rw [hdiag] at h
  have he : eps*(1/d r-(1-eps))=eps/d r := by
    rcases heps with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  rw [he] at h
  have hsplit : (∑ t, d t*rowMoment a b c r t) =
      (∑ t ∈ Finset.univ.erase r, d t*rowMoment a b c r t)+
        d r*rowMoment a b c r r := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hoff : (∑ t ∈ Finset.univ.erase r, d t*rowMoment a b c r t) =
      (∑ t ∈ Finset.univ.erase r, d t/(a r-a t))/d r := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    have hrt := (Finset.mem_erase.mp ht).1.symm
    rw [rowMoment_offdiag a d b c hdis ha (1-eps) hrow r t hrt]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hsplit,hoff] at h
  rw [sub_div]
  linarith only [h]

/-- The scalar identity used for every mixed-charge coefficient. -/
theorem mixed_fraction_identity (x y g : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : g ≠ 0) (he : y=x+g) :
    1/(x*y^2)=(1/x-1/y)/g^2-1/(g*y^2) := by
  field_simp [hx,hy,hg]
  rw [he]
  ring

/-- Opposite-charge coefficient identity in rational normalization.
All inputs are partial-fraction/orthogonality identities, not the
desired Hessian comparison. -/
theorem mixedMoment_identity {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hdis : ∀ s r, b s ≠ a r) (ha : Function.Injective a)
    (hd : ∀ r, d r ≠ 0) (hc : ∀ s, c s ≠ 0)
    (eps : ℝ) (heps : eps=0 ∨ eps=1)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-(1-eps))
    (hcol : ∀ s, (∑ t, d t/(b s-a t))=eps)
    (hnorm : ∀ s, (∑ t, d t/(b s-a t)^2)=1/c s)
    (r : Fin p) (s : Fin q) :
    (d r*c s/(b s-a r))*(∑ t, d t*rowMoment a b c r t/(b s-a t)^2) =
      2*d r*c s/(b s-a r)^4-1/(b s-a r)^2 := by
  let g := b s-a r
  let R := ∑ t ∈ Finset.univ.erase r, d t/(a r-a t)
  have hg : g ≠ 0 := sub_ne_zero.mpr (hdis s r)
  have hR : d r*rowMoment a b c r r=(eps-R)/d r :=
    rowMoment_diagonal a d b c hdis ha hd eps heps hrow hcol r
  have hcol' : (∑ t ∈ Finset.univ.erase r, d t/(b s-a t)) = eps-d r/g := by
    have h := hcol s
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)] at h
    change _+d r/g=eps at h
    linarith only [h]
  have hnorm' : (∑ t ∈ Finset.univ.erase r, d t/(b s-a t)^2) = 1/c s-d r/g^2 := by
    have h := hnorm s
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)] at h
    change _+d r/g^2=1/c s at h
    linarith only [h]
  have htail : (∑ t ∈ Finset.univ.erase r, d t*rowMoment a b c r t/(b s-a t)^2) =
      (R-(eps-d r/g))/(d r*g^2)-(1/c s-d r/g^2)/(d r*g) := by
    rw [← hcol',← hnorm']
    unfold R
    rw [← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hrt := (Finset.mem_erase.mp ht).1.symm
    have hx : a r-a t ≠ 0 := sub_ne_zero.mpr (fun h => hrt (ha h))
    have hy : b s-a t ≠ 0 := sub_ne_zero.mpr (hdis s t)
    rw [rowMoment_offdiag a d b c hdis ha (1-eps) hrow r t hrt]
    have he : b s-a t=(a r-a t)+g := by dsimp [g]; ring
    have h := mixed_fraction_identity (a r-a t) (b s-a t) g hx hy hg he
    calc
      _ = (d t/d r)*(1/((a r-a t)*(b s-a t)^2)) := by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ = _ := by rw [h]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  change (d r*c s/g)*(∑ t, d t*rowMoment a b c r t/(b s-a t)^2)=_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),htail,hR]
  change (d r*c s/g)*
    ((R-(eps-d r/g))/(d r*g^2)-(1/c s-d r/g^2)/(d r*g)+
     (eps-R)/d r/g^2) = 2*d r*c s/g^4-1/g^2
  field_simp [hd r,hc s,hg] <;> ring

end
end BarryKevrekidis.Spectral

import WeightedHinge

namespace BarryKevrekidis.Cuts

open BigOperators Finset

noncomputable section
set_option maxHeartbeats 4000000

def ratioPenalty (r : ℝ) : ℝ := r+1/r-2

def slope (a b : ℝ) : ℝ := 1-1/(a*b)

theorem penalty_diff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ratioPenalty b-ratioPenalty a = slope a b*(b-a) := by
  unfold ratioPenalty slope
  field_simp [ha.ne', hb.ne']
  <;> ring

theorem slope_lower (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    slope a a ≤ slope a b := by
  unfold slope
  have h : 1/(a*b) ≤ 1/(a*a) :=
    one_div_le_one_div_of_le (mul_pos ha ha) (mul_le_mul_of_nonneg_left hab ha.le)
  linarith

theorem slope_upper (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    slope a b ≤ slope b b := by
  have hb := lt_of_lt_of_le ha hab
  unfold slope
  have h : 1/(b*b) ≤ 1/(a*b) :=
    one_div_le_one_div_of_le (mul_pos ha hb) (mul_le_mul_of_nonneg_right hab hb.le)
  linarith

/-- Finite right-side convex interpolation. Good can be any cone containing
the right hinge functions with thresholds at least one. -/
theorem interpolate_right (Good : (ℝ → ℝ) → Prop)
    (hzero : Good (fun _ => 0))
    (hadd : ∀ f g, Good f → Good g → Good (fun r => f r+g r))
    (hscale : ∀ (c : ℝ), 0 ≤ c → ∀ f, Good f → Good (fun r => c*f r))
    (hhinge : ∀ t : ℝ, 1 ≤ t → Good (fun r => max (r-t) 0))
    (s : Finset ℝ) (m : ℝ) (hm : m ∈ s)
    (hmax : ∀ a ∈ s, a ≤ m) (h1 : 1 ∈ s) (hge : ∀ a ∈ s, 1 ≤ a) :
    ∃ P : ℝ → ℝ, ∃ σ : ℝ,
      Good P ∧ (∀ r ∈ s, P r = ratioPenalty r) ∧
      (∀ r ≤ 1, P r = 0) ∧
      (∀ r ≥ m, P r = ratioPenalty m+σ*(r-m)) ∧
      0 ≤ σ ∧ σ ≤ slope m m := by
  classical
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    have hm1 := hge m hm
    by_cases he : m = 1
    · subst m
      refine ⟨fun _ => 0,0,hzero,?_,?_,?_,le_rfl,?_⟩
      · intro r hr
        have h : r = 1 := le_antisymm (hmax r hr) (hge r hr)
        subst r
        norm_num [ratioPenalty]
      · intros
        rfl
      · intros
        norm_num [ratioPenalty]
      · norm_num [slope]
    · have hmgt : 1 < m := lt_of_le_of_ne hm1 (Ne.symm he)
      let t := s.erase m
      have h1t : (1:ℝ) ∈ t := mem_erase.mpr ⟨Ne.symm he,h1⟩
      have ht : t.Nonempty := ⟨1,h1t⟩
      let p := t.max' ht
      have hp : p ∈ t := t.max'_mem ht
      have hps : p ∈ s := (mem_erase.mp hp).2
      have hp1 : 1 ≤ p := hge p hps
      have hpm : p < m := lt_of_le_of_ne (hmax p hps) (mem_erase.mp hp).1
      obtain ⟨P,σ,hP,hmatch,hleft,htail,hσ,hσbound⟩ :=
        ih t (erase_ssubset hm) p hp (fun a ha => t.le_max' a ha) h1t
          (fun a ha => hge a (mem_erase.mp ha).2)
      let τ := slope p m
      have hστ : σ ≤ τ := hσbound.trans (slope_lower p m (by linarith) hpm.le)
      have hτ : 0 ≤ τ := hσ.trans hστ
      have hτbound : τ ≤ slope m m := slope_upper p m (by linarith) hpm.le
      have hdiff := penalty_diff p m (by linarith) (by linarith)
      change ratioPenalty m-ratioPenalty p=τ*(m-p) at hdiff
      let Q := fun r : ℝ => P r+(τ-σ)*max (r-p) 0
      have hQ : Good Q :=
        hadd P _ hP (hscale (τ-σ) (sub_nonneg.mpr hστ) _ (hhinge p hp1))
      refine ⟨Q,τ,hQ,?_,?_,?_,hτ,hτbound⟩
      · intro r hr
        by_cases hrm : r = m
        · subst r
          unfold Q
          rw [htail m hpm.le, max_eq_left (sub_nonneg.mpr hpm.le)]
          linarith
        · have hrt : r ∈ t := mem_erase.mpr ⟨hrm,hr⟩
          have hrp := t.le_max' r hrt
          unfold Q
          rw [hmatch r hrt, max_eq_right (sub_nonpos.mpr hrp)]
          ring
      · intro r hr
        unfold Q
        rw [hleft r hr,max_eq_right (sub_nonpos.mpr (hr.trans hp1))]
        ring
      · intro r hr
        have hrp := hpm.le.trans hr
        unfold Q
        rw [htail r hrp,max_eq_left (sub_nonneg.mpr hrp)]
        linear_combination -hdiff

def rightPenalty (r : ℝ) : ℝ := if 1 ≤ r then ratioPenalty r else 0

theorem right_sum_nonneg {ι : Type*} [Fintype ι] (r w : ι → ℝ)
    (hhinge : ∀ t : ℝ, 1 ≤ t → 0 ≤ ∑ i, w i*max (r i-t) 0) :
    0 ≤ ∑ i, w i*rightPenalty (r i) := by
  classical
  let Good := fun f : ℝ → ℝ => 0 ≤ ∑ i, w i*f (r i)
  have hz : Good (fun _ => 0) := by simp [Good]
  have ha (f g : ℝ → ℝ) (hf : Good f) (hg : Good g) : Good (fun r => f r+g r) := by
    unfold Good at *
    simp_rw [mul_add, sum_add_distrib]
    exact add_nonneg hf hg
  have hc (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : Good f) :
      Good (fun r => c*f r) := by
    unfold Good at *
    have he : (∑ i, w i*(c*f (r i))) = c*(∑ i, w i*f (r i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he]
    exact mul_nonneg hc hf
  let s := insert 1 (univ.image (fun i : ι => max 1 (r i)))
  have hs : (1:ℝ) ∈ s := by simp [s]
  have hge : ∀ a ∈ s, (1:ℝ) ≤ a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact le_max_left _ _
  let m := s.max' ⟨1,hs⟩
  have hm : m ∈ s := s.max'_mem _
  obtain ⟨P,σ,hP,hmatch,hleft,_,_,_⟩ :=
    interpolate_right Good hz ha hc hhinge s m hm (fun a ha => s.le_max' a ha) hs hge
  unfold Good at hP
  have he : (∑ i, w i*rightPenalty (r i)) = ∑ i, w i*P (r i) := by
    apply sum_congr rfl
    intro i _
    by_cases h : 1 ≤ r i
    · have hr : r i ∈ s := by
        apply mem_insert_of_mem
        exact mem_image.mpr ⟨i,mem_univ _,max_eq_right h⟩
      simp [rightPenalty,h,hmatch (r i) hr]
    · simp [rightPenalty,h,hleft (r i) (le_of_not_ge h)]
  rw [he]
  exact hP

theorem penalty_reciprocal (r : ℝ) (hr : 0 < r) :
    ratioPenalty r = rightPenalty r+rightPenalty (1/r) := by
  by_cases h : 1 ≤ r
  · by_cases he : r = 1
    · subst r
      norm_num [ratioPenalty,rightPenalty]
    · have hlt : 1 < r := lt_of_le_of_ne h (Ne.symm he)
      have hnot : ¬ 1 ≤ 1/r := by
        have h' : 1/r < 1 := (div_lt_iff₀ hr).2 (by linarith)
        exact not_le_of_gt h'
      unfold rightPenalty
      rw [if_pos h, if_neg hnot, add_zero]
  · have hlt : r < 1 := lt_of_not_ge h
    have h' : 1 ≤ 1/r := (le_div_iff₀ hr).2 (by linarith)
    unfold rightPenalty
    rw [if_neg h, if_pos h', zero_add]
    unfold ratioPenalty
    field_simp [hr.ne']
    <;> ring

end
end BarryKevrekidis.Cuts

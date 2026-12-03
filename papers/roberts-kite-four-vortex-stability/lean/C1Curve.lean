module

public import KiteDynamics
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt

/-! Exact continuation bounds for the large positive root of the C1 kite curve.
This proves the branch bounds used by the spectral certificate, not its spectral
or nonlinear stability conclusions. -/

@[expose] public section

namespace KiteDynamics

open Set

noncomputable def c1K : Set ℝ := Icc (3/2) 2
noncomputable def c1L : Set ℝ := Icc (4767/4000) (617/500)

theorem c1_kiteCurve_strictAnti_k {l : ℝ} (hl : l ∈ c1L) :
    StrictAntiOn (fun k => kiteCurve k l) c1K := by
  intro x hx y hy hxy
  have hx1 : 3/2 ≤ x := hx.1
  have hy1 : 3/2 ≤ y := hy.1
  have hl1 : 1 ≤ l := by linarith [hl.1]
  have hl2 : l ≤ 5/4 := by linarith [hl.2]
  have hq : (39/4 : ℝ) ≤ (y^2+y*x+x^2)*l+(y+x)*l^2 := calc
    (39/4 : ℝ) = ((3/2)^2+(3/2)*(3/2)+(3/2)^2)*1+((3/2)+(3/2))*1^2 := by norm_num
    _ ≤ _ := by gcongr
  have hb : (23/16 : ℝ) ≤ 3-l^2 := by
    have hs : l^2 ≤ (5/4 : ℝ)^2 := by gcongr
    linarith
  have hprod : (897/64 : ℝ) ≤ (3-l^2) * ((y^2+y*x+x^2)*l+(y+x)*l^2) := calc
    (897/64 : ℝ) = (23/16)*(39/4) := by norm_num
    _ ≤ _ := by gcongr
  have hc : 5*l^3+l ≤ 5*(5/4 : ℝ)^3+5/4 := by gcongr
  have hfactor : (l^2-3)*((y^2+y*x+x^2)*l+(y+x)*l^2)+5*l^3+l < 0 := by
    nlinarith only [hprod, hc]
  have hi : kiteCurve y l - kiteCurve x l =
      (y-x)*((l^2-3)*((y^2+y*x+x^2)*l+(y+x)*l^2)+5*l^3+l) := by
    unfold kiteCurve
    ring
  apply sub_neg.mp
  rw [hi]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hfactor

theorem c1_kiteCurve_strictMono_l {k : ℝ} (hk : k ∈ c1K) :
    StrictMonoOn (kiteCurve k) c1L := by
  intro x hx y hy hxy
  have hk1 : 3/2 ≤ k := hk.1
  have hk2 : k ≤ 2 := hk.2
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hy1 : 1 ≤ y := by linarith [hy.1]
  have hx2 : x ≤ 5/4 := by linarith [hx.2]
  have hy2 : y ≤ 5/4 := by linarith [hy.2]
  have hsq : (3 : ℝ) ≤ y^2+y*x+x^2 := calc
    (3 : ℝ) = 1^2+1*1+1^2 := by norm_num
    _ ≤ _ := by gcongr
  have hcube : (4 : ℝ) ≤ y^3+y^2*x+y*x^2+x^3 := calc
    (4 : ℝ) = 1^3+1^2*1+1*1^2+1^3 := by norm_num
    _ ≤ _ := by gcongr
  have ha : 0 ≤ (y^2+y*x+x^2-3)*k^3 :=
    mul_nonneg (sub_nonneg.mpr hsq) (by positivity)
  have hb₀ : -(7/2 : ℝ) ≤ y^3+y^2*x+y*x^2+x^3-3*(y+x) := by linarith
  have hk2' : k^2 ≤ (4 : ℝ) := by
    calc k^2 ≤ (2 : ℝ)^2 := by gcongr
         _ = 4 := by norm_num
  have hb : -(14 : ℝ) ≤ (y^3+y^2*x+y*x^2+x^3-3*(y+x))*k^2 := by
    have hh := mul_le_mul_of_nonneg_right hb₀ (sq_nonneg k)
    nlinarith only [hh, hk2']
  have hc : (24 : ℝ) ≤ (5*(y^2+y*x+x^2)+1)*k := calc
    (24 : ℝ) = (5*3+1)*(3/2) := by norm_num
    _ ≤ _ := by gcongr
  have hd : (9/2 : ℝ) ≤ 3*(y^3+y^2*x+y*x^2+x^3)-3*(y+x) := by linarith
  have hfactor : 0 < (y^2+y*x+x^2-3)*k^3 +
      (y^3+y^2*x+y*x^2+x^3-3*(y+x))*k^2 + (5*(y^2+y*x+x^2)+1)*k +
      3*(y^3+y^2*x+y*x^2+x^3)-3*(y+x) := by linarith
  have hi : kiteCurve k y - kiteCurve k x = (y-x)*(
      (y^2+y*x+x^2-3)*k^3 + (y^3+y^2*x+y*x^2+x^3-3*(y+x))*k^2 +
      (5*(y^2+y*x+x^2)+1)*k + 3*(y^3+y^2*x+y*x^2+x^3)-3*(y+x)) := by
    unfold kiteCurve
    ring
  apply sub_pos.mp
  rw [hi]
  exact mul_pos (sub_pos.mpr hxy) hfactor

theorem c1_kiteCurve_unique_root {l : ℝ} (hl : l ∈ c1L) :
    ∃! k, k ∈ c1K ∧ kiteCurve k l = 0 := by
  have hl₀ : (4767/4000 : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc]
  have hl₁ : (617/500 : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc]
  have hk₀ : (3/2 : ℝ) ∈ c1K := by norm_num [c1K, Set.mem_Icc]
  have hk₁ : (2 : ℝ) ∈ c1K := by norm_num [c1K, Set.mem_Icc]
  have hp : 0 < kiteCurve (3/2) l :=
    lt_of_lt_of_le (by norm_num [kiteCurve]) ((c1_kiteCurve_strictMono_l hk₀).monotoneOn hl₀ hl hl.1)
  have hn : kiteCurve 2 l < 0 :=
    lt_of_le_of_lt ((c1_kiteCurve_strictMono_l hk₁).monotoneOn hl hl₁ hl.2) (by norm_num [kiteCurve])
  have hcont : ContinuousOn (fun k : ℝ => kiteCurve k l) c1K := by
    unfold kiteCurve
    exact (by fun_prop : Continuous (fun k : ℝ =>
      (l^2-3)*(k^3*l+k^2*l^2) + (5*l^3+l)*k + 3*l^4-3*l^2-2)).continuousOn
  obtain ⟨k, hk, hz⟩ := intermediate_value_Icc' (by norm_num : (3/2 : ℝ) ≤ 2)
    hcont (show (0 : ℝ) ∈ Icc (kiteCurve 2 l) (kiteCurve (3/2) l) from ⟨hn.le, hp.le⟩)
  refine ⟨k, ⟨hk, hz⟩, ?_⟩
  intro j hj
  exact (c1_kiteCurve_strictAnti_k hl).injOn hj.1 hk (hj.2.trans hz.symm)

theorem c1_kiteCurve_roots_strictMono {l₁ l₂ k₁ k₂ : ℝ}
    (hl₁ : l₁ ∈ c1L) (hl₂ : l₂ ∈ c1L) (hl : l₁ < l₂)
    (hk₁ : k₁ ∈ c1K) (hk₂ : k₂ ∈ c1K)
    (hz₁ : kiteCurve k₁ l₁ = 0) (hz₂ : kiteCurve k₂ l₂ = 0) : k₁ < k₂ := by
  by_contra! h
  have ha := (c1_kiteCurve_strictAnti_k hl₂).antitoneOn hk₂ hk₁ h
  have hb := c1_kiteCurve_strictMono_l hk₁ hl₁ hl₂ hl
  rw [hz₂] at ha
  rw [hz₁] at hb
  exact (not_lt_of_ge ha) hb


/-- The continuation crosses the zero-circulation shape exactly once. -/
theorem c1_kiteCurve_unique_sqrtThree_crossing :
    ∃! l, l ∈ c1L ∧ kiteCurve (Real.sqrt 3) l = 0 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have ha : (34641/20000 : ℝ) ≤ Real.sqrt 3 := by
    have hq : (34641/20000 : ℝ)^2 ≤ (Real.sqrt 3)^2 := by rw [hs]; norm_num
    exact le_of_sq_le_sq hq hn
  have hb : Real.sqrt 3 ≤ (1733/1000 : ℝ) := by
    have hq : (Real.sqrt 3)^2 ≤ (1733/1000 : ℝ)^2 := by rw [hs]; norm_num
    exact le_of_sq_le_sq hq (by norm_num)
  have hk : Real.sqrt 3 ∈ c1K := ⟨by linarith, by linarith⟩
  have hl₀ : (4767/4000 : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc]
  have hl₁ : (617/500 : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc]
  have hlow : kiteCurve (Real.sqrt 3) (4767/4000) < 0 := by
    have hh := (c1_kiteCurve_strictAnti_k hl₀).antitoneOn
      (show (34641/20000 : ℝ) ∈ c1K by norm_num [c1K, Set.mem_Icc]) hk ha
    exact lt_of_le_of_lt hh (by norm_num [kiteCurve])
  have hhigh : 0 < kiteCurve (Real.sqrt 3) (617/500) := by
    have hh := (c1_kiteCurve_strictAnti_k hl₁).antitoneOn hk
      (show (1733/1000 : ℝ) ∈ c1K by norm_num [c1K, Set.mem_Icc]) hb
    exact lt_of_lt_of_le (by norm_num [kiteCurve]) hh
  have hcont : ContinuousOn (kiteCurve (Real.sqrt 3)) c1L := by
    exact (by unfold kiteCurve; fun_prop : Continuous (kiteCurve (Real.sqrt 3))).continuousOn
  obtain ⟨l, hl, hz⟩ := intermediate_value_Icc (by norm_num : (4767/4000 : ℝ) ≤ 617/500)
    hcont (show (0 : ℝ) ∈ Icc (kiteCurve (Real.sqrt 3) (4767/4000))
      (kiteCurve (Real.sqrt 3) (617/500)) from ⟨hlow.le, hhigh.le⟩)
  refine ⟨l, ⟨hl, hz⟩, ?_⟩
  intro t ht
  exact (c1_kiteCurve_strictMono_l hk).injOn ht.1 hl (ht.2.trans hz.symm)

/-- The C1 spectral certificate's strict discriminant bound rules out a
frequency ratio of 2 or more. This is the algebraic implication used in the
manuscript; it does not assert that the bound holds along the whole branch. -/
theorem c1_frequency_ratio_bounds {s₁ s₂ T D : ℝ} (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (hT : T = s₁ + s₂) (hD : D = s₁*s₂) (hcert : 0 < 25*D - 4*T^2) :
    Real.sqrt s₁ < Real.sqrt s₂ ∧ Real.sqrt s₂ < 2*Real.sqrt s₁ := by
  have h₂ : 0 < s₂ := h₁.trans h₁₂
  have hsign : 0 < 4*s₂-s₁ := by linarith
  have hp : 0 < (4*s₁-s₂)*(4*s₂-s₁) := by
    rw [hT, hD] at hcert
    convert hcert using 1
    ring
  have hs : s₂ < 4*s₁ := by
    have := pos_of_mul_pos_left hp hsign.le
    linarith
  have hs₁ := Real.sq_sqrt h₁.le
  have hs₂ := Real.sq_sqrt h₂.le
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hsq : (Real.sqrt s₂)^2 ≤ (Real.sqrt s₁)^2 := by gcongr
    linarith
  · by_contra! h
    have hsq : (2*Real.sqrt s₁)^2 ≤ (Real.sqrt s₂)^2 := by gcongr
    nlinarith only [hsq, hs₁, hs₂, hs]

/-- All C1 rectangle shapes have nonzero separation and circulation denominator,
and their normalized angular velocity is strictly positive. -/
theorem c1_rotation_nonzero {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L) :
    0 < k+l ∧ 0 < k^2+2*k*l-1 ∧ 0 < kiteOmega (kiteCirculation k l) k l := by
  have hk₀ : 3/2 ≤ k := hk.1
  have hl₀ : 1 ≤ l := by linarith [hl.1]
  have hkpos : 0 < k := by linarith
  have hlpos : 0 < l := by linarith
  have hksq : (9/4 : ℝ) ≤ k^2 := calc
    (9/4 : ℝ) = (3/2)^2 := by norm_num
    _ ≤ _ := by gcongr
  have hkl : 0 ≤ k*l := mul_nonneg hkpos.le hlpos.le
  have hp : 0 < k^2+2*k*l-1 := by linarith only [hksq, hkl]
  have hkden : 0 < 1+k^2 := by positivity
  have hlden : 0 < 1+l^2 := by positivity
  have hform : kiteOmega (kiteCirculation k l) k l =
      (5*k^2+k^3*l+9*k*l-3)/(2*(1+k^2)*(k^2+2*k*l-1)) := by
    unfold kiteOmega kiteCirculation
    field_simp [hkden.ne', hlden.ne', hp.ne']
    ring_nf
    have hp' : -1 + k*l*2 + k^2 ≠ 0 := by
      intro h
      linarith only [h, hp]
    field_simp [hp']
    ring
  have hkl3 : 0 ≤ k^3*l := by positivity
  refine ⟨by linarith, hp, ?_⟩
  rw [hform]
  exact div_pos (by linarith only [hksq, hkl, hkl3]) (by positivity)

/-- The unique rectangle root corresponds to a solution of the actual real
point-vortex equations, without additional side assumptions on the angle or
circulation denominator. -/
theorem c1_kite_root_solves {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hz : kiteCurve k l = 0) (t : ℝ) :
    SolvesAt (fourCirculations (kiteCirculation k l))
      (rigidRotation (kite k l) (0, kiteRotationCenterY (kiteCirculation k l) k l)
        (kiteOmega (kiteCirculation k l) k l)) t := by
  obtain ⟨hsep, hp, hw⟩ := c1_rotation_nonzero hk hl
  exact rotatingKiteCurveSolves hz hsep.ne' hp.ne' hw.ne' t

/-- For the physical circulation, the mixed-sign part of this continuation is
exactly the portion after the unique crossing at k = sqrt(3). -/
theorem c1_mixed_sign_after_crossing {k l l₀ : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hl₀ : l₀ ∈ c1L)
    (hz : kiteCurve k l = 0) (hz₀ : kiteCurve (Real.sqrt 3) l₀ = 0) :
    kiteCirculation k l < 0 ↔ l₀ < l := by
  obtain ⟨hsep, hp, _⟩ := c1_rotation_nonzero hk hl
  have hkpos : 0 < k := by linarith [hk.1]
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsk : Real.sqrt 3 ∈ c1K := by
    have ha : (3/2 : ℝ) ≤ Real.sqrt 3 :=
      le_of_sq_le_sq (by rw [hs]; norm_num) hs₀
    have hb : Real.sqrt 3 ≤ (2 : ℝ) :=
      le_of_sq_le_sq (by rw [hs]; norm_num) (by norm_num)
    exact ⟨ha, hb⟩
  have hm : kiteCirculation k l =
      (k*(k+l)*(l^2+1)/(2*(1+k^2)*(k^2+2*k*l-1)))*(3-k^2) := by
    unfold kiteCirculation
    ring
  have hf : 0 < k*(k+l)*(l^2+1)/(2*(1+k^2)*(k^2+2*k*l-1)) := by positivity
  have hneg : kiteCirculation k l < 0 ↔ 3-k^2 < 0 := by
    rw [hm]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := 3-k^2) (c := 0) hf)
  rw [hneg, sub_neg]
  constructor
  · intro h
    by_contra! hll
    have hk' : k ≤ Real.sqrt 3 := by
      rcases lt_or_eq_of_le hll with hlt | heq
      · exact (c1_kiteCurve_roots_strictMono hl hl₀ hlt hk hsk hz hz₀).le
      · subst l₀
        exact le_of_eq ((c1_kiteCurve_strictAnti_k hl).injOn hk hsk (hz.trans hz₀.symm))
    have hsq : k^2 ≤ (Real.sqrt 3)^2 := by gcongr
    linarith only [h, hs, hsq]
  · intro h
    have hk' := c1_kiteCurve_roots_strictMono hl₀ hl h hsk hk hz₀ hz
    by_contra! hh
    have hle : k ≤ Real.sqrt 3 := le_of_sq_le_sq (by rw [hs]; exact hh) hs₀
    exact (not_lt_of_ge hle) hk'

end KiteDynamics

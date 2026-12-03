module

public import C1CoveredParts

@[expose] public section

namespace KiteDynamics
open Set C1Intervals

theorem c1CirculationExpr_eval (k l : ℝ) :
    (c1CirculationExpr .k .l).eval k l = kiteCirculation k l := by
  have eval_div (a b : Expr) :
      (a/b : Expr).eval k l = a.eval k l / b.eval k l := by
    change a.eval k l * (b.eval k l)⁻¹ = a.eval k l / b.eval k l
    rw [div_eq_mul_inv]
  simp [c1CirculationExpr, eval_div, kiteCirculation, Expr.eval]

theorem c1_discriminant_identity (k l : ℝ) :
    c1ReducedDiscriminant k l = c1ReducedTrace k l ^ 2 - 4*c1ReducedDet k l := by
  have h4 : (4 : Expr).eval k l = 4 := by simpa only [Nat.cast_ofNat] using Expr.eval_ofNat k l 4
  have h0 : (0 : Expr).eval k l = 0 := by simpa only [Nat.cast_zero] using Expr.eval_ofNat k l 0
  simp only [c1ReducedDiscriminant,c1ReducedTrace,c1ReducedDet,c1DiscriminantExpr,
    c1TraceExpr,c1DetExpr,Expr.eval_add,Expr.eval_sub,Expr.eval_mul,
    Expr.eval_pow,h4,h0]
  ring

/-- Whole-window margins and strict decrease on the uniquely defined
root branch. These invariants are for the reduced linearization formula,
not a proof of the gauge reduction or of nonlinear stability. -/
theorem c1_whole_window_bounds {g : ℝ → ℝ}
    (hg : ∀ l ∈ c1L, g l ∈ c1K ∧ kiteCurve (g l) l = 0) :
    (∀ l ∈ c1L, 0 < c1ReducedTrace (g l) l ∧ 0 < c1ReducedDet (g l) l ∧
      0 < 25*c1ReducedDet (g l) l - 4*c1ReducedTrace (g l) l ^ 2) ∧
    StrictAntiOn (fun l => c1ReducedDiscriminant (g l) l) c1L ∧
    StrictAntiOn (fun l => kiteCirculation (g l) l) c1L := by
  have ha : ((4767/4000 : ℚ) : ℝ) ∈ c1L := by norm_num [c1L,Set.mem_Icc]
  have hb : ((617/500 : ℚ) : ℝ) ∈ c1L := by norm_num [c1L,Set.mem_Icc]
  simpa [C1BoundsOn,c1L,c1CirculationExpr_eval] using C1Cover.sound c1WholeCover ha hb hg

/-- Uniqueness throughout the entire certified spectral window, with the
previous strict rational bracket for the unique reduced collision. -/
theorem c1_hopf_discriminant_unique_on_window :
    ∃! l : ℝ, l ∈ c1L ∧
      (∃ k : ℝ, k ∈ c1K ∧ kiteCurve k l = 0 ∧ c1ReducedDiscriminant k l = 0) := by
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have hanti := (c1_whole_window_bounds hg).2.1
  obtain ⟨k,l,hk,hla,hlb,hF,hD⟩ := c1_hopf_discriminant_zero
  have hla' : (4767/4000 : ℝ) < l :=
    (by norm_num [hopfLoQ] : (4767/4000 : ℝ) < hopfLoQ).trans hla
  have hlb' : l < (617/500 : ℝ) :=
    hlb.trans (by norm_num [hopfHiQ] : (hopfHiQ : ℝ) < 617/500)
  have hl : l ∈ c1L := ⟨hla'.le,hlb'.le⟩
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  rw [heq] at hD
  refine ⟨l, ⟨hl,g l,(hg l hl).1,(hg l hl).2,hD⟩,?_⟩
  intro t ht
  obtain ⟨ht,j,hj,hFj,hDj⟩ := ht
  have hjg : j = g t := (c1_kiteCurve_strictAnti_k ht).injOn hj (hg t ht).1
    (hFj.trans (hg t ht).2.symm)
  rw [hjg] at hDj
  exact hanti.injOn ht hl (hDj.trans hD.symm)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Convert the collision bracket in the shape ordinate to a strict
interval for the original circulation parameter. -/
theorem c1_hopf_physical_circulation_bracket {k l : ℝ} (hk : k ∈ c1K)
    (hl : hopfWindowL.contains l) (hz : kiteCurve k l = 0) :
    -(133786199/1000000000 : ℝ) < kiteCirculation k l ∧
      kiteCirculation k l < -(133786197/1000000000 : ℝ) := by
  have hK := c1_root_in_hopf_window hk hl hz
  have hLo := certPos_sound (e := c1CirculationExpr .k .l - Expr.lit (-(133786199/1000000000)))
    hK hl (by decide +kernel)
  have hHi := certNeg_sound (e := c1CirculationExpr .k .l - Expr.lit (-(133786197/1000000000)))
    hK hl (by decide +kernel)
  simp only [Expr.eval_sub,c1CirculationExpr_eval,Expr.eval,Rat.cast_neg,Rat.cast_div,
    Rat.cast_ofNat] at hLo hHi
  exact ⟨sub_pos.mp hLo, sub_neg.mp hHi⟩


/-- On the certified branch different sides of the collision correspond
to opposite signs of the discriminant. -/
theorem c1_discriminant_signs_on_window {k l k₀ l₀ : ℝ}
    (hl : l ∈ c1L) (hl₀ : l₀ ∈ c1L) (hk : k ∈ c1K) (hk₀ : k₀ ∈ c1K)
    (hF : kiteCurve k l = 0) (hF₀ : kiteCurve k₀ l₀ = 0)
    (hzero : c1ReducedDiscriminant k₀ l₀ = 0) :
    (0 < c1ReducedDiscriminant k l ↔ l < l₀) ∧
    (c1ReducedDiscriminant k l < 0 ↔ l₀ < l) := by
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have hanti := (c1_whole_window_bounds hg).2.1
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have heq₀ : k₀ = g l₀ := (c1_kiteCurve_strictAnti_k hl₀).injOn hk₀ (hg l₀ hl₀).1
    (hF₀.trans (hg l₀ hl₀).2.symm)
  rw [heq₀] at hzero
  rw [heq]
  have hpos (hlt : l < l₀) : 0 < c1ReducedDiscriminant (g l) l := by
    have hh := hanti hl hl₀ hlt
    simpa only [hzero] using hh
  have hneg (hlt : l₀ < l) : c1ReducedDiscriminant (g l) l < 0 := by
    have hh := hanti hl₀ hl hlt
    simpa only [hzero] using hh
  refine ⟨⟨?_,hpos⟩,⟨?_,hneg⟩⟩
  · intro h
    rcases lt_trichotomy l l₀ with hl' | rfl | hl'
    · exact hl'
    · exact (h.ne' hzero).elim
    · exact (not_lt_of_ge (hneg hl').le h).elim
  · intro h
    rcases lt_trichotomy l₀ l with hl' | rfl | hl'
    · exact hl'
    · exact (h.ne hzero).elim
    · exact (not_lt_of_ge (hpos hl').le h).elim


/-- The positive-discriminant side of the certified reduced polynomial has
two distinct positive squared frequencies with frequency ratio below two. -/
theorem c1_elliptic_frequencies_on_window {k l : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hF : kiteCurve k l = 0)
    (hΔ : 0 < c1ReducedDiscriminant k l) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧ c1ReducedTrace k l = s₁+s₂ ∧
      c1ReducedDet k l = s₁*s₂ ∧
      Real.sqrt s₁ < Real.sqrt s₂ ∧ Real.sqrt s₂ < 2*Real.sqrt s₁ := by
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have h := (c1_whole_window_bounds hg).1 l hl
  rw [← heq] at h
  obtain ⟨hT,hD,hR⟩ := h
  let T := c1ReducedTrace k l
  let t := Real.sqrt (c1ReducedDiscriminant k l)
  have ht : 0 < t := Real.sqrt_pos_of_pos hΔ
  have htsq : t^2 = T^2-4*c1ReducedDet k l := by
    dsimp [t,T]
    rw [Real.sq_sqrt hΔ.le,c1_discriminant_identity]
  have htT : t < T := by
    by_contra! hh
    have hsq : T^2 ≤ t^2 := by gcongr
    linarith only [htsq,hsq,hD]
  let s₁ := (T-t)/2
  let s₂ := (T+t)/2
  have hs₁ : 0 < s₁ := by dsimp [s₁]; linarith only [htT]
  have hs₁₂ : s₁ < s₂ := by dsimp [s₁,s₂]; linarith only [ht]
  have hsT : c1ReducedTrace k l = s₁+s₂ := by change T = s₁+s₂; dsimp [s₁,s₂]; ring
  have hsD : c1ReducedDet k l = s₁*s₂ := by dsimp [s₁,s₂]; nlinarith only [htsq]
  exact ⟨s₁,s₂,hs₁,hs₁₂,hsT,hsD,c1_frequency_ratio_bounds hs₁ hs₁₂ hsT hsD hR⟩

end KiteDynamics

module

public import VortexFrame
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace KiteDynamics

noncomputable section

/-- Translate every vortex by a common vector. -/
def shiftConfiguration {n : ℕ} (d : ℝ × ℝ) (z : Configuration n) : Configuration n :=
  fun i => ((z i).1+d.1, (z i).2+d.2)

theorem distanceSq_shift {n : ℕ} (d : ℝ × ℝ) (z : Configuration n) (i j : Fin n) :
    distanceSq (shiftConfiguration d z) i j = distanceSq z i j := by
  unfold distanceSq shiftConfiguration
  ring

theorem velocity_shift {n : ℕ} (γ : Fin n → ℝ) (d : ℝ × ℝ) (z : Configuration n) (i : Fin n) :
    velocity γ (shiftConfiguration d z) i = velocity γ z i := by
  unfold velocity
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    unfold pairX
    rw [distanceSq_shift]
    simp only [shiftConfiguration]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    unfold pairY
    rw [distanceSq_shift]
    simp only [shiftConfiguration]
    ring

theorem solvesAt_shift {n : ℕ} {γ : Fin n → ℝ} {z : ℝ → Configuration n} {t : ℝ}
    (hs : SolvesAt γ z t) (d : ℝ × ℝ) :
    SolvesAt γ (fun s => shiftConfiguration d (z s)) t := by
  constructor
  · intro i j h
    apply hs.1
    apply Prod.ext
    · have e := congrArg Prod.fst h
      dsimp [shiftConfiguration] at e
      linarith
    · have e := congrArg Prod.snd h
      dsimp [shiftConfiguration] at e
      linarith
  · intro i
    change HasDerivAt (fun s => (z s i).1+d.1)
      (velocity γ (shiftConfiguration d (z t)) i).1 t ∧
      HasDerivAt (fun s => (z s i).2+d.2)
      (velocity γ (shiftConfiguration d (z t)) i).2 t
    rw [velocity_shift]
    exact ⟨(hs.2 i).1.add_const _,(hs.2 i).2.add_const _⟩

theorem solvesAt_rotate {n : ℕ} {γ : Fin n → ℝ} {z : ℝ → Configuration n} {t : ℝ}
    (hs : SolvesAt γ z t) (c : ℝ × ℝ) (θ : ℝ) :
    SolvesAt γ (fun s i => rotateAbout c θ (z s i)) t := by
  constructor
  · intro i j hij
    by_contra hne
    have hd := distanceSq_rotate (z t) c θ i j
    have hzero : distanceSq (fun k => rotateAbout c θ (z t k)) i j = 0 := by
      simp [distanceSq,hij]
    have H : distanceSq (z t) i j = 0 := hd ▸ hzero
    unfold distanceSq at H
    have hx : ((z t i).1-(z t j).1)^2 = 0 := by
      nlinarith only [H,sq_nonneg ((z t i).2-(z t j).2)]
    have hy : ((z t i).2-(z t j).2)^2 = 0 := by
      nlinarith only [H,sq_nonneg ((z t i).1-(z t j).1)]
    exact hne (hs.1 (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))))
  · intro i
    have hx := hs.2 i |>.1
    have hy := hs.2 i |>.2
    change HasDerivAt (fun s => (rotateAbout c θ (z s i)).1)
      (velocity γ (fun j => rotateAbout c θ (z t j)) i).1 t ∧
      HasDerivAt (fun s => (rotateAbout c θ (z s i)).2)
      (velocity γ (fun j => rotateAbout c θ (z t j)) i).2 t
    rw [velocity_rotate]
    exact ⟨(((hx.sub_const _).const_mul _).sub ((hy.sub_const _).const_mul _)).const_add _,
      (((hx.sub_const _).const_mul _).add ((hy.sub_const _).const_mul _)).const_add _⟩

private theorem halfBaseX_shift (d : ℝ × ℝ) (z : Configuration 4) :
    halfBaseX (shiftConfiguration d z) = halfBaseX z := by
  unfold halfBaseX shiftConfiguration
  ring

private theorem halfBaseY_shift (d : ℝ × ℝ) (z : Configuration 4) :
    halfBaseY (shiftConfiguration d z) = halfBaseY z := by
  unfold halfBaseY shiftConfiguration
  ring

theorem baseFrame_shift (d : ℝ × ℝ) (z : Configuration 4) (i : Fin 4) :
    baseFrame (shiftConfiguration d z) i = baseFrame z i := by
  have hx : rawMidpointX (shiftConfiguration d z) i = rawMidpointX z i := by
    unfold rawMidpointX shiftConfiguration
    ring
  have hy : rawMidpointY (shiftConfiguration d z) i = rawMidpointY z i := by
    unfold rawMidpointY shiftConfiguration
    ring
  simp only [baseFrame,halfBaseX_shift,halfBaseY_shift,hx,hy]

theorem baseFrame_rotate (z : Configuration 4) (c : ℝ × ℝ) (θ : ℝ) (i : Fin 4) :
    baseFrame (fun j => rotateAbout c θ (z j)) i = baseFrame z i := by
  let w : Configuration 4 := fun j => rotateAbout c θ (z j)
  let C := Real.cos θ
  let S := Real.sin θ
  have ha : halfBaseX w = C*halfBaseX z-S*halfBaseY z := by
    unfold w C S halfBaseX halfBaseY rotateAbout rotateVector
    ring
  have hb : halfBaseY w = S*halfBaseX z+C*halfBaseY z := by
    unfold w C S halfBaseX halfBaseY rotateAbout rotateVector
    ring
  have hx : rawMidpointX w i = C*rawMidpointX z i-S*rawMidpointY z i := by
    unfold w C S rawMidpointX rawMidpointY rotateAbout rotateVector
    ring
  have hy : rawMidpointY w i = S*rawMidpointX z i+C*rawMidpointY z i := by
    unfold w C S rawMidpointX rawMidpointY rotateAbout rotateVector
    ring
  have hunit : S^2+C^2 = 1 := Real.sin_sq_add_cos_sq θ
  have hr : halfBaseNorm (halfBaseX w) (halfBaseY w) =
      halfBaseNorm (halfBaseX z) (halfBaseY z) := by
    unfold halfBaseNorm
    rw [ha,hb]
    congr 1
    linear_combination (halfBaseX z^2+halfBaseY z^2)*hunit
  change baseFrame w i = _
  ext <;> simp only [baseFrame,hr] <;> simp only [ha,hb,hx,hy,div_eq_mul_inv]
  · linear_combination ((halfBaseX z*rawMidpointX z i+halfBaseY z*rawMidpointY z i)*
      (halfBaseNorm (halfBaseX z) (halfBaseY z))⁻¹)*hunit
  · linear_combination ((halfBaseX z*rawMidpointY z i-halfBaseY z*rawMidpointX z i)*
      (halfBaseNorm (halfBaseX z) (halfBaseY z))⁻¹)*hunit

/-- The intrinsic shape is the horizontal chart, and its width is positive
whenever the ordered base vortices are distinct. -/
theorem baseFrame_chart (z : Configuration 4) (hz : CollisionFree z) :
    let q := halfBaseNorm (halfBaseX z) (halfBaseY z)
    0 < q ∧ baseFrame z =
      gaugeChart q (baseFrame z 2).1 (baseFrame z 3).1
        (baseFrame z 2).2 (baseFrame z 3).2 := by
  let a := halfBaseX z
  let b := halfBaseY z
  let q := halfBaseNorm a b
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! H
    have h : z 1 = z 0 := by
      apply Prod.ext
      · have hA := H.1
        dsimp [a,halfBaseX] at hA
        linarith
      · have hB := H.2
        dsimp [b,halfBaseY] at hB
        linarith
    have hh := hz h
    norm_num at hh
  have hs : 0 < a^2+b^2 := by rcases hne with h | h <;> positivity
  have hq : 0 < q := Real.sqrt_pos.2 hs
  have hqq : q^2 = a^2+b^2 := Real.sq_sqrt hs.le
  change 0 < q ∧ _
  refine ⟨hq,?_⟩
  have hx0 : rawMidpointX z 0 = -a := by unfold a halfBaseX rawMidpointX; ring
  have hy0 : rawMidpointY z 0 = -b := by unfold b halfBaseY rawMidpointY; ring
  have hx1 : rawMidpointX z 1 = a := by unfold a halfBaseX rawMidpointX; ring
  have hy1 : rawMidpointY z 1 = b := by unfold b halfBaseY rawMidpointY; ring
  funext i
  fin_cases i
  · change (a/q*rawMidpointX z 0+b/q*rawMidpointY z 0,
        a/q*rawMidpointY z 0-b/q*rawMidpointX z 0) = (-q,0)
    rw [hx0,hy0]
    ext <;> field_simp [hq.ne'] <;> nlinarith only [hqq]
  · change (a/q*rawMidpointX z 1+b/q*rawMidpointY z 1,
        a/q*rawMidpointY z 1-b/q*rawMidpointX z 1) = (q,0)
    rw [hx1,hy1]
    ext <;> field_simp [hq.ne'] <;> nlinarith only [hqq]
  · exact Prod.ext rfl rfl
  · exact Prod.ext rfl rfl

theorem baseFrame_eq_fixed_rigid (z : Configuration 4) (hz : CollisionFree z) :
    ∃ d : ℝ × ℝ, ∃ θ : ℝ,
      baseFrame z = fun j => rotateAbout (0,0) θ (shiftConfiguration d z j) := by
  let a := halfBaseX z
  let b := halfBaseY z
  let q := halfBaseNorm a b
  let w : ℂ := ⟨a,b⟩
  let d : ℝ × ℝ := (-((z 0).1+(z 1).1)/2, -((z 0).2+(z 1).2)/2)
  have hq : 0 < q := (baseFrame_chart z hz).1
  have hn : ‖w‖ = q := by
    unfold q halfBaseNorm
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (a*a+b*b) = _
    congr 1
    ring
  have hw : w ≠ 0 := by
    intro hl
    rw [hl,norm_zero] at hn
    linarith
  have hcos : Real.cos w.arg = a/q := by rw [Complex.cos_arg hw,hn]
  have hsin : Real.sin w.arg = b/q := by rw [Complex.sin_arg,hn]
  refine ⟨d,-w.arg,?_⟩
  funext i
  ext <;>
    simp only [baseFrame,rotateAbout,rotateVector,shiftConfiguration,Real.cos_neg,Real.sin_neg,hcos,hsin,
      zero_add,sub_zero] <;>
    simp only [d,a,b,q,rawMidpointX,rawMidpointY] <;> ring

/-- Differentiate the base-frame shape of an arbitrary actual solution.
The reference configuration need not be horizontal or centered, and no
time-dependent choice of angle is differentiated. -/
theorem base_frame_velocity_any_solution
    {γ : Fin 4 → ℝ} {z : ℝ → Configuration 4} {t : ℝ}
    (hsol : SolvesAt γ z t) (i : Fin 4) :
    let q := halfBaseNorm (halfBaseX (z t)) (halfBaseY (z t))
    let x := (baseFrame (z t) 2).1
    let X := (baseFrame (z t) 3).1
    let y := (baseFrame (z t) 2).2
    let Y := (baseFrame (z t) 3).2
    HasDerivAt (fun s => (baseFrame (z s) i).1) (gaugeVelocity γ q x X y Y i).1 t ∧
    HasDerivAt (fun s => (baseFrame (z s) i).2) (gaugeVelocity γ q x X y Y i).2 t := by
  obtain ⟨d,θ,hθ⟩ := baseFrame_eq_fixed_rigid (z t) hsol.1
  let w : ℝ → Configuration 4 := fun s j => rotateAbout (0,0) θ (shiftConfiguration d (z s) j)
  have hw : SolvesAt γ w t := solvesAt_rotate (solvesAt_shift hsol d) (0,0) θ
  have he : w t = baseFrame (z t) := hθ.symm
  have h := baseFrame_chart (z t) hsol.1
  have ht := base_frame_velocity_at_chart hw (he.trans h.2) h.1 i
  have hframe (s : ℝ) : baseFrame (w s) i = baseFrame (z s) i := by
    unfold w
    rw [baseFrame_rotate,baseFrame_shift]
  have hx : (fun s => (baseFrame (w s) i).1) = fun s => (baseFrame (z s) i).1 := by
    funext s; rw [hframe]
  have hy : (fun s => (baseFrame (w s) i).2) = fun s => (baseFrame (z s) i).2 := by
    funext s; rw [hframe]
  rw [hx,hy] at ht
  exact ht

end
end KiteDynamics

module

public import VortexGauge

@[expose] public section

namespace KiteDynamics

noncomputable section

/-- Half the coordinate differences between the right and left base vortices. -/
def halfBaseX (z : Configuration 4) : ℝ := ((z 1).1-(z 0).1)/2
def halfBaseY (z : Configuration 4) : ℝ := ((z 1).2-(z 0).2)/2
def halfBaseNorm (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)

def rawMidpointX (z : Configuration 4) (i : Fin 4) : ℝ :=
  (z i).1-((z 0).1+(z 1).1)/2
def rawMidpointY (z : Configuration 4) (i : Fin 4) : ℝ :=
  (z i).2-((z 0).2+(z 1).2)/2

/-- The normalized projection onto the base unit vector and its ninety-degree
rotation; the chart is intrinsic and does not choose an angle branch. -/
def baseFrame (z : Configuration 4) (i : Fin 4) : ℝ × ℝ :=
  let a := halfBaseX z
  let b := halfBaseY z
  let r := halfBaseNorm a b
  let x := rawMidpointX z i
  let y := rawMidpointY z i
  (a/r*x+b/r*y, a/r*y-b/r*x)

private theorem aligned_unit_components {a b : ℝ → ℝ} {t da db q : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (ha₀ : a t = q) (hb₀ : b t = 0) (hq : 0 < q) :
    (fun s => a s / halfBaseNorm (a s) (b s)) t = 1 ∧
    (fun s => b s / halfBaseNorm (a s) (b s)) t = 0 ∧
    HasDerivAt (fun s => a s / halfBaseNorm (a s) (b s)) 0 t ∧
    HasDerivAt (fun s => b s / halfBaseNorm (a s) (b s)) (db/q) t := by
  let R (s : ℝ) := a s ^ 2 + b s ^ 2
  have hR : R t = q^2 := by simp [R, ha₀, hb₀]
  have hRne : R t ≠ 0 := by rw [hR]; positivity
  have hr : halfBaseNorm (a t) (b t) = q := by
    unfold halfBaseNorm
    change Real.sqrt (R t) = q
    rw [hR, Real.sqrt_sq_eq_abs, abs_of_pos hq]
  have hdR : HasDerivAt R (2*q*da) t := by
    have h := (ha.pow 2).add (hb.pow 2)
    change HasDerivAt R _ t at h
    simpa [ha₀, hb₀] using h
  have hdr : HasDerivAt (fun s => halfBaseNorm (a s) (b s)) da t := by
    have hs := (Real.hasDerivAt_sqrt hRne).comp t hdR
    convert hs using 1
    · rfl
    · change da = (1/(2*halfBaseNorm (a t) (b t)))*(2*q*da)
      rw [hr]
      field_simp
  have hne : (fun s => halfBaseNorm (a s) (b s)) t ≠ 0 := by simp [hr, hq.ne']
  refine ⟨by change a t / halfBaseNorm (a t) (b t) = 1; rw [hr, ha₀, div_self hq.ne'],by simp [hb₀],?_,?_⟩
  · have h := ha.div hdr hne
    convert h using 1
    change 0 = (da*halfBaseNorm (a t) (b t)-a t*da)/(halfBaseNorm (a t) (b t))^2
    rw [hr, ha₀, mul_comm q da, sub_self, zero_div]
  · have h := hb.div hdr hne
    convert h using 1
    change db/q = (db*halfBaseNorm (a t) (b t)-b t*da)/(halfBaseNorm (a t) (b t))^2
    rw [hr, hb₀, zero_mul, sub_zero]
    field_simp [hq.ne']

/-- At a horizontal reference configuration, the derivative of the actual
shape coordinates of a solution is the midpoint-subtracted, spin-subtracted
vortex field. No rotating-frame ODE is assumed. -/
theorem base_frame_velocity_at_chart
    {γ : Fin 4 → ℝ} {z : ℝ → Configuration 4} {t q x X y Y : ℝ}
    (hsol : SolvesAt γ z t) (hchart : z t = gaugeChart q x X y Y) (hq : 0 < q)
    (i : Fin 4) :
    HasDerivAt (fun s => (baseFrame (z s) i).1) (gaugeVelocity γ q x X y Y i).1 t ∧
    HasDerivAt (fun s => (baseFrame (z s) i).2) (gaugeVelocity γ q x X y Y i).2 t := by
  let v := velocity γ (z t)
  have ha := ((hsol.2 1).1.sub (hsol.2 0).1).div_const 2
  have hb := ((hsol.2 1).2.sub (hsol.2 0).2).div_const 2
  change HasDerivAt (fun s => halfBaseX (z s)) (((v 1).1-(v 0).1)/2) t at ha
  change HasDerivAt (fun s => halfBaseY (z s)) (((v 1).2-(v 0).2)/2) t at hb
  have ha₀ : halfBaseX (z t) = q := by rw [hchart]; simp [halfBaseX,gaugeChart]
  have hb₀ : halfBaseY (z t) = 0 := by simp [hchart,halfBaseY,gaugeChart]
  let C (s : ℝ) := halfBaseX (z s) / halfBaseNorm (halfBaseX (z s)) (halfBaseY (z s))
  let S (s : ℝ) := halfBaseY (z s) / halfBaseNorm (halfBaseX (z s)) (halfBaseY (z s))
  obtain ⟨hC₀,hS₀,hC,hS⟩ := aligned_unit_components ha hb ha₀ hb₀ hq
  change C t = 1 at hC₀
  change S t = 0 at hS₀
  change HasDerivAt C 0 t at hC
  change HasDerivAt S (((v 1).2-(v 0).2)/2/q) t at hS
  have hx := (hsol.2 i).1.sub (((hsol.2 0).1.add (hsol.2 1).1).div_const 2)
  have hy := (hsol.2 i).2.sub (((hsol.2 0).2.add (hsol.2 1).2).div_const 2)
  change HasDerivAt (fun s => rawMidpointX (z s) i) ((v i).1-((v 0).1+(v 1).1)/2) t at hx
  change HasDerivAt (fun s => rawMidpointY (z s) i) ((v i).2-((v 0).2+(v 1).2)/2) t at hy
  have hmidX : rawMidpointX (z t) i = (gaugeChart q x X y Y i).1 := by
    rw [hchart]; simp [rawMidpointX,gaugeChart]
  have hmidY : rawMidpointY (z t) i = (gaugeChart q x X y Y i).2 := by
    rw [hchart]; simp [rawMidpointY,gaugeChart]
  have hv : v = velocity γ (gaugeChart q x X y Y) := by rw [←hchart]
  unfold gaugeVelocity gaugeRelativeVelocity
  constructor
  · convert (hC.mul hx).add (hS.mul hy) using 1
    · rfl
    · rw [hC₀,hS₀,hmidX,hmidY,hv]
      unfold gaugeSpin
      rw [div_div]
      ring
  · convert (hC.mul hy).sub (hS.mul hx) using 1
    · rfl
    · rw [hC₀,hS₀,hmidX,hmidY,hv]
      unfold gaugeSpin
      rw [div_div]
      ring

end
end KiteDynamics

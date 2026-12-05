import C1HopfRadialTravel
import C1HopfTwistScale
import Mathlib.Tactic.Positivity

namespace KiteDynamics

open Real Set
open scoped Topology ContDiff

/-- Physical radial length-squared scale for the quartic truncation. -/
noncomputable def c1_hopf_physical_s (a h : ℝ) : ℝ := √h / √a

/-- Coefficients of the rescaled radial turning polynomial. -/
noncomputable def c1_hopf_physical_q (a b s j : ℝ) : ℝ × ℝ :=
  (b*j/(a*s),j^2/(2*a*s^3))

/-- Same coefficients as a smooth function of the regular variables
σ=√h and ν=j/h, including σ=0. -/
noncomputable def c1_hopf_physical_Q (a b sigma nu : ℝ) : ℝ × ℝ :=
  (b/√a*nu*sigma, √a/2*nu^2*sigma)

theorem c1_hopf_physical_scale {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    0 < c1_hopf_physical_s a h ∧ h = a*(c1_hopf_physical_s a h)^2 := by
  have hA := sqrt_pos.2 ha
  refine ⟨div_pos (sqrt_pos.2 hh) hA, ?_⟩
  rw [c1_hopf_physical_s, div_pow, sq_sqrt ha.le, sq_sqrt hh.le]
  field_simp [ha.ne']

theorem c1_hopf_physical_coefficients {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (b j : ℝ) :
    c1_hopf_physical_q a b (c1_hopf_physical_s a h) j =
      c1_hopf_physical_Q a b (√h) (j/h) := by
  have hA := sqrt_pos.2 ha
  have hH := sqrt_pos.2 hh
  unfold c1_hopf_physical_s c1_hopf_physical_q c1_hopf_physical_Q
  rw [← sq_sqrt ha.le, ← sq_sqrt hh.le]
  -- Keep nested square roots out of the final algebra.
  simp only [sqrt_sq_eq_abs, abs_of_pos hA, abs_of_pos hH]
  apply Prod.ext <;> dsimp <;> field_simp [hA.ne',hH.ne']

/-- The period-integral prefactor agrees with the logarithmic prefactor
used in the fixed-energy twist computation. -/
theorem c1_hopf_physical_prefactor {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    let s := c1_hopf_physical_s a h
    2*s/√(2*a*s^3) = √(2/√a) * exp (-(log h)/4) := by
  let s := c1_hopf_physical_s a h
  have hs := (c1_hopf_physical_scale ha hh).1
  have hA := sqrt_pos.2 ha
  have hH := sqrt_pos.2 hh
  have hD : 0 < 2*a*s^3 := by
    change 0 < 2*a*(c1_hopf_physical_s a h)^3
    positivity
  have hl : 0 ≤ 2*s/√(2*a*s^3) := by positivity
  have hr : 0 ≤ √(2/√a)*exp (-(log h)/4) := by positivity
  apply (sq_eq_sq₀ hl hr).mp
  have hexp : exp (-(log h)/4)^2 = (√h)⁻¹ := by
    rw [pow_two, ← exp_add, show -(log h)/4 + -(log h)/4 = -(log h/2) by ring,
      exp_neg, ← log_sqrt hh.le, exp_log hH]
  rw [div_pow, sq_sqrt hD.le, mul_pow (√(2/√a)) (exp (-(log h)/4)) 2, sq_sqrt (by positivity : 0 ≤ 2/√a), hexp]
  have hA2 := sq_sqrt ha.le
  change (2*(√h/√a))^2/(2*a*(√h/√a)^3) = (2/√a)*(√h)⁻¹
  rw [← hA2]
  simp only [sqrt_sq_eq_abs, abs_of_pos hA]
  field_simp [hH.ne', hA.ne']

/-- Actual angular lift, defined by the time-parametrized radial orbit.
It is used only for admissible ordered turning roots and negative momentum. -/
noncomputable def c1_hopf_physical_return (lo mid hi : ℝ × ℝ → ℝ)
    (a b c omega e j : ℝ) : ℝ :=
  let s := c1_hopf_physical_s a (c1_hopf_radial_energy e omega c j)
  let q := c1_hopf_physical_q a b s j
  c1_hopf_travel_angle a b c omega s j (lo q) (mid q) (hi q) (π/2) (π+π/2)

/-- On every admissible point the actual angular lift equals the
rescaled integral expression used for the twist derivative. -/
theorem c1_hopf_physical_return_eq (lo mid hi : ℝ × ℝ → ℝ)
    {a e omega c j : ℝ} (b : ℝ) (ha : 0 < a)
    (hh : 0 < c1_hopf_radial_energy e omega c j) (hj : j < 0)
    (hroots : let s := c1_hopf_physical_s a (c1_hopf_radial_energy e omega c j)
      let q := c1_hopf_physical_q a b s j
      lo q < 0 ∧ 0 < mid q ∧ mid q < hi q ∧
      c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
      c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
      c1_hopf_turning_cubic q.1 q.2 (hi q) = 0) :
    let J := fun k q => c1_hopf_regular_integral k (lo q,mid q,hi q)
    let W := c1_hopf_rescaled_amplitude (J .period) (J .radius) (J .poleRemainder) a b omega c
    c1_hopf_physical_return lo mid hi a b c omega e j =
      c1_hopf_scaled_angle W (√(2/√a)) e omega c j := by
  let h := c1_hopf_radial_energy e omega c j
  let s := c1_hopf_physical_s a h
  let q := c1_hopf_physical_q a b s j
  have hh' : 0 < h := hh
  have hs : 0 < s := (c1_hopf_physical_scale ha hh').1
  have hroot : lo q < 0 ∧ 0 < mid q ∧ mid q < hi q ∧
      c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
      c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
      c1_hopf_turning_cubic q.1 q.2 (hi q) = 0 := hroots
  obtain ⟨hl,hm,hz,e₁,e₂,e₃⟩ := hroot
  have hprod := (c1_hopf_turning_factor (hl.trans hm) hz e₁ e₂ e₃).2.2.1
  have hret := c1_hopf_travel_return_angle (b := b) (c := c) (omega := omega) ha hs hl hm hz hj.ne hprod
  have hq : q = c1_hopf_physical_Q a b (√h) (j/h) :=
    c1_hopf_physical_coefficients ha hh b j
  have hM := c1_hopf_physical_prefactor ha hh
  change 2*s/√(2*a*s^3) = √(2/√a)*exp (-(log h)/4) at hM
  have hsign : j/|j| = -1 := by
    rw [abs_of_neg hj]
    field_simp [hj.ne]
  have hs₀ : (j/h)*√h*√a = j/s := by
    have hH : 0 < √h := sqrt_pos.2 hh
    have hA : 0 < √a := sqrt_pos.2 ha
    unfold s c1_hopf_physical_s
    rw [← sq_sqrt hh'.le]
    simp only [sqrt_sq_eq_abs, abs_of_pos hH]
    field_simp [hH.ne',hA.ne']
  have hj₀ : (j/h)*(√h)^2 = j := by rw [sq_sqrt hh'.le]; field_simp [hh'.ne']
  have hb₀ : b*√h/√a = b*s := by unfold s c1_hopf_physical_s; ring
  dsimp only at hret
  unfold c1_hopf_physical_return
  change c1_hopf_travel_angle a b c omega s j (lo q) (mid q) (hi q) (π/2) (π+π/2) = _
  rw [hret, hM, hsign, mul_neg_one, ← sub_eq_add_neg]
  unfold c1_hopf_scaled_angle c1_hopf_rescaled_amplitude
  change _ = √(2/√a)*exp (-(log h)/4) *
    ((omega+2*c*(j/h)*(√h)^2) * c1_hopf_regular_integral .period
      (lo (c1_hopf_physical_Q a b (√h) (j/h)),mid (c1_hopf_physical_Q a b (√h) (j/h)),
        hi (c1_hopf_physical_Q a b (√h) (j/h))) +
      (b*√h/√a) * c1_hopf_regular_integral .radius
      (lo (c1_hopf_physical_Q a b (√h) (j/h)),mid (c1_hopf_physical_Q a b (√h) (j/h)),
        hi (c1_hopf_physical_Q a b (√h) (j/h))) +
      ((j/h)*√h*√a) * c1_hopf_regular_integral .poleRemainder
      (lo (c1_hopf_physical_Q a b (√h) (j/h)),mid (c1_hopf_physical_Q a b (√h) (j/h)),
        hi (c1_hopf_physical_Q a b (√h) (j/h)))) - π
  rw [← hq, hb₀, hs₀, show omega+2*c*(j/h)*(√h)^2 = omega+2*c*j by
    rw [mul_assoc (2*c), hj₀]]

/-- The sign restrictions and exact root equations required for a genuine
polar return, rather than a merely formal integral expression. -/
def c1_hopf_physical_turning_data (lo mid hi : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  lo q < 0 ∧ 0 < mid q ∧ mid q < hi q ∧
  c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
  c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
  c1_hopf_turning_cubic q.1 q.2 (hi q) = 0

/-- Root admissibility uniformly on bounded scaled momentum,
and on an actual open momentum neighborhood at fixed total energy. -/
theorem c1_hopf_physical_annulus_roots {lo mid hi : ℝ × ℝ → ℝ}
    (her : ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ),
      0 < q.2 → c1_hopf_physical_turning_data lo mid hi q)
    {a : ℝ} (ha : 0 < a) (b c omega K : ℝ) :
    ∃ δ > 0, ∀ e j : ℝ, j < 0 →
      0 < c1_hopf_radial_energy e omega c j →
      √(c1_hopf_radial_energy e omega c j) < δ →
      j/c1_hopf_radial_energy e omega c j ∈ Icc (-K) K →
      ∀ᶠ l in 𝓝 j, l < 0 ∧ 0 < c1_hopf_radial_energy e omega c l ∧
        c1_hopf_physical_turning_data lo mid hi
          (c1_hopf_physical_q a b
            (c1_hopf_physical_s a (c1_hopf_radial_energy e omega c l)) l) := by
  let O : Set (ℝ × ℝ) := interior {q | 0 < q.2 → c1_hopf_physical_turning_data lo mid hi q}
  have hO : IsOpen O := isOpen_interior
  have hO₀ : (0,0) ∈ O := mem_interior_iff_mem_nhds.mpr her
  let Q : ℝ × ℝ → ℝ × ℝ := fun p => c1_hopf_physical_Q a b p.1 p.2
  have hQ : Continuous Q := by unfold Q c1_hopf_physical_Q; fun_prop
  have hsub : ({0} : Set ℝ) ×ˢ Icc (-K) K ⊆ Q ⁻¹' O := by
    intro p hp
    have hp₀ : p.1 = 0 := hp.1
    change c1_hopf_physical_Q a b p.1 p.2 ∈ O
    simpa [c1_hopf_physical_Q, hp₀] using hO₀
  obtain ⟨U,V,hU,_,hU₀,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hO.preimage hQ) hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 (hU₀ (by simp))
  refine ⟨δ,hδ,fun e j hj hh hd hν => ?_⟩
  let H : ℝ → ℝ := c1_hopf_radial_energy e omega c
  let S : ℝ → ℝ := fun l => c1_hopf_physical_s a (H l)
  let P : ℝ → ℝ × ℝ := fun l => c1_hopf_physical_q a b (S l) l
  have Hc : Continuous H := by unfold H c1_hopf_radial_energy; fun_prop
  have Sc : Continuous S := by
    unfold S c1_hopf_physical_s
    exact (continuous_sqrt.comp Hc).div_const _
  have hs : 0 < S j := (c1_hopf_physical_scale ha hh).1
  have Pc : ContinuousAt P j := by
    have h₁ : ContinuousAt (fun l : ℝ => b*l/(a*S l)) j :=
      (continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.mul Sc).continuousAt (mul_ne_zero ha.ne' hs.ne')
    have hden : Continuous (fun l : ℝ => (2*a)*(S l)^3) :=
      continuous_const.mul (Sc.pow 3)
    have hden' : (2*a)*(S j)^3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') (pow_ne_zero 3 hs.ne')
    have h₂ : ContinuousAt (fun l : ℝ => l^2/(2*a*(S l)^3)) j :=
      (continuous_id.pow 2).continuousAt.div hden.continuousAt hden'
    exact h₁.prodMk h₂
  have hp : P j ∈ O := by
    change c1_hopf_physical_q a b (c1_hopf_physical_s a (H j)) j ∈ O
    rw [c1_hopf_physical_coefficients ha hh]
    change (√(H j), j/H j) ∈ Q ⁻¹' O
    apply hUV
    refine ⟨hball ?_, hV hν⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sqrt_nonneg (H j))] using hd
  have hej := Iio_mem_nhds (a := (0 : ℝ)) hj
  have heh := Hc.continuousAt.eventually (Ioi_mem_nhds hh)
  have hep := Pc.eventually (hO.mem_nhds hp)
  filter_upwards [hej,heh,hep] with l hlj hlh hlp
  have hlj' : l < 0 := hlj
  have hlh' : 0 < H l := hlh
  have hsl : 0 < S l := (c1_hopf_physical_scale ha hlh').1
  have hβ : 0 < (P l).2 := by
    change 0 < l^2/(2*a*(S l)^3)
    exact div_pos (sq_pos_of_ne_zero hlj'.ne) (by positivity)
  have hmem := interior_subset hlp
  exact ⟨hlj',hlh',hmem hβ⟩

/-- In the quartic truncation, the first upper-to-upper return itself has
positive fixed-energy twist uniformly near h=0 on bounded negative j/h.
The transfer uses local equality as functions of momentum. -/
theorem c1_hopf_actual_quartic_return_twist {a omega : ℝ} (ha : 0 < a) (homega : 0 < omega)
    (b c K : ℝ) :
    ∃ lo mid hi : ℝ × ℝ → ℝ, lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
      ∃ ε > 0, ∀ e j : ℝ, j < 0 →
        0 < c1_hopf_radial_energy e omega c j →
        √(c1_hopf_radial_energy e omega c j) < ε →
        j/c1_hopf_radial_energy e omega c j ∈ Icc (-K) K →
        c1_hopf_physical_turning_data lo mid hi
          (c1_hopf_physical_q a b
            (c1_hopf_physical_s a (c1_hopf_radial_energy e omega c j)) j) ∧
        0 < deriv (c1_hopf_physical_return lo mid hi a b c omega e) j := by
  obtain ⟨lo,mid,hi,el,em,eh,dl,dm,dh,er⟩ := c1_hopf_turning_zero_branches
  have her : ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ),
      0 < q.2 → c1_hopf_physical_turning_data lo mid hi q := by
    filter_upwards [er] with q ⟨e₁,e₂,e₃,h₁,h₂,h₃,hp,_⟩
    intro hβ
    exact ⟨by linarith [h₁.2], hp hβ, by linarith [h₂.2,h₃.1], e₁,e₂,e₃⟩
  obtain ⟨δ,hδ,hroot⟩ := c1_hopf_physical_annulus_roots her ha b c omega K
  let J := fun k q => c1_hopf_regular_integral k (lo q,mid q,hi q)
  have hdom : IsOpen c1_hopf_regular_domain := by
    have h₀ : Continuous (fun p : C1HopfRootCoordinates => p.1) := continuous_fst
    have h₁ : Continuous (fun p : C1HopfRootCoordinates => p.2.1) := continuous_snd.fst
    have h₂ : Continuous (fun p : C1HopfRootCoordinates => p.2.2) := continuous_snd.snd
    change IsOpen ({p : C1HopfRootCoordinates | p.1 < -(1/2 : ℝ)} ∩
      ({p : C1HopfRootCoordinates | -(1/4 : ℝ) < p.2.1} ∩
      {p : C1HopfRootCoordinates | -(1/4 : ℝ) < p.2.2}))
    exact (isOpen_lt h₀ continuous_const).inter
      ((isOpen_lt continuous_const h₁).inter (isOpen_lt continuous_const h₂))
  have hJp : (lo (0,0),mid (0,0),hi (0,0)) ∈ c1_hopf_regular_domain := by
    rw [el,em,eh]
    norm_num [c1_hopf_regular_domain]
  have hJ (k : C1HopfRegularWeight) : ContDiffAt ℝ (1 : ℕ∞ω) (J k) (0,0) := by
    have hD : ContDiffAt ℝ (1 : ℕ∞ω) (c1_hopf_regular_integral k)
        (lo (0,0), mid (0,0), hi (0,0)) :=
      (c1_hopf_regular_integral_contDiffOn k 1).contDiffAt (hdom.mem_nhds hJp)
    have hMap := dl.prodMk (dm.prodMk dh)
    have hcomp := hD.comp (0,0) hMap
    exact hcomp
  have hJ0 : 0 < J .period (0,0) := c1_hopf_regular_period_pos hJp
  have hC : 0 < √(2/√a) := by positivity
  obtain ⟨η,hη,htwist⟩ := c1_hopf_regularized_angle_twist (hJ .period) (hJ .radius)
    (hJ .poleRemainder) hJ0 homega hC a b c K
  refine ⟨lo,mid,hi,el,em,eh,min δ η,lt_min hδ hη,fun e j hj hh hs hjh => ?_⟩
  have hr := hroot e j hj hh (hs.trans_le (min_le_left _ _)) hjh
  let W := c1_hopf_rescaled_amplitude (J .period) (J .radius) (J .poleRemainder) a b omega c
  have heq : c1_hopf_physical_return lo mid hi a b c omega e =ᶠ[𝓝 j]
      c1_hopf_scaled_angle W (√(2/√a)) e omega c := by
    filter_upwards [hr] with l ⟨hl,hlh,hlroot⟩
    exact c1_hopf_physical_return_eq lo mid hi b ha hlh hl hlroot
  have hp := htwist e j hh (hs.trans_le (min_le_right _ _)) hjh
  exact ⟨(Filter.Eventually.self_of_nhds hr).2.2, heq.deriv_eq ▸ hp⟩

/-- Realization of the fixed-energy return lift. In physical time the
trajectory starts at the upper turning point, returns there first at T,
and its lifted angular advance is exactly the function differentiated above. -/
theorem c1_hopf_actual_quartic_return_realized (lo mid hi : ℝ × ℝ → ℝ)
    {a b c omega e j : ℝ} (ha : 0 < a)
    (hh : 0 < c1_hopf_radial_energy e omega c j)
    (hroots : let s := c1_hopf_physical_s a (c1_hopf_radial_energy e omega c j)
      c1_hopf_physical_turning_data lo mid hi (c1_hopf_physical_q a b s j)) :
    let s := c1_hopf_physical_s a (c1_hopf_radial_energy e omega c j)
    let q := c1_hopf_physical_q a b s j
    let x := lo q
    let y := mid q
    let z := hi q
    ∃ I : ℝ ≃o ℝ,
      let r := fun t => c1_hopf_travel_radius s y z (I.symm t)
      let p := fun t => c1_hopf_travel_momentum a s x y z (I.symm t)
      let phi := fun t => c1_hopf_travel_angle a b c omega s j x y z (π/2) (I.symm t)
      let T := I (π+π/2)
      (∀ t, 0 < r t ∧ HasDerivAt r (p t) t ∧
        HasDerivAt p (c1_hopf_travel_force a b j (r t)) t ∧
        HasDerivAt phi (omega+2*c*j+b*(r t)^2+j/(r t)^2) t ∧
        p t^2/2 + a*(r t)^4 + b*j*(r t)^2 + j^2/(2*(r t)^2) + omega*j + c*j^2 = e) ∧
      0 < T ∧ r 0 = √(s*z) ∧ p 0 = 0 ∧ r T = √(s*z) ∧ p T = 0 ∧
      (∀ t ∈ Ioo 0 T, r t < √(s*z)) ∧
      phi T - phi 0 = c1_hopf_physical_return lo mid hi a b c omega e j := by
  let h := c1_hopf_radial_energy e omega c j
  let s := c1_hopf_physical_s a h
  let q := c1_hopf_physical_q a b s j
  have hdata : c1_hopf_physical_turning_data lo mid hi q := hroots
  obtain ⟨hx,hy,hyz,ex,ey,ez⟩ := hdata
  have hscale : 0 < s ∧ h = a*s^2 := c1_hopf_physical_scale ha hh
  have hfactor := (c1_hopf_turning_factor (hx.trans hy) hyz ex ey ez).2.2.2
  obtain ⟨I,hI,hflow⟩ :=
    c1_hopf_travel_real_time (b := b) (c := c) (omega := omega)
      ha hscale.1 hx hy hyz hfactor (π/2)
  have h0 : I (π/2) = 0 := by rw [hI]; simp [c1_hopf_travel_time]
  have hi0 : I.symm 0 = π/2 := by rw [← h0, OrderIso.symm_apply_apply]
  have h1 := hI (π+π/2)
  have hsec := c1_hopf_travel_physical_section hscale.1 hy hyz hI
  refine ⟨I, ?_, ?_⟩
  · intro t
    obtain ⟨hp,hr,hm,hphi,hen⟩ := hflow t
    refine ⟨hp,hr,hm,hphi,?_⟩
    rw [hen, ← hscale.2]
    unfold h c1_hopf_radial_energy
    ring
  · dsimp only at hsec
    rw [← h1] at hsec
    obtain ⟨hT,hr0,hp0,hrT,hpT,hinter⟩ := hsec
    refine ⟨hT,hr0,hp0,hrT,hpT,hinter,?_⟩
    change c1_hopf_travel_angle a b c omega s j (lo q) (mid q) (hi q) (π/2) (I.symm (I (π+π/2))) -
      c1_hopf_travel_angle a b c omega s j (lo q) (mid q) (hi q) (π/2) (I.symm 0) = _
    rw [I.symm_apply_apply, hi0]
    simp only [c1_hopf_travel_angle, intervalIntegral.integral_same, sub_zero]
    rfl

end KiteDynamics

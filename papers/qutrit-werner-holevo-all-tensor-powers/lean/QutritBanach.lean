import QutritCore

open scoped InnerProductSpace
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

section BanachCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev ComplexTri (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] ℂ

noncomputable def triPotential (x y z : E) : ℝ :=
  ‖inner ℂ x y‖^2+‖inner ℂ x z‖^2+‖inner ℂ y z‖^2

noncomputable def unitNormed (x : E) : E := ((‖x‖:ℂ)⁻¹) • x

theorem unitNormed_norm (x : E) (hx : x ≠ 0) : ‖unitNormed x‖=1 := by
  unfold unitNormed
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem unitNormed_rescale (x : E) (hx : x ≠ 0) :
    (‖x‖:ℂ) • unitNormed x=x := by
  unfold unitNormed
  rw [smul_smul,mul_inv_cancel₀,one_smul]
  exact_mod_cast norm_ne_zero_iff.mpr hx

theorem tri_rescale_two (T : ComplexTri E) (x z : E) (hx : x ≠ 0) :
    ‖T x x z‖=‖x‖^2*‖T (unitNormed x) (unitNormed x) z‖ := by
  calc
    _ = ‖T ((‖x‖:ℂ) • unitNormed x) ((‖x‖:ℂ) • unitNormed x) z‖ := by
      rw [unitNormed_rescale x hx]
    _ = _ := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
      ring

theorem inner_rescale_sq (x z : E) (hx : x ≠ 0) :
    ‖inner ℂ x z‖^2=‖x‖^2*‖inner ℂ (unitNormed x) z‖^2 := by
  calc
    _ = ‖inner ℂ ((‖x‖:ℂ) • unitNormed x) z‖^2 := by rw [unitNormed_rescale x hx]
    _ = _ := by
      simp only [inner_smul_left,Complex.star_def,Complex.conj_ofReal,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),mul_pow]

theorem cubic_pair_polarization (T : ComplexTri E)
    (hSym : ∀ x y z, T x y z=T y x z) (x y z : E) :
    T (x+y) (x+y) z-T (x-y) (x-y) z=4*T x y z := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  rw [hSym y x z]
  ring

/-- Banach's diagonal extremal argument for a complex cubic: a pair of
vectors in a potential-maximizing norming triple must be proportional.
The potential is the sum of the three squared absolute inner products. -/
theorem norming_pair_collinear (T : ComplexTri E)
    (hSym : ∀ x y z, T x y z=T y x z)
    (M : ℝ)
    (hBound : ∀ a b c : E, ‖a‖=1 → ‖b‖=1 → ‖c‖=1 → ‖T a b c‖≤M)
    (x y z : E) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hMax : ‖T x y z‖=M)
    (hPot : ∀ a b c : E, ‖a‖=1 → ‖b‖=1 → ‖c‖=1 →
      ‖T a b c‖=M → triPotential a b c≤triPotential x y z) :
    ‖inner ℂ x y‖=1 := by
  have hinner := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hx,hy,mul_one] at hinner
  apply le_antisymm hinner
  by_contra! hn
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hu0 : x+y ≠ 0 := by
    intro h
    have he : y=-x := by
      rw [← add_right_inj x]
      simpa [add_comm] using h
    have he' : ‖inner ℂ x y‖=1 := by
      rw [he,inner_neg_right,inner_self_eq_norm_sq_to_K,hx]
      norm_num
    linarith
  have hv0 : x-y ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have he' : ‖inner ℂ x y‖=1 := by
      rw [← he,inner_self_eq_norm_sq_to_K,hx]
      norm_num
    linarith
  let u := unitNormed (x+y)
  let v := unitNormed (x-y)
  let a := ‖x+y‖
  let b := ‖x-y‖
  have ha : 0<a := norm_pos_iff.mpr hu0
  have hb : 0<b := norm_pos_iff.mpr hv0
  have hu : ‖u‖=1 := unitNormed_norm _ hu0
  have hv : ‖v‖=1 := unitNormed_norm _ hv0
  have hab : a^2+b^2=4 := by
    have h := parallelogram_law_with_norm ℂ x y
    rw [hx,hy] at h
    dsimp [a,b]
    linarith
  have hpol := congrArg norm (cubic_pair_polarization T hSym x y z)
  have hpol' : ‖T (x+y) (x+y) z-T (x-y) (x-y) z‖=4*M := by
    rw [norm_mul,hMax] at hpol
    simpa using hpol
  have htriangle := norm_sub_le (T (x+y) (x+y) z) (T (x-y) (x-y) z)
  rw [hpol',tri_rescale_two T (x+y) z hu0,tri_rescale_two T (x-y) z hv0] at htriangle
  change 4*M≤a^2*‖T u u z‖+b^2*‖T v v z‖ at htriangle
  have hub := hBound u u z hu hu hz
  have hvb := hBound v v z hv hv hz
  have hua : ‖T u u z‖=M := by
    apply le_antisymm hub
    by_contra! h
    have hp := mul_pos (pow_pos ha 2) (sub_pos.mpr h)
    have hq := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hvb)
    have hr := congrArg (fun r : ℝ => r*M) hab
    change (a^2+b^2)*M=4*M at hr
    nlinarith only [hp,hq,hr,htriangle]
  have hva : ‖T v v z‖=M := by
    apply le_antisymm hvb
    by_contra! h
    have hp := mul_pos (pow_pos hb 2) (sub_pos.mpr h)
    have hq := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hub)
    have hr := congrArg (fun r : ℝ => r*M) hab
    change (a^2+b^2)*M=4*M at hr
    nlinarith only [hp,hq,hr,htriangle]
  have hPu := mul_le_mul_of_nonneg_left (hPot u u z hu hu hz hua) (sq_nonneg a)
  have hPv := mul_le_mul_of_nonneg_left (hPot v v z hv hv hz hva) (sq_nonneg b)
  have hii (w : E) (hw : ‖w‖=1) : ‖inner ℂ w w‖^2=1 := by
    rw [inner_self_eq_norm_sq_to_K,hw]
    norm_num
  unfold triPotential at hPu hPv
  rw [hii u hu] at hPu
  rw [hii v hv] at hPv
  have hiu := inner_rescale_sq (x+y) z hu0
  have hiv := inner_rescale_sq (x-y) z hv0
  change ‖inner ℂ (x+y) z‖^2=a^2*‖inner ℂ u z‖^2 at hiu
  change ‖inner ℂ (x-y) z‖^2=b^2*‖inner ℂ v z‖^2 at hiv
  have hpar := parallelogram_law_with_norm ℂ (inner ℂ x z) (inner ℂ y z)
  rw [← inner_add_left,← inner_sub_left] at hpar
  rw [hiu,hiv] at hpar
  have hsum := add_le_add hPu hPv
  have hr := congrArg (fun r : ℝ => r*(‖inner ℂ x y‖^2+
    ‖inner ℂ x z‖^2+‖inner ℂ y z‖^2)) hab
  change (a^2+b^2)*(‖inner ℂ x y‖^2+‖inner ℂ x z‖^2+‖inner ℂ y z‖^2)=_ at hr
  have hc : 1 ≤ ‖inner ℂ x y‖^2 := by nlinarith only [hsum,hr,hab,hpar]
  nlinarith [norm_nonneg (inner ℂ x y)]

theorem potential_swap23 (x y z : E) : triPotential x z y=triPotential x y z := by
  have h : ‖inner ℂ z y‖=‖inner ℂ y z‖ := norm_inner_symm (𝕜:=ℂ) z y
  unfold triPotential
  rw [h]
  ring

/-- Diagonal norming vector obtained from a norming triple maximizing
the overlap potential. The maximizers' existence is treated separately. -/
theorem norming_triple_diagonal (T : ComplexTri E)
    (h12 : ∀ x y z, T x y z=T y x z)
    (h23 : ∀ x y z, T x y z=T x z y)
    (M : ℝ)
    (hBound : ∀ a b c : E, ‖a‖=1 → ‖b‖=1 → ‖c‖=1 → ‖T a b c‖≤M)
    (x y z : E) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hMax : ‖T x y z‖=M)
    (hPot : ∀ a b c : E, ‖a‖=1 → ‖b‖=1 → ‖c‖=1 →
      ‖T a b c‖=M → triPotential a b c≤triPotential x y z) :
    ‖T x x x‖=M := by
  have hxy := norming_pair_collinear T h12 M hBound x y z hx hy hz hMax hPot
  have hxz := norming_pair_collinear T h12 M hBound x z y hx hz hy
    (by rw [h23 x z y,hMax]) (by intro a b c ha hb hc hm; rw [potential_swap23 x y z]; exact hPot a b c ha hb hc hm)
  have hx0 : x≠0 := by intro h; simp [h] at hx
  have hy0 : y≠0 := by intro h; simp [h] at hy
  have hz0 : z≠0 := by intro h; simp [h] at hz
  obtain ⟨r,hr,he⟩ := (norm_inner_eq_norm_iff (𝕜:=ℂ) hx0 hy0).1 (by simpa [hx,hy] using hxy)
  obtain ⟨s,hs,hf⟩ := (norm_inner_eq_norm_iff (𝕜:=ℂ) hx0 hz0).1 (by simpa [hx,hz] using hxz)
  have hrn : ‖r‖=1 := by rw [he,norm_smul,hx,mul_one] at hy; exact hy
  have hsn : ‖s‖=1 := by rw [hf,norm_smul,hx,mul_one] at hz; exact hz
  rw [he,hf] at hMax
  simpa [map_smul,LinearMap.smul_apply,smul_eq_mul,norm_mul,hrn,hsn] using hMax

/-- Compactness supplies the overlap-maximal norming triple used in
the diagonal argument. Continuity is stated explicitly to permit any
finite-dimensional Hilbert space realization of the trilinear form. -/
theorem banach_cubic_diagonal [ProperSpace E] (T : ComplexTri E)
    (hCont : Continuous (fun p : E × E × E => ‖T p.1 p.2.1 p.2.2‖))
    (h12 : ∀ x y z, T x y z=T y x z)
    (h23 : ∀ x y z, T x y z=T x z y)
    (M : ℝ)
    (hBound : ∀ a b c : E, ‖a‖=1 → ‖b‖=1 → ‖c‖=1 → ‖T a b c‖≤M)
    (hExists : ∃ x y z : E, ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧ ‖T x y z‖=M) :
    ∃ w : E, ‖w‖=1 ∧ ‖T w w w‖=M := by
  let K : Set (E × E × E) :=
    {p | ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 ∧ ‖T p.1 p.2.1 p.2.2‖=M}
  have hc1 : Continuous (fun p : E × E × E => ‖p.1‖) := by fun_prop
  have hc2 : Continuous (fun p : E × E × E => ‖p.2.1‖) := by fun_prop
  have hc3 : Continuous (fun p : E × E × E => ‖p.2.2‖) := by fun_prop
  have hclosed : IsClosed K :=
    (isClosed_eq hc1 continuous_const).inter
      ((isClosed_eq hc2 continuous_const).inter
        ((isClosed_eq hc3 continuous_const).inter (isClosed_eq hCont continuous_const)))
  have hK : IsCompact K := by
    apply ((isCompact_closedBall (0:E) 1).prod
      ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 1))).of_isClosed_subset hclosed
    intro p hp
    rcases hp with ⟨hx,hy,hz,hm⟩
    simp [Metric.mem_closedBall,dist_zero_right,hx,hy,hz]
  have hn : K.Nonempty := by
    obtain ⟨x,y,z,hx,hy,hz,hm⟩ := hExists
    exact ⟨(x,y,z),hx,hy,hz,hm⟩
  have hpot : Continuous (fun p : E × E × E => triPotential p.1 p.2.1 p.2.2) := by
    unfold triPotential
    fun_prop
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hn hpot.continuousOn
  rcases hp with ⟨hx,hy,hz,hm⟩
  refine ⟨p.1,hx,norming_triple_diagonal T h12 h23 M hBound
    p.1 p.2.1 p.2.2 hx hy hz hm ?_⟩
  intro a b c ha hb hc hab
  exact hmax (show (a,b,c) ∈ K from ⟨ha,hb,hc,hab⟩)

end BanachCubic

end QutritWernerHolevo

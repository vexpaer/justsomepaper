module

public import C1Curve

/-! The regular continuation of the large positive kite root in the
reciprocal chart. The point at t=0 is a parameter limit, not a configuration. -/

@[expose] public section

namespace KiteDynamics

open Set

def reciprocalCurve (t l : ℝ) : ℝ :=
  (l^2-3)*(l+l^2*t) + (5*l^3+l)*t^2 + (3*l^4-3*l^2-2)*t^3

noncomputable def reciprocalCirculation (t l : ℝ) : ℝ :=
  -(1+l*t)*(1-3*t^2)*(1+l^2)/(2*(1+t^2)*(1+2*l*t-t^2))

private theorem curveC_pos {l : ℝ} (hl : 123/100 ≤ l) :
    0 < 3*l^4-3*l^2-2 := by
  have h : (3/2 : ℝ) < l^2 := calc
    _ < (123/100 : ℝ)^2 := by norm_num
    _ ≤ _ := by gcongr
  nlinarith [sq_nonneg (l^2-3/2)]

theorem reciprocalCurve_strictMono_l {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (reciprocalCurve t) (Ici (123/100)) := by
  intro a ha b hb hab
  change 123/100 ≤ a at ha
  change 123/100 ≤ b at hb
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hab0 : (123/100 : ℝ)^2 ≤ a*b := by
    calc
      _ = (123/100 : ℝ)*(123/100) := by ring
      _ ≤ _ := by gcongr
  have ha2 : (123/100 : ℝ)^2 ≤ a^2 := by gcongr
  have hb2 : (123/100 : ℝ)^2 ≤ b^2 := by gcongr
  have h1 : 0 < b^2+b*a+a^2-3 := by nlinarith only [ha2,hb2,hab0]
  have h2 : 0 ≤ b^2+a^2-3 := by nlinarith only [ha2,hb2]
  have h3 : 0 ≤ b^2+a^2-1 := by nlinarith only [ha2,hb2]
  apply sub_pos.mp
  have hid : reciprocalCurve t b - reciprocalCurve t a =
      (b-a)*((b^2+b*a+a^2-3)+(b+a)*(b^2+a^2-3)*t+
        (5*(b^2+b*a+a^2)+1)*t^2+3*(b+a)*(b^2+a^2-1)*t^3) := by
    unfold reciprocalCurve
    ring
  rw [hid]
  positivity

private theorem reciprocalCurve_cross {a b l : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hl : 123/100 ≤ l) :
    reciprocalCurve a l * (l+l^2*b) < reciprocalCurve b l * (l+l^2*a) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hl0 : 0 < l := by linarith
  have hC := curveC_pos hl
  apply sub_pos.mp
  have hid :
      reciprocalCurve b l * (l+l^2*a) - reciprocalCurve a l * (l+l^2*b) =
      (b-a)*((5*l^3+l)*l*(a+b) + (5*l^3+l)*l^2*(a*b) +
        (3*l^4-3*l^2-2)*l*(a^2+a*b+b^2) +
        (3*l^4-3*l^2-2)*l^2*(a*b)*(a+b)) := by
    unfold reciprocalCurve
    ring
  rw [hid]
  positivity

private theorem reciprocalCurve_low {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 527/1000) :
    reciprocalCurve t (123/100) < 0 := by
  rcases lt_or_eq_of_le ht1 with h | h
  · have hx := reciprocalCurve_cross ht0 h (le_refl (123/100 : ℝ))
    have htest : reciprocalCurve (527/1000) (123/100) < 0 := by norm_num [reciprocalCurve]
    have hd : 0 < (123/100 : ℝ)+(123/100)^2*t := by positivity
    exact neg_of_mul_neg_left (hx.trans (mul_neg_of_neg_of_pos htest hd))
      (by norm_num : 0 ≤ (123/100 : ℝ)+(123/100)^2*(527/1000))
  · rw [h]
    norm_num [reciprocalCurve]

private theorem reciprocalCurve_high {t : ℝ} (ht : 0 ≤ t) :
    0 < reciprocalCurve t (1733/1000) := by
  have h : 0 < (1733/1000 : ℝ)^2-3 := by norm_num
  have hc := curveC_pos (l := 1733/1000) (by norm_num)
  unfold reciprocalCurve
  positivity

theorem reciprocalCurve_existsUnique {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 527/1000) :
    ∃! l : ℝ, l ∈ Icc (123/100) (1733/1000) ∧ reciprocalCurve t l = 0 := by
  have hc : Continuous (reciprocalCurve t) := by unfold reciprocalCurve; fun_prop
  obtain ⟨l, hl, hz⟩ := intermediate_value_Icc
    (by norm_num : (123/100 : ℝ) ≤ 1733/1000) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (reciprocalCurve t (123/100)) (reciprocalCurve t (1733/1000))
      from ⟨(reciprocalCurve_low ht0 ht1).le, (reciprocalCurve_high ht0).le⟩)
  exact ⟨l, ⟨hl,hz⟩, fun _ hy =>
    (reciprocalCurve_strictMono_l ht0).injOn hy.1.1 hl.1 (hy.2.trans hz.symm)⟩

theorem reciprocalCurve_root_strictAnti {a b x y : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hx : 123/100 ≤ x) (hy : 123/100 ≤ y)
    (hxa : reciprocalCurve a x = 0) (hyb : reciprocalCurve b y = 0) : y < x := by
  have hi := reciprocalCurve_cross ha hab hx
  rw [hxa, zero_mul] at hi
  have hd : 0 ≤ x+x^2*a := by
    have : 0 ≤ x := by linarith
    positivity
  have hp := pos_of_mul_pos_left hi hd
  by_contra! h
  have hn := (reciprocalCurve_strictMono_l (ha.trans hab.le)).monotoneOn hx hy h
  rw [hyb] at hn
  exact (not_lt_of_ge hn) hp

theorem reciprocalCurve_root_at_zero {l : ℝ} (hl : 123/100 ≤ l)
    (h : reciprocalCurve 0 l = 0) : l = Real.sqrt 3 := by
  have h0 : 0 < l := by linarith
  have hl2 : l^2 = 3 := by
    have hm : (l^2-3)*l = 0 := by simpa [reciprocalCurve] using h
    rcases mul_eq_zero.mp hm with he | he
    · linarith
    · linarith
  calc
    l = Real.sqrt (l^2) := (Real.sqrt_sq h0.le).symm
    _ = _ := by rw [hl2]

theorem reciprocalCurve_overlap {l : ℝ} (hl : 123/100 ≤ l)
    (h : reciprocalCurve (527/1000) l = 0) : l ∈ c1L := by
  refine ⟨by linarith, ?_⟩
  by_contra! he
  have hh : 0 < reciprocalCurve (527/1000) (617/500) := by norm_num [reciprocalCurve]
  have hm := reciprocalCurve_strictMono_l (t := 527/1000) (by norm_num)
    (show (617/500 : ℝ) ∈ Ici (123/100) by norm_num) (show l ∈ Ici (123/100) from hl) he
  linarith

theorem reciprocalCurve_eq {t l : ℝ} (ht : t ≠ 0) :
    reciprocalCurve t l = t^3 * kiteCurve (1/t) l := by
  unfold reciprocalCurve kiteCurve
  field_simp
  ring

theorem reciprocalCirculation_eq {t l : ℝ} (ht : t ≠ 0) :
    reciprocalCirculation t l = kiteCirculation (1/t) l := by
  unfold reciprocalCirculation kiteCirculation
  have hid : (1/t)^2 + 2*(1/t)*l-1 = (1+2*l*t-t^2)/t^2 := by
    field_simp
  have hxx : 1+(1/t)^2 = (1+t^2)/t^2 := by
    field_simp
    ring
  have hnum : -(1/t)*(1/t+l)*((1/t)^2-3)*(l^2+1) =
      (-(1+l*t)*(1-3*t^2)*(1+l^2))/t^4 := by
    field_simp
    ring
  rw [hid, hxx, hnum]
  have hden : 2*((1+t^2)/t^2)*((1+2*l*t-t^2)/t^2) =
      (2*(1+t^2)*(1+2*l*t-t^2))/t^4 := by
    field_simp
  rw [hden, div_div_div_cancel_right₀ (pow_ne_zero 4 ht)]

private theorem reciprocal_den_pos {t l : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) : 0 < 1+2*l*t-t^2 := by
  have hl0 : 0 ≤ l := by linarith
  have ht2 : t^2 ≤ (527/1000 : ℝ)^2 := by gcongr
  nlinarith only [ht2, mul_nonneg hl0 ht0]

theorem reciprocalCurve_root_lt_sqrt_three {t l : ℝ} (ht : 0 < t)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) : l < Real.sqrt 3 := by
  have hs : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hl0 : 0 < l := by linarith
  have hc := curveC_pos hl
  by_contra! hn
  have hv : (Real.sqrt (3 : ℝ))^2 ≤ l^2 := by gcongr
  have hh : 0 ≤ l^2-3 := by linarith
  have hp : 0 < reciprocalCurve t l := by
    unfold reciprocalCurve
    positivity
  linarith

theorem reciprocalCirculation_range {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    -2 < reciprocalCirculation t l ∧ reciprocalCirculation t l < 0 := by
  have hl0 : 0 < l := by linarith
  have ht2 : t^2 ≤ (527/1000 : ℝ)^2 := by gcongr
  have hneg : 0 < 1-3*t^2 := by linarith
  have hp := reciprocal_den_pos ht0.le ht1 hl
  have hden : 0 < 2*(1+t^2)*(1+2*l*t-t^2) := by positivity
  have hlt := reciprocalCurve_root_lt_sqrt_three ht0 hl hroot
  have hls : l^2 ≤ 3 := calc
    _ ≤ (Real.sqrt (3 : ℝ))^2 := by gcongr
    _ = _ := Real.sq_sqrt (by norm_num)
  have hN : (1+l*t)*(1-3*t^2)*(1+l^2) ≤ (1+l*t)*(1-3*t^2)*4 := by
    gcongr
    linarith
  have hR : (1+l*t)*(1-3*t^2)*4 < 4*(1+t^2)*(1+2*l*t-t^2) := by
    apply sub_pos.mp
    have hid : 4*(1+t^2)*(1+2*l*t-t^2)-(1+l*t)*(1-3*t^2)*4 =
        4*t*(l+t*(3-t^2)+5*l*t^2) := by ring
    rw [hid]
    have htp : 0 < 3-t^2 := by linarith
    positivity
  unfold reciprocalCirculation
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith only [hN.trans_lt hR]
  · exact div_neg_of_neg_of_pos (by linarith only [show 0 < (1+l*t)*(1-3*t^2)*(1+l^2) by positivity]) hden

theorem reciprocalOmega_eq {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) : kiteOmega (kiteCirculation (1/t) l) (1/t) l =
      t*(l+t*(5-3*t^2)+9*l*t^2)/(2*(1+t^2)*(1+2*l*t-t^2)) := by
  have ht := ht0.ne'
  have hp := reciprocal_den_pos ht0.le ht1 hl
  rw [← reciprocalCirculation_eq ht]
  unfold kiteOmega reciprocalCirculation
  have hnorm : 1/(1+(1/t)^2) = t^2/(1+t^2) := by
    have h : 0 < 1+(1/t)^2 := by positivity
    field_simp
    ring
  rw [hnorm]
  have hi : (1/2 : ℝ) + t^2/(1+t^2) +
    (-(1+l*t)*(1-3*t^2)*(1+l^2)/(2*(1+t^2)*(1+2*l*t-t^2)))/(1+l^2) =
    t*(l+t*(5-3*t^2)+9*l*t^2)/(2*(1+t^2)*(1+2*l*t-t^2)) := by
    have h1 : 0 < 1+t^2 := by positivity
    have h2 : 0 < 1+l^2 := by positivity
    generalize hu : 1+t^2 = U at h1 ⊢
    generalize hv : 1+2*l*t-t^2 = V at hp ⊢
    generalize hw : 1+l^2 = W at h2 ⊢
    field_simp [h1.ne', hp.ne', h2.ne']
    rw [← hu, ← hv]
    ring
  exact hi

theorem reciprocalOmega_pos {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) : 0 < kiteOmega (kiteCirculation (1/t) l) (1/t) l := by
  have hl0 : 0 < l := by linarith
  have ht2 : t^2 ≤ (527/1000 : ℝ)^2 := by gcongr
  have hp := reciprocal_den_pos ht0.le ht1 hl
  have ht3 : 0 < 5-3*t^2 := by linarith
  rw [reciprocalOmega_eq ht0 ht1 hl]
  positivity

private theorem reciprocalCurve_separation {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) : (1/t+l ≠ 0) ∧ ((1/t)^2+2*(1/t)*l-1 ≠ 0) := by
  have hk : 1 < 1/t := (lt_div_iff₀ ht0).2 (by linarith)
  have hk0 : 0 < 1/t := by linarith
  have hl0 : 0 < l := by linarith
  have hk2 : 1 ≤ (1/t)^2 := by
    calc
      (1 : ℝ) = 1^2 := by norm_num
      _ ≤ _ := by gcongr
  have hn : 0 < (1/t)^2+2*(1/t)*l-1 := by
    nlinarith only [hk2, mul_pos hk0 hl0]
  exact ⟨(add_pos hk0 hl0).ne', hn.ne'⟩

theorem reciprocalCurve_rotatesAt {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    let k := 1/t
    let m := kiteCirculation k l
    RotatesAt (fourCirculations m) (kite k l) (0, kiteRotationCenterY m k l)
      (kiteOmega m k l) := by
  dsimp only
  rw [reciprocalCurve_eq ht0.ne'] at hroot
  have hs := reciprocalCurve_separation ht0 ht1 hl
  exact rotatingKiteCurveRotatesAt ((mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 3 ht0.ne'))
    hs.1 hs.2 (reciprocalOmega_pos ht0 ht1 hl).ne'

theorem reciprocalCurve_rotatingKiteSolves {t l : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000)
    (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) (s : ℝ) :
    let k := 1/t
    let m := kiteCirculation k l
    SolvesAt (fourCirculations m)
      (rigidRotation (kite k l) (0, kiteRotationCenterY m k l) (kiteOmega m k l)) s := by
  exact rigidRotation_solves (kite_collisionFree (reciprocalCurve_separation ht0 ht1 hl).1)
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) s

theorem reciprocalCurve_centeredImpulse_eq_zero_iff {t l : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    let k := 1/t
    let m := kiteCirculation k l
    angularImpulse (fourCirculations m) (0, kiteRotationCenterY m k l) (kite k l) = 0 ↔
      reciprocalCirculation t l = -1 := by
  dsimp only
  rw [reciprocalCirculation_eq ht0.ne']
  have hv := four_vortex_virial (kiteCirculation (1/t) l)
    (kite_collisionFree (reciprocalCurve_separation ht0 ht1 hl).1)
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot)
  constructor
  · intro hz
    rw [hz, mul_zero] at hv
    linarith
  · intro hm
    rw [hm] at hv
    have hz : kiteOmega (-1) (1/t) l *
      angularImpulse (fourCirculations (-1)) (0, kiteRotationCenterY (-1) (1/t) l) (kite (1/t) l) = 0 := by
      simpa using hv
    have hpos := reciprocalOmega_pos ht0 ht1 hl
    rw [hm] at hpos ⊢
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'

theorem reciprocalCirculation_at_limiting_root {l : ℝ} (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve 0 l = 0) : reciprocalCirculation 0 l = -2 := by
  have he := reciprocalCurve_root_at_zero hl hroot
  rw [he]
  have hs : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num [reciprocalCirculation, hs]

/-- The compact graph projects bijectively onto the full reciprocal interval. -/
theorem reciprocalCurve_continuous_branch :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (527/1000)) ∧
      ∀ t ∈ Icc (0 : ℝ) (527/1000), g t ∈ Icc (123/100) (1733/1000) ∧
        reciprocalCurve t (g t) = 0 := by
  classical
  let S : Set ℝ := Icc 0 (527/1000)
  let L : Set ℝ := Icc (123/100) (1733/1000)
  let F (z : ℝ × ℝ) := reciprocalCurve z.1 z.2
  let G : Set (ℝ × ℝ) := (S ×ˢ L) ∩ {z | F z = 0}
  have hF : Continuous F := by unfold F reciprocalCurve; fun_prop
  have hcG : IsCompact G := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq hF continuous_const)
  let : CompactSpace G := isCompact_iff_compactSpace.mp hcG
  let p (z : G) : S := ⟨z.val.1, z.property.1.1⟩
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      have heq : x.val.1 = y.val.1 := congrArg Subtype.val h
      have hx : reciprocalCurve x.val.1 x.val.2 = 0 := x.property.2
      have hy : reciprocalCurve y.val.1 y.val.2 = 0 := y.property.2
      have hx' : reciprocalCurve y.val.1 x.val.2 = 0 := heq ▸ hx
      have hl := (reciprocalCurve_strictMono_l y.property.1.1.1).injOn
        x.property.1.2.1 y.property.1.2.1 (hx'.trans hy.symm)
      exact Subtype.ext (Prod.ext heq hl)
    · intro t
      obtain ⟨l, hl, _⟩ := reciprocalCurve_existsUnique t.property.1 t.property.2
      exact ⟨⟨(t.val, l), ⟨⟨t.property, hl.1⟩, hl.2⟩⟩, Subtype.ext rfl⟩
  let E : G ≃ S := Equiv.ofBijective p hp
  have hE : Continuous E := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let H := hE.homeoOfEquivCompactToT2
  let g (t : ℝ) : ℝ := if ht : t ∈ S then (H.symm ⟨t, ht⟩).val.2 else 0
  have hg : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun t : S => (H.symm t).val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp H.symm.continuous)
    convert hv using 1
    funext t
    simp [g, t.property]
  refine ⟨g, hg, ?_⟩
  intro t ht
  let z := H.symm ⟨t, ht⟩
  have hpz : p z = ⟨t, ht⟩ := H.apply_symm_apply ⟨t, ht⟩
  have htz : z.val.1 = t := congrArg Subtype.val hpz
  have hzl : z.val.2 ∈ L := z.property.1.2
  have hzF : reciprocalCurve z.val.1 z.val.2 = 0 := z.property.2
  have hgz : g t = z.val.2 := dite_eq_left ht
  rw [hgz]
  exact ⟨hzl, htz ▸ hzF⟩

/-- At a fixed ordinate, the signed circulation increases with reciprocal
distance. The cross-multiplied secant factors into positive terms. -/
theorem reciprocalCirculation_strictMono_t {l : ℝ} (hl : 123/100 ≤ l) :
    StrictMonoOn (fun t => reciprocalCirculation t l) (Icc 0 (527/1000)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hl0 : 0 < l := by linarith
  have ha2 : a^2 ≤ (527/1000 : ℝ)^2 := by gcongr; exact ha.2
  have hb2 : b^2 ≤ (527/1000 : ℝ)^2 := by gcongr; exact hb.2
  have hab1 : a*b ≤ (527/1000 : ℝ)^2 := calc
    _ ≤ (527/1000 : ℝ)*(527/1000) := by gcongr <;> first | exact ha.2 | exact hb.2
    _ = _ := by ring
  have h1 : 0 < 3-(a^2+b^2) := by linarith
  have h2 : 0 < 5-a*b := by linarith
  have h3 : 0 < 11-7*(a*b) := by linarith
  have hdA := reciprocal_den_pos ha0 ha.2 hl
  have hdB := reciprocal_den_pos hb0 hb.2 hl
  have hA : 0 < 2*(1+a^2)*(1+2*l*a-a^2) := by positivity
  have hB : 0 < 2*(1+b^2)*(1+2*l*b-b^2) := by positivity
  unfold reciprocalCirculation
  apply (div_lt_div_iff₀ hA hB).2
  apply sub_pos.mp
  have hid :
      -(1+l*b)*(1-3*b^2)*(1+l^2)*(2*(1+a^2)*(1+2*l*a-a^2)) -
        -(1+l*a)*(1-3*a^2)*(1+l^2)*(2*(1+b^2)*(1+2*l*b-b^2)) =
      2*(b-a)*(1+l^2)*((a+b)*(3-(a^2+b^2)) + 3*a^2*b^2*(a+b) +
        l*((a^2+b^2)*(5-a*b)+a*b*(11-7*(a*b))+3*a^3*b^3+1) +
        8*l^2*a*b*(a+b)) := by ring
  rw [hid]
  positivity

theorem reciprocalCirculation_strictAnti_l {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 527/1000) :
    StrictAntiOn (reciprocalCirculation t) (Ici (123/100)) := by
  intro a ha b hb hab
  change 123/100 ≤ a at ha
  change 123/100 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ht2 : t^2 ≤ (527/1000 : ℝ)^2 := by gcongr
  have hab1 : 1 ≤ a*b := calc
    _ ≤ (123/100 : ℝ)*(123/100) := by norm_num
    _ ≤ _ := by gcongr
  have h1 : 0 < 1-3*t^2 := by linarith
  have h2 : 0 < 1-t^2 := by linarith
  have h3 : 0 ≤ 2*a*b-1 := by linarith
  have h4 : 0 ≤ 2*a*b-2 := by linarith
  have hdA := reciprocal_den_pos ht0 ht1 ha
  have hdB := reciprocal_den_pos ht0 ht1 hb
  have hA : 0 < 2*(1+t^2)*(1+2*a*t-t^2) := by positivity
  have hB : 0 < 2*(1+t^2)*(1+2*b*t-t^2) := by positivity
  unfold reciprocalCirculation
  apply (div_lt_div_iff₀ hB hA).2
  apply sub_pos.mp
  have hid :
      -(1+a*t)*(1-3*t^2)*(1+a^2)*(2*(1+t^2)*(1+2*b*t-t^2)) -
        -(1+b*t)*(1-3*t^2)*(1+b^2)*(2*(1+t^2)*(1+2*a*t-t^2)) =
      2*(b-a)*(1+t^2)*(1-3*t^2)*((a+b)*(1+t^2*(2*a*b-1))+
        t*((a^2+a*b+b^2+1)*(1-t^2)+(2*a*b-2))) := by ring
  rw [hid]
  positivity

theorem reciprocalCirculation_strictMono_on_root {a b x y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (527/1000)) (hb : b ∈ Icc (0 : ℝ) (527/1000))
    (hab : a < b) (hx : 123/100 ≤ x) (hy : 123/100 ≤ y)
    (hxa : reciprocalCurve a x = 0) (hyb : reciprocalCurve b y = 0) :
    reciprocalCirculation a x < reciprocalCirculation b y := by
  have hxy := reciprocalCurve_root_strictAnti ha.1 hab hx hy hxa hyb
  exact (reciprocalCirculation_strictMono_t hx ha hb hab).trans
    (reciprocalCirculation_strictAnti_l hb.1 hb.2 hy hx hxy)

theorem reciprocalCirculation_continuous_on_branch {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (527/1000)))
    (hroot : ∀ t ∈ Icc (0 : ℝ) (527/1000), g t ∈ Icc (123/100) (1733/1000) ∧
      reciprocalCurve t (g t) = 0) :
    ContinuousOn (fun t => reciprocalCirculation t (g t)) (Icc 0 (527/1000)) := by
  unfold reciprocalCirculation
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have hp := reciprocal_den_pos ht.1 ht.2 (hroot t ht).1.1
    exact (show 0 < 2*(1+t^2)*(1+2*g t*t-t^2) by positivity).ne'

/-- The regular tail covers the entire interval of circulations from its
nonphysical endpoint to its exact overlap with the bounded chart. -/
theorem reciprocalCirculation_parameterization :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (527/1000)) ∧
      (∀ t ∈ Icc (0 : ℝ) (527/1000), g t ∈ Icc (123/100) (1733/1000) ∧
        reciprocalCurve t (g t) = 0) ∧
      (∀ m ∈ Icc (-2) (reciprocalCirculation (527/1000) (g (527/1000))),
        ∃! t : ℝ, t ∈ Icc 0 (527/1000) ∧ reciprocalCirculation t (g t) = m) ∧
      -1 < reciprocalCirculation (527/1000) (g (527/1000)) := by
  obtain ⟨g,hg,hroot⟩ := reciprocalCurve_continuous_branch
  have hc := reciprocalCirculation_continuous_on_branch hg hroot
  have ha : (0 : ℝ) ∈ Icc (0 : ℝ) (527/1000) := by norm_num
  have hb : (527/1000 : ℝ) ∈ Icc (0 : ℝ) (527/1000) := by norm_num
  have hmin := reciprocalCirculation_at_limiting_root (hroot 0 ha).1.1 (hroot 0 ha).2
  have hmono : StrictMonoOn (fun t => reciprocalCirculation t (g t)) (Icc 0 (527/1000)) := by
    intro a ha b hb hab
    exact reciprocalCirculation_strictMono_on_root ha hb hab (hroot a ha).1.1
      (hroot b hb).1.1 (hroot a ha).2 (hroot b hb).2
  refine ⟨g,hg,hroot,?_,?_⟩
  · intro m hm
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 527/1000)
      hc (show m ∈ Icc (reciprocalCirculation 0 (g 0))
        (reciprocalCirculation (527/1000) (g (527/1000))) by simpa only [hmin] using hm)
    exact ⟨t,⟨ht,he⟩,fun u hu => hmono.injOn hu.1 ht (hu.2.trans he.symm)⟩
  · have hl := reciprocalCurve_overlap (hroot (527/1000) hb).1.1 (hroot (527/1000) hb).2
    have hc := (reciprocalCirculation_strictAnti_l hb.1 hb.2).antitoneOn
      (hroot (527/1000) hb).1.1 (show (123/100 : ℝ) ≤ 617/500 by norm_num) hl.2
    exact (show (-1 : ℝ) < reciprocalCirculation (527/1000) (617/500) by
      norm_num [reciprocalCirculation]).trans_le hc

theorem reciprocalCurve_unique_m_neg_one :
    ∃ t l : ℝ, t ∈ Ioo 0 (527/1000) ∧ l ∈ Icc (123/100) (1733/1000) ∧
      reciprocalCurve t l = 0 ∧ reciprocalCirculation t l = -1 ∧
      ∀ u v : ℝ, u ∈ Icc 0 (527/1000) → 123/100 ≤ v →
        reciprocalCurve u v = 0 → reciprocalCirculation u v = -1 → u = t ∧ v = l := by
  obtain ⟨g,_,hg,hm,hmax⟩ := reciprocalCirculation_parameterization
  obtain ⟨t,⟨ht,he⟩,hun⟩ := hm (-1) ⟨by norm_num,hmax.le⟩
  have h0 : 0 < t := by
    by_contra! hh
    have htz : t = 0 := le_antisymm hh ht.1
    have hx := reciprocalCirculation_at_limiting_root (hg t ht).1.1 (htz ▸ (hg t ht).2)
    rw [htz] at he
    have hgt : g t = g 0 := congrArg g htz
    rw [hgt] at hx
    linarith
  have h1 : t < 527/1000 := by
    by_contra! hh
    have hte : t = 527/1000 := le_antisymm ht.2 hh
    rw [hte] at he
    linarith
  refine ⟨t,g t,⟨h0,h1⟩,(hg t ht).1,(hg t ht).2,he,?_⟩
  intro u v hu hv hf hc
  have hvu : v = g u := (reciprocalCurve_strictMono_l hu.1).injOn hv (hg u hu).1.1
    (hf.trans (hg u hu).2.symm)
  have hut := hun u ⟨hu,hvu ▸ hc⟩
  exact ⟨hut,hvu.trans (congrArg g hut)⟩

theorem reciprocalCurve_k_gt_sqrt_three {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 527/1000) :
    Real.sqrt 3 < 1/t := by
  apply (lt_div_iff₀ ht0).2
  have hi : Real.sqrt (3 : ℝ) < 7/4 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    by_contra! hh
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ Real.sqrt 3 + 7/4 by linarith)]
  calc
    _ ≤ (7/4 : ℝ)*(527/1000) := by gcongr
    _ < _ := by norm_num

theorem reciprocalCurve_chart_overlap {l : ℝ} (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve (527/1000) l = 0) :
    l ∈ c1L ∧ (1000/527 : ℝ) ∈ c1K ∧ kiteCurve (1000/527) l = 0 := by
  refine ⟨reciprocalCurve_overlap hl hroot, by norm_num [c1K], ?_⟩
  have ht : (527/1000 : ℝ) ≠ 0 := by norm_num
  rw [reciprocalCurve_eq ht] at hroot
  have h := (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 3 ht)
  norm_num at h
  exact h

end KiteDynamics

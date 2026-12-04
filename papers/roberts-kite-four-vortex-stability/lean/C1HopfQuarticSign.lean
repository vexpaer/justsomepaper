module

public import C1HopfQuarticData

@[expose] public section

namespace KiteDynamics
open Finset MvPolynomial C1Intervals Matrix MeasureTheory intervalIntegral
open scoped BigOperators Real Topology

theorem c1_word_degree {d : ℕ} {e : C1Powers} (h : e ∈ c1HomogeneousWords d) :
    (c1PowerFinsupp e).degree = d := by
  simp only [c1HomogeneousWords,List.mem_filter,decide_eq_true_eq] at h
  rw [Finsupp.degree_apply]
  change Finsupp.sum (c1PowerFinsupp e) (fun _ n => n) = d
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change (∑ i, e i) = d
  exact h.2

def c1OddPower (i : Fin 10) : C1Powers := fun j => (c1CubicOdd i j).val

private theorem c1_odd_index_image :
    (univ : Finset (Fin 10)).image c1CubicOdd = c1CubicIndices true := by decide

def c1ChiLookup (e : C1Powers) : Option (Fin 10) :=
  (List.finRange 10).find? (fun i => decide (c1OddPower i = e))

def c1ChiBox (e : C1Powers) : Option Box :=
  match c1ChiLookup e with
  | none => c1ZeroBox
  | some i => some ((⟨c1HopfCubicCenterQ i - 2/1000000000,
      c1HopfCubicCenterQ i + 2/1000000000⟩ : Box).roundOut)

theorem c1_chi_box_sound {χ : C1Poly} (hχ : χ.IsHomogeneous 3)
    (hodd : c1ReflectionSubst χ = -χ)
    (hc : ∀ i, c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
        c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ))
    (e : C1Powers) : C1BoxSound (c1ChiBox e) (χ.coeff (c1PowerFinsupp e)) := by
  have he (i : Fin 10) : c1PowerFinsupp (c1OddPower i) = c1CubicExponent (c1CubicOdd i) := rfl
  unfold c1ChiBox c1ChiLookup
  split
  · rename_i H
    have hn (i : Fin 10) : c1OddPower i ≠ e := by
      have HH := List.find?_eq_none.mp H i (by simp)
      simpa using HH
    have hz : χ.coeff (c1PowerFinsupp e) = 0 := by
      rw [←c1_odd_cubic_reconstruct hχ hodd,c1CubicGenerator,coeff_sum]
      apply sum_eq_zero
      intro b hb
      rw [←c1_odd_index_image] at hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [coeff_monomial,ite_eq_right]
      intro hh
      exact hn i (Finsupp.equivFunOnFinite.symm.injective (he i |>.trans hh))
    rw [hz]
    exact c1_zero_box_sound
  · rename_i i H
    have ht := List.find?_some (p := fun j : Fin 10 => decide (c1OddPower j = e)) H
    have hi : c1OddPower i = e := of_decide_eq_true ht
    rw [←hi,he]
    intro r hr
    cases hr
    apply Box.roundOut_sound
    simpa only [Box.contains,c1HopfCubicCenter,c1CubicCoords,Rat.cast_add,Rat.cast_sub,
      Rat.cast_div,Rat.cast_ofNat] using hc i

theorem c1_energy_coeff_interval {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    {d : ℕ} (hd : 0 < d) {e : C1Powers} (he : e ∈ c1HomogeneousWords d) :
    C1BoxSound (c1EnergyTerm.intervalCoeff K L e)
      ((c1EnergyHomogeneous (kiteCirculation k l) k l d).coeff (c1PowerFinsupp e)) := by
  have eq : (c1EnergyTerm.memoCoeff e).eval k l =
       (c1EnergyHomogeneous (kiteCirculation k l) k l d).coeff (c1PowerFinsupp e) := by
    rw [C1JetTerm.memo_coeff_eq,C1JetTerm.coeff_eval,c1_energy_term_eval,
      c1_energy_homogeneous_log_free _ _ _ hd,coeff_homogeneousComponent,
      ite_eq_left (c1_word_degree he)]
  rw [←eq,C1JetTerm.memo_coeff_eq]
  exact C1JetTerm.interval_table_sound hk hl _ _ _ le_rfl

def c1BoxSub (a b : Option Box) : Option Box := c1BoxAdd a (c1BoxNeg b)

theorem c1_box_sub_sound {a b : Option Box} {x y : ℝ}
    (hx : C1BoxSound a x) (hy : C1BoxSound b y) : C1BoxSound (c1BoxSub a b) (x-y) := by
  simpa only [c1BoxSub,sub_eq_add_neg] using c1_box_add_sound hx (c1_box_neg_sound hy)

def c1BoxScale (a : ℚ) (b : Option Box) : Option Box := c1BoxMul (c1BoxPoint a) b

theorem c1_box_scale_sound (a : ℚ) {b : Option Box} {y : ℝ}
    (hy : C1BoxSound b y) : C1BoxSound (c1BoxScale a b) ((a : ℝ)*y) :=
  c1_box_mul_sound (c1_box_point_sound a) hy

def c1PoissonBox (u : Option Box) (g : Fin 4 → Option Box) : Fin 4 → Option Box :=
  let x := c1BoxAdd u (c1BoxPoint (1/2))
  ![c1BoxAdd (c1BoxScale (3/2) (g 2)) (c1BoxScale (1/2) (g 3)),
    c1BoxAdd (c1BoxScale (1/2) (g 2)) (c1BoxMul x (g 3)),
    c1BoxNeg (c1BoxAdd (c1BoxScale (3/2) (g 0)) (c1BoxScale (1/2) (g 1))),
    c1BoxNeg (c1BoxAdd (c1BoxScale (1/2) (g 0)) (c1BoxMul x (g 1)))]

theorem c1_poisson_box_sound {u : Option Box} {g : Fin 4 → Option Box} {m : ℝ}
    {G : C1Phase} (hu : C1BoxSound u m⁻¹) (hg : ∀ j, C1BoxSound (g j) (G j)) (i : Fin 4) :
    C1BoxSound (c1PoissonBox u g i) (c1Poisson m G i) := by
  have hp (a : ℚ) (j : Fin 4) := c1_box_scale_sound a (hg j)
  have hx (j : Fin 4) := c1_box_mul_sound (c1_box_add_sound hu (c1_box_point_sound (1/2))) (hg j)
  fin_cases i
  · simpa [c1PoissonBox,c1Poisson] using c1_box_add_sound (hp (3/2) 2) (hp (1/2) 3)
  · simpa [c1PoissonBox,c1Poisson] using c1_box_add_sound (hp (1/2) 2) (hx 3)
  · simpa [c1PoissonBox,c1Poisson] using
      c1_box_neg_sound (c1_box_add_sound (hp (3/2) 0) (hp (1/2) 1))
  · simpa [c1PoissonBox,c1Poisson] using
      c1_box_neg_sound (c1_box_add_sound (hp (1/2) 0) (hx 1))

theorem c1_bracket_eval_coordinates (m : ℝ) (P Q : C1Poly) (v : C1Phase) :
    eval v (c1Bracket m P Q) =
      ∑ i, eval v (pderiv i P) * c1Poisson m (fun j => eval v (pderiv j Q)) i := by
  simp only [c1Bracket,map_sum,map_mul]
  apply sum_congr rfl
  intro i _
  fin_cases i <;> simp [c1Poisson]

def c1HopfInvMassBox : Option Box :=
  some c1HopfMassData

def c1HopfSBox : Option Box :=
  some c1HopfFreqData

def c1ActualQuarticSampleBox (j : Fin 4) : Option Box :=
  let coef := c1HopfEnergyBox
  let z := fun i => some (c1HopfSampleData j i)
  let h := c1EvalHomogeneousPDerivBox 3 coef z
  let g := c1PoissonBox c1HopfInvMassBox (c1EvalHomogeneousPDerivBox 3 c1ChiBox z)
  let b := c1BoxSum (List.ofFn fun i => c1BoxMul (h i) (g i))
  c1BoxAdd (c1EvalHomogeneousBox 4 coef z) (c1BoxScale (1/2) b)

theorem c1_actual_quartic_sample_box_sound {k l : ℝ}
    (hk : hopfWindowK.contains k) (hl : hopfWindowL.contains l)
    (hz : CollisionFree (kite k l)) {χ : C1Poly} (hχ : χ.IsHomogeneous 3)
    (hodd : c1ReflectionSubst χ = -χ)
    (hc : ∀ i, c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
        c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ))
    (j : Fin 4) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    C1BoxSound (c1ActualQuarticSampleBox j)
      (eval (c1HopfPhysicalSample k l j) (H 4 + C (1/2) * c1Bracket m (H 3) χ)) := by
  let m := kiteCirculation k l
  let H := c1EnergyHomogeneous m k l
  let v := c1HopfPhysicalSample k l j
  let coef := c1HopfEnergyBox
  let z := fun i => some (c1HopfSampleData j i)
  have hv (i : Fin 4) : C1BoxSound (z i) (v i) :=
    c1_box_widen_pass_sound (c1_hopf_sample_interval_sound hk hl hz j i) (c1_hopf_sample_data_checked j i)
  have hi : C1BoxSound c1HopfInvMassBox m⁻¹ := by
    apply c1_box_widen_pass_sound _ c1_hopf_mass_data_checked
    intro r hr
    have h := Expr.encloseRounded_sound hk hl hr
    change r.contains (((c1CirculationExpr .k .l).eval k l)⁻¹) at h
    simpa only [c1CirculationExpr_eval] using h
  have h4 := c1_eval_homogeneous_box_sound (c1_energy_component_homogeneous m k l 4)
    (fun _ he => c1_hopf_energy_box_sound (.inr he) (c1_energy_coeff_interval hk hl (by decide) he)) hv
  have h3 := c1_eval_homogeneous_pderiv_box_sound (c1_energy_component_homogeneous m k l 3)
    (fun _ he => c1_hopf_energy_box_sound (.inl he) (c1_energy_coeff_interval hk hl (by decide) he)) hv
  have hg := c1_eval_homogeneous_pderiv_box_sound hχ (fun e _ => c1_chi_box_sound hχ hodd hc e) hv
  have hb := c1_box_sum_fin_sound
    (fun i => c1BoxMul (c1EvalHomogeneousPDerivBox 3 coef z i)
      (c1PoissonBox c1HopfInvMassBox (c1EvalHomogeneousPDerivBox 3 c1ChiBox z) i))
    (fun i => eval v (pderiv i (H 3)) *
      c1Poisson m (fun q => eval v (pderiv q χ)) i)
    (fun i => c1_box_mul_sound (h3 i) (c1_poisson_box_sound hi hg i))
  change C1BoxSound (c1ActualQuarticSampleBox j) (eval v (H 4 + C (1/2) * c1Bracket m (H 3) χ))
  rw [map_add,map_mul,eval_C,c1_bracket_eval_coordinates]
  simpa only [c1ActualQuarticSampleBox,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    c1_box_add_sound h4 (c1_box_scale_sound (1/2) hb)

def c1ActualQuarticNumeratorBox : Option Box :=
  let s := c1HopfSBox
  let q := c1ActualQuarticSampleBox
  let a := c1BoxSub (c1BoxScale 3 (c1BoxPow s 2)) s
  let b := c1BoxSub (c1BoxPoint 3) s
  c1BoxAdd (c1BoxAdd (c1BoxMul a (q 0)) (c1BoxMul b (q 1)))
    (c1BoxMul (c1BoxScale (1/2) s) (c1BoxAdd (q 2) (q 3)))

theorem c1_actual_quartic_numerator_box_sound {k l : ℝ}
    (hk : hopfWindowK.contains k) (hl : hopfWindowL.contains l)
    (hz : CollisionFree (kite k l)) {χ : C1Poly} (hχ : χ.IsHomogeneous 3)
    (hodd : c1ReflectionSubst χ = -χ)
    (hc : ∀ i, c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
        c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ)) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
    let s := c1ReducedTrace k l / 2
    let A := c1PhysicalMatrix k l
    let v := c1HopfNilpotent A s *ᵥ c1Basis 0
    let w := A *ᵥ v
    C1BoxSound c1ActualQuarticNumeratorBox (c1HopfSampleNumerator Q s v w) := by
  let s := c1ReducedTrace k l / 2
  have hs : C1BoxSound c1HopfSBox s := by
    apply c1_box_widen_pass_sound _ c1_hopf_freq_data_checked
    intro r hr
    have h := Expr.encloseRounded_sound hk hl hr
    change r.contains (c1TraceExpr.eval k l * ((2 : ℚ) : ℝ)⁻¹) at h
    simpa [s,c1ReducedTrace,div_eq_mul_inv] using h
  have h := c1_actual_quartic_sample_box_sound hk hl hz hχ hodd hc
  have hA := c1_box_sub_sound (c1_box_scale_sound 3 (c1_box_pow_sound hs 2)) hs
  have hB := c1_box_sub_sound (c1_box_point_sound 3) hs
  have hC := c1_box_scale_sound (1/2) hs
  simp only [c1ActualQuarticNumeratorBox, c1HopfSampleNumerator]
  simpa [c1HopfPhysicalSample, s, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹] using
    c1_box_add_sound (c1_box_add_sound (c1_box_mul_sound hA (h 0)) (c1_box_mul_sound hB (h 1)))
      (c1_box_mul_sound hC (c1_box_add_sound (h 2) (h 3)))

def c1BoxStrictPos (b : Option Box) : Bool :=
  match b with
  | some r => decide (0 < r.lo)
  | none => false

theorem c1_box_strict_pos_sound {b : Option Box} {x : ℝ}
    (hs : C1BoxSound b x) (hp : c1BoxStrictPos b = true) : 0 < x := by
  cases b with
  | none => simp [c1BoxStrictPos] at hp
  | some r =>
    have hr : 0 < r.lo := by simpa [c1BoxStrictPos] using hp
    exact lt_of_lt_of_le (by exact_mod_cast hr) (hs r rfl).1

def c1QuarticNumeratorPass : Bool := c1BoxStrictPos c1ActualQuarticNumeratorBox

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem c1_quartic_numerator_certificate : c1QuarticNumeratorPass = true := by
  decide +kernel

/-- Sign for the quartic in the actual symmetric midpoint pullback. It is a
sign certificate on the physical branch, not a nonlinear stability theorem. -/
theorem c1_hopf_actual_quartic_average_pos {k l : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hwin : hopfWindowL.contains l)
    (hF : kiteCurve k l = 0) {χ : C1Poly}
    (hχ : χ.IsHomogeneous 3) (hodd : c1ReflectionSubst χ = -χ)
    (hb : c1Bracket (kiteCirculation k l) χ
      (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
    let s := c1ReducedTrace k l / 2
    let A := c1PhysicalMatrix k l
    let v := c1HopfNilpotent A s *ᵥ c1Basis 0
    let w := A *ᵥ v
    0 < (∫ t in 0..2*Real.pi, eval (c1HopfEllipse s v w t) Q) / (2*Real.pi) := by
  dsimp only
  let m := kiteCirculation k l
  let H := c1EnergyHomogeneous m k l
  let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
  let s := c1ReducedTrace k l / 2
  have hs : 0 < s :=
    lt_trans (by norm_num) (c1_hopf_frequency_rounded hk hwin hF).1
  have hh (n : ℕ) : (H n).IsHomogeneous n := c1_energy_component_homogeneous m k l n
  have hbr : (c1Bracket m (H 3) χ).IsHomogeneous 4 := c1_bracket_homogeneous (hh 3) hχ
  have hQ : Q.IsHomogeneous 4 :=
    (hh 4).add (by simpa using (isHomogeneous_C (σ := Fin 4) (1/2:ℝ)).mul hbr)
  rw [c1_hopf_quartic_average_pos_iff hQ hs]
  have hK := c1_root_in_hopf_window hk hwin hF
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hc := c1_hopf_cubic_enclosure_checked hk hl hwin hF hχ hodd hb
  have h := c1_actual_quartic_numerator_box_sound hK hwin hz hχ hodd hc
  exact c1_box_strict_pos_sound h c1_quartic_numerator_certificate

/-- A physical Hopf point with both the positive nilpotent orientation and
the positive quartic mean in an actual analytic symplectic chart. -/
theorem c1_hopf_physical_positive_quartic :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let A : C1RealMatrix := c1PhysicalMatrix k l
      let s := c1ReducedTrace k l / 2
      let H := c1EnergyHomogeneous m k l
      let e := c1Basis 0
      let v := c1HopfNilpotent A s *ᵥ e
      let w := A *ᵥ v
      0 < s ∧ Matrix.charpoly A = (Polynomial.X^2+Polynomial.C s)^2 ∧ 0 < c1SectionTwoForm m v e ∧
      ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧ c1ReflectionSubst χ = -χ ∧
        c1Bracket m χ (H 2) = H 3 ∧
        ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
          fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
          (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
            c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) ∧
          let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
          C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
            (eval x (H 0) + eval x (H 2) + eval x Q)) 5 ∧
          0 < (∫ t in 0..2*Real.pi, eval (c1HopfEllipse s v w t) Q) / (2*Real.pi) := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,hA,hα,_,_,_,_,_⟩ := c1_hopf_physical_oriented_plane
  have hm := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm₃ : kiteCirculation k l+3 ≠ 0 := by linarith only [hm.1]
  have hm₀ : kiteCirculation k l ≠ 0 := by linarith only [hm.2]
  obtain ⟨χ,hχ,ho,hb,Φ,hΦ0,hΦa,hΦd,hΦs,hQ⟩ := c1_midpoint_quartic_on_window hk hl hF hm₃ hm₀
  exact ⟨k,l,hk,hl,hwin,hF,hs,hA,hα,χ,hχ,ho,hb,Φ,hΦ0,hΦa,hΦd,hΦs,hQ,
    c1_hopf_actual_quartic_average_pos hk hl hwin hF hχ ho hb⟩

end KiteDynamics

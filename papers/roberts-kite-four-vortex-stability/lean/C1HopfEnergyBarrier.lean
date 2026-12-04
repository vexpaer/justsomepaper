module

public import C1HopfExactFlowChart

@[expose] public section

namespace KiteDynamics
open Set Filter

noncomputable section

/-- Stability along existing finite normalized solution segments in a
local domain. This makes no global-existence assumption. -/
def C1CanonicalStableWithin (E : C1Phase → ℝ) (U : Set C1Phase) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (γ : ℝ → C1Phase) (T : ℝ),
    0 ≤ T → ‖γ 0‖ < δ →
    (∀ t ∈ Icc 0 T, γ t ∈ U ∧ HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) →
    ‖γ T‖ < ε

theorem c1_canonical_energy_constant_segment {E : C1Phase → ℝ} {γ : ℝ → C1Phase}
    {T : ℝ} (h : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ E (γ t) ∧
      HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) :
    ∀ t ∈ Icc 0 T, E (γ t) = E (γ 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun u => E (γ u)) 0 t := by
    have he := (h t ht).1.hasFDerivAt.comp_hasDerivAt t (h t ht).2
    rw [←c1_canonical_field_contract E (γ t)] at he
    have hs (u : C1Phase) : c1CanonicalTwoForm u u = 0 := by
      unfold c1CanonicalTwoForm
      ring
    rw [hs] at he
    exact he
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)

/-- If a continuous signed barrier is invariant after a trajectory hits
it, an initially inside trajectory cannot finish on its strictly outside
side. This is the segment-level crossing argument. -/
theorem c1_signed_barrier_no_crossing {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 < 0)
    (hinv : ∀ t ∈ Icc 0 T, f t = 0 → f T = 0) :
    ¬ 0 < f T := by
  intro hbad
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT hc (show (0:ℝ) ∈ Icc (f 0) (f T) from
    ⟨h0.le,hbad.le⟩)
  exact hbad.ne' (hinv t ht he)

/-- Level-wise signed trapping barriers imply actual canonical stability
on existing segments. The existence of those barriers, for example via
a KAM theorem, remains a separate hypothesis. -/
theorem c1_canonical_stable_of_level_barriers
    {E : C1Phase → ℝ} {U : Set C1Phase}
    (hE : ∀ p ∈ U, DifferentiableAt ℝ E p)
    (hbar : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ e : ℝ, ∃ B : C1Phase → ℝ,
      ContinuousOn B {p | p ∈ U ∧ E p = e} ∧
      (∀ p ∈ U, E p = e → ‖p‖ < δ → B p < 0) ∧
      (∀ p ∈ U, E p = e → ε ≤ ‖p‖ → 0 < B p) ∧
      (∀ (γ : ℝ → C1Phase) (T : ℝ),
        (∀ t ∈ Icc 0 T, γ t ∈ U ∧ E (γ t) = e ∧
          HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) →
        ∀ t ∈ Icc 0 T, B (γ t) = 0 → B (γ T) = 0)) :
    C1CanonicalStableWithin E U := by
  intro ε hε
  obtain ⟨δ,hδ,hbar⟩ := hbar ε hε
  refine ⟨δ,hδ,?_⟩
  intro γ T hT hstart hγ
  have hconst := c1_canonical_energy_constant_segment (E := E) (γ := γ) (T := T)
    (fun t ht => ⟨hE (γ t) (hγ t ht).1,(hγ t ht).2⟩)
  set e := E (γ 0)
  obtain ⟨B,hcont,hin,hout,hinv⟩ := hbar e
  have hγC : ContinuousOn γ (Icc 0 T) := fun t ht =>
    (hγ t ht).2.continuousAt.continuousWithinAt
  have hBγ : ContinuousOn (B ∘ γ) (Icc 0 T) :=
    hcont.comp hγC (fun t ht => ⟨(hγ t ht).1,hconst t ht⟩)
  have hB0 := hin (γ 0) (hγ 0 (left_mem_Icc.mpr hT)).1 rfl hstart
  have hBi := hinv γ T (fun t ht => ⟨(hγ t ht).1,hconst t ht,(hγ t ht).2⟩)
  exact lt_of_not_ge (fun hbad =>
    c1_signed_barrier_no_crossing hT hBγ hB0 hBi
      (hout (γ T) (hγ T (right_mem_Icc.mpr hT)).1 (hconst T (right_mem_Icc.mpr hT)) hbad))

end
end KiteDynamics

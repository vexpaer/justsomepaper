module

public import C1HopfAnalyticQuartic
public import C1HopfCanonicalEnergy

@[expose] public section

namespace KiteDynamics
open Filter
open scoped Topology

noncomputable section

def c1CanonicalTwoForm (u v : C1Phase) : ℝ :=
  u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1

/-- The canonical Hamiltonian field formed from the Fréchet derivative
of the actual pulled-back energy (not its truncation). -/
def c1CanonicalHamiltonianField (E : C1Phase → ℝ) (x : C1Phase) : C1Phase :=
  let g := fun i => fderiv ℝ E x (Pi.single i 1)
  ![g 2,g 3,-g 0,-g 1]

private theorem hopf_clm_four_coords (D : C1Phase →L[ℝ] ℝ) (u : C1Phase) :
    D u = ∑ i : Fin 4, D (Pi.single i 1)*u i := by
  have hu : (∑ i : Fin 4, u i • Pi.single i (1:ℝ)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [←hu]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem c1_canonical_field_contract (E : C1Phase → ℝ) (x w : C1Phase) :
    c1CanonicalTwoForm (c1CanonicalHamiltonianField E x) w = fderiv ℝ E x w := by
  rw [hopf_clm_four_coords]
  simp [c1CanonicalTwoForm,c1CanonicalHamiltonianField,Fin.sum_univ_four]
  ring

private theorem hopf_canonical_form_nondegenerate {u : C1Phase}
    (h : ∀ v, c1CanonicalTwoForm u v = 0) : u = 0 := by
  have h0 := h ![0,0,1,0]
  have h1 := h ![0,0,0,1]
  have h2 := h ![1,0,0,0]
  have h3 := h ![0,1,0,0]
  funext i
  fin_cases i
  · simpa [c1CanonicalTwoForm] using h0
  · simpa [c1CanonicalTwoForm] using h1
  · simpa [c1CanonicalTwoForm] using h2
  · simpa [c1CanonicalTwoForm] using h3

private theorem hopf_physical_form_sub (m : ℝ) (u v w : C1Phase) :
    c1SectionTwoForm m (u-v) w = c1SectionTwoForm m u w - c1SectionTwoForm m v w := by
  simp [c1SectionTwoForm,Pi.sub_apply]
  ring

theorem c1_canonical_chart_derivative_injective {m : ℝ} (D : C1Phase →L[ℝ] C1Phase)
    (hD : ∀ u v, c1SectionTwoForm m (D u) (D v) = c1CanonicalTwoForm u v) :
    Function.Injective D := by
  intro u v huv
  apply sub_eq_zero.mp
  apply hopf_canonical_form_nondegenerate
  intro w
  rw [←hD (u-v) w,map_sub,huv,sub_self]
  simp [c1SectionTwoForm]

/-- A local canonical chart transports the exact real section field via
its derivative, independently of any approximation of the energy. -/
theorem c1_exact_canonical_field_transport {m k l : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    {T : C1Phase → C1Phase} {x : C1Phase}
    (hT : DifferentiableAt ℝ T x)
    (hp : 0 < c1SectionRadicand m k l (T x))
    (hz : CollisionFree (c1SectionLift m k l (T x)))
    (hs : ∀ u v, c1SectionTwoForm m (fderiv ℝ T x u) (fderiv ℝ T x v) =
      c1CanonicalTwoForm u v) :
    fderiv ℝ T x
      (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
      c1SectionField m k l (T x) := by
  let D := fderiv ℝ T x
  let H := c1SectionEnergy m k l
  let X := c1CanonicalHamiltonianField (H ∘ T) x
  have hinj : Function.Injective D := c1_canonical_chart_derivative_injective D hs
  have hsur : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) hinj
  have hf (w : C1Phase) :
      c1SectionTwoForm m (c1SectionField m k l (T x)) w =
        fderiv ℝ H (T x) w := by
    rw [c1_section_field_eq_poisson hm hm₀ hp hz,c1_poisson_contract hm hm₀]
    exact (hopf_clm_four_coords (fderiv ℝ H (T x)) w).symm
  have hchain (u : C1Phase) : fderiv ℝ (H ∘ T) x u = fderiv ℝ H (T x) (D u) := by
    rw [fderiv_comp x (c1_section_energy_analytic hp hz).differentiableAt hT]
    rfl
  change D X = c1SectionField m k l (T x)
  apply sub_eq_zero.mp
  apply c1_section_twoForm_nondegenerate hm hm₀
  intro v
  obtain ⟨u,hu⟩ := hsur v
  change D u = v at hu
  rw [←hu,hopf_physical_form_sub,hf,←hchain,hs]
  exact sub_eq_zero.mpr (c1_canonical_field_contract (H ∘ T) x u)

/-- Compose the physical analytic symplectic map with the normalized
linear frame. The exact canonical field is pushed forward to the exact
vortex section field throughout a neighborhood. -/
theorem c1_exact_canonical_field_transport_near {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) (hz : CollisionFree (kite k l))
    {Θ : C1Phase → C1Phase} (hΘ0 : Θ 0 = 0) (hΘa : AnalyticAt ℝ Θ 0)
    (hΘs : ∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
      c1SectionTwoForm m (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) = c1SectionTwoForm m u v)
    (L : C1Phase ≃ₗ[ℝ] C1Phase)
    (hL : ∀ u v, c1SectionTwoForm m (L u) (L v) = c1CanonicalTwoForm u v) :
    let T := Θ ∘ L
    ∀ᶠ x in 𝓝 (0 : C1Phase),
      fderiv ℝ T x (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
        c1SectionField m k l (T x) := by
  dsimp only
  let A := L.toLinearMap.toContinuousLinearMap
  let T := Θ ∘ L
  have hA : Tendsto A (𝓝 0) (𝓝 0) := A.continuous.tendsto' 0 0 (map_zero A)
  have hΘt : Tendsto Θ (𝓝 0) (𝓝 0) := by
    have h : Tendsto Θ (𝓝 0) (𝓝 (Θ 0)) := hΘa.continuousAt
    rwa [hΘ0] at h
  have hT : Tendsto T (𝓝 0) (𝓝 0) := hΘt.comp hA
  have hRad : ∀ᶠ p in 𝓝 (0 : C1Phase), 0 < c1SectionRadicand m k l p :=
    (c1_section_radicand_analytic m k l 0).continuousAt.eventually (lt_mem_nhds (by simp))
  have hCol : ∀ᶠ p in 𝓝 (0 : C1Phase), CollisionFree (c1SectionLift m k l p) := by
    apply (c1_section_lift_analytic (p := (0 : C1Phase)) (m := m) (k := k) (l := l)
      (by simp)).continuousAt.eventually
    exact (isOpen_collisionFree 4).mem_nhds (by simpa using hz)
  filter_upwards [hA.eventually hΘa.eventually_analyticAt, hA.eventually hΘs,
    hT.eventually hRad,hT.eventually hCol] with x ha hb hp hc
  have hd : HasFDerivAt T ((fderiv ℝ Θ (L x)).comp A) x :=
    ha.differentiableAt.hasFDerivAt.comp x A.hasFDerivAt
  apply c1_exact_canonical_field_transport hm hm₀ hd.differentiableAt hp hc
  intro u v
  rw [hd.fderiv]
  change c1SectionTwoForm m (fderiv ℝ Θ (L x) (L u)) (fderiv ℝ Θ (L x) (L v)) = _
  have he := hb (L u) (L v)
  change c1SectionTwoForm m (fderiv ℝ Θ (L x) (L u)) (fderiv ℝ Θ (L x) (L v)) =
    c1SectionTwoForm m (L u) (L v) at he
  exact he.trans (hL u v)

/-- On a differentiable trajectory within a canonical chart, the exact
normalized and exact physical differential equations are equivalent. -/
theorem c1_exact_canonical_solution_iff {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) {T : C1Phase → C1Phase}
    {γ : ℝ → C1Phase} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hT : DifferentiableAt ℝ T (γ t))
    (hp : 0 < c1SectionRadicand m k l (T (γ t)))
    (hz : CollisionFree (c1SectionLift m k l (T (γ t))))
    (hs : ∀ u v, c1SectionTwoForm m (fderiv ℝ T (γ t) u) (fderiv ℝ T (γ t) v) =
      c1CanonicalTwoForm u v) :
    HasDerivAt γ (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) (γ t)) t ↔
      HasDerivAt (T ∘ γ) (c1SectionField m k l (T (γ t))) t := by
  let D := fderiv ℝ T (γ t)
  let X := c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) (γ t)
  have he : D X = c1SectionField m k l (T (γ t)) :=
    c1_exact_canonical_field_transport hm hm₀ hT hp hz hs
  rw [←he]
  change HasDerivAt γ X t ↔ HasDerivAt (T ∘ γ) (D X) t
  constructor
  · exact fun h => hT.hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have h' := hT.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
    have hD : D (deriv γ t) = D X := h'.unique h
    have hX := c1_canonical_chart_derivative_injective D hs hD
    exact hX ▸ hγ.hasDerivAt

end
end KiteDynamics

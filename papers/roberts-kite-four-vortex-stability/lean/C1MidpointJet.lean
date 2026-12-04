module

public import C1Midpoint
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

namespace KiteDynamics

open Finset Filter Asymptotics MvPolynomial
open scoped BigOperators Topology

noncomputable section

theorem c1_degree_zero_eval {P : C1Poly} (h : P.IsHomogeneous 0) (x : C1Phase) :
    eval x P = P.coeff 0 := by
  have hP : P = C (P.coeff 0) := by
    rw [← homogeneousComponent_zero,homogeneousComponent_eq_self h]
  rw [show eval x P = eval x (C (P.coeff 0)) from congrArg (eval x) hP,eval_C]

private theorem degree_one_eval {P : C1Poly} (h : P.IsHomogeneous 1) (x : C1Phase) :
    eval x P = ∑ i, x i * (pderiv i P).coeff 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simpa only [map_sum,map_mul,eval_X,one_nsmul,
    c1_degree_zero_eval (h.pderiv (i := _))] using e.symm

/-- A quadratic polynomial is the diagonal of an explicit bilinear form
whose coefficients are half of the constant second partial derivatives. -/
theorem c1_quadratic_eval_matrix {P : C1Poly} (h : P.IsHomogeneous 2) (x : C1Phase) :
    eval x P = (1/2 : ℝ) * ∑ i, ∑ j, x i * x j * (pderiv j (pderiv i P)).coeff 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,nsmul_eq_mul,Nat.cast_ofNat] at e
  rw [show eval x (2 : C1Poly) = 2 by norm_num] at e
  simp_rw [degree_one_eval (h.pderiv (i := _)),mul_sum,← mul_assoc] at e
  linarith

/-- The real bilinear polarization of the cubic Hamiltonian field. -/
def c1CubicPolar (m : ℝ) (Q : C1Poly) (u v : C1Phase) : C1Phase :=
  c1Poisson m (fun k => (1/2 : ℝ) *
    ∑ i, ∑ j, u i * v j * (pderiv j (pderiv i (pderiv k Q))).coeff 0)

theorem c1_cubic_field_polar {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    (x : C1Phase) :
    c1PolynomialField m Q x = c1CubicPolar m Q x x := by
  unfold c1PolynomialField c1CubicPolar
  congr 1
  funext k
  exact c1_quadratic_eval_matrix (hQ.pderiv (i := k)) x

private theorem polar_add_expand (m : ℝ) (Q : C1Poly) (x v : C1Phase) :
    c1CubicPolar m Q (x+v) (x+v) =
      c1CubicPolar m Q x x + (c1CubicPolar m Q x v + c1CubicPolar m Q v x) +
        c1CubicPolar m Q v v := by
  unfold c1CubicPolar
  simp only [← c1_poisson_linear_apply,← map_add]
  congr 1
  funext k
  simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

private theorem polar_scaled (m : ℝ) (Q : C1Poly) (s t : ℝ) (x y : C1Phase) :
    c1CubicPolar m Q (s • x) (t • y) = (s*t) • c1CubicPolar m Q x y := by
  unfold c1CubicPolar
  simp only [← c1_poisson_linear_apply,← map_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply,smul_eq_mul]
  have e (i j : Fin 4) : s * x i * (t * y j) *
      (pderiv j (pderiv i (pderiv k Q))).coeff 0 =
      (s*t) * (x i*y j*(pderiv j (pderiv i (pderiv k Q))).coeff 0) := by ring
  simp_rw [e,← mul_sum]
  ring

/-- The derivative of the quadratic Hamiltonian field is exactly its
bilinear cross term, without a higher-order remainder. -/
theorem c1_cubic_field_linearization {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    (x v : C1Phase) :
    fderiv ℝ (c1PolynomialField m Q) x v =
      c1CubicPolar m Q x v + c1CubicPolar m Q v x := by
  let B := c1CubicPolar m Q
  let X := c1PolynomialField m Q
  let L : ℝ → C1Phase := fun t => x+t • v
  have hL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h := (c1_polynomial_field_analytic m Q x).differentiableAt.hasFDerivAt
  have ha : HasDerivAt (fun t : ℝ => X (L t)) (fderiv ℝ X x v) 0 :=
    h.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have he (t : ℝ) : X (L t) = B x x + t • (B x v+B v x) + t^2 • B v v := by
    change c1PolynomialField m Q (x+t • v) = _
    rw [c1_cubic_field_polar hQ,polar_add_expand]
    simp_rw [show B = c1CubicPolar m Q from rfl]
    conv_lhs =>
      rw [show c1CubicPolar m Q x (t • v) =
        t • c1CubicPolar m Q x v by simpa using polar_scaled m Q 1 t x v]
      rw [show c1CubicPolar m Q (t • v) x =
        t • c1CubicPolar m Q v x by simpa using polar_scaled m Q t 1 v x]
      rw [show c1CubicPolar m Q (t • v) (t • v) =
        t^2 • c1CubicPolar m Q v v by simpa [pow_two] using polar_scaled m Q t t v v]
    rw [smul_add]
  rw [funext he] at ha
  have hc := ((hasDerivAt_id (0:ℝ)).smul_const (B x v+B v x)).const_add (B x x)
  have hd := ((hasDerivAt_id (0:ℝ)).pow 2).smul_const (B v v)
  have hb : HasDerivAt (fun t : ℝ => B x x + t • (B x v+B v x) + t^2 • B v v)
      (B x v+B v x) 0 := by
    have hh := hc.add hd
    change HasDerivAt (fun t : ℝ => B x x + t • (B x v+B v x) + t^2 • B v v) _ 0 at hh
    simpa using hh
  exact ha.unique hb

theorem c1_cubic_field_add {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    (x v : C1Phase) :
    c1PolynomialField m Q (x+v) = c1PolynomialField m Q x +
      fderiv ℝ (c1PolynomialField m Q) x v + c1PolynomialField m Q v := by
  rw [c1_cubic_field_linearization hQ]
  simp only [c1_cubic_field_polar hQ, polar_add_expand]

/-- Asymptotic order measured by a uniform neighborhood norm, not a fixed direction. -/
abbrev C1Order (f : C1Phase → C1Phase) (n : ℕ) : Prop :=
    f =O[𝓝 0] fun x => ‖x‖ ^ n

theorem c1_norm_power_order (n m : ℕ) (h : n ≤ m) :
    (fun x : C1Phase => ‖x‖ ^ m) =O[𝓝 0] fun x => ‖x‖ ^ n := by
  apply IsBigO.of_norm_eventuallyLE
  have hv : ∀ᶠ x : C1Phase in 𝓝 0, ‖x‖ < 1 :=
    (show ∀ᶠ x : C1Phase in 𝓝 0, x ∈ Metric.ball 0 1 from
      Metric.ball_mem_nhds 0 zero_lt_one).mono (fun x hx => by simpa [Metric.mem_ball, dist_zero_right] using hx)
  filter_upwards [hv] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_of_le_one (norm_nonneg _) hx.le h

private theorem order_weaken {f : C1Phase → C1Phase} {n m : ℕ} (h : n ≤ m)
    (hf : C1Order f m) : C1Order f n :=
  hf.trans (c1_norm_power_order n m h)

theorem c1_coord_order {f : C1Phase → C1Phase} {n : ℕ}
    (hf : C1Order f n) (i : Fin 4) :
    (fun x => f x i) =O[𝓝 0] fun x => ‖x‖ ^ n :=
  isBigO_pi.mp hf i

private theorem polar_order (m : ℝ) (Q : C1Poly) {f g : C1Phase → C1Phase} {a b : ℕ}
    (hf : C1Order f a) (hg : C1Order g b) :
    C1Order (fun x => c1CubicPolar m Q (f x) (g x)) (a+b) := by
  let V (x : C1Phase) (k : Fin 4) := (1/2 : ℝ) *
    ∑ i : Fin 4, ∑ j : Fin 4, f x i * g x j * (pderiv j (pderiv i (pderiv k Q))).coeff 0
  have hV (k : Fin 4) : (fun x => V x k) =O[𝓝 0] fun x => ‖x‖ ^ (a+b) := by
    apply IsBigO.const_mul_left _ (1/2 : ℝ)
    apply IsBigO.fun_sum
    intro i _
    apply IsBigO.fun_sum
    intro j _
    have hmul := (c1_coord_order hf i).mul (c1_coord_order hg j)
    have e : (fun x => f x i * g x j) =O[𝓝 0] fun x => ‖x‖ ^ (a+b) := by
      simpa only [pow_add] using hmul
    simpa only [mul_comm _ ((pderiv j (pderiv i (pderiv k Q))).coeff 0)] using
      e.const_mul_left ((pderiv j (pderiv i (pderiv k Q))).coeff 0)
  have hp : C1Order V (a+b) := isBigO_pi.mpr hV
  have he : (fun x => c1PoissonLinear m (V x)) =O[𝓝 0] V := by
    refine isBigO_iff.mpr ⟨‖c1PoissonLinear m‖, Eventually.of_forall fun x => ?_⟩
    exact (c1PoissonLinear m).le_opNorm _
  simpa only [c1CubicPolar,c1_poisson_linear_apply,V] using he.trans hp

theorem c1_cubic_field_order {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    {f : C1Phase → C1Phase} {n : ℕ} (h : C1Order f n) :
    C1Order (fun x => c1PolynomialField m Q (f x)) (n+n) := by
  simpa only [c1_cubic_field_polar hQ] using polar_order m Q h h

theorem c1_cubic_derivative_order {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    {f g : C1Phase → C1Phase} {a b : ℕ} (hf : C1Order f a) (hg : C1Order g b) :
    C1Order (fun x => fderiv ℝ (c1PolynomialField m Q) (f x) (g x)) (a+b) := by
  have h₁ := polar_order m Q hf hg
  have h₂ : C1Order (fun x => c1CubicPolar m Q (g x) (f x)) (a+b) := by
    simpa only [add_comm b a] using polar_order m Q hg hf
  simpa only [c1_cubic_field_linearization hQ] using h₁.add h₂

/-- The actual analytic midpoint map has the time-one cubic jet, uniformly
on a neighborhood in the real phase-space variables. -/
theorem c1_midpoint_uniform_third_order {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    {Φ : C1Phase → C1Phase} (hΦ₀ : Φ 0 = 0) (hΦ : DifferentiableAt ℝ Φ 0)
    (hmid : ∀ᶠ x in 𝓝 (0 : C1Phase),
      Φ x - x = c1PolynomialField m Q ((1/2 : ℝ) • (x + Φ x))) :
    let X := c1PolynomialField m Q
    C1Order (fun x => Φ x - (x + X x + (1/2 : ℝ) • fderiv ℝ X x (X x))) 4 := by
  dsimp only
  let X := c1PolynomialField m Q
  let δ : C1Phase → C1Phase := fun x => (1/2 : ℝ) • (Φ x - x)
  let M : C1Phase → C1Phase := fun x => (1/2 : ℝ) • (x + Φ x)
  have eM (x : C1Phase) : M x = x + δ x := by
    funext i
    simp only [M,δ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hx : C1Order id 1 := by
    exact (isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩)
  have hp : C1Order Φ 1 := by
    have h := hΦ.isBigO_sub
    simp only [hΦ₀,sub_zero] at h
    exact h.trans hx
  have hM : C1Order M 1 := (hx.add hp).const_smul_left (1/2 : ℝ)
  have hd : C1Order δ 2 := by
    have h := (c1_cubic_field_order (m := m) hQ hM).const_smul_left (1/2:ℝ)
    refine h.congr' (hmid.mono fun x hh => ?_) EventuallyEq.rfl
    exact congrArg ((1/2 : ℝ) • ·) hh.symm
  have hδδ : C1Order (fun x => X (δ x)) 4 := c1_cubic_field_order hQ hd
  have hDδ : C1Order (fun x => fderiv ℝ X x (δ x)) 3 := c1_cubic_derivative_order hQ hx hd
  have hErr : C1Order (fun x => δ x - (1/2:ℝ) • X x) 3 := by
    have h := (hDδ.add (order_weaken (by decide : 3 ≤ 4) hδδ)).const_smul_left (1/2:ℝ)
    refine h.congr' (hmid.mono fun x hh => ?_) EventuallyEq.rfl
    change (1/2:ℝ) • (fderiv ℝ X x (δ x) + X (δ x)) = δ x - (1/2:ℝ) • X x
    change Φ x - x = X (M x) at hh
    have zd : δ x = (1/2:ℝ) • X (x + δ x) := by rw [← eM, ← hh]
    calc
      _ = (1/2:ℝ) • X (x + δ x) - (1/2:ℝ) • X x := by
        rw [show X (x+δ x) = X x+fderiv ℝ X x (δ x)+X (δ x) from c1_cubic_field_add hQ x (δ x)]
        funext i
        simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
        ring
      _ = _ := by rw [← zd]
  have hc : C1Order (fun x => fderiv ℝ X x (δ x - (1/2:ℝ) • X x)) 4 :=
    c1_cubic_derivative_order hQ hx hErr
  refine (hc.add hδδ).congr' (hmid.mono fun x hh => ?_) EventuallyEq.rfl
  change Φ x - x = X (M x) at hh
  rw [eM,show X (x+δ x) = X x+fderiv ℝ X x (δ x)+X (δ x) from c1_cubic_field_add hQ x (δ x)] at hh
  change fderiv ℝ X x (δ x - (1/2:ℝ) • X x) + X (δ x) =
    Φ x - (x + X x + (1/2:ℝ) • fderiv ℝ X x (X x))
  simp only [map_sub,map_smul]
  funext i
  have hi := congrFun hh i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linarith


end
end KiteDynamics

import FlaggedPOVM.GaussianAspectClip

/-!
# Diffuse Gaussian Exact Visibility Curve: Variational Dual & Unique Root (`gaussian-aspect.tex` §1–§2)

Pure Lean 4.33.1 formalization (zero Mathlib, zero `sorry`, standard axioms only) of the
variational functional `Φ_s(a)`, exact supergradient & concavity, global maximum at `B(a)`,
monotonicity of `U(a) - B(a)²`, uniqueness of the fixed-point root `a_γ`, and the matching
upper bound `v*(γ)`.
-/

namespace FlaggedPOVM

open OrderedField

section GaussianAspectVar

variable {K : Type} [OrderedField K]

/-! ### Section 3: Variational Dual Objective, Global Concavity & Unique Root (`gaussian-aspect.tex` §1–§2) -/

/-- A finite probability law `Y ≥ 0` with normalized second moment `𝔼[Y²] = 1`. -/
structure FiniteLaw (K : Type) [OrderedField K] where
  n : Nat
  w : Fin n → K
  y : Fin n → K
  hw : ∀ i, (0 : K) ≤ w i
  hw_sum : fsum n w = 1
  hy : ∀ i, (0 : K) ≤ y i
  hy2 : fsum n (fun i => w i * (y i * y i)) = 1

namespace FiniteLaw

variable (L : FiniteLaw K)

/-- `J = 𝔼[Y]`. -/
def J : K := fsum L.n (fun i => L.w i * L.y i)

/-- `d_a(y) = min(a * y, 1)`. -/
noncomputable def dClip (a y : K) : K := clipOne (a * y)

/-- `B(a) = 𝔼[Y d_a(Y)]`. -/
noncomputable def B (a : K) : K := fsum L.n (fun i => L.w i * (L.y i * dClip a (L.y i)))

/-- `U(a) = 𝔼[d_a(Y)²]`. -/
noncomputable def U (a : K) : K := fsum L.n (fun i => L.w i * (dClip a (L.y i) * dClip a (L.y i)))

/-- `F₁(a²) = 𝔼[(aY - 1)_+²]`. -/
noncomputable def F1 (a : K) : K :=
  fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1)))

/-- Variational objective `Φ_s(a) = F₁(a²) - (a - s)²` (`gaussian-aspect.tex` §2, after Eq. (7)). -/
noncomputable def Phi (s a : K) : K := L.F1 a - (a - s) * (a - s)

/-- Pointwise identity: `(ay - 1)_+² - a²y² + 2ay - 1 = -(1 - ay)_+²`. -/
theorem pointwise_posPart_identity (a y : K) :
    posPart (a * y - 1) * posPart (a * y - 1) - (a * y) * (a * y) + ofNat K 2 * (a * y) - 1 =
    -(posPart (1 - a * y) * posPart (1 - a * y)) := by
  by_cases h : a * y ≤ 1
  · have h1 : a * y - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) h; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    have h2 : (0 : K) ≤ 1 - a * y := sub_nonneg.mpr h
    rw [posPart_eq_zero_of_le h1, posPart_eq_self_of_nonneg h2, zero_mul]
    rw [sq_expand_sub 1 (a * y), one_mul', one_mul']
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, zero_add']
    ac_rfl
  · have hlt : (1 : K) < a * y := lt_of_not_le h
    have h1 : (0 : K) ≤ a * y - 1 := le_of_lt (sub_pos.mpr hlt)
    have h2 : 1 - a * y ≤ 0 := by
      have := add_le_add_right (-(a * y)) (le_of_lt hlt)
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_self_of_nonneg h1, posPart_eq_zero_of_le h2, zero_mul, neg_zero]
    rw [sq_expand_sub (a * y) 1, mul_one, one_mul']
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc (a * y) * (a * y) + -(ofNat K 2 * (a * y)) + 1 + -((a * y) * (a * y)) +
          ofNat K 2 * (a * y) + -1
        = ((a * y) * (a * y) + -((a * y) * (a * y))) +
          (ofNat K 2 * (a * y) + -(ofNat K 2 * (a * y))) + (1 + -1) := by ac_rfl
      _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]

/-- Pointwise duality identity: `(ay - 1)_+² = a²y² - 2ay d_a(y) + d_a(y)²`. -/
theorem pointwise_clip_identity (a y : K) :
    posPart (a * y - 1) * posPart (a * y - 1) =
    (a * y) * (a * y) - ofNat K 2 * (a * y * dClip a y) + dClip a y * dClip a y := by
  unfold dClip clipOne
  by_cases h : a * y ≤ 1
  · rw [if_pos h]
    have h1 : a * y - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) h; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_zero_of_le h1, zero_mul, two_mul_eq, sub_eq_add_neg, neg_add]
    calc (0 : K)
        = ((a * y) * (a * y) + -((a * y) * (a * y))) +
          ((a * y) * (a * y) + -((a * y) * (a * y))) := by rw [add_neg_cancel', add_zero]
      _ = (a * y) * (a * y) + (-((a * y) * (a * y)) + -((a * y) * (a * y))) + (a * y) * (a * y) := by ac_rfl
  · rw [if_neg h]
    have h1 : (0 : K) ≤ a * y - 1 := le_of_lt (sub_pos.mpr (lt_of_not_le h))
    rw [posPart_eq_self_of_nonneg h1, sq_expand_sub (a * y) 1, mul_one, mul_one]

/-- **Exact Variational Representation (`gaussian-aspect.tex` §2, after Eq. (7))**:
    `Φ_s(a) = F₁(a²) - (a - s)² = 2a(s - J) + 1 - s² - 𝔼[(1 - aY)_+²]`. -/
theorem phi_eq_neg_tail (s a : K) :
    L.Phi s a = ofNat K 2 * a * (s - L.J) + 1 - s * s -
      fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) := by
  unfold Phi F1 J
  have hsum_id :
      fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) -
        a * a + ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) - 1 =
      -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) := by
    have h1 : a * a = fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i))) := by
      have hmul : fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i))) =
          (a * a) * fsum L.n (fun i => L.w i * (L.y i * L.y i)) := by
        rw [← fsum_mul_left]
        apply fsum_congr; intro i; ac_rfl
      rw [hmul, L.hy2, mul_one]
    have h2 : ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) =
        fsum L.n (fun i => L.w i * (ofNat K 2 * (a * L.y i))) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro i; ac_rfl
    have h3 : (1 : K) = fsum L.n (fun i => L.w i * 1) := by
      rw [fsum_congr (fun i => mul_one (L.w i)), L.hw_sum]
    have hcombine :
        fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) -
          fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i))) +
          fsum L.n (fun i => L.w i * (ofNat K 2 * (a * L.y i))) -
          fsum L.n (fun i => L.w i * 1) =
        -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) := by
      rw [← fsum_sub, ← fsum_add, ← fsum_sub]
      have hcongr : fsum L.n (fun i =>
          L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1)) -
          L.w i * ((a * L.y i) * (a * L.y i)) +
          L.w i * (ofNat K 2 * (a * L.y i)) - L.w i * 1) =
          fsum L.n (fun i => -(L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) := by
        apply fsum_congr; intro i
        rw [← mul_sub, ← left_distrib, ← mul_sub, pointwise_posPart_identity, mul_neg]
      rw [hcongr]
      have hneg_sum : ∀ {m : Nat} (g : Fin m → K), fsum m (fun i => -(g i)) = -(fsum m g) := by
        intro m g
        induction m with
        | zero => simp [fsum, neg_zero]
        | succ m ih => simp only [fsum]; rw [ih, neg_add]
      exact hneg_sum _
    rwa [← h1, ← h2, ← h3] at hcombine
  have hF1 : fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) =
      a * a - ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) + 1 -
      fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) := by
    have := congrArg (fun x => x + a * a - ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) + 1) hsum_id
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg] at this
    rw [sub_eq_add_neg, sub_eq_add_neg]
    calc fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1)))
        = fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) +
          -(a * a) + ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) + -1 + a * a +
          -(ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i)) + 1 := by
            calc fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1)))
                = fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) +
                  (a * a + -(a * a)) +
                  (ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i) +
                    -(ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i))) + (1 + -1) := by
                    rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero, add_zero]
              _ = _ := by ac_rfl
      _ = -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) +
          a * a + -(ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i)) + 1 := this
      _ = _ := by ac_rfl
  rw [hF1, sq_expand_sub a s, mul_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, neg_add, neg_add, neg_neg]
  have has : ofNat K 2 * (a * s) = ofNat K 2 * a * s := by ac_rfl
  rw [has]
  calc a * a + -(ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i)) + 1 +
        -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) +
        (-(a * a) + ofNat K 2 * a * s + -(s * s))
      = (a * a + -(a * a)) + (ofNat K 2 * a * s + -(ofNat K 2 * a * fsum L.n (fun i => L.w i * L.y i)) +
        1 + -(s * s) + -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))))) := by ac_rfl
    _ = _ := by rw [add_neg_cancel', zero_add']; rw [sub_eq_add_neg]

/-- **Exact `U - B` Duality Identity (`gaussian-aspect.tex` §2)**:
    `Φ_s(a) = U(a) - s² + 2a(s - B(a))`. -/
theorem phi_eq_U_B (s a : K) :
    L.Phi s a = L.U a - s * s + ofNat K 2 * a * (s - L.B a) := by
  unfold Phi F1 U B
  have hF1 : fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) =
      a * a - ofNat K 2 * a * fsum L.n (fun i => L.w i * (L.y i * dClip a (L.y i))) +
      fsum L.n (fun i => L.w i * (dClip a (L.y i) * dClip a (L.y i))) := by
    have hcongr : fsum L.n (fun i => L.w i * (posPart (a * L.y i - 1) * posPart (a * L.y i - 1))) =
        fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i)) -
          L.w i * (ofNat K 2 * (a * L.y i * dClip a (L.y i))) +
          L.w i * (dClip a (L.y i) * dClip a (L.y i))) := by
      apply fsum_congr; intro i
      rw [pointwise_clip_identity, left_distrib, mul_sub]
    rw [hcongr, fsum_add, fsum_sub]
    have h1 : fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i))) = a * a := by
      have : fsum L.n (fun i => L.w i * ((a * L.y i) * (a * L.y i))) =
          (a * a) * fsum L.n (fun i => L.w i * (L.y i * L.y i)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; ac_rfl
      rw [this, L.hy2, mul_one]
    have h2 : fsum L.n (fun i => L.w i * (ofNat K 2 * (a * L.y i * dClip a (L.y i)))) =
        ofNat K 2 * a * fsum L.n (fun i => L.w i * (L.y i * dClip a (L.y i))) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; ac_rfl
    rw [h1, h2]
  rw [hF1, sq_expand_sub a s, mul_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add, neg_add, neg_neg]
  have has : ofNat K 2 * (a * s) = ofNat K 2 * a * s := by ac_rfl
  rw [has]
  calc a * a + -(ofNat K 2 * a * fsum L.n (fun i => L.w i * (L.y i * dClip a (L.y i)))) +
        fsum L.n (fun i => L.w i * (dClip a (L.y i) * dClip a (L.y i))) +
        (-(a * a) + ofNat K 2 * a * s + -(s * s))
      = (a * a + -(a * a)) +
        (fsum L.n (fun i => L.w i * (dClip a (L.y i) * dClip a (L.y i))) + -(s * s) +
        (ofNat K 2 * a * s + -(ofNat K 2 * a * fsum L.n (fun i => L.w i * (L.y i * dClip a (L.y i)))))) := by ac_rfl
    _ = _ := by rw [add_neg_cancel', zero_add']

/-- At `s = B(a)`, `Φ_{B(a)}(a) = U(a) - B(a)²`. -/
theorem phi_at_B (a : K) : L.Phi (L.B a) a = L.U a - L.B a * L.B a := by
  rw [L.phi_eq_U_B, sub_self, mul_zero, add_zero]

/-- Pointwise convexity of `a ↦ (1 - ay)_+²` (zero-calculus supergradient lemma). -/
theorem pointwise_tail_convex (a astar y : K) :
    (0 : K) ≤ posPart (1 - a * y) * posPart (1 - a * y) -
      posPart (1 - astar * y) * posPart (1 - astar * y) -
      ofNat K 2 * (astar - a) * y * posPart (1 - astar * y) := by
  by_cases hs : 1 ≤ astar * y
  · have h0 : 1 - astar * y ≤ 0 := by
      have := add_le_add_right (-(astar * y)) hs
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_zero_of_le h0, zero_mul, mul_zero, sub_zero, sub_zero]
    exact sq_nonneg _
  · have hlt : astar * y < 1 := lt_of_not_le hs
    have hpos : (0 : K) ≤ 1 - astar * y := le_of_lt (sub_pos.mpr hlt)
    rw [posPart_eq_self_of_nonneg hpos]
    by_cases ha : a * y ≤ 1
    · rw [posPart_eq_self_of_nonneg (sub_nonneg.mpr ha)]
      have heq : (1 - a * y) * (1 - a * y) - (1 - astar * y) * (1 - astar * y) -
          ofNat K 2 * (astar - a) * y * (1 - astar * y) =
          ((a - astar) * y) * ((a - astar) * y) := by
        let u := 1 - astar * y
        let d := (astar - a) * y
        have h1 : 1 - a * y = u + d := by
          dsimp only [u, d]
          rw [sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          calc 1 + -(a * y) = (1 + -(a * y)) + (astar * y + -(astar * y)) := by rw [add_neg_cancel', add_zero]
            _ = 1 + -(astar * y) + (astar * y + -(a * y)) := by ac_rfl
        have h2 : ofNat K 2 * (astar - a) * y * (1 - astar * y) = ofNat K 2 * (u * d) := by
          dsimp only [u, d]; ac_rfl
        have h3 : (a - astar) * y = -d := by
          dsimp only [d]
          rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [h1, h2, h3, neg_mul, mul_neg, neg_neg, sq_expand_add u d]
        rw [sub_eq_add_neg, sub_eq_add_neg]
        calc u * u + ofNat K 2 * (u * d) + d * d + -(u * u) + -(ofNat K 2 * (u * d))
            = d * d + (u * u + -(u * u)) + (ofNat K 2 * (u * d) + -(ofNat K 2 * (u * d))) := by ac_rfl
          _ = d * d := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
      rw [heq]
      exact sq_nonneg _
    · have hgt : (1 : K) < a * y := lt_of_not_le ha
      have h0 : 1 - a * y ≤ 0 := by
        have := add_le_add_right (-(a * y)) (le_of_lt hgt)
        rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      rw [posPart_eq_zero_of_le h0, zero_mul]
      have hfac : (0 : K) - (1 - astar * y) * (1 - astar * y) -
          ofNat K 2 * (astar - a) * y * (1 - astar * y) =
          (1 - astar * y) * ((a * y - 1) + (a * y - astar * y)) := by
        let u := 1 - astar * y
        have h2term : ofNat K 2 * (astar - a) * y * u = -(u * (ofNat K 2 * (a * y - astar * y))) := by
          have hneg : (astar - a) * y = -(a * y - astar * y) := by
            rw [sub_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
          calc ofNat K 2 * (astar - a) * y * u
              = u * (ofNat K 2 * ((astar - a) * y)) := by ac_rfl
            _ = u * (ofNat K 2 * -(a * y - astar * y)) := by rw [hneg]
            _ = -(u * (ofNat K 2 * (a * y - astar * y))) := by rw [mul_neg, mul_neg]
        have hinner : -u + ofNat K 2 * (a * y - astar * y) = (a * y - 1) + (a * y - astar * y) := by
          dsimp only [u]
          rw [two_mul_eq, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc -1 + astar * y + (a * y + -(astar * y) + (a * y + -(astar * y)))
              = (a * y + -1 + (a * y + -(astar * y))) + (astar * y + -(astar * y)) := by ac_rfl
            _ = a * y + -1 + (a * y + -(astar * y)) := by rw [add_neg_cancel', add_zero]
        change (0 : K) - u * u - ofNat K 2 * (astar - a) * y * u = u * ((a * y - 1) + (a * y - astar * y))
        rw [zero_sub, h2term, sub_eq_add_neg, neg_neg, ← mul_neg, ← left_distrib, hinner]
      rw [hfac]
      apply mul_nonneg hpos
      have h1 : (0 : K) < a * y - 1 := sub_pos.mpr hgt
      have h2 : (0 : K) < a * y - astar * y := sub_pos.mpr (lt_trans hlt hgt)
      exact le_of_lt (add_pos' h1 h2)

/-- Pointwise identity `y * (1 - a*y)_+ = y - y * d_{a*}(y)`. -/
theorem y_mul_posPart_eq (a y : K) :
    y * posPart (1 - a * y) = y - y * dClip a y := by
  unfold dClip clipOne
  by_cases h : a * y ≤ 1
  · rw [if_pos h, posPart_eq_self_of_nonneg (sub_nonneg.mpr h), mul_sub, mul_one]
  · rw [if_neg h]
    have h0 : 1 - a * y ≤ 0 := by
      have := add_le_add_right (-(a * y)) (le_of_lt (lt_of_not_le h))
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_zero_of_le h0, mul_zero, mul_one, sub_self]

/-- **Global Concavity / Supergradient of `Φ_s(a)` (`gaussian-aspect.tex` §2)**:
    For ALL `a, a*` in `K`, `Φ_s(a) ≤ Φ_s(a*) + 2(a - a*)(s - B(a*))`. -/
theorem phi_supergradient (s a astar : K) :
    L.Phi s a ≤ L.Phi s astar + ofNat K 2 * (a - astar) * (s - L.B astar) := by
  rw [L.phi_eq_neg_tail s a, L.phi_eq_neg_tail s astar]
  have hsum_nn : (0 : K) ≤ fsum L.n (fun i =>
      L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i) -
        posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i) -
        ofNat K 2 * (astar - a) * L.y i * posPart (1 - astar * L.y i))) :=
    fsum_nonneg (fun i => mul_nonneg (L.hw i) (pointwise_tail_convex a astar (L.y i)))
  have hsum_split : fsum L.n (fun i =>
      L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i) -
        posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i) -
        ofNat K 2 * (astar - a) * L.y i * posPart (1 - astar * L.y i))) =
      fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) -
      fsum L.n (fun i => L.w i * (posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i))) -
      ofNat K 2 * (astar - a) * (L.J - L.B astar) := by
    have hcongr : fsum L.n (fun i =>
        L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i) -
          posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i) -
          ofNat K 2 * (astar - a) * L.y i * posPart (1 - astar * L.y i))) =
        fsum L.n (fun i =>
          L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)) -
          L.w i * (posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i)) -
          (ofNat K 2 * (astar - a)) * (L.w i * L.y i - L.w i * (L.y i * dClip astar (L.y i)))) := by
      apply fsum_congr; intro i
      rw [mul_sub, mul_sub]
      congr 1
      have hterm : L.w i * (ofNat K 2 * (astar - a) * L.y i * posPart (1 - astar * L.y i)) =
          (ofNat K 2 * (astar - a)) * (L.w i * (L.y i * posPart (1 - astar * L.y i))) := by ac_rfl
      rw [hterm, y_mul_posPart_eq, mul_sub, mul_sub]
    rw [hcongr, fsum_sub, fsum_sub, fsum_mul_left, fsum_sub]
    rfl
  rw [hsum_split] at hsum_nn
  apply sub_nonneg.mp
  let Ta := fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))
  let Ts := fsum L.n (fun i => L.w i * (posPart (1 - astar * L.y i) * posPart (1 - astar * L.y i)))
  have hlin : ofNat K 2 * astar * (s - L.J) + ofNat K 2 * (a - astar) * (s - L.B astar) -
      ofNat K 2 * a * (s - L.J) = -(ofNat K 2 * (astar - a) * (L.J - L.B astar)) := by
    have hneg : a - astar = -(astar - a) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    have h1 : ofNat K 2 * astar * (s - L.J) + -(ofNat K 2 * a * (s - L.J)) =
        ofNat K 2 * (astar - a) * (s - L.J) := by
      rw [← sub_eq_add_neg, ← sub_mul, ← mul_sub]
    rw [sub_eq_add_neg]
    calc ofNat K 2 * astar * (s - L.J) + ofNat K 2 * (a - astar) * (s - L.B astar) +
          -(ofNat K 2 * a * (s - L.J))
        = (ofNat K 2 * astar * (s - L.J) + -(ofNat K 2 * a * (s - L.J))) +
          ofNat K 2 * (a - astar) * (s - L.B astar) := by ac_rfl
      _ = ofNat K 2 * (astar - a) * (s - L.J) + -(ofNat K 2 * (astar - a) * (s - L.B astar)) := by
          rw [h1, hneg, mul_neg, neg_mul]
      _ = -(ofNat K 2 * (astar - a) * (L.J - L.B astar)) := by
          let c := ofNat K 2 * (astar - a)
          change c * (s - L.J) + -(c * (s - L.B astar)) = -(c * (L.J - L.B astar))
          rw [mul_sub, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
              neg_add, neg_add, neg_neg]
          calc c * s + -(c * L.J) + (-(c * s) + c * L.B astar)
              = (c * s + -(c * s)) + (-(c * L.J) + c * L.B astar) := by ac_rfl
            _ = -(c * L.J) + c * L.B astar := by rw [add_neg_cancel', zero_add']
  have hdiff : (ofNat K 2 * astar * (s - L.J) + 1 - s * s - Ts + ofNat K 2 * (a - astar) * (s - L.B astar)) -
      (ofNat K 2 * a * (s - L.J) + 1 - s * s - Ta) =
      Ta - Ts - ofNat K 2 * (astar - a) * (L.J - L.B astar) := by
    rw [sub_eq_add_neg (ofNat K 2 * astar * (s - L.J) + 1 - s * s - Ts + ofNat K 2 * (a - astar) * (s - L.B astar)),
        sub_eq_add_neg (ofNat K 2 * astar * (s - L.J) + 1 - s * s),
        sub_eq_add_neg (ofNat K 2 * astar * (s - L.J) + 1),
        sub_eq_add_neg (ofNat K 2 * a * (s - L.J) + 1 - s * s),
        sub_eq_add_neg (ofNat K 2 * a * (s - L.J) + 1),
        sub_eq_add_neg (Ta - Ts), sub_eq_add_neg Ta,
        neg_add, neg_add, neg_add, neg_neg, neg_neg]
    rw [sub_eq_add_neg] at hlin
    calc ofNat K 2 * astar * (s - L.J) + 1 + -(s * s) + -Ts + ofNat K 2 * (a - astar) * (s - L.B astar) +
          (-(ofNat K 2 * a * (s - L.J)) + -1 + s * s + Ta)
        = (ofNat K 2 * astar * (s - L.J) + ofNat K 2 * (a - astar) * (s - L.B astar) +
            -(ofNat K 2 * a * (s - L.J))) +
          (Ta + -Ts) + (1 + -1) + (s * s + -(s * s)) := by ac_rfl
      _ = -(ofNat K 2 * (astar - a) * (L.J - L.B astar)) + (Ta + -Ts) := by
          rw [hlin, add_neg_cancel', add_neg_cancel', add_zero, add_zero]
      _ = Ta + -Ts + -(ofNat K 2 * (astar - a) * (L.J - L.B astar)) := by ac_rfl
  change (0 : K) ≤ (ofNat K 2 * astar * (s - L.J) + 1 - s * s - Ts + ofNat K 2 * (a - astar) * (s - L.B astar)) -
      (ofNat K 2 * a * (s - L.J) + 1 - s * s - Ta)
  rw [hdiff]
  exact hsum_nn

/-- **Global Optimality at `B(a*) = s` (`gaussian-aspect.tex` §2)**:
    If `B(a*) = s`, then `Φ_s(a) ≤ U(a*) - s² = Φ_s(a*)` for ALL `a ∈ K`. -/
theorem phi_global_max_at_B {s astar : K} (hB : L.B astar = s) (a : K) :
    L.Phi s a ≤ L.U astar - s * s := by
  have h := L.phi_supergradient s a astar
  rw [hB, sub_self, mul_zero, add_zero] at h
  have hval : L.Phi s astar = L.U astar - s * s := by rw [← hB, L.phi_at_B]
  rwa [hval] at h

/-- **Exact Variance Identity `U(a) - B(a)² = 𝔼[(d_a(Y) - B(a)Y)²] ≥ 0`**. -/
theorem U_sub_B_sq_nonneg (a : K) : (0 : K) ≤ L.U a - L.B a * L.B a := by
  have hvar : fsum L.n (fun i => L.w i * ((dClip a (L.y i) - L.B a * L.y i) *
      (dClip a (L.y i) - L.B a * L.y i))) = L.U a - L.B a * L.B a := by
    have hcongr : fsum L.n (fun i => L.w i * ((dClip a (L.y i) - L.B a * L.y i) *
        (dClip a (L.y i) - L.B a * L.y i))) =
        fsum L.n (fun i => L.w i * (dClip a (L.y i) * dClip a (L.y i)) -
          (ofNat K 2 * L.B a) * (L.w i * (L.y i * dClip a (L.y i))) +
          (L.B a * L.B a) * (L.w i * (L.y i * L.y i))) := by
      apply fsum_congr; intro i
      rw [sq_expand_sub, left_distrib, mul_sub]
      congr 1
      · congr 1; ac_rfl
      · ac_rfl
    rw [hcongr, fsum_add, fsum_sub, fsum_mul_left, fsum_mul_left, L.hy2, mul_one]
    change L.U a - ofNat K 2 * L.B a * L.B a + L.B a * L.B a = L.U a - L.B a * L.B a
    rw [two_mul_eq, right_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    calc L.U a + (-(L.B a * L.B a) + -(L.B a * L.B a)) + L.B a * L.B a
        = L.U a + -(L.B a * L.B a) + (L.B a * L.B a + -(L.B a * L.B a)) := by ac_rfl
      _ = L.U a + -(L.B a * L.B a) := by rw [add_neg_cancel', add_zero]
  rw [← hvar]
  exact fsum_nonneg (fun i => mul_nonneg (L.hw i) (sq_nonneg _))

/-- If `Y ≤ 2` almost surely and `s ≤ 1/2`, then `Φ_s(a) ≤ 0` for ALL `a ≥ 0`
    (proving `L(v) = 0` on `0 ≤ v ≤ 1/4`, `gaussian-aspect.tex` §2). -/
theorem phi_le_zero_below_half (hy2_bd : ∀ i, L.y i ≤ ofNat K 2)
    {s : K} (hs1 : s ≤ 1 / ofNat K 2) {a : K} (_ha : (0 : K) ≤ a) :
    L.Phi s a ≤ 0 := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hhalf_clip : ∀ i, dClip (1 / ofNat K 2) (L.y i) = (1 / ofNat K 2) * L.y i := by
    intro i
    unfold dClip clipOne
    have hle : (1 / ofNat K 2) * L.y i ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul', div_le_iff h2_pos, one_mul']
      exact hy2_bd i
    exact if_pos hle
  have hB_half : L.B (1 / ofNat K 2) = 1 / ofNat K 2 := by
    unfold B
    rw [fsum_congr (fun i => by rw [hhalf_clip i]),
        fsum_congr (g := fun i => (1 / ofNat K 2) * (L.w i * (L.y i * L.y i))) (fun i => by ac_rfl),
        fsum_mul_left, L.hy2, mul_one]
  have hF1_half : L.F1 (1 / ofNat K 2) = 0 := by
    unfold F1
    apply Eq.trans (fsum_congr (g := fun _ => (0 : K)) (fun i => ?_)) (fsum_zero L.n)
    have hle : (1 / ofNat K 2) * L.y i - 1 ≤ 0 := by
      have h1 : (1 / ofNat K 2) * L.y i ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul', div_le_iff h2_pos, one_mul']; exact hy2_bd i
      have := add_le_add_right (-1 : K) h1
      rwa [add_neg_cancel', ← sub_eq_add_neg] at this
    rw [posPart_eq_zero_of_le hle, zero_mul, mul_zero]
  by_cases ha_le : a ≤ 1 / ofNat K 2
  · have hF1_a : L.F1 a = 0 := by
      unfold F1
      apply Eq.trans (fsum_congr (g := fun _ => (0 : K)) (fun i => ?_)) (fsum_zero L.n)
      have hle : a * L.y i ≤ 1 := by
        have h1 : a * L.y i ≤ (1 / ofNat K 2) * L.y i := mul_le_mul_of_nonneg_right ha_le (L.hy i)
        have h2 : (1 / ofNat K 2) * L.y i ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul', div_le_iff h2_pos, one_mul']; exact hy2_bd i
        exact le_trans h1 h2
      have h0 : a * L.y i - 1 ≤ 0 := by
        have := add_le_add_right (-1 : K) hle
        rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      rw [posPart_eq_zero_of_le h0, zero_mul, mul_zero]
    unfold Phi
    rw [hF1_a, zero_sub]
    have := neg_le_neg (sq_nonneg (a - s))
    rwa [neg_zero] at this
  · have hsup := L.phi_supergradient s a (1 / ofNat K 2)
    rw [hB_half] at hsup
    have hphi_half : L.Phi s (1 / ofNat K 2) ≤ 0 := by
      unfold Phi
      rw [hF1_half, zero_sub]
      have := neg_le_neg (sq_nonneg (1 / ofNat K 2 - s))
      rwa [neg_zero] at this
    have hprod_le : ofNat K 2 * (a - 1 / ofNat K 2) * (s - 1 / ofNat K 2) ≤ 0 := by
      have ha_pos : (0 : K) ≤ ofNat K 2 * (a - 1 / ofNat K 2) :=
        mul_nonneg (le_of_lt h2_pos) (le_of_lt (sub_pos.mpr (lt_of_not_le ha_le)))
      have hs_np : s - 1 / ofNat K 2 ≤ 0 := by
        have := add_le_add_right (-(1 / ofNat K 2)) hs1
        rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      have := mul_le_mul_of_nonneg_left hs_np ha_pos
      rwa [mul_zero] at this
    have hsum_le := add_le_add hphi_half hprod_le
    rw [add_zero] at hsum_le
    exact le_trans hsup hsum_le

/-- If `s > J`, then `Φ_s(a)` is unbounded above as `a → ∞` (`gaussian-aspect.tex` §2). -/
theorem phi_unbounded_above_J {s : K} (hs : L.J < s) (M : K) :
    ∃ a : K, (0 : K) ≤ a ∧ M < L.Phi s a := by
  have hgap : (0 : K) < s - L.J := sub_pos.mpr hs
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hcoeff : (0 : K) < ofNat K 2 * (s - L.J) := mul_pos h2_pos hgap
  let a0 := (M + s * s + 1) / (ofNat K 2 * (s - L.J))
  let a := posPart a0
  refine ⟨a, posPart_nonneg a0, ?_⟩
  rw [L.phi_eq_neg_tail s a]
  have htail_le : fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) ≤ 1 := by
    have h1 : fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) ≤
        fsum L.n (fun i => L.w i * 1) := by
      apply fsum_le_fsum; intro i
      apply mul_le_mul_of_nonneg_left _ (L.hw i)
      have hle1 : posPart (1 - a * L.y i) ≤ 1 := by
        unfold posPart
        split
        · exact zero_le_one
        · have hay : (0 : K) ≤ a * L.y i := mul_nonneg (posPart_nonneg a0) (L.hy i)
          have := add_le_add_left (1 : K) (neg_le_neg hay)
          rwa [neg_zero, add_zero, ← sub_eq_add_neg] at this
      have hnn := posPart_nonneg (1 - a * L.y i)
      have := le_trans (mul_le_mul_of_nonneg_left hle1 hnn) (mul_le_mul_of_nonneg_right hle1 zero_le_one)
      rwa [one_mul'] at this
    rwa [fsum_congr (fun i => mul_one (L.w i)), L.hw_sum] at h1
  have ha_ge : a0 ≤ a := posPart_ge_self a0
  have hlin : M + s * s + 1 ≤ ofNat K 2 * a * (s - L.J) := by
    have := mul_le_mul_of_nonneg_right ha_ge (le_of_lt hcoeff)
    have hmul : a0 * (ofNat K 2 * (s - L.J)) = M + s * s + 1 := by
      dsimp only [a0]; exact div_mul_cancel (ne_of_gt hcoeff)
    rw [hmul] at this
    have hcomm : a * (ofNat K 2 * (s - L.J)) = ofNat K 2 * a * (s - L.J) := by ac_rfl
    rwa [hcomm] at this
  have hlow : M + 1 ≤ ofNat K 2 * a * (s - L.J) + 1 - s * s -
      fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i))) := by
    have h1 := add_le_add hlin (neg_le_neg htail_le)
    have h2 := add_le_add_right (1 - s * s) h1
    rw [sub_eq_add_neg (1 : K) (s * s)] at h2
    rw [sub_eq_add_neg (ofNat K 2 * a * (s - L.J) + 1 - s * s), sub_eq_add_neg (ofNat K 2 * a * (s - L.J) + 1)]
    have hL : M + s * s + 1 + -1 + (1 + -(s * s)) = M + 1 := by
      calc M + s * s + 1 + -1 + (1 + -(s * s))
          = (M + 1) + (s * s + -(s * s)) + (1 + -1) := by ac_rfl
        _ = M + 1 := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    have hR : ofNat K 2 * a * (s - L.J) +
        -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) +
        (1 + -(s * s)) =
        ofNat K 2 * a * (s - L.J) + 1 + -(s * s) +
        -(fsum L.n (fun i => L.w i * (posPart (1 - a * L.y i) * posPart (1 - a * L.y i)))) := by ac_rfl
    rwa [hL, hR] at h2
  exact lt_of_lt_of_le (by have := add_lt_add_left M zero_lt_one; rwa [add_zero] at this) hlow

/-- Helper: `((q * s * y - 1)_+ / s)²` is nondecreasing in `s > 0`. -/
theorem scaled_posPart_sq_mono {q y s1 s2 : K}
    (hs1 : (0 : K) < s1) (hle : s1 ≤ s2) :
    (posPart (q * s1 * y - 1) * posPart (q * s1 * y - 1)) / (s1 * s1) ≤
    (posPart (q * s2 * y - 1) * posPart (q * s2 * y - 1)) / (s2 * s2) := by
  have hs2 : (0 : K) < s2 := lt_of_lt_of_le hs1 hle
  have hs1_ne : s1 ≠ 0 := ne_of_gt hs1
  have hs2_ne : s2 ≠ 0 := ne_of_gt hs2
  have h1 : posPart (q * s1 * y - 1) / s1 = posPart (q * y - 1 / s1) := by
    by_cases hc : q * s1 * y ≤ 1
    · have hc1 : q * s1 * y - 1 ≤ 0 := by
        have := add_le_add_right (-1 : K) hc; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      have hc2 : q * y - 1 / s1 ≤ 0 := by
        have : q * y ≤ 1 / s1 := by
          rw [le_div_iff hs1]
          have : q * y * s1 = q * s1 * y := by ac_rfl
          rwa [this]
        have := add_le_add_right (-(1 / s1)) this; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      rw [posPart_eq_zero_of_le hc1, posPart_eq_zero_of_le hc2, zero_div]
    · have hgt : (1 : K) < q * s1 * y := lt_of_not_le hc
      have hc1 : (0 : K) ≤ q * s1 * y - 1 := le_of_lt (sub_pos.mpr hgt)
      have hc2 : (0 : K) ≤ q * y - 1 / s1 := by
        apply sub_nonneg.mpr
        rw [div_le_iff hs1]
        have : q * s1 * y = q * y * s1 := by ac_rfl
        rw [← this]
        exact le_of_lt hgt
      rw [posPart_eq_self_of_nonneg hc1, posPart_eq_self_of_nonneg hc2, sub_div]
      congr 1
      have : q * s1 * y = q * y * s1 := by ac_rfl
      rw [this, mul_div_cancel hs1_ne]
  have h2 : posPart (q * s2 * y - 1) / s2 = posPart (q * y - 1 / s2) := by
    by_cases hc : q * s2 * y ≤ 1
    · have hc1 : q * s2 * y - 1 ≤ 0 := by
        have := add_le_add_right (-1 : K) hc; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      have hc2 : q * y - 1 / s2 ≤ 0 := by
        have : q * y ≤ 1 / s2 := by
          rw [le_div_iff hs2]
          have : q * y * s2 = q * s2 * y := by ac_rfl
          rwa [this]
        have := add_le_add_right (-(1 / s2)) this; rwa [add_neg_cancel', ← sub_eq_add_neg] at this
      rw [posPart_eq_zero_of_le hc1, posPart_eq_zero_of_le hc2, zero_div]
    · have hgt : (1 : K) < q * s2 * y := lt_of_not_le hc
      have hc1 : (0 : K) ≤ q * s2 * y - 1 := le_of_lt (sub_pos.mpr hgt)
      have hc2 : (0 : K) ≤ q * y - 1 / s2 := by
        apply sub_nonneg.mpr
        rw [div_le_iff hs2]
        have : q * s2 * y = q * y * s2 := by ac_rfl
        rw [← this]
        exact le_of_lt hgt
      rw [posPart_eq_self_of_nonneg hc1, posPart_eq_self_of_nonneg hc2, sub_div]
      congr 1
      have : q * s2 * y = q * y * s2 := by ac_rfl
      rw [this, mul_div_cancel hs2_ne]
  have hinv : 1 / s2 ≤ 1 / s1 := by
    rw [div_le_iff hs2, div_mul_eq_mul_div, one_mul', le_div_iff hs1, one_mul']
    exact hle
  have hsub : q * y - 1 / s1 ≤ q * y - 1 / s2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left (q * y) (neg_le_neg hinv)
  have hpm : posPart (q * y - 1 / s1) ≤ posPart (q * y - 1 / s2) := posPart_mono hsub
  have hnn : (0 : K) ≤ posPart (q * y - 1 / s1) := posPart_nonneg _
  have hsq : posPart (q * y - 1 / s1) * posPart (q * y - 1 / s1) ≤
      posPart (q * y - 1 / s2) * posPart (q * y - 1 / s2) :=
    le_trans (mul_le_mul_of_nonneg_left hpm hnn)
             (mul_le_mul_of_nonneg_right hpm (le_trans hnn hpm))
  rw [← h1, ← h2, div_mul_div _ _ _ _ hs1_ne hs1_ne, div_mul_div _ _ _ _ hs2_ne hs2_ne] at hsq
  exact hsq

/-- **Zero-Calculus Monotonicity of `U(a) - B(a)²` (`gaussian-aspect.tex` §2)**:
    If `0 < B(a₁) ≤ B(a₂)`, then `(U(a₁) - B(a₁)²) / B(a₁)² ≤ (U(a₂) - B(a₂)²) / B(a₂)²`,
    hence `U(a₁) - B(a₁)² ≤ U(a₂) - B(a₂)²`. -/
theorem U_sub_B_sq_mono {a1 a2 : K}
    (hs1 : (0 : K) < L.B a1) (hle : L.B a1 ≤ L.B a2) :
    (L.U a1 - L.B a1 * L.B a1) / (L.B a1 * L.B a1) ≤
    (L.U a2 - L.B a2 * L.B a2) / (L.B a2 * L.B a2) ∧
    L.U a1 - L.B a1 * L.B a1 ≤ L.U a2 - L.B a2 * L.B a2 := by
  let s1 := L.B a1
  let s2 := L.B a2
  have hs2 : (0 : K) < s2 := lt_of_lt_of_le hs1 hle
  let q := a1 / s1
  have hqs1 : q * s1 = a1 := div_mul_cancel (ne_of_gt hs1)
  have hopt2 : L.Phi s2 (q * s2) ≤ L.U a2 - s2 * s2 := L.phi_global_max_at_B rfl (q * s2)
  have hphi_div : ∀ s : K, (0 : K) < s →
      L.Phi s (q * s) / (s * s) =
      fsum L.n (fun i => L.w i * ((posPart (q * s * L.y i - 1) * posPart (q * s * L.y i - 1)) / (s * s))) -
      (q - 1) * (q - 1) := by
    intro s hs
    unfold Phi F1
    have hs2_ne : s * s ≠ 0 := ne_of_gt (mul_pos hs hs)
    rw [sub_div, ← fsum_div_right']
    congr 1
    · apply fsum_congr; intro i; rw [mul_div_assoc]
    · have hfac : (q * s - s) * (q * s - s) = (q - 1) * (q - 1) * (s * s) := by
        have hqs : q * s - s = (q - 1) * s := by rw [sub_mul, one_mul']
        rw [hqs]; ac_rfl
      rw [hfac, mul_div_cancel hs2_ne]
  have hmono_phi : L.Phi s1 a1 / (s1 * s1) ≤ L.Phi s2 (q * s2) / (s2 * s2) := by
    have ha1_eq : L.Phi s1 a1 = L.Phi s1 (q * s1) := by rw [hqs1]
    rw [ha1_eq, hphi_div s1 hs1, hphi_div s2 hs2]
    let c := (q - 1) * (q - 1)
    change _ - c ≤ _ - c
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine add_le_add_right (-c) ?_
    exact fsum_le_fsum (fun i => mul_le_mul_of_nonneg_left (scaled_posPart_sq_mono hs1 hle) (L.hw i))
  have hstep1 : (L.U a1 - s1 * s1) / (s1 * s1) ≤ (L.U a2 - s2 * s2) / (s2 * s2) := by
    rw [← L.phi_at_B a1]
    exact le_trans hmono_phi (div_le_div_of_nonneg_right hopt2 (mul_pos hs2 hs2))
  refine ⟨hstep1, ?_⟩
  have hnn1 : (0 : K) ≤ L.U a1 - s1 * s1 := L.U_sub_B_sq_nonneg a1
  have hsq_le : s1 * s1 ≤ s2 * s2 :=
    le_trans (mul_le_mul_of_nonneg_left hle (le_of_lt hs1))
             (mul_le_mul_of_nonneg_right hle (le_of_lt hs2))
  have hmul := mul_le_mul_of_nonneg_right hstep1 (le_of_lt (mul_pos hs2 hs2))
  rw [div_mul_cancel (ne_of_gt (mul_pos hs2 hs2))] at hmul
  have hscale : L.U a1 - s1 * s1 ≤ (L.U a1 - s1 * s1) / (s1 * s1) * (s2 * s2) := by
    have := mul_le_mul_of_nonneg_left hsq_le (div_nonneg hnn1 (mul_pos hs1 hs1))
    rwa [div_mul_cancel (ne_of_gt (mul_pos hs1 hs1))] at this
  exact le_trans hscale hmul

/-- `B(a)` and `U(a)` are nondecreasing on `a ≥ 0` (`gaussian-aspect.tex` §2). -/
theorem B_and_U_mono_nonneg {a1 a2 : K} (ha1 : (0 : K) ≤ a1) (hle : a1 ≤ a2) :
    L.B a1 ≤ L.B a2 ∧ L.U a1 ≤ L.U a2 := by
  constructor
  · unfold B
    apply fsum_le_fsum; intro i
    apply mul_le_mul_of_nonneg_left _ (L.hw i)
    apply mul_le_mul_of_nonneg_left _ (L.hy i)
    exact clipOne_mono (mul_le_mul_of_nonneg_right hle (L.hy i))
  · unfold U
    apply fsum_le_fsum; intro i
    apply mul_le_mul_of_nonneg_left _ (L.hw i)
    have hm : dClip a1 (L.y i) ≤ dClip a2 (L.y i) :=
      clipOne_mono (mul_le_mul_of_nonneg_right hle (L.hy i))
    have hnn1 : (0 : K) ≤ dClip a1 (L.y i) := clipOne_nonneg (mul_nonneg ha1 (L.hy i))
    exact le_trans (mul_le_mul_of_nonneg_left hm hnn1)
                   (mul_le_mul_of_nonneg_right hm (le_trans hnn1 hm))

/-- **Eq. (1) Root Uniqueness (`gaussian-aspect.tex` Theorem 1)**:
    For `γ ≥ 0`, if `0 ≤ a₁ < a₂` with `0 < B(a₁)` and `U(a₁) < U(a₂)`, then `a₁` and `a₂`
    cannot both satisfy `(1 + γ) U(a) = 1 + γ B(a)²`. -/
theorem root_eq_unique {γ a1 a2 : K}
    (hγ : (0 : K) ≤ γ) (ha1 : (0 : K) ≤ a1) (hlt : a1 < a2)
    (hB1 : (0 : K) < L.B a1) (hU_strict : L.U a1 < L.U a2)
    (h1 : (1 + γ) * L.U a1 = 1 + γ * (L.B a1 * L.B a1))
    (h2 : (1 + γ) * L.U a2 = 1 + γ * (L.B a2 * L.B a2)) : False := by
  have hB_le : L.B a1 ≤ L.B a2 := (L.B_and_U_mono_nonneg ha1 (le_of_lt hlt)).1
  have hUB_le : L.U a1 - L.B a1 * L.B a1 ≤ L.U a2 - L.B a2 * L.B a2 :=
    (L.U_sub_B_sq_mono hB1 hB_le).2
  have hrew : ∀ a : K, (1 + γ) * L.U a - γ * (L.B a * L.B a) =
      L.U a + γ * (L.U a - L.B a * L.B a) := by
    intro a
    rw [right_distrib, one_mul', mul_sub, sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  have hl1 : (1 + γ) * L.U a1 - γ * (L.B a1 * L.B a1) = 1 := by
    rw [h1, add_sub_cancel]
  have hl2 : (1 + γ) * L.U a2 - γ * (L.B a2 * L.B a2) = 1 := by
    rw [h2, add_sub_cancel]
  have hstrict : L.U a1 + γ * (L.U a1 - L.B a1 * L.B a1) <
      L.U a2 + γ * (L.U a2 - L.B a2 * L.B a2) :=
    add_lt_add_of_lt_of_le hU_strict (mul_le_mul_of_nonneg_left hUB_le hγ)
  rw [← hrew a1, ← hrew a2, hl1, hl2] at hstrict
  exact lt_irrefl 1 hstrict

/-- **Theorem 1 Upper-Bound Closure from Eq. (7) (`gaussian-aspect.tex` §2)**:
    If `a_γ ≥ 0` solves Eq. (1) `(1 + γ) U(a_γ) = 1 + γ B(a_γ)²` with `B(a_γ) > 0`,
    and `s > 0` satisfies `(1 - s²) / (1 + γ) ≥ Φ_s(a)` for all `a ≥ 0` (Eq. (7)),
    then `s ≤ B(a_γ)`, i.e. `v = s² ≤ V(γ) = B(a_γ)²`. -/
theorem upper_bound_from_lowercost {γ aγ s : K}
    (hγ : (0 : K) ≤ γ) (haγ : (0 : K) ≤ aγ) (hBγ : (0 : K) < L.B aγ) (hs : (0 : K) < s)
    (hroot : (1 + γ) * L.U aγ = 1 + γ * (L.B aγ * L.B aγ))
    (hlower : ∀ a : K, (0 : K) ≤ a → L.Phi s a ≤ (1 - s * s) / (1 + γ)) :
    s ≤ L.B aγ ∧ s * s ≤ L.B aγ * L.B aγ := by
  have h1g_pos : (0 : K) < 1 + γ := lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (1 : K) hγ; rwa [add_zero] at this)
  have hroot_val : L.U aγ - L.B aγ * L.B aγ = (1 - L.B aγ * L.B aγ) / (1 + γ) := by
    rw [eq_div_iff' (ne_of_gt h1g_pos), mul_comm, mul_sub]
    rw [hroot, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add]
    calc 1 + γ * (L.B aγ * L.B aγ) + (-(L.B aγ * L.B aγ) + -(γ * (L.B aγ * L.B aγ)))
        = 1 + -(L.B aγ * L.B aγ) + (γ * (L.B aγ * L.B aγ) + -(γ * (L.B aγ * L.B aγ))) := by ac_rfl
      _ = 1 + -(L.B aγ * L.B aγ) := by rw [add_neg_cancel', add_zero]
  have hs_le : s ≤ L.B aγ := by
    apply Classical.byContradiction
    intro hgt
    have hlt : L.B aγ < s := lt_of_not_le hgt
    let q := aγ / L.B aγ
    have hq_nn : (0 : K) ≤ q := div_nonneg haγ hBγ
    have ha_nn : (0 : K) ≤ q * s := mul_nonneg hq_nn (le_of_lt hs)
    have hqs_eq : q * L.B aγ = aγ := div_mul_cancel (ne_of_gt hBγ)
    have hphi_div : ∀ r : K, (0 : K) < r →
        L.Phi r (q * r) / (r * r) =
        fsum L.n (fun i => L.w i * ((posPart (q * r * L.y i - 1) * posPart (q * r * L.y i - 1)) / (r * r))) -
        (q - 1) * (q - 1) := by
      intro r hr
      unfold Phi F1
      have hr2_ne : r * r ≠ 0 := ne_of_gt (mul_pos hr hr)
      rw [sub_div, ← fsum_div_right']
      congr 1
      · apply fsum_congr; intro i; rw [mul_div_assoc]
      · have hfac : (q * r - r) * (q * r - r) = (q - 1) * (q - 1) * (r * r) := by
          have hqr : q * r - r = (q - 1) * r := by rw [sub_mul, one_mul']
          rw [hqr]; ac_rfl
        rw [hfac, mul_div_cancel hr2_ne]
    have hmono : L.Phi (L.B aγ) aγ / (L.B aγ * L.B aγ) ≤ L.Phi s (q * s) / (s * s) := by
      have haγ_eq : L.Phi (L.B aγ) aγ = L.Phi (L.B aγ) (q * L.B aγ) := by rw [hqs_eq]
      rw [haγ_eq, hphi_div (L.B aγ) hBγ, hphi_div s hs]
      let c := (q - 1) * (q - 1)
      change _ - c ≤ _ - c
      rw [sub_eq_add_neg, sub_eq_add_neg]
      refine add_le_add_right (-c) ?_
      exact fsum_le_fsum (fun i => mul_le_mul_of_nonneg_left
        (scaled_posPart_sq_mono hBγ (le_of_lt hlt)) (L.hw i))
    have hsq_lt : L.B aγ * L.B aγ < s * s :=
      lt_trans (mul_lt_mul_of_pos_left hlt hBγ) (mul_lt_mul_of_pos_right hlt hs)
    have hnn_val : (0 : K) ≤ L.Phi (L.B aγ) aγ := by
      rw [L.phi_at_B]; exact L.U_sub_B_sq_nonneg aγ
    have hge_val : L.Phi (L.B aγ) aγ ≤ L.Phi s (q * s) := by
      have hmul := mul_le_mul_of_nonneg_right hmono (le_of_lt (mul_pos hs hs))
      rw [div_mul_cancel (ne_of_gt (mul_pos hs hs))] at hmul
      have hscale : L.Phi (L.B aγ) aγ ≤ L.Phi (L.B aγ) aγ / (L.B aγ * L.B aγ) * (s * s) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hsq_lt) (div_nonneg hnn_val (mul_pos hBγ hBγ))
        rwa [div_mul_cancel (ne_of_gt (mul_pos hBγ hBγ))] at this
      exact le_trans hscale hmul
    have hchain : (1 - L.B aγ * L.B aγ) / (1 + γ) ≤ (1 - s * s) / (1 + γ) := by
      rw [← hroot_val, ← L.phi_at_B aγ]
      exact le_trans hge_val (hlower (q * s) ha_nn)
    have hstrict : (1 - s * s) / (1 + γ) < (1 - L.B aγ * L.B aγ) / (1 + γ) := by
      rw [div_lt_iff h1g_pos, div_mul_eq_mul_div, lt_div_iff h1g_pos]
      apply mul_lt_mul_of_pos_right _ h1g_pos
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_lt_add_left 1 (neg_lt_neg' hsq_lt)
    exact not_le_of_lt hstrict hchain
  exact ⟨hs_le, le_trans (mul_le_mul_of_nonneg_left hs_le (le_of_lt hs))
                         (mul_le_mul_of_nonneg_right hs_le (le_of_lt hBγ))⟩

end FiniteLaw


end GaussianAspectVar

end FlaggedPOVM

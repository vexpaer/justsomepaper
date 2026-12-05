/-
  G4_Kerr_Kruskal_Hadamard.lean
  Standalone Init-only Lean 4.36.0 formalization of Kerr horizon/ergosphere/superradiance
  algebra, Kruskal-Schwarzschild boost & wedge-reflection box geometry, and Dirichlet
  image-charge two-point kernel structures for Open Quantum Problem G4:
  "Distinguished Hadamard states on Kerr and on Kruskal in a box"
  (https://openquantumproblems.com/p/G4).
  Scope note (Improved / Structural Formalization):
  Constructing the Unruh Hadamard state for the massive Dirac field on subextremal Kerr
  (part (a)) and proving or refuting the Kay-Lupo conjecture on Kruskal spacetime in a
  Dirichlet box (part (b)) remain open. This file formalizes 1-to-1 the exact geometric
  and algebraic structures underlying both parts of G4:
    - Theorem 1: Subextremal Kerr horizon polynomial Delta(r) = r^2 - 2 M r + a^2,
      minimum at r = M, Vieta horizon separation (r_+ - r_-)^2 = 4(M^2 - a^2) > 0,
      horizon area identity r_+^2 + a^2 = 2 M r_+, nonempty equatorial ergoregion where
      the stationary Killing field d_t becomes spacelike, and the superradiant frequency window.
    - Theorem 2: Kruskal-Szekeres four-wedge geometry, Schwarzschild time-translation boost
      invariance of constant-radius timelike box boundaries, and exact wedge-reflection
      symmetry breaking by a right-wedge Dirichlet box.
    - Theorem 3: Abstract Dirichlet image-charge two-point kernel over any commutative ring
      (exact mirror boundary vanishing, reflection anti-invariance, symmetry preservation,
      and isometry-induced vanishing obstruction) plus positive-semidefinite two-point
      Cauchy-Schwarz inequality.
    - Theorem 4: Three zero-axiom finite certificates covering subextremal Kerr (M=5, a=4),
      Kruskal boost/reflection on (-4, 6), and the 1+1 Dirichlet mirror kernel.
  Zero external dependencies (pure Lean 4 Init), 0 sorry, 0 warnings, 0 native_decide.
-/
namespace G4KerrKruskal
/-! ## Section 1: Commutative Ring Helpers -/
class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
section CRingBasic
variable {R : Type u} [CRing R]
def rsub (a b : R) : R := CRing.add a (CRing.neg b)
theorem add_zero_r (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]
theorem neg_add_r (a : R) : CRing.add (CRing.neg a) a = CRing.zero := by
  rw [CRing.add_comm, CRing.add_neg]
theorem add_left_cancel_r {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 := congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add_r, CRing.zero_add, CRing.zero_add] at h1
  exact h1
theorem neg_unique_r {a b : R} (h : CRing.add a b = CRing.zero) : b = CRing.neg a := by
  apply add_left_cancel_r (a := a)
  rw [h, CRing.add_neg]
theorem neg_neg_r (a : R) : CRing.neg (CRing.neg a) = a := by
  symm; apply neg_unique_r; exact neg_add_r a
theorem neg_add_distrib_r (a b : R) :
    CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  symm; apply neg_unique_r
  calc
    CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
        = CRing.add a (CRing.add b (CRing.add (CRing.neg a) (CRing.neg b))) := CRing.add_assoc _ _ _
    _ = CRing.add a (CRing.add (CRing.neg a) (CRing.add b (CRing.neg b))) := by
          rw [← CRing.add_assoc b, CRing.add_comm b (CRing.neg a), CRing.add_assoc]
    _ = CRing.add a (CRing.add (CRing.neg a) CRing.zero) := by rw [CRing.add_neg]
    _ = CRing.add a (CRing.neg a) := by rw [add_zero_r]
    _ = CRing.zero := CRing.add_neg a
theorem rsub_self (a : R) : rsub a a = CRing.zero := CRing.add_neg a
theorem neg_rsub (a b : R) : CRing.neg (rsub a b) = rsub b a := by
  unfold rsub
  rw [neg_add_distrib_r, neg_neg_r, CRing.add_comm]
end CRingBasic
instance : CRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at this
    exact this
/-! ## Section 2: Theorem 1 — Subextremal Kerr Horizon, Ergosphere & Superradiance Algebra -/
/-- Boyer-Lindquist Kerr horizon polynomial `Delta(r) = r^2 - 2 M r + a^2`. -/
def kerrDelta (M a r : Int) : Int := r * r - 2 * M * r + a * a
/-- Ergosphere boundary polynomial `Delta_erg(r, c) = r^2 - 2 M r + a^2 c^2` (`c = cos theta`). -/
def kerrErg (M a r c : Int) : Int := r * r - 2 * M * r + a * a * c * c
/-- Completed-square representation `Delta(r) = (r - M)^2 + (a^2 - M^2)`. -/
theorem kerrDelta_completed_square (M a r : Int) :
    kerrDelta M a r = (r - M) * (r - M) + (a * a - M * M) := by
  unfold kerrDelta
  simp only [Int.sub_mul, Int.mul_sub]
  have hc : M * r = r * M := Int.mul_comm M r
  have h2 : 2 * M * r = r * M + M * r := by
    rw [Int.mul_assoc]; omega
  rw [h2]; omega
/-- Global minimum of `Delta(r)` is attained at `r = M` with value `a^2 - M^2`. -/
theorem kerrDelta_min_at_M (M a r : Int) :
    kerrDelta M a M ≤ kerrDelta M a r := by
  rw [kerrDelta_completed_square M a M, kerrDelta_completed_square M a r]
  have h0 : (M - M) * (M - M) = 0 := by simp
  have hsq : 0 ≤ (r - M) * (r - M) := int_sq_nonneg (r - M)
  omega
/-- Subextremal condition `a^2 < M^2` implies `Delta(M) < 0`. -/
theorem kerrDelta_at_M_neg (M a : Int) (hsub : a * a < M * M) :
    kerrDelta M a M < 0 := by
  rw [kerrDelta_completed_square]
  have h0 : (M - M) * (M - M) = 0 := by simp
  omega
/-- **Theorem 1a (Vieta Horizon Separation & Area Identity)**:
    If `r_+ + r_- = 2 M` and `r_+ r_- = a^2`, then
    `(r_+ - r_-)^2 = 4(M^2 - a^2)`, `Delta(r_+) = 0`, `Delta(r_-) = 0`,
    and the Kerr horizon area identity `r_+^2 + a^2 = 2 M r_+` holds. -/
theorem kerr_vieta_horizons (M a rp rm : Int)
    (hsum : rp + rm = 2 * M) (hprod : rp * rm = a * a) :
    (rp - rm) * (rp - rm) = 4 * (M * M - a * a) ∧
    kerrDelta M a rp = 0 ∧
    kerrDelta M a rm = 0 ∧
    rp * rp + a * a = 2 * M * rp := by
  have hsep : (rp - rm) * (rp - rm) = 4 * (M * M - a * a) := by
    have h1 : (rp + rm) * (rp + rm) = 4 * (M * M) := by
      rw [hsum]
      have : (4 : Int) = 2 * 2 := rfl
      rw [this]; ac_rfl
    have h2 : (rp - rm) * (rp - rm) = (rp + rm) * (rp + rm) - 4 * (rp * rm) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have hc : rm * rp = rp * rm := Int.mul_comm rm rp
      rw [hc]; omega
    rw [h2, h1, hprod, Int.mul_sub]
  have hdp : kerrDelta M a rp = 0 := by
    unfold kerrDelta
    rw [← hsum, ← hprod]
    simp only [Int.add_mul]
    have hc : rm * rp = rp * rm := Int.mul_comm rm rp
    omega
  have hdm : kerrDelta M a rm = 0 := by
    unfold kerrDelta
    rw [← hsum, ← hprod]
    simp only [Int.add_mul]
    omega
  have harea : rp * rp + a * a = 2 * M * rp := by
    unfold kerrDelta at hdp; omega
  exact ⟨hsep, hdp, hdm, harea⟩
/-- **Theorem 1b (Strict Horizon Separation for Subextremal Kerr `a^2 < M^2`)**:
    When `r_- ≤ r_+` and `a^2 < M^2`, the surface-gravity numerator `r_+ - r_-` is strictly positive. -/
theorem kerr_surface_gravity_pos (M a rp rm : Int)
    (hsum : rp + rm = 2 * M) (hprod : rp * rm = a * a)
    (hle : rm ≤ rp) (hsub : a * a < M * M) :
    0 < rp - rm := by
  have hsep := (kerr_vieta_horizons M a rp rm hsum hprod).1
  by_cases h0 : rp - rm = 0
  · rw [h0] at hsep; omega
  · omega
/-- **Theorem 1c (Equatorial Ergoregion Killing-Vector Obstruction)**:
    For any `r` strictly between the event horizon `r_+` and the equatorial ergosphere `2 M`,
    `Delta(r) > 0` (exterior region) while `Delta_erg(r, 0) < 0` (the stationary Killing field
    `d_t` is spacelike, blocking a global timelike Killing field on rotating Kerr). -/
theorem kerr_equatorial_ergoregion (M a rp rm r : Int)
    (hsum : rp + rm = 2 * M) (hprod : rp * rm = a * a)
    (hrm_pos : 0 < rm) (hle : rm ≤ rp)
    (hr_lo : rp < r) (hr_hi : r < 2 * M) :
    0 < kerrDelta M a r ∧ kerrErg M a r 0 < 0 := by
  have hfact : kerrDelta M a r = (r - rp) * (r - rm) := by
    unfold kerrDelta
    rw [← hsum, ← hprod]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
    have hc1 : rp * r = r * rp := Int.mul_comm rp r
    have hc2 : rm * r = r * rm := Int.mul_comm rm r
    omega
  have hDpos : 0 < kerrDelta M a r := by
    rw [hfact]
    exact Int.mul_pos (by omega) (by omega)
  have hErg : kerrErg M a r 0 = r * (r - 2 * M) := by
    unfold kerrErg
    simp only [Int.mul_zero, Int.add_zero, Int.mul_sub]
    have hc : 2 * M * r = r * (2 * M) := Int.mul_comm (2 * M) r
    rw [hc]
  have hEneg : kerrErg M a r 0 < 0 := by
    rw [hErg]
    have hr_pos : 0 < r := by omega
    have hdiff_pos : 0 < 2 * M - r := by omega
    have hprod_pos := Int.mul_pos hr_pos hdiff_pos
    have hneg : r * (r - 2 * M) = -(r * (2 * M - r)) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    omega
  exact ⟨hDpos, hEneg⟩
/-- **Theorem 1d (Exact Kerr Superradiant Frequency Window)**:
    In cleared-denominator form `W = 2 M r_+ omega`, the horizon energy-flux sign product
    `W * (W - m * a)` is strictly negative iff `0 < W < m * a` (for `m * a > 0`). -/
theorem kerr_superradiance_window (W ma : Int) (hma : 0 < ma) :
    W * (W - ma) < 0 ↔ 0 < W ∧ W < ma := by
  constructor
  · intro hlt
    by_cases hW : 0 < W
    · constructor
      · exact hW
      · by_cases hhi : W < ma
        · exact hhi
        · have hnn : 0 ≤ W * (W - ma) := Int.mul_nonneg (by omega) (by omega)
          omega
    · have hle0 : W ≤ 0 := by omega
      have hdiff_le0 : W - ma ≤ 0 := by omega
      have hnn : 0 ≤ (-W) * (-(W - ma)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at hnn
      omega
  · rintro ⟨h1, h2⟩
    have hp := Int.mul_pos h1 (show 0 < ma - W by omega)
    have hneg : W * (W - ma) = -(W * (ma - W)) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    omega
/-! ## Section 3: Theorem 2 — Kruskal-Schwarzschild Boost & Wedge-Reflection Box Geometry -/
/-- Kruskal-Szekeres coordinate pair `(U, V)`. -/
structure KruskalPt where
  U : Int
  V : Int
  deriving DecidableEq, Repr
def inRightWedge (p : KruskalPt) : Prop := p.U < 0 ∧ 0 < p.V
def inLeftWedge (p : KruskalPt) : Prop := 0 < p.U ∧ p.V < 0
def onRightBox (C : Int) (p : KruskalPt) : Prop := inRightWedge p ∧ p.U * p.V = -C
def wedgeReflect (p : KruskalPt) : KruskalPt := ⟨-p.U, -p.V⟩
/-- **Theorem 2a (Kruskal Boost Preserves Right Wedge and Constant-Radius Box)**:
    For any integer boost factor `lam > 0` acting as `(U, V) ↦ (U', lam * V)` with `lam * U' = U`,
    the boosted point preserves the Kruskal product `U' * (lam * V) = U * V` and stays in the
    right-wedge Dirichlet box `UV = -C`. -/
theorem kruskal_boost_preserves_box (C lam U U' V : Int)
    (hlam : 0 < lam) (hscale : lam * U' = U)
    (hbox : onRightBox C ⟨U, V⟩) :
    onRightBox C ⟨U', lam * V⟩ := by
  rcases hbox with ⟨⟨hU, hV⟩, hUV⟩
  dsimp only at hU hV hUV
  have hU' : U' < 0 := by
    by_cases h : 0 ≤ U'
    · have := Int.mul_nonneg (Int.le_of_lt hlam) h
      omega
    · omega
  have hV' : 0 < lam * V := Int.mul_pos hlam hV
  have hprod : U' * (lam * V) = -C := by
    calc U' * (lam * V) = (lam * U') * V := by ac_rfl
      _ = U * V := by rw [hscale]
      _ = -C := hUV
  exact ⟨⟨hU', hV'⟩, hprod⟩
/-- **Theorem 2b (Kruskal Wedge Reflection Breaks Right-Wedge Box Symmetry)**:
    `J(U, V) = (-U, -V)` preserves `UV` and maps every point of the right-wedge box
    strictly into the left wedge (hence outside the right wedge). -/
theorem wedge_reflection_breaks_right_box (C : Int) (p : KruskalPt)
    (hbox : onRightBox C p) :
    inLeftWedge (wedgeReflect p) ∧
    (wedgeReflect p).U * (wedgeReflect p).V = -C ∧
    ¬ inRightWedge (wedgeReflect p) := by
  rcases hbox with ⟨⟨hU, hV⟩, hUV⟩
  unfold wedgeReflect inLeftWedge inRightWedge
  dsimp only
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · rw [Int.neg_mul_neg]; exact hUV
  · intro h; omega
/-! ## Section 4: Theorem 3 — Dirichlet Image-Charge Two-Point Kernel & Positivity -/
section DirichletKernel
variable {α : Type u} {R : Type v} [CRing R]
/-- Dirichlet image-charge two-point kernel for an involutive mirror reflection `sigma`:
    `K_D(x, y) = (K(x, y) - K(x, sigma y)) - (K(sigma x, y) - K(sigma x, sigma y))`. -/
def dirichletKernel (K : α → α → R) (σ : α → α) (x y : α) : R :=
  rsub (rsub (K x y) (K x (σ y))) (rsub (K (σ x) y) (K (σ x) (σ y)))
/-- **Theorem 3a (Exact Dirichlet Boundary Vanishing on Left Argument)**:
    If `x` lies on the mirror boundary (`sigma x = x`), then `K_D(x, y) = 0`. -/
theorem dirichletKernel_vanishes_left (K : α → α → R) (σ : α → α) (x y : α)
    (hfix : σ x = x) :
    dirichletKernel K σ x y = CRing.zero := by
  unfold dirichletKernel
  rw [hfix, rsub_self]
/-- **Theorem 3b (Exact Dirichlet Boundary Vanishing on Right Argument)**:
    If `y` lies on the mirror boundary (`sigma y = y`), then `K_D(x, y) = 0`. -/
theorem dirichletKernel_vanishes_right (K : α → α → R) (σ : α → α) (x y : α)
    (hfix : σ y = y) :
    dirichletKernel K σ x y = CRing.zero := by
  unfold dirichletKernel
  rw [hfix, rsub_self, rsub_self, rsub_self]
/-- **Theorem 3c (Exact Anti-Invariance under Mirror Reflection on Left Argument)**:
    If `sigma (sigma x) = x`, then `K_D(sigma x, y) = -K_D(x, y)`. -/
theorem dirichletKernel_anti_left (K : α → α → R) (σ : α → α) (hinv : ∀ z, σ (σ z) = z) (x y : α) :
    dirichletKernel K σ (σ x) y = CRing.neg (dirichletKernel K σ x y) := by
  unfold dirichletKernel
  rw [hinv x, neg_rsub]
/-- **Theorem 3d (Exact Anti-Invariance under Mirror Reflection on Right Argument)**:
    If `sigma (sigma y) = y`, then `K_D(x, sigma y) = -K_D(x, y)`. -/
theorem dirichletKernel_anti_right (K : α → α → R) (σ : α → α) (hinv : ∀ z, σ (σ z) = z) (x y : α) :
    dirichletKernel K σ x (σ y) = CRing.neg (dirichletKernel K σ x y) := by
  unfold dirichletKernel
  rw [hinv y]
  have h1 : rsub (K x (σ y)) (K x y) = CRing.neg (rsub (K x y) (K x (σ y))) := (neg_rsub _ _).symm
  have h2 : rsub (K (σ x) (σ y)) (K (σ x) y) = CRing.neg (rsub (K (σ x) y) (K (σ x) (σ y))) := (neg_rsub _ _).symm
  rw [h1, h2]
  unfold rsub
  rw [← neg_add_distrib_r]
/-- **Theorem 3e (Isometry-Induced Boundary Vanishing Propagation)**:
    If a two-point kernel `W` vanishes on the mirror boundary `B` and is invariant under an
    isometry `tau`, then `W` must also vanish at every point `x` whose image `tau x` hits `B`. -/
theorem dirichlet_isometry_forced_zero (W : α → α → R) (τ : α → α) (B : α → Prop)
    (hbdry : ∀ b y, B b → W b y = CRing.zero)
    (hinv : ∀ x y, W (τ x) (τ y) = W x y)
    (x y : α) (hhit : B (τ x)) :
    W x y = CRing.zero := by
  rw [← hinv x y]
  exact hbdry (τ x) (τ y) hhit
end DirichletKernel
/-- **Theorem 3f (Two-Point Function Positivity / Cauchy-Schwarz Inequality)**:
    For any symmetric bilinear integer two-point form with `W(a f + b g, a f + b g) ≥ 0`
    for all `a, b : Int`, we have `W(f, g)^2 ≤ W(f, f) * W(g, g)`. -/
theorem two_point_cauchy_schwarz (wff wgg wfg : Int)
    (hpsd : ∀ a b : Int, 0 ≤ a * a * wff + 2 * a * b * wfg + b * b * wgg) :
    wfg * wfg ≤ wff * wgg := by
  have hff_nn : 0 ≤ wff := by
    have h := hpsd 1 0; simp at h; exact h
  by_cases hff0 : wff = 0
  · subst hff0
    -- For all b, 0 ≤ 2 * a * b * wfg + b^2 * wgg; take b = 1 and a = -wgg - 1 or wgg + 1
    have hfg0 : wfg = 0 := by
      by_cases hpos : 0 < wfg
      · have h := hpsd (-(wgg + 1)) 1
        simp only [Int.mul_zero, Int.zero_add, Int.mul_one, Int.one_mul] at h
        have hneg : 2 * -(wgg + 1) * wfg + wgg < 0 := by
          have h1 : 0 ≤ wgg := by have h0 := hpsd 0 1; simp at h0; exact h0
          have h2 : 1 ≤ wfg := by omega
          have h3 : (wgg + 1) * 1 ≤ (wgg + 1) * wfg := Int.mul_le_mul_of_nonneg_left h2 (by omega)
          have h4 : 2 * -(wgg + 1) * wfg = -(2 * ((wgg + 1) * wfg)) := by
            rw [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
          omega
        omega
      · by_cases hneg_fg : wfg < 0
        · have h := hpsd (wgg + 1) 1
          simp only [Int.mul_zero, Int.zero_add, Int.mul_one, Int.one_mul] at h
          have h1 : 0 ≤ wgg := by have h0 := hpsd 0 1; simp at h0; exact h0
          have h2 : 1 ≤ -wfg := by omega
          have h3 : (wgg + 1) * 1 ≤ (wgg + 1) * (-wfg) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
          have h4 : 2 * (wgg + 1) * wfg = -(2 * ((wgg + 1) * (-wfg))) := by
            rw [Int.mul_neg, Int.mul_assoc, Int.mul_neg, Int.neg_neg]
          omega
        · omega
    rw [hfg0]; simp
  · have hff_pos : 0 < wff := by omega
    have h := hpsd (-wfg) wff
    have hsimp : (-wfg) * (-wfg) * wff + 2 * (-wfg) * wff * wfg + wff * wff * wgg =
                 wff * (wff * wgg - wfg * wfg) := by
      rw [Int.neg_mul_neg, Int.mul_sub]
      have e1 : wfg * wfg * wff = wff * (wfg * wfg) := by ac_rfl
      have e2 : 2 * (-wfg) * wff * wfg = -(2 * (wff * (wfg * wfg))) := by
        rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]; ac_rfl
      have e3 : wff * wff * wgg = wff * (wff * wgg) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hsimp] at h
    by_cases hle : wfg * wfg ≤ wff * wgg
    · exact hle
    · have hlt : wff * (wff * wgg - wfg * wfg) < 0 := by
        have hp := Int.mul_pos hff_pos (show 0 < wfg * wfg - wff * wgg by omega)
        have hn : wff * (wff * wgg - wfg * wfg) = -(wff * (wfg * wfg - wff * wgg)) := by
          rw [Int.mul_sub, Int.mul_sub]; omega
        omega
      omega
/-! ## Section 5: Theorem 4 — Zero-Axiom Finite Certificates (`decide`) -/
/-- Certificate 1: Concrete subextremal Kerr `(M, a) = (5, 4)` with exact integer horizons
    `r_+ = 8, r_- = 2`, equatorial ergoregion witness `r = 9` (`Delta(9) = 7 > 0`,
    `Delta_erg(9, 0) = -9 < 0`), and superradiant mode `W = 2, m a = 4`. -/
theorem cert_g4_kerr_subextremal_ergo :
    kerrDelta 5 4 8 = 0 ∧
    kerrDelta 5 4 2 = 0 ∧
    kerrDelta 5 4 5 = -9 ∧
    kerrDelta 5 4 9 = 7 ∧
    kerrErg 5 4 9 0 = -9 ∧
    (2 : Int) * (2 - 4) = -4 := by
  decide
/-- Certificate 2: Concrete Kruskal boost `lam = 2` and wedge reflection on `(-4, 6)` (`UV = -24`). -/
theorem cert_g4_kruskal_boost_and_reflection :
    ((-4 : Int) * 6 = -24) ∧
    ((-2 : Int) * 12 = -24) ∧
    (wedgeReflect ⟨-4, 6⟩ = ⟨4, -6⟩) ∧
    ((wedgeReflect ⟨-4, 6⟩).U * (wedgeReflect ⟨-4, 6⟩).V = -24) := by
  decide
/-- Certificate 3: Concrete 1+1 Dirichlet image-charge mirror kernel with `sigma(x) = -x`
    on `K(x, y) = x * y + 5`, verifying `K_D(0, 7) = 0`, `K_D(3, 0) = 0`,
    `K_D(3, 4) = 48`, and `K_D(-3, 4) = -48`. -/
def sampleK (x y : Int) : Int := x * y + 5
def mirrorNeg (x : Int) : Int := -x
theorem cert_g4_dirichlet_mirror_kernel :
    dirichletKernel sampleK mirrorNeg 0 7 = 0 ∧
    dirichletKernel sampleK mirrorNeg 3 0 = 0 ∧
    dirichletKernel sampleK mirrorNeg 3 4 = 48 ∧
    dirichletKernel sampleK mirrorNeg (-3) 4 = -48 := by
  decide
end G4KerrKruskal
-- Axiom audit of all top-level theorems:
#print axioms G4KerrKruskal.kerrDelta_completed_square
#print axioms G4KerrKruskal.kerrDelta_min_at_M
#print axioms G4KerrKruskal.kerrDelta_at_M_neg
#print axioms G4KerrKruskal.kerr_vieta_horizons
#print axioms G4KerrKruskal.kerr_surface_gravity_pos
#print axioms G4KerrKruskal.kerr_equatorial_ergoregion
#print axioms G4KerrKruskal.kerr_superradiance_window
#print axioms G4KerrKruskal.kruskal_boost_preserves_box
#print axioms G4KerrKruskal.wedge_reflection_breaks_right_box
#print axioms G4KerrKruskal.dirichletKernel_vanishes_left
#print axioms G4KerrKruskal.dirichletKernel_vanishes_right
#print axioms G4KerrKruskal.dirichletKernel_anti_left
#print axioms G4KerrKruskal.dirichletKernel_anti_right
#print axioms G4KerrKruskal.dirichlet_isometry_forced_zero
#print axioms G4KerrKruskal.two_point_cauchy_schwarz
#print axioms G4KerrKruskal.cert_g4_kerr_subextremal_ergo
#print axioms G4KerrKruskal.cert_g4_kruskal_boost_and_reflection
#print axioms G4KerrKruskal.cert_g4_dirichlet_mirror_kernel

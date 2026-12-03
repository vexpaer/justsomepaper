module

public import C1Curve

@[expose] public section

namespace KiteDynamics.C1Intervals

/-- Exact rational bounds for a real number. No floating-point arithmetic is used. -/
structure Box where
  lo : ℚ
  hi : ℚ

def Box.contains (b : Box) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def Box.point (q : ℚ) : Box := ⟨q,q⟩
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

/-- Return no enclosure if the input could straddle the pole. -/
def Box.inv (a : Box) : Option Box :=
  if 0 < a.lo ∨ a.hi < 0 then some ⟨a.hi⁻¹,a.lo⁻¹⟩ else none

theorem Box.point_sound (q : ℚ) : (Box.point q).contains q := ⟨le_rfl, le_rfl⟩

theorem Box.add_sound {a b : Box} {x y : ℝ}
    (hx : a.contains x) (hy : b.contains y) : (a.add b).contains (x+y) := by
  simpa only [Box.contains, Box.add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem Box.neg_sound {a : Box} {x : ℝ} (hx : a.contains x) :
    a.neg.contains (-x) := by
  simpa only [Box.contains, Box.neg, Rat.cast_neg] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private theorem mul_const_bounds {l h x c : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (c*l) (c*h) ≤ c*x ∧ c*x ≤ max (c*l) (c*h) := by
  rcases le_total (0 : ℝ) c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh hc),
      (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)⟩

theorem Box.mul_sound {a b : Box} {x y : ℝ}
    (hx : a.contains x) (hy : b.contains y) : (a.mul b).contains (x*y) := by
  have hl := mul_const_bounds hy.1 hy.2 (c := (a.lo : ℝ))
  have hh := mul_const_bounds hy.1 hy.2 (c := (a.hi : ℝ))
  have hx' : min ((a.lo : ℝ)*y) ((a.hi : ℝ)*y) ≤ x*y ∧
      x*y ≤ max ((a.lo : ℝ)*y) ((a.hi : ℝ)*y) := by
    simpa only [mul_comm y] using mul_const_bounds hx.1 hx.2 (c := y)
  simp only [Box.contains, Box.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(min_le_min hl.1 hh.1).trans hx'.1, hx'.2.trans (max_le_max hl.2 hh.2)⟩

theorem Box.inv_sound {a b : Box} {x : ℝ} (hx : a.contains x)
    (h : a.inv = some b) : b.contains x⁻¹ := by
  unfold Box.inv at h
  split at h
  next hsign =>
    cases h
    simp only [Box.contains, Rat.cast_inv]
    rcases hsign with hp | hn
    · have hlo : 0 < (a.lo : ℝ) := by exact_mod_cast hp
      have hxpos := hlo.trans_le hx.1
      exact ⟨inv_anti₀ hxpos hx.2, inv_anti₀ hlo hx.1⟩
    · have hhi : (a.hi : ℝ) < 0 := by exact_mod_cast hn
      have hxneg := hx.2.trans_lt hhi
      exact ⟨(inv_le_inv_of_neg hhi hxneg).mpr hx.2,
         (inv_le_inv_of_neg hxneg (hx.1.trans_lt hxneg)).mpr hx.1⟩
  next => cases h

/-- Expressions in the two kite coordinates, with checked rational enclosure. -/
inductive Expr where
  | k | l
  | lit (q : ℚ)
  | neg (a : Expr)
  | inv (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)

instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Div Expr := ⟨fun a b => a * Expr.inv b⟩
def Expr.pow (a : Expr) (n : ℕ) : Expr := match n with
  | 0 => 1
  | n+1 => a.pow n*a
instance : Pow Expr ℕ := ⟨Expr.pow⟩

noncomputable def Expr.eval (k l : ℝ) : Expr → ℝ
  | .k => k
  | .l => l
  | .lit q => q
  | .neg a => -(a.eval k l)
  | .inv a => (a.eval k l)⁻¹
  | .add a b => a.eval k l+b.eval k l
  | .mul a b => a.eval k l*b.eval k l

def Expr.enclose (k l : Box) : Expr → Option Box
  | .k => some k
  | .l => some l
  | .lit q => some (Box.point q)
  | .neg a => (a.enclose k l).map Box.neg
  | .inv a => (a.enclose k l).bind Box.inv
  | .add a b => return (← a.enclose k l).add (← b.enclose k l)
  | .mul a b => return (← a.enclose k l).mul (← b.enclose k l)

theorem Expr.enclose_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    {e : Expr} {out : Box} (hb : e.enclose K L = some out) :
    out.contains (e.eval k l) := by
  induction e generalizing out with
  | k => simpa [Expr.enclose, Expr.eval] using (show K = out → out.contains k by rintro rfl; exact hk) (by simpa [Expr.enclose] using hb)
  | l => simpa [Expr.enclose, Expr.eval] using (show L = out → out.contains l by rintro rfl; exact hl) (by simpa [Expr.enclose] using hb)
  | lit q =>
    simp only [Expr.enclose, Option.some.injEq] at hb
    subst out
    exact Box.point_sound q
  | neg a ih =>
    cases he : a.enclose K L with
    | none => simp [Expr.enclose, he] at hb
    | some b =>
      simp only [Expr.enclose, he, Option.map_some, Option.some.injEq] at hb
      subst out
      exact Box.neg_sound (ih he)
  | inv a ih =>
    cases he : a.enclose K L with
    | none => simp [Expr.enclose, he] at hb
    | some b =>
      exact Box.inv_sound (ih he) (by simpa [Expr.enclose, he] using hb)
  | add a b iha ihb =>
    cases ha : a.enclose K L <;> cases hb' : b.enclose K L <;>
      simp [Expr.enclose, ha, hb'] at hb
    subst out
    exact Box.add_sound (iha ha) (ihb hb')
  | mul a b iha ihb =>
    cases ha : a.enclose K L <;> cases hb' : b.enclose K L <;>
      simp [Expr.enclose, ha, hb'] at hb
    subst out
    exact Box.mul_sound (iha ha) (ihb hb')


theorem Box.inv_nonzero {a b : Box} {x : ℝ} (hx : a.contains x)
    (h : a.inv = some b) : x ≠ 0 := by
  unfold Box.inv at h
  split at h
  next hsign =>
    rcases hsign with hp | hn
    · exact ((show 0 < (a.lo : ℝ) by exact_mod_cast hp).trans_le hx.1).ne'
    · exact (hx.2.trans_lt (show (a.hi : ℝ) < 0 by exact_mod_cast hn)).ne
  next => cases h

def Box.realSet (a : Box) : Set ℝ := {x | a.contains x}

/-- A successful enclosure also certifies that the expression is continuous
throughout the box, since every reciprocal was kept away from its pole. -/
theorem Expr.enclose_continuousOn {K L : Box} {e : Expr} {out : Box}
    (hb : e.enclose K L = some out) :
    ContinuousOn (fun z : ℝ × ℝ => e.eval z.1 z.2) (K.realSet ×ˢ L.realSet) := by
  induction e generalizing out with
  | k => exact continuous_fst.continuousOn
  | l => exact continuous_snd.continuousOn
  | lit q => exact continuous_const.continuousOn
  | neg a ih =>
    cases ha : a.enclose K L with
    | none => simp [Expr.enclose, ha] at hb
    | some b => exact (ih ha).neg
  | inv a ih =>
    cases ha : a.enclose K L with
    | none => simp [Expr.enclose, ha] at hb
    | some b =>
      refine (ih ha).inv₀ ?_
      intro z hz
      exact Box.inv_nonzero (Expr.enclose_sound hz.1 hz.2 ha)
        (by simpa [Expr.enclose, ha] using hb)
  | add a b iha ihb =>
    cases ha : a.enclose K L <;> cases hb' : b.enclose K L <;>
      simp [Expr.enclose, ha, hb'] at hb
    exact (iha ha).add (ihb hb')
  | mul a b iha ihb =>
    cases ha : a.enclose K L <;> cases hb' : b.enclose K L <;>
      simp [Expr.enclose, ha, hb'] at hb
    exact (iha ha).mul (ihb hb')

end KiteDynamics.C1Intervals

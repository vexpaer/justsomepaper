module

public import C1Intervals
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace KiteDynamics.C1Intervals

open scoped BigOperators

/-- Decimal denominator used by the existing certificate, with every
rounding performed in exact integer/rational arithmetic. -/
def c1DecimalScale : ℚ := 10^42

def Box.roundOut (a : Box) : Box :=
  ⟨(⌊a.lo*c1DecimalScale⌋ : ℚ)/c1DecimalScale,
   (⌈a.hi*c1DecimalScale⌉ : ℚ)/c1DecimalScale⟩

theorem Box.roundOut_sound {a : Box} {x : ℝ} (h : a.contains x) :
    a.roundOut.contains x := by
  have hpos : 0 < c1DecimalScale := by norm_num [c1DecimalScale]
  have hlo : a.roundOut.lo ≤ a.lo := (div_le_iff₀ hpos).2 (Int.floor_le _)
  have hhi : a.hi ≤ a.roundOut.hi := (le_div_iff₀ hpos).2 (Int.le_ceil _)
  exact ⟨(show (a.roundOut.lo : ℝ) ≤ a.lo by exact_mod_cast hlo).trans h.1,
    h.2.trans (show (a.hi : ℝ) ≤ a.roundOut.hi by exact_mod_cast hhi)⟩

def Box.radd (a b : Box) : Box := (a.add b).roundOut
def Box.rmul (a b : Box) : Box := (a.mul b).roundOut
def Box.rneg (a : Box) : Box := a.neg.roundOut
def Box.rinv (a : Box) : Option Box := a.inv.map Box.roundOut

theorem Box.radd_sound {a b : Box} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.radd b).contains (x+y) :=
  Box.roundOut_sound (Box.add_sound hx hy)

theorem Box.rmul_sound {a b : Box} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.rmul b).contains (x*y) :=
  Box.roundOut_sound (Box.mul_sound hx hy)

theorem Box.rneg_sound {a : Box} {x : ℝ} (hx : a.contains x) : a.rneg.contains (-x) :=
  Box.roundOut_sound (Box.neg_sound hx)

theorem Box.rinv_sound {a b : Box} {x : ℝ} (hx : a.contains x) (h : a.rinv = some b) :
    b.contains x⁻¹ := by
  cases hi : a.inv with
  | none => simp [Box.rinv,hi] at h
  | some t =>
    simp only [Box.rinv,hi,Option.map_some,Option.some.injEq] at h
    subst b
    exact Box.roundOut_sound (Box.inv_sound hx hi)

/-- Store only grid endpoints at every successful node. Reciprocal still
fails if the interval may meet zero. -/
def Expr.encloseRounded (k l : Box) : Expr → Option Box
  | .k => some k.roundOut
  | .l => some l.roundOut
  | .lit q => some (Box.point q).roundOut
  | .neg a => (a.encloseRounded k l).map Box.rneg
  | .inv a => (a.encloseRounded k l).bind Box.rinv
  | .add a b => return (← a.encloseRounded k l).radd (← b.encloseRounded k l)
  | .mul a b => return (← a.encloseRounded k l).rmul (← b.encloseRounded k l)

/-- Fixed-grid evaluation is a sound enclosure of the exact real expression. -/
theorem Expr.encloseRounded_sound {K L : Box} {k l : ℝ} (hk : K.contains k)
    (hl : L.contains l) {e : Expr} {out : Box} (hb : e.encloseRounded K L = some out) :
    out.contains (e.eval k l) := by
  induction e generalizing out with
  | k =>
    simp only [Expr.encloseRounded,Option.some.injEq] at hb
    subst out
    exact Box.roundOut_sound hk
  | l =>
    simp only [Expr.encloseRounded,Option.some.injEq] at hb
    subst out
    exact Box.roundOut_sound hl
  | lit q =>
    simp only [Expr.encloseRounded,Option.some.injEq] at hb
    subst out
    exact Box.roundOut_sound (Box.point_sound q)
  | neg a ih =>
    cases ha : a.encloseRounded K L with
    | none => simp [Expr.encloseRounded,ha] at hb
    | some b =>
      simp only [Expr.encloseRounded,ha,Option.map_some,Option.some.injEq] at hb
      subst out
      exact Box.rneg_sound (ih ha)
  | inv a ih =>
    cases ha : a.encloseRounded K L with
    | none => simp [Expr.encloseRounded,ha] at hb
    | some b =>
      exact Box.rinv_sound (ih ha) (by simpa [Expr.encloseRounded,ha] using hb)
  | add a b iha ihb =>
    cases ha : a.encloseRounded K L <;> cases hc : b.encloseRounded K L <;>
      simp [Expr.encloseRounded,ha,hc] at hb
    subst out
    exact Box.radd_sound (iha ha) (ihb hc)
  | mul a b iha ihb =>
    cases ha : a.encloseRounded K L <;> cases hc : b.encloseRounded K L <;>
      simp [Expr.encloseRounded,ha,hc] at hb
    subst out
    exact Box.rmul_sound (iha ha) (ihb hc)

def certRoundedPos (e : Expr) (K L : Box) : Bool :=
  match e.encloseRounded K L with
  | none => false
  | some b => decide (0 < b.lo)

theorem certRoundedPos_sound {K L : Box} {k l : ℝ} {e : Expr} (hk : K.contains k)
    (hl : L.contains l) (hc : certRoundedPos e K L = true) : 0 < e.eval k l := by
  cases hb : e.encloseRounded K L with
  | none => simp [certRoundedPos,hb] at hc
  | some b =>
    have hpos : 0 < b.lo := by simpa [certRoundedPos,hb] using hc
    exact (show 0 < (b.lo : ℝ) by exact_mod_cast hpos).trans_le
      (Expr.encloseRounded_sound hk hl hb).1

end KiteDynamics.C1Intervals

module

public import C1ReciprocalMatrix

/-! Exact rational certificates for the regularized trace and discriminant.
Rounding is outward at every intermediate step; the checker never assumes
an approximate expression is exact. -/

@[expose] public section

namespace KiteDynamics
open C1Intervals Set

namespace C1ReciprocalCert

def den : ℚ := 10^18
private theorem den_pos : 0 < den := by norm_num [den]

def down (q : ℚ) : ℚ := (⌊q*den⌋ : ℤ)/den

private theorem down_le (q : ℚ) : down q ≤ q := by
  apply (div_le_iff₀ den_pos).2
  exact Int.floor_le (q*den)

def outward (a : Box) : Box := ⟨down a.lo,-down (-a.hi)⟩

private theorem outward_sound {a : Box} {x : ℝ} (h : a.contains x) :
    (outward a).contains x := by
  have lo : ((down a.lo : ℚ) : ℝ) ≤ a.lo := by exact_mod_cast down_le a.lo
  have hi : (a.hi : ℝ) ≤ ((-down (-a.hi) : ℚ) : ℝ) := by
    have hq : a.hi ≤ -down (-a.hi) := by simpa using (neg_le_neg (down_le (-a.hi)))
    exact_mod_cast hq
  exact ⟨lo.trans h.1,h.2.trans hi⟩

def encl (T L : Box) : Expr → Option Box
  | .k => some T
  | .l => some L
  | .lit q => some (Box.point q)
  | .neg a => (encl T L a).map Box.neg
  | .inv a => return outward (← (← encl T L a).inv)
  | .add a b => return outward ((← encl T L a).add (← encl T L b))
  | .mul a b => return outward ((← encl T L a).mul (← encl T L b))

private theorem encl_sound {T L : Box} {t l : ℝ} (ht : T.contains t) (hl : L.contains l)
    {e : Expr} {out : Box} (h : encl T L e = some out) :
    out.contains (e.eval t l) := by
  induction e generalizing out with
  | k =>
    simp only [encl, Option.some.injEq] at h
    subst out
    exact ht
  | l =>
    simp only [encl, Option.some.injEq] at h
    subst out
    exact hl
  | lit q =>
    simp only [encl, Option.some.injEq] at h
    subst out
    exact Box.point_sound q
  | neg a ih =>
    cases hA : encl T L a <;> simp [encl,hA] at h
    subst out
    exact Box.neg_sound (ih hA)
  | inv a ih =>
    cases hA : encl T L a with
    | none => simp [encl,hA] at h
    | some A =>
      cases hB : A.inv <;> simp [encl,hA,hB] at h
      subst out
      exact outward_sound (Box.inv_sound (ih hA) hB)
  | add a b ia ib =>
    cases hA : encl T L a <;> cases hB : encl T L b <;> simp [encl,hA,hB] at h
    subst out
    exact outward_sound (Box.add_sound (ia hA) (ib hB))
  | mul a b ia ib =>
    cases hA : encl T L a <;> cases hB : encl T L b <;> simp [encl,hA,hB] at h
    subst out
    exact outward_sound (Box.mul_sound (ia hA) (ib hB))

def negTest (e : Expr) (T L : Box) : Bool :=
  match encl T L e with
  | none => false
  | some out => decide (out.hi < 0)

private theorem negTest_sound {e : Expr} {T L : Box} {t l : ℝ}
    (ht : T.contains t) (hl : L.contains l) (h : negTest e T L = true) :
    e.eval t l < 0 := by
  cases he : encl T L e with
  | none => simp [negTest,he] at h
  | some out =>
    have hq : out.hi < 0 := by simpa [negTest,he] using h
    exact (encl_sound ht hl he).2.trans_lt (by exact_mod_cast hq)

def curveE : Expr :=
  let t := Expr.k
  let y := Expr.l
  (y^2-3)*(y+y^2*t)+(5*y^3+y)*t^2+(3*y^4-3*y^2-2)*t^3

def reg : C1MixedBlocks Expr := c1RegularBlocks Expr.k Expr.l

private theorem eval_div (t l : ℝ) (a b : Expr) :
    (a/b).eval t l = a.eval t l / b.eval t l := by
  change a.eval t l*(b.eval t l)⁻¹ = _
  rw [div_eq_mul_inv]

attribute [local simp] Expr.eval_add Expr.eval_sub Expr.eval_mul Expr.eval_ofNat Expr.eval_pow eval_div

private theorem eval_neg (t l : ℝ) (a : Expr) : (-a).eval t l = -(a.eval t l) := rfl
attribute [local simp] eval_neg

private theorem curveE_eval (t l : ℝ) : curveE.eval t l = reciprocalCurve t l := by
  simp [curveE,reciprocalCurve,Expr.eval]

private theorem reg_trace_eval (t l : ℝ) :
    reg.traceCoeff.eval t l = (c1RegularBlocks t l).traceCoeff := by
  simp [reg, C1MixedBlocks.traceCoeff, c1RegularBlocks, regularFromScalars, Expr.eval]

private theorem reg_delta_eval (t l : ℝ) :
    reg.discriminant.eval t l = (c1RegularBlocks t l).discriminant := by
  simp [reg, C1MixedBlocks.discriminant, c1RegularBlocks, regularFromScalars, Expr.eval]

/-- Two certified endpoint bounds enclose the entire monotone root chart. -/
theorem root_bracket_sound {a b : ℚ} {L : Box}
    (ha : (a : ℝ) ∈ Icc (0 : ℝ) (527/1000)) (hb : (b : ℝ) ∈ Icc (0 : ℝ) (527/1000))
    {t l : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hr : (123/100 : ℚ) ≤ L.lo) (hr2 : L.lo ≤ L.hi)
    (hn : certNeg curveE (Box.point b) (Box.point L.lo) = true)
    (hp : certPos curveE (Box.point a) (Box.point L.hi) = true) : L.contains l := by
  have hLcast : ((123/100 : ℚ) : ℝ) ≤ L.lo := by exact_mod_cast hr
  have hL : (123/100 : ℝ) ≤ L.lo := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hLcast
  have hH : (123/100 : ℝ) ≤ L.hi := hL.trans (by exact_mod_cast hr2)
  have hp' := certPos_sound (Box.point_sound a) (Box.point_sound L.hi) hp
  have hn' := certNeg_sound (Box.point_sound b) (Box.point_sound L.lo) hn
  rw [curveE_eval] at hp' hn'
  obtain ⟨x,⟨hx,hxa⟩,_⟩ := reciprocalCurve_existsUnique ha.1 ha.2
  obtain ⟨y,⟨hy,hyb⟩,_⟩ := reciprocalCurve_existsUnique hb.1 hb.2
  have hxh : x ≤ L.hi := by
    by_contra! hh
    have hd := reciprocalCurve_strictMono_l ha.1 hH hx.1 hh
    linarith
  have hyl : (L.lo : ℝ) ≤ y := by
    by_contra! hh
    have hd := reciprocalCurve_strictMono_l hb.1 hy.1 hL hh
    linarith
  have htx : l ≤ x := by
    rcases lt_or_eq_of_le ht.1 with hh | hh
    · exact (reciprocalCurve_root_strictAnti ha.1 hh hx.1 hl hxa hroot).le
    · subst t
      exact ((reciprocalCurve_strictMono_l ha.1).injOn hl hx.1 (hroot.trans hxa.symm)).le
  have hty : y ≤ l := by
    rcases lt_or_eq_of_le ht.2 with hh | hh
    · exact (reciprocalCurve_root_strictAnti (ha.1.trans ht.1) hh hl hy.1 hroot hyb).le
    · subst t
      exact ((reciprocalCurve_strictMono_l hb.1).injOn hy.1 hl (hyb.trans hroot.symm)).le
  exact ⟨hyl.trans hty,htx.trans hxh⟩

private theorem reg_det_eval (t l : ℝ) :
    reg.detCoeff.eval t l = (c1RegularBlocks t l).detCoeff := by
  simp [reg, C1MixedBlocks.detCoeff, c1RegularBlocks, regularFromScalars, Expr.eval]

/-- Refine a root-chart bracket with a certified negative constant coefficient. -/
theorem neg_det_at_bracket {a b : ℚ} {L : Box}
    (ha : (a : ℝ) ∈ Icc (0 : ℝ) (527/1000)) (hb : (b : ℝ) ∈ Icc (0 : ℝ) (527/1000))
    {t l : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hr : (123/100 : ℚ) ≤ L.lo) (hr2 : L.lo ≤ L.hi)
    (hn : certNeg curveE (Box.point b) (Box.point L.lo) = true)
    (hp : certPos curveE (Box.point a) (Box.point L.hi) = true)
    (hd : negTest reg.detCoeff ⟨a,b⟩ L = true) :
    (c1RegularBlocks t l).detCoeff < 0 :=
  reg_det_eval t l ▸ negTest_sound (show (Box.mk a b).contains t from ht) (root_bracket_sound ha hb ht hl hroot hr hr2 hn hp) hd

/-- A positive-determinant, positive-discriminant chart bracket with
negative trace coefficient has four distinct real roots. -/
theorem four_real_signs_at_bracket {a b : ℚ} {L : Box}
    (ha : (a : ℝ) ∈ Icc (0 : ℝ) (527/1000)) (hb : (b : ℝ) ∈ Icc (0 : ℝ) (527/1000))
    {t l : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hr : (123/100 : ℚ) ≤ L.lo) (hr2 : L.lo ≤ L.hi)
    (hn : certNeg curveE (Box.point b) (Box.point L.lo) = true)
    (hp : certPos curveE (Box.point a) (Box.point L.hi) = true)
    (htr : negTest reg.traceCoeff ⟨a,b⟩ L = true)
    (hd : negTest (-reg.detCoeff) ⟨a,b⟩ L = true)
    (hδ : negTest (-reg.discriminant) ⟨a,b⟩ L = true) :
    (c1RegularBlocks t l).traceCoeff < 0 ∧ 0 < (c1RegularBlocks t l).detCoeff ∧
      0 < (c1RegularBlocks t l).discriminant := by
  have ht' : (Box.mk a b).contains t := ht
  have hl' := root_bracket_sound ha hb ht hl hroot hr hr2 hn hp
  refine ⟨reg_trace_eval t l ▸ negTest_sound ht' hl' htr,?_,?_⟩
  · have hs := negTest_sound ht' hl' hd
    rw [eval_neg,reg_det_eval] at hs
    exact neg_lt_zero.mp hs
  · have hs := negTest_sound ht' hl' hδ
    rw [eval_neg,reg_delta_eval] at hs
    exact neg_lt_zero.mp hs

/-- An interval for time and an interval for the decreasing ordinate. The
ordinate is bracketed by rational polynomial signs at the two time endpoints. -/
def checkLeaf (T L : Box) : Bool :=
  decide ((123/100 : ℚ) ≤ L.lo ∧ L.lo ≤ L.hi) &&
    (certNeg curveE (Box.point T.hi) (Box.point L.lo) &&
    (certPos curveE (Box.point T.lo) (Box.point L.hi) &&
    (negTest reg.traceCoeff T L || negTest reg.discriminant T L)))

inductive Cover : ℚ → ℚ → Prop where
  | leaf {a b : ℚ} (L : Box) (h : checkLeaf ⟨a,b⟩ L = true) : Cover a b
  | join {a b c : ℚ} (hab : a ≤ b) (hbc : b ≤ c)
      (left : Cover a b) (right : Cover b c) : Cover a c

theorem Cover.sound {a b : ℚ} (c : Cover a b)
    (ha : (a : ℝ) ∈ Icc (0 : ℝ) (527/1000)) (hb : (b : ℝ) ∈ Icc (0 : ℝ) (527/1000))
    {t l : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) :
    (c1RegularBlocks t l).traceCoeff < 0 ∨ (c1RegularBlocks t l).discriminant < 0 := by
  induction c with
  | @leaf a b L h =>
    obtain ⟨⟨hr,hr2⟩,hn,hp,hs⟩ := by simpa only [checkLeaf,Bool.and_eq_true,
      decide_eq_true_eq,Bool.or_eq_true] using h
    have hbox := root_bracket_sound ha hb ht hl hroot hr hr2 hn hp
    have htbox : (Box.mk a b).contains t := ht
    exact hs.imp (fun h => reg_trace_eval t l ▸ negTest_sound htbox hbox h)
      (fun h => reg_delta_eval t l ▸ negTest_sound htbox hbox h)
  | @join a m b ham hmb _ _ ihL ihR =>
    have h₁ : (a : ℝ) ≤ m := by exact_mod_cast ham
    have h₂ : (m : ℝ) ≤ b := by exact_mod_cast hmb
    have hm : (m : ℝ) ∈ Icc (0 : ℝ) (527/1000) :=
      ⟨ha.1.trans h₁,h₂.trans hb.2⟩
    rcases le_total t (m : ℝ) with h | h
    · exact ihL ha hm ⟨ht.1,h⟩
    · exact ihR hm hb ⟨h,ht.2⟩

end C1ReciprocalCert
end KiteDynamics

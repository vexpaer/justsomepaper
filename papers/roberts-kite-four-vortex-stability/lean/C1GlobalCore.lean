module

public import C1Secant

@[expose] public section

namespace KiteDynamics
open C1Intervals Set

def c1TraceExpr : Expr :=
  let A := c1LinearizationExpr .k .l
  0 - (A 0 2*A 2 0+A 0 3*A 3 0) - (A 1 2*A 2 1+A 1 3*A 3 1)

def c1DetExpr : Expr :=
  let A := c1LinearizationExpr .k .l
  let B (i j : Fin 4) := A i 2*A 2 j+A i 3*A 3 j
  B 0 0*B 1 1-B 0 1*B 1 0

def c1RatioExpr : Expr := 25*c1DetExpr - 4*c1TraceExpr^2

noncomputable def c1ReducedTrace (k l : ℝ) : ℝ := c1TraceExpr.eval k l
noncomputable def c1ReducedDet (k l : ℝ) : ℝ := c1DetExpr.eval k l

/-- Check bracketing, strict spectral bounds, and the signs of the two
secants on one closed subinterval. The interval code is exact. -/
def c1CheckLeaf (K L : Box) : Bool :=
  decide ((3/2 : ℚ) ≤ K.lo ∧ K.lo ≤ K.hi ∧ K.hi ≤ 2) &&
  (certPos c1CurveExpr (Box.point K.lo) (Box.point L.lo) &&
  (certNeg c1CurveExpr (Box.point K.hi) (Box.point L.hi) &&
  (certPos c1TraceExpr K L &&
  (certPos c1DetExpr K L &&
  (certPos c1RatioExpr K L &&
  (c1SecantNegative c1DiscriminantExpr K L &&
   c1SecantNegative (c1CirculationExpr .k .l) K L))))))

/-- A proof-carrying adjacent cover. Each leaf is checked by the kernel;
the interior overlap points are explicit and no gaps are assumed away. -/
inductive C1Cover : ℚ → ℚ → Prop where
  | leaf {a b : ℚ} (K : Box) (h : c1CheckLeaf K ⟨a,b⟩ = true) : C1Cover a b
  | join {a b c : ℚ} (hab : a ≤ b) (hbc : b ≤ c)
      (left : C1Cover a b) (right : C1Cover b c) : C1Cover a c

def C1BoundsOn (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ l ∈ s, 0 < c1ReducedTrace (g l) l ∧ 0 < c1ReducedDet (g l) l ∧
      0 < 25*c1ReducedDet (g l) l - 4*c1ReducedTrace (g l) l ^ 2) ∧
  StrictAntiOn (fun l => c1ReducedDiscriminant (g l) l) s ∧
  StrictAntiOn (fun l => (c1CirculationExpr .k .l).eval (g l) l) s

private theorem strictAntiOn_join {f : ℝ → ℝ} {a b c : ℝ}
    (h₁ : StrictAntiOn f (Icc a b)) (h₂ : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h₁ ⟨hx.1,hxy.le.trans hyb⟩ ⟨hy.1,hyb⟩ hxy
  rcases le_or_gt b x with hbx | hbx
  · exact h₂ ⟨hbx,hx.2⟩ ⟨hbx.trans hxy.le,hy.2⟩ hxy
  exact (h₂ ⟨le_rfl,hyb.le.trans hy.2⟩ ⟨hyb.le,hy.2⟩ hyb).trans
    (h₁ ⟨hx.1,hbx.le⟩ ⟨hx.1.trans hbx.le,le_rfl⟩ hbx)

private theorem c1_check_leaf_sound {K : Box} {a b : ℚ} {g : ℝ → ℝ}
    (ha : (a : ℝ) ∈ c1L) (hb : (b : ℝ) ∈ c1L)
    (hg : ∀ l ∈ c1L, g l ∈ c1K ∧ kiteCurve (g l) l = 0)
    (h : c1CheckLeaf K ⟨a,b⟩ = true) :
    C1BoundsOn g (Icc (a : ℝ) (b : ℝ)) := by
  simp only [c1CheckLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hklo,hkh,hkhi⟩, hp, hn, hT, hD, hR, hDel, hm⟩ := h
  have hminCast : ((3/2 : ℚ) : ℝ) ≤ K.lo := by exact_mod_cast hklo
  have hmin : (3/2 : ℝ) ≤ K.lo := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hminCast
  have hmid : (K.lo : ℝ) ≤ K.hi := by exact_mod_cast hkh
  have hmax : (K.hi : ℝ) ≤ 2 := by exact_mod_cast hkhi
  have hL : (K.lo : ℝ) ∈ c1K := ⟨hmin,hmid.trans hmax⟩
  have hH : (K.hi : ℝ) ∈ c1K := ⟨hmin.trans hmid,hmax⟩
  have hs₁ := certPos_sound (Box.point_sound K.lo) (Box.point_sound a) hp
  have hs₂ := certNeg_sound (Box.point_sound K.hi) (Box.point_sound b) hn
  rw [c1CurveExpr_eval] at hs₁ hs₂
  have hsub : Icc (a : ℝ) (b : ℝ) ⊆ c1L := fun _ hl => ⟨ha.1.trans hl.1,hl.2.trans hb.2⟩
  have hbox : ∀ l ∈ Icc (a : ℝ) (b : ℝ), K.contains (g l) := by
    intro l hl
    have hmem := hsub hl
    exact c1_root_in_box hmem (hg l hmem).1 (hg l hmem).2 hL hH
      (hs₁.trans_le ((c1_kiteCurve_strictMono_l hL).monotoneOn ha hmem hl.1))
      (((c1_kiteCurve_strictMono_l hH).monotoneOn hmem hb hl.2).trans_lt hs₂)
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    have hh : (Box.mk a b).contains l := hl
    have hx := hbox l hl
    have h25 : (25 : Expr).eval (g l) l = 25 := by simpa only [Nat.cast_ofNat] using Expr.eval_ofNat (g l) l 25
    have h4 : (4 : Expr).eval (g l) l = 4 := by simpa only [Nat.cast_ofNat] using Expr.eval_ofNat (g l) l 4
    exact ⟨certPos_sound hx hh hT, certPos_sound hx hh hD,
      by simpa only [c1RatioExpr, c1ReducedTrace, c1ReducedDet, Expr.eval_sub,
        Expr.eval_mul, Expr.eval_pow, h25, h4] using certPos_sound hx hh hR⟩
  · intro x hx y hy hxy
    exact c1SecantNegative_sound (L := ⟨a,b⟩) (hbox x hx) (hbox y hy) hx hy hxy
      (hg x (hsub hx)).2 (hg y (hsub hy)).2 hDel
  · intro x hx y hy hxy
    exact c1SecantNegative_sound (L := ⟨a,b⟩) (hbox x hx) (hbox y hy) hx hy hxy
      (hg x (hsub hx)).2 (hg y (hsub hy)).2 hm

theorem C1Cover.sound {a b : ℚ} (cover : C1Cover a b) {g : ℝ → ℝ}
    (ha : (a : ℝ) ∈ c1L) (hb : (b : ℝ) ∈ c1L)
    (hg : ∀ l ∈ c1L, g l ∈ c1K ∧ kiteCurve (g l) l = 0) :
    C1BoundsOn g (Icc (a : ℝ) (b : ℝ)) := by
  induction cover with
  | leaf K h => exact c1_check_leaf_sound ha hb hg h
  | @join a m b ham hmb _ _ ihl ihr =>
    have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
    have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb
    have hm : (m : ℝ) ∈ c1L := ⟨ha.1.trans ham',hmb'.trans hb.2⟩
    obtain ⟨hPl,hDl,hml⟩ := ihl ha hm
    obtain ⟨hPr,hDr,hmr⟩ := ihr hm hb
    refine ⟨?_,strictAntiOn_join hDl hDr,strictAntiOn_join hml hmr⟩
    intro l hl
    rcases le_total l (m : ℝ) with h | h
    · exact hPl l ⟨hl.1,h⟩
    · exact hPr l ⟨h,hl.2⟩

end KiteDynamics

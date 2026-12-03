module

public import C1Intervals

@[expose] public section

namespace KiteDynamics
open C1Intervals Set

/-- Circulation in the same expression language as the interval certificate. -/
def c1CirculationExpr (ke le : Expr) : Expr :=
  -ke*(ke+le)*(ke^2-3)*(le^2+1)/(2*(1+ke^2)*(ke^2+2*ke*le-1))

def c1ExprVec4 (a b c d : Expr) (i : Fin 4) : Expr :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def c1ExprSum4 (f : Fin 4 → Expr) : Expr := f 0 + f 1 + f 2 + f 3

/-- Entrywise rotating-gauge linearization formula in c1_normal_form.py.
The two signs below concern this formula; deriving the full reduction from
the original flow is a separate analytic step. -/
def c1LinearizationExpr (ke le : Expr) (i j : Fin 4) : Expr :=
  let m := c1CirculationExpr ke le
  let g11 := (m+2)/(m+3)
  let g12 := -m/(m+3)
  let g22 := 3*m/(m+3)
  let omega : Expr := 1/2 + 1/(1+ke*ke) + m/(1+le*le)
  let x : Expr := if j = 0 then 1 else 0
  let X : Expr := if j = 1 then 1 else 0
  let y : Expr := if j = 2 then 1 else 0
  let Y : Expr := if j = 3 then 1 else 0
  let q := ((g11*ke-g12*le)*y + (g12*ke-g22*le)*Y)/2
  let a := c1ExprVec4 (-1) 1 0 0
  let b := c1ExprVec4 0 0 (-ke) le
  let u := c1ExprVec4 (-q) q x X
  let v := c1ExprVec4 0 0 y Y
  let gamma := c1ExprVec4 1 1 1 m
  let term (r s : Fin 4) (isX : Bool) :=
    if r = s then 0 else
      let da := a r-a s
      let db := b r-b s
      let den := (da*da+db*db)^2
      let re := gamma s*(da*da-db*db)/den
      let im := gamma s*2*da*db/den
      if isX then im*(u r-u s)-re*(v r-v s)
      else -(re*(u r-u s)+im*(v r-v s))
  let dx (r : Fin 4) := c1ExprSum4 (fun s => term r s true)
  let dy (r : Fin 4) := c1ExprSum4 (fun s => term r s false)
  let angular := (dy 1 - dy 0)/2 - omega*q
  let xmean := (dx 0 + dx 1)/2
  let ymean := (dy 0 + dy 1)/2
  c1ExprVec4 (dx 2-xmean+omega*y-ke*angular) (dx 3-xmean+omega*Y+le*angular)
    (dy 2-ymean-omega*x) (dy 3-ymean-omega*X) i

def c1DiscriminantExpr : Expr :=
  let A := c1LinearizationExpr .k .l
  let B (i j : Fin 4) := A i 2 * A 2 j + A i 3 * A 3 j
  (B 0 0 - B 1 1)^2 + 4 * B 0 1 * B 1 0

noncomputable def c1ReducedDiscriminant (k l : ℝ) : ℝ :=
  c1DiscriminantExpr.eval k l

def hopfLoQ : ℚ := 1233772654307/1000000000000
def hopfHiQ : ℚ := 1233772654309/1000000000000
def hopfKLo : Box := ⟨189680380752896925510/10^20,189680380752896925511/10^20⟩
def hopfKHi : Box := ⟨189680380753709064404/10^20,189680380753709064405/10^20⟩

theorem c1_root_in_box {l k : ℝ} {K : Box}
    (hl : l ∈ c1L) (hk : k ∈ c1K) (hf : kiteCurve k l = 0)
    (hlo : (K.lo : ℝ) ∈ c1K) (hhi : (K.hi : ℝ) ∈ c1K)
    (hs₁ : 0 < kiteCurve K.lo l) (hs₂ : kiteCurve K.hi l < 0) :
    K.contains k := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hs := c1_kiteCurve_strictAnti_k hl hk hlo h
    change kiteCurve K.lo l < kiteCurve k l at hs
    rw [hf] at hs
    exact (not_lt_of_ge hs.le) hs₁
  · by_contra! h
    have hs := c1_kiteCurve_strictAnti_k hl hhi hk h
    change kiteCurve k l < kiteCurve K.hi l at hs
    rw [hf] at hs
    exact (not_lt_of_ge hs.le) hs₂

private def certPos (e : Expr) (K L : Box) : Bool :=
  match e.enclose K L with
  | none => false
  | some out => decide (0 < out.lo)

private def certNeg (e : Expr) (K L : Box) : Bool :=
  match e.enclose K L with
  | none => false
  | some out => decide (out.hi < 0)

private theorem certPos_sound {e : Expr} {K L : Box} {k l : ℝ}
    (hk : K.contains k) (hl : L.contains l) (h : certPos e K L = true) : 0 < e.eval k l := by
  cases hh : e.enclose K L with
  | none => simp [certPos, hh] at h
  | some out =>
    have hq : (0 : ℚ) < out.lo := of_decide_eq_true (by simpa [certPos, hh] using h)
    exact (show (0 : ℝ) < out.lo by exact_mod_cast hq).trans_le (Expr.enclose_sound hk hl hh).1

private theorem certNeg_sound {e : Expr} {K L : Box} {k l : ℝ}
    (hk : K.contains k) (hl : L.contains l) (h : certNeg e K L = true) : e.eval k l < 0 := by
  cases hh : e.enclose K L with
  | none => simp [certNeg, hh] at h
  | some out =>
    have hq : out.hi < (0 : ℚ) := of_decide_eq_true (by simpa [certNeg, hh] using h)
    exact (Expr.enclose_sound hk hl hh).2.trans_lt (show (out.hi : ℝ) < 0 by exact_mod_cast hq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem c1_hopf_discriminant_left {k : ℝ} (hk : k ∈ c1K)
    (hf : kiteCurve k hopfLoQ = 0) : 0 < c1ReducedDiscriminant k hopfLoQ := by
  have hbox : hopfKLo.contains k := by
    refine c1_root_in_box (by norm_num [hopfLoQ, c1L, Set.mem_Icc]) hk hf ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKLo, hopfLoQ, c1K, Set.mem_Icc, kiteCurve]
  exact certPos_sound hbox (Box.point_sound hopfLoQ) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem c1_hopf_discriminant_right {k : ℝ} (hk : k ∈ c1K)
    (hf : kiteCurve k hopfHiQ = 0) : c1ReducedDiscriminant k hopfHiQ < 0 := by
  have hbox : hopfKHi.contains k := by
    refine c1_root_in_box (by norm_num [hopfHiQ, c1L, Set.mem_Icc]) hk hf ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKHi, hopfHiQ, c1K, Set.mem_Icc, kiteCurve]
  exact certNeg_sound hbox (Box.point_sound hopfHiQ) (by decide +kernel)

/-- The unique root branch is continuous, including both ends of the closed
rectangle. Projection from the compact graph to the parameter is a homeomorphism. -/
theorem c1_continuous_kite_branch :
    ∃ g : ℝ → ℝ, ContinuousOn g c1L ∧ ∀ l ∈ c1L, g l ∈ c1K ∧ kiteCurve (g l) l = 0 := by
  classical
  let F (z : ℝ × ℝ) := kiteCurve z.1 z.2
  let G : Set (ℝ × ℝ) := (c1K ×ˢ c1L) ∩ {z | F z = 0}
  have hF : Continuous F := by unfold F kiteCurve; fun_prop
  have hcG : IsCompact G := ((isCompact_Icc (a := (3/2 : ℝ)) (b := 2)).prod
      (isCompact_Icc (a := (4767/4000 : ℝ)) (b := 617/500))).inter_right
      (isClosed_eq hF continuous_const)
  let : CompactSpace G := isCompact_iff_compactSpace.mp hcG
  let p (z : G) : c1L := ⟨z.val.2, z.property.1.2⟩
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      have heq : x.val.2 = y.val.2 := congrArg Subtype.val h
      have hx : kiteCurve x.val.1 x.val.2 = 0 := x.property.2
      have hy : kiteCurve y.val.1 y.val.2 = 0 := y.property.2
      have hx' : kiteCurve x.val.1 y.val.2 = 0 := heq ▸ hx
      have heqk := (c1_kiteCurve_strictAnti_k y.property.1.2).injOn
        x.property.1.1 y.property.1.1 (hx'.trans hy.symm)
      exact Subtype.ext (Prod.ext heqk heq)
    · intro l
      obtain ⟨k, hk, _⟩ := c1_kiteCurve_unique_root l.property
      exact ⟨⟨(k, l.val), ⟨⟨hk.1, l.property⟩, hk.2⟩⟩, Subtype.ext rfl⟩
  let E : G ≃ c1L := Equiv.ofBijective p hp
  have hE : Continuous E := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let H := hE.homeoOfEquivCompactToT2
  let g (l : ℝ) : ℝ := if hl : l ∈ c1L then (H.symm ⟨l, hl⟩).val.1 else 0
  have hc : ContinuousOn g c1L := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun l : c1L => (H.symm l).val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp H.symm.continuous)
    convert hv using 1
    funext l
    simp [g, l.property]
  refine ⟨g, hc, ?_⟩
  intro l hl
  let z := H.symm ⟨l, hl⟩
  have hpz : p z = ⟨l, hl⟩ := H.apply_symm_apply ⟨l, hl⟩
  have hlz : z.val.2 = l := congrArg Subtype.val hpz
  have hzk : z.val.1 ∈ c1K := z.property.1.1
  have hzF : kiteCurve z.val.1 z.val.2 = 0 := z.property.2
  have hg : g l = z.val.1 := dite_eq_left hl
  rw [hg]
  exact ⟨hzk, hlz ▸ hzF⟩

def hopfWindowK : Box := ⟨hopfKLo.lo, hopfKHi.hi⟩
def hopfWindowL : Box := ⟨hopfLoQ, hopfHiQ⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A zero of the reduced discriminant lies strictly between the two rational
test ordinates. Neither uniqueness nor nonlinear stability is asserted here. -/
theorem c1_hopf_discriminant_zero :
    ∃ k l : ℝ, k ∈ c1K ∧ (hopfLoQ : ℝ) < l ∧ l < (hopfHiQ : ℝ) ∧
      kiteCurve k l = 0 ∧ c1ReducedDiscriminant k l = 0 := by
  let W := Icc (hopfLoQ : ℝ) (hopfHiQ : ℝ)
  have hAB : (hopfLoQ : ℝ) ≤ hopfHiQ := by norm_num [hopfLoQ, hopfHiQ]
  have hA : (hopfLoQ : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc, hopfLoQ]
  have hB : (hopfHiQ : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc, hopfHiQ]
  have hW : W ⊆ c1L := fun _ hl => ⟨hA.1.trans hl.1, hl.2.trans hB.2⟩
  obtain ⟨g, hcg, hg⟩ := c1_continuous_kite_branch
  have hgmono : MonotoneOn g c1L := by
    intro x hx y hy h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (c1_kiteCurve_roots_strictMono hx hy hlt (hg x hx).1 (hg y hy).1
        (hg x hx).2 (hg y hy).2).le
    · exact le_rfl
  have hL : hopfKLo.contains (g hopfLoQ) := by
    refine c1_root_in_box hA (hg _ hA).1 (hg _ hA).2 ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKLo, hopfLoQ, c1K, Set.mem_Icc, kiteCurve]
  have hR : hopfKHi.contains (g hopfHiQ) := by
    refine c1_root_in_box hB (hg _ hB).1 (hg _ hB).2 ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKHi, hopfHiQ, c1K, Set.mem_Icc, kiteCurve]
  have hmaps : MapsTo (fun l => (g l, l)) W (hopfWindowK.realSet ×ˢ hopfWindowL.realSet) := by
    intro l hl
    exact ⟨⟨hL.1.trans (hgmono hA (hW hl) hl.1), (hgmono (hW hl) hB hl.2).trans hR.2⟩, hl⟩
  have hSome : (c1DiscriminantExpr.enclose hopfWindowK hopfWindowL).isSome = true := by decide +kernel
  have hcont : ContinuousOn (fun l => c1ReducedDiscriminant (g l) l) W := by
    cases h : c1DiscriminantExpr.enclose hopfWindowK hopfWindowL with
    | none => simp [h] at hSome
    | some b =>
      have hc := Expr.enclose_continuousOn h
      change ContinuousOn (fun l => c1DiscriminantExpr.eval ((g l, l) : ℝ × ℝ).1 ((g l, l) : ℝ × ℝ).2) W
      exact hc.comp ((hcg.mono hW).prodMk continuousOn_id) hmaps
  have hp := c1_hopf_discriminant_left (hg _ hA).1 (hg _ hA).2
  have hn := c1_hopf_discriminant_right (hg _ hB).1 (hg _ hB).2
  obtain ⟨l, hl, hz⟩ := intermediate_value_Icc' hAB hcont ⟨hn.le,hp.le⟩
  have hlt₁ : (hopfLoQ : ℝ) < l := lt_of_le_of_ne hl.1 (by
    intro h
    rw [← h] at hz
    exact hp.ne' hz)
  have hlt₂ : l < (hopfHiQ : ℝ) := lt_of_le_of_ne hl.2 (by
    intro h
    rw [h] at hz
    exact hn.ne hz)
  exact ⟨g l,l,(hg _ (hW hl)).1,hlt₁,hlt₂,(hg _ (hW hl)).2,hz⟩

end KiteDynamics

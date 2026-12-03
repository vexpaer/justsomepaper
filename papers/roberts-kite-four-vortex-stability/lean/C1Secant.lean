module

public import C1Spectrum

@[expose] public section

namespace KiteDynamics.C1Intervals

/-- Joint enclosure of values and of a finite-difference divided by a
common parameter increment. No limit or differentiability is assumed. -/
structure SecantBox where
  value : Box
  slope : Box

def SecantBox.add (a b : SecantBox) : SecantBox :=
  ⟨a.value.add b.value, a.slope.add b.slope⟩

def SecantBox.neg (a : SecantBox) : SecantBox := ⟨a.value.neg,a.slope.neg⟩

def SecantBox.mul (a b : SecantBox) : SecantBox :=
  ⟨a.value.mul b.value, (a.slope.mul b.value).add (a.value.mul b.slope)⟩

def SecantBox.inv (a : SecantBox) : Option SecantBox := do
  let inv ← a.value.inv
  return ⟨inv, a.slope.neg.mul (inv.mul inv)⟩

/-- `b-a = t*s` with `s` in the certified slope box. -/
def SecantBox.sound (d : SecantBox) (t a b : ℝ) : Prop :=
  d.value.contains a ∧ d.value.contains b ∧ ∃ s, d.slope.contains s ∧ b-a = t*s

theorem SecantBox.add_sound {A B : SecantBox} {t a a' b b' : ℝ}
    (h : A.sound t a a') (i : B.sound t b b') : (A.add B).sound t (a+b) (a'+b') := by
  obtain ⟨ha,ha',s,hs,he⟩ := h
  obtain ⟨hb,hb',r,hr,hf⟩ := i
  exact ⟨Box.add_sound ha hb, Box.add_sound ha' hb', s+r,
    Box.add_sound hs hr, by linear_combination he + hf⟩

theorem SecantBox.neg_sound {A : SecantBox} {t a a' : ℝ}
    (h : A.sound t a a') : A.neg.sound t (-a) (-a') := by
  obtain ⟨ha,ha',s,hs,he⟩ := h
  exact ⟨Box.neg_sound ha, Box.neg_sound ha', -s, Box.neg_sound hs, by linear_combination -he⟩

theorem SecantBox.mul_sound {A B : SecantBox} {t a a' b b' : ℝ}
    (h : A.sound t a a') (i : B.sound t b b') : (A.mul B).sound t (a*b) (a'*b') := by
  obtain ⟨ha,ha',s,hs,he⟩ := h
  obtain ⟨hb,hb',r,hr,hf⟩ := i
  refine ⟨Box.mul_sound ha hb, Box.mul_sound ha' hb', s*b'+a*r,
    Box.add_sound (Box.mul_sound hs hb') (Box.mul_sound ha hr), ?_⟩
  linear_combination b' * he + a * hf

theorem SecantBox.inv_sound {A B : SecantBox} {t a a' : ℝ}
    (h : A.sound t a a') (hi : A.inv = some B) : B.sound t a⁻¹ a'⁻¹ := by
  cases e : A.value.inv with
  | none => simp [SecantBox.inv,e] at hi
  | some c =>
    simp [SecantBox.inv,e] at hi
    subst B
    obtain ⟨ha,ha',s,hs,he⟩ := h
    have hna := Box.inv_nonzero ha e
    have hna' := Box.inv_nonzero ha' e
    have hx := Box.inv_sound ha e
    have hx' := Box.inv_sound ha' e
    refine ⟨hx,hx',-s*(a⁻¹*a'⁻¹),Box.mul_sound (Box.neg_sound hs) (Box.mul_sound hx hx'),?_⟩
    field_simp
    linear_combination -he

def Expr.encloseSecant (K L : SecantBox) : Expr → Option SecantBox
  | .k => some K
  | .l => some L
  | .lit q => some ⟨Box.point q, Box.point 0⟩
  | .neg a => (a.encloseSecant K L).map SecantBox.neg
  | .inv a => (a.encloseSecant K L).bind SecantBox.inv
  | .add a b => return (← a.encloseSecant K L).add (← b.encloseSecant K L)
  | .mul a b => return (← a.encloseSecant K L).mul (← b.encloseSecant K L)

theorem Expr.encloseSecant_sound {K L O : SecantBox} {e : Expr} {t k k' l l' : ℝ}
    (hk : K.sound t k k') (hl : L.sound t l l') (h : e.encloseSecant K L = some O) :
    O.sound t (e.eval k l) (e.eval k' l') := by
  induction e generalizing O with
  | k =>
    simp only [Expr.encloseSecant, Option.some.injEq] at h
    subst O
    exact hk
  | l =>
    simp only [Expr.encloseSecant, Option.some.injEq] at h
    subst O
    exact hl
  | lit q =>
    simp only [Expr.encloseSecant, Option.some.injEq] at h
    subst O
    exact ⟨Box.point_sound q, Box.point_sound q, 0, by simpa using Box.point_sound 0, by simp [Expr.eval]⟩
  | neg a ih =>
    cases ha : a.encloseSecant K L with
    | none => simp [Expr.encloseSecant,ha] at h
    | some b =>
      simp only [Expr.encloseSecant,ha,Option.map_some,Option.some.injEq] at h
      subst O
      exact SecantBox.neg_sound (ih ha)
  | inv a ih =>
    cases ha : a.encloseSecant K L with
    | none => simp [Expr.encloseSecant,ha] at h
    | some b => exact SecantBox.inv_sound (ih ha) (by simpa [Expr.encloseSecant,ha] using h)
  | add a b iha ihb =>
    cases ha : a.encloseSecant K L <;> cases hb : b.encloseSecant K L <;>
      simp [Expr.encloseSecant,ha,hb] at h
    subst O
    exact SecantBox.add_sound (iha ha) (ihb hb)
  | mul a b iha ihb =>
    cases ha : a.encloseSecant K L <;> cases hb : b.encloseSecant K L <;>
      simp [Expr.encloseSecant,ha,hb] at h
    subst O
    exact SecantBox.mul_sound (iha ha) (ihb hb)


@[simp] theorem Expr.eval_add (x y : ℝ) (a b : Expr) :
    (a+b : Expr).eval x y = a.eval x y + b.eval x y := rfl

@[simp] theorem Expr.eval_mul (x y : ℝ) (a b : Expr) :
    (a*b : Expr).eval x y = a.eval x y * b.eval x y := rfl

@[simp] theorem Expr.eval_neg (x y : ℝ) (a : Expr) :
    (-a : Expr).eval x y = -(a.eval x y) := rfl

@[simp] theorem Expr.eval_sub (x y : ℝ) (a b : Expr) :
    (a-b : Expr).eval x y = a.eval x y - b.eval x y := by
  change (a+b.neg).eval x y = _
  simp [Expr.eval, sub_eq_add_neg]

@[simp] theorem Expr.eval_ofNat (x y : ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expr).eval x y = (n : ℝ) := by simp [Expr.eval]

@[simp] theorem Expr.eval_pow (x y : ℝ) (a : Expr) (n : ℕ) :
    (a^n : Expr).eval x y = a.eval x y ^ n := by
  change (a.pow n).eval x y = _
  induction n with
  | zero => simpa only [Expr.pow, pow_zero, Nat.cast_one] using Expr.eval_ofNat x y 1
  | succ n ih => simp [Expr.pow, pow_succ, ih]

end KiteDynamics.C1Intervals

namespace KiteDynamics
open C1Intervals

def c1CurveExpr : Expr :=
  let x := Expr.k
  let y := Expr.l
  (y^2-3)*(x^3*y+x^2*y^2)+(5*y^3+y)*x+3*y^4-3*y^2-2

theorem c1CurveExpr_eval (k l : ℝ) : c1CurveExpr.eval k l = kiteCurve k l := by
  simp [c1CurveExpr, Expr.eval, kiteCurve]

/-- Recover an enclosure of the shape secant from the two divided
differences of the implicit kite curve. -/
def c1RootSlope (K L : Box) : Option Box := do
  let A ← c1CurveExpr.encloseSecant ⟨K,Box.point 1⟩ ⟨L,Box.point 0⟩
  let B ← c1CurveExpr.encloseSecant ⟨K,Box.point 0⟩ ⟨L,Box.point 1⟩
  let invA ← A.slope.inv
  return B.slope.neg.mul invA

private theorem unitSecant {B : Box} {x y : ℝ}
    (hx : B.contains x) (hy : B.contains y) : (SecantBox.mk B (Box.point 1)).sound (y-x) x y :=
  ⟨hx,hy,1,by simpa using Box.point_sound 1,by ring⟩

private theorem fixedSecant {B : Box} {x t : ℝ}
    (hx : B.contains x) : (SecantBox.mk B (Box.point 0)).sound t x x :=
  ⟨hx,hx,0,by simpa using Box.point_sound 0,by ring⟩

theorem c1RootSlope_sound {K L S : Box} {k₁ k₂ l₁ l₂ : ℝ}
    (hk₁ : K.contains k₁) (hk₂ : K.contains k₂) (hl₁ : L.contains l₁) (hl₂ : L.contains l₂)
    (h₁ : kiteCurve k₁ l₁ = 0) (h₂ : kiteCurve k₂ l₂ = 0)
    (h : c1RootSlope K L = some S) :
    (SecantBox.mk K S).sound (l₂-l₁) k₁ k₂ := by
  cases hA : c1CurveExpr.encloseSecant ⟨K,Box.point 1⟩ ⟨L,Box.point 0⟩ with
  | none => simp [c1RootSlope,hA] at h
  | some A =>
    cases hB : c1CurveExpr.encloseSecant ⟨K,Box.point 0⟩ ⟨L,Box.point 1⟩ with
    | none => simp [c1RootSlope,hA,hB] at h
    | some B =>
      cases hI : A.slope.inv with
      | none => simp [c1RootSlope,hA,hB,hI] at h
      | some I =>
        simp [c1RootSlope,hA,hB,hI] at h
        subst S
        obtain ⟨_,_,a,ha,he⟩ := Expr.encloseSecant_sound
          (unitSecant hk₁ hk₂) (fixedSecant hl₂) hA
        obtain ⟨_,_,b,hb,hf⟩ := Expr.encloseSecant_sound
          (fixedSecant hk₁) (unitSecant hl₁ hl₂) hB
        simp only [c1CurveExpr_eval,h₁,h₂] at he hf
        have hna := Box.inv_nonzero ha hI
        refine ⟨hk₁,hk₂,-b*a⁻¹,Box.mul_sound (Box.neg_sound hb) (Box.inv_sound ha hI),?_⟩
        field_simp
        linear_combination -he - hf

/-- A decidable certificate that the secant of an expression along the
kite curve is negative for every pair of roots in the supplied box. -/
def c1SecantNegative (e : Expr) (K L : Box) : Bool :=
  match c1RootSlope K L with
  | none => false
  | some S =>
    match e.encloseSecant ⟨K,S⟩ ⟨L,Box.point 1⟩ with
    | none => false
    | some D => decide (D.slope.hi < 0)

theorem c1SecantNegative_sound {e : Expr} {K L : Box} {k₁ k₂ l₁ l₂ : ℝ}
    (hk₁ : K.contains k₁) (hk₂ : K.contains k₂)
    (hl₁ : L.contains l₁) (hl₂ : L.contains l₂) (hlt : l₁ < l₂)
    (h₁ : kiteCurve k₁ l₁ = 0) (h₂ : kiteCurve k₂ l₂ = 0)
    (h : c1SecantNegative e K L = true) :
    e.eval k₂ l₂ < e.eval k₁ l₁ := by
  cases hS : c1RootSlope K L with
  | none => simp [c1SecantNegative,hS] at h
  | some S =>
    cases hD : e.encloseSecant ⟨K,S⟩ ⟨L,Box.point 1⟩ with
    | none => simp [c1SecantNegative,hS,hD] at h
    | some D =>
      have hn : D.slope.hi < 0 := of_decide_eq_true (by simpa [c1SecantNegative,hS,hD] using h)
      have hnr : (D.slope.hi : ℝ) < 0 := by exact_mod_cast hn
      obtain ⟨_,_,s,hs,he⟩ := Expr.encloseSecant_sound
        (c1RootSlope_sound hk₁ hk₂ hl₁ hl₂ h₁ h₂ hS) (unitSecant hl₁ hl₂) hD
      apply sub_neg.mp
      rw [he]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (hs.2.trans_lt hnr)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem hopfSecantNegative_checked :
    c1SecantNegative c1DiscriminantExpr hopfWindowK hopfWindowL = true := by decide +kernel

/-- Strict decrease of the reduced discriminant between any two roots of
the kite curve in the verified collision box. -/
theorem c1_hopf_discriminant_decreases_in_box {k₁ k₂ l₁ l₂ : ℝ}
    (hk₁ : hopfWindowK.contains k₁) (hk₂ : hopfWindowK.contains k₂)
    (hl₁ : hopfWindowL.contains l₁) (hl₂ : hopfWindowL.contains l₂) (hlt : l₁ < l₂)
    (h₁ : kiteCurve k₁ l₁ = 0) (h₂ : kiteCurve k₂ l₂ = 0) :
    c1ReducedDiscriminant k₂ l₂ < c1ReducedDiscriminant k₁ l₁ :=
  c1SecantNegative_sound hk₁ hk₂ hl₁ hl₂ hlt h₁ h₂ hopfSecantNegative_checked

theorem c1_root_in_hopf_window {k l : ℝ} (hk : k ∈ c1K)
    (hl : hopfWindowL.contains l) (hz : kiteCurve k l = 0) :
    hopfWindowK.contains k := by
  have hA : (hopfLoQ : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc, hopfLoQ]
  have hB : (hopfHiQ : ℝ) ∈ c1L := by norm_num [c1L, Set.mem_Icc, hopfHiQ]
  have hmem : l ∈ c1L := ⟨hA.1.trans hl.1,hl.2.trans hB.2⟩
  obtain ⟨ka,ha,_⟩ := c1_kiteCurve_unique_root hA
  obtain ⟨kb,hb,_⟩ := c1_kiteCurve_unique_root hB
  have hka : hopfKLo.contains ka := by
    refine c1_root_in_box hA ha.1 ha.2 ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKLo, hopfLoQ, c1K, Set.mem_Icc, kiteCurve]
  have hkb : hopfKHi.contains kb := by
    refine c1_root_in_box hB hb.1 hb.2 ?_ ?_ ?_ ?_ <;>
      norm_num [hopfKHi, hopfHiQ, c1K, Set.mem_Icc, kiteCurve]
  have ham : ka ≤ k := by
    rcases lt_or_eq_of_le hl.1 with hlt | he
    · exact (c1_kiteCurve_roots_strictMono hA hmem hlt ha.1 hk ha.2 hz).le
    · rw [← he] at hz
      exact ((c1_kiteCurve_strictAnti_k hA).injOn ha.1 hk (ha.2.trans hz.symm)).le
  have hbm : k ≤ kb := by
    rcases lt_or_eq_of_le hl.2 with hlt | he
    · exact (c1_kiteCurve_roots_strictMono hmem hB hlt hk hb.1 hz hb.2).le
    · rw [he] at hz
      exact ((c1_kiteCurve_strictAnti_k hB).injOn hk hb.1 (hz.trans hb.2.symm)).le
  exact ⟨hka.1.trans ham,hbm.trans hkb.2⟩

/-- The reduced discriminant has exactly one zero in the previously verified
collision bracket. No global or nonlinear stability conclusion is included. -/
theorem c1_hopf_discriminant_unique_in_bracket :
    ∃! l : ℝ, hopfWindowL.contains l ∧
      ∃ k : ℝ, k ∈ c1K ∧ kiteCurve k l = 0 ∧ c1ReducedDiscriminant k l = 0 := by
  obtain ⟨k,l,hk,hla,hlb,hF,hD⟩ := c1_hopf_discriminant_zero
  have hl : hopfWindowL.contains l := ⟨hla.le,hlb.le⟩
  have hK := c1_root_in_hopf_window hk hl hF
  refine ⟨l, ⟨hl, k,hk,hF,hD⟩,?_⟩
  intro t ht
  obtain ⟨ht,j,hj,hFj,hDj⟩ := ht
  have hJ := c1_root_in_hopf_window hj ht hFj
  rcases lt_trichotomy t l with hlt | he | hgt
  · have h := c1_hopf_discriminant_decreases_in_box hJ hK ht hl hlt hFj hF
    rw [hD,hDj] at h
    exact (lt_irrefl _ h).elim
  · exact he
  · have h := c1_hopf_discriminant_decreases_in_box hK hJ hl ht hgt hF hFj
    rw [hD,hDj] at h
    exact (lt_irrefl _ h).elim

end KiteDynamics

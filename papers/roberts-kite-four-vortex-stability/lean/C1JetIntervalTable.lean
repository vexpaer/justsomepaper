module

public import C1SymbolicJet

@[expose] public section

namespace KiteDynamics

open C1Intervals Matrix Finset MvPolynomial
open scoped BigOperators

/-- A failed interval evaluation carries no bound and is never accepted. -/
def C1BoxSound (b : Option Box) (x : ℝ) : Prop :=
  ∀ r, b = some r → r.contains x

def c1ZeroBox : Option Box := some ((Box.point 0).roundOut)

theorem c1_zero_box_sound : C1BoxSound c1ZeroBox 0 := by
  intro r h
  have hr : (Box.point 0).roundOut = r := Option.some.inj h
  subst r
  exact Box.roundOut_sound (by simpa using Box.point_sound 0)

def c1BoxAdd (a b : Option Box) : Option Box := do
  let a' ← a
  let b' ← b
  return a'.radd b'

def c1BoxMul (a b : Option Box) : Option Box := do
  let a' ← a
  let b' ← b
  return a'.rmul b'

theorem c1_box_add_sound {a b : Option Box} {x y : ℝ}
    (ha : C1BoxSound a x) (hb : C1BoxSound b y) : C1BoxSound (c1BoxAdd a b) (x+y) := by
  intro r h
  cases a with
  | none => simp [c1BoxAdd] at h
  | some a =>
    cases b with
    | none => simp [c1BoxAdd] at h
    | some b =>
      have hr : a.radd b = r := Option.some.inj h
      subst r
      exact Box.radd_sound (ha a rfl) (hb b rfl)

theorem c1_box_mul_sound {a b : Option Box} {x y : ℝ}
    (ha : C1BoxSound a x) (hb : C1BoxSound b y) : C1BoxSound (c1BoxMul a b) (x*y) := by
  intro r h
  cases a with
  | none => simp [c1BoxMul] at h
  | some a =>
    cases b with
    | none => simp [c1BoxMul] at h
    | some b =>
      have hr : a.rmul b = r := Option.some.inj h
      subst r
      exact Box.rmul_sound (ha a rfl) (hb b rfl)

def c1BoxSum (xs : List (Option Box)) : Option Box := xs.foldr c1BoxAdd c1ZeroBox

theorem c1_box_sum_map_sound {α : Type} (xs : List α) (f : α → Option Box) (g : α → ℝ)
    (h : ∀ i ∈ xs, C1BoxSound (f i) (g i)) :
    C1BoxSound (c1BoxSum (xs.map f)) (xs.map g).sum := by
  induction xs with
  | nil => exact c1_zero_box_sound
  | cons x xs ih =>
    change C1BoxSound (c1BoxAdd (f x) (c1BoxSum (xs.map f))) (g x+(xs.map g).sum)
    exact c1_box_add_sound (h x (by simp)) (ih (by intro i hi; exact h i (by simp [hi])))

theorem c1_box_sum_fin_sound {n : ℕ} (f : Fin n → Option Box) (g : Fin n → ℝ)
    (h : ∀ i, C1BoxSound (f i) (g i)) :
    C1BoxSound (c1BoxSum (List.ofFn f)) (∑ i, g i) := by
  have hh := c1_box_sum_map_sound (List.ofFn id : List (Fin n)) f g (fun i _ => h i)
  simpa only [List.map_ofFn,Function.comp_id,List.sum_ofFn] using hh

def c1LookupInterval (xs : List C1Powers) (bs : List (Option Box)) (e : C1Powers) : Option Box :=
  (bs[xs.idxOf e]?).getD none

private theorem c1_lookup_interval_map (xs : List C1Powers) (f : C1Powers → Option Box) {e : C1Powers}
    (he : e ∈ xs) : c1LookupInterval xs (xs.map f) e = f e := by
  rw [c1LookupInterval,List.getElem?_map,List.getElem?_idxOf he]
  rfl

namespace C1JetTerm

/-- Run the convolution directly on rounded intervals, caching child
coefficients before any parent uses them. No expanded scalar expression
is built, and each coefficient lookup is inside the finite exponent box. -/
def intervalTable (K L : Box) (cap : C1Powers) : C1JetTerm → List (Option Box)
  | .const a => (c1PowerList cap).map fun e =>
    if e = 0 then a.encloseRounded K L else c1ZeroBox
  | .var i => (c1PowerList cap).map fun e =>
    if e = (fun j => if j = i then 1 else 0) then
      some ((Box.point 1).roundOut) else c1ZeroBox
  | .add A B =>
    let xs := c1PowerList cap
    let as := intervalTable K L cap A
    let bs := intervalTable K L cap B
    xs.map fun e => c1BoxAdd (c1LookupInterval xs as e) (c1LookupInterval xs bs e)
  | .scale a A =>
    let xs := c1PowerList cap
    let as := intervalTable K L cap A
    let aa := a.encloseRounded K L
    xs.map fun e => c1BoxMul aa (c1LookupInterval xs as e)
  | .mul A B =>
    let xs := c1PowerList cap
    let as := intervalTable K L cap A
    let bs := intervalTable K L cap B
    xs.map fun e => c1BoxSum ((c1PowerList e).map fun u =>
      c1BoxMul (c1LookupInterval xs as u) (c1LookupInterval xs bs (e-u)))

/-- Interval computations enclose the exact symbolic coefficient whenever
they succeed. The inductive verification uses only sound scalar operations. -/
theorem interval_table_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (J : C1JetTerm) (cap e : C1Powers) (he : e ≤ cap) :
    C1BoxSound (c1LookupInterval (c1PowerList cap) (J.intervalTable K L cap) e)
      ((J.coeff e).eval k l) := by
  induction J generalizing e with
  | const a =>
    rw [intervalTable,c1_lookup_interval_map _ _ ((list_mem_iff _ _).mpr he),coeff]
    by_cases h : e = 0
    · rw [ite_eq_left h,ite_eq_left h]
      exact fun _ h => Expr.encloseRounded_sound hk hl h
    · rw [ite_eq_right h,ite_eq_right h]
      simpa [Expr.eval] using c1_zero_box_sound
  | var i =>
    rw [intervalTable,c1_lookup_interval_map _ _ ((list_mem_iff _ _).mpr he),coeff]
    by_cases h : e = (fun j => if j = i then 1 else 0)
    · rw [ite_eq_left h,ite_eq_left h]
      intro r h
      have hr : (Box.point 1).roundOut = r := Option.some.inj h
      subst r
      exact Box.roundOut_sound (Box.point_sound 1)
    · rw [ite_eq_right h,ite_eq_right h]
      simpa [Expr.eval] using c1_zero_box_sound
  | add A B ha hb =>
    rw [intervalTable,c1_lookup_interval_map _ _ ((list_mem_iff _ _).mpr he),coeff,c1_expr_plus]
    exact c1_box_add_sound (ha e he) (hb e he)
  | scale a A ha =>
    rw [intervalTable,c1_lookup_interval_map _ _ ((list_mem_iff _ _).mpr he),coeff,c1_expr_times]
    exact c1_box_mul_sound (fun _ h => Expr.encloseRounded_sound hk hl h) (ha e he)
  | mul A B ha hb =>
    rw [intervalTable,c1_lookup_interval_map _ _ ((list_mem_iff _ _).mpr he),coeff,c1_expr_fold,List.map_map]
    apply c1_box_sum_map_sound
    intro u hu
    simp only [Function.comp_apply,c1_expr_times]
    have h₁ := ((list_mem_iff _ _).mp hu).trans he
    have h₂ : e-u ≤ cap := fun i => (Nat.sub_le (e i) (u i)).trans (he i)
    exact c1_box_mul_sound (ha u h₁) (hb (e-u) h₂)

def intervalCoeff (K L : Box) (J : C1JetTerm) (e : C1Powers) : Option Box :=
  c1LookupInterval (c1PowerList e) (J.intervalTable K L e) e

theorem interval_coeff_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (J : C1JetTerm) (e : C1Powers) :
    C1BoxSound (J.intervalCoeff K L e) ((J.eval k l).coeff (c1PowerFinsupp e)) := by
  rw [←coeff_eval]
  exact interval_table_sound hk hl J e e le_rfl

end C1JetTerm

def c1CubicRhsInterval (K L : Box) (i : Fin 10) : Option Box :=
  c1EnergyTerm.intervalCoeff K L (fun j => (c1CubicEven i j).val)

theorem c1_cubic_rhs_interval_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (i : Fin 10) : C1BoxSound (c1CubicRhsInterval K L i) (c1CubicRhsLogFree k l i) := by
  rw [←c1_cubic_rhs_expr_eval,c1CubicRhsExpr,C1JetTerm.memo_coeff_eq]
  exact C1JetTerm.interval_table_sound hk hl _ _ _ le_rfl

theorem c1_quartic_interval_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (e : C1Powers) (he : (c1PowerFinsupp e).degree = 4) :
    C1BoxSound (c1EnergyTerm.intervalCoeff K L e)
      ((c1EnergyHomogeneous (kiteCirculation k l) k l 4).coeff (c1PowerFinsupp e)) := by
  rw [←c1_quartic_rhs_expr_eval _ _ _ he,C1JetTerm.memo_coeff_eq]
  exact C1JetTerm.interval_table_sound hk hl _ _ _ le_rfl


def c1BoxNeg (a : Option Box) : Option Box := a.map Box.rneg

theorem c1_box_neg_sound {a : Option Box} {x : ℝ} (ha : C1BoxSound a x) :
    C1BoxSound (c1BoxNeg a) (-x) := by
  intro r h
  cases a with
  | none => simp [c1BoxNeg] at h
  | some a =>
    have hr : a.rneg = r := Option.some.inj h
    subst r
    exact Box.rneg_sound (ha a rfl)

/-- Enclose one entry of b−Kx₀ directly. The verifier does not rebuild b
for each row of the rational preconditioner. -/
def c1RawResidualInterval (K L : Box) (i : Fin 10) : Option Box :=
  c1BoxAdd (c1CubicRhsInterval K L i) (c1BoxNeg (c1BoxSum (List.ofFn fun j =>
    c1BoxMul ((c1PhysicalCubicExpr i j).encloseRounded K L)
      ((Expr.lit (c1HopfCubicCenterQ j)).encloseRounded K L))))

theorem c1_raw_residual_interval_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (hz : CollisionFree (kite k l)) (i : Fin 10) :
    C1BoxSound (c1RawResidualInterval K L i)
      ((c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter) i) := by
  rw [c1RawResidualInterval,Pi.sub_apply,sub_eq_add_neg]
  apply c1_box_add_sound (c1_cubic_rhs_interval_sound hk hl i)
  apply c1_box_neg_sound
  rw [Matrix.mulVec,dotProduct]
  apply c1_box_sum_fin_sound
  intro j
  apply c1_box_mul_sound
  · rw [←c1_physical_cubic_expr_eval hz i j]
    exact fun _ h => Expr.encloseRounded_sound hk hl h
  · exact fun _ h => Expr.encloseRounded_sound hk hl h

/-- The integer/rational endpoint check. A failed operation is rejected. -/
def c1RawResidualPassed (i : Fin 10) : Bool :=
  match c1RawResidualInterval hopfWindowK hopfWindowL i with
  | none => false
  | some r => decide (-(1/10000000000 : ℚ) ≤ r.lo ∧ r.hi ≤ (1/10000000000 : ℚ))

theorem c1_raw_residual_of_check {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0)
    (i : Fin 10) (hcheck : c1RawResidualPassed i = true) :
    |(c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter) i| ≤
      (1/10000000000 : ℝ) := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hK := c1_root_in_hopf_window hk hwin hF
  cases he : c1RawResidualInterval hopfWindowK hopfWindowL i with
  | none => simp [c1RawResidualPassed,he] at hcheck
  | some r =>
    have ht : -(1/10000000000 : ℚ) ≤ r.lo ∧ r.hi ≤ (1/10000000000 : ℚ) := by
      simpa [c1RawResidualPassed,he] using hcheck
    have hr := c1_raw_residual_interval_sound hK hwin hz i r he
    have hlo : -(1/10000000000 : ℝ) ≤ (r.lo : ℝ) := by
      simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr ht.1
    have hhi : (r.hi : ℝ) ≤ (1/10000000000 : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr ht.2
    exact abs_le.mpr ⟨hlo.trans hr.1,hr.2.trans hhi⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All ten actual raw residual entries pass on the full physical bracket.
This is a kernel reduction of the rounded rational checker. -/
theorem c1_hopf_raw_residual_all_checked : ∀ i : Fin 10, c1RawResidualPassed i = true := by
  decide +kernel

theorem c1_hopf_raw_residual_bound {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) (i : Fin 10) :
    |(c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter) i| ≤
      (1/10000000000 : ℝ) :=
  c1_raw_residual_of_check hk hl hwin hF i (c1_hopf_raw_residual_all_checked i)

/-- The exact cubic generator used by the physical quartic pullback has
all ten coefficients in the demonstrated rational boxes at the collision.
No numerical or candidate-residual premise remains. -/
theorem c1_hopf_cubic_enclosure_checked {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) {χ : C1Poly}
    (hχ : χ.IsHomogeneous 3) (hr : c1ReflectionSubst χ = -χ)
    (h : c1Bracket (kiteCirculation k l) χ (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3) (i : Fin 10) :
    c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
      c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ) :=
  c1_hopf_cubic_from_residual hk hl hwin hF hχ hr h
    (c1_hopf_residual_of_raw_bound k l (c1_hopf_raw_residual_bound hk hl hwin hF)) i

end KiteDynamics

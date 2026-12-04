module

public import C1HopfPreconditioner

@[expose] public section

namespace KiteDynamics
open Matrix MvPolynomial Finset C1Intervals
open scoped BigOperators

set_option linter.constructorNameAsVariable false

/-- Finite exponent words for the computable coefficient convolution. -/
abbrev C1Powers := Fin 4 → ℕ
def c1PowerRange (e : C1Powers) : Finset C1Powers :=
  Fintype.piFinset (fun j => range (e j + 1))

private theorem mem_c1PowerRange {e u : C1Powers} : u ∈ c1PowerRange e ↔ ∀ j, u j ≤ e j := by
  simp [c1PowerRange,Fintype.mem_piFinset]

def c1PowerOfTuple (x : ℕ × ℕ × ℕ × ℕ) : C1Powers :=
  ![x.1,x.2.1,x.2.2.1,x.2.2.2]

private theorem c1_power_of_tuple_inj : Function.Injective c1PowerOfTuple := by
  intro a b h
  apply Prod.ext
  · exact congrFun h 0
  apply Prod.ext
  · exact congrFun h 1
  apply Prod.ext
  · exact congrFun h 2
  · exact congrFun h 3

def c1PowerList (e : C1Powers) : List C1Powers :=
  ((List.range (e 0 + 1)).product ((List.range (e 1 + 1)).product
    ((List.range (e 2 + 1)).product (List.range (e 3 + 1))))).map c1PowerOfTuple

private theorem c1_power_list_nodup (e : C1Powers) : (c1PowerList e).Nodup :=
  (List.nodup_range.product (List.nodup_range.product
    (List.nodup_range.product List.nodup_range))).map c1_power_of_tuple_inj

private theorem c1_power_list_finset (e : C1Powers) : (c1PowerList e).toFinset = c1PowerRange e := by
  ext u
  rw [List.mem_toFinset,mem_c1PowerRange]
  simp only [c1PowerList,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨a,b,c,d,h,rfl⟩ i
    have h₀ := List.mem_product.mp h
    have h₁ := List.mem_product.mp h₀.2
    have h₂ := List.mem_product.mp h₁.2
    fin_cases i
    · exact Nat.le_of_lt_succ (List.mem_range.mp h₀.1)
    · exact Nat.le_of_lt_succ (List.mem_range.mp h₁.1)
    · exact Nat.le_of_lt_succ (List.mem_range.mp h₂.1)
    · exact Nat.le_of_lt_succ (List.mem_range.mp h₂.2)
  · intro h
    refine ⟨u 0,u 1,u 2,u 3,List.mem_product.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),List.mem_product.mpr
        ⟨List.mem_range.mpr (Nat.lt_succ_of_le (h 1)),List.mem_product.mpr
          ⟨List.mem_range.mpr (Nat.lt_succ_of_le (h 2)),List.mem_range.mpr (Nat.lt_succ_of_le (h 3))⟩⟩⟩,?_⟩
    funext i
    fin_cases i <;> rfl

noncomputable abbrev c1PowerFinsupp (e : C1Powers) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

private theorem c1PowerFinsupp_apply (e : C1Powers) (i : Fin 4) :
    c1PowerFinsupp e i = e i := by simp

private theorem c1PowerFinsupp_zero : c1PowerFinsupp 0 = 0 := by
  ext i
  simp [c1PowerFinsupp_apply]

private theorem c1PowerFinsupp_single (i : Fin 4) :
    c1PowerFinsupp (fun j => if j = i then 1 else 0) = Finsupp.single i 1 := by
  ext j
  simp [c1PowerFinsupp_apply,Finsupp.single_apply,eq_comm]

private theorem c1_power_convolution (p q : C1Poly) (e : C1Powers) :
    (p*q).coeff (c1PowerFinsupp e) =
      ∑ u ∈ c1PowerRange e, p.coeff (c1PowerFinsupp u) * q.coeff (c1PowerFinsupp (e-u)) := by
  classical
  rw [coeff_mul]
  symm
  apply sum_bij (fun u _ => (c1PowerFinsupp u,c1PowerFinsupp (e-u)))
  · intro u hu
    rw [mem_antidiagonal]
    ext j
    simp only [Finsupp.add_apply,c1PowerFinsupp_apply,Pi.sub_apply]
    exact Nat.add_sub_of_le ((mem_c1PowerRange.mp hu) j)
  · intro u hu v hv H
    funext j
    simpa only [c1PowerFinsupp_apply] using congrArg (fun a : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => a.1 j) H
  · rintro ⟨a,b⟩ hab
    rw [mem_antidiagonal] at hab
    have hc (j : Fin 4) : a j + b j = e j := by
      simpa only [Finsupp.add_apply,c1PowerFinsupp_apply] using congrArg (fun s : Fin 4 →₀ ℕ => s j) hab
    refine ⟨fun j => a j, mem_c1PowerRange.mpr (fun j => by have := hc j; omega), ?_⟩
    apply Prod.ext
    · ext j; simp [c1PowerFinsupp_apply]
    · ext j
      simp only [c1PowerFinsupp_apply,Pi.sub_apply]
      have := hc j
      omega
  · intros
    rfl

/-- Expression simplifiers remove syntactic zeros before interval evaluation.
They do not assume cancellation of independent interval inputs. -/
def c1ExprPlus : Expr → Expr → Expr
  | .lit a, .lit b => .lit (a+b)
  | .lit a, b => if a = 0 then b else .add (.lit a) b
  | a, .lit b => if b = 0 then a else .add a (.lit b)
  | a,b => .add a b

def c1ExprTimes : Expr → Expr → Expr
  | .lit a, .lit b => .lit (a*b)
  | .lit a, b => if a = 0 then 0 else .mul (.lit a) b
  | a, .lit b => if b = 0 then 0 else .mul a (.lit b)
  | a,b => .mul a b

private theorem c1_expr_plus (k l : ℝ) (a b : Expr) :
    (c1ExprPlus a b).eval k l = a.eval k l + b.eval k l := by
  cases a <;> cases b <;> simp [c1ExprPlus,Expr.eval] <;> split <;> try simp_all [Expr.eval]

private theorem c1_expr_times (k l : ℝ) (a b : Expr) :
    (c1ExprTimes a b).eval k l = a.eval k l * b.eval k l := by
  cases a <;> cases b <;> simp [c1ExprTimes,Expr.eval] <;>
    split <;> simp_all [Expr.eval]


def c1ExprFold (s : List Expr) : Expr := s.foldr c1ExprPlus 0

private theorem c1_expr_fold (k l : ℝ) (s : List Expr) :
    (c1ExprFold s).eval k l = (s.map (Expr.eval k l)).sum := by
  induction s with
  | nil => norm_num [c1ExprFold,Expr.eval]
  | cons a as ih =>
    simp only [c1ExprFold,List.foldr_cons,c1_expr_plus,List.map_cons,List.sum_cons] at *
    rw [ih]

/-- Straight-line polynomial terms with coefficients in the exact physical
expression language. No field inverses of shape polynomials are used. -/
inductive C1JetTerm where
  | const (a : Expr)
  | var (i : Fin 4)
  | add (A B : C1JetTerm)
  | mul (A B : C1JetTerm)
  | scale (a : Expr) (A : C1JetTerm)

namespace C1JetTerm
instance (n : ℕ) : OfNat C1JetTerm n := ⟨.const (.lit (n:ℚ))⟩
instance : Add C1JetTerm := ⟨.add⟩
def mulTerm : C1JetTerm → C1JetTerm → C1JetTerm
  | .const a, B => .scale a B
  | A, .const b => .scale b A
  | A, B => .mul A B
instance : Mul C1JetTerm := ⟨mulTerm⟩
instance : Neg C1JetTerm := ⟨fun A => .scale (.lit (-1)) A⟩
instance : Sub C1JetTerm := ⟨fun A B => A + -B⟩
def pow (A : C1JetTerm) : ℕ → C1JetTerm
  | 0 => 1
  | n+1 => A.pow n * A
instance : Pow C1JetTerm ℕ := ⟨pow⟩

noncomputable def eval (k l : ℝ) : C1JetTerm → C1Poly
  | .const a => C (a.eval k l)
  | .var i => X i
  | .add A B => A.eval k l+B.eval k l
  | .mul A B => A.eval k l*B.eval k l
  | .scale a A => C (a.eval k l) * A.eval k l

@[simp] theorem eval_add (k l : ℝ) (A B : C1JetTerm) :
    (A+B).eval k l = A.eval k l+B.eval k l := rfl

@[simp] theorem eval_mul (k l : ℝ) (A B : C1JetTerm) :
    (A*B).eval k l = A.eval k l*B.eval k l := by
  change (mulTerm A B).eval k l = _
  cases A <;> cases B <;> simp [mulTerm,eval,mul_comm]

@[simp] theorem eval_const (k l : ℝ) (a : Expr) :
    (const a).eval k l = C (a.eval k l) := rfl

@[simp] theorem eval_var (k l : ℝ) (i : Fin 4) :
    (var i).eval k l = X i := rfl

@[simp] theorem eval_neg (k l : ℝ) (A : C1JetTerm) :
    (-A).eval k l = -A.eval k l := by
  change C (((-1:ℚ):ℝ)) * A.eval k l = _
  norm_num

@[simp] theorem eval_sub (k l : ℝ) (A B : C1JetTerm) :
    (A-B).eval k l = A.eval k l-B.eval k l := by
  change (A + -B).eval k l = _
  simp [sub_eq_add_neg]

@[simp] theorem eval_nat (k l : ℝ) (n : ℕ) :
    (OfNat.ofNat n : C1JetTerm).eval k l = n := by
  change C (((n:ℚ):ℝ)) = _
  simp

@[simp] theorem eval_zero (k l : ℝ) : (0 : C1JetTerm).eval k l = 0 := by
  change C (((0:ℚ):ℝ)) = 0
  norm_num

@[simp] theorem eval_pow (k l : ℝ) (A : C1JetTerm) (n : ℕ) :
    (A^n).eval k l = A.eval k l ^ n := by
  induction n with
  | zero =>
    change C (((1:ℚ):ℝ)) = A.eval k l ^ (0:ℕ)
    norm_num
  | succ n ih =>
    change (A^n * A).eval k l = _
    rw [eval_mul,ih,pow_succ]

/-- Extract a single requested coefficient, never expanding beyond its
componentwise exponent bounds. -/
def coeff : C1JetTerm → C1Powers → Expr
  | .const a, e => if e = 0 then a else 0
  | .var i, e => if e = fun j => if j = i then 1 else 0 then 1 else 0
  | .scale a A, e => c1ExprTimes a (A.coeff e)
  | .add A B, e => c1ExprPlus (A.coeff e) (B.coeff e)
  | .mul A B, e => c1ExprFold ((c1PowerList e).map fun u => c1ExprTimes (A.coeff u) (B.coeff (e-u)))

/-- The kernel-usable coefficient expression is exactly the coefficient of
the real multivariate polynomial, not a numerical finite difference. -/
theorem coeff_eval (k l : ℝ) (J : C1JetTerm) (e : C1Powers) :
    (J.coeff e).eval k l = (J.eval k l).coeff (c1PowerFinsupp e) := by
  induction J generalizing e with
  | const a =>
    have he : c1PowerFinsupp e = 0 ↔ e = 0 := by rw [←c1PowerFinsupp_zero]; exact Finsupp.equivFunOnFinite.symm.injective.eq_iff
    simp only [coeff,eval_const,coeff_C,eq_comm (a := (0 : Fin 4 →₀ ℕ)),he]
    split <;> norm_num [Expr.eval]
  | var i =>
    have he : c1PowerFinsupp e = Finsupp.single i 1 ↔ e = fun j => if j = i then 1 else 0 := by
      rw [←c1PowerFinsupp_single]
      exact Finsupp.equivFunOnFinite.symm.injective.eq_iff
    simp only [coeff,eval_var,MvPolynomial.coeff_X,eq_comm (a := Finsupp.single i 1),he]
    split <;> norm_num [Expr.eval]
  | add A B ha hb =>
    simp [coeff,eval,c1_expr_plus,ha,hb]
  | scale a A ha =>
    simp [coeff,eval,c1_expr_times,ha]
  | mul A B ha hb =>
    rw [coeff,c1_expr_fold,eval,c1_power_convolution,List.map_map]
    rw [Finset.sum_list_map_count, c1_power_list_finset]
    apply Finset.sum_congr rfl
    intro u hu
    have hm : u ∈ c1PowerList e := List.mem_toFinset.mp (c1_power_list_finset e ▸ hu)
    rw [List.count_eq_one_of_mem (c1_power_list_nodup _) hm,one_nsmul]
    simp only [Function.comp_apply,c1_expr_times,ha,hb]

/-- Read an entry from a table aligned with the finite rectangle index. -/
def lookupCoeff (indices : List C1Powers) (tab : List Expr) (u : C1Powers) : Expr :=
  (tab[indices.idxOf u]?).getD 0

private theorem lookup_map (xs : List C1Powers) (f : C1Powers → Expr) {u : C1Powers}
    (hu : u ∈ xs) : lookupCoeff xs (xs.map f) u = f u := by
  rw [lookupCoeff,List.getElem?_map,List.getElem?_idxOf hu]
  rfl

private theorem list_mem_iff (u cap : C1Powers) : u ∈ c1PowerList cap ↔ u ≤ cap := by
  rw [←List.mem_toFinset,c1_power_list_finset,mem_c1PowerRange]
  rfl

/-- Bottom-up, memoized coefficient calculation over a fixed componentwise
rectangle. Convolutions only read already computed child entries. -/
def coeffTable (cap : C1Powers) : C1JetTerm → List Expr
  | .const a => (c1PowerList cap).map fun e => if e = 0 then a else 0
  | .var i => (c1PowerList cap).map fun e => if e = fun j => if j = i then 1 else 0 then 1 else 0
  | .add A B =>
    let xs := c1PowerList cap
    let as := coeffTable cap A
    let bs := coeffTable cap B
    xs.map fun e => c1ExprPlus (lookupCoeff xs as e) (lookupCoeff xs bs e)
  | .scale a A => (coeffTable cap A).map (c1ExprTimes a)
  | .mul A B =>
    let xs := c1PowerList cap
    let as := coeffTable cap A
    let bs := coeffTable cap B
    xs.map fun e => c1ExprFold ((c1PowerList e).map fun u =>
      c1ExprTimes (lookupCoeff xs as u) (lookupCoeff xs bs (e-u)))

theorem coeff_table_eq (J : C1JetTerm) (cap : C1Powers) :
    J.coeffTable cap = (c1PowerList cap).map J.coeff := by
  induction J with
  | const _ => rfl
  | var _ => rfl
  | scale a A ih => simp only [coeffTable,ih,List.map_map,Function.comp_def,coeff]
  | add A B ha hb =>
    rw [coeffTable,ha,hb]
    apply List.map_congr_left
    intro e he
    rw [lookup_map _ _ he,lookup_map _ _ he]
    rfl
  | mul A B ha hb =>
    rw [coeffTable,ha,hb]
    apply List.map_congr_left
    intro e he
    rw [coeff]
    congr 1
    apply List.map_congr_left
    intro u hu
    have hle := (list_mem_iff _ _).mp he
    have h₁ := (list_mem_iff _ _).mpr (((list_mem_iff _ _).mp hu).trans hle)
    have h₂ : e-u ∈ c1PowerList cap :=
      (list_mem_iff _ _).mpr (fun j => (Nat.sub_le (e j) (u j)).trans (hle j))
    rw [lookup_map _ _ h₁,lookup_map _ _ h₂]

def memoCoeff (J : C1JetTerm) (e : C1Powers) : Expr :=
  lookupCoeff (c1PowerList e) (J.coeffTable e) e

theorem memo_coeff_eq (J : C1JetTerm) (e : C1Powers) : J.memoCoeff e = J.coeff e := by
  rw [memoCoeff,coeff_table_eq,lookup_map]
  exact (list_mem_iff _ _).mpr le_rfl

end C1JetTerm

noncomputable section
private theorem expr_eval_div (k l : ℝ) (a b : Expr) :
    (a / b).eval k l = a.eval k l / b.eval k l := by
  rw [div_eq_mul_inv]; rfl

private theorem expr_eval_inv (k l : ℝ) (a : Expr) :
    (.inv a : Expr).eval k l = (a.eval k l)⁻¹ := rfl

open C1JetTerm in
/-- The fixed-impulse radicand increment, with its constant term cancelled
symbolically before the interval coefficients are constructed. -/
def c1RadTerm (m k l : Expr) : C1JetTerm :=
  let a := (m+2)/(m+3)
  let b := -m/(m+3)
  let c := 3*m/(m+3)
  let x := var 0
  let u := var 1
  let y := var 2
  let v := var 3
  const (.lit (-1/2)) *
    (const a*(x^2+y^2-const (2*k)*y) +
      const (2*b)*(x*u+y*v+const l*y-const k*v) +
      const c*(u^2+v^2+const (2*l)*v))

private theorem c1_rad_term_eval (k l : ℝ) (m : Expr) :
    (c1RadTerm m .k .l).eval k l = c1RadDeltaMV (m.eval k l) k l := by
  simp only [c1RadTerm,c1RadDeltaMV,C1JetTerm.eval_mul,C1JetTerm.eval_add,C1JetTerm.eval_sub,
    C1JetTerm.eval_pow,C1JetTerm.eval_const,C1JetTerm.eval_var,Expr.eval_mul,Expr.eval_add,
    expr_eval_div,Expr.eval_neg,Expr.eval_ofNat,Expr.eval,gaugeImpulseShape,
    Nat.cast_ofNat,map_add,map_sub,map_mul,map_pow,map_neg,map_zero,map_ofNat]
  norm_num
  simp only [show (C (2:ℝ) : C1Poly) = 2 from map_ofNat _ 2]
  ring

open C1JetTerm in
/-- Increment of the normalized half width: it has no constant term. -/
def c1WidthDeltaTerm (m k l : Expr) : C1JetTerm :=
  let A := c1RadTerm m k l
  const (.lit (1/2))*A - const (.lit (1/8))*A^2 + const (.lit (1/16))*A^3 -
    const (.lit (5/128))*A^4

private theorem c1_width_delta_term_eval (k l : ℝ) (m : Expr) :
    (c1WidthDeltaTerm m .k .l).eval k l = c1WidthMV (m.eval k l) k l - 1 := by
  simp only [c1WidthDeltaTerm,c1WidthMV,C1JetTerm.eval_mul,C1JetTerm.eval_add,C1JetTerm.eval_sub,
    C1JetTerm.eval_pow,C1JetTerm.eval_const,c1_rad_term_eval,Expr.eval,Rat.cast_div,
    Rat.cast_ofNat,map_one]
  ring

def c1AnchorExpr (k l : Expr) : Fin 4 → Expr × Expr :=
  ![(-1,0),(1,0),(0,-k),(0,l)]

private theorem c1_anchor_expr_eval (k l : ℝ) (i : Fin 4) :
    (((c1AnchorExpr .k .l i).1).eval k l, ((c1AnchorExpr .k .l i).2).eval k l) = kite k l i := by
  fin_cases i <;> norm_num [c1AnchorExpr,kite,Expr.eval]

open C1JetTerm in
def c1OffsetTerm (m k l : Expr) : Fin 4 → C1JetTerm × C1JetTerm :=
  let Q := c1WidthDeltaTerm m k l
  ![(-Q,0),(Q,0),(var 0,var 2),(var 1,var 3)]

private theorem c1_position_offset_eval (k l : ℝ) (m : Expr) (i : Fin 4) :
    (C (kite k l i).1 + (c1OffsetTerm m .k .l i).1.eval k l,
     C (kite k l i).2 + (c1OffsetTerm m .k .l i).2.eval k l) =
       c1PositionMV (m.eval k l) k l i := by
  have h0 : (0 : C1JetTerm).eval k l = 0 := by norm_num [C1JetTerm.eval_zero]
  fin_cases i <;> simp [c1OffsetTerm,kite,c1PositionMV,c1_width_delta_term_eval,h0] <;> ring

open C1JetTerm in
/-- Exact logarithmic input with the constant of squared distance
cancelled algebraically, not by interval subtraction. -/
def c1ScaledDistDeltaTerm (m k l : Expr) (i j : Fin 4) : C1JetTerm :=
  let A := c1AnchorExpr k l i
  let B := c1AnchorExpr k l j
  let x := A.1-B.1
  let y := A.2-B.2
  let U := c1OffsetTerm m k l i
  let V := c1OffsetTerm m k l j
  let u := U.1-V.1
  let v := U.2-V.2
  const (.inv (x^ (2:ℕ) + y^ (2:ℕ))) * (const (2*x)*u + u^2 + const (2*y)*v + v^2)

theorem c1_scaled_dist_delta_eval (k l : ℝ) (m : Expr) (i j : Fin 4) :
    (c1ScaledDistDeltaTerm m .k .l i j).eval k l =
      C (distanceSq (kite k l) i j)⁻¹ *
        (c1DistanceMV (m.eval k l) k l i j - C (distanceSq (kite k l) i j)) := by
  have hxi (a : Fin 4) := congrArg Prod.fst (c1_anchor_expr_eval k l a)
  have hyi (a : Fin 4) := congrArg Prod.snd (c1_anchor_expr_eval k l a)
  have hxo (a : Fin 4) := (congrArg Prod.fst (c1_position_offset_eval k l m a)).symm
  have hyo (a : Fin 4) := (congrArg Prod.snd (c1_position_offset_eval k l m a)).symm
  simp only [Prod.fst,Prod.snd] at hxi hyi hxo hyo
  simp only [c1ScaledDistDeltaTerm,C1JetTerm.eval_mul,C1JetTerm.eval_add,C1JetTerm.eval_sub,
    C1JetTerm.eval_pow,C1JetTerm.eval_const,expr_eval_inv,Expr.eval_add,Expr.eval_sub,Expr.eval_mul,
    Expr.eval_pow,Expr.eval_ofNat,Nat.cast_ofNat,hxi,hyi,c1DistanceMV,distanceSq,hxo,hyo]
  simp only [map_add, map_pow, map_mul, map_sub]
  norm_num [Expr.eval]
  simp only [show (C (2:ℝ) : C1Poly) = 2 from map_ofNat _ 2]
  ring <;> simp only [true_or]

open C1JetTerm in
def c1LogFreeDistanceTerm (m k l : Expr) (i j : Fin 4) : C1JetTerm :=
  if i = j then 0 else
    let B := c1ScaledDistDeltaTerm m k l i j
    B - const (.lit (1/2))*B^2 + const (.lit (1/3))*B^3 - const (.lit (1/4))*B^4

theorem c1_log_free_dist_term_eval (k l : ℝ) (m : Expr) (i j : Fin 4) :
    (c1LogFreeDistanceTerm m .k .l i j).eval k l =
      c1LogFreeDistance (m.eval k l) k l i j := by
  by_cases h : i = j
  · norm_num [c1LogFreeDistanceTerm,c1LogFreeDistance,h,C1JetTerm.eval_zero]
  · simp only [c1LogFreeDistanceTerm,c1LogFreeDistance,ite_eq_right h,C1JetTerm.eval_sub,
      C1JetTerm.eval_add,C1JetTerm.eval_mul,C1JetTerm.eval_pow,C1JetTerm.eval_const,
      c1_scaled_dist_delta_eval,Expr.eval,Rat.cast_div,Rat.cast_ofNat]
    norm_num

end

def c1JetSum (xs : List C1JetTerm) : C1JetTerm := xs.foldr (·+·) 0

private theorem c1_jet_sum_list_eval (k l : ℝ) (xs : List C1JetTerm) :
    (c1JetSum xs).eval k l = (xs.map (C1JetTerm.eval k l)).sum := by
  induction xs with
  | nil => norm_num [c1JetSum,C1JetTerm.eval_zero]
  | cons a as ih =>
    simp only [c1JetSum,List.foldr_cons,C1JetTerm.eval_add,List.map_cons,List.sum_cons] at *
    rw [ih]

private theorem c1_jet_sum_eval {n : ℕ} (k l : ℝ) (f : Fin n → C1JetTerm) :
    (c1JetSum (List.ofFn f)).eval k l = ∑ i, (f i).eval k l := by
  rw [c1_jet_sum_list_eval,List.map_ofFn,List.sum_ofFn]
  rfl

def c1CirculationTerm (m : Expr) (i : Fin 4) : Expr :=
  if i = 3 then m else 1

private theorem c1_circulation_term_eval (k l : ℝ) (m : Expr) (i : Fin 4) :
    (c1CirculationTerm m i).eval k l = fourCirculations (m.eval k l) i := by
  by_cases h : i = 3 <;> simp [c1CirculationTerm,fourCirculations,h,Expr.eval]

open C1JetTerm in
/-- The positive-degree energy jet can now be evaluated in the exact
rational expression language, with all physical circulations substituted. -/
def c1EnergyTerm : C1JetTerm :=
  let m := c1CirculationExpr .k .l
  const (.lit (-1/4)) * c1JetSum (List.ofFn fun i : Fin 4 => c1JetSum
    (List.ofFn fun j : Fin 4 => const (c1CirculationTerm m i * c1CirculationTerm m j) *
      c1LogFreeDistanceTerm m .k .l i j))

theorem c1_energy_term_eval (k l : ℝ) :
    c1EnergyTerm.eval k l = c1LogFreeEnergy (kiteCirculation k l) k l := by
  simp only [c1EnergyTerm,c1LogFreeEnergy,C1JetTerm.eval_mul,C1JetTerm.eval_const,
    c1_jet_sum_eval,Expr.eval_mul,c1_circulation_term_eval,c1_log_free_dist_term_eval,
    c1CirculationExpr_eval,Expr.eval,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
  norm_num

/-- Exact expression for each degree-three coefficient in the physical
homological equation; the fourth-degree inputs use the same compiler. -/
def c1CubicRhsExpr (i : Fin 10) : Expr :=
  c1EnergyTerm.memoCoeff (fun j => (c1CubicEven i j).val)

theorem c1_cubic_rhs_expr_eval (k l : ℝ) (i : Fin 10) :
    (c1CubicRhsExpr i).eval k l = c1CubicRhsLogFree k l i := by
  have he : c1PowerFinsupp (fun j => (c1CubicEven i j).val) = c1CubicExponent (c1CubicEven i) := by
    ext j; simp [c1PowerFinsupp_apply,c1CubicExponent]
  have hd : (c1CubicExponent (c1CubicEven i)).degree = 3 := by
    rw [←he,Finsupp.degree_apply]
    change Finsupp.sum (c1PowerFinsupp _) (fun _ (n : ℕ) => n) = 3
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [c1PowerFinsupp_apply]
    fin_cases i <;> rfl
  rw [c1CubicRhsExpr,C1JetTerm.memo_coeff_eq,C1JetTerm.coeff_eval,c1_energy_term_eval,he,c1CubicRhsLogFree,
    coeff_homogeneousComponent,ite_eq_left hd]


private theorem c1_expr_fold_fin (k l : ℝ) {n : ℕ} (f : Fin n → Expr) :
    (c1ExprFold (List.ofFn f)).eval k l = ∑ i, (f i).eval k l := by
  rw [c1_expr_fold,List.map_ofFn,List.sum_ofFn]
  rfl

def c1UnpreconditionedResidualExpr (i : Fin 10) : Expr :=
  c1CubicRhsExpr i -
    c1ExprFold (List.ofFn fun j => c1ExprTimes (c1PhysicalCubicExpr i j) (.lit (c1HopfCubicCenterQ j)))

theorem c1_unpreconditioned_residual_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (i : Fin 10) :
    (c1UnpreconditionedResidualExpr i).eval k l =
      (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter) i := by
  simp only [c1UnpreconditionedResidualExpr,Expr.eval_sub,c1_expr_fold_fin,
    c1_cubic_rhs_expr_eval,c1_expr_times,c1_physical_cubic_expr_eval hz,Expr.eval,
    c1HopfCubicCenter,Pi.sub_apply,Matrix.mulVec,dotProduct]

/-- This expression is the actual preconditioned cubic residual. A checker
can enclose its ten entries without assuming closeness of the candidate. -/
def c1HopfResidualExpr (i : Fin 10) : Expr :=
  c1ExprFold (List.ofFn fun j => c1ExprTimes (.lit (c1HopfPreconditionerQ i j))
    (c1UnpreconditionedResidualExpr j))

theorem c1_hopf_residual_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (i : Fin 10) :
    (c1HopfResidualExpr i).eval k l =
      (c1HopfPreconditioner *ᵥ
        (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter)) i := by
  simp only [c1HopfResidualExpr,c1_expr_fold_fin,c1_expr_times,c1_unpreconditioned_residual_expr_eval hz,
    Expr.eval,c1HopfPreconditioner,Matrix.of_apply,Matrix.mulVec,dotProduct]

/-- General fourth-order input equivalence for subsequent quartic averaging. -/
theorem c1_quartic_rhs_expr_eval (k l : ℝ) (e : C1Powers) (he : (c1PowerFinsupp e).degree = 4) :
    (c1EnergyTerm.memoCoeff e).eval k l =
      (c1EnergyHomogeneous (kiteCirculation k l) k l 4).coeff (c1PowerFinsupp e) := by
  rw [C1JetTerm.memo_coeff_eq,C1JetTerm.coeff_eval,c1_energy_term_eval,c1_energy_homogeneous_log_free _ _ _ (by decide : 0 < 4),
    coeff_homogeneousComponent,ite_eq_left he]


/-- Test a residual entry on the full Hopf bracket with one rounded
evaluation. A pole or an endpoint outside the tolerance causes failure. -/
def c1ResidualEntryPassed (i : Fin 10) : Bool :=
  match (c1HopfResidualExpr i).encloseRounded hopfWindowK hopfWindowL with
  | none => false
  | some r => decide (-(1/1000000000 : ℚ) ≤ r.lo ∧ r.hi ≤ (1/1000000000 : ℚ))

theorem c1_hopf_residual_entry_of_check {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) (i : Fin 10)
    (hcheck : c1ResidualEntryPassed i = true) :
    |(c1HopfPreconditioner *ᵥ
      (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter)) i| ≤
      (1/1000000000 : ℝ) := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hK := c1_root_in_hopf_window hk hwin hF
  rw [←c1_hopf_residual_expr_eval hz]
  cases he : (c1HopfResidualExpr i).encloseRounded hopfWindowK hopfWindowL with
  | none => simp [c1ResidualEntryPassed,he] at hcheck
  | some r =>
    have ht : -(1/1000000000 : ℚ) ≤ r.lo ∧ r.hi ≤ (1/1000000000 : ℚ) := by
      simpa [c1ResidualEntryPassed,he] using hcheck
    have hr := Expr.encloseRounded_sound hK hwin he
    have hlo : -(1/1000000000 : ℝ) ≤ (r.lo : ℝ) := by
      simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr ht.1
    have hhi : (r.hi : ℝ) ≤ (1/1000000000 : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr ht.2
    exact abs_le.mpr ⟨hlo.trans hr.1,hr.2.trans hhi⟩


set_option maxRecDepth 100000 in
private theorem c1_hopf_preconditioner_rat_row :
    ∀ i : Fin 10, (List.ofFn (fun j => |c1HopfPreconditionerQ i j|)).sum ≤ (6 : ℚ) := by
  decide +kernel

theorem c1_hopf_preconditioner_abs_row (i : Fin 10) :
    (∑ j, |c1HopfPreconditioner i j|) ≤ (6 : ℝ) := by
  have h := c1_hopf_preconditioner_rat_row i
  rw [List.sum_ofFn] at h
  simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_ofNat,c1HopfPreconditioner,Matrix.of_apply] using
    (Rat.cast_le (K := ℝ)).mpr h

/-- Ten small unpreconditioned bounds suffice too. This avoids rechecking a
single physical energy coefficient in each preconditioned row. -/
theorem c1_hopf_residual_of_raw_bound (k l : ℝ)
    (h : ∀ j, |(c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter) j| ≤
      (1/10000000000 : ℝ)) (i : Fin 10) :
    |(c1HopfPreconditioner *ᵥ
      (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter)) i| ≤
      (1/1000000000 : ℝ) := by
  let r := c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter
  have hr : ‖r‖ ≤ (1/10000000000 : ℝ) :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun j => by simpa only [Real.norm_eq_abs] using h j)
  have hh := c1_mulVec_norm_of_rows c1HopfPreconditioner (by norm_num)
    c1_hopf_preconditioner_abs_row r
  have hi : |(c1HopfPreconditioner *ᵥ r) i| ≤ ‖c1HopfPreconditioner *ᵥ r‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (c1HopfPreconditioner *ᵥ r) i
  exact hi.trans (hh.trans ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans (by norm_num)))

end KiteDynamics

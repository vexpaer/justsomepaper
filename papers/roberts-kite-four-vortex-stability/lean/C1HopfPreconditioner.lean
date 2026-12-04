module

public import C1HopfCoefficientCertificate

@[expose] public section
namespace KiteDynamics
open Matrix Finset C1Intervals MvPolynomial
open scoped BigOperators

def c1ExprListSum (xs : List Expr) : Expr := xs.foldr (·+·) 0

private theorem c1_expr_list_sum_eval (k l : ℝ) (xs : List Expr) :
    (c1ExprListSum xs).eval k l = (xs.map (Expr.eval k l)).sum := by
  induction xs with
  | nil => norm_num [c1ExprListSum,Expr.eval]
  | cons x xs ih => simp only [c1ExprListSum,List.foldr_cons,Expr.eval_add,List.map_cons,List.sum_cons] at ih ⊢
                    rw [ih]

private theorem c1_expr_sum_eval {n : ℕ} (k l : ℝ) (f : Fin n → Expr) :
    (c1ExprListSum (List.ofFn f)).eval k l = ∑ i, (f i).eval k l := by
  rw [c1_expr_list_sum_eval,List.map_ofFn,List.sum_ofFn]
  rfl

/-- The homological block in the exact monomial order, with expression entries. -/
def c1CubicExprTable (a b c d e f g h : Expr) : List (List Expr) :=
  [
    [d,0,0,0,b,0,0,0,0,0],
    [c,d,0,0,a,b,0,0,0,0],
    [0,c,d,0,0,a,b,0,0,0],
    [0,0,c,0,0,0,a,0,0,0],
    [2*h,f,0,3*d,0,0,0,b,0,0],
    [0,h,2*f,3*c,0,0,0,a,0,0],
    [2*g,e,0,0,2*h,f,0,2*d,2*b,0],
    [0,g,2*e,0,0,h,2*f,2*c,2*a,0],
    [0,0,0,0,2*g,e,0,0,d,3*b],
    [0,0,0,0,0,g,2*e,0,c,3*a]]

/-- Candidate rational preconditioner; its quality is checked below, not assumed. -/
def c1HopfPreconditionerQ : Matrix (Fin 10) (Fin 10) ℚ :=
    !![(11003763559273437/10000000000000000), (-83865395060849/5000000000000000), (-14282522664669/10000000000000000), (52226795693/200000000000000), (-231754798522397/10000000000000000), (-1016864075440231/10000000000000000), (108780412480899/1250000000000000), (-3004926419963/1000000000000000), (-8714461427123/1250000000000000), (2034682013243/5000000000000000);
    (-635578072374571/2500000000000000), (8261208858768389/10000000000000000), (-326644718304449/5000000000000000), (24256715203253/10000000000000000), (-2011438017165353/5000000000000000), (-4412765286136053/2500000000000000), (14975394560754629/10000000000000000), (-34203905684143/312500000000000), (2314311710137/31250000000000), (-540353348171/125000000000000);
    (-940638217515747/10000000000000000), (-3803735776859/156250000000000), (4148825131405171/10000000000000000), (-500819935372247/5000000000000000), (-899250597713251/10000000000000000), (-1972808402377889/5000000000000000), (71232059548793/625000000000000), (-4965884770399971/5000000000000000), (662980871636697/200000000000000), (-967468892028087/5000000000000000);
    (337187530497953/1000000000000000), (-132573469882461/10000000000000000), (322927269729/1250000000000000), (87780260697/2000000000000000), (3685425148223517/10000000000000000), (-176237341837211/5000000000000000), (117034785421827/10000000000000000), (511959293549/10000000000000000), (-12337556015377/5000000000000000), (720153606789/5000000000000000);
    (2953624888080789/10000000000000000), (13503118892063/80000000000000), (28745259215627/2000000000000000), (-26278144544987/10000000000000000), (2332169153307723/10000000000000000), (10232793646424967/10000000000000000), (-1094666967370367/1250000000000000), (302388418676903/10000000000000000), (701555204297081/10000000000000000), (-20475186094653/5000000000000000);
    (219525780218791/10000000000000000), (1250849434581873/10000000000000000), (509882128888821/1250000000000000), (3313821216649/156250000000000), (-3315929539753/10000000000000000), (-14549211697723/10000000000000000), (331609618314559/2500000000000000), (5764914664186169/10000000000000000), (-1226958961999143/625000000000000), (572949080524169/5000000000000000);
    (-62963051679789/5000000000000000), (-32589932455301/10000000000000000), (277707928824079/5000000000000000), (162545627077299/250000000000000), (-15048177078759/1250000000000000), (-264105869993873/5000000000000000), (9536052784403/625000000000000), (-5193735314697/39062500000000), (887552687234381/2000000000000000), (-259036014965373/10000000000000000);
    (667162126159711/10000000000000000), (1095498086439423/5000000000000000), (-191062036992251/10000000000000000), (10311130095049/10000000000000000), (390887696571841/10000000000000000), (1715087060590349/10000000000000000), (4109619569870093/10000000000000000), (-52368096054423/2000000000000000), (28822119689/3906250000000), (-43068712121/100000000000000);
    (-56219309116727/10000000000000000), (22254321740759/625000000000000), (1383731254950417/10000000000000000), (-9359223628343/500000000000000), (-1047302321149/100000000000000), (-459521922864809/10000000000000000), (860425084373799/10000000000000000), (1018085536945709/5000000000000000), (206914148251813/500000000000000), (-241555085907593/10000000000000000);
    (-259498120931/125000000000000), (22104787467/39062500000000), (118968213814237/10000000000000000), (880733787783733/10000000000000000), (-21138341907861/10000000000000000), (-92748114116823/10000000000000000), (53165088173087/10000000000000000), (-58870298366007/5000000000000000), (44135871916523/500000000000000), (2160447589112407/10000000000000000)]

/-- Candidate centers of the odd cubic coefficients (not yet a residual bound). -/
def c1HopfCubicCenterQ : Fin 10 → ℚ :=
  ![(853885413509/250000000000000), (377857929109787/10000000000000000), (-101007055176527/5000000000000000), (4839645168711/500000000000000), (2730463595629/500000000000000), (-48521248380749/500000000000000), (-397080814777339/1250000000000000), (71649059537633/5000000000000000), (-24815991956899/1000000000000000), (-107602732439523/2000000000000000)]

def c1PhysicalCubicExpr (i j : Fin 10) : Expr :=
  let A := c1LinearizationExpr .k .l
  let E := c1CubicExprTable (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 0) (A 2 1) (A 3 0) (A 3 1)
  ((E[i.val]?).getD [])[j.val]?.getD 0

private theorem c1_sparse_expr_eval (k l : ℝ) (a b c d e f g h : Expr) (i j : Fin 10) :
    let E := c1CubicExprTable a b c d e f g h
    (((E[i.val]?).getD [])[j.val]?.getD 0).eval k l =
      c1CubicBlockMatrix (a.eval k l) (b.eval k l) (c.eval k l) (d.eval k l)
        (e.eval k l) (f.eval k l) (g.eval k l) (h.eval k l) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [c1CubicExprTable,c1CubicBlockMatrix,c1CubicSparse,c1CubicSparseList,getSparse,
      Expr.eval_mul,Expr.eval,Matrix.of_apply]

/-- Exact agreement of every symbolic entry with the real operator already
proved to govern the physical cubic generator. -/
theorem c1_physical_cubic_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l))
    (i j : Fin 10) :
    (c1PhysicalCubicExpr i j).eval k l = c1PhysicalCubicMatrix k l i j := by
  let A := c1PhysicalMatrix k l
  let E := c1LinearizationExpr .k .l
  have ha (u v : Fin 4) : A u v = (E u v).eval k l := c1_physical_matrix_eq k l hz u v
  have hA : A = (fun u v => c1OffDiagonal (A 0 2) (A 0 3) (A 1 2) (A 1 3)
      (A 2 0) (A 2 1) (A 3 0) (A 3 1) u v) := by
    funext u v
    exact congrFun (congrFun (c1_physical_off_diagonal hz) u) v
  change (c1PhysicalCubicExpr i j).eval k l =
    (c1Homological A (monomial (c1CubicExponent (c1CubicOdd j)) 1)).coeff (c1CubicExponent (c1CubicEven i))
  conv_rhs => rw [hA]
  rw [c1_cubic_block_entry]
  simp only [ha]
  exact c1_sparse_expr_eval k l (E 0 2) (E 0 3) (E 1 2) (E 1 3) (E 2 0) (E 2 1)
    (E 3 0) (E 3 1) i j

def c1HopfDefectExpr (i j : Fin 10) : Expr :=
  Expr.lit (if i = j then 1 else 0) -
    c1ExprListSum (List.ofFn fun v => Expr.lit (c1HopfPreconditionerQ i v) * c1PhysicalCubicExpr v j)

noncomputable def c1HopfPreconditioner : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => (c1HopfPreconditionerQ i j : ℝ)

theorem c1_hopf_defect_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (i j : Fin 10) :
    (c1HopfDefectExpr i j).eval k l = (1-c1HopfPreconditioner*c1PhysicalCubicMatrix k l) i j := by
  simp only [c1HopfDefectExpr,Expr.eval_sub,c1_expr_sum_eval,
    c1_physical_cubic_expr_eval hz,Expr.eval,c1HopfPreconditioner,
    Matrix.of_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply]
  split <;> norm_num

def c1DefectEntryPassed (i j : Fin 10) : Bool :=
  let e := c1HopfDefectExpr i j
  let eps := Expr.lit (1/1000000000)
  certRoundedPos (eps-e) hopfWindowK hopfWindowL &&
    certRoundedPos (eps+e) hopfWindowK hopfWindowL

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_hopf_all_defect_entries_checked : ∀ i j : Fin 10, c1DefectEntryPassed i j = true := by
  decide +kernel

/-- A concrete uniform defect certificate on the entire physical Hopf box. -/
theorem c1_hopf_preconditioner_entry_bound {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) (i j : Fin 10) :
    |(1-c1HopfPreconditioner*c1PhysicalCubicMatrix k l) i j| < (1/1000000000 : ℝ) := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  rw [←c1_hopf_defect_expr_eval hz]
  have hh := c1_hopf_all_defect_entries_checked i j
  simp only [c1DefectEntryPassed,Bool.and_eq_true] at hh
  have hK := c1_root_in_hopf_window hk hwin hF
  have h₁ := certRoundedPos_sound hK hwin hh.1
  have h₂ := certRoundedPos_sound hK hwin hh.2
  simp only [Expr.eval_sub,Expr.eval,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂
  exact abs_lt.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem c1_hopf_preconditioner_rows_bound {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) (i : Fin 10) :
    (∑ j, |(1-c1HopfPreconditioner*c1PhysicalCubicMatrix k l) i j|) ≤ (1/100000000 : ℝ) := by
  calc
    _ ≤ ∑ _j : Fin 10, (1/1000000000 : ℝ) := sum_le_sum fun j _ =>
      (c1_hopf_preconditioner_entry_bound hk hl hwin hF i j).le
    _ = _ := by norm_num


noncomputable def c1HopfCubicCenter (i : Fin 10) : ℝ := c1HopfCubicCenterQ i

/-- For this concrete preconditioner all row defects are already discharged.
Only the exact energy residual remains to certify the ten coefficient boxes. -/
theorem c1_hopf_cubic_from_residual {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) {χ : C1Poly}
    (hχ : χ.IsHomogeneous 3) (hr : c1ReflectionSubst χ = -χ)
    (h : c1Bracket (kiteCirculation k l) χ (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3)
    (hres : ∀ i, |(c1HopfPreconditioner *ᵥ
      (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ c1HopfCubicCenter)) i| ≤
        (1/1000000000 : ℝ)) (i : Fin 10) :
    c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
      c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ) := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hmass := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm : kiteCirculation k l+3 ≠ 0 := by linarith only [hmass.1]
  have hm₀ : kiteCirculation k l ≠ 0 := by linarith only [hmass.2]
  have hh := c1_cubic_true_coefficient_enclosure hz hm hm₀ hχ hr h
    c1HopfPreconditioner c1HopfCubicCenter (by norm_num : (0:ℝ) ≤ 1/100000000)
    (by norm_num) (by norm_num) (c1_hopf_preconditioner_rows_bound hk hl hwin hF) hres i
  have he : (1/1000000000 : ℝ)/(1-1/100000000) ≤ 2/1000000000 := by norm_num
  exact ⟨(sub_le_sub_left he _).trans hh.1, by linarith only [hh.2,he]⟩

end KiteDynamics

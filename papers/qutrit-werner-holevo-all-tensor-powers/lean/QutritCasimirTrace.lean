import QutritTraceNorm

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Computational trace tensor on the unnormalized Hermitian basis.
The sparse table is certified against the actual matrix entries below. -/
def imagTraceTable : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => (-2)
  | 0, 2, 5 => (-1)
  | 0, 3, 4 => (1)
  | 0, 4, 3 => (-1)
  | 0, 5, 2 => (1)
  | 0, 6, 1 => (2)
  | 1, 0, 6 => (2)
  | 1, 2, 4 => (-1)
  | 1, 3, 5 => (-1)
  | 1, 4, 2 => (1)
  | 1, 5, 3 => (1)
  | 1, 6, 0 => (-2)
  | 2, 0, 5 => (1)
  | 2, 1, 4 => (1)
  | 2, 3, 6 => (-1)
  | 2, 3, 7 => (-3)
  | 2, 4, 1 => (-1)
  | 2, 5, 0 => (-1)
  | 2, 6, 3 => (1)
  | 2, 7, 3 => (3)
  | 3, 0, 4 => (-1)
  | 3, 1, 5 => (1)
  | 3, 2, 6 => (1)
  | 3, 2, 7 => (3)
  | 3, 4, 0 => (1)
  | 3, 5, 1 => (-1)
  | 3, 6, 2 => (-1)
  | 3, 7, 2 => (-3)
  | 4, 0, 3 => (1)
  | 4, 1, 2 => (-1)
  | 4, 2, 1 => (1)
  | 4, 3, 0 => (-1)
  | 4, 5, 6 => (1)
  | 4, 5, 7 => (-3)
  | 4, 6, 5 => (-1)
  | 4, 7, 5 => (3)
  | 5, 0, 2 => (-1)
  | 5, 1, 3 => (-1)
  | 5, 2, 0 => (1)
  | 5, 3, 1 => (1)
  | 5, 4, 6 => (-1)
  | 5, 4, 7 => (3)
  | 5, 6, 4 => (1)
  | 5, 7, 4 => (-3)
  | 6, 0, 1 => (-2)
  | 6, 1, 0 => (2)
  | 6, 2, 3 => (-1)
  | 6, 3, 2 => (1)
  | 6, 4, 5 => (1)
  | 6, 5, 4 => (-1)
  | 7, 2, 3 => (-3)
  | 7, 3, 2 => (3)
  | 7, 4, 5 => (-3)
  | 7, 5, 4 => (3)
  | _, _, _ => 0

def imagTraceRaw (i j k : ℕ) : ℤ :=
  sumN 3 (fun a => sumN 3 (fun b => sumN 3 (fun c =>
    (br i a b*br j b c-bi i a b*bi j b c)*bi k c a+
    (br i a b*bi j b c+bi i a b*br j b c)*br k c a)))

theorem imagTraceTable_correct (i j k : Fin 8) :
    imagTraceTable i.val j.val k.val=imagTraceRaw i.val j.val k.val := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem imagTraceTable_matrix (i j k : Fin 8) :
    ((imagTraceTable i.val j.val k.val:ℤ):ℝ)=
      (Matrix.trace (hermBasis i*hermBasis j*hermBasis k)).im := by
  rw [hTraceImZ_eq,imagTraceTable_correct]
  unfold imagTraceRaw hTraceImZ
  simp_rw [sumN_eq_sum_fin]

def symLeft (p : Fin 36) : Fin 8 :=
  ⟨(symPair p.val).1,by fin_cases p <;> decide⟩

def symRight (p : Fin 36) : Fin 8 :=
  ⟨(symPair p.val).2,by fin_cases p <;> decide⟩

/-- Six times the contraction of two raw imaginary trace tensors. -/
def traceKernel6 (a b c d : ℕ) : ℤ :=
  sumN 8 (fun k => (6/g k)*imagTraceTable a b k*imagTraceTable c d k)

def symTraceKernel6 (p q : ℕ) : ℤ :=
  let (a,c) := symPair p
  let (b,d) := symPair q
  traceKernel6 a b c d+
    (if a=c then 0 else traceKernel6 c b a d)+
    (if b=d then 0 else traceKernel6 a d c b)+
    (if a=c ∨ b=d then 0 else traceKernel6 c d a b)

/-- Exact coefficient bridge from the genuine imaginary trace kernel
to the already audited symmetric-square Casimir matrix. -/
theorem symTraceKernel6_certificate (p : Fin 36) :
    ∀ q : Fin 36, 4*symTraceKernel6 p.val q.val=
      3*gram36 p.val*K8 p.val q.val := by
  fin_cases p <;> decide

theorem six_div_weight (k : Fin 8) :
    (((6/g k.val:ℤ):ℝ))=6/(g k.val:ℝ) := by
  fin_cases k <;> norm_num [g]

noncomputable def traceKernel (a b c d : Fin 8) : ℝ :=
  ∑ k : Fin 8,
    (Matrix.trace (hermBasis a*hermBasis b*hermBasis k)).im*
    (Matrix.trace (hermBasis c*hermBasis d*hermBasis k)).im/(g k.val:ℝ)

theorem traceKernel6_real (a b c d : Fin 8) :
    (traceKernel6 a.val b.val c.val d.val:ℝ)=6*traceKernel a b c d := by
  unfold traceKernel6 traceKernel
  rw [sumN_eq_sum_fin]
  push_cast
  simp_rw [six_div_weight,imagTraceTable_matrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def symTraceKernel (p q : Fin 36) : ℝ :=
  let a := symLeft p
  let c := symRight p
  let b := symLeft q
  let d := symRight q
  traceKernel a b c d+
    (if a=c then 0 else traceKernel c b a d)+
    (if b=d then 0 else traceKernel a d c b)+
    (if a=c ∨ b=d then 0 else traceKernel c d a b)

theorem symTraceKernel6_real (p q : Fin 36) :
    (symTraceKernel6 p.val q.val:ℝ)=6*symTraceKernel p q := by
  change (↑(traceKernel6 (symLeft p).val (symLeft q).val (symRight p).val (symRight q).val+
    (if (symLeft p).val=(symRight p).val then 0 else
      traceKernel6 (symRight p).val (symLeft q).val (symLeft p).val (symRight q).val)+
    (if (symLeft q).val=(symRight q).val then 0 else
      traceKernel6 (symLeft p).val (symRight q).val (symRight p).val (symLeft q).val)+
    (if (symLeft p).val=(symRight p).val ∨ (symLeft q).val=(symRight q).val then 0 else
      traceKernel6 (symRight p).val (symRight q).val (symLeft p).val (symLeft q).val)):ℝ)=_
  unfold symTraceKernel
  dsimp only
  push_cast
  by_cases hp : symLeft p=symRight p <;> by_cases hq : symLeft q=symRight q
  all_goals
    have hp' : (symLeft p).val=(symRight p).val ↔ symLeft p=symRight p :=
      ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    have hq' : (symLeft q).val=(symRight q).val ↔ symLeft q=symRight q :=
      ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp only [hp',hq',hp,hq,if_true,if_false,true_or,false_or,or_true,or_false,
      Int.cast_zero,traceKernel6_real]
    ring

theorem symTraceKernel_eq_casimir (p q : Fin 36) :
    8*symTraceKernel p q=(gram36 p.val:ℝ)*(K8 p.val q.val:ℝ) := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (symTraceKernel6_certificate p q)
  push_cast at h
  rw [symTraceKernel6_real] at h
  linarith only [h]

/-- Actual imaginary trace tensor's symmetric-square quadratic
inequality, in rational Hermitian coordinates. Only metric trace zero
is required. -/
theorem actual_trace_casimir_bound (w : Fin 36 → ℝ)
    (horth : ∑ p : Fin 36, (metricWeight p.val:ℝ)*w p=0) :
    (∑ p : Fin 36,∑ q : Fin 36,symTraceKernel p q*w p*w q) ≤
      (3/4)*∑ p : Fin 36,(gram36 p.val:ℝ)*(w p)^2 := by
  have h := casimir_quadratic_bound w horth
  have he :
      8*(∑ p : Fin 36,∑ q : Fin 36,symTraceKernel p q*w p*w q)=
      ∑ p : Fin 36,∑ q : Fin 36,(gram36 p.val:ℝ)*w p*(K8 p.val q.val:ℝ)*w q := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    calc
      _ = (8*symTraceKernel p q)*w p*w q := by ring
      _ = _ := by rw [symTraceKernel_eq_casimir]; ring
  rw [← he] at h
  linarith only [h]

end QutritWernerHolevo

import QutritCasimirTrace

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The complete symmetric-pair enumeration, with no discarded
off-diagonal multiplicities. The function F need not be symmetric. -/
theorem symPair_sum (W F : Fin 8 → Fin 8 → ℝ)
    (hW : ∀ a c, W a c=W c a) :
    (∑ a : Fin 8,∑ c : Fin 8,W a c*F a c)=
      ∑ p : Fin 36,W (symLeft p) (symRight p)*
        (F (symLeft p) (symRight p)+
          if symLeft p=symRight p then 0 else F (symRight p) (symLeft p)) := by
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,symLeft,symRight,symPair]
  simp only [hW 1 0,
    hW 2 0,
    hW 2 1,
    hW 3 0,
    hW 3 1,
    hW 3 2,
    hW 4 0,
    hW 4 1,
    hW 4 2,
    hW 4 3,
    hW 5 0,
    hW 5 1,
    hW 5 2,
    hW 5 3,
    hW 5 4,
    hW 6 0,
    hW 6 1,
    hW 6 2,
    hW 6 3,
    hW 6 4,
    hW 6 5,
    hW 7 0,
    hW 7 1,
    hW 7 2,
    hW 7 3,
    hW 7 4,
    hW 7 5,
    hW 7 6]
  ring

theorem symPair_metric_trace (W : Fin 8 → Fin 8 → ℝ) :
    (∑ p : Fin 36,(metricWeight p.val:ℝ)*W (symLeft p) (symRight p))=
      ∑ a : Fin 8,(g a.val:ℝ)*W a a := by
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,metricWeight,g,symLeft,symRight,symPair]

theorem symPair_metric_norm (W : Fin 8 → Fin 8 → ℝ)
    (hW : ∀ a c, W a c=W c a) :
    (∑ p : Fin 36,(gram36 p.val:ℝ)*W (symLeft p) (symRight p)^2)=
      ∑ a : Fin 8,∑ c : Fin 8,(g a.val:ℝ)*(g c.val:ℝ)*(W a c)^2 := by
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,gram36,g,symLeft,symRight,symPair]
  simp only [hW 1 0,
    hW 2 0,
    hW 2 1,
    hW 3 0,
    hW 3 1,
    hW 3 2,
    hW 4 0,
    hW 4 1,
    hW 4 2,
    hW 4 3,
    hW 5 0,
    hW 5 1,
    hW 5 2,
    hW 5 3,
    hW 5 4,
    hW 6 0,
    hW 6 1,
    hW 6 2,
    hW 6 3,
    hW 6 4,
    hW 6 5,
    hW 7 0,
    hW 7 1,
    hW 7 2,
    hW 7 3,
    hW 7 4,
    hW 7 5,
    hW 7 6]
  ring

/-- Express the full four-index trace contraction in the 36 independent
symmetric coordinates. This is the missing dimensional bridge between
the raw coefficient certificate and a general symmetric matrix. -/
theorem symPair_trace_contraction (W : Fin 8 → Fin 8 → ℝ)
    (hW : ∀ a c, W a c=W c a) :
    (∑ a : Fin 8,∑ c : Fin 8,∑ b : Fin 8,∑ d : Fin 8,
      W a c*W b d*traceKernel a b c d)=
      ∑ p : Fin 36,∑ q : Fin 36,
        symTraceKernel p q*W (symLeft p) (symRight p)*W (symLeft q) (symRight q) := by
  let F : Fin 8 → Fin 8 → ℝ := fun a c =>
    ∑ b : Fin 8,∑ d : Fin 8,W b d*traceKernel a b c d
  have h1 : (∑ a : Fin 8,∑ c : Fin 8,∑ b : Fin 8,∑ d : Fin 8,
      W a c*W b d*traceKernel a b c d)=∑ a : Fin 8,∑ c : Fin 8,W a c*F a c := by
    simp only [F,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hF (a c : Fin 8) : F a c =
      ∑ q : Fin 36,W (symLeft q) (symRight q)*
        (traceKernel a (symLeft q) c (symRight q)+
          if symLeft q=symRight q then 0 else traceKernel a (symRight q) c (symLeft q)) :=
    symPair_sum W (fun b d => traceKernel a b c d) hW
  rw [h1,symPair_sum W F hW]
  simp_rw [hF]
  apply Finset.sum_congr rfl
  intro p _
  unfold symTraceKernel
  dsimp only
  by_cases hp : symLeft p=symRight p
  · simp only [hp,ite_true,add_zero,true_or,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : symLeft q=symRight q <;> simp only [hq,ite_true,ite_false,add_zero] <;> ring
  · simp only [hp,ite_false,false_or,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : symLeft q=symRight q <;> simp only [hq,ite_true,ite_false,add_zero] <;> ring

/-- Actual trace Casimir estimate for every symmetric real coefficient
matrix in the rational Hermitian coordinates, with metric trace zero. -/
theorem trace_casimir_full_matrix (W : Fin 8 → Fin 8 → ℝ)
    (hW : ∀ a c,W a c=W c a)
    (htrace : ∑ a : Fin 8,(g a.val:ℝ)*W a a=0) :
    (∑ a : Fin 8,∑ c : Fin 8,∑ b : Fin 8,∑ d : Fin 8,
      W a c*W b d*traceKernel a b c d)≤
      (3/4)*∑ a : Fin 8,∑ c : Fin 8,(g a.val:ℝ)*(g c.val:ℝ)*(W a c)^2 := by
  rw [symPair_trace_contraction W hW,← symPair_metric_norm W hW]
  exact actual_trace_casimir_bound (fun p => W (symLeft p) (symRight p))
    (by rw [symPair_metric_trace W]; exact htrace)

end QutritWernerHolevo

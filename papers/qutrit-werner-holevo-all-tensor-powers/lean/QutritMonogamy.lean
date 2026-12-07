import QutritCore

open scoped BigOperators Matrix
namespace QutritWernerHolevo

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-! An elementary Bell-fiber monogamy route. The weighted Cauchy-Schwarz
bound does not use quantum de Finetti or permutation symmetry. -/

def matchCount {k : ℕ} (s : Finset (Fin k)) (a : Fin 3) (b : QWord k) : ℝ :=
  ∑ i ∈ s, if b i=a then 1 else 0

theorem matchCount_nonneg {k : ℕ} (s : Finset (Fin k)) (a : Fin 3) (b : QWord k) :
    0 ≤ matchCount s a b := by
  apply Finset.sum_nonneg
  intro i hi
  split <;> norm_num

theorem matchCount_update_pos {k : ℕ} (s : Finset (Fin k))
    (j : Fin k) (hj : j ∈ s) (a : Fin 3) (b : QWord k) :
    0 < matchCount s a (Function.update b j a) := by
  have h := Finset.single_le_sum (f := fun i : Fin k =>
    if Function.update b j a i=a then (1:ℝ) else 0)
    (fun i hi => by split <;> norm_num) hj
  simp only [Function.update_self,if_true] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem matchCount_fiber_sum {k : ℕ} (s : Finset (Fin k)) (j : Fin k)
    (hj : j ∈ s) (b : QWord k) :
    (∑ a : Fin 3, matchCount s a (Function.update b j a)) = (s.card:ℝ)+2 := by
  unfold matchCount
  rw [Finset.sum_comm]
  have he (i : Fin k) :
      (∑ a : Fin 3, if Function.update b j a i=a then (1:ℝ) else 0) =
      1 + if i=j then 2 else 0 := by
    by_cases h : i=j
    · subst i
      norm_num
    · simp [Function.update_of_ne h,h,eq_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [hj]

abbrev BellRest {k : ℕ} (j : Fin k) := {b : QWord k // b j=0}

noncomputable def bellFiber {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (j : Fin k) (b : BellRest j) : ℂ :=
  ∑ a : Fin 3, X a (Function.update b.val j a)

theorem bell_fiber_bound {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (s : Finset (Fin k)) (j : Fin k) (hj : j ∈ s) (b : BellRest j) :
    ‖bellFiber X j b‖^2 ≤ ((s.card:ℝ)+2) *
      ∑ a : Fin 3, ‖X a (Function.update b.val j a)‖^2 /
        matchCount s a (Function.update b.val j a) := by
  have ht : ‖bellFiber X j b‖ ≤ ∑ a : Fin 3, ‖X a (Function.update b.val j a)‖ :=
    norm_sum_le _ _
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun a : Fin 3 => ‖X a (Function.update b.val j a)‖)
    (g := fun a => matchCount s a (Function.update b.val j a))
    (fun a _ => matchCount_update_pos s j hj a b.val)
  rw [matchCount_fiber_sum s j hj b.val] at hc
  have h := (div_le_iff₀ (by positivity : 0 < (s.card:ℝ)+2)).1 hc
  exact ht2.trans (by simpa [mul_comm] using h)

def bellRestEquiv {k : ℕ} (j : Fin k) (a : Fin 3) :
    BellRest j ≃ {b : QWord k // b j=a} where
  toFun b := ⟨Function.update b.val j a,Function.update_self _ _ _⟩
  invFun b := ⟨Function.update b.val j 0,Function.update_self _ _ _⟩
  left_inv b := by
    apply Subtype.ext
    simp only [Function.update_idem]
    exact Function.update_eq_self_iff.mpr b.property.symm
  right_inv b := by
    apply Subtype.ext
    simp only [Function.update_idem]
    exact Function.update_eq_self_iff.mpr b.property.symm

theorem bell_rest_reindex {k : ℕ} (j : Fin k) (a : Fin 3) (F : QWord k → ℝ) :
    (∑ b : BellRest j, F (Function.update b.val j a)) =
      ∑ b : QWord k, if b j=a then F b else 0 := by
  classical
  calc
    _ = ∑ b : {b : QWord k // b j=a}, F b.val := by
      exact Fintype.sum_equiv (bellRestEquiv j a) _ _ (fun _ => rfl)
    _ = ∑ b ∈ (Finset.univ.filter fun b : QWord k => b j=a), F b := by
      symm
      apply Finset.sum_subtype
      intro b
      simp
    _ = _ := by rw [Finset.sum_filter]

theorem match_count_cancel {k : ℕ} (s : Finset (Fin k)) (a : Fin 3)
    (b : QWord k) (r : ℝ) (hr : 0 ≤ r) :
    (∑ j ∈ s, if b j=a then r/matchCount s a b else 0) ≤ r := by
  have he : (∑ j ∈ s, if b j=a then r/matchCount s a b else 0) =
      matchCount s a b * (r/matchCount s a b) := by
    unfold matchCount
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp
  rw [he]
  by_cases h : matchCount s a b=0
  · simpa [h] using hr
  · rw [mul_comm,div_mul_cancel₀ _ h]

/-- For every subset of sites and every global complex vector X, the sum
of unnormalized Bell projection expectations is at most |s|+2 times
the squared global norm. This is the operator monogamy inequality. -/
theorem bell_monogamy_qutrit {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (s : Finset (Fin k)) :
    (∑ j ∈ s, ∑ b : BellRest j, ‖bellFiber X j b‖^2) ≤
      ((s.card:ℝ)+2)*(∑ a : Fin 3, ∑ b : QWord k, ‖X a b‖^2) := by
  classical
  let F : Fin 3 → QWord k → ℝ := fun a b =>
    ‖X a b‖^2 / matchCount s a b
  calc
    _ ≤ ∑ j ∈ s, ∑ b : BellRest j, ((s.card:ℝ)+2) *
        ∑ a : Fin 3, F a (Function.update b.val j a) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro b _
      exact bell_fiber_bound X s j hj b
    _ = ((s.card:ℝ)+2) * ∑ j ∈ s, ∑ a : Fin 3,
        ∑ b : BellRest j, F a (Function.update b.val j a) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ = ((s.card:ℝ)+2) * ∑ j ∈ s, ∑ a : Fin 3, ∑ b : QWord k,
        if b j=a then F a b else 0 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro a ha
      exact bell_rest_reindex j a (F a)
    _ = ((s.card:ℝ)+2) * ∑ a : Fin 3, ∑ b : QWord k,
        ∑ j ∈ s, if b j=a then F a b else 0 := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact match_count_cancel s a b _ (sq_nonneg _)


section FilteredBell

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frob_trace_complex (X : Matrix ι κ ℂ) :
    (Matrix.trace (X*Xᴴ)).re = ∑ i : ι, ∑ j : κ, ‖X i j‖^2 := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
  change Complex.reLm (∑ i : ι, ∑ j : κ, X i j * star (X i j)) = _
  simp only [map_sum,Complex.reLm_coe]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm]
  simp [Complex.mul_re,Complex.star_def,Complex.normSq_apply] <;> ring

end FilteredBell

/-- Filtering the reference factor by a unit bipartite tester has
squared norm exactly 1/3 if the reference marginal is maximally mixed. -/
theorem filtered_bell_norm {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hψ : ∑ a : Fin 3, ∑ b : Fin 3, ‖ψ a b‖^2=1) :
    (∑ a : Fin 3, ∑ b : QWord k, ‖(ψᴴ*Ψ) a b‖^2) = 1/3 := by
  have hp : (ψᴴ*Ψ)*(ψᴴ*Ψ)ᴴ = (1/3:ℂ) • (ψᴴ*ψ) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = ψᴴ*(Ψ*Ψᴴ)*ψ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hΨ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have ht : (Matrix.trace (ψᴴ*ψ)).re=1 := by
    rw [Matrix.trace_mul_comm,frob_trace_complex,hψ]
  rw [← frob_trace_complex,hp,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,ht]
  norm_num

/-- Squared contraction with the bipartite tester on reference and site j,
summing the complementary physical basis. This is the reduced-density
expectation expressed directly in amplitudes. -/
noncomputable def siteTester {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin k) : ℝ :=
  ∑ b : BellRest j, ‖bellFiber (ψᴴ*Ψ) j b‖^2

/-- The finite-subset reduction bound for actual encoded pure states. -/
theorem siteTester_sum_bound {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hψ : ∑ a : Fin 3, ∑ b : Fin 3, ‖ψ a b‖^2=1)
    (s : Finset (Fin k)) :
    (∑ j ∈ s, siteTester Ψ ψ j) ≤ ((s.card:ℝ)+2)/3 := by
  have h := bell_monogamy_qutrit (ψᴴ*Ψ) s
  rw [filtered_bell_norm Ψ ψ hΨ hψ] at h
  unfold siteTester
  linarith

/-- A finite family of testers cannot all detect a violation at every
site if the site count exceeds the explicit monogamy bound. -/
theorem finite_testers_good_site {k : ℕ} {ι : Type*} [Fintype ι]
    (f : Fin k → ι → ℝ) (e : ℝ) (he : 0 < e)
    (hmono : ∀ (s : Finset (Fin k)) (a : ι),
      (∑ j ∈ s, f j a) ≤ ((s.card:ℝ)+2)/3)
    (hlarge : (Fintype.card ι:ℝ)*(2/3) < (k:ℝ)*e) :
    ∃ j : Fin k, ∀ a : ι, f j a ≤ 1/3+e := by
  classical
  by_contra! h
  let I : Fin k → ι → ℝ := fun j a =>
    if 1/3+e < f j a then 1 else 0
  have hrow (j : Fin k) : 1 ≤ ∑ a : ι, I j a := by
    obtain ⟨a,ha⟩ := h j
    have hb := Finset.single_le_sum (f := I j)
      (fun b _ => by dsimp [I]; split <;> norm_num) (Finset.mem_univ a)
    have hI : I j a=1 := if_pos ha
    rw [hI] at hb
    exact hb
  have hcol (a : ι) : e*(∑ j : Fin k, I j a) ≤ 2/3 := by
    let s := Finset.univ.filter (fun j : Fin k => 1/3+e < f j a)
    have hc : (∑ j : Fin k, I j a) = (s.card:ℝ) := by
      calc
        _ = ∑ j ∈ s, (1:ℝ) := by simp [I,s,Finset.sum_filter]
        _ = _ := by simp
    have hlow : (s.card:ℝ)*(1/3+e) ≤ ∑ j ∈ s, f j a := by
      calc
        _ = ∑ j ∈ s, (1/3+e) := by simp [mul_add]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          exact (Finset.mem_filter.mp hj).2.le
    have hm := hmono s a
    rw [hc]
    nlinarith only [hlow,hm]
  have hK : (k:ℝ) ≤ ∑ j : Fin k, ∑ a : ι, I j a := by
    calc
      _ = ∑ j : Fin k, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hrow j)
  have hSum : e*(∑ a : ι, ∑ j : Fin k, I j a) ≤
      (Fintype.card ι:ℝ)*(2/3) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a : ι, (2/3:ℝ) := Finset.sum_le_sum (fun a _ => hcol a)
      _ = _ := by simp
  rw [Finset.sum_comm] at hSum
  have hh := mul_le_mul_of_nonneg_left hK he.le
  nlinarith only [hh,hSum,hlarge]


/-- Compactness converts the finite-witness monogamy estimate to a
uniform all-tester bound. The cardinality cutoff is independent of the
global state and site count. -/
theorem compact_testers_good_site {X : Type*} [MetricSpace X]
    (K : Set X) (hK : IsCompact K) (L e : ℝ) (hL : 0 ≤ L) (he : 0 < e) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ f : Fin k → X → ℝ,
      (∀ j x y, x ∈ K → y ∈ K → f j x ≤ f j y+L*dist x y) →
      (∀ (s : Finset (Fin k)) (a : X), a ∈ K →
        (∑ j ∈ s, f j a) ≤ ((s.card:ℝ)+2)/3) →
      ∃ j : Fin k, ∀ a ∈ K, f j a ≤ 1/3+e := by
  classical
  let r := e/(2*(L+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrEq : (L+1)*r=e/2 := by
    dsimp [r]
    have h : L+1 ≠ 0 := by linarith
    field_simp <;> ring
  have hLr : L*r ≤ e/2 := by nlinarith [hr.le]
  let U : K → Set X := fun a => Metric.ball a.val r
  have hcover : K ⊆ ⋃ a : K, U a := by
    intro x hx
    apply Set.mem_iUnion.mpr
    exact ⟨⟨x,hx⟩,by simpa [U] using hr⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨N,hN⟩ := exists_nat_gt ((s.card:ℝ)*(2/3)/(e/2))
  refine ⟨N,?_⟩
  intro k hk f hLip hmono
  have hlarge : (Fintype.card ↥s:ℝ)*(2/3) < (k:ℝ)*(e/2) := by
    have hn : ((s.card:ℝ)*(2/3)/(e/2)) < (k:ℝ) :=
      hN.trans_le (by exact_mod_cast hk)
    have h := (div_lt_iff₀ (by linarith : 0 < e/2)).mp hn
    simpa using h
  obtain ⟨j,hj⟩ := finite_testers_good_site
    (fun j (a : ↥s) => f j a.val.val) (e/2) (by linarith)
    (fun t a => hmono t a.val.val a.val.property) hlarge
  refine ⟨j,?_⟩
  intro x hx
  have hmem := hs hx
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨has,hxa⟩ := Set.mem_iUnion.mp ha
  have hclose : dist x a.val < r := hxa
  have hdelta : L*dist x a.val ≤ e/2 :=
    (mul_le_mul_of_nonneg_left hclose.le hL).trans hLr
  linarith [hLip j x a.val hx a.property,hj ⟨a,has⟩]

theorem filtered_bell_norm_general {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    (∑ a : Fin 3, ∑ b : QWord k, ‖(ψᴴ*Ψ) a b‖^2) =
      (∑ a : Fin 3, ∑ b : Fin 3, ‖ψ a b‖^2)/3 := by
  have hp : (ψᴴ*Ψ)*(ψᴴ*Ψ)ᴴ = (1/3:ℂ) • (ψᴴ*ψ) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = ψᴴ*(Ψ*Ψᴴ)*ψ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΨ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  rw [← frob_trace_complex,hp,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
    Matrix.trace_mul_comm ψᴴ ψ,frob_trace_complex]
  norm_num <;> ring

noncomputable def siteVec {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin k) : EuclideanSpace ℂ (BellRest j) :=
  WithLp.toLp 2 (fun b => bellFiber (ψᴴ*Ψ) j b)

theorem siteVec_normSq {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin k) : ‖siteVec Ψ ψ j‖^2=siteTester Ψ ψ j := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [siteVec,siteTester]

theorem siteVec_sub {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ φ : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin k) : siteVec Ψ (ψ-φ) j = siteVec Ψ ψ j-siteVec Ψ φ j := by
  ext b
  simp [siteVec,bellFiber,Matrix.conjTranspose_sub,Matrix.sub_mul,
    Matrix.sub_apply,Finset.sum_sub_distrib]

theorem siteTester_single_bound {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (ψ : Matrix (Fin 3) (Fin 3) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (j : Fin k) :
    siteTester Ψ ψ j ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖ψ a b‖^2 := by
  have h := bell_monogamy_qutrit (ψᴴ*Ψ) ({j}:Finset (Fin k))
  rw [filtered_bell_norm_general Ψ ψ hΨ] at h
  simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] at h
  unfold siteTester
  linarith

abbrev QTester := Fin 3 × Fin 3 → ℂ

def asTesterMatrix (x : QTester) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => x (a,b)

theorem testerMatrix_unit (x : QTester) (hx : vecSq x=1) :
    (∑ a : Fin 3, ∑ b : Fin 3, ‖asTesterMatrix x a b‖^2)=1 := by
  simpa [vecSq,Fintype.sum_prod_type,asTesterMatrix,Complex.sq_norm] using hx

theorem testerMatrix_diff_bound (x y : QTester) :
    (∑ a : Fin 3, ∑ b : Fin 3, ‖(asTesterMatrix x-asTesterMatrix y) a b‖^2) ≤
      9*(dist x y)^2 := by
  rw [dist_eq_norm]
  calc
    _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖x-y‖^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x-y) (a,b)) 2
    _ = _ := by simp <;> ring

theorem siteTester_lipschitz {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (j : Fin k) (x y : QTester) (hx : vecSq x=1) (hy : vecSq y=1) :
    siteTester Ψ (asTesterMatrix x) j ≤
      siteTester Ψ (asTesterMatrix y) j+6*dist x y := by
  let u := siteVec Ψ (asTesterMatrix x) j
  let v := siteVec Ψ (asTesterMatrix y) j
  have hu2 : ‖u‖^2 ≤ 1 := by
    dsimp [u]
    rw [siteVec_normSq]
    exact (siteTester_single_bound Ψ _ hΨ j).trans (testerMatrix_unit x hx).le
  have hv2 : ‖v‖^2 ≤ 1 := by
    dsimp [v]
    rw [siteVec_normSq]
    exact (siteTester_single_bound Ψ _ hΨ j).trans (testerMatrix_unit y hy).le
  have hu : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  have hdiff2 : ‖u-v‖^2 ≤ 9*(dist x y)^2 := by
    dsimp [u,v]
    rw [← siteVec_sub,siteVec_normSq]
    exact (siteTester_single_bound Ψ _ hΨ j).trans (testerMatrix_diff_bound x y)
  have hdiff : ‖u-v‖ ≤ 3*dist x y := by
    nlinarith [norm_nonneg (u-v),dist_nonneg (x:=x) (y:=y)]
  have ht : ‖u‖-‖v‖ ≤ ‖u-v‖ := norm_sub_norm_le _ _
  have hprod := mul_le_mul_of_nonneg_right ht
    (add_nonneg (norm_nonneg u) (norm_nonneg v))
  have hprod2 := mul_le_mul_of_nonneg_left (show ‖u‖+‖v‖ ≤ 2 by linarith)
    (norm_nonneg (u-v))
  change siteTester Ψ (asTesterMatrix x) j ≤ siteTester Ψ (asTesterMatrix y) j+6*dist x y
  rw [← siteVec_normSq,← siteVec_normSq]
  change ‖u‖^2 ≤ ‖v‖^2+6*dist x y
  nlinarith only [hprod,hprod2,hdiff]

/-- Uniform existence of a low reduction-norm site for actual pure
amplitudes, with no symmetric extension or de Finetti hypothesis. -/
theorem pure_state_good_site (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ Ψ : Matrix (Fin 3) (QWord k) ℂ,
      Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∃ j : Fin k, ∀ x : QTester, vecSq x=1 →
        siteTester Ψ (asTesterMatrix x) j ≤ 1/3+e := by
  obtain ⟨N,hN⟩ := compact_testers_good_site
    {x : QTester | vecSq x=1} vecSq_unit_compact 6 e (by norm_num) he
  refine ⟨N,?_⟩
  intro k hk Ψ hΨ
  exact hN k hk (fun j x => siteTester Ψ (asTesterMatrix x) j)
    (fun j x y hx hy => siteTester_lipschitz Ψ hΨ j x y hx hy)
    (fun s x hx => siteTester_sum_bound Ψ _ hΨ (testerMatrix_unit x hx) s)


/-- Matrix of amplitudes with reference and site j grouped as rows. -/
def siteMap {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) :
    Matrix (Fin 3 × Fin 3) (BellRest j) ℂ :=
  fun p b => Ψ p.1 (Function.update b.val j p.2)

def siteDensity {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  siteMap Ψ j * (siteMap Ψ j)ᴴ

theorem site_contraction_eq {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ)
    (x : QTester) (j : Fin k) (b : BellRest j) :
    bellFiber ((asTesterMatrix x)ᴴ*Ψ) j b =
      star (((siteMap Ψ j)ᴴ *ᵥ x) b) := by
  simp only [bellFiber,asTesterMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct,siteMap,star_sum,star_mul,star_star,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- The Bell test is exactly the complex reduced-density quadratic form. -/
theorem siteTester_density_eq {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ)
    (x : QTester) (j : Fin k) :
    siteTester Ψ (asTesterMatrix x) j =
      (star x ⬝ᵥ (siteDensity Ψ j *ᵥ x)).re := by
  have h :
      star x ⬝ᵥ (siteDensity Ψ j *ᵥ x) =
      star ((siteMap Ψ j)ᴴ *ᵥ x) ⬝ᵥ ((siteMap Ψ j)ᴴ *ᵥ x) := by
    calc
      _ = (star x ᵥ* siteMap Ψ j) ⬝ᵥ ((siteMap Ψ j)ᴴ *ᵥ x) := by
        unfold siteDensity
        rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
      _ = _ := by rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
  rw [h,vecSq_dot]
  unfold siteTester vecSq
  apply Finset.sum_congr rfl
  intro b _
  rw [site_contraction_eq,Complex.sq_norm]
  simp [Complex.star_def,Complex.normSq_conj]

theorem siteMap_norm {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ)
    (j : Fin k) :
    (∑ p : Fin 3 × Fin 3, ∑ b : BellRest j, ‖siteMap Ψ j p b‖^2) =
      ∑ c : Fin 3, ∑ b : QWord k, ‖Ψ c b‖^2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ a : Fin 3, ∑ b : QWord k, if b j=a then ‖Ψ c b‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact bell_rest_reindex j a (fun b => ‖Ψ c b‖^2)
    _ = _ := by rw [Finset.sum_comm]; simp [eq_comm]

theorem siteDensity_trace {k : ℕ} (Ψ : Matrix (Fin 3) (QWord k) ℂ)
    (hΨ : Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (j : Fin k) : (Matrix.trace (siteDensity Ψ j)).re=1 := by
  unfold siteDensity
  rw [frob_trace_complex,siteMap_norm,← frob_trace_complex,hΨ,
    Matrix.trace_smul,Matrix.trace_one]
  norm_num

theorem siteDensity_unit_bound {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) (e : ℝ)
    (h : ∀ x : QTester, vecSq x=1 →
      siteTester Ψ (asTesterMatrix x) j ≤ 1/3+e) :
    ∀ x : QTester, vecSq x=1 →
      (star x ⬝ᵥ (siteDensity Ψ j *ᵥ x)).re ≤ 1/3+e := by
  intro x hx
  rw [← siteTester_density_eq]
  exact h x hx

/-- Low reduction norm for the actual reference-site density, uniformly
over all unit complex vectors. -/
theorem pure_state_density_good_site (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ Ψ : Matrix (Fin 3) (QWord k) ℂ,
      Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∃ j : Fin k, (Matrix.trace (siteDensity Ψ j)).re=1 ∧
        ∀ x : QTester, vecSq x=1 →
          (star x ⬝ᵥ (siteDensity Ψ j *ᵥ x)).re ≤ 1/3+e := by
  obtain ⟨N,hN⟩ := pure_state_good_site e he
  refine ⟨N,?_⟩
  intro k hk Ψ hΨ
  obtain ⟨j,hj⟩ := hN k hk Ψ hΨ
  exact ⟨j,siteDensity_trace Ψ hΨ j,siteDensity_unit_bound Ψ j e hj⟩


section PurityBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem vecSq_scale_real (r : ℝ) (x : ι → ℂ) :
    vecSq (fun i => (r:ℂ)*x i)=r^2*vecSq x := by
  unfold vecSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem vecSq_zero_iff (x : ι → ℂ) : vecSq x=0 ↔ x=0 := by
  rw [vecSq_l2,sq_eq_zero_iff,norm_eq_zero]
  constructor
  · intro h
    exact congrArg (WithLp.ofLp : EuclideanSpace ℂ ι → (ι → ℂ)) h
  · intro h
    rw [h]
    rfl

noncomputable def quadRe (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

theorem quad_scale_real (A : Matrix ι ι ℂ) (x : ι → ℂ) (r : ℝ) :
    quadRe A (fun i => (r:ℂ)*x i)=r^2*quadRe A x := by
  unfold quadRe
  have h :
      star (fun i => (r:ℂ)*x i) ⬝ᵥ (A *ᵥ fun i => (r:ℂ)*x i) =
        (r:ℂ)^2*(star x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_mul,Complex.star_def,
      Complex.conj_ofReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpow : (r:ℂ)^2 = ((r^2:ℝ):ℂ) := by push_cast; rfl
  rw [h,hpow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem quad_bound_from_unit (A : Matrix ι ι ℂ) (C : ℝ)
    (h : ∀ x : ι → ℂ, vecSq x=1 → quadRe A x ≤ C) :
    ∀ x : ι → ℂ, quadRe A x ≤ C*vecSq x := by
  intro x
  by_cases hz : vecSq x=0
  · have hx := (vecSq_zero_iff x).mp hz
    rw [hz,hx]
    simp [quadRe]
  · have hx : 0 < vecSq x := lt_of_le_of_ne (vecSq_nonneg x) (Ne.symm hz)
    let r := (Real.sqrt (vecSq x))⁻¹
    have hr : r^2*vecSq x=1 := by
      dsimp [r]
      rw [inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hz]
    have ht := h (fun i => (r:ℂ)*x i) (by rw [vecSq_scale_real,hr])
    rw [quad_scale_real] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hx.le
    have hru : vecSq x*r^2=1 := by rw [mul_comm,hr]
    calc
      _ = (vecSq x*r^2)*quadRe A x := by rw [hru,one_mul]
      _ = vecSq x*(r^2*quadRe A x) := by ring
      _ ≤ vecSq x*C := hmul
      _ = _ := mul_comm _ _

/-- The trace of the square of a Gram matrix equals the sum of its
quadratic forms on the columns of the factor. -/
theorem gram_purity_column_sum (M : Matrix ι κ ℂ) :
    (Matrix.trace ((M*Mᴴ)*(M*Mᴴ))).re =
      ∑ b : κ, quadRe (M*Mᴴ) (fun i => M i b) := by
  have h : Matrix.trace ((M*Mᴴ)*(M*Mᴴ)) =
      Matrix.trace (Mᴴ*((M*Mᴴ)*M)) := by
    rw [← Matrix.mul_assoc (M*Mᴴ) M Mᴴ,Matrix.trace_mul_comm]
  rw [h]
  unfold quadRe
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    dotProduct,Matrix.mulVec,Pi.star_apply]
  change Complex.reLm (∑ b : κ, ∑ i : ι,
    star (M i b) * ∑ j : ι, (∑ a : κ, M i a * star (M j a)) * M j b) = _
  simp only [map_sum,Complex.reLm_coe]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ i : ι, Complex.reLm (star (M i b) * ∑ j : ι, (∑ a : κ, M i a * star (M j a)) * M j b)) = _
  rw [← map_sum]
  rfl

theorem gram_purity_bound (M : Matrix ι κ ℂ) (C : ℝ)
    (h : ∀ x : ι → ℂ, vecSq x=1 → quadRe (M*Mᴴ) x ≤ C) :
    (Matrix.trace ((M*Mᴴ)*(M*Mᴴ))).re ≤
      C*(Matrix.trace (M*Mᴴ)).re := by
  rw [gram_purity_column_sum,frob_trace_complex]
  calc
    _ ≤ ∑ b : κ, C*vecSq (fun i => M i b) := by
      apply Finset.sum_le_sum
      intro b _
      exact quad_bound_from_unit _ C h _
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [vecSq,Complex.sq_norm]
      rw [Finset.sum_comm]

end PurityBound

def secondMarginal (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => ∑ c : Fin 3, A (c,a) (c,b)

theorem secondMarginal_trace (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix.trace (secondMarginal A)=Matrix.trace A := by
  simp only [Matrix.trace,Matrix.diag,secondMarginal,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem secondMarginal_adjoint (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hA : Aᴴ=A) : (secondMarginal A)ᴴ=secondMarginal A := by
  ext a b
  simp only [secondMarginal,Matrix.conjTranspose_apply,star_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg (fun M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ => M (c,a) (c,b)) hA

theorem hermitian_qutrit_trace_sq_lower (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : Aᴴ=A) :
    (Matrix.trace A).re^2/3 ≤ (Matrix.trace (A*A)).re := by
  have htrace : (Matrix.trace A).re = ∑ i : Fin 3, (A i i).re := by
    change Complex.reLm (∑ i : Fin 3, A i i) = _
    simp only [map_sum,Complex.reLm_coe]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => (A i i).re) (fun _ => (1:ℝ))
  simp at hcs
  have hdiag : (∑ i : Fin 3, (A i i).re^2) ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖^2 := by
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.single_le_sum (f := fun j : Fin 3 => ‖A i j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    apply le_trans _ h
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (A i i).im]
  rw [htrace]
  -- Use the original Hermitian relation to express the square as a Gram.
  have hgram : (Matrix.trace (A*A)).re=∑ i : Fin 3,∑ j : Fin 3, ‖A i j‖^2 := by
    rw [← frob_trace_complex,hA]
  rw [hgram]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).2
  linarith only [hcs,hdiag]

/-- The variance entering the paper's calibrated gate, for the actual
reference-site density scaled by three. -/
noncomputable def siteVariance {k : ℕ}
    (Ψ : Matrix (Fin 3) (QWord k) ℂ) (j : Fin k) : ℝ :=
  let D := siteDensity Ψ j
  let B := secondMarginal D
  (9*(Matrix.trace (D*D)).re-3*(Matrix.trace (B*B)).re)/8

theorem pure_state_variance_good_site (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ Ψ : Matrix (Fin 3) (QWord k) ℂ,
      Ψ*Ψᴴ = (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) →
      ∃ j : Fin k, siteVariance Ψ j ≤ 1/4+9*e/8 := by
  obtain ⟨N,hN⟩ := pure_state_density_good_site e he
  refine ⟨N,?_⟩
  intro k hk Ψ hΨ
  obtain ⟨j,htrace,hunit⟩ := hN k hk Ψ hΨ
  let D := siteDensity Ψ j
  let B := secondMarginal D
  have hD : Dᴴ=D := by
    dsimp [D,siteDensity]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hB : Bᴴ=B := secondMarginal_adjoint D hD
  have htrB : (Matrix.trace B).re=1 := by
    dsimp [B,D]
    rw [secondMarginal_trace,htrace]
  have hBpur := hermitian_qutrit_trace_sq_lower B hB
  rw [htrB] at hBpur
  have hDpur : (Matrix.trace (D*D)).re ≤ 1/3+e := by
    have hp := gram_purity_bound (siteMap Ψ j) (1/3+e) hunit
    change (Matrix.trace (D*D)).re ≤ (1/3+e)*(Matrix.trace D).re at hp
    change (Matrix.trace D).re=1 at htrace
    rwa [htrace,mul_one] at hp
  refine ⟨j,?_⟩
  change (9*(Matrix.trace (D*D)).re-3*(Matrix.trace (B*B)).re)/8 ≤ _
  linarith only [hBpur,hDpur]

end QutritWernerHolevo

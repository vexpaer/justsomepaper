module

public import O13Battery.FixedPartition
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-!
# Spectral Product Factorization and Additivity of Energy Mean and Variance

Given a finite exponential-sum orbit `ψ(t) = ∑ j ∈ S, exp (-I * lam j * t) * v j`
with pairwise orthogonal eigencomponents `v j` that stays product across a fixed
partition `P` for all `t ∈ ℝ` (and whose lowest eigencomponent `v j_min` is product),
this file proves:
1. The survival amplitude factors as the product of `m` block characteristic functions
   with nonnegative shifted frequencies `ω j = lam j - lam j_min ≥ 0` and probability
   distributions `q α` on `S`.
2. Exact additivity of the cyclic-subspace Margolus–Levitin mean energy:
   `∑ j ∈ S, ‖v j‖² * ω j = ∑ α, ∑ j ∈ S, q α j * ω j`.
3. Exact additivity of the energy variance:
   `Var(‖v‖², ω) = ∑ α, Var(q α, ω)`.
4. If `ψ(0) = |↓⟩^{⊗N}` and `ψ(T) = e^{i θ} |↑⟩^{⊗N}`, then every block orthogonalizes:
   `∑ j ∈ S, q α j * exp (-I * ω j * T) = 0`.
-/

namespace O13Battery

open Complex Filter Topology Finset

/-- Inner product on local block states. -/
def blockInner {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (u v : BlockState P α) : ℂ :=
  ∑ b : BlockBasis P α, starRingEnd ℂ (u b) * v b

/-- Squared norm on local block states. -/
def blockNormSq {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (u : BlockState P α) : ℝ :=
  ∑ b : BlockBasis P α, Complex.normSq (u b)

lemma blockInner_self {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (u : BlockState P α) :
    blockInner P α u u = (blockNormSq P α u : ℂ) := by
  simp only [blockInner, blockNormSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]

lemma qInner_self {N : ℕ} (u : QubitState N) : qInner u u = (qNormSq u : ℂ) := by
  simp only [qInner, qNormSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]

/-- Equivalence between global computational basis `Fin N → Bool` and the product of local
block bases `∀ α : Fin m, BlockBasis P α`. -/
noncomputable def blockBasisEquiv {N m : ℕ} (P : BlockPartition N m) :
    QubitBasis N ≃ ∀ α : Fin m, BlockBasis P α where
  toFun x α := restrictBasis P α x
  invFun f i := f (P.cover i).choose ⟨i, (P.cover i).choose_spec⟩
  left_inv x := by
    ext i
    rfl
  right_inv f := by
    ext α ⟨i, hi⟩
    have hα : (P.cover i).choose = α := by
      have hu := P.exists_unique_block i
      exact (hu.unique (P.cover i).choose_spec hi)
    have hdep : ∀ (β : Fin m) (hβ : i ∈ P.block β) (heq : β = α),
        f β ⟨i, hβ⟩ = f α ⟨i, hi⟩ := by
      rintro _ hβ rfl; rfl
    exact hdep _ _ hα

/-- Inner product of two product states across `P` equals the product of their block inner products. -/
lemma qInner_prod_eq_prod_blockInner {N m : ℕ} (P : BlockPartition N m)
    (φ χ : ∀ α : Fin m, BlockState P α) :
    qInner (fun x => ∏ α, φ α (restrictBasis P α x)) (fun x => ∏ α, χ α (restrictBasis P α x)) =
    ∏ α : Fin m, blockInner P α (φ α) (χ α) := by
  unfold qInner blockInner
  dsimp only
  trans ∑ f : ∀ α : Fin m, BlockBasis P α, starRingEnd ℂ (∏ α, φ α (f α)) * ∏ α, χ α (f α)
  · exact Fintype.sum_equiv (blockBasisEquiv P) _ _ (fun _ => rfl)
  · simp only [map_prod, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun α b => starRingEnd ℂ (φ α b) * χ α b)).symm

/-- Partial contraction of a global state `w` against `∏_{β ≠ α} conj(u β)` yields a local state on block `α`. -/
def partialContract {N m : ℕ} (P : BlockPartition N m) (u : ∀ α : Fin m, BlockState P α)
    (α : Fin m) (w : QubitState N) : BlockState P α :=
  fun b => ∑ x ∈ Finset.univ.filter (fun x : QubitBasis N => restrictBasis P α x = b),
    (∏ β ∈ Finset.univ.erase α, starRingEnd ℂ (u β (restrictBasis P β x))) * w x

/-- Partial contraction of a product state `∏ β, φ β` equals `(∏_{β ≠ α} ⟨u β | φ β⟩) • φ α`. -/
lemma partialContract_prod {N m : ℕ} (P : BlockPartition N m)
    (u φ : ∀ α : Fin m, BlockState P α) (α : Fin m) (b : BlockBasis P α) :
    partialContract P u α (fun x => ∏ β, φ β (restrictBasis P β x)) b =
    (∏ β ∈ Finset.univ.erase α, blockInner P β (u β) (φ β)) * φ α b := by
  unfold partialContract blockInner
  -- Reindex the filtered sum over x with x|_α = b via blockBasisEquiv P
  -- Better: sum over all f : ∀ β, BlockBasis P β with f α = b
  let e := blockBasisEquiv P
  have hsum_eq :
      ∑ x ∈ Finset.univ.filter (fun x : QubitBasis N => restrictBasis P α x = b),
        (∏ β ∈ Finset.univ.erase α, starRingEnd ℂ (u β (restrictBasis P β x))) *
          ∏ β, φ β (restrictBasis P β x) =
      ∑ f ∈ Finset.univ.filter (fun f : ∀ β : Fin m, BlockBasis P β => f α = b),
        (∏ β ∈ Finset.univ.erase α, starRingEnd ℂ (u β (f β)) * φ β (f β)) * φ α b := by
    refine Finset.sum_nbij (fun x => e x) ?_ ?_ ?_ ?_
    · intro x hx
      simpa [e, blockBasisEquiv] using hx
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro f hf
      have hf' : f α = b := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change (e (e.symm f)) α = b
      rw [e.apply_symm_apply]
      exact hf'
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change (∏ β ∈ Finset.univ.erase α, starRingEnd ℂ (u β (e x β))) * (∏ β, φ β (e x β)) =
        (∏ β ∈ Finset.univ.erase α, starRingEnd ℂ (u β (e x β)) * φ β (e x β)) * φ α b
      rw [← Finset.mul_prod_erase Finset.univ (fun β => φ β (e x β)) (Finset.mem_univ α)]
      have hx' : e x α = b := hx
      rw [hx', Finset.prod_mul_distrib]
      ring
  rw [hsum_eq, ← Finset.sum_mul]
  congr 1
  -- Now evaluate ∑_{f : f α = b} ∏_{β ≠ α} g β (f β) = ∏_{β ≠ α} ∑_{b'} g β b'
  let g : (β : Fin m) → BlockBasis P β → ℂ := fun β c => starRingEnd ℂ (u β c) * φ β c
  -- Bijection between {f // f α = b} and ∀ β : {β // β ≠ α}, BlockBasis P β
  let e' : {f : ∀ β : Fin m, BlockBasis P β // f α = b} ≃
      (∀ β : {β : Fin m // β ≠ α}, BlockBasis P β.1) :=
    { toFun := fun f β => f.1 β.1
      invFun := fun h => ⟨fun β => if hβ : β = α then hβ ▸ b else h ⟨β, hβ⟩, by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext β i
        by_cases hβ : β = α
        · subst hβ; simp [hf]
        · simp [hβ]
      right_inv := fun h => by
        ext ⟨β, hβ⟩ i; simp [hβ] }
  have hprod_eq :
      ∏ β ∈ Finset.univ.erase α, ∑ c : BlockBasis P β, g β c =
      ∏ β : {β : Fin m // β ≠ α}, ∑ c : BlockBasis P β.1, g β.1 c := by
    exact Finset.prod_subtype (p := fun β : Fin m => β ≠ α) (Finset.univ.erase α)
      (fun β => by simp) (fun β => ∑ c : BlockBasis P β, g β c)
  rw [hprod_eq, Fintype.prod_sum]
  rw [← e'.sum_comp (fun h => ∏ β : {β : Fin m // β ≠ α}, g β.1 (h β))]
  have hsum_sub :
      ∑ f ∈ Finset.univ.filter (fun f : ∀ β : Fin m, BlockBasis P β => f α = b),
        ∏ β ∈ Finset.univ.erase α, g β (f β) =
      ∑ f : {f : ∀ β : Fin m, BlockBasis P β // f α = b},
        ∏ β ∈ Finset.univ.erase α, g β (f.1 β) :=
    Finset.sum_subtype (p := fun f : ∀ β : Fin m, BlockBasis P β => f α = b)
      (Finset.univ.filter (fun f => f α = b)) (fun f => by simp)
      (fun f => ∏ β ∈ Finset.univ.erase α, g β (f β))
  change ∑ f ∈ Finset.univ.filter (fun f : ∀ β : Fin m, BlockBasis P β => f α = b),
      ∏ β ∈ Finset.univ.erase α, g β (f β) = _
  rw [hsum_sub]
  apply Finset.sum_congr rfl
  intro f _
  exact Finset.prod_subtype (p := fun β : Fin m => β ≠ α) (Finset.univ.erase α)
    (fun β => by simp) (fun β => g β (f.1 β))

/-- Linearity of `partialContract` over finite sums. -/
lemma partialContract_sum {N m : ℕ} (P : BlockPartition N m)
    (u : ∀ α : Fin m, BlockState P α) (α : Fin m)
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (v : ι → QubitState N) (b : BlockBasis P α) :
    partialContract P u α (fun x => ∑ j ∈ S, c j * v j x) b =
    ∑ j ∈ S, c j * partialContract P u α (v j) b := by
  unfold partialContract
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro x _
  ring

/-- Derivative of a product of characteristic functions `∏ α, ∑ j ∈ S, q α j * exp(-I * ω j * s)`
gives additivity of both the mean and the variance! -/
lemma char_func_prod_implies_mean_and_var_add {m : ℕ} {ι : Type*} (S : Finset ι)
    (p : ι → ℝ) (q : Fin m → ι → ℝ) (ω : ι → ℝ)
    (hp_sum : ∑ j ∈ S, p j = 1)
    (hq_sum : ∀ α, ∑ j ∈ S, q α j = 1)
    (hchar : ∀ s : ℝ,
      ∑ j ∈ S, (p j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) =
      ∏ α : Fin m, ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))) :
    (∑ j ∈ S, p j * ω j = ∑ α : Fin m, ∑ j ∈ S, q α j * ω j) ∧
    (∑ j ∈ S, p j * (ω j - ∑ l ∈ S, p l * ω l) ^ 2 =
      ∑ α : Fin m, ∑ j ∈ S, q α j * (ω j - ∑ l ∈ S, q α l * ω l) ^ 2) := by
  -- Define L(s) and R_α(s)
  let L : ℝ → ℂ := fun s => ∑ j ∈ S, (p j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))
  let R : Fin m → ℝ → ℂ := fun α s => ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))
  have hR0 : ∀ α, R α 0 = 1 := by
    intro α; simp only [R, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact_mod_cast hq_sum α
  -- First and second derivatives of any finite exponential sum ∑ c_j exp(-I ω_j s)
  have hderiv1 : ∀ (c : ι → ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ => ∑ j ∈ S, (c j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ)))
        (∑ j ∈ S, (c j : ℂ) * (-Complex.I * (ω j : ℂ)) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))) s := by
    intro c s
    refine HasDerivAt.fun_sum (u := S) fun j _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (ω j : ℂ) * (t : ℂ)) (-Complex.I * (ω j : ℂ)) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (-Complex.I * (ω j : ℂ))
    have hmul := (hlin.cexp).const_mul (c j : ℂ)
    have heq : (c j : ℂ) * (Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) * (-Complex.I * (ω j : ℂ))) =
        (c j : ℂ) * (-Complex.I * (ω j : ℂ)) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) := by ring
    rwa [heq] at hmul
  have hderiv2 : ∀ (c : ι → ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ => ∑ j ∈ S, (c j : ℂ) * (-Complex.I * (ω j : ℂ)) * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ)))
        (∑ j ∈ S, (c j : ℂ) * (-(ω j : ℂ) ^ 2) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))) s := by
    intro c s
    refine HasDerivAt.fun_sum (u := S) fun j _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (ω j : ℂ) * (t : ℂ)) (-Complex.I * (ω j : ℂ)) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (-Complex.I * (ω j : ℂ))
    have hmul := (hlin.cexp).const_mul ((c j : ℂ) * (-Complex.I * (ω j : ℂ)))
    have heq : (c j : ℂ) * (-Complex.I * (ω j : ℂ)) *
        (Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) * (-Complex.I * (ω j : ℂ))) =
        (c j : ℂ) * (-(ω j : ℂ) ^ 2) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) := by
      have hI : -Complex.I * -Complex.I = -1 := by simp
      calc _ = (c j : ℂ) * ((-Complex.I * -Complex.I) * (ω j : ℂ) ^ 2) *
            Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) := by ring
        _ = _ := by rw [hI]; ring
    rwa [heq] at hmul
  -- First derivative of product at s = 0
  let R' : Fin m → ℝ → ℂ := fun α s =>
    ∑ j ∈ S, (q α j : ℂ) * (-Complex.I * (ω j : ℂ)) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))
  have hprod_d1 : ∀ s : ℝ, HasDerivAt (fun t => ∏ α : Fin m, R α t)
      (∑ α : Fin m, (∏ β ∈ Finset.univ.erase α, R β s) * R' α s) s := by
    intro s
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
      (f := R) (f' := fun α => R' α s) (fun α _ => hderiv1 (q α) s)
    simpa [smul_eq_mul] using h
  have hLR_eq : L = fun t => ∏ α : Fin m, R α t := funext hchar
  -- Equate first derivatives at s = 0
  have hd1_0 : ∑ j ∈ S, (p j : ℂ) * (-Complex.I * (ω j : ℂ)) =
      ∑ α : Fin m, ∑ j ∈ S, (q α j : ℂ) * (-Complex.I * (ω j : ℂ)) := by
    have hL1 := hderiv1 p 0
    have hR1 := hprod_d1 0
    rw [← hLR_eq] at hR1
    have heq := hL1.unique hR1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hR0, Finset.prod_const_one,
      one_mul, R'] at heq
    exact heq
  have hmean : ∑ j ∈ S, p j * ω j = ∑ α : Fin m, ∑ j ∈ S, q α j * ω j := by
    have h1 : -Complex.I * ((∑ j ∈ S, p j * ω j : ℝ) : ℂ) =
        -Complex.I * ((∑ α : Fin m, ∑ j ∈ S, q α j * ω j : ℝ) : ℂ) := by
      push_cast
      simp only [Finset.mul_sum]
      convert hd1_0 using 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ((∑ j ∈ S, p j * ω j : ℝ) : ℂ) = ((∑ α : Fin m, ∑ j ∈ S, q α j * ω j : ℝ) : ℂ) :=
      mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
    exact Complex.ofReal_injective h2
  -- Second derivative of product at s = 0
  let R'' : Fin m → ℝ → ℂ := fun α s =>
    ∑ j ∈ S, (q α j : ℂ) * (-(ω j : ℂ) ^ 2) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))
  have hL'_eq : (fun t : ℝ => ∑ j ∈ S, (p j : ℂ) * (-Complex.I * (ω j : ℂ)) *
        Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) =
      (fun t : ℝ => ∑ α : Fin m, (∏ β ∈ Finset.univ.erase α, R β t) * R' α t) := by
    ext s
    have h1 := hderiv1 p s
    have h2 := hprod_d1 s
    rw [← hLR_eq] at h2
    exact h1.unique h2
  have hprod_d2_0 : HasDerivAt (fun t => ∑ α : Fin m, (∏ β ∈ Finset.univ.erase α, R β t) * R' α t)
      (∑ α : Fin m, ((∑ β ∈ Finset.univ.erase α, R' β 0) * R' α 0 + R'' α 0)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun α _ => ?_
    have hp1 : HasDerivAt (fun t => ∏ β ∈ Finset.univ.erase α, R β t)
        (∑ β ∈ Finset.univ.erase α, (∏ γ ∈ (Finset.univ.erase α).erase β, R γ 0) * R' β 0) 0 := by
      have h := HasDerivAt.fun_finsetProd (u := Finset.univ.erase α)
        (f := R) (f' := fun β => R' β 0) (fun β _ => hderiv1 (q β) 0)
      simpa [smul_eq_mul] using h
    have hp2 : HasDerivAt (R' α) (R'' α 0) 0 := hderiv2 (q α) 0
    have hmul := hp1.mul hp2
    simp only [hR0, Finset.prod_const_one, one_mul] at hmul
    exact hmul
  have hd2_0 : ∑ j ∈ S, (p j : ℂ) * (-(ω j : ℂ) ^ 2) =
      ∑ α : Fin m, ((∑ β ∈ Finset.univ.erase α, R' β 0) * R' α 0 + R'' α 0) := by
    have hL2 := hderiv2 p 0
    rw [hL'_eq] at hL2
    have heq := hL2.unique hprod_d2_0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at heq
    exact heq
  -- Extract real-valued second-moment identity:
  -- ∑ p_j ω_j² = ∑_α ∑_j q_{α j} ω_j² + ∑_α (∑_{β ≠ α} μ_β) * μ_α
  let μ : Fin m → ℝ := fun α => ∑ j ∈ S, q α j * ω j
  have hR'0 : ∀ α, R' α 0 = -Complex.I * (μ α : ℂ) := by
    intro α; simp only [R', μ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hR''0 : ∀ α, R'' α 0 = -((∑ j ∈ S, q α j * ω j ^ 2 : ℝ) : ℂ) := by
    intro α; simp only [R'', Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hM2_C : -((∑ j ∈ S, p j * ω j ^ 2 : ℝ) : ℂ) =
      -((∑ α : Fin m, ((∑ β ∈ Finset.univ.erase α, μ β) * μ α + ∑ j ∈ S, q α j * ω j ^ 2) : ℝ) : ℂ) := by
    have hL_eq : ∑ j ∈ S, (p j : ℂ) * (-(ω j : ℂ) ^ 2) = -((∑ j ∈ S, p j * ω j ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [← hL_eq, hd2_0]
    simp only [hR'0, hR''0, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro α _
    have hI : -Complex.I * -Complex.I = -1 := by simp
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    calc (-Complex.I * ∑ β ∈ Finset.univ.erase α, (μ β : ℂ)) * (-Complex.I * (μ α : ℂ)) +
          -(∑ j ∈ S, (q α j : ℂ) * (ω j : ℂ) ^ 2)
        = (-Complex.I * -Complex.I) * ((∑ β ∈ Finset.univ.erase α, (μ β : ℂ)) * (μ α : ℂ)) -
          ∑ j ∈ S, (q α j : ℂ) * (ω j : ℂ) ^ 2 := by ring
      _ = -((∑ β ∈ Finset.univ.erase α, (μ β : ℂ)) * (μ α : ℂ) +
          ∑ j ∈ S, (q α j : ℂ) * (ω j : ℂ) ^ 2) := by rw [hI]; ring
  have hM2 : ∑ j ∈ S, p j * ω j ^ 2 =
      ∑ α : Fin m, ((∑ β ∈ Finset.univ.erase α, μ β) * μ α + ∑ j ∈ S, q α j * ω j ^ 2) :=
    Complex.ofReal_injective (neg_inj.1 hM2_C)
  -- Variance identity: ∑ c_j (ω_j - m)² = ∑ c_j ω_j² - m² when ∑ c_j = 1
  have hvar_id : ∀ (c : ι → ℝ), ∑ j ∈ S, c j = 1 →
      ∑ j ∈ S, c j * (ω j - ∑ l ∈ S, c l * ω l) ^ 2 =
      (∑ j ∈ S, c j * ω j ^ 2) - (∑ l ∈ S, c l * ω l) ^ 2 := by
    intro c hc
    set m0 := ∑ l ∈ S, c l * ω l
    calc ∑ j ∈ S, c j * (ω j - m0) ^ 2
        = ∑ j ∈ S, (c j * ω j ^ 2 - 2 * m0 * (c j * ω j) + m0 ^ 2 * c j) := by
            apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j ∈ S, c j * ω j ^ 2) - 2 * m0 * (∑ j ∈ S, c j * ω j) + m0 ^ 2 * (∑ j ∈ S, c j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ j ∈ S, c j * ω j ^ 2) - m0 ^ 2 := by rw [hc]; ring
  -- Also (∑ α, μ α)² = ∑ α, μ α² + ∑ α, (∑_{β ≠ α} μ β) * μ α
  have hsq_sum : (∑ α : Fin m, μ α) ^ 2 =
      (∑ α : Fin m, μ α ^ 2) + ∑ α : Fin m, (∑ β ∈ Finset.univ.erase α, μ β) * μ α := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro α _
    rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ α)]
    ring
  refine ⟨hmean, ?_⟩
  rw [hvar_id p hp_sum, hmean, hM2, hsq_sum]
  have hR_var : ∑ α : Fin m, ∑ j ∈ S, q α j * (ω j - μ α) ^ 2 =
      (∑ α : Fin m, ∑ j ∈ S, q α j * ω j ^ 2) - ∑ α : Fin m, μ α ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro α _
    exact hvar_id (q α) (hq_sum α)
  rw [hR_var, Finset.sum_add_distrib]
  ring

/-- Spectral Product Factorization Theorem:
Given an orthogonal exponential-sum orbit `ψ(t) = ∑ j ∈ S, exp (-I * lam j * t) * v j`
that stays product across a fixed partition `P` for all `t ∈ ℝ` with `v j_min` product,
there exist block probability distributions `q : Fin m → ι → ℝ` on `S` such that:
1. `q α j ≥ 0` and `∑ j ∈ S, q α j = 1` for all `α`,
2. Exact additivity of the shifted mean energy `∑ j ∈ S, qNormSq (v j) * (lam j - lam j_min)`,
3. Exact additivity of the energy variance,
4. If `ψ(0) = allDown N` and `ψ(T) = e^{i θ} • allUp N`, then for every block `α`,
   `∑ j ∈ S, (q α j : ℂ) * exp (-I * (lam j - lam j_min) * T) = 0`. -/
theorem spectral_product_factorization {N m : ℕ} (P : BlockPartition N m) (hm_pos : 0 < m)
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (lam : ι → ℝ) (hlam_inj : Set.InjOn lam (S : Set ι))
    (v : ι → QubitState N)
    (hv_orth : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → qInner (v j) (v l) = 0)
    (hv_norm : ∑ j ∈ S, qNormSq (v j) = 1)
    (j_min : ι) (hj_min : j_min ∈ S)
    (hv_min_pos : 0 < qNormSq (v j_min))
    (hprod_all : ∀ t : ℝ, IsProductAcross P
      (fun x => ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x))
    (hprod_min : IsProductAcross P (v j_min))
    {T : ℝ} {θ : ℝ}
    (hinit : (fun x => ∑ j ∈ S, v j x) = allDown N)
    (hfinal : (fun x => ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (T : ℂ)) * v j x) =
      fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x) :
    ∃ q : Fin m → ι → ℝ,
      (∀ α j, 0 ≤ q α j) ∧
      (∀ α, ∑ j ∈ S, q α j = 1) ∧
      (∑ j ∈ S, qNormSq (v j) * (lam j - lam j_min) =
        ∑ α : Fin m, ∑ j ∈ S, q α j * (lam j - lam j_min)) ∧
      (∑ j ∈ S, qNormSq (v j) * ((lam j - lam j_min) - ∑ l ∈ S, qNormSq (v l) * (lam l - lam j_min)) ^ 2 =
        ∑ α : Fin m, ∑ j ∈ S, q α j * ((lam j - lam j_min) - ∑ l ∈ S, q α l * (lam l - lam j_min)) ^ 2) ∧
      (∀ α : Fin m, ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * ((lam j - lam j_min : ℝ) : ℂ) * (T : ℂ)) = 0) := by
  let ψ : ℝ → QubitState N := fun t x =>
    ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x
  let ω : ι → ℝ := fun j => lam j - lam j_min
  -- Factor v j_min = ∏ α, u α
  obtain ⟨u, hu⟩ := hprod_min
  set p1 : ℝ := qNormSq (v j_min)
  have hp1_pos : 0 < p1 := hv_min_pos
  have hp1_ne : (p1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hp1_pos)
  -- Partial contractions w α j and block trajectories f α t
  let w : (α : Fin m) → ι → BlockState P α := fun α j => partialContract P u α (v j)
  let f : (α : Fin m) → ℝ → BlockState P α := fun α t b =>
    ∑ j ∈ S, Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ)) * w α j b
  -- First, relate f α t to any product factorization ψ t = ∏ α, φ α
  have hinner_vmin : ∀ t : ℝ, qInner (v j_min) (ψ t) = (p1 : ℂ) * Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) := by
    intro t
    have hlin : qInner (v j_min) (ψ t) =
        ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * qInner (v j_min) (v j) := by
      simp only [qInner, ψ, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hlin, ← Finset.add_sum_erase S _ hj_min]
    have hrest : ∑ j ∈ S.erase j_min, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * qInner (v j_min) (v j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hv_orth j_min hj_min j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj)), mul_zero]
    rw [hrest, add_zero, qInner_self]; ring
  -- Key product identity: ∏ α, f α t (x|_α) = p1^(m-1) * e^{I λ_min t} * ψ t x
  have hf_prod_eq : ∀ (t : ℝ) (x : QubitBasis N),
      ∏ α : Fin m, f α t (restrictBasis P α x) =
      (p1 : ℂ) ^ (m - 1) * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) * ψ t x := by
    intro t x
    obtain ⟨φ, hφ⟩ := hprod_all t
    -- Express f α t via partialContract_prod
    have hf_eq : ∀ α b, f α t b =
        Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
        (∏ β ∈ Finset.univ.erase α, blockInner P β (u β) (φ β)) * φ α b := by
      intro α b
      have h1 : f α t b = Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
          partialContract P u α (ψ t) b := by
        simp only [f, ψ, partialContract_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; simp only [ω]; push_cast; ring
      rw [h1]
      have hψ_eq : ψ t = fun y => ∏ β, φ β (restrictBasis P β y) := funext hφ
      rw [hψ_eq, partialContract_prod]; ring
    -- Product of ⟨u α | φ α⟩ equals p1 * e^{-I λ_min t}
    have hprod_in : ∏ α : Fin m, blockInner P α (u α) (φ α) =
        (p1 : ℂ) * Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) := by
      rw [← qInner_prod_eq_prod_blockInner P u φ]
      have hu_eq : (fun y => ∏ α, u α (restrictBasis P α y)) = v j_min := (funext hu).symm
      have hφ_eq : (fun y => ∏ α, φ α (restrictBasis P α y)) = ψ t := (funext hφ).symm
      rw [hu_eq, hφ_eq, hinner_vmin t]
    -- Each blockInner P α (u α) (φ α) ≠ 0
    have hprod_ne : ∏ α : Fin m, blockInner P α (u α) (φ α) ≠ 0 := by
      rw [hprod_in]; exact mul_ne_zero hp1_ne (Complex.exp_ne_zero _)
    have hin_ne : ∀ α : Fin m, blockInner P α (u α) (φ α) ≠ 0 :=
      fun α => Finset.prod_ne_zero_iff.1 hprod_ne α (Finset.mem_univ α)
    -- Rewrite ∏_{β ≠ α} = (∏_β) / ⟨u α | φ α⟩ = p1 * e^{-I λ_min t} / ⟨u α | φ α⟩
    have hf_simp : ∀ α, f α t (restrictBasis P α x) =
        (p1 : ℂ) * (blockInner P α (u α) (φ α))⁻¹ * φ α (restrictBasis P α x) := by
      intro α
      rw [hf_eq α (restrictBasis P α x)]
      have herase : ∏ β ∈ Finset.univ.erase α, blockInner P β (u β) (φ β) =
          (p1 : ℂ) * Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
          (blockInner P α (u α) (φ α))⁻¹ := by
        apply mul_right_cancel₀ (hin_ne α)
        rw [mul_assoc, inv_mul_cancel₀ (hin_ne α), mul_one, ← hprod_in]
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun β => blockInner P β (u β) (φ β)) (Finset.mem_univ α)]
      rw [herase]
      have hexp_cancel : Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
            ((p1 : ℂ) * Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
              (blockInner P α (u α) (φ α))⁻¹) * φ α (restrictBasis P α x)
          = (p1 : ℂ) * (Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ))) *
            (blockInner P α (u α) (φ α))⁻¹ * φ α (restrictBasis P α x) := by ring
        _ = (p1 : ℂ) * (blockInner P α (u α) (φ α))⁻¹ * φ α (restrictBasis P α x) := by
            rw [hexp_cancel, mul_one]
    simp_rw [hf_simp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hφ x, Finset.prod_inv_distrib, hprod_in, mul_inv]
    have hpow : (p1 : ℂ) ^ m * (p1 : ℂ)⁻¹ = (p1 : ℂ) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.succ_sub_one, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hp1_ne, mul_one]
    have hexp_inv : (Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)))⁻¹ =
        Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_inv]
    calc (p1 : ℂ) ^ m * ((p1 : ℂ)⁻¹ * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ))) * ψ t x
        = ((p1 : ℂ) ^ m * (p1 : ℂ)⁻¹) * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) * ψ t x := by ring
      _ = (p1 : ℂ) ^ (m - 1) * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) * ψ t x := by rw [hpow]
  -- Inner product of ψ(t) with ψ(t + s)
  have hψ_inner : ∀ t s : ℝ,
      qInner (ψ t) (ψ (t + s)) =
      ∑ j ∈ S, (qNormSq (v j) : ℂ) * Complex.exp (-Complex.I * (lam j : ℂ) * (s : ℂ)) := by
    intro t s
    have hlin : qInner (ψ t) (ψ (t + s)) =
        ∑ j ∈ S, ∑ l ∈ S,
          starRingEnd ℂ (Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))) *
          Complex.exp (-Complex.I * (lam l : ℂ) * ((t + s : ℝ) : ℂ)) * qInner (v j) (v l) := by
      simp only [qInner, ψ, map_sum, map_mul, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hlin]
    apply Finset.sum_congr rfl; intro j hj
    rw [← Finset.add_sum_erase S _ hj]
    have hrest : ∑ l ∈ S.erase j,
        starRingEnd ℂ (Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))) *
        Complex.exp (-Complex.I * (lam l : ℂ) * ((t + s : ℝ) : ℂ)) * qInner (v j) (v l) = 0 := by
      apply Finset.sum_eq_zero; intro l hl
      rw [hv_orth j hj l (Finset.mem_of_mem_erase hl) (Ne.symm (Finset.ne_of_mem_erase hl)), mul_zero]
    rw [hrest, add_zero, qInner_self]
    have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    rw [hconj, ← Complex.exp_add]
    have hex : Complex.I * (lam j : ℂ) * (t : ℂ) + -Complex.I * (lam j : ℂ) * ((t + s : ℝ) : ℂ) =
        -Complex.I * (lam j : ℂ) * (s : ℂ) := by push_cast; ring
    rw [hex, mul_comm]
  -- Product of block inner products ⟨f α t | f α (t + s)⟩ equals p1^(2*(m-1)) * ∑ ‖v j‖² e^{-I ω j s}!
  set R : ℝ := p1 ^ (m - 1)
  have hR_pos : 0 < R := pow_pos hp1_pos (m - 1)
  have hR2_ne : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (sq_pos_of_pos hR_pos))
  let Φ : ℝ → ℂ := fun s => ∑ j ∈ S, (qNormSq (v j) : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))
  have hprod_f_inner : ∀ t s : ℝ,
      ∏ α : Fin m, blockInner P α (f α t) (f α (t + s)) = ((R ^ 2 : ℝ) : ℂ) * Φ s := by
    intro t s
    rw [← qInner_prod_eq_prod_blockInner P (fun α => f α t) (fun α => f α (t + s))]
    have h1 : (fun x => ∏ α, f α t (restrictBasis P α x)) =
        fun x => (R : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) * ψ t x := by
      ext x; simpa [R] using hf_prod_eq t x
    have h2 : (fun x => ∏ α, f α (t + s) (restrictBasis P α x)) =
        fun x => (R : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * ((t + s : ℝ) : ℂ)) * ψ (t + s) x := by
      ext x; simpa [R] using hf_prod_eq (t + s) x
    rw [h1, h2]
    have hpull : qInner (fun x => (R : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ)) * ψ t x)
        (fun x => (R : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * ((t + s : ℝ) : ℂ)) * ψ (t + s) x) =
        ((R ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * (s : ℂ)) * qInner (ψ t) (ψ (t + s)) := by
      simp only [qInner, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (lam j_min : ℂ) * (t : ℂ))) =
          Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_conj]; simp
      rw [hconj]
      have hexp : Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (lam j_min : ℂ) * ((t + s : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (lam j_min : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (R : ℂ) * Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) * starRingEnd ℂ (ψ t x) *
            ((R : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * ((t + s : ℝ) : ℂ)) * ψ (t + s) x)
          = (R : ℂ) ^ 2 * (Complex.exp (-Complex.I * (lam j_min : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (lam j_min : ℂ) * ((t + s : ℝ) : ℂ))) *
            (starRingEnd ℂ (ψ t x) * ψ (t + s) x) := by ring
        _ = ((R ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (lam j_min : ℂ) * (s : ℂ)) *
            (starRingEnd ℂ (ψ t x) * ψ (t + s) x) := by rw [hexp]; push_cast; ring
    rw [hpull, hψ_inner t s, mul_assoc]
    congr 1
    simp only [Φ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [show Complex.exp (Complex.I * (lam j_min : ℂ) * (s : ℂ)) *
          ((qNormSq (v j) : ℂ) * Complex.exp (-Complex.I * (lam j : ℂ) * (s : ℂ))) =
        (qNormSq (v j) : ℂ) * (Complex.exp (Complex.I * (lam j_min : ℂ) * (s : ℂ)) *
          Complex.exp (-Complex.I * (lam j : ℂ) * (s : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 2; simp only [ω]; push_cast; ring
  -- Expand blockInner P α (f α t) (f α (t + s)) as an exponential polynomial in t over Δ = ω(S) - ω(S)
  let Δ : Finset ℝ := (S ×ˢ S).image (fun jl => ω jl.1 - ω jl.2)
  let coeff : Fin m → ℝ → ℝ → ℂ := fun α ν s =>
    ∑ jl ∈ (S ×ˢ S).filter (fun jl => ω jl.1 - ω jl.2 = ν),
      Complex.exp (-Complex.I * (ω jl.2 : ℂ) * (s : ℂ)) * blockInner P α (w α jl.1) (w α jl.2)
  have hf_inner_exp : ∀ (α : Fin m) (t s : ℝ),
      blockInner P α (f α t) (f α (t + s)) =
      ∑ ν ∈ Δ, coeff α ν s * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) := by
    intro α t s
    have h1 : blockInner P α (f α t) (f α (t + s)) =
        ∑ jl ∈ S ×ˢ S,
          (Complex.exp (-Complex.I * (ω jl.2 : ℂ) * (s : ℂ)) * blockInner P α (w α jl.1) (w α jl.2)) *
          Complex.exp (Complex.I * ((ω jl.1 - ω jl.2 : ℝ) : ℂ) * (t : ℂ)) := by
      simp only [blockInner, f, map_sum, map_mul, Finset.sum_mul_sum, Finset.sum_product]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro b _
      have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) =
          Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_conj]; simp
      rw [hconj]
      have hexp : Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (ω l : ℂ) * ((t + s : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (ω l : ℂ) * (s : ℂ)) *
          Complex.exp (Complex.I * ((ω j - ω l : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ)) * starRingEnd ℂ (w α j b) *
            (Complex.exp (-Complex.I * (ω l : ℂ) * ((t + s : ℝ) : ℂ)) * w α l b)
          = (Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (ω l : ℂ) * ((t + s : ℝ) : ℂ))) *
            (starRingEnd ℂ (w α j b) * w α l b) := by ring
        _ = Complex.exp (-Complex.I * (ω l : ℂ) * (s : ℂ)) *
              (starRingEnd ℂ (w α j b) * w α l b) *
            Complex.exp (Complex.I * ((ω j - ω l : ℝ) : ℂ) * (t : ℂ)) := by rw [hexp]; ring
    rw [h1]
    simp only [coeff, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun jl => ω jl.1 - ω jl.2) (t := Δ)
      (fun jl hjl => Finset.mem_image.2 ⟨jl, hjl, rfl⟩)]
    apply Finset.sum_congr rfl; intro ν _
    apply Finset.sum_congr rfl; intro jl hjl
    rw [(Finset.mem_filter.1 hjl).2]
  -- At s = 0, Φ 0 = 1, so for each α, the support F α 0 has card 1, and since blockNormSq(f α t) > 0
  -- is real, its unique frequency is 0, hence coeff α 0 0 ≠ 0!
  have hΦ0 : Φ 0 = 1 := by
    simp only [Φ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact_mod_cast hv_norm
  have hcoeff0_ne : ∀ α : Fin m, coeff α 0 0 ≠ 0 := by
    let F0 : Fin m → Finset ℝ := fun α => Δ.filter (fun ν => coeff α ν 0 ≠ 0)
    have hprod0 : ∀ t : ℝ, ∏ α : Fin m, ∑ ν ∈ F0 α, coeff α ν 0 * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) =
        ((R ^ 2 : ℝ) : ℂ) := by
      intro t
      have h := hprod_f_inner t 0
      rw [hΦ0, mul_one] at h
      rw [← h]
      apply Finset.prod_congr rfl; intro α _
      rw [hf_inner_exp α t 0]
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun ν hν hnot => ?_)
      simp only [F0, Finset.mem_filter, hν, true_and, not_not] at hnot
      simp [hnot]
    have hcard1 := exp_poly_prod_const_implies_card_eq_one F0 (fun α ν => coeff α ν 0)
      (fun α ν hν => (Finset.mem_filter.1 hν).2) hR2_ne hprod0
    intro α
    obtain ⟨ν₀, hν₀⟩ := Finset.card_eq_one.1 (hcard1 α)
    have hν₀_mem : ν₀ ∈ F0 α := hν₀ ▸ Finset.mem_singleton_self ν₀
    have hc_ne : coeff α ν₀ 0 ≠ 0 := (Finset.mem_filter.1 hν₀_mem).2
    -- Show ν₀ = 0 because blockInner P α (f α t) (f α t) = blockNormSq ≥ 0 is real and positive!
    have hf_val : ∀ t : ℝ, (blockNormSq P α (f α t) : ℂ) =
        coeff α ν₀ 0 * Complex.exp (Complex.I * (ν₀ : ℂ) * (t : ℂ)) := by
      intro t
      have h0 := hf_inner_exp α t 0
      rw [add_zero] at h0
      rw [← blockInner_self, h0]
      have hsub : ∑ ν ∈ Δ, coeff α ν 0 * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) =
          ∑ ν ∈ F0 α, coeff α ν 0 * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun ν hν hnot => ?_)
        simp only [F0, Finset.mem_filter, hν, true_and, not_not] at hnot
        simp [hnot]
      rw [hsub, hν₀, Finset.sum_singleton]
    have hν₀_zero : ν₀ = 0 := by
      by_contra hne
      -- Take t = π / ν₀: exp(I * π) = -1, so blockNormSq(t) = -blockNormSq(0), impossible since > 0!
      have h0 := hf_val 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
      have hpi := hf_val (Real.pi / ν₀)
      have hexp_pi : Complex.exp (Complex.I * (ν₀ : ℂ) * ((Real.pi / ν₀ : ℝ) : ℂ)) = -1 := by
        have h1 : Complex.I * (ν₀ : ℂ) * ((Real.pi / ν₀ : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
          have hneC : (ν₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
          push_cast; field_simp
        rw [h1, Complex.exp_pi_mul_I]
      rw [hexp_pi, mul_neg_one, ← h0] at hpi
      have hreal : blockNormSq P α (f α (Real.pi / ν₀)) = -blockNormSq P α (f α 0) :=
        Complex.ofReal_injective (by simpa using hpi)
      have hnn1 : 0 ≤ blockNormSq P α (f α (Real.pi / ν₀)) :=
        Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
      have hpos0 : 0 < blockNormSq P α (f α 0) := by
        have hnn0 : 0 ≤ blockNormSq P α (f α 0) :=
          Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
        have hne0 : blockNormSq P α (f α 0) ≠ 0 := by
          intro hzero; rw [hzero, Complex.ofReal_zero] at h0; exact hc_ne h0.symm
        exact lt_of_le_of_ne hnn0 (Ne.symm hne0)
      linarith
    exact hν₀_zero ▸ hc_ne
  -- By continuity at s = 0, there is δ > 0 such that for all s ∈ [-δ, δ],
  -- Φ s ≠ 0 and coeff α 0 s ≠ 0 for all α!
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hcoeff_cont : ∀ α ν, Continuous (coeff α ν) := fun α ν =>
    continuous_finsetSum _ (fun jl _ =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
  have hev_Φ : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s ≠ 0 :=
    hΦ_cont.continuousAt.eventually_ne (by rw [hΦ0]; exact one_ne_zero)
  have hev_c : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ α : Fin m, coeff α 0 s ≠ 0 := by
    rw [Filter.eventually_all]
    intro α
    exact (hcoeff_cont α 0).continuousAt.eventually_ne (hcoeff0_ne α)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev_Φ.and hev_c)
  -- For every s ∈ [-δ/2, δ/2], F α s = {0}, so coeff α ν s = 0 for all ν ≠ 0!
  have hcoeff_zero_near : ∀ (α : Fin m) (ν : ℝ), ν ∈ Δ → ν ≠ 0 →
      ∀ s ∈ Set.Icc (-(δ / 2)) (δ / 2), coeff α ν s = 0 := by
    intro α ν hν hν0 s hs
    have hs_ball : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨hΦs, hcs0⟩ := hball hs_ball
    let Fs : Fin m → Finset ℝ := fun β => Δ.filter (fun μ => coeff β μ s ≠ 0)
    have hprods : ∀ t : ℝ, ∏ β : Fin m, ∑ μ ∈ Fs β, coeff β μ s * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) =
        ((R ^ 2 : ℝ) : ℂ) * Φ s := by
      intro t
      rw [← hprod_f_inner t s]
      apply Finset.prod_congr rfl; intro β _
      rw [hf_inner_exp β t s]
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun μ hμ hnot => ?_)
      simp only [Fs, Finset.mem_filter, hμ, true_and, not_not] at hnot
      simp [hnot]
    have hcard1 := exp_poly_prod_const_implies_card_eq_one Fs (fun β μ => coeff β μ s)
      (fun β μ hμ => (Finset.mem_filter.1 hμ).2) (mul_ne_zero hR2_ne hΦs) hprods
    -- Since 0 ∈ Fs α and (Fs α).card = 1, Fs α = {0}, so ν ∉ Fs α!
    have h0_mem : (0 : ℝ) ∈ Fs α := by
      refine Finset.mem_filter.2 ⟨?_, hcs0 α⟩
      exact Finset.mem_image.2 ⟨(j_min, j_min), Finset.mem_product.2 ⟨hj_min, hj_min⟩, sub_self _⟩
    by_contra hne
    have hν_mem : ν ∈ Fs α := Finset.mem_filter.2 ⟨hν, hne⟩
    obtain ⟨μ₀, hμ₀⟩ := Finset.card_eq_one.1 (hcard1 α)
    rw [hμ₀, Finset.mem_singleton] at h0_mem hν_mem
    exact hν0 (hν_mem.trans h0_mem.symm)
  -- Deduce pairwise orthogonality ⟨w α j | w α l⟩ = 0 for all j ≠ l in S!
  have hw_orth : ∀ (α : Fin m) (j : ι) (_hj : j ∈ S) (l : ι) (_hl : l ∈ S), j ≠ l →
      blockInner P α (w α j) (w α l) = 0 := by
    intro α j hj l hl hjl
    set ν : ℝ := ω j - ω l
    have hν_mem : ν ∈ Δ := Finset.mem_image.2 ⟨(j, l), Finset.mem_product.2 ⟨hj, hl⟩, rfl⟩
    have hν_ne : ν ≠ 0 := by
      intro h0
      have hlam_eq : lam j = lam l := by simp only [ν, ω] at h0; linarith
      exact hjl (hlam_inj hj hl hlam_eq)
    -- coeff α ν s is a finite exponential sum in s with distinct frequencies -ω(jl.2)
    -- (injective on the fiber because ω(jl.1) = ω(jl.2) + ν and ω is injective on S!)
    let Fν := (S ×ˢ S).filter (fun jl => ω jl.1 - ω jl.2 = ν)
    have hfreq_inj : Set.InjOn (fun jl : ι × ι => -ω jl.2) (Fν : Set (ι × ι)) := by
      intro jl1 h1 jl2 h2 heq
      simp only [Finset.mem_coe, Fν, Finset.mem_filter, Finset.mem_product] at h1 h2
      have hlam2 : lam jl1.2 = lam jl2.2 := by simp only [ω] at heq; linarith
      have h2_eq : jl1.2 = jl2.2 := hlam_inj h1.1.2 h2.1.2 hlam2
      have hlam1 : lam jl1.1 = lam jl2.1 := by simp only [ω] at h1 h2; linarith [h1.2, h2.2]
      have h1_eq : jl1.1 = jl2.1 := hlam_inj h1.1.1 h2.1.1 hlam1
      exact Prod.ext h1_eq h2_eq
    have hzero_C : ∀ z : ℂ, ∑ jl ∈ Fν,
        blockInner P α (w α jl.1) (w α jl.2) * Complex.exp (Complex.I * ((-ω jl.2 : ℝ) : ℂ) * z) = 0 := by
      apply exp_sum_eq_zero_of_infinite_zeros_in_Icc Fν
        (fun jl => blockInner P α (w α jl.1) (w α jl.2)) (fun jl => -ω jl.2)
        (a := -(δ / 2)) (b := δ / 2) (A := Set.Icc (-(δ / 2)) (δ / 2))
        Set.Subset.rfl (Set.Icc_infinite (by linarith))
      intro s hs
      have h0 := hcoeff_zero_near α ν hν_mem hν_ne s hs
      rw [← h0]
      apply Finset.sum_congr rfl; intro jl _
      have hexp : Complex.exp (Complex.I * ((-ω jl.2 : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (-Complex.I * (ω jl.2 : ℂ) * (s : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp, mul_comm]
    have hall0 := exp_sum_coeff_eq_zero_of_eq_zero Fν
      (fun jl => blockInner P α (w α jl.1) (w α jl.2)) (fun jl => -ω jl.2) hfreq_inj hzero_C
    exact hall0 (j, l) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hl⟩, rfl⟩)
  -- Now compute blockInner P α (f α 0) (f α s) = ∑ j ∈ S, blockNormSq (w α j) * e^{-I ω j s}!
  have hf_inner_0s : ∀ (α : Fin m) (s : ℝ),
      blockInner P α (f α 0) (f α s) =
      ∑ j ∈ S, (blockNormSq P α (w α j) : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) := by
    intro α s
    have h1 : blockInner P α (f α 0) (f α s) =
        ∑ j ∈ S, ∑ l ∈ S, Complex.exp (-Complex.I * (ω l : ℂ) * (s : ℂ)) * blockInner P α (w α j) (w α l) := by
      simp only [blockInner, f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        map_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro b _; ring
    rw [h1]
    apply Finset.sum_congr rfl; intro j hj
    rw [← Finset.add_sum_erase S _ hj]
    have hrest : ∑ l ∈ S.erase j, Complex.exp (-Complex.I * (ω l : ℂ) * (s : ℂ)) * blockInner P α (w α j) (w α l) = 0 := by
      apply Finset.sum_eq_zero; intro l hl
      rw [hw_orth α j hj l (Finset.mem_of_mem_erase hl) (Ne.symm (Finset.ne_of_mem_erase hl)), mul_zero]
    rw [hrest, add_zero, blockInner_self, mul_comm]
  -- Define C α = ∑ j ∈ S, blockNormSq P α (w α j) > 0, and q α j = blockNormSq (w α j) / C α
  let C : Fin m → ℝ := fun α => ∑ j ∈ S, blockNormSq P α (w α j)
  have hC_eq : ∀ α, (C α : ℂ) = blockInner P α (f α 0) (f α 0) := by
    intro α
    rw [hf_inner_0s α 0]
    simp [C]
  have hprod_C : ∏ α : Fin m, C α = R ^ 2 := by
    have hC_C : ((∏ α : Fin m, C α : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [hC_eq]
      have h := hprod_f_inner 0 0
      simpa [hΦ0] using h
    exact Complex.ofReal_injective hC_C
  have hC_pos : ∀ α, 0 < C α := by
    intro α
    have hnn : 0 ≤ C α := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    have hne : C α ≠ 0 := by
      intro h0
      have hprod0 : ∏ β : Fin m, C β = 0 := Finset.prod_eq_zero (Finset.mem_univ α) h0
      linarith [hprod_C, sq_pos_of_pos hR_pos]
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  let q : Fin m → ι → ℝ := fun α j => blockNormSq P α (w α j) / C α
  have hq_nn : ∀ α j, 0 ≤ q α j := fun α j =>
    div_nonneg (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (le_of_lt (hC_pos α))
  have hq_sum : ∀ α, ∑ j ∈ S, q α j = 1 := by
    intro α
    simp only [q, ← Finset.sum_div]
    exact div_self (ne_of_gt (hC_pos α))
  -- Exact characteristic function product identity!
  have hchar : ∀ s : ℝ,
      ∑ j ∈ S, (qNormSq (v j) : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) =
      ∏ α : Fin m, ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) := by
    intro s
    have h1 := hprod_f_inner 0 s
    rw [zero_add] at h1
    have hfactor : ∀ α, ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ)) =
        (C α : ℂ)⁻¹ * blockInner P α (f α 0) (f α s) := by
      intro α
      rw [hf_inner_0s α s, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [q]; push_cast; ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [← Complex.ofReal_prod, hprod_C, h1, ← mul_assoc, inv_mul_cancel₀ hR2_ne, one_mul]
  -- Extract mean & variance additivity!
  obtain ⟨hmean, hvar⟩ := char_func_prod_implies_mean_and_var_add S (fun j => qNormSq (v j)) q ω
    hv_norm hq_sum hchar
  -- Finally, prove block orthogonality at s = T: ∑ j ∈ S, q α j * e^{-I ω j T} = 0!
  have horth_T : ∀ α : Fin m,
      ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (T : ℂ)) = 0 := by
    intro α
    -- Enough to show blockInner P α (f α 0) (f α T) = 0!
    suffices h0 : blockInner P α (f α 0) (f α T) = 0 by
      have hfactor : ∑ j ∈ S, (q α j : ℂ) * Complex.exp (-Complex.I * (ω j : ℂ) * (T : ℂ)) =
          (C α : ℂ)⁻¹ * blockInner P α (f α 0) (f α T) := by
        rw [hf_inner_0s α T, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [q]; push_cast; ring
      rw [hfactor, h0, mul_zero]
    -- Show f α 0 is supported only on all-false, and f α T is supported only on all-true!
    have hf0_supp : ∀ b : BlockBasis P α, b ≠ (fun _ => false) → f α 0 b = 0 := by
      intro b hb
      -- Pick any global x with restrictBasis P α x = b and x = false outside B_α
      let x : QubitBasis N := fun i => if h : i ∈ P.block α then b ⟨i, h⟩ else false
      have hx_ne : x ≠ (fun _ => false) := by
        intro hxeq
        apply hb; ext ⟨i, hi⟩
        have := congrFun hxeq i
        simpa [x, hi] using this
      have hψ0_zero : ψ 0 x = 0 := by
        have : ψ 0 x = ∑ j ∈ S, v j x := by simp [ψ]
        rw [this, congrFun hinit x, allDown, if_neg hx_ne]
      have hprod0 := hf_prod_eq 0 x
      rw [hψ0_zero, mul_zero] at hprod0
      -- For β ≠ α, restrictBasis P β x = (fun _ => false); and f β 0 (fun _ => false) ≠ 0!
      have hfalse_ne : ∀ β : Fin m, f β 0 (fun _ => false) ≠ 0 := by
        intro β
        have hall0 := hf_prod_eq 0 (fun _ => false)
        have hψ0_one : ψ 0 (fun _ => false) = 1 := by
          have : ψ 0 (fun _ => false) = ∑ j ∈ S, v j (fun _ => false) := by simp [ψ]
          rw [this, congrFun hinit (fun _ => false), allDown, if_pos rfl]
        rw [hψ0_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hall0
        have hne_p : ∏ γ : Fin m, f γ 0 (restrictBasis P γ (fun _ => false)) ≠ 0 := by
          rw [hall0]; exact pow_ne_zero (m - 1) hp1_ne
        exact Finset.prod_ne_zero_iff.1 hne_p β (Finset.mem_univ β)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)] at hprod0
      have hres_α : restrictBasis P α x = b := by ext ⟨i, hi⟩; simp [restrictBasis, x, hi]
      have hres_other : ∀ β ∈ Finset.univ.erase α, restrictBasis P β x = (fun _ => false) := by
        intro β hβ; ext ⟨i, hi⟩
        have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α (Finset.ne_of_mem_erase hβ)) hi
        simp [restrictBasis, x, hnot]
      rw [hres_α] at hprod0
      have hprod_other_ne : ∏ β ∈ Finset.univ.erase α, f β 0 (restrictBasis P β x) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro β hβ
        rw [hres_other β hβ]
        exact hfalse_ne β
      exact (mul_eq_zero.1 hprod0).resolve_right hprod_other_ne
    have hfT_supp : ∀ b : BlockBasis P α, b ≠ (fun _ => true) → f α T b = 0 := by
      intro b hb
      let x : QubitBasis N := fun i => if h : i ∈ P.block α then b ⟨i, h⟩ else true
      have hx_ne : x ≠ (fun _ => true) := by
        intro hxeq
        apply hb; ext ⟨i, hi⟩
        have := congrFun hxeq i
        simpa [x, hi] using this
      have hψT_zero : ψ T x = 0 := by
        have := congrFun hfinal x
        simpa [ψ, allUp, if_neg hx_ne] using this
      have hprodT := hf_prod_eq T x
      rw [hψT_zero, mul_zero] at hprodT
      have htrue_ne : ∀ β : Fin m, f β T (fun _ => true) ≠ 0 := by
        intro β
        have hallT := hf_prod_eq T (fun _ => true)
        have hψT_one : ψ T (fun _ => true) = Complex.exp (Complex.I * (θ : ℂ)) := by
          have := congrFun hfinal (fun _ => true)
          simpa [ψ, allUp] using this
        rw [hψT_one] at hallT
        have hne_p : ∏ γ : Fin m, f γ T (restrictBasis P γ (fun _ => true)) ≠ 0 := by
          rw [hallT]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero (m - 1) hp1_ne) (Complex.exp_ne_zero _))
            (Complex.exp_ne_zero _)
        exact Finset.prod_ne_zero_iff.1 hne_p β (Finset.mem_univ β)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)] at hprodT
      have hres_α : restrictBasis P α x = b := by ext ⟨i, hi⟩; simp [restrictBasis, x, hi]
      have hres_other : ∀ β ∈ Finset.univ.erase α, restrictBasis P β x = (fun _ => true) := by
        intro β hβ; ext ⟨i, hi⟩
        have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α (Finset.ne_of_mem_erase hβ)) hi
        simp [restrictBasis, x, hnot]
      rw [hres_α] at hprodT
      have hprod_other_ne : ∏ β ∈ Finset.univ.erase α, f β T (restrictBasis P β x) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro β hβ
        rw [hres_other β hβ]
        exact htrue_ne β
      exact (mul_eq_zero.1 hprodT).resolve_right hprod_other_ne
    -- Now every term in blockInner P α (f α 0) (f α T) is 0 because P.block α is nonempty!
    unfold blockInner
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbf : b = (fun _ => false)
    · have hbt : b ≠ (fun _ => true) := by
        intro htrue
        obtain ⟨i, hi⟩ := P.nonempty α
        have h1 : b ⟨i, hi⟩ = false := congrFun hbf ⟨i, hi⟩
        have h2 : b ⟨i, hi⟩ = true := congrFun htrue ⟨i, hi⟩
        exact Bool.false_ne_true (h1.symm.trans h2)
      rw [hfT_supp b hbt, mul_zero]
    · rw [hf0_supp b hbf, map_zero, zero_mul]
  exact ⟨q, hq_nn, hq_sum, hmean, hvar, horth_T⟩

end O13Battery

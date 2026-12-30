import Mathlib
import IsotropicCost
import KrausChannel
import Twirling
import LOCCSchmidt
import LOCCOperationalBridge
import TerhalHorodeckiExact

/-!
# Exact Zero-Error Cost via Monotone Size-Tilted Transport & Coset Balancing

Lean 4.36.0 + Mathlib module closing **Section 2** of
`papers/isotropic-zero-error-schmidt/isotropic-zero-error-schmidt.tex`
(Theorems `thm:divisible`, `thm:overhead`, and Corollary `cor:exactcost`)
unconditionally:

1. Product depolarized maximally coherent density matrix `coherenceKernel d r`,
   its all-ones quadratic form `coherenceQ d r`, and the Cauchy–Schwarz
   factor-width lower bound `coherenceKernel_factorWidth_lower`.
2. Independent Bernoulli subgroup law `bernoulliLaw`, size-tilted law `tiltedLaw`,
   and explicit product monotone coupling `monotoneCoupling` with exact marginals.
3. General finite DAG flow decomposition (`dag_flow_decomposition`) turning any
   nonnegative acyclic flow into a nonnegative source-to-sink transport `π(V, W)`.
4. Coset-union averaged autocorrelation (`coset_union_avg_kernel_eq_and_fw`)
   giving explicit factor-width-`t * m(V)` realizations with exact affine quotient
   autocorrelation `(t - 1) / (N - 1)`.
5. Exact divisible-budget factor-width criterion (`thm_divisible_coherence_iff`),
   uniform `< 2Q` overhead bound without divisibility (`thm_overhead_coherence`),
   and exact regularized coherence cost `log₂(1 + (d - 1) r)`
   (`cor_regularized_coherence_cost`).
6. Explicit finite local unitary twirling (`1 / (d + 1)` identity +
   `d / (d + 1)` Fourier-plus-4-phase) mapping `mcEmbed (coherenceKernel d r)`
   identically to `prodIsoState d F` while preserving `IsSchmidtNumberLe k`,
   yielding the unconditional divisible & `< 2Q` isotropic Schmidt-number
   theorems (`thm_divisible_and_overhead_isotropic`), exact finite qubit
   whole-Bell-pair thresholds, and the exact regularized zero-error entanglement
   cost `log₂ max{1, d F}` in every dimension and fidelity
   (`cor_exact_zero_error_locc_cost`).
-/

namespace IsotropicZeroErrorSchmidt.MonotoneTransportCost

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib
  IsotropicZeroErrorSchmidt.KrausChannel IsotropicZeroErrorSchmidt.Twirling
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge

/-! ### Part 1: Product Alphabet, Depolarized Coherent Kernel & Lower Bound -/

/-- Product finite abelian group `G = ∏ i, ZMod (d i)`. -/
abbrev ProdGroup {n : ℕ} (d : Fin n → ℕ) := (i : Fin n) → ZMod (d i)

/-- Total dimension `D = ∏ i, d i`. -/
def prodDim {n : ℕ} (d : Fin n → ℕ) : ℕ := ∏ i : Fin n, d i

/-- Order of the coordinate subgroup `G_S`: `m(S) = ∏_{i ∈ S} d i`. -/
def subgroupOrder {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) : ℕ := ∏ i ∈ S, d i

/-- Product coherence parameter `Q = ∏ i, (1 + (d i - 1) * r i)`. -/
def coherenceQ {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (1 + ((d i : ℝ) - 1) * r i)

/-- Coordinate subgroup `G_S = {x ∈ G | ∀ i ∉ S, x i = 0}`. -/
def coordSubgroup {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (S : Finset (Fin n)) :
    Finset (ProdGroup d) :=
  Finset.univ.filter (fun x => ∀ i : Fin n, i ∉ S → x i = 0)

/-- Product depolarized maximally coherent density matrix `K_r`. -/
noncomputable def coherenceKernel {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ) :
    Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  fun x y => ((prodDim d : ℝ) : ℂ)⁻¹ *
    ∏ i : Fin n, if x i = y i then (1 : ℂ) else (r i : ℂ)

/-- Subgroup indicator kernel `D⁻¹ 1_{x - y ∈ G_S}`. -/
noncomputable def subgroupKernel {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (Fin n)) : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  fun x y => ((prodDim d : ℝ) : ℂ)⁻¹ *
    if x - y ∈ coordSubgroup d S then (1 : ℂ) else 0

private lemma prodDim_pos {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    0 < prodDim d :=
  Finset.prod_pos fun i _ => hd i

private lemma subgroupOrder_pos {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (S : Finset (Fin n)) : 0 < subgroupOrder d S :=
  Finset.prod_pos fun i _ => hd i

private lemma coherenceQ_ge_one {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ)
    (hd : ∀ i, 1 ≤ d i) (hr : ∀ i, 0 ≤ r i) :
    1 ≤ coherenceQ d r := by
  unfold coherenceQ
  have hterm : ∀ i : Fin n, 1 ≤ 1 + ((d i : ℝ) - 1) * r i := fun i => by
    have hdi : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    nlinarith [hr i]
  suffices h : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, (1 + ((d i : ℝ) - 1) * r i) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hterm a) ih

private lemma card_prodGroup {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Fintype.card (ProdGroup d) = prodDim d := by
  rw [Fintype.card_pi]
  simp [prodDim, ZMod.card]

private lemma card_coordSubgroup {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (Fin n)) :
    (coordSubgroup d S).card = subgroupOrder d S := by
  let e : {x : ProdGroup d // x ∈ coordSubgroup d S} ≃ ((i : S) → ZMod (d i.1)) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, by
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]⟩
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · have hx := (Finset.mem_filter.mp x.2).2 i hi
          simp [hi, hx]
      right_inv := fun f => by
        ext i
        simp [i.2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp only [ZMod.card, subgroupOrder]
  exact Finset.prod_coe_sort S d

private lemma hasFactorWidthLe_mono {D : Type*} {k₁ k₂ : ℕ} {K : Matrix D D ℂ}
    (hk : k₁ ≤ k₂) (hK : HasFactorWidthLe k₁ K) : HasFactorWidthLe k₂ K := by
  rcases hK with ⟨m, w, v, hw, hsupp, rfl⟩
  refine ⟨m, w, v, hw, fun j => ?_, rfl⟩
  rcases hsupp j with ⟨s, hs, hv⟩
  exact ⟨s, le_trans hs hk, hv⟩

private lemma hasFactorWidthLe_add {D : Type*} {k : ℕ} {K₁ K₂ : Matrix D D ℂ}
    (h₁ : HasFactorWidthLe k K₁) (h₂ : HasFactorWidthLe k K₂) :
    HasFactorWidthLe k (K₁ + K₂) := by
  rcases h₁ with ⟨m₁, w₁, v₁, hw₁, hs₁, rfl⟩
  rcases h₂ with ⟨m₂, w₂, v₂, hw₂, hs₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append w₁ w₂, Fin.append v₁ v₂, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa [Fin.append_left] using hw₁ a
    · intro b; simpa [Fin.append_right] using hw₂ b
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa [Fin.append_left] using hs₁ a
    · intro b; simpa [Fin.append_right] using hs₂ b
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private lemma hasFactorWidthLe_smul {D : Type*} {k : ℕ} {c : ℝ} {K : Matrix D D ℂ}
    (hc : 0 ≤ c) (hK : HasFactorWidthLe k K) :
    HasFactorWidthLe k (((c : ℝ) : ℂ) • K) := by
  rcases hK with ⟨m, w, v, hw, hs, rfl⟩
  refine ⟨m, fun j => c * w j, v, fun j => mul_nonneg hc (hw j), hs, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, Complex.ofReal_mul]

private lemma hasFactorWidthLe_zero {D : Type*} (k : ℕ) :
    HasFactorWidthLe k (0 : Matrix D D ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

private lemma hasFactorWidthLe_finset_sum {D ι : Type*} {k : ℕ} (s : Finset ι)
    (c : ι → ℝ) (K : ι → Matrix D D ℂ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hK : ∀ i ∈ s, HasFactorWidthLe k (K i)) :
    HasFactorWidthLe k (∑ i ∈ s, ((c i : ℝ) : ℂ) • K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFactorWidthLe_zero k
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasFactorWidthLe_add
      (hasFactorWidthLe_smul (hc a (Finset.mem_insert_self a t))
        (hK a (Finset.mem_insert_self a t)))
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hK i (Finset.mem_insert_of_mem hi)))

/-- 1. Exact trace and all-ones quadratic form of `coherenceKernel d r`. -/
theorem coherenceKernel_trace_and_allOnes_quadForm {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i) (r : Fin n → ℝ) :
    Matrix.trace (coherenceKernel d r) = 1 ∧
    ∑ x : ProdGroup d, ∑ y : ProdGroup d, coherenceKernel d r x y =
      (coherenceQ d r : ℂ) := by
  have hD : (prodDim d : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (prodDim_pos d hd))
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, coherenceKernel, ↓reduceIte,
      Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
      card_prodGroup, nsmul_eq_mul]
    exact mul_inv_cancel₀ hD
  · have hrow : ∀ x : ProdGroup d,
        ∑ y : ProdGroup d, (∏ i : Fin n, if x i = y i then (1 : ℂ) else (r i : ℂ)) =
          (coherenceQ d r : ℂ) := by
      intro x
      rw [← Fintype.prod_sum (fun i (y : ZMod (d i)) => if x i = y then (1 : ℂ) else (r i : ℂ))]
      unfold coherenceQ
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsplit :
          ∑ y : ZMod (d i), (if x i = y then (1 : ℂ) else (r i : ℂ)) =
          (1 : ℂ) + ∑ y ∈ Finset.univ.erase (x i), (r i : ℂ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x i))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun y hy => ?_
        have hne : x i ≠ y := Ne.symm (Finset.ne_of_mem_erase hy)
        simp [hne]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hdi : 1 ≤ d i := hd i
      rw [Nat.cast_sub hdi, Nat.cast_one]
    simp only [coherenceKernel]
    simp_rw [← Finset.mul_sum, hrow]
    simp only [Finset.sum_const, Finset.card_univ, card_prodGroup, nsmul_eq_mul]
    have hD' : (prodDim d : ℂ) ≠ 0 := by simpa using hD
    push_cast
    field_simp [hD']

/-- 2. Cauchy–Schwarz lower bound: `HasFactorWidthLe k (coherenceKernel d r) → Q ≤ k`. -/
theorem coherenceKernel_factorWidth_lower {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i) (r : Fin n → ℝ)
    (hfw : HasFactorWidthLe k (coherenceKernel d r)) :
    coherenceQ d r ≤ (k : ℝ) := by
  have ⟨htr, hquad⟩ := coherenceKernel_trace_and_allOnes_quadForm d hd r
  rcases hfw with ⟨m, w, v, hw, hsupp, hK⟩
  have hterm : ∀ j : Fin m,
      (∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y).re ≤
      (k : ℝ) * (Matrix.trace (pureState (v j))).re := by
    intro j
    rcases hsupp j with ⟨s, hs, hv⟩
    have hsum : ∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y =
        (∑ x : ProdGroup d, v j x) * star (∑ y : ProdGroup d, v j y) := by
      rw [star_sum, Finset.sum_mul_sum]
      rfl
    have hre_lhs : (∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y).re =
        ‖∑ x ∈ s, v j x‖ ^ 2 := by
      rw [hsum]
      have hnorm : ((∑ x : ProdGroup d, v j x) * star (∑ y : ProdGroup d, v j y)).re =
          ‖∑ x : ProdGroup d, v j x‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm]
      congr 2
      symm
      exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hv x hx
    have hre_rhs : (Matrix.trace (pureState (v j))).re = ∑ x ∈ s, ‖v j x‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, pureState, Complex.re_sum]
      have hsq : ∀ x : ProdGroup d, (v j x * star (v j x)).re = ‖v j x‖ ^ 2 := fun x => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hsq]
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx => ?_
      rw [hv x hx, norm_zero, zero_pow two_ne_zero]
    rw [hre_lhs, hre_rhs]
    have h1 : ‖∑ x ∈ s, v j x‖ ^ 2 ≤ (∑ x ∈ s, ‖v j x‖) ^ 2 := by
      have htri : ‖∑ x ∈ s, v j x‖ ≤ ∑ x ∈ s, ‖v j x‖ := norm_sum_le s (v j)
      nlinarith [norm_nonneg (∑ x ∈ s, v j x), htri]
    have hcs : (∑ x ∈ s, (1 : ℝ) * ‖v j x‖) ^ 2 ≤
        (∑ _x ∈ s, (1 : ℝ) ^ 2) * (∑ x ∈ s, ‖v j x‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖v j x‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : (s.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs
    have hsum_nn : 0 ≤ ∑ x ∈ s, ‖v j x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    calc ‖∑ x ∈ s, v j x‖ ^ 2
        ≤ (∑ x ∈ s, ‖v j x‖) ^ 2 := h1
      _ ≤ (s.card : ℝ) * ∑ x ∈ s, ‖v j x‖ ^ 2 := hcs
      _ ≤ (k : ℝ) * ∑ x ∈ s, ‖v j x‖ ^ 2 := mul_le_mul_of_nonneg_right hcard hsum_nn
  have hQ_eq : coherenceQ d r =
      ∑ j : Fin m, w j * (∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y).re := by
    have h1 : coherenceQ d r =
        (∑ x : ProdGroup d, ∑ y : ProdGroup d, coherenceKernel d r x y).re := by
      rw [hquad, Complex.ofReal_re]
    have h2 : (∑ x : ProdGroup d, ∑ y : ProdGroup d,
        (∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v j)) x y) =
        ∑ j : Fin m, ((w j : ℝ) : ℂ) *
          (∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      trans (∑ x : ProdGroup d, ∑ j : Fin m,
          ∑ y : ProdGroup d, ((w j : ℝ) : ℂ) * pureState (v j) x y)
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [h1, hK, h2, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]
  have htr_eq : (1 : ℝ) = ∑ j : Fin m, w j * (Matrix.trace (pureState (v j))).re := by
    have h1 : (1 : ℝ) = (Matrix.trace (coherenceKernel d r)).re := by rw [htr]; simp
    rw [h1, hK, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Matrix.trace_smul, smul_eq_mul]
      simp [Complex.mul_re]
  calc coherenceQ d r
      = ∑ j : Fin m, w j * (∑ x : ProdGroup d, ∑ y : ProdGroup d, pureState (v j) x y).re := hQ_eq
    _ ≤ ∑ j : Fin m, w j * ((k : ℝ) * (Matrix.trace (pureState (v j))).re) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hw j)
    _ = (k : ℝ) * ∑ j : Fin m, w j * (Matrix.trace (pureState (v j))).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (k : ℝ) := by rw [← htr_eq, mul_one]

/-! ### Part 2: Bernoulli Law, Size-Tilted Law & Monotone Coupling -/

/-- Independent Bernoulli law `μ(S) = (∏_{i ∈ S} r i) (∏_{i ∉ S} (1 - r i))`. -/
def bernoulliLaw {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))

/-- Tilted coordinate inclusion probability `q_i = d_i r_i / (1 + (d_i - 1) r_i)`. -/
noncomputable def tiltedProb (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * r / (1 + ((d : ℝ) - 1) * r)

/-- Size-tilted law `ν(S) = m(S) μ(S) / Q`. -/
noncomputable def tiltedLaw {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (subgroupOrder d S : ℝ) * bernoulliLaw r S / coherenceQ d r

/-- Explicit product monotone coupling `γ(V, W)` from `μ` to `ν` supported on `V ⊆ W`. -/
noncomputable def monotoneCoupling {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ)
    (V W : Finset (Fin n)) : ℝ :=
  if V ⊆ W then
    (∏ i ∈ V, r i) *
    (∏ i ∈ W \ V, (tiltedProb (d i) (r i) - r i)) *
    (∏ i ∈ Wᶜ, (1 - tiltedProb (d i) (r i)))
  else 0

private lemma prod_add_finset_univ {n : ℕ} (a b : Fin n → ℝ) :
    ∏ i : Fin n, (a i + b i) =
      ∑ S : Finset (Fin n), (∏ i ∈ S, a i) * (∏ i ∈ Sᶜ, b i) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
  congr 1

/-- 3. Bernoulli law properties, expected subgroup order `Q`, and subgroup autocorrelation. -/
theorem bernoulliLaw_props_and_autocorrelation {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    (∀ S : Finset (Fin n), 0 ≤ bernoulliLaw r S) ∧
    (∑ S : Finset (Fin n), bernoulliLaw r S = 1) ∧
    (∑ S : Finset (Fin n), (subgroupOrder d S : ℝ) * bernoulliLaw r S = coherenceQ d r) ∧
    (∀ x : ProdGroup d,
      ∑ S : Finset (Fin n), (if x ∈ coordSubgroup d S then bernoulliLaw r S else 0) =
        ∏ i : Fin n, if x i = 0 then (1 : ℝ) else r i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (hr i).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hr i).2)
  · have h := prod_add_finset_univ r (fun i => 1 - r i)
    have h1 : ∏ i : Fin n, (r i + (1 - r i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => by ring
    rw [← h1, h]
    rfl
  · have h := prod_add_finset_univ (fun i => (d i : ℝ) * r i) (fun i => 1 - r i)
    have h1 : ∏ i : Fin n, ((d i : ℝ) * r i + (1 - r i)) = coherenceQ d r := by
      unfold coherenceQ
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [← h1, h]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [subgroupOrder, bernoulliLaw, Nat.cast_prod, Finset.prod_mul_distrib, mul_assoc]
  · intro x
    let suppX : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
    have hmem : ∀ S : Finset (Fin n), x ∈ coordSubgroup d S ↔ suppX ⊆ S := by
      intro S
      simp only [coordSubgroup, suppX, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.subset_iff]
      constructor
      · intro h i hi
        by_contra hni
        exact hi (h i hni)
      · intro h i hni
        by_contra hne
        exact hni (h hne)
    have hsum_eq :
        ∑ S : Finset (Fin n), (if x ∈ coordSubgroup d S then bernoulliLaw r S else 0) =
        ∑ T ∈ suppXᶜ.powerset, bernoulliLaw r (suppX ∪ T) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S \ suppX) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff,
          Finset.mem_compl]
        intro i hi; exact hi.2
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 : suppX ⊆ S₁ := (hmem S₁).mp (Finset.mem_filter.mp hS₁).2
        have h2 : suppX ⊆ S₂ := (hmem S₂).mp (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
      · intro T hT
        refine ⟨suppX ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
          exact Finset.subset_union_left
        · have hdisj : Disjoint suppX T := by
            rw [Finset.disjoint_left]
            intro i hi hT'
            exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hT')) hi
          exact Finset.union_sdiff_cancel_left hdisj
      · intro S hS
        have h1 : suppX ⊆ S := (hmem S).mp (Finset.mem_filter.mp hS).2
        rw [Finset.union_sdiff_of_subset h1]
    rw [hsum_eq]
    have hfactor : ∀ T ∈ suppXᶜ.powerset,
        bernoulliLaw r (suppX ∪ T) =
        (∏ i ∈ suppX, r i) * ((∏ i ∈ T, r i) * (∏ i ∈ suppXᶜ \ T, (1 - r i))) := by
      intro T hT
      have hdisj : Disjoint suppX T := by
        rw [Finset.disjoint_left]
        intro i hi hT'
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hT')) hi
      unfold bernoulliLaw
      rw [Finset.prod_union hdisj, mul_assoc]
      congr 2
      have hcompl : (suppX ∪ T)ᶜ = suppXᶜ \ T := by
        ext i; simp
      rw [hcompl]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Finset.prod_add]
    have hone : ∏ i ∈ suppXᶜ, (r i + (1 - r i)) = 1 :=
      Finset.prod_eq_one fun i _ => by ring
    rw [hone, mul_one]
    have hprod_split :
        ∏ i : Fin n, (if x i = 0 then (1 : ℝ) else r i) =
        (∏ i ∈ suppX, (if x i = 0 then (1 : ℝ) else r i)) *
        (∏ i ∈ suppXᶜ, (if x i = 0 then (1 : ℝ) else r i)) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hprod_split]
    have hA : ∏ i ∈ suppX, (if x i = 0 then (1 : ℝ) else r i) = ∏ i ∈ suppX, r i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp [hne]
    have hB : ∏ i ∈ suppXᶜ, (if x i = 0 then (1 : ℝ) else r i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have heq : x i = 0 := by
        by_contra hne
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [heq]
    rw [hA, hB, mul_one]

/-- 4. Monotone coupling nonnegativity, inclusion support, and exact marginals `μ` and `ν`. -/
theorem monotoneCoupling_marginals {n : ℕ}
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    (∀ V W, 0 ≤ monotoneCoupling d r V W) ∧
    (∀ V W, monotoneCoupling d r V W ≠ 0 → V ⊆ W) ∧
    (∀ V, ∑ W : Finset (Fin n), monotoneCoupling d r V W = bernoulliLaw r V) ∧
    (∀ W, ∑ V : Finset (Fin n), monotoneCoupling d r V W = tiltedLaw d r W) := by
  have hden_pos : ∀ i : Fin n, 0 < 1 + ((d i : ℝ) - 1) * r i := fun i => by
    have hdi : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    nlinarith [(hr i).1]
  have hq_ge : ∀ i : Fin n, r i ≤ tiltedProb (d i) (r i) := fun i => by
    unfold tiltedProb
    rw [le_div_iff₀ (hden_pos i)]
    have hdi : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    have hnonneg : 0 ≤ ((d i : ℝ) - 1) * r i * (1 - r i) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hdi) (hr i).1) (sub_nonneg.mpr (hr i).2)
    linarith
  have hq_le : ∀ i : Fin n, tiltedProb (d i) (r i) ≤ 1 := fun i => by
    unfold tiltedProb
    rw [div_le_one (hden_pos i)]
    have hdi : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    nlinarith [(hr i).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V W
    unfold monotoneCoupling
    split_ifs
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (hr i).1)
        (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq_ge i)))
        (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq_le i))
    · exact le_rfl
  · intro V W hne
    unfold monotoneCoupling at hne
    by_contra hnot
    simp [hnot] at hne
  · intro V
    have hsum : ∑ W : Finset (Fin n), monotoneCoupling d r V W =
        ∑ T ∈ Vᶜ.powerset, monotoneCoupling d r V (V ∪ T) := by
      have hflt : ∑ W : Finset (Fin n), monotoneCoupling d r V W =
          ∑ W ∈ Finset.univ.filter (fun W => V ⊆ W), monotoneCoupling d r V W := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun W _ => ?_
        unfold monotoneCoupling
        split_ifs <;> rfl
      rw [hflt]
      refine Finset.sum_bij (fun W _ => W \ V) ?_ ?_ ?_ ?_
      · intro W _
        simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_compl]
        intro i hi; exact hi.2
      · intro W₁ hW₁ W₂ hW₂ hEq
        have h1 : V ⊆ W₁ := (Finset.mem_filter.mp hW₁).2
        have h2 : V ⊆ W₂ := (Finset.mem_filter.mp hW₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
      · intro T hT
        refine ⟨V ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint V T := by
          rw [Finset.disjoint_left]
          intro i hi hT'
          exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hT')) hi
        exact Finset.union_sdiff_cancel_left hdisj
      · intro W hW
        rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2]
    rw [hsum]
    have hterm : ∀ T ∈ Vᶜ.powerset,
        monotoneCoupling d r V (V ∪ T) =
        (∏ i ∈ V, r i) *
          ((∏ i ∈ T, (tiltedProb (d i) (r i) - r i)) *
           (∏ i ∈ Vᶜ \ T, (1 - tiltedProb (d i) (r i)))) := by
      intro T hT
      have hdisj : Disjoint V T := by
        rw [Finset.disjoint_left]
        intro i hi hT'
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hT')) hi
      unfold monotoneCoupling
      simp only [Finset.subset_union_left, ↓reduceIte, Finset.union_sdiff_cancel_left hdisj, mul_assoc]
      congr 2
      have hcompl : (V ∪ T)ᶜ = Vᶜ \ T := by ext i; simp
      rw [hcompl]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_add]
    unfold bernoulliLaw
    congr 1
    refine Finset.prod_congr rfl fun i _ => by ring
  · intro W
    have hsum : ∑ V : Finset (Fin n), monotoneCoupling d r V W =
        ∑ V ∈ W.powerset,
          ((∏ i ∈ V, r i) * (∏ i ∈ W \ V, (tiltedProb (d i) (r i) - r i))) *
            (∏ i ∈ Wᶜ, (1 - tiltedProb (d i) (r i))) := by
      rw [← Finset.sum_subset (Finset.subset_univ W.powerset)]
      · refine Finset.sum_congr rfl fun V hV => ?_
        unfold monotoneCoupling
        simp only [Finset.mem_powerset.mp hV, ↓reduceIte]
      · intro V _ hV
        unfold monotoneCoupling
        simp only [show ¬(V ⊆ W) from fun h => hV (Finset.mem_powerset.mpr h), ↓reduceIte]
    rw [hsum, ← Finset.sum_mul, ← Finset.prod_add]
    have h1 : ∏ i ∈ W, (r i + (tiltedProb (d i) (r i) - r i)) =
        ∏ i ∈ W, tiltedProb (d i) (r i) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [h1]
    have hq_id : ∀ i : Fin n,
        1 - tiltedProb (d i) (r i) = (1 - r i) / (1 + ((d i : ℝ) - 1) * r i) := fun i => by
      unfold tiltedProb
      have hne : 1 + ((d i : ℝ) - 1) * r i ≠ 0 := ne_of_gt (hden_pos i)
      rw [one_sub_div hne]
      congr 1; ring
    rw [Finset.prod_congr rfl fun i _ => hq_id i]
    simp_rw [tiltedProb, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    unfold tiltedLaw subgroupOrder bernoulliLaw coherenceQ
    rw [Nat.cast_prod]
    have hQ_split :
        (∏ i : Fin n, (1 + ((d i : ℝ) - 1) * r i)) =
        (∏ i ∈ W, (1 + ((d i : ℝ) - 1) * r i)) *
        (∏ i ∈ Wᶜ, (1 + ((d i : ℝ) - 1) * r i)) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hQ_split]
    have hne1 : (∏ i ∈ W, (1 + ((d i : ℝ) - 1) * r i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hden_pos i)
    have hne2 : (∏ i ∈ Wᶜ, (1 + ((d i : ℝ) - 1) * r i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hden_pos i)
    field_simp [hne1, hne2]

/-! ### Part 3: General Finite DAG Flow Decomposition -/

/-- Net outgoing flow `out(u) - in(u)` of a flow `f`. -/
def netFlow {α : Type*} [Fintype α] (f : α → α → ℝ) (u : α) : ℝ :=
  (∑ v : α, f u v) - (∑ v : α, f v u)

private lemma sum_netFlow_eq_zero {α : Type*} [Fintype α] (f : α → α → ℝ) :
    ∑ u : α, netFlow f u = 0 := by
  simp only [netFlow, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact sub_self _

private def IsEdgePath {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsEdgePath R (b :: rest)

private lemma isEdgePath_imp {α : Type*} {R₁ R₂ : α → α → Prop} (h : ∀ a b, R₁ a b → R₂ a b) :
    ∀ {p : List α}, IsEdgePath R₁ p → IsEdgePath R₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hab, hrest⟩ => ⟨h _ _ hab, isEdgePath_imp h hrest⟩

private lemma isEdgePath_lt_all {α : Type*} [PartialOrder α] :
    ∀ {a : α} {rest : List α}, IsEdgePath (· < ·) (a :: rest) → ∀ z ∈ rest, a < z
  | _, [], _, _, h => nomatch h
  | a, b :: t, ⟨hab, hrest⟩, z, hz => by
    cases List.mem_cons.mp hz with
    | inl h => exact h ▸ hab
    | inr h => exact lt_trans hab (isEdgePath_lt_all hrest z h)

private lemma exists_sink_path {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)]
    (f : α → α → ℝ) (hf_nn : ∀ u v, 0 ≤ f u v) (hf_lt : ∀ u v, f u v ≠ 0 → u < v) :
    ∀ (k : ℕ) (u : α),
      (Finset.univ.filter (fun w : α => u < w)).card ≤ k →
      0 < ∑ w : α, f u w →
      ∃ (p : List α) (w : α),
        p.head? = some u ∧ p.getLast? = some w ∧
        u < w ∧ netFlow f w < 0 ∧
        IsEdgePath (fun a b => 0 < f a b) p := by
  intro k
  induction k with
  | zero =>
    intro u hcard hout
    exfalso
    have hex : ∃ v : α, 0 < f u v := by
      by_contra h
      push Not at h
      have h0 : ∑ v : α, f u v = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (h v) (hf_nn u v)
      linarith
    rcases hex with ⟨v, hv⟩
    have hlt : u < v := hf_lt u v (ne_of_gt hv)
    have hmem : v ∈ Finset.univ.filter (fun w : α => u < w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hpos : 0 < (Finset.univ.filter (fun w : α => u < w)).card :=
      Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ k ih =>
    intro u hcard hout
    have hex : ∃ v : α, 0 < f u v := by
      by_contra h
      push Not at h
      have h0 : ∑ v : α, f u v = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (h v) (hf_nn u v)
      linarith
    rcases hex with ⟨v, hv⟩
    have huv : u < v := hf_lt u v (ne_of_gt hv)
    by_cases hneg : netFlow f v < 0
    · exact ⟨[u, v], v, rfl, rfl, huv, hneg, ⟨hv, trivial⟩⟩
    · push Not at hneg
      have hin_pos : 0 < ∑ x : α, f x v := by
        have hle : f u v ≤ ∑ x : α, f x v :=
          Finset.single_le_sum (fun x _ => hf_nn x v) (Finset.mem_univ u)
        linarith
      have hv_out : 0 < ∑ w : α, f v w := by
        unfold netFlow at hneg
        linarith
      have hsub : (Finset.univ.filter (fun w : α => v < w)) ⊂
          (Finset.univ.filter (fun w : α => u < w)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, by simp⟩
        · intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans huv (Finset.mem_filter.mp hw).2⟩
      have hcard_v : (Finset.univ.filter (fun w : α => v < w)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      rcases ih v hcard_v hv_out with ⟨p, w, hhead, hlast, hvw, hwneg, hchain⟩
      cases p with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨u :: a :: rest, w, rfl, ?_, lt_trans huv hvw, hwneg, ⟨hv, hchain⟩⟩
        simpa using hlast

private def pathEdgeCount {α : Type*} [DecidableEq α] : List α → α → α → ℕ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: rest, x, y =>
      (if a = x ∧ b = y then 1 else 0) + pathEdgeCount (b :: rest) x y

private lemma pathEdgeCount_le_one_of_strict {α : Type*} [DecidableEq α] [PartialOrder α] :
    ∀ (p : List α) (_hp : IsEdgePath (· < ·) p) (x y : α),
      pathEdgeCount p x y ≤ 1 := by
  intro p
  induction p with
  | nil => intro _ _ _; exact Nat.zero_le 1
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _; exact Nat.zero_le 1
    | cons b tail =>
      intro hp x y
      rcases hp with ⟨hab, htail⟩
      unfold pathEdgeCount
      by_cases hxy : a = x ∧ b = y
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hzero : ∀ (b' : α) (t : List α),
            IsEdgePath (· < ·) (b' :: t) → (∀ z ∈ b' :: t, a < z) →
            pathEdgeCount (b' :: t) a b = 0 := by
          intro b' t
          induction t generalizing b' with
          | nil => intro _ _; rfl
          | cons c t iht =>
            intro hpt hgt
            rcases hpt with ⟨_, hrest⟩
            unfold pathEdgeCount
            have hbx : b' ≠ a := ne_of_gt (hgt b' List.mem_cons_self)
            simp only [hbx, false_and, ↓reduceIte, zero_add]
            exact iht c hrest (fun z hz => hgt z (List.mem_cons_of_mem b' hz))
        have hgt : ∀ z ∈ b :: tail, a < z := by
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => rw [h]; exact hab
          | inr h => exact lt_trans hab (isEdgePath_lt_all htail z h)
        rw [hzero b tail htail hgt]
      · simp only [hxy, ↓reduceIte, zero_add]
        exact ih htail x y

private lemma pathEdgeCount_pos_iff {α : Type*} [DecidableEq α] :
    ∀ (p : List α) (x y : α),
      0 < pathEdgeCount p x y ↔ (x, y) ∈ p.zip p.tail := by
  intro p
  induction p with
  | nil => intro x y; simp [pathEdgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => intro x y; simp [pathEdgeCount]
    | cons b tail =>
      intro x y
      simp only [pathEdgeCount, List.tail_cons, List.zip_cons_cons, List.mem_cons,
        Prod.mk.injEq]
      specialize ih x y
      by_cases h : a = x ∧ b = y
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp only [h, ↓reduceIte, zero_add]
        constructor
        · intro hpos; exact Or.inr (ih.mp hpos)
        · rintro (⟨h1, h2⟩ | hmem)
          · exact absurd ⟨h1.symm, h2.symm⟩ h
          · exact ih.mpr hmem

private lemma pathEdgeCount_netFlow {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (p : List α) (u w : α),
      p.head? = some u → p.getLast? = some w →
      ∀ z : α,
        ((∑ v : α, (pathEdgeCount p z v : ℝ)) - (∑ v : α, (pathEdgeCount p v z : ℝ))) =
          (if z = u then (1 : ℝ) else 0) - (if z = w then (1 : ℝ) else 0) := by
  intro p
  induction p with
  | nil => intro u _ hu; simp at hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro u w hu hw z
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hw
      subst hu; subst hw
      simp [pathEdgeCount]
    | cons b tail =>
      intro u w hu hw z
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hlast : (b :: tail).getLast? = some w := by simpa using hw
      have hrec := ih b w rfl hlast z
      have h1 : ∀ v : α, (pathEdgeCount (a :: b :: tail) z v : ℝ) =
          (if a = z ∧ b = v then (1 : ℝ) else 0) + (pathEdgeCount (b :: tail) z v : ℝ) := by
        intro v; simp only [pathEdgeCount, Nat.cast_add]; split_ifs <;> simp
      have h2 : ∀ v : α, (pathEdgeCount (a :: b :: tail) v z : ℝ) =
          (if a = v ∧ b = z then (1 : ℝ) else 0) + (pathEdgeCount (b :: tail) v z : ℝ) := by
        intro v; simp only [pathEdgeCount, Nat.cast_add]; split_ifs <;> simp
      simp_rw [h1, h2, Finset.sum_add_distrib]
      have hs1 : ∑ v : α, (if a = z ∧ b = v then (1 : ℝ) else 0) =
          if z = a then (1 : ℝ) else 0 := by
        by_cases hza : z = a
        · subst hza; simp
        · have haz : a ≠ z := Ne.symm hza
          simp [haz, hza]
      have hs2 : ∑ v : α, (if a = v ∧ b = z then (1 : ℝ) else 0) =
          if z = b then (1 : ℝ) else 0 := by
        by_cases hzb : z = b
        · subst hzb; simp
        · have hbz : b ≠ z := Ne.symm hzb
          simp [hbz, hzb]
      rw [hs1, hs2]
      linarith

private noncomputable def flowMeasure {α : Type*} [Fintype α] (f : α → α → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : α × α => 0 < f p.1 p.2)).card +
    (Finset.univ.filter (fun u : α => netFlow f u ≠ 0)).card

/-- 5. General finite DAG flow decomposition into positive-to-negative transport `π`. -/
theorem dag_flow_decomposition {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    (f : α → α → ℝ) (hf_nn : ∀ u v, 0 ≤ f u v) (hf_lt : ∀ u v, f u v ≠ 0 → u < v) :
    ∃ π : α → α → ℝ,
      (∀ u v, 0 ≤ π u v) ∧
      (∀ u v, π u v ≠ 0 → u < v ∧ 0 < netFlow f u ∧ netFlow f v < 0) ∧
      (∀ u, 0 < netFlow f u → ∑ v : α, π u v = netFlow f u) ∧
      (∀ v, netFlow f v < 0 → ∑ u : α, π u v = -netFlow f v) := by
  classical
  suffices h : ∀ (M : ℕ) (f : α → α → ℝ),
      flowMeasure f ≤ M →
      (∀ u v, 0 ≤ f u v) → (∀ u v, f u v ≠ 0 → u < v) →
      ∃ π : α → α → ℝ,
        (∀ u v, 0 ≤ π u v) ∧
        (∀ u v, π u v ≠ 0 → u < v ∧ 0 < netFlow f u ∧ netFlow f v < 0) ∧
        (∀ u, 0 < netFlow f u → ∑ v : α, π u v = netFlow f u) ∧
        (∀ v, netFlow f v < 0 → ∑ u : α, π u v = -netFlow f v) by
    exact h (flowMeasure f) f le_rfl hf_nn hf_lt
  intro M
  induction M with
  | zero =>
    intro f hM _ _
    have hnet0 : ∀ u : α, netFlow f u = 0 := by
      intro u
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun x : α => netFlow f x ≠ 0)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      unfold flowMeasure at hM
      omega
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
      fun u hu => absurd (hnet0 u) (ne_of_gt hu),
      fun v hv => absurd (hnet0 v) (ne_of_lt hv)⟩
  | succ M ih =>
    intro f hM hf_nn hf_lt
    by_cases hpos_net : ∃ u : α, 0 < netFlow f u
    · rcases hpos_net with ⟨u, hu⟩
      have hout : 0 < ∑ v : α, f u v := by
        have hin_nn : 0 ≤ ∑ v : α, f v u := Finset.sum_nonneg fun v _ => hf_nn v u
        unfold netFlow at hu
        linarith
      rcases exists_sink_path f hf_nn hf_lt (Fintype.card α) u
          (Finset.card_le_univ (Finset.univ.filter (fun w : α => u < w))) hout with
        ⟨p, w, hhead, hlast, huw, hwneg, hchain⟩
      have hstrict : IsEdgePath (· < ·) p := isEdgePath_imp (fun _ _ h => hf_lt _ _ (ne_of_gt h)) hchain
      let E : Finset (α × α) := Finset.univ.filter (fun e => 0 < pathEdgeCount p e.1 e.2)
      have hE_ne : E.Nonempty := by
        cases p with
        | nil => simp at hhead
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
            exact absurd (hhead.symm.trans hlast) (ne_of_lt huw)
          | cons b tail =>
            refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp [pathEdgeCount]
      have hE_pos : ∀ e ∈ E, 0 < f e.1 e.2 := by
        intro e he
        have hmem : (e.1, e.2) ∈ p.zip p.tail :=
          (pathEdgeCount_pos_iff p e.1 e.2).mp (Finset.mem_filter.mp he).2
        have hzip : ∀ (l : List α), IsEdgePath (fun a b => 0 < f a b) l →
            ∀ x y, (x, y) ∈ l.zip l.tail → 0 < f x y := by
          intro l
          induction l with
          | nil => intro _ _ _ h; simp at h
          | cons a rest ihl =>
            cases rest with
            | nil => intro _ _ _ h; simp at h
            | cons b t =>
              intro hc x y h
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
                Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩ | h'
              · exact hc.1
              · exact ihl hc.2 x y h'
        exact hzip p hchain e.1 e.2 hmem
      let mEdge : ℝ := E.inf' hE_ne (fun e => f e.1 e.2)
      have hmEdge_pos : 0 < mEdge := by
        rw [Finset.lt_inf'_iff]
        exact hE_pos
      let δ : ℝ := min (netFlow f u) (min (-netFlow f w) mEdge)
      have hδ_pos : 0 < δ := lt_min hu (lt_min (neg_pos.mpr hwneg) hmEdge_pos)
      have hδ_u : δ ≤ netFlow f u := min_le_left _ _
      have hδ_w : δ ≤ -netFlow f w := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_e : ∀ e ∈ E, δ ≤ f e.1 e.2 := fun e he =>
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ he))
      let f' : α → α → ℝ := fun a b => f a b - δ * (pathEdgeCount p a b : ℝ)
      have hf'_nn : ∀ a b, 0 ≤ f' a b := by
        intro a b
        dsimp only [f']
        have hle1 := pathEdgeCount_le_one_of_strict p hstrict a b
        by_cases hc : pathEdgeCount p a b = 0
        · simp [hc, hf_nn a b]
        · have hc1 : pathEdgeCount p a b = 1 := by omega
          rw [hc1, Nat.cast_one, mul_one]
          have hmem : (a, b) ∈ E :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc1]⟩
          linarith [hδ_e (a, b) hmem]
      have hf'_le : ∀ a b, f' a b ≤ f a b := fun a b => by
        dsimp only [f']
        have : 0 ≤ δ * (pathEdgeCount p a b : ℝ) :=
          mul_nonneg (le_of_lt hδ_pos) (Nat.cast_nonneg _)
        linarith
      have hf'_lt : ∀ a b, f' a b ≠ 0 → a < b := fun a b hne => by
        have hpos : 0 < f' a b := lt_of_le_of_ne (hf'_nn a b) (Ne.symm hne)
        exact hf_lt a b (ne_of_gt (lt_of_lt_of_le hpos (hf'_le a b)))
      have hnet' : ∀ z : α, netFlow f' z =
          netFlow f z - δ * ((if z = u then (1 : ℝ) else 0) - (if z = w then (1 : ℝ) else 0)) := by
        intro z
        unfold netFlow
        dsimp only [f']
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hpc := pathEdgeCount_netFlow p u w hhead hlast z
        linear_combination -δ * hpc
      have hnet'_u : netFlow f' u = netFlow f u - δ := by
        rw [hnet' u]; simp only [↓reduceIte, ne_of_lt huw]; ring
      have hnet'_w : netFlow f' w = netFlow f w + δ := by
        rw [hnet' w]; simp only [↓reduceIte, ne_of_gt huw]; ring
      have hnet'_other : ∀ z, z ≠ u → z ≠ w → netFlow f' z = netFlow f z := by
        intro z hzu hzw
        rw [hnet' z]; simp only [hzu, hzw, ↓reduceIte]; ring
      have hsub_edges :
          Finset.univ.filter (fun e : α × α => 0 < f' e.1 e.2) ⊆
          Finset.univ.filter (fun e : α × α => 0 < f e.1 e.2) := by
        intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp he).2 (hf'_le e.1 e.2)⟩
      have hsub_net :
          Finset.univ.filter (fun z : α => netFlow f' z ≠ 0) ⊆
          Finset.univ.filter (fun z : α => netFlow f z ≠ 0) := by
        intro z hz
        have hnz : netFlow f' z ≠ 0 := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hzu : z = u
        · subst hzu; exact ne_of_gt hu
        · by_cases hzw : z = w
          · subst hzw; exact ne_of_lt hwneg
          · rwa [← hnet'_other z hzu hzw]
      have hM_lt : flowMeasure f' < flowMeasure f := by
        have hle1 := Finset.card_le_card hsub_edges
        have hle2 := Finset.card_le_card hsub_net
        unfold flowMeasure
        have hcases : δ = netFlow f u ∨ δ = -netFlow f w ∨ δ = mEdge := by
          dsimp only [δ]
          rcases min_choice (netFlow f u) (min (-netFlow f w) mEdge) with h1 | h1
          · exact Or.inl h1
          · rcases min_choice (-netFlow f w) mEdge with h2 | h2
            · exact Or.inr (Or.inl (h1.trans h2))
            · exact Or.inr (Or.inr (h1.trans h2))
        rcases hcases with h1 | h2 | h3
        · have hss : Finset.univ.filter (fun z : α => netFlow f' z ≠ 0) ⊂
              Finset.univ.filter (fun z : α => netFlow f z ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset hsub_net]
            refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hu⟩, ?_⟩
            simp [hnet'_u, h1]
          have := Finset.card_lt_card hss
          omega
        · have hss : Finset.univ.filter (fun z : α => netFlow f' z ≠ 0) ⊂
              Finset.univ.filter (fun z : α => netFlow f z ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset hsub_net]
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hwneg⟩, ?_⟩
            simp [hnet'_w, h2]
          have := Finset.card_lt_card hss
          omega
        · rcases Finset.exists_mem_eq_inf' hE_ne (fun e => f e.1 e.2) with ⟨e0, he0, hfe0⟩
          have hc0 : pathEdgeCount p e0.1 e0.2 = 1 := by
            have h1 := pathEdgeCount_le_one_of_strict p hstrict e0.1 e0.2
            have h2 := (Finset.mem_filter.mp he0).2
            omega
          have hf'0 : f' e0.1 e0.2 = 0 := by
            dsimp only [f']
            rw [hc0, Nat.cast_one, mul_one, h3]
            exact sub_eq_zero.mpr hfe0.symm
          have hss : Finset.univ.filter (fun e : α × α => 0 < f' e.1 e.2) ⊂
              Finset.univ.filter (fun e : α × α => 0 < f e.1 e.2) := by
            rw [Finset.ssubset_iff_of_subset hsub_edges]
            refine ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_pos e0 he0⟩, ?_⟩
            simp [hf'0]
          have := Finset.card_lt_card hss
          omega
      rcases ih f' (by omega) hf'_nn hf'_lt with ⟨π', hπ'_nn, hπ'_supp, hπ'_out, hπ'_in⟩
      let π : α → α → ℝ := fun a b => π' a b + if a = u ∧ b = w then δ else 0
      refine ⟨π, ?_, ?_, ?_, ?_⟩
      · intro a b
        dsimp only [π]
        split_ifs
        · linarith [hπ'_nn a b]
        · simpa using hπ'_nn a b
      · intro a b hne
        dsimp only [π] at hne
        by_cases hab : a = u ∧ b = w
        · rw [hab.1, hab.2]; exact ⟨huw, hu, hwneg⟩
        · simp only [hab, ↓reduceIte, add_zero] at hne
          rcases hπ'_supp a b hne with ⟨hlt, ha', hb'⟩
          refine ⟨hlt, ?_, ?_⟩
          · by_cases hau : a = u
            · subst hau; exact hu
            · by_cases haw : a = w
              · subst haw; linarith [hnet'_w]
              · rwa [← hnet'_other a hau haw]
          · by_cases hbu : b = u
            · subst hbu; linarith [hnet'_u]
            · by_cases hbw : b = w
              · subst hbw; exact hwneg
              · rwa [← hnet'_other b hbu hbw]
      · intro a ha
        dsimp only [π]
        rw [Finset.sum_add_distrib]
        by_cases hau : a = u
        · subst hau
          have hsum_δ : ∑ b : α, (if a = a ∧ b = w then δ else 0) = δ := by simp
          rw [hsum_δ]
          by_cases hpos' : 0 < netFlow f' a
          · rw [hπ'_out a hpos', hnet'_u]; ring
          · have hzero' : netFlow f' a = 0 := le_antisymm (not_lt.mp hpos') (by linarith [hnet'_u])
            have hπ0 : ∑ b : α, π' a b = 0 := Finset.sum_eq_zero fun b _ => by
              by_contra hne
              exact absurd hzero' (ne_of_gt (hπ'_supp a b hne).2.1)
            rw [hπ0, zero_add]
            linarith [hnet'_u, hzero']
        · have hsum_0 : ∑ b : α, (if a = u ∧ b = w then δ else 0) = 0 := by simp [hau]
          rw [hsum_0, add_zero]
          have haw : a ≠ w := fun h => by subst h; linarith
          have ha' : 0 < netFlow f' a := by rwa [hnet'_other a hau haw]
          rw [hπ'_out a ha', hnet'_other a hau haw]
      · intro b hb
        dsimp only [π]
        rw [Finset.sum_add_distrib]
        by_cases hbw : b = w
        · subst hbw
          have hsum_δ : ∑ a : α, (if a = u ∧ b = b then δ else 0) = δ := by simp
          rw [hsum_δ]
          by_cases hneg' : netFlow f' b < 0
          · rw [hπ'_in b hneg', hnet'_w]; ring
          · have hzero' : netFlow f' b = 0 := le_antisymm (by linarith [hnet'_w]) (not_lt.mp hneg')
            have hπ0 : ∑ a : α, π' a b = 0 := Finset.sum_eq_zero fun a _ => by
              by_contra hne
              exact absurd hzero' (ne_of_lt (hπ'_supp a b hne).2.2)
            rw [hπ0, zero_add]
            linarith [hnet'_w, hzero']
        · have hsum_0 : ∑ a : α, (if a = u ∧ b = w then δ else 0) = 0 := by simp [hbw]
          rw [hsum_0, add_zero]
          have hbu : b ≠ u := fun h => by subst h; linarith
          have hb' : netFlow f' b < 0 := by rwa [hnet'_other b hbu hbw]
          rw [hπ'_in b hb', hnet'_other b hbu hbw]
    · push Not at hpos_net
      have hnet0 : ∀ u : α, netFlow f u = 0 := by
        intro u
        by_contra hne
        have hlt : netFlow f u < 0 := lt_of_le_of_ne (hpos_net u) hne
        have hsum_neg : ∑ x : α, netFlow f x < 0 := by
          simpa using Finset.sum_lt_sum (fun x _ => hpos_net x) ⟨u, Finset.mem_univ u, hlt⟩
        rw [sum_netFlow_eq_zero] at hsum_neg
        exact lt_irrefl 0 hsum_neg
      exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
        fun u hu => absurd (hnet0 u) (ne_of_gt hu),
        fun v hv => absurd (hnet0 v) (ne_of_lt hv)⟩

/-! ### Part 4: Coset-Union Averaged Autocorrelation -/

/-- Coordinate projection onto `S`: keeps coordinates in `S` and zeroes `Sᶜ`. -/
def projCoord {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (x : ProdGroup d) : ProdGroup d :=
  fun i => if i ∈ S then x i else 0

/-- Lifted union of `V`-cosets in `G_W` indexed by `U ⊆ G_{W \ V}`. -/
def liftCosetUnion {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (V W : Finset (Fin n)) (U : Finset (ProdGroup d)) : Finset (ProdGroup d) :=
  (coordSubgroup d W).filter (fun x => projCoord d (W \ V) x ∈ U)

/-- Translation-averaged autocorrelation kernel of a nonempty subset `A ⊆ G`. -/
noncomputable def transAvgKernel {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (A : Finset (ProdGroup d)) : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  ((prodDim d * A.card : ℝ) : ℂ)⁻¹ •
    ∑ g : ProdGroup d, pureState (fun x => if x - g ∈ A then (1 : ℂ) else 0)

/-- Uniform average of `transAvgKernel (liftCosetUnion d V W U)` over all `t`-subsets `U` of `G_{W \ V}`. -/
noncomputable def cosetAvgKernel {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (V W : Finset (Fin n)) (t : ℕ) : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  ((((coordSubgroup d (W \ V)).powersetCard t).card : ℝ) : ℂ)⁻¹ •
    ∑ U ∈ (coordSubgroup d (W \ V)).powersetCard t,
      transAvgKernel d (liftCosetUnion d V W U)

private lemma card_liftCosetUnion {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    {V W : Finset (Fin n)} (hVW : V ⊆ W)
    {U : Finset (ProdGroup d)} (hU : U ⊆ coordSubgroup d (W \ V)) :
    (liftCosetUnion d V W U).card = U.card * subgroupOrder d V := by
  let e : {x : ProdGroup d // x ∈ liftCosetUnion d V W U} ≃
      ({q : ProdGroup d // q ∈ U} × {v : ProdGroup d // v ∈ coordSubgroup d V}) :=
    { toFun := fun x =>
        (⟨projCoord d (W \ V) x.1, (Finset.mem_filter.mp x.2).2⟩,
         ⟨projCoord d V x.1, by
            simp only [coordSubgroup, projCoord, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i hi; simp [hi]⟩)
      invFun := fun p =>
        ⟨p.1.1 + p.2.1, by
          have hqW : p.1.1 ∈ coordSubgroup d (W \ V) := hU p.1.2
          simp only [liftCosetUnion, coordSubgroup, Finset.mem_filter, Finset.mem_univ,
            true_and] at hqW ⊢
          constructor
          · intro i hi
            have hi1 : i ∉ W \ V := fun h => hi (Finset.mem_sdiff.mp h).1
            have hi2 : i ∉ V := fun h => hi (hVW h)
            simp [Pi.add_apply, hqW i hi1, (Finset.mem_filter.mp p.2.2).2 i hi2]
          · have hproj : projCoord d (W \ V) (p.1.1 + p.2.1) = p.1.1 := by
              ext i
              by_cases hi : i ∈ W \ V
              · have hni : i ∉ V := (Finset.mem_sdiff.mp hi).2
                simp [projCoord, hi, Pi.add_apply, (Finset.mem_filter.mp p.2.2).2 i hni]
              · simp [projCoord, hi, hqW i hi]
            rw [hproj]
            exact p.1.2⟩
      left_inv := fun x => by
        ext i
        have hxW := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
        by_cases hiW : i ∈ W
        · by_cases hiV : i ∈ V
          · have hni : i ∉ W \ V := by simp [hiV]
            simp [projCoord, hiV, hni]
          · have hiS : i ∈ W \ V := Finset.mem_sdiff.mpr ⟨hiW, hiV⟩
            simp [projCoord, hiV, hiS]
        · have hiV : i ∉ V := fun h => hiW (hVW h)
          have hiS : i ∉ W \ V := fun h => hiW (Finset.mem_sdiff.mp h).1
          simp [projCoord, hiV, hiS, hxW i hiW]
      right_inv := fun p => by
        have hqW := (Finset.mem_filter.mp (hU p.1.2)).2
        have hvV := (Finset.mem_filter.mp p.2.2).2
        ext i
        · by_cases hi : i ∈ W \ V
          · have hni : i ∉ V := (Finset.mem_sdiff.mp hi).2
            simp [projCoord, hi, hvV i hni]
          · simp [projCoord, hi, hqW i hi]
        · by_cases hi : i ∈ V
          · have hni : i ∉ W \ V := by simp [hi]
            simp [projCoord, hi, hqW i hni]
          · simp [projCoord, hi, hvV i hi] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe, card_coordSubgroup]

private lemma choose_two_identity (N t : ℕ) (ht : 2 ≤ t) (htN : t ≤ N) :
    (N * (N - 1) * (N - 2).choose (t - 2) : ℝ) =
      (t * (t - 1) * N.choose t : ℝ) := by
  have h1 : (N - 1) * (N - 2).choose (t - 2) = (t - 1) * (N - 1).choose (t - 1) := by
    have := Nat.add_one_mul_choose_eq (N - 2) (t - 2)
    have hN1 : N - 2 + 1 = N - 1 := by omega
    have ht1 : t - 2 + 1 = t - 1 := by omega
    rw [hN1, ht1] at this
    linarith
  have h2 : N * (N - 1).choose (t - 1) = t * N.choose t := by
    have := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
    have hN1 : N - 1 + 1 = N := by omega
    have ht1 : t - 1 + 1 = t := by omega
    rw [hN1, ht1] at this
    linarith
  have hnat : N * (N - 1) * (N - 2).choose (t - 2) = t * (t - 1) * N.choose t := by
    calc N * (N - 1) * (N - 2).choose (t - 2)
        = N * ((N - 1) * (N - 2).choose (t - 2)) := by ring
      _ = N * ((t - 1) * (N - 1).choose (t - 1)) := by rw [h1]
      _ = (t - 1) * (N * (N - 1).choose (t - 1)) := by ring
      _ = (t - 1) * (t * N.choose t) := by rw [h2]
      _ = t * (t - 1) * N.choose t := by ring
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have ht1' : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  rw [← hN1, ← ht1']
  exact_mod_cast hnat

private lemma card_powersetCard_pair {α : Type*} [DecidableEq α]
    (Q : Finset α) {a b : α} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (t : ℕ) :
    ((Q.powersetCard t).filter (fun U => a ∈ U ∧ b ∈ U)).card =
      if 2 ≤ t then (Q.card - 2).choose (t - 2) else 0 := by
  by_cases ht : 2 ≤ t
  · simp only [ht, ↓reduceIte]
    let Q' : Finset α := (Q.erase a).erase b
    have hQ'_card : Q'.card = Q.card - 2 := by
      have hb' : b ∈ Q.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
      omega
    rw [← hQ'_card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun U _ => (U.erase a).erase b) ?_ ?_ ?_
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUp, haU, hbU⟩
      rcases Finset.mem_powersetCard.mp hUp with ⟨hUQ, hUc⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Q', Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, hx.2.1, hUQ hx.2.2⟩
      · have hbU' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbU⟩
        rw [Finset.card_erase_of_mem hbU', Finset.card_erase_of_mem haU, hUc]
        omega
    · intro U₁ hU₁ U₂ hU₂ hEq
      rcases Finset.mem_filter.mp hU₁ with ⟨_, ha1, hb1⟩
      rcases Finset.mem_filter.mp hU₂ with ⟨_, ha2, hb2⟩
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [ha1, ha2]
      · by_cases hxb : x = b
        · subst hxb; simp [hb1, hb2]
        · have h1 : x ∈ (U₁.erase a).erase b ↔ x ∈ U₁ := by simp [hxa, hxb]
          have h2 : x ∈ (U₂.erase a).erase b ↔ x ∈ U₂ := by simp [hxa, hxb]
          rw [← h1, ← h2, hEq]
    · intro V hV
      rcases Finset.mem_powersetCard.mp hV with ⟨hVQ', hVc⟩
      have hVQ'' : ∀ x ∈ V, x ≠ b ∧ x ≠ a ∧ x ∈ Q := fun x hx => by
        simpa [Q', Finset.mem_erase] using hVQ' hx
      have haV : a ∉ V := fun h => (hVQ'' a h).2.1 rfl
      have hbV : b ∉ V := fun h => (hVQ'' b h).1 rfl
      refine ⟨insert a (insert b V), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact hb
            · exact (hVQ'' x hx'').2.2
        · have ha_ins : a ∉ insert b V := by simp [hab, haV]
          rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbV, hVc]
          omega
      · ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxb, hxa, rfl | rfl | hxV⟩
          · exact absurd rfl hxa
          · exact absurd rfl hxb
          · exact hxV
        · intro hxV
          exact ⟨fun h => hbV (h ▸ hxV), fun h => haV (h ▸ hxV), Or.inr (Or.inr hxV)⟩
  · simp only [ht, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun U hU => ?_)
    rcases Finset.mem_filter.mp hU with ⟨hUp, haU, hbU⟩
    have hcard := (Finset.mem_powersetCard.mp hUp).2
    have hpair : ({a, b} : Finset α) ⊆ U := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haU
      · rw [Finset.mem_singleton.mp hx']; exact hbU
    have h2 : 2 ≤ U.card := by
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hab] at this
      exact this
    omega

private lemma card_powersetCard_single {α : Type*} [DecidableEq α]
    (Q : Finset α) {a : α} (ha : a ∈ Q) (t : ℕ) (ht : 1 ≤ t) :
    ((Q.powersetCard t).filter (fun U => a ∈ U)).card =
      (Q.card - 1).choose (t - 1) := by
  let Q' : Finset α := Q.erase a
  have hQ'_card : Q'.card = Q.card - 1 := Finset.card_erase_of_mem ha
  rw [← hQ'_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun U _ => U.erase a) ?_ ?_ ?_
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUp, haU⟩
    rcases Finset.mem_powersetCard.mp hUp with ⟨hUQ, hUc⟩
    rw [Finset.mem_powersetCard]
    exact ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
        hUQ (Finset.mem_erase.mp hx).2⟩,
      by rw [Finset.card_erase_of_mem haU, hUc]⟩
  · intro U₁ hU₁ U₂ hU₂ hEq
    have ha1 := (Finset.mem_filter.mp hU₁).2
    have ha2 := (Finset.mem_filter.mp hU₂).2
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha1, ha2]
    · have h1 : x ∈ U₁.erase a ↔ x ∈ U₁ := by simp [hxa]
      have h2 : x ∈ U₂.erase a ↔ x ∈ U₂ := by simp [hxa]
      rw [← h1, ← h2, hEq]
  · intro V hV
    rcases Finset.mem_powersetCard.mp hV with ⟨hVQ', hVc⟩
    have haV : a ∉ V := fun h => (Finset.mem_erase.mp (hVQ' h)).1 rfl
    refine ⟨insert a V, ?_, Finset.erase_insert haV⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha
        · exact (Finset.mem_erase.mp (hVQ' hx')).2,
      by rw [Finset.card_insert_of_notMem haV, hVc]; omega⟩,
      Finset.mem_insert_self _ _⟩

/-- 6. Coset-union averaged autocorrelation kernel: factor-width bound and exact entries. -/
theorem coset_union_avg_kernel_eq_and_fw {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    {V W : Finset (Fin n)} (hVW : V ⊂ W) {t : ℕ}
    (ht1 : 1 ≤ t) (htN : t ≤ subgroupOrder d (W \ V)) :
    HasFactorWidthLe (t * subgroupOrder d V) (cosetAvgKernel d V W t) ∧
    ∀ x y : ProdGroup d,
      cosetAvgKernel d V W t x y =
        ((prodDim d : ℝ) : ℂ)⁻¹ *
          if x - y ∈ coordSubgroup d V then (1 : ℂ)
          else if x - y ∈ coordSubgroup d W then
            ((((t : ℝ) - 1) / ((subgroupOrder d (W \ V) : ℝ) - 1) : ℝ) : ℂ)
          else 0 := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  let Q := coordSubgroup d (W \ V)
  let N := subgroupOrder d (W \ V)
  have hQcard : Q.card = N := card_coordSubgroup d (W \ V)
  have hN2 : 2 ≤ N := by
    have hne : (W \ V).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt hVW)
    rcases hne with ⟨i0, hi0⟩
    calc 2 ≤ d i0 := hd i0
      _ = d i0 * 1 := (mul_one _).symm
      _ ≤ d i0 * ∏ i ∈ (W \ V).erase i0, d i :=
          Nat.mul_le_mul_left _ (Finset.one_le_prod fun i _ => hd1 i)
      _ = N := by
          dsimp only [N, subgroupOrder]
          exact Finset.mul_prod_erase (W \ V) d hi0
  have hchoose_pos : 0 < N.choose t := Nat.choose_pos htN
  have hcard_pc : (Q.powersetCard t).card = N.choose t := by
    rw [Finset.card_powersetCard, hQcard]
  have hmV_pos : 0 < subgroupOrder d V := subgroupOrder_pos d hd1 V
  have hD_pos : 0 < prodDim d := prodDim_pos d hd1
  constructor
  · unfold cosetAvgKernel
    rw [← Complex.ofReal_inv]
    refine hasFactorWidthLe_smul (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    have hterm : ∀ U ∈ Q.powersetCard t,
        HasFactorWidthLe (t * subgroupOrder d V) (transAvgKernel d (liftCosetUnion d V W U)) := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUQ, hUc⟩
      have hcardA : (liftCosetUnion d V W U).card = t * subgroupOrder d V := by
        rw [card_liftCosetUnion d hVW.subset hUQ, hUc]
      unfold transAvgKernel
      rw [← Complex.ofReal_inv]
      refine hasFactorWidthLe_smul (inv_nonneg.mpr (by positivity)) ?_
      have h1 : ∑ g : ProdGroup d,
          pureState (fun x => if x - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) =
          ∑ g : ProdGroup d, ((1 : ℝ) : ℂ) •
            pureState (fun x => if x - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) := by
        simp
      rw [h1]
      refine hasFactorWidthLe_finset_sum Finset.univ (fun _ => (1 : ℝ)) _
        (fun _ _ => zero_le_one) (fun g _ => ?_)
      refine ⟨1, fun _ => 1, fun _ x => if x - g ∈ liftCosetUnion d V W U then 1 else 0,
        fun _ => zero_le_one, fun _ => ?_, by simp⟩
      refine ⟨(liftCosetUnion d V W U).image (fun a => a + g), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (add_left_injective g), hcardA]
      · intro x hx
        have hnot : x - g ∉ liftCosetUnion d V W U := fun hmem =>
          hx (Finset.mem_image.mpr ⟨x - g, hmem, sub_add_cancel x g⟩)
        simp [hnot]
    have hsum_eq : ∑ U ∈ Q.powersetCard t, transAvgKernel d (liftCosetUnion d V W U) =
        ∑ U ∈ Q.powersetCard t, ((1 : ℝ) : ℂ) • transAvgKernel d (liftCosetUnion d V W U) := by
      simp
    rw [hsum_eq]
    exact hasFactorWidthLe_finset_sum _ (fun _ => (1 : ℝ)) _ (fun _ _ => zero_le_one) hterm
  · intro x y
    let h := x - y
    have htrans : ∀ U ∈ Q.powersetCard t,
        transAvgKernel d (liftCosetUnion d V W U) x y =
          ((prodDim d * (t * subgroupOrder d V) : ℝ) : ℂ)⁻¹ *
            ((Finset.univ.filter (fun a : ProdGroup d =>
              a ∈ liftCosetUnion d V W U ∧ a - h ∈ liftCosetUnion d V W U)).card : ℂ) := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUQ, hUc⟩
      have hcardA : (liftCosetUnion d V W U).card = t * subgroupOrder d V := by
        rw [card_liftCosetUnion d hVW.subset hUQ, hUc]
      unfold transAvgKernel
      simp only [Matrix.smul_apply, Matrix.sum_apply, pureState, smul_eq_mul, hcardA, Nat.cast_mul]
      congr 1
      have hbij : ∑ g : ProdGroup d,
          (if x - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) *
            star (if y - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) =
          ∑ a : ProdGroup d,
            if a ∈ liftCosetUnion d V W U ∧ a - h ∈ liftCosetUnion d V W U then (1 : ℂ) else 0 := by
        refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun g => ?_
        have hsub : x - g - h = y - g := by dsimp only [h]; abel
        change (if x - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) *
            star (if y - g ∈ liftCosetUnion d V W U then (1 : ℂ) else 0) =
          if x - g ∈ liftCosetUnion d V W U ∧ x - g - h ∈ liftCosetUnion d V W U then (1 : ℂ) else 0
        rw [hsub]
        by_cases h1 : x - g ∈ liftCosetUnion d V W U <;>
        by_cases h2 : y - g ∈ liftCosetUnion d V W U <;> simp [h1, h2]
      rw [hbij, Finset.sum_boole]
    unfold cosetAvgKernel
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl htrans, ← Finset.mul_sum, hcard_pc]
    have hswap :
        ∑ U ∈ Q.powersetCard t,
          ((Finset.univ.filter (fun a : ProdGroup d =>
            a ∈ liftCosetUnion d V W U ∧ a - h ∈ liftCosetUnion d V W U)).card : ℂ) =
        ∑ a ∈ coordSubgroup d W,
          if a - h ∈ coordSubgroup d W then
            (((Q.powersetCard t).filter (fun U =>
              projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
          else 0 := by
      have hnat :
          ∑ U ∈ Q.powersetCard t,
            (Finset.univ.filter (fun a : ProdGroup d =>
              a ∈ liftCosetUnion d V W U ∧ a - h ∈ liftCosetUnion d V W U)).card =
          ∑ a ∈ coordSubgroup d W,
            if a - h ∈ coordSubgroup d W then
              ((Q.powersetCard t).filter (fun U =>
                projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card
            else 0 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        rw [← Finset.sum_subset (Finset.subset_univ (coordSubgroup d W))]
        · refine Finset.sum_congr rfl fun a ha => ?_
          by_cases hah : a - h ∈ coordSubgroup d W
          · simp only [hah, ↓reduceIte]
            refine Finset.sum_congr rfl fun U _ => ?_
            simp [liftCosetUnion, ha, hah]
          · simp only [hah, ↓reduceIte]
            refine Finset.sum_eq_zero fun U _ => ?_
            simp [liftCosetUnion, hah]
        · intro a _ ha
          refine Finset.sum_eq_zero fun U _ => ?_
          simp [liftCosetUnion, ha]
      exact_mod_cast hnat
    rw [hswap]
    have hD_ne : ((prodDim d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
    have ht_ne : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hmV_ne : ((subgroupOrder d V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hmV_pos
    have hch_ne : ((N.choose t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hchoose_pos
    have hN1_ne : (((N : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
      exact_mod_cast (by linarith : (N : ℝ) - 1 ≠ 0)
    have hmW : subgroupOrder d W = subgroupOrder d V * N := by
      dsimp only [N, subgroupOrder]
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hVW.subset]
    by_cases hhW : h ∈ coordSubgroup d W
    · have hah_in : ∀ a ∈ coordSubgroup d W, a - h ∈ coordSubgroup d W := by
        intro a ha
        simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at ha hhW ⊢
        intro i hi
        simp [Pi.sub_apply, ha i hi, hhW i hi]
      have hproj_in : ∀ a : ProdGroup d, projCoord d (W \ V) a ∈ Q := by
        intro a
        simp only [Q, coordSubgroup, projCoord, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [hi]
      by_cases hhV : h ∈ coordSubgroup d V
      · simp only [show x - y ∈ coordSubgroup d V from hhV, ↓reduceIte]
        have hproj_eq : ∀ a : ProdGroup d, projCoord d (W \ V) (a - h) = projCoord d (W \ V) a := by
          intro a; ext i
          by_cases hi : i ∈ W \ V
          · have hni : i ∉ V := (Finset.mem_sdiff.mp hi).2
            simp [projCoord, hi, Pi.sub_apply, (Finset.mem_filter.mp hhV).2 i hni]
          · simp [projCoord, hi]
        have hsum_val :
            ∑ a ∈ coordSubgroup d W,
              (if a - h ∈ coordSubgroup d W then
                (((Q.powersetCard t).filter (fun U =>
                  projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
              else 0) =
            ((subgroupOrder d V * N * (N - 1).choose (t - 1) : ℕ) : ℂ) := by
          have hterm_eq : ∀ a ∈ coordSubgroup d W,
              (if a - h ∈ coordSubgroup d W then
                (((Q.powersetCard t).filter (fun U =>
                  projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
              else 0) = (((N - 1).choose (t - 1) : ℕ) : ℂ) := by
            intro a ha
            simp only [hah_in a ha, ↓reduceIte, hproj_eq a]
            have hf : (Q.powersetCard t).filter (fun U =>
                projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) a ∈ U) =
              (Q.powersetCard t).filter (fun U => projCoord d (W \ V) a ∈ U) := by
              ext U; simp
            rw [hf, card_powersetCard_single Q (hproj_in a) t ht1, hQcard]
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, card_coordSubgroup, hmW, nsmul_eq_mul]
          push_cast; ring
        rw [hsum_val]
        have hch1 : (N * (N - 1).choose (t - 1) : ℂ) = (t * N.choose t : ℂ) := by
          have hnat : N * (N - 1).choose (t - 1) = t * N.choose t := by
            have := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
            have hN1 : N - 1 + 1 = N := by omega
            have ht1' : t - 1 + 1 = t := by omega
            rw [hN1, ht1'] at this
            linarith
          exact_mod_cast hnat
        have hD' : (prodDim d : ℂ) ≠ 0 := by simpa using hD_ne
        have ht' : (t : ℂ) ≠ 0 := by simpa using ht_ne
        have hmV' : (subgroupOrder d V : ℂ) ≠ 0 := by simpa using hmV_ne
        have hch' : (N.choose t : ℂ) ≠ 0 := by simpa using hch_ne
        push_cast
        field_simp [hD', ht', hmV', hch']
        linear_combination hch1
      · simp only [show x - y ∉ coordSubgroup d V from hhV,
          show x - y ∈ coordSubgroup d W from hhW, ↓reduceIte]
        have hproj_ne : ∀ a : ProdGroup d, projCoord d (W \ V) a ≠ projCoord d (W \ V) (a - h) := by
          intro a heq
          apply hhV
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hiV
          by_cases hiW : i ∈ W
          · have hiS : i ∈ W \ V := Finset.mem_sdiff.mpr ⟨hiW, hiV⟩
            have hi_eq := congr_fun heq i
            simp only [projCoord, hiS, ↓reduceIte, Pi.sub_apply] at hi_eq
            exact sub_eq_self.mp hi_eq.symm
          · exact (Finset.mem_filter.mp hhW).2 i hiW
        have hsum_val :
            ∑ a ∈ coordSubgroup d W,
              (if a - h ∈ coordSubgroup d W then
                (((Q.powersetCard t).filter (fun U =>
                  projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
              else 0) =
            ((subgroupOrder d V * N * (if 2 ≤ t then (N - 2).choose (t - 2) else 0) : ℕ) : ℂ) := by
          have hterm_eq : ∀ a ∈ coordSubgroup d W,
              (if a - h ∈ coordSubgroup d W then
                (((Q.powersetCard t).filter (fun U =>
                  projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
              else 0) = (((if 2 ≤ t then (N - 2).choose (t - 2) else 0) : ℕ) : ℂ) := by
            intro a ha
            simp only [hah_in a ha, ↓reduceIte]
            rw [card_powersetCard_pair Q (hproj_in a) (hproj_in (a - h)) (hproj_ne a) t, hQcard]
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, card_coordSubgroup, hmW, nsmul_eq_mul]
          push_cast; ring
        rw [hsum_val]
        by_cases ht2 : 2 ≤ t
        · simp only [ht2, ↓reduceIte]
          have hch2 : ((N : ℂ) * ((N : ℂ) - 1) * ((N - 2).choose (t - 2) : ℂ)) =
              (t : ℂ) * ((t : ℂ) - 1) * (N.choose t : ℂ) := by
            have hr := choose_two_identity N t ht2 htN
            have hr' : ((N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (t - 2) : ℝ)) =
                (t : ℝ) * ((t : ℝ) - 1) * (N.choose t : ℝ) := by
              have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
              have ht1' : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
              simpa [hN1, ht1'] using hr
            exact_mod_cast hr'
          have hD' : (prodDim d : ℂ) ≠ 0 := by simpa using hD_ne
          have ht' : (t : ℂ) ≠ 0 := by simpa using ht_ne
          have hmV' : (subgroupOrder d V : ℂ) ≠ 0 := by simpa using hmV_ne
          have hch' : (N.choose t : ℂ) ≠ 0 := by simpa using hch_ne
          have hN1' : ((N : ℂ) - 1) ≠ 0 := by simpa using hN1_ne
          have hch2' : (N : ℂ) * ((N - 2).choose (t - 2) : ℂ) =
              (t : ℂ) * ((t : ℂ) - 1) * (N.choose t : ℂ) / ((N : ℂ) - 1) := by
            rw [eq_div_iff hN1']
            linear_combination hch2
          have hN_def : subgroupOrder d (W \ V) = N := rfl
          push_cast
          rw [hN_def, mul_assoc (subgroupOrder d V : ℂ), hch2']
          field_simp [hD', ht', hmV', hch', hN1']
        · have ht_eq1 : t = 1 := by omega
          simp only [ht_eq1]
          simp
    · have hhV : h ∉ coordSubgroup d V := fun hv =>
        hhW (by
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          intro i hiW; exact hv i (fun hiV => hiW (hVW.subset hiV)))
      simp only [show x - y ∉ coordSubgroup d V from hhV,
        show x - y ∉ coordSubgroup d W from hhW, ↓reduceIte, mul_zero]
      have h0 : ∀ a ∈ coordSubgroup d W, a - h ∉ coordSubgroup d W := by
        intro a ha hah
        apply hhW
        simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at ha hah ⊢
        intro i hi
        have h1 := ha i hi
        have h2 := hah i hi
        simp only [Pi.sub_apply, h1, zero_sub, neg_eq_zero] at h2
        exact h2
      have hsum0 : ∑ a ∈ coordSubgroup d W,
          (if a - h ∈ coordSubgroup d W then
            (((Q.powersetCard t).filter (fun U =>
              projCoord d (W \ V) a ∈ U ∧ projCoord d (W \ V) (a - h) ∈ U)).card : ℂ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [h0 a ha]
      rw [hsum0, mul_zero, mul_zero]

/-! ### Part 5: Divisible-Budget Exact Factor Width & Uniform `< 2Q` Overhead -/

/-- 7. Exact subgroup-kernel decomposition `K_r = ∑_S μ(S) subgroupKernel d S`. -/
theorem coherenceKernel_eq_subgroup_avg {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    coherenceKernel d r =
      ∑ S : Finset (Fin n), ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S := by
  have hauto := (bernoulliLaw_props_and_autocorrelation d r hr).2.2.2
  ext x y
  simp only [coherenceKernel, subgroupKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hrhs : ∑ S : Finset (Fin n), ((bernoulliLaw r S : ℝ) : ℂ) *
      (((prodDim d : ℝ) : ℂ)⁻¹ * if x - y ∈ coordSubgroup d S then (1 : ℂ) else 0) =
      ((prodDim d : ℝ) : ℂ)⁻¹ *
        ((∑ S : Finset (Fin n), if x - y ∈ coordSubgroup d S then bernoulliLaw r S else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hrhs, hauto (x - y)]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i
  · simp [h, Pi.sub_apply]
  · have hne : x i - y i ≠ 0 := sub_ne_zero.mpr h
    simp [h, Pi.sub_apply, hne]

private lemma subgroupKernel_hasFactorWidthLe {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i) (S : Finset (Fin n)) :
    HasFactorWidthLe (subgroupOrder d S) (subgroupKernel d S) := by
  have hcard : (coordSubgroup d S).card = subgroupOrder d S := card_coordSubgroup d S
  have heq : subgroupKernel d S = transAvgKernel d (coordSubgroup d S) := by
    ext x y
    unfold subgroupKernel transAvgKernel
    simp only [Matrix.smul_apply, Matrix.sum_apply, pureState, smul_eq_mul, hcard]
    have hD_ne : ((prodDim d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (prodDim_pos d hd)
    have hm_ne : ((subgroupOrder d S : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (subgroupOrder_pos d hd S)
    have hbij : ∑ g : ProdGroup d,
        (if x - g ∈ coordSubgroup d S then (1 : ℂ) else 0) *
          star (if y - g ∈ coordSubgroup d S then (1 : ℂ) else 0) =
        ∑ a : ProdGroup d,
          if a ∈ coordSubgroup d S ∧ a - (x - y) ∈ coordSubgroup d S then (1 : ℂ) else 0 := by
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun g => ?_
      have hsub : x - g - (x - y) = y - g := by abel
      change (if x - g ∈ coordSubgroup d S then (1 : ℂ) else 0) *
          star (if y - g ∈ coordSubgroup d S then (1 : ℂ) else 0) =
        if x - g ∈ coordSubgroup d S ∧ x - g - (x - y) ∈ coordSubgroup d S then (1 : ℂ) else 0
      rw [hsub]
      by_cases h1 : x - g ∈ coordSubgroup d S <;>
      by_cases h2 : y - g ∈ coordSubgroup d S <;> simp [h1, h2]
    rw [hbij]
    by_cases hxy : x - y ∈ coordSubgroup d S
    · simp only [hxy, ↓reduceIte]
      have hsub_in : ∀ a : ProdGroup d, a ∈ coordSubgroup d S → a - (x - y) ∈ coordSubgroup d S := by
        intro a ha
        simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at ha hxy ⊢
        intro i hi; simp [Pi.sub_apply, ha i hi, hxy i hi]
      have hsum : ∑ a : ProdGroup d,
          (if a ∈ coordSubgroup d S ∧ a - (x - y) ∈ coordSubgroup d S then (1 : ℂ) else 0) =
          (subgroupOrder d S : ℂ) := by
        rw [Finset.sum_boole, ← hcard]
        congr 1
        apply congr_arg Finset.card
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun ha => ⟨ha, hsub_in a ha⟩⟩
      rw [hsum]
      have hD' : (prodDim d : ℂ) ≠ 0 := by simpa using hD_ne
      have hm' : (subgroupOrder d S : ℂ) ≠ 0 := by simpa using hm_ne
      push_cast
      field_simp [hD', hm']
    · simp only [hxy, ↓reduceIte, mul_zero]
      have hsum0 : ∑ a : ProdGroup d,
          (if a ∈ coordSubgroup d S ∧ a - (x - y) ∈ coordSubgroup d S then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a ∈ coordSubgroup d S
        · have hnot : a - (x - y) ∉ coordSubgroup d S := fun hah => by
            apply hxy
            simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at ha hah ⊢
            intro i hi
            have h1 := ha i hi
            have h2 := hah i hi
            simp only [Pi.sub_apply, h1, zero_sub, neg_eq_zero] at h2
            exact h2
          simp [hnot]
        · simp [ha]
      rw [hsum0, mul_zero]
  rw [heq]
  unfold transAvgKernel
  rw [← Complex.ofReal_inv]
  refine hasFactorWidthLe_smul (inv_nonneg.mpr (by positivity)) ?_
  have h1 : ∑ g : ProdGroup d,
      pureState (fun x => if x - g ∈ coordSubgroup d S then (1 : ℂ) else 0) =
      ∑ g : ProdGroup d, ((1 : ℝ) : ℂ) •
        pureState (fun x => if x - g ∈ coordSubgroup d S then (1 : ℂ) else 0) := by simp
  rw [h1]
  refine hasFactorWidthLe_finset_sum Finset.univ (fun _ => (1 : ℝ)) _
    (fun _ _ => zero_le_one) (fun g _ => ?_)
  refine ⟨1, fun _ => 1, fun _ x => if x - g ∈ coordSubgroup d S then 1 else 0,
    fun _ => zero_le_one, fun _ => ?_, by simp⟩
  refine ⟨(coordSubgroup d S).image (fun a => a + g), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective g), hcard]
  · intro x hx
    have hnot : x - g ∉ coordSubgroup d S := fun hm =>
      hx (Finset.mem_image.mpr ⟨x - g, hm, sub_add_cancel x g⟩)
    simp [hnot]

/-- Core transport recombination: decomposes `coherenceKernel d r` into neutral
subgroups `m(S) = Q` plus rounded coset-union mixtures for `V ⊂ W` with `m(V) < Q < m(W)`. -/
private lemma coherenceKernel_transport_fw {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {M : ℕ}
    (hM_eq : ∀ S : Finset (Fin n), (subgroupOrder d S : ℝ) = coherenceQ d r → subgroupOrder d S ≤ M)
    (hM_lt : ∀ S : Finset (Fin n), (subgroupOrder d S : ℝ) < coherenceQ d r →
      subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ)) ≤ M) :
    HasFactorWidthLe M (coherenceKernel d r) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  let Q := coherenceQ d r
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (coherenceQ_ge_one d r hd1 (fun i => (hr i).1))
  have ⟨hγ_nn, hγ_sub, hγ_left, hγ_right⟩ := monotoneCoupling_marginals d hd1 r hr
  have hμ_nn := (bernoulliLaw_props_and_autocorrelation d r hr).1
  let f : Finset (Fin n) → Finset (Fin n) → ℝ :=
    fun A B => if A ⊂ B then monotoneCoupling d r A B else 0
  have hf_nn : ∀ A B, 0 ≤ f A B := fun A B => by
    dsimp only [f]; split_ifs; exact hγ_nn A B; exact le_rfl
  have hf_lt : ∀ A B, f A B ≠ 0 → A < B := fun A B hne => by
    dsimp only [f] at hne; split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  have hnet_eq : ∀ S : Finset (Fin n),
      netFlow f S = bernoulliLaw r S * (1 - (subgroupOrder d S : ℝ) / Q) := by
    intro S
    have hout : ∑ B : Finset (Fin n), f S B = bernoulliLaw r S - monotoneCoupling d r S S := by
      have h1 : ∑ B : Finset (Fin n), f S B + monotoneCoupling d r S S =
          ∑ B : Finset (Fin n), monotoneCoupling d r S B := by
        have hlhs : ∑ B : Finset (Fin n), f S B =
            (∑ B ∈ Finset.univ.erase S, f S B) + f S S :=
          (Finset.sum_erase_add Finset.univ (fun B => f S B) (Finset.mem_univ S)).symm
        have hrhs : ∑ B : Finset (Fin n), monotoneCoupling d r S B =
            (∑ B ∈ Finset.univ.erase S, monotoneCoupling d r S B) + monotoneCoupling d r S S :=
          (Finset.sum_erase_add Finset.univ (fun B => monotoneCoupling d r S B) (Finset.mem_univ S)).symm
        have hself : f S S = 0 := by simp [f]
        rw [hlhs, hrhs, hself, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun B hB => ?_
        have hne : B ≠ S := Finset.ne_of_mem_erase hB
        dsimp only [f]
        by_cases hsub : S ⊆ B
        · have hlt : S ⊂ B := lt_of_le_of_ne hsub (Ne.symm hne)
          simp only [hlt, ↓reduceIte]
        · have hnot : ¬(S ⊂ B) := fun h => hsub h.subset
          simp only [hnot, ↓reduceIte]
          symm
          by_contra hc
          exact hsub (hγ_sub S B hc)
      linarith [hγ_left S]
    have hin : ∑ A : Finset (Fin n), f A S = tiltedLaw d r S - monotoneCoupling d r S S := by
      have h1 : ∑ A : Finset (Fin n), f A S + monotoneCoupling d r S S =
          ∑ A : Finset (Fin n), monotoneCoupling d r A S := by
        have hlhs : ∑ A : Finset (Fin n), f A S =
            (∑ A ∈ Finset.univ.erase S, f A S) + f S S :=
          (Finset.sum_erase_add Finset.univ (fun A => f A S) (Finset.mem_univ S)).symm
        have hrhs : ∑ A : Finset (Fin n), monotoneCoupling d r A S =
            (∑ A ∈ Finset.univ.erase S, monotoneCoupling d r A S) + monotoneCoupling d r S S :=
          (Finset.sum_erase_add Finset.univ (fun A => monotoneCoupling d r A S) (Finset.mem_univ S)).symm
        have hself : f S S = 0 := by simp [f]
        rw [hlhs, hrhs, hself, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun A hA => ?_
        have hne : A ≠ S := Finset.ne_of_mem_erase hA
        dsimp only [f]
        by_cases hsub : A ⊆ S
        · have hlt : A ⊂ S := lt_of_le_of_ne hsub hne
          simp only [hlt, ↓reduceIte]
        · have hnot : ¬(A ⊂ S) := fun h => hsub h.subset
          simp only [hnot, ↓reduceIte]
          symm
          by_contra hc
          exact hsub (hγ_sub A S hc)
      linarith [hγ_right S]
    unfold netFlow
    rw [hout, hin]
    unfold tiltedLaw
    dsimp only [Q]
    ring
  rcases dag_flow_decomposition f hf_nn hf_lt with ⟨π, hπ_nn, hπ_supp, hπ_out, hπ_in⟩
  have hα_def : ∀ V W, π V W ≠ 0 →
      (subgroupOrder d V : ℝ) < Q ∧ Q < (subgroupOrder d W : ℝ) := by
    intro V W hne
    rcases hπ_supp V W hne with ⟨_, hV, hW⟩
    rw [hnet_eq V] at hV
    rw [hnet_eq W] at hW
    have h1 : 0 < 1 - (subgroupOrder d V : ℝ) / Q := by
      by_contra hle; push Not at hle
      have : bernoulliLaw r V * (1 - (subgroupOrder d V : ℝ) / Q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hμ_nn V) hle
      linarith
    have h2 : 1 - (subgroupOrder d W : ℝ) / Q < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ bernoulliLaw r W * (1 - (subgroupOrder d W : ℝ) / Q) :=
        mul_nonneg (hμ_nn W) hge
      linarith
    constructor
    · rw [sub_pos, div_lt_one hQ_pos] at h1; exact h1
    · rw [sub_neg, one_lt_div hQ_pos] at h2; exact h2
  let α : Finset (Fin n) → Finset (Fin n) → ℝ := fun V W =>
    if (subgroupOrder d V : ℝ) < Q then Q * π V W / (Q - (subgroupOrder d V : ℝ)) else 0
  let β : Finset (Fin n) → Finset (Fin n) → ℝ := fun V W =>
    if Q < (subgroupOrder d W : ℝ) then Q * π V W / ((subgroupOrder d W : ℝ) - Q) else 0
  have hα_sum : ∀ V : Finset (Fin n), (subgroupOrder d V : ℝ) < Q →
      ∑ W : Finset (Fin n), α V W = bernoulliLaw r V := by
    intro V hV
    have hden : 0 < Q - (subgroupOrder d V : ℝ) := sub_pos.mpr hV
    simp only [α, hV, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
    by_cases hμ0 : bernoulliLaw r V = 0
    · have hnet0 : netFlow f V = 0 := by rw [hnet_eq V, hμ0, zero_mul]
      have hπ0 : ∑ W, π V W = 0 := Finset.sum_eq_zero fun W _ => by
        by_contra hne; exact absurd hnet0 (ne_of_gt (hπ_supp V W hne).2.1)
      rw [hπ0, mul_zero, zero_div, hμ0]
    · have hμpos : 0 < bernoulliLaw r V := lt_of_le_of_ne (hμ_nn V) (Ne.symm hμ0)
      have hnet_pos : 0 < netFlow f V := by
        rw [hnet_eq V]
        exact mul_pos hμpos (sub_pos.mpr ((div_lt_one hQ_pos).mpr hV))
      rw [hπ_out V hnet_pos, hnet_eq V]
      field_simp [ne_of_gt hQ_pos, ne_of_gt hden]
  have hβ_sum : ∀ W : Finset (Fin n), Q < (subgroupOrder d W : ℝ) →
      ∑ V : Finset (Fin n), β V W = bernoulliLaw r W := by
    intro W hW
    have hden : 0 < (subgroupOrder d W : ℝ) - Q := sub_pos.mpr hW
    simp only [β, hW, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
    by_cases hμ0 : bernoulliLaw r W = 0
    · have hnet0 : netFlow f W = 0 := by rw [hnet_eq W, hμ0, zero_mul]
      have hπ0 : ∑ V, π V W = 0 := Finset.sum_eq_zero fun V _ => by
        by_contra hne; exact absurd hnet0 (ne_of_lt (hπ_supp V W hne).2.2)
      rw [hπ0, mul_zero, zero_div, hμ0]
    · have hμpos : 0 < bernoulliLaw r W := lt_of_le_of_ne (hμ_nn W) (Ne.symm hμ0)
      have hnet_neg : netFlow f W < 0 := by
        rw [hnet_eq W]
        exact mul_neg_of_pos_of_neg hμpos (sub_neg.mpr ((one_lt_div hQ_pos).mpr hW))
      rw [hπ_in W hnet_neg, hnet_eq W]
      field_simp [ne_of_gt hQ_pos, ne_of_gt hden]
      ring
  have hpair_fw : ∀ V W : Finset (Fin n),
      HasFactorWidthLe M
        (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W) := by
    intro V W
    by_cases hπ0 : π V W = 0
    · have ha0 : α V W = 0 := by dsimp only [α]; split_ifs <;> simp [hπ0]
      have hb0 : β V W = 0 := by dsimp only [β]; split_ifs <;> simp [hπ0]
      rw [ha0, hb0]; simpa using hasFactorWidthLe_zero M
    · have hVW : V ⊂ W := (hπ_supp V W hπ0).1
      rcases hα_def V W hπ0 with ⟨hVQ, hQW⟩
      have hmV_pos : (0 : ℝ) < (subgroupOrder d V : ℝ) := by exact_mod_cast subgroupOrder_pos d hd1 V
      have hratio_gt1 : 1 < Q / (subgroupOrder d V : ℝ) := (one_lt_div hmV_pos).mpr hVQ
      let N := subgroupOrder d (W \ V)
      have hmW : subgroupOrder d W = subgroupOrder d V * N := by
        dsimp only [N, subgroupOrder]
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hVW.subset]
      have hratio_ltN : Q / (subgroupOrder d V : ℝ) < (N : ℝ) := by
        rw [div_lt_iff₀ hmV_pos]
        have : (subgroupOrder d W : ℝ) = (N : ℝ) * (subgroupOrder d V : ℝ) := by
          rw [hmW, Nat.cast_mul, mul_comm]
        linarith
      let t_hi : ℕ := Nat.ceil (Q / (subgroupOrder d V : ℝ))
      let t_lo : ℕ := Nat.floor (Q / (subgroupOrder d V : ℝ))
      have ht_lo_ge1 : 1 ≤ t_lo := Nat.le_floor (le_of_lt hratio_gt1)
      have ht_hi_leN : t_hi ≤ N := Nat.ceil_le.mpr (le_of_lt hratio_ltN)
      have ht_lo_le_hi : t_lo ≤ t_hi := by
        have h1 : (t_lo : ℝ) ≤ Q / (subgroupOrder d V : ℝ) := Nat.floor_le (by linarith)
        have h2 : Q / (subgroupOrder d V : ℝ) ≤ (t_hi : ℝ) := Nat.le_ceil _
        exact_mod_cast le_trans h1 h2
      have ht_hi_leM : t_hi * subgroupOrder d V ≤ M := by
        rw [mul_comm]; exact hM_lt V hVQ
      have ht_lo_leM : t_lo * subgroupOrder d V ≤ M :=
        le_trans (Nat.mul_le_mul_right _ ht_lo_le_hi) ht_hi_leM
      have hfw_hi := hasFactorWidthLe_mono ht_hi_leM
        (coset_union_avg_kernel_eq_and_fw d hd hVW (le_trans ht_lo_ge1 ht_lo_le_hi) ht_hi_leN).1
      have hfw_lo := hasFactorWidthLe_mono ht_lo_leM
        (coset_union_avg_kernel_eq_and_fw d hd hVW ht_lo_ge1 (le_trans ht_lo_le_hi ht_hi_leN)).1
      have hα_val : α V W = Q * π V W / (Q - (subgroupOrder d V : ℝ)) := by simp [α, hVQ]
      have hβ_val : β V W = Q * π V W / ((subgroupOrder d W : ℝ) - Q) := by simp [β, hQW]
      have hπ_pos : 0 < π V W := lt_of_le_of_ne (hπ_nn V W) (Ne.symm hπ0)
      have hα_pos : 0 < α V W := by rw [hα_val]; exact div_pos (mul_pos hQ_pos hπ_pos) (sub_pos.mpr hVQ)
      have hβ_pos : 0 < β V W := by rw [hβ_val]; exact div_pos (mul_pos hQ_pos hπ_pos) (sub_pos.mpr hQW)
      have hratio_eq : β V W / (α V W + β V W) =
          (Q / (subgroupOrder d V : ℝ) - 1) / ((N : ℝ) - 1) := by
        rw [hα_val, hβ_val]
        have hmW_r : (subgroupOrder d W : ℝ) = (subgroupOrder d V : ℝ) * (N : ℝ) := by
          exact_mod_cast hmW
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        have h1 : Q - (subgroupOrder d V : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hVQ)
        have h2 : (subgroupOrder d W : ℝ) - Q ≠ 0 := ne_of_gt (sub_pos.mpr hQW)
        have h3 : (subgroupOrder d W : ℝ) - (subgroupOrder d V : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2, hN1, ne_of_gt hmV_pos, ne_of_gt hQ_pos, ne_of_gt hπ_pos]
        rw [hmW_r]; ring
      have hcomb_eq : ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q → p + q = 1 →
          p * (t_lo : ℝ) + q * (t_hi : ℝ) = Q / (subgroupOrder d V : ℝ) →
          ((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W =
          (((α V W + β V W) * p : ℝ) : ℂ) • cosetAvgKernel d V W t_lo +
          (((α V W + β V W) * q : ℝ) : ℂ) • cosetAvgKernel d V W t_hi := by
        intro p q _ _ hpq hmean
        have h_lo := (coset_union_avg_kernel_eq_and_fw d hd hVW ht_lo_ge1
          (le_trans ht_lo_le_hi ht_hi_leN)).2
        have h_hi := (coset_union_avg_kernel_eq_and_fw d hd hVW
          (le_trans ht_lo_ge1 ht_lo_le_hi) ht_hi_leN).2
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, subgroupKernel]
        rw [h_lo x y, h_hi x y]
        by_cases hVmem : x - y ∈ coordSubgroup d V
        · have hWmem : x - y ∈ coordSubgroup d W := by
            simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hVmem ⊢
            intro i hiW; exact hVmem i (fun hiV => hiW (hVW.subset hiV))
          simp only [hVmem, hWmem, ↓reduceIte]
          have h1 : (((α V W + β V W) * p : ℝ) : ℂ) + (((α V W + β V W) * q : ℝ) : ℂ) =
              ((α V W : ℝ) : ℂ) + ((β V W : ℝ) : ℂ) := by
            rw [← Complex.ofReal_add, ← Complex.ofReal_add]
            congr 1; nlinarith
          calc ((α V W : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 1) +
                ((β V W : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 1)
              = (((α V W : ℝ) : ℂ) + ((β V W : ℝ) : ℂ)) * ((prodDim d : ℝ) : ℂ)⁻¹ := by ring
            _ = ((((α V W + β V W) * p : ℝ) : ℂ) + (((α V W + β V W) * q : ℝ) : ℂ)) *
                  ((prodDim d : ℝ) : ℂ)⁻¹ := by rw [← h1]
            _ = (((α V W + β V W) * p : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 1) +
                (((α V W + β V W) * q : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 1) := by ring
        · by_cases hWmem : x - y ∈ coordSubgroup d W
          · simp only [hVmem, hWmem, ↓reduceIte]
            have hmid :
                ((α V W + β V W) * p) * (((t_lo : ℝ) - 1) / ((N : ℝ) - 1)) +
                ((α V W + β V W) * q) * (((t_hi : ℝ) - 1) / ((N : ℝ) - 1)) = β V W := by
              have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
              have hab_ne : α V W + β V W ≠ 0 := by linarith
              have hlin : p * ((t_lo : ℝ) - 1) + q * ((t_hi : ℝ) - 1) =
                  Q / (subgroupOrder d V : ℝ) - 1 := by linarith
              calc ((α V W + β V W) * p) * (((t_lo : ℝ) - 1) / ((N : ℝ) - 1)) +
                    ((α V W + β V W) * q) * (((t_hi : ℝ) - 1) / ((N : ℝ) - 1))
                  = (α V W + β V W) * ((p * ((t_lo : ℝ) - 1) + q * ((t_hi : ℝ) - 1)) / ((N : ℝ) - 1)) := by
                    ring
                _ = (α V W + β V W) * ((Q / (subgroupOrder d V : ℝ) - 1) / ((N : ℝ) - 1)) := by
                    rw [hlin]
                _ = (α V W + β V W) * (β V W / (α V W + β V W)) := by rw [← hratio_eq]
                _ = β V W := mul_div_cancel₀ _ hab_ne
            have hmidC : ((((α V W + β V W) * p : ℝ) : ℂ) *
                  ((((t_lo : ℝ) - 1) / ((N : ℝ) - 1) : ℝ) : ℂ) +
                (((α V W + β V W) * q : ℝ) : ℂ) *
                  ((((t_hi : ℝ) - 1) / ((N : ℝ) - 1) : ℝ) : ℂ)) = ((β V W : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hmid]
            calc ((α V W : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 0) +
                  ((β V W : ℝ) : ℂ) * (((prodDim d : ℝ) : ℂ)⁻¹ * 1)
                = ((β V W : ℝ) : ℂ) * ((prodDim d : ℝ) : ℂ)⁻¹ := by ring
              _ = ((((α V W + β V W) * p : ℝ) : ℂ) *
                    ((((t_lo : ℝ) - 1) / ((N : ℝ) - 1) : ℝ) : ℂ) +
                  (((α V W + β V W) * q : ℝ) : ℂ) *
                    ((((t_hi : ℝ) - 1) / ((N : ℝ) - 1) : ℝ) : ℂ)) *
                  ((prodDim d : ℝ) : ℂ)⁻¹ := by rw [hmidC]
              _ = _ := by ring
          · simp only [hVmem, hWmem, ↓reduceIte, mul_zero, add_zero]
      by_cases heq : t_lo = t_hi
      · have hmean : (t_lo : ℝ) = Q / (subgroupOrder d V : ℝ) := by
          have h1 : (t_lo : ℝ) ≤ Q / (subgroupOrder d V : ℝ) := Nat.floor_le (by linarith)
          have h2 : Q / (subgroupOrder d V : ℝ) ≤ (t_hi : ℝ) := Nat.le_ceil _
          rw [← heq] at h2
          linarith
        rw [hcomb_eq 1 0 zero_le_one le_rfl (add_zero 1) (by linarith)]
        exact hasFactorWidthLe_add
          (hasFactorWidthLe_smul (by linarith) hfw_lo)
          (hasFactorWidthLe_smul (by linarith) hfw_hi)
      · have hstep : (t_hi : ℝ) = (t_lo : ℝ) + 1 := by
          have h1 : (t_lo : ℝ) < Q / (subgroupOrder d V : ℝ) := by
            by_contra hle; push Not at hle
            have hfl : (t_lo : ℝ) = Q / (subgroupOrder d V : ℝ) :=
              le_antisymm (Nat.floor_le (by linarith)) hle
            have hcl : t_hi ≤ t_lo := Nat.ceil_le.mpr (le_of_eq hfl.symm)
            exact heq (le_antisymm ht_lo_le_hi hcl)
          have h2 : Q / (subgroupOrder d V : ℝ) < (t_lo : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : t_hi ≤ t_lo + 1 := Nat.ceil_le.mpr (by push_cast; exact le_of_lt h2)
          have h4 : t_lo + 1 ≤ t_hi := by omega
          exact_mod_cast le_antisymm h3 h4
        let q := Q / (subgroupOrder d V : ℝ) - (t_lo : ℝ)
        let p := (t_hi : ℝ) - Q / (subgroupOrder d V : ℝ)
        have hp_nn : 0 ≤ p := sub_nonneg.mpr (Nat.le_ceil _)
        have hq_nn : 0 ≤ q := sub_nonneg.mpr (Nat.floor_le (by linarith))
        have hpq : p + q = 1 := by dsimp only [p, q]; linarith
        have hmean : p * (t_lo : ℝ) + q * (t_hi : ℝ) = Q / (subgroupOrder d V : ℝ) := by
          dsimp only [p, q]; rw [hstep]; ring
        rw [hcomb_eq p q hp_nn hq_nn hpq hmean]
        exact hasFactorWidthLe_add
          (hasFactorWidthLe_smul (mul_nonneg (by linarith) hp_nn) hfw_lo)
          (hasFactorWidthLe_smul (mul_nonneg (by linarith) hq_nn) hfw_hi)
  rw [coherenceKernel_eq_subgroup_avg d r hr]
  have hdecomp :
      ∑ S : Finset (Fin n), ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S =
      (∑ S ∈ Finset.univ.filter (fun S => (subgroupOrder d S : ℝ) = Q),
        ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S) +
      (∑ V : Finset (Fin n), ∑ W : Finset (Fin n),
        (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W)) := by
    have hsplit :
        ∑ S : Finset (Fin n), ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S =
        (∑ S ∈ Finset.univ.filter (fun S => (subgroupOrder d S : ℝ) = Q),
          ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S) +
        (∑ S ∈ Finset.univ.filter (fun S => (subgroupOrder d S : ℝ) < Q),
          ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S) +
        (∑ S ∈ Finset.univ.filter (fun S => Q < (subgroupOrder d S : ℝ)),
          ((bernoulliLaw r S : ℝ) : ℂ) • subgroupKernel d S) := by
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases lt_trichotomy (subgroupOrder d S : ℝ) Q with hlt | heq | hgt
      · simp only [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, zero_add, add_zero]
      · simp only [heq, lt_irrefl, ↓reduceIte, add_zero]
      · simp only [ne_of_gt hgt, not_lt.mpr (le_of_lt hgt), hgt, ↓reduceIte, zero_add]
    rw [hsplit, add_assoc]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases hV : (subgroupOrder d V : ℝ) < Q
      · simp only [hV, ↓reduceIte]
        rw [← hα_sum V hV, Complex.ofReal_sum, Finset.sum_smul]
      · simp only [hV, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun W _ => ?_
        simp [α, hV]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun W _ => ?_
      by_cases hW : Q < (subgroupOrder d W : ℝ)
      · simp only [hW, ↓reduceIte]
        rw [← hβ_sum W hW, Complex.ofReal_sum, Finset.sum_smul]
      · simp only [hW, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun V _ => ?_
        simp [β, hW]
  rw [hdecomp]
  refine hasFactorWidthLe_add ?_ ?_
  · refine hasFactorWidthLe_finset_sum _ (bernoulliLaw r) (subgroupKernel d)
      (fun S _ => hμ_nn S) (fun S hS => ?_)
    exact hasFactorWidthLe_mono (hM_eq S (Finset.mem_filter.mp hS).2)
      (subgroupKernel_hasFactorWidthLe d hd1 S)
  · have h1 : ∀ V : Finset (Fin n),
        HasFactorWidthLe M (∑ W : Finset (Fin n),
          (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W)) := by
      intro V
      have hrewrite :
          ∑ W : Finset (Fin n),
            (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W) =
          ∑ W : Finset (Fin n), ((1 : ℝ) : ℂ) •
            (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W) := by
        simp
      rw [hrewrite]
      exact hasFactorWidthLe_finset_sum Finset.univ (fun _ => (1 : ℝ)) _
        (fun _ _ => zero_le_one) (fun W _ => hpair_fw V W)
    have hrewrite2 :
        ∑ V : Finset (Fin n), ∑ W : Finset (Fin n),
          (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W) =
        ∑ V : Finset (Fin n), ((1 : ℝ) : ℂ) • ∑ W : Finset (Fin n),
          (((α V W : ℝ) : ℂ) • subgroupKernel d V + ((β V W : ℝ) : ℂ) • subgroupKernel d W) := by
      simp
    rw [hrewrite2]
    exact hasFactorWidthLe_finset_sum Finset.univ (fun _ => (1 : ℝ)) _
      (fun _ _ => zero_le_one) (fun V _ => h1 V)

/-- 8. Theorem `thm:divisible` (coherent equality `Q = k`): divisible budget implies `fw(K_r) ≤ k`. -/
theorem coherenceKernel_hasFactorWidthLe_of_eq {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hQ : coherenceQ d r = (k : ℝ))
    (hdiv : ∀ S : Finset (Fin n), subgroupOrder d S < k → subgroupOrder d S ∣ k) :
    HasFactorWidthLe k (coherenceKernel d r) := by
  refine coherenceKernel_transport_fw d hd r hr ?_ ?_
  · intro S hS
    rw [hQ] at hS
    exact_mod_cast le_of_eq hS
  · intro S hS
    rw [hQ] at hS
    have hlt : subgroupOrder d S < k := by exact_mod_cast hS
    rcases hdiv S hlt with ⟨t, ht⟩
    have hm_ne : (subgroupOrder d S : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (subgroupOrder_pos d (fun i => le_trans (by decide) (hd i)) S)
    have hdiv_eq : (k : ℝ) / (subgroupOrder d S : ℝ) = (t : ℝ) := by
      rw [ht, Nat.cast_mul]
      field_simp [hm_ne]
    rw [hQ, hdiv_eq, Nat.ceil_natCast, ← ht]

/-- Root of unity `exp(2πi * a * b / m)` on `ZMod m`. -/
private noncomputable def zmodRoot (m : ℕ) (a b : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (m : ℂ))

private lemma zmodRoot_sum {m : ℕ} [NeZero m] (hm : 1 ≤ m) (c : ZMod m) :
    ∑ a : ZMod m, zmodRoot m a c = if c = 0 then (m : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    have h1 : ∀ a : ZMod m, zmodRoot m a 0 = 1 := fun a => by
      unfold zmodRoot; simp
    simp [h1, ZMod.card]
  · simp only [hc, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (m : ℂ))
    have hterm : ∀ a : ZMod m, zmodRoot m a c = ζ ^ a.val := by
      intro a
      unfold zmodRoot
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsum_range : ∑ a : ZMod m, ζ ^ a.val = ∑ k ∈ Finset.range m, ζ ^ k := by
      refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro a₁ _ a₂ _ h; exact ZMod.val_injective m h
      · intro k hk
        refine ⟨(k : ZMod m), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · intro _ _; rfl
    simp_rw [hterm]
    rw [hsum_range]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hrat : (c.val : ℂ) = (k : ℂ) * (m : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I) * ((c.val : ℂ) / (m : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((c.val : ℂ) / (m : ℂ))
              = 2 * Real.pi * Complex.I * (c.val : ℂ) / (m : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
        have h3 : (c.val : ℂ) / (m : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi h2
        exact (div_eq_iff hm_ne).mp h3
      have hint : (c.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hrat
      have hlt : c.val < m := ZMod.val_lt c
      have hpos : 0 < c.val := by
        by_contra h0
        have hval0 : c.val = 0 := by omega
        exact hc (by rw [← ZMod.natCast_zmod_val c, hval0, Nat.cast_zero])
      have hdiv : (m : ℤ) ∣ (c.val : ℤ) := ⟨k, by linarith⟩
      have hle : (m : ℤ) ≤ (c.val : ℤ) := Int.le_of_dvd (by exact_mod_cast hpos) hdiv
      omega
    have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (c.val : ℂ) / (m : ℂ)) =
          (c.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
      rw [heq]
      exact Complex.exp_nat_mul_two_pi_mul_I c.val
    have hgeom := geom_sum_mul ζ m
    have h0 : (∑ k ∈ Finset.range m, ζ ^ k) * (ζ - 1) = 0 := by
      rw [hgeom, hζ_pow, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Single-coordinate dephasing on coordinate `i₀` with keep-probability `p ∈ [0, 1]`. -/
private lemma coord_dephase_preserves_fw {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i)
    (i₀ : Fin n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K : Matrix (ProdGroup d) (ProdGroup d) ℂ} (hK : HasFactorWidthLe k K) :
    HasFactorWidthLe k (fun x y => (if x i₀ = y i₀ then (1 : ℂ) else (p : ℂ)) * K x y) := by
  let K_diag : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
    fun x y => (if x i₀ = y i₀ then (1 : ℂ) else 0) * K x y
  have hdiag_eq : K_diag =
      (((d i₀ : ℝ) : ℂ)⁻¹) • ∑ a : ZMod (d i₀),
        Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)) * K *
        (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)))ᴴ := by
    ext x y
    dsimp only [K_diag]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    have hterm : ∀ a : ZMod (d i₀),
        (∑ x_1 : ProdGroup d,
          (∑ x_2 : ProdGroup d,
            (if x = x_2 then zmodRoot (d i₀) a (x i₀) else 0) * K x_2 x_1) *
              star (if y = x_1 then zmodRoot (d i₀) a (y i₀) else 0)) =
        zmodRoot (d i₀) a (x i₀ - y i₀) * K x y := by
      intro a
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          have hconj : zmodRoot (d i₀) a (x i₀) * star (zmodRoot (d i₀) a (y i₀)) =
              zmodRoot (d i₀) a (x i₀ - y i₀) := by
            unfold zmodRoot
            rw [Complex.star_def, ← Complex.exp_conj]
            rw [← Complex.exp_add]
            have hconj_arg :
                starRingEnd ℂ (2 * Real.pi * Complex.I * ((a.val * (y i₀).val : ℕ) : ℂ) / (d i₀ : ℂ)) =
                -(2 * Real.pi * Complex.I * ((a.val * (y i₀).val : ℕ) : ℂ) / (d i₀ : ℂ)) := by
              simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
              ring
            rw [hconj_arg]
            rw [Complex.exp_eq_exp_iff_exists_int]
            have hmod : (a.val * (x i₀).val : ℤ) - (a.val * (y i₀).val : ℤ) ≡
                (a.val * (x i₀ - y i₀).val : ℤ) [ZMOD (d i₀ : ℤ)] := by
              rw [← ZMod.intCast_eq_intCast_iff]
              push_cast
              simp [mul_sub]
            rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hdi_ne : (d i₀ : ℂ) ≠ 0 := by exact_mod_cast (by have := hd i₀; omega : d i₀ ≠ 0)
            have hqC : ((a.val * (x i₀).val : ℕ) : ℂ) - ((a.val * (y i₀).val : ℕ) : ℂ) -
                ((a.val * (x i₀ - y i₀).val : ℕ) : ℂ) = (d i₀ : ℂ) * (q : ℂ) := by
              exact_mod_cast hq
            field_simp [hdi_ne]
            linear_combination hqC
          calc zmodRoot (d i₀) a (x i₀) * K x y * star (zmodRoot (d i₀) a (y i₀))
              = (zmodRoot (d i₀) a (x i₀) * star (zmodRoot (d i₀) a (y i₀))) * K x y := by ring
            _ = zmodRoot (d i₀) a (x i₀ - y i₀) * K x y := by rw [hconj]
        · intro x₂ _ hx₂; simp [Ne.symm hx₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₁ _ hx₁
        simp [Ne.symm hx₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul, zmodRoot_sum (hd i₀)]
    have hdi_ne : (d i₀ : ℂ) ≠ 0 := by exact_mod_cast (by have := hd i₀; omega : d i₀ ≠ 0)
    by_cases hxy : x i₀ = y i₀
    · simp only [hxy, sub_self, ↓reduceIte]
      push_cast
      field_simp [hdi_ne]
    · simp only [hxy, sub_ne_zero.mpr hxy, ↓reduceIte, zero_mul, mul_zero]
  have hdiag_fw : HasFactorWidthLe k K_diag := by
    rw [hdiag_eq, ← Complex.ofReal_inv]
    refine hasFactorWidthLe_smul (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    have h1 : ∀ a : ZMod (d i₀),
        HasFactorWidthLe k (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)) * K *
          (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)))ᴴ) := by
      intro a
      rcases hK with ⟨m, w, v, hw, hs, rfl⟩
      refine ⟨m, w, fun j x => zmodRoot (d i₀) a (x i₀) * v j x, hw, fun j => ?_, ?_⟩
      · rcases hs j with ⟨s, hsc, hv⟩
        exact ⟨s, hsc, fun x hx => by dsimp only; rw [hv x hx, mul_zero]⟩
      · ext x y
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.conjTranspose_apply, pureState, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte, star_mul]
            ring
          · intro x₂ _ hx₂; simp [Ne.symm hx₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₁ _ hx₁
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x₂ _ => by simp [Ne.symm hx₁]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hrew : (∑ a : ZMod (d i₀),
        Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)) * K *
        (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)))ᴴ) =
        ∑ a : ZMod (d i₀), ((1 : ℝ) : ℂ) •
          (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)) * K *
          (Matrix.diagonal (fun x : ProdGroup d => zmodRoot (d i₀) a (x i₀)))ᴴ) := by simp
    rw [hrew]
    exact hasFactorWidthLe_finset_sum Finset.univ (fun _ => (1 : ℝ)) _
      (fun _ _ => zero_le_one) (fun a _ => h1 a)
  have hcomb : (fun x y => (if x i₀ = y i₀ then (1 : ℂ) else (p : ℂ)) * K x y) =
      ((p : ℝ) : ℂ) • K + (((1 - p : ℝ) : ℂ) • K_diag) := by
    ext x y
    change (if x i₀ = y i₀ then (1 : ℂ) else (p : ℂ)) * K x y =
      ((p : ℝ) : ℂ) * K x y + ((1 - p : ℝ) : ℂ) * ((if x i₀ = y i₀ then (1 : ℂ) else 0) * K x y)
    by_cases h : x i₀ = y i₀
    · simp only [h, ↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte]; ring
  rw [hcomb]
  exact hasFactorWidthLe_add (hasFactorWidthLe_smul hp0 hK)
    (hasFactorWidthLe_smul (sub_nonneg.mpr hp1) hdiag_fw)

/-- 9. Coordinate-wise dephasing monotonicity of `HasFactorWidthLe k (coherenceKernel d r)`. -/
theorem coherenceKernel_dephasing_preserves_fw {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i)
    (r r' : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ r' i) (_hr' : ∀ i, r' i ≤ 1)
    (hfw : HasFactorWidthLe k (coherenceKernel d r')) :
    HasFactorWidthLe k (coherenceKernel d r) := by
  let p : Fin n → ℝ := fun i => if r' i = 0 then 1 else r i / r' i
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    dsimp only [p]
    split_ifs with h0
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : 0 < r' i := lt_of_le_of_ne (le_trans (hr i).1 (hr i).2) (Ne.symm h0)
      exact ⟨div_nonneg (hr i).1 (le_of_lt hpos), (div_le_one hpos).mpr (hr i).2⟩
  have hpr : ∀ i, p i * r' i = r i := fun i => by
    dsimp only [p]
    split_ifs with h0
    · have hr0 : r i = 0 := le_antisymm (by linarith [(hr i).2]) (hr i).1
      rw [hr0, h0, mul_zero]
    · exact div_mul_cancel₀ _ h0
  suffices h : ∀ (S : Finset (Fin n)),
      HasFactorWidthLe k (fun x y =>
        (∏ i ∈ S, if x i = y i then (1 : ℂ) else (p i : ℂ)) * coherenceKernel d r' x y) by
    have hfull := h Finset.univ
    have heq : (fun x y =>
        (∏ i : Fin n, if x i = y i then (1 : ℂ) else (p i : ℂ)) * coherenceKernel d r' x y) =
        coherenceKernel d r := by
      ext x y
      unfold coherenceKernel
      rw [← mul_assoc, mul_comm (∏ i : Fin n, _), mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hxy : x i = y i
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, ← Complex.ofReal_mul]
        rw [hpr i]
    rwa [heq] at hfull
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hfw
  | @insert i₀ T hi₀ ih =>
    have hstep := coord_dephase_preserves_fw d hd i₀ (hp i₀).1 (hp i₀).2 ih
    have heq : (fun x y =>
        (if x i₀ = y i₀ then (1 : ℂ) else (p i₀ : ℂ)) *
          ((∏ i ∈ T, if x i = y i then (1 : ℂ) else (p i : ℂ)) * coherenceKernel d r' x y)) =
        (fun x y =>
          (∏ i ∈ insert i₀ T, if x i = y i then (1 : ℂ) else (p i : ℂ)) *
            coherenceKernel d r' x y) := by
      ext x y
      rw [Finset.prod_insert hi₀, mul_assoc]
    rwa [heq] at hstep

/-- 10. Theorem `thm:divisible` (full coherent iff): under the divisibility condition on `k`,
`HasFactorWidthLe k (coherenceKernel d r) ↔ coherenceQ d r ≤ k`. -/
theorem thm_divisible_coherence_iff {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (_hk1 : 1 ≤ k) (hkD : k ≤ prodDim d)
    (hdiv : ∀ S : Finset (Fin n), subgroupOrder d S < k → subgroupOrder d S ∣ k) :
    HasFactorWidthLe k (coherenceKernel d r) ↔ coherenceQ d r ≤ (k : ℝ) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  constructor
  · exact coherenceKernel_factorWidth_lower d hd1 r
  · intro hQle
    let f : ℝ → ℝ := fun t => coherenceQ d (fun i => (1 - t) * r i + t)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      have hc : Continuous f := by unfold f coherenceQ; fun_prop
      exact hc.continuousOn
    have hf0 : f 0 = coherenceQ d r := by
      unfold f coherenceQ
      refine Finset.prod_congr rfl fun i _ => by ring
    have hf1 : f 1 = (prodDim d : ℝ) := by
      unfold f coherenceQ prodDim
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => by ring
    have hk_mem : (k : ℝ) ∈ Set.Icc (f 0) (f 1) :=
      ⟨by rw [hf0]; exact hQle, by rw [hf1]; exact_mod_cast hkD⟩
    rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont hk_mem with ⟨t, ht, hft⟩
    let r' : Fin n → ℝ := fun i => (1 - t) * r i + t
    have hr'_bounds : ∀ i, 0 ≤ r' i ∧ r' i ≤ 1 := fun i => by
      dsimp only [r']
      constructor <;> nlinarith [ht.1, ht.2, (hr i).1, (hr i).2]
    have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ r' i := fun i => by
      dsimp only [r']
      exact ⟨(hr i).1, by nlinarith [ht.1, ht.2, (hr i).2]⟩
    have hfw' := coherenceKernel_hasFactorWidthLe_of_eq d hd r' hr'_bounds hft hdiv
    exact coherenceKernel_dephasing_preserves_fw d hd1 r r' hr_le (fun i => (hr'_bounds i).2) hfw'

/-- Uniform overhead bound `M(d, r)` from Theorem `thm:overhead`. -/
noncomputable def overheadBound {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ) : ℕ :=
  max (Nat.ceil (coherenceQ d r))
    (Finset.univ.sup fun S : Finset (Fin n) =>
      if (subgroupOrder d S : ℝ) < coherenceQ d r then
        subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ))
      else 0)

/-- 11. Theorem `thm:overhead` (arbitrary budgets without divisibility):
`HasFactorWidthLe (overheadBound d r) (coherenceKernel d r)` and `overheadBound d r < 2 Q`. -/
theorem thm_overhead_coherence {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    HasFactorWidthLe (overheadBound d r) (coherenceKernel d r) ∧
    (overheadBound d r : ℝ) < 2 * coherenceQ d r := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hQ1 : 1 ≤ coherenceQ d r := coherenceQ_ge_one d r hd1 (fun i => (hr i).1)
  constructor
  · refine coherenceKernel_transport_fw d hd r hr ?_ ?_
    · intro S hS
      refine le_trans ?_ (le_max_left _ _)
      have hceil : Nat.ceil (coherenceQ d r) = subgroupOrder d S := by
        rw [← hS, Nat.ceil_natCast]
      omega
    · intro S hS
      refine le_trans ?_ (le_max_right _ _)
      have hle := Finset.le_sup (f := fun S : Finset (Fin n) =>
        if (subgroupOrder d S : ℝ) < coherenceQ d r then
          subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ))
        else 0) (Finset.mem_univ S)
      simpa [hS] using hle
  · unfold overheadBound
    rw [Nat.cast_max, max_lt_iff]
    constructor
    · have hceil_lt : (Nat.ceil (coherenceQ d r) : ℝ) < coherenceQ d r + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    · have hsup : ∀ S : Finset (Fin n),
          ((if (subgroupOrder d S : ℝ) < coherenceQ d r then
              subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ))
            else 0 : ℕ) : ℝ) < 2 * coherenceQ d r := by
        intro S
        split_ifs with hS
        · have hm_pos : (0 : ℝ) < (subgroupOrder d S : ℝ) := by
            exact_mod_cast subgroupOrder_pos d hd1 S
          have hceil_lt : (Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ)) : ℝ) <
              coherenceQ d r / (subgroupOrder d S : ℝ) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (by linarith) (le_of_lt hm_pos))
          rw [Nat.cast_mul]
          have hmul := mul_lt_mul_of_pos_left hceil_lt hm_pos
          have hsimp : (subgroupOrder d S : ℝ) * (coherenceQ d r / (subgroupOrder d S : ℝ) + 1) =
              coherenceQ d r + (subgroupOrder d S : ℝ) := by
            field_simp [ne_of_gt hm_pos]
          linarith
        · push_cast; linarith
      by_cases h0 : (Finset.univ.sup fun S : Finset (Fin n) =>
          if (subgroupOrder d S : ℝ) < coherenceQ d r then
            subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ))
          else 0) = 0
      · rw [h0, Nat.cast_zero]; linarith
      · rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun S : Finset (Fin n) =>
            if (subgroupOrder d S : ℝ) < coherenceQ d r then
              subgroupOrder d S * Nat.ceil (coherenceQ d r / (subgroupOrder d S : ℝ))
            else 0) with ⟨S0, _, hS0⟩
        rw [hS0]
        exact hsup S0

/-- 12. Corollary `cor:exactcost` (coherent asymptotic rate):
for every `d ≥ 2` and `r ∈ [0, 1]`, the exact regularized factor width is `log₂(1 + (d - 1) r)`. -/
theorem cor_regularized_coherence_cost (d : ℕ) (hd : 2 ≤ d) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ fw : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n →
        haveI : ∀ _ : Fin n, NeZero d := fun _ => ⟨by omega⟩
        HasFactorWidthLe (fw n) (coherenceKernel (fun _ : Fin n => d) (fun _ => r)) ∧
        ∀ k : ℕ, HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => d) (fun _ => r)) →
          fw n ≤ k) ∧
      Filter.Tendsto (fun n : ℕ => Real.logb 2 (fw n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (Real.logb 2 (1 + ((d : ℝ) - 1) * r))) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hex : ∀ n : ℕ, ∃ k : ℕ,
      HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => d) (fun _ => r)) := fun n =>
    ⟨overheadBound (fun _ : Fin n => d) (fun _ => r),
      (thm_overhead_coherence (fun _ : Fin n => d) (fun _ => hd)
        (fun _ => r) (fun _ => ⟨hr0, hr1⟩)).1⟩
  let fw : ℕ → ℕ := fun n => Nat.find (hex n)
  refine ⟨fw, fun n _ => ⟨Nat.find_spec (hex n), fun k hk => Nat.find_min' (hex n) hk⟩, ?_⟩
  let q : ℝ := 1 + ((d : ℝ) - 1) * r
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 q ≤ Real.logb 2 (fw n : ℝ) / (n : ℝ) ∧
      Real.logb 2 (fw n : ℝ) / (n : ℝ) ≤ Real.logb 2 q + 1 / (n : ℝ) := by
    intro n hn
    have hQ : coherenceQ (fun _ : Fin n => d) (fun _ => r) = q ^ n := by
      simp [coherenceQ, q]
    have hlow : q ^ n ≤ (fw n : ℝ) := by
      rw [← hQ]
      exact coherenceKernel_factorWidth_lower (fun _ : Fin n => d)
        (fun _ => le_trans (by decide) hd) (fun _ => r) (Nat.find_spec (hex n))
    have hhigh : (fw n : ℝ) ≤ 2 * q ^ n := by
      have hmin : fw n ≤ overheadBound (fun _ : Fin n => d) (fun _ => r) :=
        Nat.find_min' (hex n) (thm_overhead_coherence (fun _ : Fin n => d) (fun _ => hd)
          (fun _ => r) (fun _ => ⟨hr0, hr1⟩)).1
      have hlt := (thm_overhead_coherence (fun _ : Fin n => d) (fun _ => hd)
        (fun _ => r) (fun _ => ⟨hr0, hr1⟩)).2
      rw [hQ] at hlt
      exact le_of_lt (lt_of_le_of_lt (by exact_mod_cast hmin) hlt)
    have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
    have hfw_pos : 0 < (fw n : ℝ) := lt_of_lt_of_le hqn_pos hlow
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_low : (n : ℝ) * Real.logb 2 q ≤ Real.logb 2 (fw n : ℝ) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hqn_pos hlow
      rwa [Real.logb_pow] at this
    have hlog_high : Real.logb 2 (fw n : ℝ) ≤ (n : ℝ) * Real.logb 2 q + 1 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfw_pos hhigh
      rw [Real.logb_mul (by norm_num) (ne_of_gt hqn_pos), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow] at this
      linarith
    constructor
    · rw [le_div_iff₀ hn_pos]; linarith
    · rw [div_le_iff₀ hn_pos]; field_simp [ne_of_gt hn_pos]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [q] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by simpa [q] using (hbounds n hn).1⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by simpa [q, one_div] using (hbounds n hn).2⟩

/-! ### Part 6: Finite Local Unitary Twirling & Exact Isotropic Entanglement Cost -/

/-- Single-site isotropic state on `ZMod d × ZMod d`. -/
noncomputable def isoStateZ (d : ℕ) [NeZero d] (F : ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  fun p q =>
    ((F / (d : ℝ) : ℝ) : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) +
    (((1 - F) / (((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) *
      ((if p = q then (1 : ℂ) else 0) -
        ((1 / (d : ℝ) : ℝ) : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0))

/-- Product isotropic state `⨂_i ρ_{d_i}(F_i)` on `ProdGroup d × ProdGroup d`. -/
noncomputable def prodIsoState {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (F : Fin n → ℝ) :
    Matrix (ProdGroup d × ProdGroup d) (ProdGroup d × ProdGroup d) ℂ :=
  fun p q => ∏ i : Fin n, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- Single-site Fourier-plus-4-phase unitary `U_f` on `ZMod d`. -/
private noncomputable def fourierPhaseU (d : ℕ) [NeZero d] (f : ZMod d → Fin 4) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  fun j k =>
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
    TerhalHorodeckiExact.phase4 (f j) * zmodRoot d k j

/-- Finite local unitary twirling ensemble on a single site `ZMod d`:
index `none` is identity (weight `1 / (d + 1)`), `some f` is `fourierPhaseU d f`
(weight `d / ((d + 1) * 4^d)`). -/
private noncomputable def siteTwirlWeight (d : ℕ) [NeZero d] :
    Option (ZMod d → Fin 4) → ℝ
  | none => 1 / ((d : ℝ) + 1)
  | some _ => (d : ℝ) / (((d : ℝ) + 1) * (4 : ℝ) ^ d)

private noncomputable def siteTwirlU (d : ℕ) [NeZero d] :
    Option (ZMod d → Fin 4) → Matrix (ZMod d) (ZMod d) ℂ
  | none => 1
  | some f => fourierPhaseU d f

private lemma siteTwirl_action_on_mc {d : ℕ} [NeZero d] (hd : 2 ≤ d) (r : ℝ)
    (j k j' k' : ZMod d) :
    ∑ o : Option (ZMod d → Fin 4),
      ((siteTwirlWeight d o : ℝ) : ℂ) *
      ∑ a : ZMod d, ∑ b : ZMod d,
        siteTwirlU d o j a * star (siteTwirlU d o k a) *
        (((d : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r : ℂ))) *
        star (siteTwirlU d o j' b) * siteTwirlU d o k' b =
    isoStateZ d ((1 + ((d : ℝ) - 1) * r) / (d : ℝ)) (j, k) (j', k') := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1_ne : ((d : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    exact_mod_cast ne_of_gt this
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    exact_mod_cast ne_of_gt hpos
  have h4_ne : ((4 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hsq : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ =
      ((d : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt hd_pos)]
  -- Split `if a = b then 1 else r = r + (1 - r) * if a = b then 1 else 0`
  have hsplit_ab : ∀ a b : ZMod d,
      (if a = b then (1 : ℂ) else (r : ℂ)) =
      (r : ℂ) + ((1 - r : ℝ) : ℂ) * (if a = b then (1 : ℂ) else 0) := fun a b => by
    split_ifs <;> push_cast <;> ring
  -- For any `f`, compute the `r` (Bell) part and the `(1 - r)` (diagonal) part
  have hbell_part : ∀ f : ZMod d → Fin 4,
      ∑ a : ZMod d, ∑ b : ZMod d,
        fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
        star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
      if j = k ∧ j' = k' then (1 : ℂ) else 0 := by
    intro f
    have hfactor : ∀ a : ZMod d,
        fourierPhaseU d f j a * star (fourierPhaseU d f k a) =
        ((d : ℝ) : ℂ)⁻¹ * (TerhalHorodeckiExact.phase4 (f j) *
          star (TerhalHorodeckiExact.phase4 (f k))) * zmodRoot d a (j - k) := by
      intro a
      unfold fourierPhaseU
      have hconj : zmodRoot d a j * star (zmodRoot d a k) = zmodRoot d a (j - k) := by
        unfold zmodRoot
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * ((a.val * k.val : ℕ) : ℂ) / (d : ℂ)) =
            -(2 * Real.pi * Complex.I * ((a.val * k.val : ℕ) : ℂ) / (d : ℂ)) := by
          simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
          ring
        rw [harg, Complex.exp_eq_exp_iff_exists_int]
        have hmod : (a.val * j.val : ℤ) - (a.val * k.val : ℤ) ≡
            (a.val * (j - k).val : ℤ) [ZMOD (d : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp [mul_sub]
        rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hqC : ((a.val * j.val : ℕ) : ℂ) - ((a.val * k.val : ℕ) : ℂ) -
            ((a.val * (j - k).val : ℕ) : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hq
        field_simp [hd_ne]
        linear_combination hqC
      calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f j) * zmodRoot d a j *
            star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f k) * zmodRoot d a k)
          = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
            (TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k))) *
            (zmodRoot d a j * star (zmodRoot d a k)) := by simp only [star_mul]; ring
        _ = _ := by rw [hsq, hconj]
    have hsum_a : ∑ a : ZMod d, fourierPhaseU d f j a * star (fourierPhaseU d f k a) =
        if j = k then (1 : ℂ) else 0 := by
      simp_rw [hfactor, ← Finset.mul_sum, zmodRoot_sum hd1]
      by_cases hjk : j = k
      · subst hjk
        simp only [sub_self, ↓reduceIte]
        have hp1 : TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f j)) = 1 := by
          generalize f j = c
          fin_cases c <;> simp [TerhalHorodeckiExact.phase4]
        rw [hp1, mul_one]
        push_cast
        exact inv_mul_cancel₀ hd_ne
      · simp only [hjk, sub_ne_zero.mpr hjk, ↓reduceIte, mul_zero]
    have hsum_b : ∑ b : ZMod d, star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
        if j' = k' then (1 : ℂ) else 0 := by
      have hcomm : ∀ b : ZMod d, star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
          star (fourierPhaseU d f j' b * star (fourierPhaseU d f k' b)) := fun b => by
        simp [star_mul, mul_comm]
      simp_rw [hcomm, ← star_sum]
      have h2 : ∑ b : ZMod d, fourierPhaseU d f j' b * star (fourierPhaseU d f k' b) =
          if j' = k' then (1 : ℂ) else 0 := by
        have hfactor' : ∀ b : ZMod d,
            fourierPhaseU d f j' b * star (fourierPhaseU d f k' b) =
            ((d : ℝ) : ℂ)⁻¹ * (TerhalHorodeckiExact.phase4 (f j') *
              star (TerhalHorodeckiExact.phase4 (f k'))) * zmodRoot d b (j' - k') := by
          intro b
          unfold fourierPhaseU
          have hconj : zmodRoot d b j' * star (zmodRoot d b k') = zmodRoot d b (j' - k') := by
            unfold zmodRoot
            rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
            have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * ((b.val * k'.val : ℕ) : ℂ) / (d : ℂ)) =
                -(2 * Real.pi * Complex.I * ((b.val * k'.val : ℕ) : ℂ) / (d : ℂ)) := by
              simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
              ring
            rw [harg, Complex.exp_eq_exp_iff_exists_int]
            have hmod : (b.val * j'.val : ℤ) - (b.val * k'.val : ℤ) ≡
                (b.val * (j' - k').val : ℤ) [ZMOD (d : ℤ)] := by
              rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp [mul_sub]
            rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hqC : ((b.val * j'.val : ℕ) : ℂ) - ((b.val * k'.val : ℕ) : ℂ) -
                ((b.val * (j' - k').val : ℕ) : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hq
            field_simp [hd_ne]
            linear_combination hqC
          calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f j') * zmodRoot d b j' *
                star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f k') * zmodRoot d b k')
              = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
                (TerhalHorodeckiExact.phase4 (f j') * star (TerhalHorodeckiExact.phase4 (f k'))) *
                (zmodRoot d b j' * star (zmodRoot d b k')) := by simp only [star_mul]; ring
            _ = _ := by rw [hsq, hconj]
        simp_rw [hfactor', ← Finset.mul_sum, zmodRoot_sum hd1]
        by_cases hjk : j' = k'
        · subst hjk
          simp only [sub_self, ↓reduceIte]
          have hp1 : TerhalHorodeckiExact.phase4 (f j') * star (TerhalHorodeckiExact.phase4 (f j')) = 1 := by
            generalize f j' = c
            fin_cases c <;> simp [TerhalHorodeckiExact.phase4]
          rw [hp1, mul_one]
          push_cast
          exact inv_mul_cancel₀ hd_ne
        · simp only [hjk, sub_ne_zero.mpr hjk, ↓reduceIte, mul_zero]
      rw [h2]
      split_ifs <;> simp
    have hprod : ∑ a : ZMod d, ∑ b : ZMod d,
        fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
        star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
        (∑ a : ZMod d, fourierPhaseU d f j a * star (fourierPhaseU d f k a)) *
        (∑ b : ZMod d, star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hprod, hsum_a, hsum_b]
    by_cases h1 : j = k <;> by_cases h2 : j' = k' <;> simp [h1, h2]
  have hdiag_part :
      ∑ f : ZMod d → Fin 4, ∑ a : ZMod d,
        fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
        star (fourierPhaseU d f j' a) * fourierPhaseU d f k' a =
      (((4 : ℝ) ^ d : ℝ) : ℂ) * ((d : ℝ) : ℂ)⁻¹ *
        if (j = k ∧ j' = k') ∨ (j = j' ∧ k = k') then (1 : ℂ) else 0 := by
    have hinner : ∀ f : ZMod d → Fin 4,
        ∑ a : ZMod d,
          fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
          star (fourierPhaseU d f j' a) * fourierPhaseU d f k' a =
        ((d : ℝ) : ℂ)⁻¹ * ((d : ℝ) : ℂ)⁻¹ *
        (TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k)) *
         star (TerhalHorodeckiExact.phase4 (f j')) * TerhalHorodeckiExact.phase4 (f k')) *
        (if (j - k) - (j' - k') = 0 then (d : ℂ) else 0) := by
      intro f
      have hterm : ∀ a : ZMod d,
          fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
          star (fourierPhaseU d f j' a) * fourierPhaseU d f k' a =
          ((d : ℝ) : ℂ)⁻¹ * ((d : ℝ) : ℂ)⁻¹ *
          (TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k)) *
           star (TerhalHorodeckiExact.phase4 (f j')) * TerhalHorodeckiExact.phase4 (f k')) *
          zmodRoot d a ((j - k) - (j' - k')) := by
        intro a
        unfold fourierPhaseU
        have hroot : zmodRoot d a j * star (zmodRoot d a k) *
            star (zmodRoot d a j') * zmodRoot d a k' =
            zmodRoot d a ((j - k) - (j' - k')) := by
          unfold zmodRoot
          simp only [Complex.star_def, ← Complex.exp_conj]
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have hc : ∀ x : ZMod d,
              starRingEnd ℂ (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (d : ℂ)) =
              -(2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (d : ℂ)) := fun x => by
            simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
            ring
          rw [hc k, hc j', Complex.exp_eq_exp_iff_exists_int]
          have hmod : (a.val * j.val : ℤ) - (a.val * k.val : ℤ) -
              (a.val * j'.val : ℤ) + (a.val * k'.val : ℤ) ≡
              (a.val * ((j - k) - (j' - k')).val : ℤ) [ZMOD (d : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; push_cast
            simp only [ZMod.natCast_zmod_val]; ring
          rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hqC : ((a.val * j.val : ℕ) : ℂ) - ((a.val * k.val : ℕ) : ℂ) -
              ((a.val * j'.val : ℕ) : ℂ) + ((a.val * k'.val : ℕ) : ℂ) -
              ((a.val * ((j - k) - (j' - k')).val : ℕ) : ℂ) = (d : ℂ) * (q : ℂ) := by
            exact_mod_cast hq
          field_simp [hd_ne]
          linear_combination hqC
        calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f j) * zmodRoot d a j *
              star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f k) * zmodRoot d a k) *
              star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f j') * zmodRoot d a j') *
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * TerhalHorodeckiExact.phase4 (f k') * zmodRoot d a k')
            = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
              (TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k)) *
               star (TerhalHorodeckiExact.phase4 (f j')) * TerhalHorodeckiExact.phase4 (f k')) *
              (zmodRoot d a j * star (zmodRoot d a k) *
               star (zmodRoot d a j') * zmodRoot d a k') := by simp only [star_mul]; ring
          _ = _ := by rw [hsq, hroot]
      simp_rw [hterm, ← Finset.mul_sum, zmodRoot_sum hd1]
    simp_rw [hinner]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hphase_sum :
        ∑ f : ZMod d → Fin 4,
          TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k)) *
          star (TerhalHorodeckiExact.phase4 (f j')) * TerhalHorodeckiExact.phase4 (f k') =
        if (j = k ∧ j' = k') ∨ (j = j' ∧ k = k') then (((4 : ℝ) ^ d : ℝ) : ℂ) else 0 := by
      let e : ZMod d ≃ Fin d := (ZMod.finEquiv d).symm.toEquiv
      have hbij :
          ∑ f : ZMod d → Fin 4,
            TerhalHorodeckiExact.phase4 (f j) * star (TerhalHorodeckiExact.phase4 (f k)) *
            star (TerhalHorodeckiExact.phase4 (f j')) * TerhalHorodeckiExact.phase4 (f k') =
          ∑ g : Fin d → Fin 4,
            TerhalHorodeckiExact.phase4 (g (e j)) * star (TerhalHorodeckiExact.phase4 (g (e k))) *
            star (TerhalHorodeckiExact.phase4 (g (e j'))) * TerhalHorodeckiExact.phase4 (g (e k')) := by
        refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin 4))) _ _ fun f => ?_
        simp
      rw [hbij]
      have hquad := TerhalHorodeckiExact.phase4_quad_sum (e j) (e k) (e j') (e k')
      rw [hquad]
      by_cases hcond : (j = k ∧ j' = k') ∨ (j = j' ∧ k = k')
      · have hcond' : (e j = e k ∧ e j' = e k') ∨ (e j = e j' ∧ e k = e k') := by
          simpa [e.injective.eq_iff] using hcond
        simp only [hcond, hcond', ↓reduceIte]; push_cast; rfl
      · have hcond' : ¬((e j = e k ∧ e j' = e k') ∨ (e j = e j' ∧ e k = e k')) := by
          simpa [e.injective.eq_iff] using hcond
        simp only [hcond, hcond', ↓reduceIte]
    rw [hphase_sum]
    by_cases hcond : (j = k ∧ j' = k') ∨ (j = j' ∧ k = k')
    · have hdiff0 : (j - k) - (j' - k') = 0 := by
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      simp only [hcond, hdiff0, ↓reduceIte]
      push_cast
      field_simp [hd_ne]
    · simp only [hcond, ↓reduceIte, mul_zero, zero_mul]
  -- Evaluate the sum over Option (ZMod d → Fin 4)
  rw [Fintype.sum_option]
  -- `none` term (identity):
  have hnone :
      ∑ a : ZMod d, ∑ b : ZMod d,
        siteTwirlU d none j a * star (siteTwirlU d none k a) *
        (((d : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r : ℂ))) *
        star (siteTwirlU d none j' b) * siteTwirlU d none k' b =
      ((d : ℝ) : ℂ)⁻¹ *
        if j = k ∧ j' = k' then (if j = j' then (1 : ℂ) else (r : ℂ)) else 0 := by
    simp only [siteTwirlU, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j']
      · by_cases h1 : j = k <;> by_cases h2 : j' = k'
        · subst h1; subst h2; simp
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `some` sum:
  have hsome :
      ∑ f : ZMod d → Fin 4,
        ((siteTwirlWeight d (some f) : ℝ) : ℂ) *
        ∑ a : ZMod d, ∑ b : ZMod d,
          siteTwirlU d (some f) j a * star (siteTwirlU d (some f) k a) *
          (((d : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r : ℂ))) *
          star (siteTwirlU d (some f) j' b) * siteTwirlU d (some f) k' b =
      (((d : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ) *
        (((d : ℝ) : ℂ)⁻¹ * (r : ℂ) * (if j = k ∧ j' = k' then (1 : ℂ) else 0) +
         ((d : ℝ) : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ) * ((d : ℝ) : ℂ)⁻¹ *
           (if (j = k ∧ j' = k') ∨ (j = j' ∧ k = k') then (1 : ℂ) else 0)) := by
    have hconst : ∀ f : ZMod d → Fin 4,
        siteTwirlWeight d (some f) = (d : ℝ) / (((d : ℝ) + 1) * (4 : ℝ) ^ d) := fun _ => rfl
    simp_rw [hconst, ← Finset.mul_sum, siteTwirlU]
    have hinner_split : ∀ f : ZMod d → Fin 4,
        ∑ a : ZMod d, ∑ b : ZMod d,
          fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
          (((d : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r : ℂ))) *
          star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
        ((d : ℝ) : ℂ)⁻¹ * (r : ℂ) * (if j = k ∧ j' = k' then (1 : ℂ) else 0) +
        ((d : ℝ) : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ) *
          ∑ a : ZMod d,
            fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
            star (fourierPhaseU d f j' a) * fourierPhaseU d f k' a := by
      intro f
      simp_rw [hsplit_ab]
      have hrw : ∀ a b : ZMod d,
          fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
          (((d : ℝ) : ℂ)⁻¹ * ((r : ℂ) + ((1 - r : ℝ) : ℂ) * (if a = b then (1 : ℂ) else 0))) *
          star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b =
          ((d : ℝ) : ℂ)⁻¹ * (r : ℂ) *
            (fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
             star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b) +
          ((d : ℝ) : ℂ)⁻¹ * ((1 - r : ℝ) : ℂ) *
            (if a = b then
              fourierPhaseU d f j a * star (fourierPhaseU d f k a) *
              star (fourierPhaseU d f j' b) * fourierPhaseU d f k' b
            else 0) := fun a b => by split_ifs <;> ring
      simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbell_part f]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hdiag_part]
    push_cast
    field_simp [hd1_ne, h4_ne, hd_ne]
  rw [hnone, hsome]
  simp only [siteTwirlWeight, isoStateZ, Prod.mk.injEq]
  by_cases h1 : j = k ∧ j' = k'
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases h2 : j = j'
    · subst h2
      simp only [and_self, true_or, ↓reduceIte]
      push_cast
      field_simp [hd_ne, hd1_ne, hd2_ne]
      ring
    · simp only [h2, and_self, true_or, ↓reduceIte]
      push_cast
      field_simp [hd_ne, hd1_ne, hd2_ne]
      ring
  · by_cases h2 : j = j' ∧ k = k'
    · rcases h2 with ⟨rfl, rfl⟩
      have hjk : j ≠ k := fun h => h1 ⟨h, h⟩
      simp only [hjk, and_self, or_true, ↓reduceIte]
      push_cast
      field_simp [hd_ne, hd1_ne, hd2_ne]
      ring
    · simp only [h1, h2, or_self, ↓reduceIte, mul_zero, add_zero, sub_zero]

private lemma hasFactorWidthLe_mcEmbed_schmidt_gen {D : Type*} [Fintype D] [DecidableEq D]
    {k : ℕ} (K : Matrix D D ℂ) (hK : HasFactorWidthLe k K) :
    IsSchmidtNumberLe k (mcEmbed K) := by
  rcases hK with ⟨m, w, v, hw, hsupp, rfl⟩
  refine ⟨m, w, fun j => Matrix.diagonal (v j), hw, fun j => ?_, ?_⟩
  · rcases hsupp j with ⟨s, hs, hv⟩
    let e : Fin s.card ≃ s := s.equivFin.symm
    let U : Matrix D (Fin k) ℂ :=
      fun x r => if hr : r.1 < s.card then (if x = (e ⟨r.1, hr⟩).1 then v j x else 0) else 0
    let V : Matrix (Fin k) D ℂ :=
      fun r y => if hr : r.1 < s.card then (if y = (e ⟨r.1, hr⟩).1 then 1 else 0) else 0
    refine ⟨U, V, ?_⟩
    ext x y
    symm
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      by_cases hx : x ∈ s
      · let j0 : Fin s.card := s.equivFin ⟨x, hx⟩
        let r0 : Fin k := ⟨j0.1, lt_of_lt_of_le j0.isLt hs⟩
        rw [Finset.sum_eq_single r0]
        · have he0 : (e ⟨r0.1, j0.isLt⟩).1 = x := by
            have : e j0 = ⟨x, hx⟩ := s.equivFin.symm_apply_apply ⟨x, hx⟩
            exact congr_arg Subtype.val this
          simp [U, V, r0, j0.isLt, he0]
        · intro r _ hr
          by_cases hlt : r.1 < s.card
          · have hne : x ≠ (e ⟨r.1, hlt⟩).1 := by
              intro heq
              apply hr
              apply Fin.ext
              have hj_eq : j0 = ⟨r.1, hlt⟩ := by
                dsimp only [j0]
                rw [show (⟨x, hx⟩ : s) = e ⟨r.1, hlt⟩ from Subtype.ext heq]
                exact s.equivFin.apply_symm_apply ⟨r.1, hlt⟩
              exact (congr_arg Fin.val hj_eq).symm
            simp [U, V, hlt, hne]
          · simp [U, V, hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hv x hx]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlt : r.1 < s.card
        · by_cases hxe : x = (e ⟨r.1, hlt⟩).1
          · dsimp only [U, V]
            simp only [hlt, ↓reduceDIte, hxe, ↓reduceIte, mul_one]
            rw [← hxe, hv x hx]
          · simp [U, V, hlt, hxe]
        · simp [U, V, hlt]
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hlt : r.1 < s.card
      · by_cases hxe : x = (e ⟨r.1, hlt⟩).1
        · have hye : y ≠ (e ⟨r.1, hlt⟩).1 := by rw [← hxe]; exact Ne.symm hxy
          simp [U, V, hlt, hxe, hye]
        · simp [U, V, hlt, hxe]
      · simp [U, V, hlt]
  · ext p q
    simp only [mcEmbed, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState, vecOfMat, Matrix.diagonal_apply]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]

/-- 13. Finite local unitary twirling maps `mcEmbed (coherenceKernel d r)` to `prodIsoState d F`
and transfers `HasFactorWidthLe k` to `IsSchmidtNumberLe k`. -/
theorem finite_isoTwirl_mcEmbed_eq_prodIsoState {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (r : Fin n → ℝ)
    (hfw : HasFactorWidthLe k (coherenceKernel d r)) :
    IsSchmidtNumberLe k (prodIsoState d (fun i => (1 + ((d i : ℝ) - 1) * r i) / (d i : ℝ))) := by
  have hsch := hasFactorWidthLe_mcEmbed_schmidt_gen (coherenceKernel d r) hfw
  let ι := (i : Fin n) → Option (ZMod (d i) → Fin 4)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w : ι → ℝ := fun o => ∏ i : Fin n, siteTwirlWeight (d i) (o i)
  have hw_nn : ∀ o : ι, 0 ≤ w o := fun o =>
    Finset.prod_nonneg fun i _ => by
      cases o i <;> dsimp only [siteTwirlWeight] <;> positivity
  let A : Fin (Fintype.card ι) → Matrix (ProdGroup d) (ProdGroup d) ℂ := fun idx x y =>
    ((Real.sqrt (w (e idx)) : ℝ) : ℂ) * ∏ i : Fin n, siteTwirlU (d i) (e idx i) (x i) (y i)
  let B : Fin (Fintype.card ι) → Matrix (ProdGroup d) (ProdGroup d) ℂ := fun idx x y =>
    ∏ i : Fin n, star (siteTwirlU (d i) (e idx i) (x i) (y i))
  have hkraus : krausMap (fun idx => kronOp (A idx) (B idx)) (mcEmbed (coherenceKernel d r)) =
      prodIsoState d (fun i => (1 + ((d i : ℝ) - 1) * r i) / (d i : ℝ)) := by
    ext p q
    unfold krausMap
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kronOp, mcEmbed]
    rw [Fintype.sum_equiv e _ (fun o : ι =>
      ∑ x : ProdGroup d × ProdGroup d,
        (∑ y : ProdGroup d × ProdGroup d,
          (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y.1 i)) *
          (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y.2 i))) *
          (if y.1 = y.2 ∧ x.1 = x.2 then coherenceKernel d r y.1 x.1 else 0)) *
        star ((((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (q.1 i) (x.1 i)) *
          (∏ i, star (siteTwirlU (d i) (o i) (q.2 i) (x.2 i))))) (fun _ => rfl)]
    have hinner : ∀ o : ι,
        ∑ x : ProdGroup d × ProdGroup d,
          (∑ y : ProdGroup d × ProdGroup d,
            (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y.1 i)) *
            (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y.2 i))) *
            (if y.1 = y.2 ∧ x.1 = x.2 then coherenceKernel d r y.1 x.1 else 0)) *
          star ((((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (q.1 i) (x.1 i)) *
            (∏ i, star (siteTwirlU (d i) (o i) (q.2 i) (x.2 i)))) =
        ((w o : ℝ) : ℂ) *
          ∏ i : Fin n, ∑ a : ZMod (d i), ∑ b : ZMod (d i),
            siteTwirlU (d i) (o i) (p.1 i) a * star (siteTwirlU (d i) (o i) (p.2 i) a) *
            (((d i : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) (o i) (q.1 i) b) * siteTwirlU (d i) (o i) (q.2 i) b := by
      intro o
      have hsqw : ((Real.sqrt (w o) : ℝ) : ℂ) * star ((Real.sqrt (w o) : ℝ) : ℂ) =
          ((w o : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hw_nn o)]
      simp only [Fintype.sum_prod_type]
      have hdiag_x : ∀ x1 : ProdGroup d,
          ∑ x2 : ProdGroup d,
            (∑ y1 : ProdGroup d, ∑ y2 : ProdGroup d,
              (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
              (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y2 i))) *
              (if y1 = y2 ∧ x1 = x2 then coherenceKernel d r y1 x1 else 0)) *
            star ((((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (q.1 i) (x1 i)) *
              (∏ i, star (siteTwirlU (d i) (o i) (q.2 i) (x2 i)))) =
          ((w o : ℝ) : ℂ) * ∑ y1 : ProdGroup d,
            (∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
            (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y1 i))) *
            coherenceKernel d r y1 x1 *
            (∏ i, star (siteTwirlU (d i) (o i) (q.1 i) (x1 i))) *
            (∏ i, siteTwirlU (d i) (o i) (q.2 i) (x1 i)) := by
        intro x1
        rw [Finset.sum_eq_single x1]
        · have hy : ∀ y1 : ProdGroup d,
              ∑ y2 : ProdGroup d,
                (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
                (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y2 i))) *
                (if y1 = y2 ∧ x1 = x1 then coherenceKernel d r y1 x1 else 0) =
              (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
              (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y1 i))) * coherenceKernel d r y1 x1 := by
            intro y1
            rw [Finset.sum_eq_single y1]
            · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]
            · intro y2 _ hy2
              rw [ite_eq_right_iff.mpr fun h => absurd h.1.symm hy2, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun y1 _ => hy y1, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y1 _ => ?_
          rw [star_mul, star_mul, star_prod, star_prod]
          have hst : (∏ i, star (star (siteTwirlU (d i) (o i) (q.2 i) (x1 i)))) =
              ∏ i, siteTwirlU (d i) (o i) (q.2 i) (x1 i) :=
            Finset.prod_congr rfl fun i _ => star_star _
          rw [hst]
          calc (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
                (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y1 i))) * coherenceKernel d r y1 x1 *
                ((∏ i, siteTwirlU (d i) (o i) (q.2 i) (x1 i)) *
                 ((∏ i, star (siteTwirlU (d i) (o i) (q.1 i) (x1 i))) *
                  star ((Real.sqrt (w o) : ℝ) : ℂ)))
              = (((Real.sqrt (w o) : ℝ) : ℂ) * star ((Real.sqrt (w o) : ℝ) : ℂ)) *
                ((∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
                 (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y1 i))) *
                 coherenceKernel d r y1 x1 *
                 (∏ i, star (siteTwirlU (d i) (o i) (q.1 i) (x1 i))) *
                 (∏ i, siteTwirlU (d i) (o i) (q.2 i) (x1 i))) := by ring
            _ = _ := by rw [hsqw]
        · intro x2 _ hx2
          have h0 : ∑ y1 : ProdGroup d, ∑ y2 : ProdGroup d,
              (((Real.sqrt (w o) : ℝ) : ℂ) * ∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
              (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y2 i))) *
              (if y1 = y2 ∧ x1 = x2 then coherenceKernel d r y1 x1 else 0) = 0 :=
            Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hx2]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdiag_x, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hfactor_K : ∀ y1 x1 : ProdGroup d,
          (∏ i, siteTwirlU (d i) (o i) (p.1 i) (y1 i)) *
          (∏ i, star (siteTwirlU (d i) (o i) (p.2 i) (y1 i))) *
          coherenceKernel d r y1 x1 *
          (∏ i, star (siteTwirlU (d i) (o i) (q.1 i) (x1 i))) *
          (∏ i, siteTwirlU (d i) (o i) (q.2 i) (x1 i)) =
          ∏ i : Fin n,
            siteTwirlU (d i) (o i) (p.1 i) (y1 i) *
            star (siteTwirlU (d i) (o i) (p.2 i) (y1 i)) *
            (((d i : ℝ) : ℂ)⁻¹ * (if y1 i = x1 i then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) (o i) (q.1 i) (x1 i)) *
            siteTwirlU (d i) (o i) (q.2 i) (x1 i) := by
        intro y1 x1
        unfold coherenceKernel prodDim
        rw [Nat.cast_prod, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
        simp only [← Finset.prod_mul_distrib]
      simp_rw [hfactor_K]
      have hprod1 : ∀ y1 : ProdGroup d,
          ∑ x1 : ProdGroup d, ∏ i : Fin n,
            siteTwirlU (d i) (o i) (p.1 i) (y1 i) *
            star (siteTwirlU (d i) (o i) (p.2 i) (y1 i)) *
            (((d i : ℝ) : ℂ)⁻¹ * (if y1 i = x1 i then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) (o i) (q.1 i) (x1 i)) *
            siteTwirlU (d i) (o i) (q.2 i) (x1 i) =
          ∏ i : Fin n, ∑ b : ZMod (d i),
            siteTwirlU (d i) (o i) (p.1 i) (y1 i) *
            star (siteTwirlU (d i) (o i) (p.2 i) (y1 i)) *
            (((d i : ℝ) : ℂ)⁻¹ * (if y1 i = b then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) (o i) (q.1 i) b) *
            siteTwirlU (d i) (o i) (q.2 i) b := fun y1 =>
        (Fintype.prod_sum (fun i b =>
          siteTwirlU (d i) (o i) (p.1 i) (y1 i) *
          star (siteTwirlU (d i) (o i) (p.2 i) (y1 i)) *
          (((d i : ℝ) : ℂ)⁻¹ * (if y1 i = b then (1 : ℂ) else (r i : ℂ))) *
          star (siteTwirlU (d i) (o i) (q.1 i) b) *
          siteTwirlU (d i) (o i) (q.2 i) b)).symm
      rw [Finset.sum_congr rfl fun y1 _ => hprod1 y1]
      exact (Fintype.prod_sum (fun i a => ∑ b : ZMod (d i),
        siteTwirlU (d i) (o i) (p.1 i) a *
        star (siteTwirlU (d i) (o i) (p.2 i) a) *
        (((d i : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r i : ℂ))) *
        star (siteTwirlU (d i) (o i) (q.1 i) b) *
        siteTwirlU (d i) (o i) (q.2 i) b)).symm
    simp_rw [hinner]
    have hprod_o :
        ∑ o : ι, ((w o : ℝ) : ℂ) *
          ∏ i : Fin n, ∑ a : ZMod (d i), ∑ b : ZMod (d i),
            siteTwirlU (d i) (o i) (p.1 i) a * star (siteTwirlU (d i) (o i) (p.2 i) a) *
            (((d i : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) (o i) (q.1 i) b) * siteTwirlU (d i) (o i) (q.2 i) b =
        ∏ i : Fin n, ∑ o_i : Option (ZMod (d i) → Fin 4),
          ((siteTwirlWeight (d i) o_i : ℝ) : ℂ) *
          ∑ a : ZMod (d i), ∑ b : ZMod (d i),
            siteTwirlU (d i) o_i (p.1 i) a * star (siteTwirlU (d i) o_i (p.2 i) a) *
            (((d i : ℝ) : ℂ)⁻¹ * (if a = b then (1 : ℂ) else (r i : ℂ))) *
            star (siteTwirlU (d i) o_i (q.1 i) b) * siteTwirlU (d i) o_i (q.2 i) b := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      dsimp only [w]
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [hprod_o]
    unfold prodIsoState
    refine Finset.prod_congr rfl fun i _ => siteTwirl_action_on_mc (hd i) (r i) _ _ _ _
  rw [← hkraus]
  exact isSchmidtNumberLe_sep_kraus A B hsch

/-! ### Part 7: Unconditional Isotropic Divisible/Overhead Theorems & Exact LOCC Cost -/

private lemma isoStateZ_trace {d : ℕ} [NeZero d] (hd : 2 ≤ d) (F : ℝ) :
    Matrix.trace (isoStateZ d F) = 1 := by
  have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2_ne : (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact_mod_cast (by nlinarith : (d : ℝ) ^ 2 - 1 ≠ 0)
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  have hrow : ∀ a : ZMod d,
      ∑ b : ZMod d, isoStateZ d F (a, b) (a, b) = ((d : ℝ) : ℂ)⁻¹ := by
    intro a
    simp only [isoStateZ, ↓reduceIte]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ b : ZMod d, (((F / (d : ℝ) : ℝ) : ℂ) * (if a = b ∧ a = b then 1 else 0)) =
        ((F / (d : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ b : ZMod d, ((((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) *
        ((1 : ℂ) - ((1 / (d : ℝ) : ℝ) : ℂ) * (if a = b ∧ a = b then 1 else 0))) =
        (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) * ((d : ℂ) - ((1 / (d : ℝ) : ℝ) : ℂ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      · simp [ZMod.card]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    have hd_ne' : (d : ℂ) ≠ 0 := by simpa using hd_ne
    have hd2_ne' : ((d : ℂ) ^ 2 - 1) ≠ 0 := by simpa using hd2_ne
    push_cast
    field_simp [hd_ne', hd2_ne']
    ring
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hd_ne' : (d : ℂ) ≠ 0 := by simpa using hd_ne
  push_cast
  exact mul_inv_cancel₀ hd_ne'

private lemma isoStateZ_bell_overlap {d : ℕ} [NeZero d] (hd : 2 ≤ d) (F : ℝ) :
    ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ a : ZMod d, ∑ b : ZMod d, isoStateZ d F (a, a) (b, b) =
      (F : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    exact_mod_cast ne_of_gt hpos
  have hrow : ∀ a : ZMod d, ∑ b : ZMod d, isoStateZ d F (a, a) (b, b) = (F : ℂ) := by
    intro a
    simp only [isoStateZ, ↓reduceIte, and_self, mul_one, Prod.mk.injEq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ∑ b : ZMod d, (if a = b then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp [hd_ne, hd2_ne]
    ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp [hd_ne]

private lemma isoStateZ_isSchmidtNumberLe_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {F : ℝ} (hF0 : 0 ≤ F) (hF_sep : F ≤ 1 / (d : ℝ)) :
    IsSchmidtNumberLe 1 (isoStateZ d F) := by
  let e : ZMod d ≃ Fin d := (ZMod.finEquiv d).symm.toEquiv
  have hF_le : (d : ℝ) * F ≤ ((1 : ℕ) : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hmul := mul_le_mul_of_nonneg_left hF_sep (le_of_lt hd_pos)
    rw [mul_one_div_cancel (ne_of_gt hd_pos)] at hmul
    simpa using hmul
  have hsch := TerhalHorodeckiExact.isoState_isSchmidtNumberLe_of_le hd
    (by decide : 0 < 1) (by omega : 1 ≤ d) hF0 hF_le
  rcases hsch with ⟨m, w, X, hw, hr, hρ⟩
  refine ⟨m, w, fun j a b => X j (e a) (e b), hw, fun j => ?_, ?_⟩
  · rcases hr j with ⟨U, V, hX⟩
    refine ⟨fun a r => U (e a) r, fun r b => V r (e b), ?_⟩
    ext a b
    change X j (e a) (e b) = ∑ r, U (e a) r * V r (e b)
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hX (e a)) (e b)
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have hEntry := congr_fun (congr_fun hρ (e p1, e p2)) (e q1, e q2)
    have hIso : isoState d F (e p1, e p2) (e q1, e q2) = isoStateZ d F (p1, p2) (q1, q2) := by
      simp only [isoState, bellProj, bellVec, isoStateZ, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, e.injective.eq_iff]
      by_cases hp : p1 = p2 <;> by_cases hq : q1 = q2 <;>
        by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;>
        simp [hp, hq, h1, h2, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow] <;> ring
    rw [← hIso, hEntry]
    simp [Matrix.sum_apply, Matrix.smul_apply, pureState, vecOfMat]

private lemma prodIsoState_replace_site {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (F : Fin n → ℝ) (i₀ : Fin n) {F₀ : ℝ}
    (hF₀_sep : IsSchmidtNumberLe 1 (isoStateZ (d i₀) F₀))
    (hsch : IsSchmidtNumberLe k (prodIsoState d F)) :
    IsSchmidtNumberLe k (prodIsoState d (Function.update F i₀ F₀)) := by
  rcases hF₀_sep with ⟨m₀, w₀, X₀, hw₀, hr₀, hρ₀⟩
  let ι := Fin m₀ × ZMod (d i₀) × ZMod (d i₀)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  -- Factor `X₀ j = u j ⊗ v j` since rank ≤ 1
  have hrank1 : ∀ j : Fin m₀, ∃ (u v : ZMod (d i₀) → ℂ), ∀ a b, X₀ j a b = u a * v b := by
    intro j
    rcases hr₀ j with ⟨U, V, hX⟩
    refine ⟨fun a => U a 0, fun b => V 0 b, fun a b => ?_⟩
    have := congr_fun (congr_fun hX a) b
    simpa [Matrix.mul_apply] using this
  choose u v huv using hrank1
  let A' : Fin (Fintype.card ι) → Matrix (ProdGroup d) (ProdGroup d) ℂ := fun idx x y =>
    ((Real.sqrt (w₀ (e idx).1) : ℝ) : ℂ) *
    (if (∀ i ≠ i₀, x i = y i) ∧ y i₀ = (e idx).2.1 then u (e idx).1 (x i₀) else 0)
  let B' : Fin (Fintype.card ι) → Matrix (ProdGroup d) (ProdGroup d) ℂ := fun idx x y =>
    if (∀ i ≠ i₀, x i = y i) ∧ y i₀ = (e idx).2.2 then v (e idx).1 (x i₀) else 0
  have hkraus : krausMap (fun idx => kronOp (A' idx) (B' idx)) (prodIsoState d F) =
      prodIsoState d (Function.update F i₀ F₀) := by
    ext p q
    unfold krausMap
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kronOp]
    rw [Fintype.sum_equiv e _ (fun t : ι =>
      ∑ x : ProdGroup d × ProdGroup d,
        (∑ y : ProdGroup d × ProdGroup d,
          (((Real.sqrt (w₀ t.1) : ℝ) : ℂ) *
            (if (∀ i ≠ i₀, p.1 i = y.1 i) ∧ y.1 i₀ = t.2.1 then u t.1 (p.1 i₀) else 0)) *
          (if (∀ i ≠ i₀, p.2 i = y.2 i) ∧ y.2 i₀ = t.2.2 then v t.1 (p.2 i₀) else 0) *
          prodIsoState d F y x) *
        star ((((Real.sqrt (w₀ t.1) : ℝ) : ℂ) *
          (if (∀ i ≠ i₀, q.1 i = x.1 i) ∧ x.1 i₀ = t.2.1 then u t.1 (q.1 i₀) else 0)) *
          (if (∀ i ≠ i₀, q.2 i = x.2 i) ∧ x.2 i₀ = t.2.2 then v t.1 (q.2 i₀) else 0)))
      (fun _ => rfl)]
    have hinner : ∀ t : ι,
        ∑ x : ProdGroup d × ProdGroup d,
          (∑ y : ProdGroup d × ProdGroup d,
            (((Real.sqrt (w₀ t.1) : ℝ) : ℂ) *
              (if (∀ i ≠ i₀, p.1 i = y.1 i) ∧ y.1 i₀ = t.2.1 then u t.1 (p.1 i₀) else 0)) *
            (if (∀ i ≠ i₀, p.2 i = y.2 i) ∧ y.2 i₀ = t.2.2 then v t.1 (p.2 i₀) else 0) *
            prodIsoState d F y x) *
          star ((((Real.sqrt (w₀ t.1) : ℝ) : ℂ) *
            (if (∀ i ≠ i₀, q.1 i = x.1 i) ∧ x.1 i₀ = t.2.1 then u t.1 (q.1 i₀) else 0)) *
            (if (∀ i ≠ i₀, q.2 i = x.2 i) ∧ x.2 i₀ = t.2.2 then v t.1 (q.2 i₀) else 0)) =
        (((w₀ t.1 : ℝ) : ℂ) * (X₀ t.1 (p.1 i₀) (p.2 i₀) * star (X₀ t.1 (q.1 i₀) (q.2 i₀)))) *
        isoStateZ (d i₀) (F i₀) (t.2.1, t.2.2) (t.2.1, t.2.2) *
        ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) := by
      intro t
      let x0 : ProdGroup d × ProdGroup d :=
        (Function.update q.1 i₀ t.2.1, Function.update q.2 i₀ t.2.2)
      let y0 : ProdGroup d × ProdGroup d :=
        (Function.update p.1 i₀ t.2.1, Function.update p.2 i₀ t.2.2)
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single y0]
        · have hy1 : ∀ i ≠ i₀, p.1 i = y0.1 i := fun i hi => by simp [y0, hi]
          have hy1' : y0.1 i₀ = t.2.1 := by simp [y0]
          have hy2 : ∀ i ≠ i₀, p.2 i = y0.2 i := fun i hi => by simp [y0, hi]
          have hy2' : y0.2 i₀ = t.2.2 := by simp [y0]
          have hx1 : ∀ i ≠ i₀, q.1 i = x0.1 i := fun i hi => by simp [x0, hi]
          have hx1' : x0.1 i₀ = t.2.1 := by simp [x0]
          have hx2 : ∀ i ≠ i₀, q.2 i = x0.2 i := fun i hi => by simp [x0, hi]
          have hx2' : x0.2 i₀ = t.2.2 := by simp [x0]
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hy1, hy1'⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨hy2, hy2'⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨hx1, hx1'⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨hx2, hx2'⟩ h]
          have hprod : prodIsoState d F y0 x0 =
              isoStateZ (d i₀) (F i₀) (t.2.1, t.2.2) (t.2.1, t.2.2) *
              ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) := by
            unfold prodIsoState
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [y0, x0, Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [hne]
          rw [hprod, huv t.1 (p.1 i₀) (p.2 i₀), huv t.1 (q.1 i₀) (q.2 i₀)]
          have hsqw : ((Real.sqrt (w₀ t.1) : ℝ) : ℂ) * star ((Real.sqrt (w₀ t.1) : ℝ) : ℂ) =
              ((w₀ t.1 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hw₀ t.1)]
          simp only [star_mul]
          calc ((Real.sqrt (w₀ t.1) : ℝ) : ℂ) * u t.1 (p.1 i₀) * v t.1 (p.2 i₀) *
                (isoStateZ (d i₀) (F i₀) (t.2.1, t.2.2) (t.2.1, t.2.2) *
                 ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i)) *
                (star (v t.1 (q.2 i₀)) * (star (u t.1 (q.1 i₀)) * star ((Real.sqrt (w₀ t.1) : ℝ) : ℂ)))
              = (((Real.sqrt (w₀ t.1) : ℝ) : ℂ) * star ((Real.sqrt (w₀ t.1) : ℝ) : ℂ)) *
                (u t.1 (p.1 i₀) * v t.1 (p.2 i₀) * (star (v t.1 (q.2 i₀)) * star (u t.1 (q.1 i₀)))) *
                isoStateZ (d i₀) (F i₀) (t.2.1, t.2.2) (t.2.1, t.2.2) *
                ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) := by ring
            _ = _ := by rw [hsqw]
        · intro y _ hy
          have hnot : ¬(((∀ i ≠ i₀, p.1 i = y.1 i) ∧ y.1 i₀ = t.2.1) ∧
              ((∀ i ≠ i₀, p.2 i = y.2 i) ∧ y.2 i₀ = t.2.2)) := by
            rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
            apply hy
            ext i
            · by_cases hi : i = i₀
              · subst hi; simp [y0, h2]
              · simp [y0, hi, h1 i hi]
            · by_cases hi : i = i₀
              · subst hi; simp [y0, h4]
              · simp [y0, hi, h3 i hi]
          by_cases hc1 : (∀ i ≠ i₀, p.1 i = y.1 i) ∧ y.1 i₀ = t.2.1
          · have hc2 : ¬((∀ i ≠ i₀, p.2 i = y.2 i) ∧ y.2 i₀ = t.2.2) := fun h => hnot ⟨hc1, h⟩
            simp [hc2]
          · simp [hc1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        have hnot : ¬(((∀ i ≠ i₀, q.1 i = x.1 i) ∧ x.1 i₀ = t.2.1) ∧
            ((∀ i ≠ i₀, q.2 i = x.2 i) ∧ x.2 i₀ = t.2.2)) := by
          rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          apply hx
          ext i
          · by_cases hi : i = i₀
            · subst hi; simp [x0, h2]
            · simp [x0, hi, h1 i hi]
          · by_cases hi : i = i₀
            · subst hi; simp [x0, h4]
            · simp [x0, hi, h3 i hi]
        by_cases hc1 : (∀ i ≠ i₀, q.1 i = x.1 i) ∧ x.1 i₀ = t.2.1
        · have hc2 : ¬((∀ i ≠ i₀, q.2 i = x.2 i) ∧ x.2 i₀ = t.2.2) := fun h => hnot ⟨hc1, h⟩
          simp [hc2]
        · simp [hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ι]
    rw [Fintype.sum_prod_type]
    have htr_i0 : ∑ ab : ZMod (d i₀) × ZMod (d i₀), isoStateZ (d i₀) (F i₀) ab ab = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply] using isoStateZ_trace (hd i₀) (F i₀)
    have hsum_j : ∑ j : Fin m₀,
        ((w₀ j : ℝ) : ℂ) * (X₀ j (p.1 i₀) (p.2 i₀) * star (X₀ j (q.1 i₀) (q.2 i₀))) =
        isoStateZ (d i₀) F₀ (p.1 i₀, p.2 i₀) (q.1 i₀, q.2 i₀) := by
      have := congr_fun (congr_fun hρ₀ (p.1 i₀, p.2 i₀)) (q.1 i₀, q.2 i₀)
      simpa [Matrix.sum_apply, Matrix.smul_apply, pureState, vecOfMat] using this.symm
    have hfactor :
        ∑ j : Fin m₀, ∑ ab : ZMod (d i₀) × ZMod (d i₀),
          (((w₀ j : ℝ) : ℂ) * (X₀ j (p.1 i₀) (p.2 i₀) * star (X₀ j (q.1 i₀) (q.2 i₀)))) *
          isoStateZ (d i₀) (F i₀) (ab.1, ab.2) (ab.1, ab.2) *
          ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) =
        (∑ j : Fin m₀, ((w₀ j : ℝ) : ℂ) * (X₀ j (p.1 i₀) (p.2 i₀) * star (X₀ j (q.1 i₀) (q.2 i₀)))) *
        (∑ ab : ZMod (d i₀) × ZMod (d i₀), isoStateZ (d i₀) (F i₀) ab ab) *
        ∏ i ∈ Finset.univ.erase i₀, isoStateZ (d i) (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [hfactor, hsum_j, htr_i0, mul_one]
    unfold prodIsoState
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [hne]
  rw [← hkraus]
  exact isSchmidtNumberLe_sep_kraus A' B' hsch

set_option maxHeartbeats 800000 in
private lemma prodIsoState_converse_active {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (F : Fin n → ℝ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (hsch : IsSchmidtNumberLe k (prodIsoState d F)) :
    (∏ i : Fin n, max 1 ((d i : ℝ) * F i)) ≤ (k : ℝ) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i => 1 < (d i : ℝ) * F i)
  let DA := (i : A) → ZMod (d i.1)
  let DB := (i : (Aᶜ : Finset (Fin n))) → ZMod (d i.1)
  -- Partial trace over `Aᶜ` via rectangular local Kraus operators `L_a ⊗ L_b`
  let ι := DB × DB
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let L : DB → Matrix DA (ProdGroup d) ℂ := fun b x y =>
    if (∀ i : A, x i = y i.1) ∧ (∀ i : (Aᶜ : Finset (Fin n)), b i = y i.1) then 1 else 0
  let ρA : Matrix (DA × DA) (DA × DA) ℂ :=
    fun p q => ∏ i : A, isoStateZ (d i.1) (F i.1) (p.1 i, p.2 i) (q.1 i, q.2 i)
  have hkraus : rectKrausMap (fun idx : Fin (Fintype.card ι) =>
      rectKronOp (L (eι idx).1) (L (eι idx).2)) (prodIsoState d F) = ρA := by
    ext p q
    unfold rectKrausMap
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rectKronOp]
    rw [Fintype.sum_equiv eι _ (fun ab : ι =>
      ∑ x : ProdGroup d × ProdGroup d,
        (∑ y : ProdGroup d × ProdGroup d,
          L ab.1 p.1 y.1 * L ab.2 p.2 y.2 * prodIsoState d F y x) *
        star (L ab.1 q.1 x.1 * L ab.2 q.2 x.2)) (fun _ => rfl)]
    let glue : DA → DB → ProdGroup d := fun a b i =>
      if hi : i ∈ A then a ⟨i, hi⟩ else b ⟨i, Finset.mem_compl.mpr hi⟩
    have hinner : ∀ ab : ι,
        ∑ x : ProdGroup d × ProdGroup d,
          (∑ y : ProdGroup d × ProdGroup d,
            L ab.1 p.1 y.1 * L ab.2 p.2 y.2 * prodIsoState d F y x) *
          star (L ab.1 q.1 x.1 * L ab.2 q.2 x.2) =
        ρA p q * ∏ i : (Aᶜ : Finset (Fin n)), isoStateZ (d i.1) (F i.1) (ab.1 i, ab.2 i) (ab.1 i, ab.2 i) := by
      intro ab
      let x0 : ProdGroup d × ProdGroup d := (glue q.1 ab.1, glue q.2 ab.2)
      let y0 : ProdGroup d × ProdGroup d := (glue p.1 ab.1, glue p.2 ab.2)
      have hL_glue : ∀ (a : DA) (b : DB), L b a (glue a b) = 1 := fun a b => by
        dsimp only [L, glue]
        have hcond : (∀ i : A, a i = if hi : i.1 ∈ A then a ⟨i.1, hi⟩ else b ⟨i.1, Finset.mem_compl.mpr hi⟩) ∧
            (∀ i : (Aᶜ : Finset (Fin n)), b i = if hi : i.1 ∈ A then a ⟨i.1, hi⟩ else b ⟨i.1, Finset.mem_compl.mpr hi⟩) :=
          ⟨fun i => by simp [i.2], fun i => by
            have hni : i.1 ∉ A := Finset.mem_compl.mp i.2
            simp [hni]⟩
        exact ite_eq_left_iff.mpr fun h => absurd hcond h
      have hL_ne : ∀ (a : DA) (b : DB) (z : ProdGroup d), z ≠ glue a b → L b a z = 0 := by
        intro a b z hne
        dsimp only [L]
        have hcond : ¬((∀ i : A, a i = z i.1) ∧ (∀ i : (Aᶜ : Finset (Fin n)), b i = z i.1)) := by
          rintro ⟨h1, h2⟩
          apply hne
          ext i
          dsimp only [glue]
          split_ifs with hi
          · exact (h1 ⟨i, hi⟩).symm
          · exact (h2 ⟨i, Finset.mem_compl.mpr hi⟩).symm
        exact ite_eq_right_iff.mpr fun h => absurd h hcond
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single y0]
        · rw [hL_glue, hL_glue, hL_glue, hL_glue]
          simp only [one_mul, star_one, mul_one]
          unfold prodIsoState
          have hunion : (Finset.univ : Finset (Fin n)) = A ∪ Aᶜ := (Finset.union_compl A).symm
          rw [hunion, Finset.prod_union disjoint_compl_right,
            ← Finset.prod_coe_sort A, ← Finset.prod_coe_sort Aᶜ]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            simp [y0, x0, glue, i.2]
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hni : i.1 ∉ A := Finset.mem_compl.mp i.2
            simp [y0, x0, glue, hni]
        · intro y _ hy
          by_cases h1 : y.1 = glue p.1 ab.1
          · have h2 : y.2 ≠ glue p.2 ab.2 := fun h => hy (Prod.ext h1 h)
            rw [hL_ne p.2 ab.2 y.2 h2]; simp
          · rw [hL_ne p.1 ab.1 y.1 h1]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        by_cases h1 : x.1 = glue q.1 ab.1
        · have h2 : x.2 ≠ glue q.2 ab.2 := fun h => hx (Prod.ext h1 h)
          rw [hL_ne q.2 ab.2 x.2 h2]; simp
        · rw [hL_ne q.1 ab.1 x.1 h1]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    have htr_Ac :
        ∑ ab : ι, ∏ i : (Aᶜ : Finset (Fin n)), isoStateZ (d i.1) (F i.1) (ab.1 i, ab.2 i) (ab.1 i, ab.2 i) = 1 := by
      let eB : ι ≃ ((i : (Aᶜ : Finset (Fin n))) → ZMod (d i.1) × ZMod (d i.1)) :=
        { toFun := fun ab i => (ab.1 i, ab.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.sum_equiv eB _ (fun f => ∏ i : (Aᶜ : Finset (Fin n)), isoStateZ (d i.1) (F i.1) (f i) (f i))
        (fun _ => rfl)).trans
        ((Fintype.prod_sum (fun (i : (Aᶜ : Finset (Fin n))) (ab : ZMod (d i.1) × ZMod (d i.1)) =>
          isoStateZ (d i.1) (F i.1) ab ab)).symm.trans
          (Finset.prod_eq_one fun i _ => by
            simpa [Matrix.trace, Matrix.diag_apply] using isoStateZ_trace (hd i.1) (F i.1)))
    rw [htr_Ac, mul_one]
  have hschA : IsSchmidtNumberLe k ρA := by
    rw [← hkraus]
    exact isSchmidtNumberLe_rect_sep_kraus _ _ hsch
  -- Map `DA` to `Fin (Fintype.card DA)` and invoke `unconditional_terhal_horodecki_mixed`
  let D_A := Fintype.card DA
  have hDA_card : D_A = ∏ i : A, d i.1 := by
    dsimp only [D_A, DA]; rw [Fintype.card_pi]; simp [ZMod.card]
  have hDA_pos : 0 < D_A := by
    rw [hDA_card]; exact Finset.prod_pos fun i _ => le_trans (by decide) (hd i.1)
  let eA : Fin D_A ≃ DA := (Fintype.equivFin DA).symm
  let ρA_fin : Matrix (Fin D_A × Fin D_A) (Fin D_A × Fin D_A) ℂ :=
    fun p q => ρA (eA p.1, eA p.2) (eA q.1, eA q.2)
  have hschA_fin : IsSchmidtNumberLe k ρA_fin := by
    rcases hschA with ⟨m, w, X, hw, hr, hρ⟩
    refine ⟨m, w, fun j a b => X j (eA a) (eA b), hw, fun j => ?_, ?_⟩
    · rcases hr j with ⟨U, V, hX⟩
      refine ⟨fun a r => U (eA a) r, fun r b => V r (eA b), ?_⟩
      ext a b
      change X j (eA a) (eA b) = ∑ r, U (eA a) r * V r (eA b)
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hX (eA a)) (eA b)
    · ext p q
      simpa [ρA_fin, Matrix.sum_apply, Matrix.smul_apply, pureState, vecOfMat] using
        congr_fun (congr_fun hρ (eA p.1, eA p.2)) (eA q.1, eA q.2)
  have htr_fin : Matrix.trace ρA_fin = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    change ∑ a : Fin D_A, ∑ b : Fin D_A, ρA (eA a, eA b) (eA a, eA b) = 1
    have hbij : ∑ a : Fin D_A, ∑ b : Fin D_A, ρA (eA a, eA b) (eA a, eA b) =
        ∑ a : DA, ∑ b : DA, ρA (a, b) (a, b) := by
      refine Fintype.sum_equiv eA _ _ fun a => Fintype.sum_equiv eA _ _ fun b => rfl
    rw [hbij]
    let eP : (DA × DA) ≃ ((i : A) → ZMod (d i.1) × ZMod (d i.1)) :=
      { toFun := fun ab i => (ab.1 i, ab.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_prod : ∑ a : DA, ∑ b : DA, ρA (a, b) (a, b) =
        ∑ ab : DA × DA, ρA ab ab := (Fintype.sum_prod_type (fun ab : DA × DA => ρA ab ab)).symm
    rw [hsum_prod]
    exact (Fintype.sum_equiv eP _ (fun f =>
      ∏ i : A, isoStateZ (d i.1) (F i.1) (f i) (f i)) (fun _ => rfl)).trans
      ((Fintype.prod_sum (fun (i : A) (ab : ZMod (d i.1) × ZMod (d i.1)) =>
        isoStateZ (d i.1) (F i.1) ab ab)).symm.trans
        (Finset.prod_eq_one fun i _ => by
          simpa [Matrix.trace, Matrix.diag_apply] using isoStateZ_trace (hd i.1) (F i.1)))
  have hbell_fin : Matrix.trace (bellProj D_A * ρA_fin) = ((∏ i : A, F i.1 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellProj, bellVec,
      Fintype.sum_prod_type, mul_assoc]
    change ∑ a : Fin D_A, ∑ b : Fin D_A, ∑ c : Fin D_A, ∑ e : Fin D_A,
        ((1 / (D_A : ℝ) : ℝ) : ℂ) * ((if a = b then (1 : ℂ) else 0) *
        (star (if c = e then (1 : ℂ) else 0) * ρA (eA c, eA e) (eA a, eA b))) =
      ((∏ i : A, F i.1 : ℝ) : ℂ)
    have hinner : ∀ a : Fin D_A,
        ∑ b : Fin D_A, ∑ c : Fin D_A, ∑ e : Fin D_A,
          ((1 / (D_A : ℝ) : ℝ) : ℂ) * ((if a = b then (1 : ℂ) else 0) *
          (star (if c = e then (1 : ℂ) else 0) * ρA (eA c, eA e) (eA a, eA b))) =
        ((1 / (D_A : ℝ) : ℝ) : ℂ) * ∑ c : Fin D_A, ρA (eA c, eA c) (eA a, eA a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro e _ he; simp [Ne.symm he]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    have hbij : ∑ a : Fin D_A, ∑ c : Fin D_A, ρA (eA c, eA c) (eA a, eA a) =
        ∑ a : DA, ∑ c : DA, ρA (c, c) (a, a) :=
      Fintype.sum_equiv eA _ _ fun a => Fintype.sum_equiv eA _ _ fun c => rfl
    rw [hbij]
    have hprod_sum :
        ((1 / (D_A : ℝ) : ℝ) : ℂ) * ∑ a : DA, ∑ c : DA, ρA (c, c) (a, a) =
        ∏ i : A, (((1 / (d i.1 : ℝ) : ℝ) : ℂ) *
          ∑ c : ZMod (d i.1), ∑ a : ZMod (d i.1), isoStateZ (d i.1) (F i.1) (c, c) (a, a)) := by
      rw [Finset.prod_mul_distrib]
      have hinv : ∏ i : A, ((1 / (d i.1 : ℝ) : ℝ) : ℂ) = ((1 / (D_A : ℝ) : ℝ) : ℂ) := by
        rw [hDA_card, Nat.cast_prod]
        push_cast
        simp [one_div, Finset.prod_inv_distrib]
      rw [hinv]
      congr 1
      rw [Finset.sum_comm]
      dsimp only [ρA, DA]
      have h1 : ∀ c : (i : A) → ZMod (d i.1),
          ∑ a : (i : A) → ZMod (d i.1), ∏ i : A, isoStateZ (d i.1) (F i.1) (c i, c i) (a i, a i) =
          ∏ i : A, ∑ a : ZMod (d i.1), isoStateZ (d i.1) (F i.1) (c i, c i) (a, a) :=
        fun c => (Fintype.prod_sum (fun (i : A) (a : ZMod (d i.1)) =>
          isoStateZ (d i.1) (F i.1) (c i, c i) (a, a))).symm
      rw [Finset.sum_congr rfl fun c _ => h1 c]
      exact (Fintype.prod_sum (fun (i : A) (c : ZMod (d i.1)) =>
        ∑ a : ZMod (d i.1), isoStateZ (d i.1) (F i.1) (c, c) (a, a))).symm
    rw [hprod_sum, Finset.prod_congr rfl fun i _ => isoStateZ_bell_overlap (hd i.1) (F i.1)]
    rw [Complex.ofReal_prod]
  have hth := unconditional_terhal_horodecki_mixed D_A k hDA_pos ρA_fin hschA_fin
  rw [htr_fin, hbell_fin] at hth
  simp only [Complex.ofReal_re, Complex.one_re, mul_one] at hth
  have hDA_pos_r : (0 : ℝ) < (D_A : ℝ) := by exact_mod_cast hDA_pos
  have hprod_le : (D_A : ℝ) * ∏ i : A, F i.1 ≤ (k : ℝ) := by
    have := (le_div_iff₀ hDA_pos_r).mp hth
    linarith
  have hmax_eq : (∏ i : Fin n, max 1 ((d i : ℝ) * F i)) = (D_A : ℝ) * ∏ i : A, F i.1 := by
    have hunion : (Finset.univ : Finset (Fin n)) = A ∪ Aᶜ := (Finset.union_compl A).symm
    rw [hunion, Finset.prod_union disjoint_compl_right]
    have hA_prod : ∏ i ∈ A, max 1 ((d i : ℝ) * F i) = (D_A : ℝ) * ∏ i : A, F i.1 := by
      rw [hDA_card, Nat.cast_prod, ← Finset.prod_coe_sort A, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hgt : 1 < (d i.1 : ℝ) * F i.1 := (Finset.mem_filter.mp i.2).2
      exact max_eq_right (le_of_lt hgt)
    have hAc_prod : ∏ i ∈ Aᶜ, max 1 ((d i : ℝ) * F i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hle : (d i : ℝ) * F i ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact max_eq_left hle
    rw [hA_prod, hAc_prod, mul_one]
  rwa [hmax_eq]

/-- 14. Theorems `thm:divisible` and `thm:overhead` for arbitrary products of isotropic states:
unconditional converse, divisible-budget exact iff, and uniform `< 2Q` overhead bound. -/
theorem thm_divisible_and_overhead_isotropic {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (F : Fin n → ℝ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    (∀ k : ℕ, IsSchmidtNumberLe k (prodIsoState d F) →
      (∏ i : Fin n, max 1 ((d i : ℝ) * F i)) ≤ (k : ℝ)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ prodDim d →
      (∀ S : Finset (Fin n), subgroupOrder d S < k → subgroupOrder d S ∣ k) →
      (IsSchmidtNumberLe k (prodIsoState d F) ↔
        (∏ i : Fin n, max 1 ((d i : ℝ) * F i)) ≤ (k : ℝ))) ∧
    (∃ M : ℕ, (M : ℝ) < 2 * (∏ i : Fin n, max 1 ((d i : ℝ) * F i)) ∧
      IsSchmidtNumberLe M (prodIsoState d F)) := by
  let r : Fin n → ℝ := fun i => max 0 (((d i : ℝ) * F i - 1) / ((d i : ℝ) - 1))
  have hr_bounds : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := fun i => by
    dsimp only [r]
    have hdi : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    rw [div_le_one (by linarith)]
    nlinarith [(hF i).2]
  have hQ_eq : coherenceQ d r = ∏ i : Fin n, max 1 ((d i : ℝ) * F i) := by
    unfold coherenceQ
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [r]
    have hdi : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    have hd1 : (d i : ℝ) - 1 ≠ 0 := by linarith
    by_cases hle : (d i : ℝ) * F i ≤ 1
    · have h0 : ((d i : ℝ) * F i - 1) / ((d i : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [max_eq_left h0, max_eq_left hle]; ring
    · push Not at hle
      have h0 : 0 ≤ ((d i : ℝ) * F i - 1) / ((d i : ℝ) - 1) :=
        div_nonneg (by linarith) (by linarith)
      rw [max_eq_right h0, max_eq_right (le_of_lt hle)]
      field_simp [hd1]; ring
  let F' : Fin n → ℝ := fun i => (1 + ((d i : ℝ) - 1) * r i) / (d i : ℝ)
  have hlift : ∀ k : ℕ, HasFactorWidthLe k (coherenceKernel d r) →
      IsSchmidtNumberLe k (prodIsoState d F) := by
    intro k hfw
    have hsch' : IsSchmidtNumberLe k (prodIsoState d F') :=
      finite_isoTwirl_mcEmbed_eq_prodIsoState d hd r hfw
    suffices hstep : ∀ (S : Finset (Fin n)),
        IsSchmidtNumberLe k (prodIsoState d (fun i => if i ∈ S then F i else F' i)) by
      have hfull := hstep Finset.univ
      simpa using hfull
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hsch'
    | @insert i₀ T hi₀ ih =>
      have hupd : (fun i => if i ∈ insert i₀ T then F i else F' i) =
          Function.update (fun i => if i ∈ T then F i else F' i) i₀ (F i₀) := by
        ext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      rw [hupd]
      by_cases hsep : F i₀ ≤ 1 / (d i₀ : ℝ)
      · exact prodIsoState_replace_site d hd _ i₀
          (isoStateZ_isSchmidtNumberLe_one (hd i₀) (hF i₀).1 hsep) ih
      · push Not at hsep
        have hF'_eq : F' i₀ = F i₀ := by
          dsimp only [F', r]
          have hdi : (2 : ℝ) ≤ (d i₀ : ℝ) := by exact_mod_cast hd i₀
          have hd0 : (d i₀ : ℝ) ≠ 0 := by linarith
          have hd1 : (d i₀ : ℝ) - 1 ≠ 0 := by linarith
          have hgt : 1 < (d i₀ : ℝ) * F i₀ := by
            have := mul_lt_mul_of_pos_left hsep (by linarith : (0 : ℝ) < (d i₀ : ℝ))
            rwa [mul_one_div_cancel hd0] at this
          have h0 : 0 ≤ ((d i₀ : ℝ) * F i₀ - 1) / ((d i₀ : ℝ) - 1) :=
            div_nonneg (by linarith) (by linarith)
          rw [max_eq_right h0]
          field_simp [hd0, hd1]; ring
        have heq_fn : Function.update (fun i => if i ∈ T then F i else F' i) i₀ (F i₀) =
            (fun i => if i ∈ T then F i else F' i) := by
          ext i
          by_cases h : i = i₀
          · subst h; simp [hi₀, hF'_eq]
          · simp [h]
        rwa [heq_fn]
  refine ⟨fun k hk => prodIsoState_converse_active d hd F hF hk, ?_, ?_⟩
  · intro k hk1 hkD hdiv
    constructor
    · exact prodIsoState_converse_active d hd F hF
    · intro hle
      rw [← hQ_eq] at hle
      exact hlift k ((thm_divisible_coherence_iff d hd r hr_bounds hk1 hkD hdiv).mpr hle)
  · rcases thm_overhead_coherence d hd r hr_bounds with ⟨hfw, hlt⟩
    rw [hQ_eq] at hlt
    exact ⟨overheadBound d r, hlt, hlift (overheadBound d r) hfw⟩

/-- 15. Corollary `cor:exactcost` (headline theorem of `papers/isotropic-zero-error-schmidt`):
(a) exact finite power-of-two Schmidt-number criterion for arbitrary qubit isotropic products;
(b) exact regularized zero-error entanglement cost `log₂ max{1, d F}` for every `d ≥ 2`, `F ∈ [0, 1]`. -/
theorem cor_exact_zero_error_locc_cost :
    (∀ (n m : ℕ) (F : Fin n → ℝ), (∀ i, 0 ≤ F i ∧ F i ≤ 1) → m ≤ n →
      haveI : ∀ _ : Fin n, NeZero 2 := fun _ => ⟨by decide⟩
      (IsSchmidtNumberLe (2 ^ m) (prodIsoState (fun _ : Fin n => 2) F) ↔
        (∏ i : Fin n, max 1 (2 * F i)) ≤ (2 : ℝ) ^ m)) ∧
    (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (F : ℝ), 0 ≤ F → F ≤ 1 →
      ∃ sn : ℕ → ℕ,
        (∀ n : ℕ, 1 ≤ n →
          IsSchmidtNumberLe (sn n) (prodIsoState (fun _ : Fin n => d) (fun _ => F)) ∧
          ∀ k : ℕ, IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => d) (fun _ => F)) →
            sn n ≤ k) ∧
        Filter.Tendsto (fun n : ℕ => Real.logb 2 (sn n : ℝ) / (n : ℝ))
          Filter.atTop (nhds (Real.logb 2 (max 1 ((d : ℝ) * F))))) := by
  classical
  constructor
  · intro n m F hF hmn
    have : ∀ _ : Fin n, NeZero 2 := fun _ => ⟨by decide⟩
    have hmain := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
      (fun _ => le_rfl) F hF).2.1 (2 ^ m) (Nat.one_le_pow m 2 (by decide))
      (by simp [prodDim, Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmn])
      (fun S hS => by
        have hord : subgroupOrder (fun _ : Fin n => 2) S = 2 ^ S.card := by
          simp [subgroupOrder]
        rw [hord] at hS ⊢
        have hlt : S.card < m := by
          by_contra hge; push Not at hge
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
          omega
        exact Nat.pow_dvd_pow 2 (le_of_lt hlt))
    simpa using hmain
  · intro d _ hd F hF0 hF1
    have hex : ∀ n : ℕ, ∃ k : ℕ,
        IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => d) (fun _ => F)) := fun n => by
      rcases (thm_divisible_and_overhead_isotropic (fun _ : Fin n => d) (fun _ => hd)
        (fun _ => F) (fun _ => ⟨hF0, hF1⟩)).2.2 with ⟨M, _, hM⟩
      exact ⟨M, hM⟩
    let sn : ℕ → ℕ := fun n => Nat.find (hex n)
    refine ⟨sn, fun n _ => ⟨Nat.find_spec (hex n), fun k hk => Nat.find_min' (hex n) hk⟩, ?_⟩
    let q : ℝ := max 1 ((d : ℝ) * F)
    have hq1 : 1 ≤ q := le_max_left _ _
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hbounds : ∀ n : ℕ, 1 ≤ n →
        Real.logb 2 q ≤ Real.logb 2 (sn n : ℝ) / (n : ℝ) ∧
        Real.logb 2 (sn n : ℝ) / (n : ℝ) ≤ Real.logb 2 q + 1 / (n : ℝ) := by
      intro n hn
      have hQ : (∏ _i : Fin n, max 1 ((d : ℝ) * F)) = q ^ n := by simp [q]
      have hiso := thm_divisible_and_overhead_isotropic (fun _ : Fin n => d) (fun _ => hd)
        (fun _ => F) (fun _ => ⟨hF0, hF1⟩)
      have hlow : q ^ n ≤ (sn n : ℝ) := by
        rw [← hQ]; exact hiso.1 (sn n) (Nat.find_spec (hex n))
      have hhigh : (sn n : ℝ) ≤ 2 * q ^ n := by
        rcases hiso.2.2 with ⟨M, hMlt, hMsch⟩
        rw [hQ] at hMlt
        have hle : sn n ≤ M := Nat.find_min' (hex n) hMsch
        exact le_of_lt (lt_of_le_of_lt (by exact_mod_cast hle) hMlt)
      have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
      have hsn_pos : 0 < (sn n : ℝ) := lt_of_lt_of_le hqn_pos hlow
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlog_low : (n : ℝ) * Real.logb 2 q ≤ Real.logb 2 (sn n : ℝ) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hqn_pos hlow
        rwa [Real.logb_pow] at this
      have hlog_high : Real.logb 2 (sn n : ℝ) ≤ (n : ℝ) * Real.logb 2 q + 1 := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsn_pos hhigh
        rw [Real.logb_mul (by norm_num) (ne_of_gt hqn_pos), Real.logb_self_eq_one (by norm_num),
          Real.logb_pow] at this
        linarith
      constructor
      · rw [le_div_iff₀ hn_pos]; linarith
      · rw [div_le_iff₀ hn_pos]; field_simp [ne_of_gt hn_pos]; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [q] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
    · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by simpa [q] using (hbounds n hn).1⟩
    · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by simpa [q, one_div] using (hbounds n hn).2⟩

end IsotropicZeroErrorSchmidt.MonotoneTransportCost

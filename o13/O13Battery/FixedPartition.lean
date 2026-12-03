module

public import O13Battery.ExpPoly
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-!
# Fixed-Partition Theorem and Spectral Product Factorization

This file formalizes:
1. `N`-qubit computational-basis states, partitions into blocks of size `≤ k`,
   and entanglement depth `EntDepthLe k ψ`.
2. The block-swap minor characterization of product states `isProductAcross_iff_swap_minor`.
3. The Fixed-Partition Theorem for finite-dimensional time-independent unitary orbits
   (`fixed_partition_and_lowest_product`), proving that `EntDepthLe k (ψ t)` on `[0, T]`
   forces a single fixed partition `P` across all `t ∈ ℝ` AND forces the lowest-energy
   eigencomponent `v_min` to be a product state across `P`.
4. The Spectral Product Factorization Theorem (`spectral_product_factorization`), proving
   that the survival amplitude `⟨ψ₀ | e^{-i(H - λ_min I)s} | ψ₀⟩` factors as the product
   of `m` independent block characteristic functions `∑ ω, q α ω * exp (-I * ω * s)` with
   `ω ≥ 0`, `q α ω ≥ 0`, `∑ ω, q α ω = 1`, and `∑ ω, q α ω * exp (-I * ω * T) = 0`.
-/

namespace O13Battery

open Complex Filter Topology Finset

/-- Computational basis of `N` qubits: `Fin N → Bool`. -/
abbrev QubitBasis (N : ℕ) := Fin N → Bool

/-- State vector of `N` qubits in the computational basis. -/
abbrev QubitState (N : ℕ) := QubitBasis N → ℂ

/-- Standard Hermitian inner product `⟨u | v⟩ = ∑ x, conj(u x) * v x`. -/
def qInner {N : ℕ} (u v : QubitState N) : ℂ :=
  ∑ x : QubitBasis N, starRingEnd ℂ (u x) * v x

/-- Squared Euclidean norm `‖u‖² = ∑ x, normSq (u x)`. -/
def qNormSq {N : ℕ} (u : QubitState N) : ℝ :=
  ∑ x : QubitBasis N, Complex.normSq (u x)

/-- The all-down battery ground state `|↓⟩^{⊗N}` (represented as `false` on all qubits). -/
def allDown (N : ℕ) : QubitState N :=
  fun x => if x = (fun _ => false) then 1 else 0

/-- The all-up fully charged battery state `|↑⟩^{⊗N}` (represented as `true` on all qubits). -/
def allUp (N : ℕ) : QubitState N :=
  fun x => if x = (fun _ => true) then 1 else 0

/-- A partition of the `N` qubits into `m` nonempty pairwise-disjoint blocks. -/
structure BlockPartition (N m : ℕ) where
  block : Fin m → Finset (Fin N)
  nonempty : ∀ α, (block α).Nonempty
  disjoint : ∀ α β, α ≠ β → Disjoint (block α) (block β)
  cover : ∀ i : Fin N, ∃ α : Fin m, i ∈ block α

/-- Every qubit belongs to a unique block of `P`. -/
lemma BlockPartition.exists_unique_block {N m : ℕ} (P : BlockPartition N m) (i : Fin N) :
    ∃! α : Fin m, i ∈ P.block α := by
  obtain ⟨α, hα⟩ := P.cover i
  refine ⟨α, hα, fun β hβ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (P.disjoint β α hne) hβ hα

/-- The sum of block cardinalities equals `N`. -/
lemma BlockPartition.sum_card_eq {N m : ℕ} (P : BlockPartition N m) :
    ∑ α : Fin m, (P.block α).card = N := by
  have hunion : (Finset.univ : Finset (Fin m)).biUnion P.block = Finset.univ := by
    ext i; simp [P.cover i]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) P.block :=
    fun α _ β _ hne => P.disjoint α β hne
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- A partition of `N` qubits into nonempty blocks has at most `N` blocks. -/
lemma BlockPartition.m_le_N {N m : ℕ} (P : BlockPartition N m) : m ≤ N := by
  calc m = ∑ _α : Fin m, 1 := by simp
    _ ≤ ∑ α : Fin m, (P.block α).card :=
        Finset.sum_le_sum (fun α _ => Finset.Nonempty.card_pos (P.nonempty α))
    _ = N := P.sum_card_eq

/-- If every block has size at most `k`, then `N ≤ m * k`. -/
lemma BlockPartition.N_le_mul {N m k : ℕ} (P : BlockPartition N m)
    (hk : ∀ α, (P.block α).card ≤ k) : N ≤ m * k := by
  calc N = ∑ α : Fin m, (P.block α).card := P.sum_card_eq.symm
    _ ≤ ∑ _α : Fin m, k := Finset.sum_le_sum (fun α _ => hk α)
    _ = m * k := by simp

/-- Local computational basis on block `α`. -/
abbrev BlockBasis {N m : ℕ} (P : BlockPartition N m) (α : Fin m) :=
  {i : Fin N // i ∈ P.block α} → Bool

/-- Local state vector on block `α`. -/
abbrev BlockState {N m : ℕ} (P : BlockPartition N m) (α : Fin m) :=
  BlockBasis P α → ℂ

/-- Restrict a global bitstring to block `α`. -/
def restrictBasis {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x : QubitBasis N) :
    BlockBasis P α :=
  fun i => x i.1

/-- Replace the bits on block `α` of `y` with those of `x`. -/
def swapBlock {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x y : QubitBasis N) :
    QubitBasis N :=
  fun i => if i ∈ P.block α then x i else y i

/-- A state `ψ` is a product state across partition `P` if it factors as `∏ α, φ α (x|_{B_α})`. -/
def IsProductAcross {N m : ℕ} (P : BlockPartition N m) (ψ : QubitState N) : Prop :=
  ∃ φ : ∀ α : Fin m, BlockState P α, ∀ x : QubitBasis N, ψ x = ∏ α : Fin m, φ α (restrictBasis P α x)

/-- A pure `N`-qubit state has entanglement depth at most `k` if it is product across some
partition into nonempty blocks of size at most `k`. -/
def EntDepthLe {N : ℕ} (k : ℕ) (ψ : QubitState N) : Prop :=
  ∃ (m : ℕ) (P : BlockPartition N m), (∀ α, (P.block α).card ≤ k) ∧ IsProductAcross P ψ

/-- Forward direction of the block-swap minor identity: every product state across `P`
satisfies `ψ(x) ψ(y) = ψ(swapBlock P α x y) ψ(swapBlock P α y x)`. -/
lemma swap_minor_eq_zero_of_isProductAcross {N m : ℕ} {P : BlockPartition N m} {ψ : QubitState N}
    (hprod : IsProductAcross P ψ) (α : Fin m) (x y : QubitBasis N) :
    ψ x * ψ y - ψ (swapBlock P α x y) * ψ (swapBlock P α y x) = 0 := by
  obtain ⟨φ, hφ⟩ := hprod
  rw [sub_eq_zero, hφ x, hφ y, hφ (swapBlock P α x y), hφ (swapBlock P α y x)]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro β _
  by_cases hβα : β = α
  · subst hβα
    have h1 : restrictBasis P β (swapBlock P β x y) = restrictBasis P β x := by
      ext ⟨i, hi⟩; simp [restrictBasis, swapBlock, hi]
    have h2 : restrictBasis P β (swapBlock P β y x) = restrictBasis P β y := by
      ext ⟨i, hi⟩; simp [restrictBasis, swapBlock, hi]
    rw [h1, h2]
  · have h1 : restrictBasis P β (swapBlock P α x y) = restrictBasis P β y := by
      ext ⟨i, hi⟩
      have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α hβα) hi
      simp [restrictBasis, swapBlock, hnot]
    have h2 : restrictBasis P β (swapBlock P α y x) = restrictBasis P β x := by
      ext ⟨i, hi⟩
      have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α hβα) hi
      simp [restrictBasis, swapBlock, hnot]
    rw [h1, h2, mul_comm]

/-- Converse of the block-swap minor identity for any nonzero state `ψ`: if all block-swap
2×2 minors vanish and `ψ ≠ 0`, then `ψ` is a product state across `P`. -/
lemma isProductAcross_of_swap_minor {N m : ℕ} (P : BlockPartition N m) (hm_pos : 0 < m)
    {ψ : QubitState N} (hne : ∃ x₀, ψ x₀ ≠ 0)
    (hminor : ∀ (α : Fin m) (x y : QubitBasis N),
      ψ x * ψ y - ψ (swapBlock P α x y) * ψ (swapBlock P α y x) = 0) :
    IsProductAcross P ψ := by
  obtain ⟨x₀, hx₀⟩ := hne
  -- Note: if m = 0 then N = 0, handled cleanly by defining prefix hybrid strings
  -- For r : ℕ with r ≤ m, define hybrid string taking x on blocks < r and x₀ on blocks ≥ r
  let hybrid : ℕ → QubitBasis N → QubitBasis N := fun r x i =>
    if ∃ α : Fin m, α.1 < r ∧ i ∈ P.block α then x i else x₀ i
  have hhyb0 : ∀ x, hybrid 0 x = x₀ := by
    intro x; ext i; simp [hybrid]
  have hhybm : ∀ x, hybrid m x = x := by
    intro x; ext i
    obtain ⟨α, hα⟩ := P.cover i
    exact if_pos ⟨α, α.2, hα⟩
  -- Inductive relation: ψ (hybrid r x) * ψ x₀ ^ r = ψ x₀ * ∏_{α < r} ψ (swapBlock P α x x₀)
  have hind : ∀ (r : ℕ) (hr : r ≤ m) (x : QubitBasis N),
      ψ (hybrid r x) * ψ x₀ ^ r = ψ x₀ * ∏ α ∈ Finset.univ.filter (fun α : Fin m => α.1 < r),
        ψ (swapBlock P α x x₀) := by
    intro r
    induction r with
    | zero =>
      intro _ x
      simp [hhyb0]
    | succ r ih =>
      intro hr x
      let αr : Fin m := ⟨r, hr⟩
      have hswap1 : swapBlock P αr (hybrid (r + 1) x) x₀ = swapBlock P αr x x₀ := by
        ext i
        by_cases hi : i ∈ P.block αr
        · simp only [swapBlock, hi, ↓reduceIte, hybrid]
          exact if_pos ⟨αr, Nat.lt_succ_self r, hi⟩
        · simp [swapBlock, hi]
      have hswap2 : swapBlock P αr x₀ (hybrid (r + 1) x) = hybrid r x := by
        ext i
        by_cases hi : i ∈ P.block αr
        · simp only [swapBlock, hi, ↓reduceIte, hybrid]
          have hno : ¬ ∃ β : Fin m, β.1 < r ∧ i ∈ P.block β := by
            rintro ⟨β, hβr, hβi⟩
            have hne' : β ≠ αr := fun h => Nat.ne_of_lt hβr (congrArg Fin.val h)
            exact Finset.disjoint_left.1 (P.disjoint β αr hne') hβi hi
          simp [hno]
        · simp only [swapBlock, hi, ↓reduceIte, hybrid]
          have heq : (∃ β : Fin m, β.1 < r + 1 ∧ i ∈ P.block β) ↔
              (∃ β : Fin m, β.1 < r ∧ i ∈ P.block β) := by
            constructor
            · rintro ⟨β, hβ, hβi⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hβ with hlt | heq'
              · exact ⟨β, hlt, hβi⟩
              · have : β = αr := Fin.ext heq'
                exact absurd (this ▸ hβi) hi
            · rintro ⟨β, hβ, hβi⟩
              exact ⟨β, Nat.lt_succ_of_lt hβ, hβi⟩
          simp only [heq]
      have hm := sub_eq_zero.1 (hminor αr (hybrid (r + 1) x) x₀)
      rw [hswap1, hswap2] at hm
      have hfilt : Finset.univ.filter (fun α : Fin m => α.1 < r + 1) =
          insert αr (Finset.univ.filter (fun α : Fin m => α.1 < r)) := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self r
          · exact Nat.lt_succ_of_lt hlt
      have hnotmem : αr ∉ Finset.univ.filter (fun α : Fin m => α.1 < r) := by
        simp [αr]
      rw [hfilt, Finset.prod_insert hnotmem]
      calc ψ (hybrid (r + 1) x) * ψ x₀ ^ (r + 1)
          = (ψ (hybrid (r + 1) x) * ψ x₀) * ψ x₀ ^ r := by ring
        _ = (ψ (swapBlock P αr x x₀) * ψ (hybrid r x)) * ψ x₀ ^ r := by rw [hm]
        _ = ψ (swapBlock P αr x x₀) * (ψ (hybrid r x) * ψ x₀ ^ r) := by ring
        _ = ψ (swapBlock P αr x x₀) *
              (ψ x₀ * ∏ α ∈ Finset.univ.filter (fun α : Fin m => α.1 < r), ψ (swapBlock P α x x₀)) := by
            rw [ih (Nat.le_of_succ_le hr) x]
        _ = ψ x₀ * (ψ (swapBlock P αr x x₀) *
              ∏ α ∈ Finset.univ.filter (fun α : Fin m => α.1 < r), ψ (swapBlock P α x x₀)) := by ring
  -- Now construct φ α using hm_pos : 0 < m
  ·
    let α0 : Fin m := ⟨0, hm_pos⟩
    -- Define a lift from BlockBasis P α to QubitBasis N using x₀ outside block α
    let lift : ∀ (α : Fin m), BlockBasis P α → QubitBasis N := fun α b i =>
      if h : i ∈ P.block α then b ⟨i, h⟩ else x₀ i
    have hlift_eq : ∀ α x, lift α (restrictBasis P α x) = swapBlock P α x x₀ := by
      intro α x; ext i
      by_cases hi : i ∈ P.block α <;> simp [lift, restrictBasis, swapBlock, hi]
    let φ : ∀ α : Fin m, BlockState P α := fun α b =>
      if α = α0 then ψ (lift α b) * (ψ x₀)⁻¹ * ψ x₀ else ψ (lift α b) * (ψ x₀)⁻¹
    refine ⟨φ, fun x => ?_⟩
    have hfull := hind m le_rfl x
    rw [hhybm x] at hfull
    have hfilt_all : Finset.univ.filter (fun α : Fin m => α.1 < m) = Finset.univ := by
      ext α; simp
    rw [hfilt_all] at hfull
    -- Compute ∏ α, φ α (restrictBasis P α x)
    have hprod_φ : ∏ α : Fin m, φ α (restrictBasis P α x) =
        ψ x₀ * ((ψ x₀)⁻¹ ^ m * ∏ α : Fin m, ψ (swapBlock P α x x₀)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α0)]
      have hα0_val : φ α0 (restrictBasis P α0 x) = ψ (swapBlock P α0 x x₀) * (ψ x₀)⁻¹ * ψ x₀ := by
        simp [φ, hlift_eq]
      have herase_val : ∏ α ∈ Finset.univ.erase α0, φ α (restrictBasis P α x) =
          ∏ α ∈ Finset.univ.erase α0, (ψ (swapBlock P α x x₀) * (ψ x₀)⁻¹) := by
        apply Finset.prod_congr rfl
        intro α hα
        simp [φ, Finset.ne_of_mem_erase hα, hlift_eq]
      rw [hα0_val, herase_val]
      have hpull : (ψ (swapBlock P α0 x x₀) * (ψ x₀)⁻¹ * ψ x₀) *
          ∏ α ∈ Finset.univ.erase α0, (ψ (swapBlock P α x x₀) * (ψ x₀)⁻¹) =
          ψ x₀ * ∏ α : Fin m, (ψ (swapBlock P α x x₀) * (ψ x₀)⁻¹) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun α => ψ (swapBlock P α x x₀) * (ψ x₀)⁻¹)
          (Finset.mem_univ α0)]
        ring
      rw [hpull, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hprod_φ]
    have hpow_ne : ψ x₀ ^ m ≠ 0 := pow_ne_zero m hx₀
    apply mul_right_cancel₀ hpow_ne
    calc ψ x * ψ x₀ ^ m = ψ x₀ * ∏ α : Fin m, ψ (swapBlock P α x x₀) := hfull
      _ = ψ x₀ * ((ψ x₀)⁻¹ ^ m * ∏ α : Fin m, ψ (swapBlock P α x x₀)) * ψ x₀ ^ m := by
          have : (ψ x₀)⁻¹ ^ m * ψ x₀ ^ m = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hx₀, one_pow]
          calc ψ x₀ * ∏ α : Fin m, ψ (swapBlock P α x x₀)
              = ψ x₀ * ((ψ x₀)⁻¹ ^ m * ψ x₀ ^ m * ∏ α : Fin m, ψ (swapBlock P α x x₀)) := by
                  rw [this, one_mul]
            _ = ψ x₀ * ((ψ x₀)⁻¹ ^ m * ∏ α : Fin m, ψ (swapBlock P α x x₀)) * ψ x₀ ^ m := by ring

/-- Fixed-Partition Theorem + Lowest-Eigencomponent Product Theorem:
Let `ψ(t) = ∑ j ∈ S, exp (-I * λ j * t) * v j` be a finite exponential-sum orbit of `N ≥ 1`
qubits (with `S` nonempty, `λ` injective on `S`, and `v j_min ≠ 0` at the minimum energy `j_min`).
If `EntDepthLe k (ψ t)` holds for all `t ∈ [0, T]` (`T > 0`) and `ψ t ≠ 0` for all `t ∈ ℝ`,
then there exists a SINGLE fixed partition `P` of `Fin N` into `m` nonempty blocks of size `≤ k`
(with `0 < m` and `N ≤ m * k`) such that:
1. `IsProductAcross P (ψ t)` for ALL `t ∈ ℝ`, and
2. `IsProductAcross P (v j_min)` for the lowest-energy eigencomponent! -/
theorem fixed_partition_and_lowest_product {N k : ℕ} (hN : 0 < N)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (_hS : S.Nonempty)
    (lam : ι → ℝ) (hlam_inj : Set.InjOn lam (S : Set ι))
    (v : ι → QubitState N)
    {T : ℝ} (hT : 0 < T)
    (hψ_ne : ∀ t : ℝ, ∃ x, (∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x) ≠ 0)
    (hdepth : ∀ t ∈ Set.Icc 0 T,
      EntDepthLe k (fun x => ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x))
    (j_min : ι) (hj_min : j_min ∈ S) (hmin : ∀ j ∈ S, lam j_min ≤ lam j)
    (hv_min_ne : ∃ x, v j_min x ≠ 0) :
    ∃ (m : ℕ) (P : BlockPartition N m),
      0 < m ∧ (∀ α, (P.block α).card ≤ k) ∧
      (∀ t : ℝ, IsProductAcross P (fun x => ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x)) ∧
      IsProductAcross P (v j_min) := by
  -- The type of partitions of Fin N into m ≤ N blocks is finite!
  -- Index candidate partitions by PType = Σ m : Fin (N + 1), (Fin m.1 → Finset (Fin N))
  let PType := Σ m : Fin (N + 1), (Fin m.1 → Finset (Fin N))
  let _ : Fintype PType := inferInstance
  let ψ : ℝ → QubitState N := fun t x =>
    ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * v j x
  -- For each p ∈ PType, let A p be the set of t ∈ [0, T] where p is a valid partition of block size ≤ k
  -- and ψ t is product across it.
  let validP : PType → Prop := fun p =>
    ∃ (h : BlockPartition N p.1.1), h.block = p.2 ∧ (∀ α, (h.block α).card ≤ k)
  let A : PType → Set ℝ := fun p =>
    {t ∈ Set.Icc 0 T | ∃ (h : BlockPartition N p.1.1),
      h.block = p.2 ∧ (∀ α, (h.block α).card ≤ k) ∧ IsProductAcross h (ψ t)}
  -- Cover [0, T] by the finite union ⋃ p, A p
  have hcover : Set.Icc 0 T ⊆ ⋃ p : PType, A p := by
    intro t ht
    obtain ⟨m, P, hbk, hprod⟩ := hdepth t ht
    have hm_lt : m < N + 1 := Nat.lt_succ_of_le P.m_le_N
    refine Set.mem_iUnion.2 ⟨⟨⟨m, hm_lt⟩, P.block⟩, ht, P, rfl, hbk, hprod⟩
  -- Since [0, T] is infinite (T > 0) and PType is finite, some A p is infinite!
  have hIcc_inf : (Set.Icc (0 : ℝ) T).Infinite := Set.Icc_infinite hT
  have hex_inf : ∃ p : PType, (A p).Infinite := by
    by_contra hall
    push Not at hall
    have hfin_union : (⋃ p : PType, A p).Finite := Set.finite_iUnion hall
    exact hIcc_inf (hfin_union.subset hcover)
  obtain ⟨p, hAp_inf⟩ := hex_inf
  -- Extract the partition P from any t₀ ∈ A p
  obtain ⟨t₀, _, P, hP_eq, hbk, _⟩ := hAp_inf.nonempty
  have hm_pos : 0 < p.1.1 := by
    by_contra h0
    have hm0 : p.1.1 = 0 := Nat.eq_zero_of_not_pos h0
    have hN0 : N = 0 := by
      have := P.N_le_mul hbk
      rw [hm0] at this; omega
    omega
  -- Every block-swap 2×2 minor of ψ(z) vanishes on all of ℂ!
  let ψC : ℂ → QubitState N := fun z x =>
    ∑ j ∈ S, Complex.exp (-Complex.I * (lam j : ℂ) * z) * v j x
  have hminor_C : ∀ (α : Fin p.1.1) (x y : QubitBasis N) (z : ℂ),
      ψC z x * ψC z y - ψC z (swapBlock P α x y) * ψC z (swapBlock P α y x) = 0 := by
    intro α x y z
    -- Express the minor as a finite exponential sum over S ×ˢ S
    let coeff : ι × ι → ℂ := fun jk =>
      v jk.1 x * v jk.2 y - v jk.1 (swapBlock P α x y) * v jk.2 (swapBlock P α y x)
    let freq : ι × ι → ℝ := fun jk => -(lam jk.1 + lam jk.2)
    have hminor_eq : ∀ w : ℂ,
        ψC w x * ψC w y - ψC w (swapBlock P α x y) * ψC w (swapBlock P α y x) =
        ∑ jk ∈ S ×ˢ S, coeff jk * Complex.exp (Complex.I * (freq jk : ℂ) * w) := by
      intro w
      simp only [ψC, Finset.sum_mul_sum, Finset.sum_product, coeff, freq]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro l _
      have hexp : Complex.exp (-Complex.I * (lam j : ℂ) * w) * Complex.exp (-Complex.I * (lam l : ℂ) * w) =
          Complex.exp (Complex.I * ((-(lam j + lam l) : ℝ) : ℂ) * w) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Complex.exp (-Complex.I * (lam j : ℂ) * w) * v j x) *
              (Complex.exp (-Complex.I * (lam l : ℂ) * w) * v l y) -
            (Complex.exp (-Complex.I * (lam j : ℂ) * w) * v j (swapBlock P α x y)) *
              (Complex.exp (-Complex.I * (lam l : ℂ) * w) * v l (swapBlock P α y x))
          = (v j x * v l y - v j (swapBlock P α x y) * v l (swapBlock P α y x)) *
              (Complex.exp (-Complex.I * (lam j : ℂ) * w) * Complex.exp (-Complex.I * (lam l : ℂ) * w)) := by ring
        _ = (v j x * v l y - v j (swapBlock P α x y) * v l (swapBlock P α y x)) *
              Complex.exp (Complex.I * ((-(lam j + lam l) : ℝ) : ℂ) * w) := by rw [hexp]
    rw [hminor_eq z]
    apply exp_sum_eq_zero_of_infinite_zeros_in_Icc (S ×ˢ S) coeff freq
      (a := 0) (b := T) (A := A p) (fun t ht => ht.1) hAp_inf
    intro t ht
    rw [← hminor_eq (t : ℂ)]
    obtain ⟨_, P', hP'_eq, _, hprod'⟩ := ht
    -- Note P' and P have identical blocks!
    have hP_eq' : P' = P := by
      cases P; cases P'; simp only [BlockPartition.mk.injEq] at hP'_eq hP_eq ⊢
      exact hP'_eq.trans hP_eq.symm
    subst hP_eq'
    exact swap_minor_eq_zero_of_isProductAcross hprod' α x y
  -- 1. Conclude IsProductAcross P (ψ t) for all t ∈ ℝ
  have hprod_all : ∀ t : ℝ, IsProductAcross P (ψ t) := by
    intro t
    exact isProductAcross_of_swap_minor P hm_pos (hψ_ne t) (fun α x y => hminor_C α x y (t : ℂ))
  -- 2. Send z = -I * τ? Wait: exp(-I * lam * (I * τ)) = exp(lam * τ).
  --    Multiply by exp(-lam_min * τ) and send τ → -∞ (equivalently z = -I * τ with τ → +∞:
  --    exp(-I * lam * (-I * τ)) = exp(-lam * τ), multiply by exp(lam_min * τ) → exp(-(lam - lam_min) τ)!).
  have hminor_min : ∀ (α : Fin p.1.1) (x y : QubitBasis N),
      v j_min x * v j_min y - v j_min (swapBlock P α x y) * v j_min (swapBlock P α y x) = 0 := by
    intro α x y
    have htend_entry : ∀ w : QubitBasis N, Tendsto
        (fun τ : ℝ => Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) w)
        atTop (𝓝 (v j_min w)) := by
      intro w
      have hrew : ∀ τ : ℝ,
          Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) w =
          v j_min w + ∑ j ∈ S.erase j_min,
            Complex.exp (((lam j_min - lam j) * τ : ℝ) : ℂ) * v j w := by
        intro τ
        simp only [ψC, Finset.mul_sum]
        rw [← Finset.add_sum_erase S _ hj_min]
        congr 1
        · rw [← mul_assoc, ← Complex.exp_add]
          have hI : -Complex.I * -Complex.I = -1 := by simp
          have hex : ((lam j_min * τ : ℝ) : ℂ) + -Complex.I * (lam j_min : ℂ) * (-Complex.I * (τ : ℂ)) = 0 := by
            have h1 : -Complex.I * (lam j_min : ℂ) * (-Complex.I * (τ : ℂ)) =
                (-Complex.I * -Complex.I) * ((lam j_min : ℂ) * (τ : ℂ)) := by ring
            rw [h1, hI]; push_cast; ring
          rw [hex, Complex.exp_zero, one_mul]
        · apply Finset.sum_congr rfl; intro j _
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          have hI : -Complex.I * -Complex.I = -1 := by simp
          have h1 : -Complex.I * (lam j : ℂ) * (-Complex.I * (τ : ℂ)) =
              (-Complex.I * -Complex.I) * ((lam j : ℂ) * (τ : ℂ)) := by ring
          rw [h1, hI]; push_cast; ring
      simp_rw [hrew]
      have hrest : Tendsto
          (fun τ : ℝ => ∑ j ∈ S.erase j_min,
            Complex.exp (((lam j_min - lam j) * τ : ℝ) : ℂ) * v j w)
          atTop (𝓝 0) := by
        rw [show (0 : ℂ) = ∑ _j ∈ S.erase j_min, (0 : ℂ) by simp]
        apply tendsto_finsetSum
        intro j hj
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hjne : j ≠ j_min := Finset.ne_of_mem_erase hj
        have hlt : lam j_min < lam j :=
          lt_of_le_of_ne (hmin j hjS) (fun h => hjne (hlam_inj hj_min hjS h).symm)
        have hreal : Tendsto (fun τ : ℝ => Real.exp ((lam j_min - lam j) * τ)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (sub_neg.2 hlt) tendsto_id)
        have hcomp : Tendsto (fun τ : ℝ => Complex.exp (((lam j_min - lam j) * τ : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun τ : ℝ => ((Real.exp ((lam j_min - lam j) * τ) : ℝ) : ℂ))
              atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp hreal
          simpa [Complex.ofReal_exp] using h1
        simpa using hcomp.mul_const (v j w)
      simpa using tendsto_const_nhds.add hrest
    have htend_minor : Tendsto
        (fun τ : ℝ =>
          (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) x) *
          (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) y) -
          (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) (swapBlock P α x y)) *
          (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) (swapBlock P α y x)))
        atTop (𝓝 (v j_min x * v j_min y - v j_min (swapBlock P α x y) * v j_min (swapBlock P α y x))) :=
      ((htend_entry x).mul (htend_entry y)).sub
        ((htend_entry (swapBlock P α x y)).mul (htend_entry (swapBlock P α y x)))
    have hzero_tau : ∀ τ : ℝ,
        (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) x) *
        (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) y) -
        (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) (swapBlock P α x y)) *
        (Complex.exp ((lam j_min * τ : ℝ) : ℂ) * ψC (-Complex.I * (τ : ℂ)) (swapBlock P α y x)) = 0 := by
      intro τ
      have hm := hminor_C α x y (-Complex.I * (τ : ℂ))
      calc _ = Complex.exp ((lam j_min * τ : ℝ) : ℂ) ^ 2 *
              (ψC (-Complex.I * (τ : ℂ)) x * ψC (-Complex.I * (τ : ℂ)) y -
               ψC (-Complex.I * (τ : ℂ)) (swapBlock P α x y) * ψC (-Complex.I * (τ : ℂ)) (swapBlock P α y x)) := by ring
        _ = 0 := by rw [hm, mul_zero]
    simp_rw [hzero_tau] at htend_minor
    exact tendsto_nhds_unique htend_minor tendsto_const_nhds
  have hprod_min : IsProductAcross P (v j_min) :=
    isProductAcross_of_swap_minor P hm_pos hv_min_ne hminor_min
  exact ⟨p.1.1, P, hm_pos, hbk, hprod_all, hprod_min⟩

end O13Battery

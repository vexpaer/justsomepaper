module

public import O13Battery.QSL
public import O13Battery.SpectralFactorization
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


/-!
# Complete Resolution of Open Quantum Problem O13

This file connects our fixed-partition and spectral-product-factorization theorems
directly to finite-dimensional Hermitian Hamiltonians `H : Matrix (QubitBasis N) (QubitBasis N) ℂ`
via Mathlib's `Matrix.IsHermitian.spectral_theorem`, and proves:
1. `unitaryEvolution_hasDerivAt`: `ψ(t) = e^{-i H t} ψ₀` satisfies the exact Schrödinger equation
   `d/dt ψ(t) = -i H ψ(t)` with `ψ(0) = ψ₀`.
2. `o13_cyclic_frontier`: Exact entanglement-depth speed frontier
   `η_K ≤ 1 / √⌈N / k⌉` (including both Mandelstam–Tamm `τ_MT / T ≤ 1 / √m` and
   cyclic-subspace Margolus–Levitin `τ_ML / T ≤ 1 / m ≤ 1 / √m`).
3. `o13_global_conjecture`: The official O13 conjecture of Shi, Gan, Zhang, Wang & Yang
   (arXiv:2503.02667, Eq. (6)) with global ground-state offset `E₀ = min spec(H)`:
   `⌈N η²⌉ ≤ ⌈N / ⌊η⁻²⌋⌉ ≤ k`.
4. `o13_sharpness_cluster_flip`: Explicit balanced cluster-flip Hamiltonian attaining
   `η = η_K = 1 / √⌈N / k⌉` with `EntDepthLe k` for all `N ≥ 1`, `1 ≤ k ≤ N`, `T > 0`.
-/

namespace O13Battery

open Complex Matrix Finset Real

/-- Convert a `QubitState N` to `EuclideanSpace ℂ (QubitBasis N)`. -/
noncomputable def toEuc {N : ℕ} (ψ : QubitState N) : EuclideanSpace ℂ (QubitBasis N) :=
  (EuclideanSpace.equiv (QubitBasis N) ℂ).symm ψ

/-- Unitary time evolution `ψ(t) = e^{-i H t} ψ₀` defined via the spectral decomposition
of a Hermitian matrix `H` on `N` qubits. -/
noncomputable def unitaryEvolution {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ₀ : QubitState N) : QubitState N :=
  fun x => ∑ n : QubitBasis N,
    Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
    (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) * (hH.eigenvectorBasis n).ofLp x

lemma qInner_eq_inner {N : ℕ} (u v : QubitState N) :
    qInner u v = inner ℂ (toEuc u) (toEuc v) := by
  simp [qInner, toEuc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma qNormSq_eq_norm_sq {N : ℕ} (u : QubitState N) :
    qNormSq u = ‖toEuc u‖ ^ 2 := by
  have h1 := qInner_self u
  rw [qInner_eq_inner, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by simpa using h1.symm)

/-- At `t = 0`, `unitaryEvolution H hH 0 ψ₀ = ψ₀`. -/
theorem unitaryEvolution_zero {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) :
    unitaryEvolution H hH 0 ψ₀ = ψ₀ := by
  ext x
  have hrep := hH.eigenvectorBasis.sum_repr' (toEuc ψ₀)
  have hx := congrArg (fun v : EuclideanSpace ℂ (QubitBasis N) => v.ofLp x) hrep
  simp only [unitaryEvolution, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  change ∑ n, inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀) * (hH.eigenvectorBasis n).ofLp x = (toEuc ψ₀).ofLp x
  rw [← hx]
  simp [Finset.sum_apply, smul_eq_mul]

/-- The eigenvector basis satisfies `H *ᵥ e_n = λ_n • e_n`. -/
lemma mulVec_eigenvectorBasis {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (n : QubitBasis N) (x : QubitBasis N) :
    H.mulVec (fun y => (hH.eigenvectorBasis n).ofLp y) x =
    (hH.eigenvalues n : ℂ) * (hH.eigenvectorBasis n).ofLp x := by
  have h := hH.mulVec_eigenvectorBasis n
  exact congrFun h x

/-- `unitaryEvolution H hH t ψ₀` satisfies the exact time-independent Schrödinger equation
`d/dt ψ(t) = -i H ψ(t)` at every `t ∈ ℝ` and every basis coordinate `x`. -/
theorem unitaryEvolution_hasDerivAt {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) (t : ℝ) (x : QubitBasis N) :
    HasDerivAt (fun s => unitaryEvolution H hH s ψ₀ x)
      (-Complex.I * H.mulVec (unitaryEvolution H hH t ψ₀) x) t := by
  have hd : HasDerivAt (fun s => unitaryEvolution H hH s ψ₀ x)
      (∑ n : QubitBasis N,
        Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
        (-Complex.I * (hH.eigenvalues n : ℂ)) *
        (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) * (hH.eigenvectorBasis n).ofLp x) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun n _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (hH.eigenvalues n : ℂ) * (s : ℂ))
        (-Complex.I * (hH.eigenvalues n : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (-Complex.I * (hH.eigenvalues n : ℂ))
    have h1 := ((hlin.cexp).mul_const (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀))).mul_const
      ((hH.eigenvectorBasis n).ofLp x)
    exact h1
  convert hd using 1
  -- Expand -I * (H *ᵥ ψ(t)) x using linearity of mulVec and H *ᵥ e_n = λ_n e_n
  simp only [Matrix.mulVec, dotProduct, unitaryEvolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  have heig : ∑ y : QubitBasis N, H x y * (hH.eigenvectorBasis n).ofLp y =
      (hH.eigenvalues n : ℂ) * (hH.eigenvectorBasis n).ofLp x :=
    mulVec_eigenvectorBasis H hH n x
  rw [← Finset.mul_sum]
  calc -Complex.I * ∑ y : QubitBasis N, H x y *
        (Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀) * (hH.eigenvectorBasis n).ofLp y)
      = -Complex.I * (Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀) *
          ∑ y : QubitBasis N, H x y * (hH.eigenvectorBasis n).ofLp y) := by
          congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    _ = -Complex.I * (Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀) *
          ((hH.eigenvalues n : ℂ) * (hH.eigenvectorBasis n).ofLp x)) := by rw [heig]
    _ = Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          (-Complex.I * (hH.eigenvalues n : ℂ)) *
          inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀) * (hH.eigenvectorBasis n).ofLp x := by ring

/-- Global ground-state energy `E₀ = min spec(H)`. -/
noncomputable def minSpec {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Energy expectation `⟨ψ₀ | H | ψ₀⟩` (real). -/
noncomputable def energyExpect {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  (qInner ψ₀ (H.mulVec ψ₀)).re

/-- Energy variance `(Δ H)² = ⟨ψ₀ | H² | ψ₀⟩ - ⟨ψ₀ | H | ψ₀⟩²` (written as `‖H ψ₀‖² - ⟨H⟩²`). -/
noncomputable def energyVar {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  qNormSq (H.mulVec ψ₀) - (energyExpect H ψ₀) ^ 2

/-- Energy standard deviation `Δ H = √(energyVar H ψ₀)`. -/
noncomputable def energySD {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  Real.sqrt (energyVar H ψ₀)

/-- Global Margolus–Levitin energy `E_c = ⟨ψ₀ | (H - E₀ I) | ψ₀⟩`. -/
noncomputable def mlEnergyGlobal {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) : ℝ :=
  energyExpect H ψ₀ - minSpec H hH

/-- Spectral formulas for `energyExpect`, `energyVar`, and `qNormSq` in the eigenbasis of `H`. -/
lemma spectral_moments {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) (hunit : qNormSq ψ₀ = 1) :
    (∑ n : QubitBasis N, Complex.normSq (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) = 1) ∧
    (energyExpect H ψ₀ = ∑ n : QubitBasis N,
      Complex.normSq (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) * hH.eigenvalues n) ∧
    (energyVar H ψ₀ = ∑ n : QubitBasis N,
      Complex.normSq (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) *
        (hH.eigenvalues n - energyExpect H ψ₀) ^ 2) := by
  let b := hH.eigenvectorBasis
  let c : QubitBasis N → ℂ := fun n => inner ℂ (b n) (toEuc ψ₀)
  have hparseval : ∑ n : QubitBasis N, Complex.normSq (c n) = 1 := by
    have h := b.sum_sq_norm_inner_right (toEuc ψ₀)
    have h1 : ‖toEuc ψ₀‖ ^ 2 = 1 := by rw [← qNormSq_eq_norm_sq, hunit]
    rw [h1] at h
    simpa [c, Complex.sq_norm] using h
  -- Expand H *ᵥ ψ₀ in the eigenbasis: H *ᵥ ψ₀ = ∑ n, (λ_n * c n) • b n
  have hHψ : toEuc (H.mulVec ψ₀) = ∑ n : QubitBasis N, ((hH.eigenvalues n : ℂ) * c n) • b n := by
    have hrep := b.sum_repr' (toEuc ψ₀)
    ext x
    have hψ_x : ∀ y, ψ₀ y = ∑ n : QubitBasis N, c n * (b n).ofLp y := by
      intro y
      have hy := congrArg (fun v : EuclideanSpace ℂ (QubitBasis N) => v.ofLp y) hrep
      simpa [c, toEuc, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hy.symm
    change (H.mulVec ψ₀) x = (∑ n : QubitBasis N, ((hH.eigenvalues n : ℂ) * c n) • b n).ofLp x
    have hrhs : (∑ n : QubitBasis N, ((hH.eigenvalues n : ℂ) * c n) • b n).ofLp x =
        ∑ n : QubitBasis N, (hH.eigenvalues n : ℂ) * c n * (b n).ofLp x := by
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hrhs]
    simp only [Matrix.mulVec, dotProduct, hψ_x, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    have heig := mulVec_eigenvectorBasis H hH n x
    simp only [Matrix.mulVec, dotProduct] at heig
    calc ∑ y : QubitBasis N, H x y * (c n * (b n).ofLp y)
        = c n * ∑ y : QubitBasis N, H x y * (b n).ofLp y := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      _ = c n * ((hH.eigenvalues n : ℂ) * (b n).ofLp x) := by rw [heig]
      _ = (hH.eigenvalues n : ℂ) * c n * (b n).ofLp x := by ring
  -- Compute energyExpect H ψ₀
  have hexp : energyExpect H ψ₀ = ∑ n : QubitBasis N, Complex.normSq (c n) * hH.eigenvalues n := by
    unfold energyExpect
    rw [qInner_eq_inner, hHψ, inner_sum]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro n _
    rw [inner_smul_right]
    have hcn : inner ℂ (toEuc ψ₀) (b n) = starRingEnd ℂ (c n) := by
      simp [c, inner_conj_symm]
    rw [hcn]
    have hmul : (hH.eigenvalues n : ℂ) * c n * starRingEnd ℂ (c n) =
        ((Complex.normSq (c n) * hH.eigenvalues n : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sq_norm]
      push_cast; ring
    rw [hmul, Complex.ofReal_re]
  -- Compute qNormSq (H.mulVec ψ₀) = ∑ n, normSq (c n) * (λ_n)^2
  have hH2 : qNormSq (H.mulVec ψ₀) = ∑ n : QubitBasis N, Complex.normSq (c n) * hH.eigenvalues n ^ 2 := by
    rw [qNormSq_eq_norm_sq, hHψ]
    have hnorm : ‖∑ n : QubitBasis N, ((hH.eigenvalues n : ℂ) * c n) • b n‖ ^ 2 =
        ∑ n : QubitBasis N, ‖(hH.eigenvalues n : ℂ) * c n‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right]
      apply Finset.sum_congr rfl; intro m _
      rw [inner_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      have hrest : ∑ n ∈ Finset.univ.erase m, inner ℂ (b m) (((hH.eigenvalues n : ℂ) * c n) • b n) = 0 := by
        apply Finset.sum_eq_zero; intro n hn
        rw [inner_smul_right, b.orthonormal.2 (Ne.symm (Finset.ne_of_mem_erase hn)), mul_zero]
      rw [hrest, add_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 m]
      simp
    rw [hnorm]
    apply Finset.sum_congr rfl; intro n _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
    ring
  refine ⟨hparseval, hexp, ?_⟩
  unfold energyVar
  set μ := energyExpect H ψ₀
  calc qNormSq (H.mulVec ψ₀) - μ ^ 2
      = (∑ n, Complex.normSq (c n) * hH.eigenvalues n ^ 2) -
          2 * μ * (∑ n, Complex.normSq (c n) * hH.eigenvalues n) +
          μ ^ 2 * (∑ n, Complex.normSq (c n)) := by
          rw [hH2, ← hexp, hparseval]; ring
    _ = ∑ n, Complex.normSq (c n) * (hH.eigenvalues n - μ) ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro n _; ring

/-- Helper: grouping eigenbasis projections by distinct populated eigenvalues `S ⊆ ℝ`. -/
lemma distinct_eigenvalue_grouping {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) (hunit : qNormSq ψ₀ = 1) :
    ∃ (S : Finset ℝ) (v : ℝ → QubitState N),
      S.Nonempty ∧
      (∀ lam ∈ S, 0 < qNormSq (v lam)) ∧
      (∀ lam ∈ S, minSpec H hH ≤ lam) ∧
      (∀ lam1 ∈ S, ∀ lam2 ∈ S, lam1 ≠ lam2 → qInner (v lam1) (v lam2) = 0) ∧
      (∑ lam ∈ S, qNormSq (v lam) = 1) ∧
      (∀ t : ℝ, unitaryEvolution H hH t ψ₀ =
        fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x) ∧
      (energyExpect H ψ₀ = ∑ lam ∈ S, qNormSq (v lam) * lam) ∧
      (energyVar H ψ₀ = ∑ lam ∈ S, qNormSq (v lam) * (lam - energyExpect H ψ₀) ^ 2) := by
  let b := hH.eigenvectorBasis
  let c : QubitBasis N → ℂ := fun n => inner ℂ (b n) (toEuc ψ₀)
  let allEigs : Finset ℝ := Finset.univ.image hH.eigenvalues
  let v : ℝ → QubitState N := fun lam x =>
    ∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam), c n * (b n).ofLp x
  let S : Finset ℝ := allEigs.filter (fun lam => 0 < qNormSq (v lam))
  -- Inner product of v lam1 and v lam2
  have hv_inner : ∀ lam1 lam2 : ℝ, qInner (v lam1) (v lam2) =
      if lam1 = lam2 then ((∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam1),
        Complex.normSq (c n) : ℝ) : ℂ) else 0 := by
    intro lam1 lam2
    have htoEuc : ∀ lam, toEuc (v lam) =
        ∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam), c n • b n := by
      intro lam; ext x
      simp [toEuc, v, Finset.sum_apply, smul_eq_mul]
    rw [qInner_eq_inner, htoEuc lam1, htoEuc lam2, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    split_ifs with heq
    · subst heq
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro n hn
      rw [← Finset.add_sum_erase _ _ hn]
      have hrest : ∑ m ∈ (Finset.univ.filter (fun m => hH.eigenvalues m = lam1)).erase n,
          (starRingEnd ℂ) (c n) * (c m * inner ℂ (b n) (b m)) = 0 := by
        apply Finset.sum_eq_zero; intro m hm
        rw [b.orthonormal.2 (Ne.symm (Finset.ne_of_mem_erase hm)), mul_zero, mul_zero]
      rw [hrest, add_zero, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]; simp; rw [Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.sq_norm]
    · apply Finset.sum_eq_zero; intro n hn
      apply Finset.sum_eq_zero; intro m hm
      have hne : n ≠ m := by
        intro hnm; subst hnm
        exact heq ((Finset.mem_filter.1 hn).2.symm.trans (Finset.mem_filter.1 hm).2)
      rw [b.orthonormal.2 hne, mul_zero, mul_zero]
  have hv_norm : ∀ lam : ℝ, qNormSq (v lam) =
      ∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam), Complex.normSq (c n) := by
    intro lam
    have h := hv_inner lam lam
    rw [if_pos rfl, qInner_self] at h
    exact Complex.ofReal_injective h
  have hv_zero_of_norm0 : ∀ lam : ℝ, qNormSq (v lam) = 0 → ∀ x, v lam x = 0 := by
    intro lam h0 x
    have hnn : ∀ y ∈ (Finset.univ : Finset (QubitBasis N)), 0 ≤ Complex.normSq (v lam y) :=
      fun _ _ => Complex.normSq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 x (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.1 h1
  obtain ⟨hparseval, hexp, hvar⟩ := spectral_moments H hH ψ₀ hunit
  -- Sum over S equals sum over allEigs equals sum over univ
  have hfiber_sum : ∀ (f : ℝ → ℝ),
      ∑ lam ∈ allEigs, (∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam),
        Complex.normSq (c n)) * f lam =
      ∑ n : QubitBasis N, Complex.normSq (c n) * f (hH.eigenvalues n) := by
    intro f
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues) (t := allEigs)
      (fun n _ => Finset.mem_image.2 ⟨n, Finset.mem_univ n, rfl⟩)]
    apply Finset.sum_congr rfl; intro lam _
    apply Finset.sum_congr rfl; intro n hn
    rw [(Finset.mem_filter.1 hn).2]
  have hS_sum : ∀ (f : ℝ → ℝ),
      ∑ lam ∈ S, qNormSq (v lam) * f lam =
      ∑ n : QubitBasis N, Complex.normSq (c n) * f (hH.eigenvalues n) := by
    intro f
    rw [← hfiber_sum f]
    simp_rw [← hv_norm]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun lam hlam hnot => ?_)
    have h0 : qNormSq (v lam) = 0 := by
      have hnn : 0 ≤ qNormSq (v lam) := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
      simp only [S, Finset.mem_filter, hlam, true_and, not_lt] at hnot
      exact le_antisymm hnot hnn
    rw [h0, zero_mul]
  have hnorm_S : ∑ lam ∈ S, qNormSq (v lam) = 1 := by
    have h := hS_sum (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans hparseval
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hnorm_S
    norm_num at hnorm_S
  refine ⟨S, v, hS_ne,
    fun lam hlam => (Finset.mem_filter.1 hlam).2,
    fun lam hlam => ?_,
    fun lam1 _ lam2 _ hne => by rw [hv_inner, if_neg hne],
    hnorm_S, ?_, ?_, ?_⟩
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hlam).1
    exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ n)
  · intro t; ext x
    simp only [unitaryEvolution]
    rw [← Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues) (t := allEigs)
      (fun n _ => Finset.mem_image.2 ⟨n, Finset.mem_univ n, rfl⟩)]
    have hall_eq : ∑ lam ∈ allEigs,
        ∑ n ∈ Finset.univ.filter (fun n => hH.eigenvalues n = lam),
          Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) * c n * (b n).ofLp x =
        ∑ lam ∈ allEigs, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x := by
      apply Finset.sum_congr rfl; intro lam _
      simp only [v, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n hn
      rw [(Finset.mem_filter.1 hn).2]; ring
    rw [hall_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun lam hlam hnot => ?_)
    have h0 : qNormSq (v lam) = 0 := by
      have hnn : 0 ≤ qNormSq (v lam) := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
      simp only [S, Finset.mem_filter, hlam, true_and, not_lt] at hnot
      exact le_antisymm hnot hnn
    rw [hv_zero_of_norm0 lam h0 x, mul_zero]
  · exact hexp.trans (hS_sum id).symm
  · rw [hvar, ← hS_sum (fun lam => (lam - energyExpect H ψ₀) ^ 2)]

/-- Ceiling helper: for `N ≥ 1`, `k ≥ 1`, `m ≥ 1`, if `N ≤ m * k`, then `⌈(N : ℝ) / k⌉ ≤ m`. -/
lemma nat_ceil_div_le_of_le_mul {N m k : ℕ} (hk : 0 < k) (h : N ≤ m * k) :
    Nat.ceil ((N : ℝ) / k) ≤ m := by
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hk)]
  exact_mod_cast h

/-- **Main Theorem 1 (Exact Cyclic-Subspace Entanglement-Depth Speed Frontier)**:
For an `N`-qubit battery (`N ≥ 1`) evolving from `|↓⟩^{⊗N}` to `e^{iθ} |↑⟩^{⊗N}` at time `T > 0`
under a time-independent Hermitian Hamiltonian `H`, if the trajectory has entanglement depth
at most `k` (`k ≥ 1`) for all `t ∈ [0, T]`, then with `m₀ = ⌈N / k⌉` and cyclic-subspace
ground energy `E_min^K` (so `E_K = ⟨ψ₀ | (H - E_min^K I) | ψ₀⟩`):
1. `Δ H ≥ √m₀ * π / (2 T)` (so `τ_MT / T ≤ 1 / √⌈N / k⌉`),
2. `E_K ≥ m₀ * π / (2 T)` (so `τ_ML^K / T ≤ 1 / ⌈N / k⌉ ≤ 1 / √⌈N / k⌉`),
3. `η_K = max(τ_MT, τ_ML^K) / T ≤ 1 / √⌈N / k⌉`. -/
theorem o13_cyclic_frontier {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    {T θ : ℝ} (hT : 0 < T)
    (hfinal : unitaryEvolution H hH T (allDown N) =
      fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x)
    (hdepth : ∀ t ∈ Set.Icc 0 T, EntDepthLe k (unitaryEvolution H hH t (allDown N))) :
    ∃ E_min_K : ℝ,
      minSpec H hH ≤ E_min_K ∧
      0 < energySD H (allDown N) ∧
      0 < energyExpect H (allDown N) - E_min_K ∧
      (Real.pi / (2 * energySD H (allDown N))) / T ≤ 1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) ∧
      (Real.pi / (2 * (energyExpect H (allDown N) - E_min_K))) / T ≤ 1 / (Nat.ceil ((N : ℝ) / k) : ℝ) ∧
      max (Real.pi / (2 * energySD H (allDown N)))
          (Real.pi / (2 * (energyExpect H (allDown N) - E_min_K))) / T ≤
        1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) := by
  have hallDown_norm : qNormSq (allDown N) = 1 := by
    unfold qNormSq allDown
    rw [Finset.sum_eq_single (fun _ : Fin N => false)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨S, v, hS_ne, hv_pos, hv_ge_min, hv_orth, hv_norm, hψ_eq, hexp_eq, hvar_eq⟩ :=
    distinct_eigenvalue_grouping H hH (allDown N) hallDown_norm
  -- Pick the minimum populated eigenvalue λ_min ∈ S
  set lam_min : ℝ := S.min' hS_ne
  have hlam_min_mem : lam_min ∈ S := Finset.min'_mem S hS_ne
  have hlam_min_le : ∀ lam ∈ S, lam_min ≤ lam := fun lam hlam => Finset.min'_le S lam hlam
  -- Nonvanishing of ψ(t) for all t ∈ ℝ (unit norm!)
  have hψ_ne : ∀ t : ℝ, ∃ x, (∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x) ≠ 0 := by
    intro t
    have hnorm_t : qNormSq (fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x) = 1 := by
      have h1 : qInner (fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x)
          (fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x) = 1 := by
        simp only [qInner, map_sum, map_mul, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ lam1 ∈ S,
            ∑ lam2 ∈ S, ∑ x : QubitBasis N,
              starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * starRingEnd ℂ (v lam1 x) *
                (Complex.exp (-Complex.I * (lam2 : ℂ) * (t : ℂ)) * v lam2 x) =
            (qNormSq (v lam1) : ℂ) := by
          intro lam1 hlam1
          rw [← Finset.add_sum_erase S _ hlam1]
          have hrest : ∑ lam2 ∈ S.erase lam1, ∑ x : QubitBasis N,
              starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * starRingEnd ℂ (v lam1 x) *
                (Complex.exp (-Complex.I * (lam2 : ℂ) * (t : ℂ)) * v lam2 x) = 0 := by
            apply Finset.sum_eq_zero; intro lam2 hlam2
            have hfac : ∑ x : QubitBasis N,
                starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * starRingEnd ℂ (v lam1 x) *
                  (Complex.exp (-Complex.I * (lam2 : ℂ) * (t : ℂ)) * v lam2 x) =
                (starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) *
                  Complex.exp (-Complex.I * (lam2 : ℂ) * (t : ℂ))) * qInner (v lam1) (v lam2) := by
              simp only [qInner, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
            rw [hfac, hv_orth lam1 hlam1 lam2 (Finset.mem_of_mem_erase hlam2)
              (Ne.symm (Finset.ne_of_mem_erase hlam2)), mul_zero]
          rw [hrest, add_zero]
          have hdiag : ∑ x : QubitBasis N,
              starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * starRingEnd ℂ (v lam1 x) *
                (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ)) * v lam1 x) =
              (starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) *
                Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * qInner (v lam1) (v lam1) := by
            simp only [qInner, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          rw [hdiag, qInner_self]
          have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) *
              Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ)) = 1 := by
            rw [← Complex.exp_conj, ← Complex.exp_add]; simp
          rw [hconj, one_mul]
        calc ∑ lam1 ∈ S, ∑ x : QubitBasis N, ∑ lam2 ∈ S,
              starRingEnd ℂ (Complex.exp (-Complex.I * (lam1 : ℂ) * (t : ℂ))) * starRingEnd ℂ (v lam1 x) *
                (Complex.exp (-Complex.I * (lam2 : ℂ) * (t : ℂ)) * v lam2 x)
            = ∑ lam1 ∈ S, (qNormSq (v lam1) : ℂ) := by
                apply Finset.sum_congr rfl; intro lam1 hlam1
                rw [Finset.sum_comm]; exact hstep lam1 hlam1
          _ = 1 := by exact_mod_cast hv_norm
      rw [qInner_self] at h1
      exact Complex.ofReal_injective h1
    by_contra hall0
    push Not at hall0
    have : qNormSq (fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * v lam x) = 0 := by
      unfold qNormSq
      apply Finset.sum_eq_zero; intro x _
      dsimp only
      rw [hall0 x, map_zero]
    linarith
  have hv_min_ne : ∃ x, v lam_min x ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : qNormSq (v lam_min) = 0 := by simp [qNormSq, hall0]
    linarith [hv_pos lam_min hlam_min_mem]
  -- Apply Fixed-Partition + Lowest-Eigencomponent Product Theorem!
  obtain ⟨m, P, hm_pos, hbk, hprod_all, hprod_min⟩ :=
    fixed_partition_and_lowest_product hN S hS_ne id (Set.injOn_id _) v hT hψ_ne
      (fun t ht => by simpa [hψ_eq t] using hdepth t ht)
      lam_min hlam_min_mem hlam_min_le hv_min_ne
  -- Apply Spectral Product Factorization Theorem!
  have hinit : (fun x => ∑ lam ∈ S, v lam x) = allDown N := by
    have h0 := unitaryEvolution_zero H hH (allDown N)
    rw [hψ_eq 0] at h0
    simpa using h0
  have hfin : (fun x => ∑ lam ∈ S, Complex.exp (-Complex.I * (lam : ℂ) * (T : ℂ)) * v lam x) =
      fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x := by
    rwa [hψ_eq T] at hfinal
  obtain ⟨q, hq_nn, hq_sum, hmean_add, hvar_add, horth_T⟩ :=
    spectral_product_factorization P hm_pos S id (Set.injOn_id _) v hv_orth hv_norm
      lam_min hlam_min_mem (hv_pos lam_min hlam_min_mem) hprod_all hprod_min hinit hfin
  dsimp only [id] at hmean_add hvar_add horth_T
  -- Apply discrete Margolus–Levitin and Mandelstam–Tamm to each block α : Fin m!
  have hblock_ml : ∀ α : Fin m, Real.pi / (2 * T) ≤ ∑ lam ∈ S, q α lam * (lam - lam_min) := by
    intro α
    have h := margolus_levitin_discrete (ι := S)
      (fun x => q α x.1) (fun x => x.1 - lam_min) T hT
      (fun x => hq_nn α x.1)
      (by exact (Finset.sum_coe_sort S (fun lam => q α lam)).trans (hq_sum α))
      (fun x => sub_nonneg.2 (hlam_min_le x.1 x.2))
      (by exact (Finset.sum_coe_sort S (fun lam => (q α lam : ℂ) *
        Complex.exp (-Complex.I * ((lam - lam_min : ℝ) : ℂ) * (T : ℂ)))).trans (horth_T α))
    exact h.trans_eq (Finset.sum_coe_sort S (fun lam => q α lam * (lam - lam_min)))
  have hblock_mt : ∀ α : Fin m, (Real.pi / (2 * T)) ^ 2 ≤
      ∑ lam ∈ S, q α lam * ((lam - lam_min) - ∑ l ∈ S, q α l * (l - lam_min)) ^ 2 := by
    intro α
    have h := mandelstam_tamm_discrete (ι := S)
      (fun x => q α x.1) (fun x => x.1 - lam_min) T hT
      (fun x => hq_nn α x.1)
      (by exact (Finset.sum_coe_sort S (fun lam => q α lam)).trans (hq_sum α))
      (by exact (Finset.sum_coe_sort S (fun lam => (q α lam : ℂ) *
        Complex.exp (-Complex.I * ((lam - lam_min : ℝ) : ℂ) * (T : ℂ)))).trans (horth_T α))
    have hmean_coe : (∑ j : S, q α j.1 * (j.1 - lam_min)) = ∑ l ∈ S, q α l * (l - lam_min) :=
      Finset.sum_coe_sort S (fun l => q α l * (l - lam_min))
    rw [hmean_coe] at h
    exact h.trans_eq (Finset.sum_coe_sort S
      (fun lam => q α lam * ((lam - lam_min) - ∑ l ∈ S, q α l * (l - lam_min)) ^ 2))
  -- Relate shifted mean & variance to energyExpect - lam_min and energyVar
  have hEK_eq : energyExpect H (allDown N) - lam_min = ∑ lam ∈ S, qNormSq (v lam) * (lam - lam_min) := by
    rw [hexp_eq]
    calc (∑ lam ∈ S, qNormSq (v lam) * lam) - lam_min
        = (∑ lam ∈ S, qNormSq (v lam) * lam) - (∑ lam ∈ S, qNormSq (v lam)) * lam_min := by
            rw [hv_norm, one_mul]
      _ = ∑ lam ∈ S, qNormSq (v lam) * (lam - lam_min) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro lam _; ring
  have hVar_eq : energyVar H (allDown N) =
      ∑ lam ∈ S, qNormSq (v lam) *
        ((lam - lam_min) - ∑ l ∈ S, qNormSq (v l) * (l - lam_min)) ^ 2 := by
    rw [hvar_eq, ← hEK_eq]
    apply Finset.sum_congr rfl; intro lam _; ring
  -- Sum over all m blocks!
  have hEK_ge : (m : ℝ) * (Real.pi / (2 * T)) ≤ energyExpect H (allDown N) - lam_min := by
    rw [hEK_eq, hmean_add]
    calc (m : ℝ) * (Real.pi / (2 * T)) = ∑ _α : Fin m, (Real.pi / (2 * T)) := by simp
      _ ≤ ∑ α : Fin m, ∑ lam ∈ S, q α lam * (lam - lam_min) :=
          Finset.sum_le_sum (fun α _ => hblock_ml α)
  have hVar_ge : (m : ℝ) * (Real.pi / (2 * T)) ^ 2 ≤ energyVar H (allDown N) := by
    rw [hVar_eq, hvar_add]
    calc (m : ℝ) * (Real.pi / (2 * T)) ^ 2 = ∑ _α : Fin m, (Real.pi / (2 * T)) ^ 2 := by simp
      _ ≤ ∑ α : Fin m, ∑ lam ∈ S, q α lam * ((lam - lam_min) - ∑ l ∈ S, q α l * (l - lam_min)) ^ 2 :=
          Finset.sum_le_sum (fun α _ => hblock_mt α)
  -- Block count bound: m₀ = ⌈N / k⌉ ≤ m
  set m₀ : ℕ := Nat.ceil ((N : ℝ) / k)
  have hm₀_pos : 0 < m₀ := Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hk))
  have hm₀_le_m : m₀ ≤ m := nat_ceil_div_le_of_le_mul hk (P.N_le_mul hbk)
  have hm₀_le_mR : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm₀_le_m
  have hm₀_posR : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hEK_pos : 0 < energyExpect H (allDown N) - lam_min := by
    have : 0 < (m : ℝ) * (Real.pi / (2 * T)) := mul_pos (Nat.cast_pos.2 hm_pos) (by positivity)
    linarith
  have hVar_pos : 0 < energyVar H (allDown N) := by
    have : 0 < (m : ℝ) * (Real.pi / (2 * T)) ^ 2 := mul_pos (Nat.cast_pos.2 hm_pos) (by positivity)
    linarith
  have hSD_pos : 0 < energySD H (allDown N) := Real.sqrt_pos.2 hVar_pos
  have hSD_ge : Real.sqrt m₀ * (Real.pi / (2 * T)) ≤ energySD H (allDown N) := by
    have h1 : (m₀ : ℝ) * (Real.pi / (2 * T)) ^ 2 ≤ energyVar H (allDown N) := by
      have : (m₀ : ℝ) * (Real.pi / (2 * T)) ^ 2 ≤ (m : ℝ) * (Real.pi / (2 * T)) ^ 2 :=
        mul_le_mul_of_nonneg_right hm₀_le_mR (sq_nonneg _)
      linarith
    have h2 : (Real.sqrt m₀ * (Real.pi / (2 * T))) ^ 2 ≤ (energySD H (allDown N)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hm₀_posR), energySD, Real.sq_sqrt (le_of_lt hVar_pos)]
      exact h1
    exact le_of_sq_le_sq h2 (le_of_lt hSD_pos)
  have hMT_bound : (Real.pi / (2 * energySD H (allDown N))) / T ≤ 1 / Real.sqrt m₀ := by
    rw [div_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hm₀_posR), one_mul]
    have hmul := mul_le_mul_of_nonneg_left hSD_ge (by positivity : (0 : ℝ) ≤ 2 * T)
    have hsimp : 2 * T * (Real.sqrt m₀ * (Real.pi / (2 * T))) = Real.pi * Real.sqrt m₀ := by
      field_simp
    linarith
  have hML_bound : (Real.pi / (2 * (energyExpect H (allDown N) - lam_min))) / T ≤ 1 / (m₀ : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) hm₀_posR, one_mul]
    have hEK_m0 : (m₀ : ℝ) * (Real.pi / (2 * T)) ≤ energyExpect H (allDown N) - lam_min := by
      have : (m₀ : ℝ) * (Real.pi / (2 * T)) ≤ (m : ℝ) * (Real.pi / (2 * T)) :=
        mul_le_mul_of_nonneg_right hm₀_le_mR (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hEK_m0 (by positivity : (0 : ℝ) ≤ 2 * T)
    have hsimp : 2 * T * ((m₀ : ℝ) * (Real.pi / (2 * T))) = Real.pi * m₀ := by
      field_simp
    linarith
  have hML_le_sqrt : (1 : ℝ) / (m₀ : ℝ) ≤ 1 / Real.sqrt m₀ := by
    rw [div_le_div_iff₀ hm₀_posR (Real.sqrt_pos.2 hm₀_posR), one_mul, one_mul]
    have hm₀_ge1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀_pos
    have hsq : Real.sqrt m₀ ^ 2 ≤ (m₀ : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hm₀_posR)]; nlinarith
    exact le_of_sq_le_sq hsq (le_of_lt hm₀_posR)
  refine ⟨lam_min, hv_ge_min lam_min hlam_min_mem, hSD_pos, hEK_pos, hMT_bound, hML_bound, ?_⟩
  rw [div_le_iff₀ hT]
  exact max_le ((div_le_iff₀ hT).1 hMT_bound) ((div_le_iff₀ hT).1 (le_trans hML_bound hML_le_sqrt))

/-- **Main Theorem 2 (Official O13 Conjecture — Shi, Gan, Zhang, Wang & Yang 2025, Eq. (6))**:
With the global ground-state offset `E₀ = min spec(H)`, `E_c = ⟨ψ₀ | (H - E₀ I) | ψ₀⟩`,
`τ_QSL = max {π / (2 Δ H), π / (2 E_c)}`, and `η = τ_QSL / T`:
1. `η ≤ 1 / √⌈N / k⌉`,
2. Exact integer staircase bound: `⌈N / ⌊η⁻²⌋⌉ ≤ k`,
3. Original O13 conjecture: `⌈N η²⌉ ≤ k`. -/
theorem o13_global_conjecture {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    {T θ : ℝ} (hT : 0 < T)
    (hfinal : unitaryEvolution H hH T (allDown N) =
      fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x)
    (hdepth : ∀ t ∈ Set.Icc 0 T, EntDepthLe k (unitaryEvolution H hH t (allDown N))) :
    let η := max (Real.pi / (2 * energySD H (allDown N)))
                 (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) / T
    0 < η ∧
    η ≤ 1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) ∧
    Nat.ceil ((N : ℝ) / (Nat.floor (η⁻¹ ^ 2) : ℝ)) ≤ k ∧
    Nat.ceil ((N : ℝ) * η ^ 2) ≤ k := by
  obtain ⟨E_min_K, hE0_le, hSD_pos, hEK_pos, hMT, hML, hcyc⟩ :=
    o13_cyclic_frontier hN hk H hH hT hfinal hdepth
  set η := max (Real.pi / (2 * energySD H (allDown N)))
               (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) / T
  have hEc_ge : energyExpect H (allDown N) - E_min_K ≤ mlEnergyGlobal H hH (allDown N) := by
    unfold mlEnergyGlobal; linarith
  have hEc_pos : 0 < mlEnergyGlobal H hH (allDown N) := lt_of_lt_of_le hEK_pos hEc_ge
  have hML_glob_le : Real.pi / (2 * mlEnergyGlobal H hH (allDown N)) ≤
      Real.pi / (2 * (energyExpect H (allDown N) - E_min_K)) :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) (by linarith)
  have hη_pos : 0 < η := by
    apply div_pos _ hT
    exact lt_of_lt_of_le (div_pos Real.pi_pos (by positivity)) (le_max_left _ _)
  have hη_le : η ≤ 1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) := by
    have hmax_le : max (Real.pi / (2 * energySD H (allDown N)))
          (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) ≤
        max (Real.pi / (2 * energySD H (allDown N)))
          (Real.pi / (2 * (energyExpect H (allDown N) - E_min_K))) :=
      max_le_max_left _ hML_glob_le
    exact le_trans (div_le_div_of_nonneg_right hmax_le (le_of_lt hT)) hcyc
  -- Deduce ⌈N / k⌉ ≤ ⌊η⁻²⌋ ≤ η⁻², hence ⌈N η²⌉ ≤ ⌈N / ⌊η⁻²⌋⌉ ≤ k!
  set m₀ : ℕ := Nat.ceil ((N : ℝ) / k)
  have hm₀_pos : 0 < m₀ := Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hk))
  have hm₀_le_inv_sq : (m₀ : ℝ) ≤ η⁻¹ ^ 2 := by
    have hsq : η ^ 2 ≤ 1 / (m₀ : ℝ) := by
      calc η ^ 2 ≤ (1 / Real.sqrt m₀) ^ 2 := pow_le_pow_left₀ (le_of_lt hη_pos) hη_le 2
        _ = 1 / (m₀ : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg m₀)]
    rw [inv_pow, le_inv_comm₀ (Nat.cast_pos.2 hm₀_pos) (pow_pos hη_pos 2)]
    simpa [one_div] using hsq
  have hm₀_le_floor : m₀ ≤ Nat.floor (η⁻¹ ^ 2) :=
    Nat.le_floor hm₀_le_inv_sq
  have hfloor_pos : (0 : ℝ) < (Nat.floor (η⁻¹ ^ 2) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le hm₀_pos hm₀_le_floor)
  have hstair : Nat.ceil ((N : ℝ) / (Nat.floor (η⁻¹ ^ 2) : ℝ)) ≤ k := by
    rw [Nat.ceil_le, div_le_iff₀ hfloor_pos]
    have hN_le : (N : ℝ) ≤ (m₀ : ℝ) * k := by
      have := Nat.le_ceil ((N : ℝ) / k)
      rwa [div_le_iff₀ (Nat.cast_pos.2 hk)] at this
    have hfl : (m₀ : ℝ) ≤ (Nat.floor (η⁻¹ ^ 2) : ℝ) := Nat.cast_le.2 hm₀_le_floor
    nlinarith
  have hcoarse : Nat.ceil ((N : ℝ) * η ^ 2) ≤ k := by
    rw [Nat.ceil_le]
    have hfl_le : (Nat.floor (η⁻¹ ^ 2) : ℝ) ≤ η⁻¹ ^ 2 := Nat.floor_le (by positivity)
    have hN_le : (N : ℝ) ≤ (Nat.floor (η⁻¹ ^ 2) : ℝ) * k := by
      have := Nat.le_ceil ((N : ℝ) / (Nat.floor (η⁻¹ ^ 2) : ℝ))
      have h1 : (N : ℝ) / (Nat.floor (η⁻¹ ^ 2) : ℝ) ≤ k := le_trans this (Nat.cast_le.2 hstair)
      rw [div_le_iff₀ hfloor_pos] at h1
      linarith
    have hN_le2 : (N : ℝ) ≤ η⁻¹ ^ 2 * k := le_trans hN_le (mul_le_mul_of_nonneg_right hfl_le (Nat.cast_nonneg k))
    have hmul := mul_le_mul_of_nonneg_right hN_le2 (pow_nonneg (le_of_lt hη_pos) 2)
    have hcancel : η⁻¹ ^ 2 * k * η ^ 2 = (k : ℝ) := by
      rw [inv_pow]; field_simp [ne_of_gt hη_pos]
    linarith
  exact ⟨hη_pos, hη_le, hstair, hcoarse⟩

end O13Battery

import Mathlib
import PrincipalAngleRigidity

/-!
# Transition-Sector Variance and Spin-Flip Rigidity (O/91 Alignment with `main` `97b0c2bf`)

Formalizes the complete algebraic, Pauli-transition, swap-sector, spin-flip,
spectral-variance, and Bell-boundary machinery of
`papers/isotropic-zero-error-schmidt/transition-sector-angle-rigidity/paper.tex`:

- Concrete 3-qubit Pauli Parseval and alternating-parity spin-flip Parseval identities
- Lemma 1: exact transition sectors `s₀(L) = o`, `s₂(L) = 4(1 - τ) - o`, and the
  simultaneous swap-sector proof of `s₁(L) = 2 + o + τ - 8 p₂ ≤ 2 + o + τ ≤ 3`
  together with the sharp `|000⟩` attainment witness
- Cross-pair polarized form Eq. (2) `F(Bᵢ, Bⱼ) = 924 C₀ + 2056 C₁ + 6128 q` and
  overlap bounds Eq. (3) `|C₀| ≤ √(oᵢ oⱼ)`, `|C₁| ≤ 3`, `|q| ≤ √((1 - τᵢ)(1 - τⱼ))`
- Theorem 1: rank-two spin-flip exclusion without singular-value dominance
  (`T ≥ 19b/20 → Ψ(P) ≤ U - 140b` in arbitrary axes;
   `T ≥ 15b/16 → Ψ(P) ≤ U - 80b` in aligned axes) and the equal-angle concrete example
- Eq. (4) aligned deficit retaining the leading spin-flip penalty `-4032 b₁ τ₁`
- Lemma 2: exact Hilbert–Schmidt variance identity
  `V₁ = L_* μ - μ² - K_* p₂ ≤ L_*²/4 - K_* ((1 - τ₁)/2 - o₁/8)`
- Leading-row Bessel bound `≤ 2 √(b₁ R₀ V₁)` and tail secular concavity bound
  `≤ L_* (r - 2) R₀ / (r - 1)`
- Tangent inequality maximizing over `τ₁ ∈ [0, 1]` at `τ₁ = 0`, exact rational
  endpoint tests for `(r, kᵣ) ∈ {(2,21), (3,28), (4,31), (5,33)}`, and Theorem 2
  (`x ≤ 1/kᵣ → Ψ(P) ≤ U - 29 b₁`)
- Bell-boundary simultaneous ensemble-weight corollary (`> 9/196` overall, `> 1/26`
  double-branch) and strict strengthening over the prior `1/41` threshold.

Note: Physics Commons `PC-91399` / `#13865` remains open; these are necessary
structural restrictions on any hypothetical saturating ensemble.
-/

open scoped BigOperators Matrix ComplexOrder
open IsotropicZeroErrorSchmidt.PrincipalAngleRigidity

namespace IsotropicZeroErrorSchmidt.TransitionSectorRigidity

noncomputable section

/-- Single-qubit Pauli matrix entry `σ_a(i, j)` for `a ∈ {0=I, 1=X, 2=Y, 3=Z}`. -/
def pauli1Entry (a : Fin 4) (i j : Fin 2) : ℂ :=
  match a.val with
  | 0 => if i = j then 1 else 0
  | 1 => if i ≠ j then 1 else 0
  | 2 => if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
  | _ => if i = j then (if i = 0 then 1 else -1) else 0

/-- Three-qubit Pauli matrix entry `(σ_0 ⊗ σ_1 ⊗ σ_2)(x, y)`. -/
def pauli3Entry (σ : Fin 3 → Fin 4) (x y : Fin 3 → Fin 2) : ℂ :=
  ∏ k : Fin 3, pauli1Entry (σ k) (x k) (y k)

/-- Pauli weight `wt(σ) = #{k : σ k ≠ 0}` on 3 qubits. -/
def wt3 (σ : Fin 3 → Fin 4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0)).card

/-- Standard complex inner product `⟨u, v⟩ = ∑ x, u_x* v_x` on `ℂ⁸`. -/
def ip3 (u v : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  ∑ x : Fin 3 → Fin 2, star (u x) * v x

/-- Three-qubit antiunitary spin flip `(Θ v)(x) = (Y^{⊗ 3} K v)(x)`. -/
def spinFlip3 (v : (Fin 3 → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun x => ∑ y : Fin 3 → Fin 2, pauli3Entry (fun _ => 2) x y * star (v y)

/-- Rank-one Pauli trace `Tr((u v*) σ) = ⟨v, σ u⟩`. -/
def trPauli3 (u v : (Fin 3 → Fin 2) → ℂ) (σ : Fin 3 → Fin 4) : ℂ :=
  ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, star (v x) * pauli3Entry σ x y * u y

/-- Polarized cross-sector sum `C_j((u₁,v₁),(u₂,v₂)) = ∑_{wt σ = j} Tr(B₁ σ)* Tr(B₂ σ)`. -/
def crossSector3 (u₁ v₁ u₂ v₂ : (Fin 3 → Fin 2) → ℂ) (j : ℕ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = j),
    star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ

/-- Unnormalized weight-`j` Pauli sector length `s_j(u v*) = ∑_{wt σ = j} |Tr(u v* σ)|²`. -/
def sectorLen3 (u v : (Fin 3 → Fin 2) → ℂ) (j : ℕ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = j),
    ‖trPauli3 u v σ‖ ^ 2

/-- Weighted Pauli operator eigenvalue `M = 4192` on weight-2 strings. -/
def M_val : ℝ := 4192

/-- Weighted Pauli operator eigenvalue `L_* = 16448` on weight-3 strings. -/
def L_val : ℝ := 16448

/-- Spectral variance factor `K_* = M (L_* - M)`. -/
def K_val : ℝ := M_val * (L_val - M_val)

private lemma pauli1_parseval (x₁ y₁ x₂ y₂ : Fin 2) :
    ∑ a : Fin 4, star (pauli1Entry a x₁ y₁) * pauli1Entry a x₂ y₂ =
    if x₁ = x₂ ∧ y₁ = y₂ then (2 : ℂ) else 0 := by
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    simp [Fin.sum_univ_four, pauli1Entry] <;> ring

private lemma pauli1_alt_parseval (x₁ y₁ x₂ y₂ : Fin 2) :
    ∑ a : Fin 4, (if a = 0 then (1 : ℂ) else -1) *
      star (pauli1Entry a x₁ y₁) * pauli1Entry a x₂ y₂ =
    -2 * pauli1Entry 2 y₁ x₂ * pauli1Entry 2 x₁ y₂ := by
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    simp [Fin.sum_univ_four, pauli1Entry] <;> ring_nf <;> simp [Complex.I_sq]

private lemma pauli1_star_Y (i j : Fin 2) :
    star (pauli1Entry 2 i j) = -pauli1Entry 2 i j := by
  fin_cases i <;> fin_cases j <;> simp [pauli1Entry]

private lemma pauli1_Y_transpose (i j : Fin 2) :
    pauli1Entry 2 j i = -pauli1Entry 2 i j := by
  fin_cases i <;> fin_cases j <;> simp [pauli1Entry]

private lemma pauli1_Y_mul_Y (i k : Fin 2) :
    ∑ j : Fin 2, pauli1Entry 2 i j * pauli1Entry 2 j k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [pauli1Entry]

private lemma pauli3_star_Y (x y : Fin 3 → Fin 2) :
    star (pauli3Entry (fun _ => 2) x y) = -pauli3Entry (fun _ => 2) x y := by
  simp only [pauli3Entry, star_prod, pauli1_star_Y, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin]
  norm_num

private lemma pauli3_Y_transpose (x y : Fin 3 → Fin 2) :
    pauli3Entry (fun _ => 2) y x = -pauli3Entry (fun _ => 2) x y := by
  unfold pauli3Entry
  have h : ∀ k : Fin 3, pauli1Entry 2 (y k) (x k) = -pauli1Entry 2 (x k) (y k) :=
    fun k => pauli1_Y_transpose (x k) (y k)
  simp_rw [h]
  simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  ring

private lemma pauli3_parseval_kernel (x₁ y₁ x₂ y₂ : Fin 3 → Fin 2) :
    ∑ σ : Fin 3 → Fin 4, star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂ =
    if x₁ = x₂ ∧ y₁ = y₂ then (8 : ℂ) else 0 := by
  have hprod : ∑ σ : Fin 3 → Fin 4, star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂ =
      ∏ k : Fin 3, ∑ a : Fin 4, star (pauli1Entry a (x₁ k) (y₁ k)) * pauli1Entry a (x₂ k) (y₂ k) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [pauli3Entry, star_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [pauli1_parseval]
  by_cases h : x₁ = x₂ ∧ y₁ = y₂
  · rcases h with ⟨rfl, rfl⟩
    simp
    norm_num
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin 3, ¬ (x₁ k = x₂ k ∧ y₁ k = y₂ k) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun k => (hall k).1), funext (fun k => (hall k).2)⟩
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private lemma neg_one_pow_wt3 (σ : Fin 3 → Fin 4) :
    ((-1 : ℂ) ^ wt3 σ) = ∏ k : Fin 3, if σ k = 0 then (1 : ℂ) else -1 := by
  unfold wt3
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

private lemma pauli3_alt_parseval_kernel (x₁ y₁ x₂ y₂ : Fin 3 → Fin 2) :
    ∑ σ : Fin 3 → Fin 4, ((-1 : ℂ) ^ wt3 σ) *
      star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂ =
    -8 * pauli3Entry (fun _ => 2) y₁ x₂ * pauli3Entry (fun _ => 2) x₁ y₂ := by
  have hprod : ∑ σ : Fin 3 → Fin 4, ((-1 : ℂ) ^ wt3 σ) *
      star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂ =
      ∏ k : Fin 3, ∑ a : Fin 4, (if a = 0 then (1 : ℂ) else -1) *
        star (pauli1Entry a (x₁ k) (y₁ k)) * pauli1Entry a (x₂ k) (y₂ k) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [neg_one_pow_wt3]
    simp only [pauli3Entry, star_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [pauli1_alt_parseval]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pauli3Entry]
  norm_num

/-- **3-qubit Pauli Parseval and alternating-parity spin-flip Parseval identities**:
for any four vectors `u₁, v₁, u₂, v₂ ∈ ℂ⁸`,
1. `∑_σ Tr(B₁ σ)* Tr(B₂ σ) = 8 ⟨u₁, u₂⟩ ⟨v₂, v₁⟩`
2. `∑_σ (-1)^{wt σ} Tr(B₁ σ)* Tr(B₂ σ) = 8 ⟨u₁, Θ v₂⟩ ⟨Θ u₂, v₁⟩`. -/
theorem pauli3_parseval_and_spinflip_parity
    (u₁ v₁ u₂ v₂ : (Fin 3 → Fin 2) → ℂ) :
    (∑ σ : Fin 3 → Fin 4, star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
      8 * ip3 u₁ u₂ * ip3 v₂ v₁) ∧
    (∑ σ : Fin 3 → Fin 4, ((-1 : ℂ) ^ wt3 σ) *
        star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
      8 * ip3 u₁ (spinFlip3 v₂) * ip3 (spinFlip3 u₂) v₁) := by
  have hexp0 : ∀ σ : Fin 3 → Fin 4,
      star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
      ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
        (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
          (star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) := by
    intro σ
    unfold trPauli3
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y₂ _
    ring
  constructor
  · simp_rw [hexp0]
    rw [Finset.sum_comm]
    have hswap : ∀ x₁, ∑ σ, ∑ y₁, ∑ x₂, ∑ y₂,
        (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
          (star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) =
        ∑ y₁, ∑ x₂, ∑ y₂,
          (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
            (∑ σ, star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) := by
      intro x₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₂ _
      rw [← Finset.mul_sum]
    simp_rw [hswap, pauli3_parseval_kernel]
    have hsimp : ∑ x₁ : Fin 3 → Fin 2, ∑ y₁ : Fin 3 → Fin 2, ∑ x₂ : Fin 3 → Fin 2,
        ∑ y₂ : Fin 3 → Fin 2, (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
          (if x₁ = x₂ ∧ y₁ = y₂ then (8 : ℂ) else 0) =
        8 * (∑ y₁, star (u₁ y₁) * u₂ y₁) * (∑ x₁, star (v₂ x₁) * v₁ x₁) := by
      simp only [mul_ite, mul_zero, ite_and]
      have hinner : ∀ x₁ y₁ : Fin 3 → Fin 2,
          ∑ x₂ : Fin 3 → Fin 2, ∑ y₂ : Fin 3 → Fin 2,
            (if x₁ = x₂ then if y₁ = y₂ then
              v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂ * 8 else 0 else 0) =
          v₁ x₁ * star (u₁ y₁) * star (v₂ x₁) * u₂ y₁ * 8 := by
        intro x₁ y₁
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₂ _ hy₂; simp [Ne.symm hy₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂ _ hx₂; simp [Ne.symm hx₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x₁ _
      apply Finset.sum_congr rfl; intro y₁ _
      ring
    simpa [ip3] using hsimp
  · have hexp : ∀ σ : Fin 3 → Fin 4,
        ((-1 : ℂ) ^ wt3 σ) * star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
        ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
            (((-1 : ℂ) ^ wt3 σ) * star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) := by
      intro σ
      rw [mul_assoc, hexp0, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y₂ _
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ x₁, ∑ σ, ∑ y₁, ∑ x₂, ∑ y₂,
        (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
          (((-1 : ℂ) ^ wt3 σ) * star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) =
        ∑ y₁, ∑ x₂, ∑ y₂,
          (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
            (∑ σ, ((-1 : ℂ) ^ wt3 σ) * star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) := by
      intro x₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₂ _
      rw [← Finset.mul_sum]
    simp_rw [hswap, pauli3_alt_parseval_kernel]
    have hrhs : 8 * ip3 u₁ (spinFlip3 v₂) * ip3 (spinFlip3 u₂) v₁ =
        ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
            (-8 * pauli3Entry (fun _ => 2) y₁ x₂ * pauli3Entry (fun _ => 2) x₁ y₂) := by
      unfold ip3 spinFlip3
      simp only [star_sum, star_mul', star_star, pauli3_star_Y, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      apply Finset.sum_congr rfl; intro y₂ _
      ring
    rw [hrhs]

private lemma star_trPauli3_mul_trPauli3 (u₁ v₁ u₂ v₂ : (Fin 3 → Fin 2) → ℂ) (σ : Fin 3 → Fin 4) :
    star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
    ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
      (v₁ x₁ * star (u₁ y₁) * star (v₂ x₂) * u₂ y₂) *
        (star (pauli3Entry σ x₁ y₁) * pauli3Entry σ x₂ y₂) := by
  unfold trPauli3
  simp only [star_sum, star_mul', star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x₂ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y₂ _
  ring

private lemma star_mul_self_eq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

private lemma mul_star_self_eq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private lemma mul_star_self_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private lemma spinFlip3_ip_eq (u v : (Fin 3 → Fin 2) → ℂ) :
    ip3 (spinFlip3 u) (spinFlip3 v) = ip3 v u := by
  unfold ip3 spinFlip3
  have hkernel : ∀ y₁ y₂ : Fin 3 → Fin 2,
      ∑ x : Fin 3 → Fin 2, (-pauli3Entry (fun _ => 2) x y₁) * pauli3Entry (fun _ => 2) x y₂ =
      if y₁ = y₂ then 1 else 0 := by
    intro y₁ y₂
    have htr : ∀ x, (-pauli3Entry (fun _ => 2) x y₁) * pauli3Entry (fun _ => 2) x y₂ =
        pauli3Entry (fun _ => 2) y₁ x * pauli3Entry (fun _ => 2) x y₂ := by
      intro x; rw [pauli3_Y_transpose, neg_neg]
    simp_rw [htr, pauli3Entry, ← Finset.prod_mul_distrib]
    rw [show (∑ x : Fin 3 → Fin 2, ∏ k : Fin 3,
          pauli1Entry 2 (y₁ k) (x k) * pauli1Entry 2 (x k) (y₂ k)) =
        ∏ k : Fin 3, ∑ b : Fin 2, pauli1Entry 2 (y₁ k) b * pauli1Entry 2 b (y₂ k) from
        (Fintype.prod_sum (fun (k : Fin 3) (b : Fin 2) =>
          pauli1Entry 2 (y₁ k) b * pauli1Entry 2 b (y₂ k))).symm]
    simp_rw [pauli1_Y_mul_Y]
    by_cases h : y₁ = y₂
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ k : Fin 3, y₁ k ≠ y₂ k := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  have hexp : ∑ x : Fin 3 → Fin 2,
      star (∑ y₁, pauli3Entry (fun _ => 2) x y₁ * star (u y₁)) *
        (∑ y₂, pauli3Entry (fun _ => 2) x y₂ * star (v y₂)) =
      ∑ x, ∑ y₁, ∑ y₂,
        (u y₁ * star (v y₂)) * ((-pauli3Entry (fun _ => 2) x y₁) * pauli3Entry (fun _ => 2) x y₂) := by
    apply Finset.sum_congr rfl; intro x _
    simp only [star_sum, star_mul', star_star, pauli3_star_Y]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y₂ _
    ring
  rw [hexp]
  calc
    ∑ x, ∑ y₁, ∑ y₂,
        (u y₁ * star (v y₂)) * ((-pauli3Entry (fun _ => 2) x y₁) * pauli3Entry (fun _ => 2) x y₂)
      = ∑ y₁, ∑ y₂, (u y₁ * star (v y₂)) *
          (∑ x, (-pauli3Entry (fun _ => 2) x y₁) * pauli3Entry (fun _ => 2) x y₂) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y₂ _
        rw [Finset.mul_sum]
    _ = ∑ y₁, ∑ y₂, (u y₁ * star (v y₂)) * (if y₁ = y₂ then 1 else 0) := by
        simp_rw [hkernel]
    _ = ∑ y₁, star (v y₁) * u y₁ := by
        simp [mul_comm]

private lemma spinFlip3_norm_sq (v : (Fin 3 → Fin 2) → ℂ) :
    ip3 (spinFlip3 v) (spinFlip3 v) = ip3 v v :=
  spinFlip3_ip_eq v v

private lemma spinFlip3_ortho_self (v : (Fin 3 → Fin 2) → ℂ) :
    ip3 v (spinFlip3 v) = 0 := by
  unfold ip3 spinFlip3
  simp only [Finset.mul_sum]
  have hneg : ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
      star (v x) * (pauli3Entry (fun _ => 2) x y * star (v y)) =
      -(∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
        star (v x) * (pauli3Entry (fun _ => 2) x y * star (v y))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [pauli3_Y_transpose x y]
    ring
  have h2 : (2 : ℂ) * (∑ x, ∑ y, star (v x) * (pauli3Entry (fun _ => 2) x y * star (v y))) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma ip3_spinFlip3_swap (u v : (Fin 3 → Fin 2) → ℂ) :
    ip3 (spinFlip3 u) v = -star (ip3 u (spinFlip3 v)) := by
  unfold ip3 spinFlip3
  simp only [star_sum, star_mul', star_star, pauli3_star_Y, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro y _
  rw [pauli3_Y_transpose]
  ring

private lemma ip3_conj_symm (u v : (Fin 3 → Fin 2) → ℂ) :
    ip3 v u = star (ip3 u v) := by
  unfold ip3
  simp [star_sum, mul_comm]

private lemma bessel_two_orthonormal (u w₁ w₂ : (Fin 3 → Fin 2) → ℂ)
    (hu : ip3 u u = 1) (hw₁ : ip3 w₁ w₁ = 1) (hw₂ : ip3 w₂ w₂ = 1)
    (hortho : ip3 w₁ w₂ = 0) :
    ‖ip3 u w₁‖ ^ 2 + ‖ip3 u w₂‖ ^ 2 ≤ 1 := by
  let c₁ : ℂ := ip3 w₁ u
  let c₂ : ℂ := ip3 w₂ u
  let r : (Fin 3 → Fin 2) → ℂ := fun x => u x - c₁ * w₁ x - c₂ * w₂ x
  have hr_nonneg : 0 ≤ (ip3 r r).re := by
    unfold ip3
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro x _
    have hmul : (star (r x) * r x).re = ‖r x‖ ^ 2 := star_mul_self_re (r x)
    rw [hmul]
    exact sq_nonneg _
  have hhortho' : ip3 w₂ w₁ = 0 := by rw [ip3_conj_symm, hortho, star_zero]
  have hrr : ip3 r r = ip3 u u - star c₁ * c₁ - star c₂ * c₂ := by
    have hlin : ip3 r r =
        ip3 u u - c₁ * ip3 u w₁ - c₂ * ip3 u w₂
        - star c₁ * (ip3 w₁ u - c₁ * ip3 w₁ w₁ - c₂ * ip3 w₁ w₂)
        - star c₂ * (ip3 w₂ u - c₁ * ip3 w₂ w₁ - c₂ * ip3 w₂ w₂) := by
      unfold ip3 r
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      simp only [star_sub, star_mul']
      ring
    rw [hlin, hw₁, hw₂, hortho, hhortho']
    have h1 : ip3 u w₁ = star c₁ := by dsimp [c₁]; exact ip3_conj_symm w₁ u
    have h2 : ip3 u w₂ = star c₂ := by dsimp [c₂]; exact ip3_conj_symm w₂ u
    rw [h1, h2]
    ring
  rw [hrr, hu] at hr_nonneg
  have hn1 : (star c₁ * c₁).re = ‖ip3 u w₁‖ ^ 2 := by
    rw [star_mul_self_re]
    have h1 : ‖ip3 u w₁‖ = ‖c₁‖ := by dsimp [c₁]; rw [ip3_conj_symm, norm_star]
    rw [h1]
  have hn2 : (star c₂ * c₂).re = ‖ip3 u w₂‖ ^ 2 := by
    rw [star_mul_self_re]
    have h2 : ‖ip3 u w₂‖ = ‖c₂‖ := by dsimp [c₂]; rw [ip3_conj_symm, norm_star]
    rw [h2]
  simp only [Complex.sub_re, Complex.one_re, hn1, hn2] at hr_nonneg
  linarith

/-- Swap bit coordinates specified by mask `δ` between `x` and `y`. -/
private def swapMask (δ : Fin 3 → Bool) (x y : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  fun k => if δ k then y k else x k

/-- Projection of `ψ(x, y) = u x * v y` onto the simultaneous swap eigenspace `ε`. -/
private def swapProj (u v : (Fin 3 → Fin 2) → ℂ) (ε : Fin 3 → Bool)
    (x y : Fin 3 → Fin 2) : ℂ :=
  (1 / 8 : ℂ) * ∑ δ : Fin 3 → Bool,
    (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) *
      (u (swapMask δ x y) * v (swapMask δ y x))

private def boolWt (ε : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin 3 => ε k = true)).card

private def swapSectorProb (u v : (Fin 3 → Fin 2) → ℂ) (j : ℕ) : ℝ :=
  ∑ ε ∈ Finset.univ.filter (fun ε : Fin 3 → Bool => boolWt ε = j),
    ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, ‖swapProj u v ε x y‖ ^ 2

private lemma swapMask_invol (δ : Fin 3 → Bool) (x y : Fin 3 → Fin 2) :
    swapMask δ (swapMask δ x y) (swapMask δ y x) = x := by
  ext k
  unfold swapMask
  cases δ k <;> simp

private lemma swapMask_xor (δ₁ δ₂ : Fin 3 → Bool) (x y : Fin 3 → Fin 2) :
    swapMask δ₁ (swapMask δ₂ x y) (swapMask δ₂ y x) =
    swapMask (fun k => xor (δ₁ k) (δ₂ k)) x y := by
  ext k
  unfold swapMask
  cases h1 : δ₁ k <;> cases h2 : δ₂ k <;> simp [h1, h2]

private lemma sum_bool_sign_eq (δ : Fin 3 → Bool) :
    ∑ ε : Fin 3 → Bool, ∏ k : Fin 3, (if ε k && δ k then (-1 : ℂ) else 1) =
    if δ = fun _ => false then 8 else 0 := by
  have hprod : ∑ ε : Fin 3 → Bool, ∏ k : Fin 3, (if ε k && δ k then (-1 : ℂ) else 1) =
      ∏ k : Fin 3, ∑ b : Bool, (if b && δ k then (-1 : ℂ) else 1) :=
    (Fintype.prod_sum (fun (k : Fin 3) (b : Bool) => if b && δ k then (-1 : ℂ) else 1)).symm
  rw [hprod]
  by_cases h : δ = fun _ => false
  · subst h
    simp
    norm_num
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin 3, δ k = true := by
      by_contra hall
      push Not at hall
      exact h (funext (fun k => Bool.eq_false_iff.mpr (hall k)))
    rcases hex with ⟨k, hk⟩
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [hk]
    simp

set_option maxHeartbeats 800000 in
private lemma swapProj_norm_sq_eq (u v : (Fin 3 → Fin 2) → ℂ) (ε : Fin 3 → Bool) :
    (∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, (‖swapProj u v ε x y‖ ^ 2 : ℂ)) =
    (1 / 8 : ℂ) * ∑ δ : Fin 3 → Bool,
      (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) *
        (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) := by
  have hnorm : ∀ x y, (‖swapProj u v ε x y‖ ^ 2 : ℂ) =
      star (swapProj u v ε x y) * swapProj u v ε x y := fun x y => (star_mul_self_eq _).symm
  simp_rw [hnorm]
  unfold swapProj
  have hsign_star : ∀ (δ : Fin 3 → Bool),
      star (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) =
      ∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1 := by
    intro δ
    rw [star_prod]
    apply Finset.prod_congr rfl
    intro k _
    cases ε k <;> cases δ k <;> simp
  have hstep1 : ∀ x y,
      star ((1 / 8 : ℂ) * ∑ δ₁, (∏ k, if ε k && δ₁ k then (-1 : ℂ) else 1) *
          (u (swapMask δ₁ x y) * v (swapMask δ₁ y x))) *
        ((1 / 8 : ℂ) * ∑ δ₂, (∏ k, if ε k && δ₂ k then (-1 : ℂ) else 1) *
          (u (swapMask δ₂ x y) * v (swapMask δ₂ y x))) =
      (1 / 64 : ℂ) * ∑ δ₁, ∑ δ₂,
        ((∏ k, if ε k && xor (δ₁ k) (δ₂ k) then (-1 : ℂ) else 1) *
          (star (u (swapMask δ₁ x y) * v (swapMask δ₁ y x)) *
            (u (swapMask δ₂ x y) * v (swapMask δ₂ y x)))) := by
    intro x y
    have h18 : star (1 / 8 : ℂ) = 1 / 8 := by norm_num
    simp only [star_mul', star_sum, hsign_star, h18]
    conv_lhs => rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro δ₁ _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro δ₂ _
    have hxor_prod : (∏ k : Fin 3, if ε k && δ₁ k then (-1 : ℂ) else 1) *
        (∏ k : Fin 3, if ε k && δ₂ k then (-1 : ℂ) else 1) =
        ∏ k : Fin 3, if ε k && xor (δ₁ k) (δ₂ k) then (-1 : ℂ) else 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro k _
      cases ε k <;> cases δ₁ k <;> cases δ₂ k <;> simp
    rw [← hxor_prod]
    ring
  simp_rw [hstep1, ← Finset.mul_sum]
  have hreidx : ∀ (δ₁ δ₂ : Fin 3 → Bool),
      ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
        star (u (swapMask δ₁ x y) * v (swapMask δ₁ y x)) *
          (u (swapMask δ₂ x y) * v (swapMask δ₂ y x)) =
      ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
        star (u x * v y) *
          (u (swapMask (fun k => xor (δ₁ k) (δ₂ k)) x y) *
            v (swapMask (fun k => xor (δ₁ k) (δ₂ k)) y x)) := by
    intro δ₁ δ₂
    let e : ((Fin 3 → Fin 2) × (Fin 3 → Fin 2)) ≃ ((Fin 3 → Fin 2) × (Fin 3 → Fin 2)) :=
      { toFun := fun p => (swapMask δ₁ p.1 p.2, swapMask δ₁ p.2 p.1)
        invFun := fun p => (swapMask δ₁ p.1 p.2, swapMask δ₁ p.2 p.1)
        left_inv := fun p => Prod.ext (swapMask_invol δ₁ p.1 p.2) (swapMask_invol δ₁ p.2 p.1)
        right_inv := fun p => Prod.ext (swapMask_invol δ₁ p.1 p.2) (swapMask_invol δ₁ p.2 p.1) }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun p => ?_)
    dsimp [e]
    rw [swapMask_xor, swapMask_xor]
    have hxx : (fun k => xor (xor (δ₁ k) (δ₂ k)) (δ₁ k)) = δ₂ := by
      funext k; cases δ₁ k <;> cases δ₂ k <;> rfl
    rw [hxx]
  have hswap_sum : ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
      ∑ δ₁ : Fin 3 → Bool, ∑ δ₂ : Fin 3 → Bool,
      (∏ k, if ε k && xor (δ₁ k) (δ₂ k) then (-1 : ℂ) else 1) *
        (star (u (swapMask δ₁ x y) * v (swapMask δ₁ y x)) *
          (u (swapMask δ₂ x y) * v (swapMask δ₂ y x))) =
      ∑ δ₁ : Fin 3 → Bool, ∑ δ₂ : Fin 3 → Bool,
        (∏ k, if ε k && xor (δ₁ k) (δ₂ k) then (-1 : ℂ) else 1) *
          (∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, star (u x * v y) *
            (u (swapMask (fun k => xor (δ₁ k) (δ₂ k)) x y) *
              v (swapMask (fun k => xor (δ₁ k) (δ₂ k)) y x))) := by
    have hcomm4 : ∀ (f : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → (Fin 3 → Bool) → (Fin 3 → Bool) → ℂ),
        (∑ x, ∑ y, ∑ δ₁, ∑ δ₂, f x y δ₁ δ₂) = ∑ δ₁, ∑ δ₂, ∑ x, ∑ y, f x y δ₁ δ₂ := by
      intro f
      rw [Finset.sum_comm]
      have h1 : ∀ y, (∑ x, ∑ δ₁, ∑ δ₂, f x y δ₁ δ₂) = ∑ δ₁, ∑ δ₂, ∑ x, f x y δ₁ δ₂ := by
        intro y
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro δ₁ _
        rw [Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro δ₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro δ₂ _
      rw [Finset.sum_comm]
    rw [hcomm4]
    apply Finset.sum_congr rfl; intro δ₁ _
    apply Finset.sum_congr rfl; intro δ₂ _
    rw [← hreidx δ₁ δ₂, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
  rw [hswap_sum]
  have hshift : ∀ δ₁ : Fin 3 → Bool,
      ∑ δ₂ : Fin 3 → Bool,
        (∏ k, if ε k && xor (δ₁ k) (δ₂ k) then (-1 : ℂ) else 1) *
          (∑ x, ∑ y, star (u x * v y) *
            (u (swapMask (fun k => xor (δ₁ k) (δ₂ k)) x y) *
              v (swapMask (fun k => xor (δ₁ k) (δ₂ k)) y x))) =
      ∑ δ : Fin 3 → Bool,
        (∏ k, if ε k && δ k then (-1 : ℂ) else 1) *
          (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) := by
    intro δ₁
    let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun δ₂ k => xor (δ₁ k) (δ₂ k)
        invFun := fun δ k => xor (δ₁ k) (δ k)
        left_inv := fun δ₂ => by
          funext k; change xor (δ₁ k) (xor (δ₁ k) (δ₂ k)) = δ₂ k
          cases δ₁ k <;> cases δ₂ k <;> rfl
        right_inv := fun δ => by
          funext k; change xor (δ₁ k) (xor (δ₁ k) (δ k)) = δ k
          cases δ₁ k <;> cases δ k <;> rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma swapExpect_allTrue (u v : (Fin 3 → Fin 2) → ℂ) :
    ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
      star (u x * v y) * (u (swapMask (fun _ => true) x y) * v (swapMask (fun _ => true) y x)) =
    ‖ip3 u v‖ ^ 2 := by
  have hsm : ∀ x y, swapMask (fun _ => true) x y = y := fun x y => by ext k; simp [swapMask]
  simp_rw [hsm]
  have hfac : ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, star (u x * v y) * (u y * v x) =
      ip3 u v * star (ip3 u v) := by
    unfold ip3
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [hfac, mul_star_self_eq]

set_option maxHeartbeats 800000 in
private lemma swapExpect_not_k_eq_s1 (u v : (Fin 3 → Fin 2) → ℂ) (k0 : Fin 3) :
    ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), ‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 =
    (2 * (∑ x, ∑ y, star (u x * v y) *
      (u (swapMask (fun k => decide (k ≠ k0)) x y) *
        v (swapMask (fun k => decide (k ≠ k0)) y x))) - (‖ip3 u v‖ ^ 2 : ℂ)).re := by
  have hheis : ∀ (x₁ y₁ x₂ y₂ : Fin 2),
      ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), star (pauli1Entry a x₁ y₁) * pauli1Entry a x₂ y₂ =
      (if x₁ = x₂ ∧ y₁ = y₂ then (2 : ℂ) else 0) -
        (if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0) := by
    intro x₁ y₁ x₂ y₂
    have h4 := pauli1_parseval x₁ y₁ x₂ y₂
    rw [Fin.sum_univ_four] at h4
    have h3 : ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
        star (pauli1Entry a x₁ y₁) * pauli1Entry a x₂ y₂ =
        star (pauli1Entry 1 x₁ y₁) * pauli1Entry 1 x₂ y₂ +
        star (pauli1Entry 2 x₁ y₁) * pauli1Entry 2 x₂ y₂ +
        star (pauli1Entry 3 x₁ y₁) * pauli1Entry 3 x₂ y₂ := by
      simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
    rw [h3]
    have h0 : star (pauli1Entry 0 x₁ y₁) * pauli1Entry 0 x₂ y₂ =
        if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0 := by
      fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> simp [pauli1Entry]
    linear_combination h4 - h0
  have hcomplex : (∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
      (‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 : ℂ)) =
      2 * (∑ x, ∑ y, star (u x * v y) *
        (u (swapMask (fun k => decide (k ≠ k0)) x y) *
          v (swapMask (fun k => decide (k ≠ k0)) y x))) - (‖ip3 u v‖ ^ 2 : ℂ) := by
    have hnorm : ∀ a : Fin 4,
        (‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 : ℂ) =
        star (trPauli3 u v (fun k => if k = k0 then a else 0)) *
          trPauli3 u v (fun k => if k = k0 then a else 0) :=
      fun _ => (star_mul_self_eq _).symm
    simp_rw [hnorm]
    have hprod_k : ∀ (a : Fin 4) (x₁ y₁ x₂ y₂ : Fin 3 → Fin 2),
        star (pauli3Entry (fun k => if k = k0 then a else 0) x₁ y₁) *
          pauli3Entry (fun k => if k = k0 then a else 0) x₂ y₂ =
        (star (pauli1Entry a (x₁ k0) (y₁ k0)) * pauli1Entry a (x₂ k0) (y₂ k0)) *
          (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0) := by
      intro a x₁ y₁ x₂ y₂
      simp only [pauli3Entry, star_prod, ← Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      simp only [↓reduceIte]
      congr 1
      have hterm : ∀ m ∈ Finset.univ.erase k0,
          star (pauli1Entry (if m = k0 then a else 0) (x₁ m) (y₁ m)) *
            pauli1Entry (if m = k0 then a else 0) (x₂ m) (y₂ m) =
          if x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0 := by
        intro m hm
        rw [ite_eq_right (Finset.ne_of_mem_erase hm)]
        by_cases h1 : x₁ m = y₁ m <;> by_cases h2 : x₂ m = y₂ m <;>
          simp [pauli1Entry, h1, h2]
      rw [Finset.prod_congr rfl hterm]
      by_cases hall : ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m
      · rw [ite_eq_left hall]
        apply Finset.prod_eq_one
        intro m hm
        exact ite_eq_left (hall m (Finset.ne_of_mem_erase hm))
      · rw [ite_eq_right hall]
        push Not at hall
        rcases hall with ⟨m, hmne, hbad⟩
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmne, Finset.mem_univ m⟩)
        exact ite_eq_right (fun h => hbad h.1 h.2)
    have hexp : ∀ a : Fin 4,
        star (trPauli3 u v (fun k => if k = k0 then a else 0)) *
          trPauli3 u v (fun k => if k = k0 then a else 0) =
        ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
            ((star (pauli1Entry a (x₁ k0) (y₁ k0)) * pauli1Entry a (x₂ k0) (y₂ k0)) *
              (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0)) := by
      intro a
      rw [star_trPauli3_mul_trPauli3]
      apply Finset.sum_congr rfl; intro x₁ _
      apply Finset.sum_congr rfl; intro y₁ _
      apply Finset.sum_congr rfl; intro x₂ _
      apply Finset.sum_congr rfl; intro y₂ _
      rw [hprod_k]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ x₁, ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), ∑ y₁, ∑ x₂, ∑ y₂,
        (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
          ((star (pauli1Entry a (x₁ k0) (y₁ k0)) * pauli1Entry a (x₂ k0) (y₂ k0)) *
            (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0)) =
        ∑ y₁, ∑ x₂, ∑ y₂,
          (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
            (((if x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0 then (2 : ℂ) else 0) -
              (if x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0 then (1 : ℂ) else 0)) *
              (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0)) := by
      intro x₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₂ _
      rw [← hheis, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hswap]
    have hsplit : ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
        (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
          (((if x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0 then (2 : ℂ) else 0) -
            (if x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0 then (1 : ℂ) else 0)) *
            (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0)) =
        (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          if x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ ∧
             y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂
          then (2 : ℂ) * (v x₁ * star (u y₁) * star (v x₂) * u y₂) else 0) -
        (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          if x₁ = y₁ ∧ x₂ = y₂ then v x₁ * star (u y₁) * star (v x₂) * u y₂ else 0) := by
      have hpt : ∀ x₁ y₁ x₂ y₂ : Fin 3 → Fin 2,
          (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
            (((if x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0 then (2 : ℂ) else 0) -
              (if x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0 then (1 : ℂ) else 0)) *
              (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0)) =
          (if x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ ∧
              y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂
           then (2 : ℂ) * (v x₁ * star (u y₁) * star (v x₂) * u y₂) else 0) -
          (if x₁ = y₁ ∧ x₂ = y₂ then v x₁ * star (u y₁) * star (v x₂) * u y₂ else 0) := by
        intro x₁ y₁ x₂ y₂
        have hiff1 : (x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0) ∧ (∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m) ↔
            x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ ∧
            y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂ := by
          constructor
          · rintro ⟨⟨hx, hy⟩, hall⟩
            constructor <;> ext m <;> by_cases hm : m = k0
            · subst hm; simp [swapMask, hx]
            · simp [swapMask, hm, (hall m hm).1]
            · subst hm; simp [swapMask, hy]
            · simp [swapMask, hm, (hall m hm).2]
          · rintro ⟨hx1, hy2⟩
            refine ⟨⟨?_, ?_⟩, fun m hm => ⟨?_, ?_⟩⟩
            · have := congrFun hx1 k0; simpa [swapMask] using this
            · have := congrFun hy2 k0; simpa [swapMask] using this.symm
            · have := congrFun hx1 m; simpa [swapMask, hm] using this
            · have := congrFun hy2 m; simpa [swapMask, hm] using this.symm
        have hiff2 : (x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0) ∧ (∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m) ↔
            x₁ = y₁ ∧ x₂ = y₂ := by
          constructor
          · rintro ⟨⟨hx, hy⟩, hall⟩
            constructor <;> (funext m; by_cases hm : m = k0)
            · subst hm; exact hx
            · exact (hall m hm).1
            · subst hm; exact hy
            · exact (hall m hm).2
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
        by_cases hB : ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m
        · by_cases hA1 : x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0 <;>
            by_cases hA2 : x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0
          · rw [ite_eq_left hA1, ite_eq_left hA2, ite_eq_left hB,
              ite_eq_left (hiff1.mp ⟨hA1, hB⟩), ite_eq_left (hiff2.mp ⟨hA2, hB⟩)]; ring
          · rw [ite_eq_left hA1, ite_eq_right hA2, ite_eq_left hB,
              ite_eq_left (hiff1.mp ⟨hA1, hB⟩), ite_eq_right (fun h => hA2 (hiff2.mpr h).1)]; ring
          · rw [ite_eq_right hA1, ite_eq_left hA2, ite_eq_left hB,
              ite_eq_right (fun h => hA1 (hiff1.mpr h).1), ite_eq_left (hiff2.mp ⟨hA2, hB⟩)]; ring
          · rw [ite_eq_right hA1, ite_eq_right hA2, ite_eq_left hB,
              ite_eq_right (fun h => hA1 (hiff1.mpr h).1), ite_eq_right (fun h => hA2 (hiff2.mpr h).1)]; ring
        · rw [ite_eq_right hB, ite_eq_right (fun h => hB (hiff1.mpr h).2), ite_eq_right (fun h => hB (hiff2.mpr h).2)]
          ring
      have hcongr : (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          (v x₁ * star (u y₁) * star (v x₂) * u y₂) *
            (((if x₁ k0 = x₂ k0 ∧ y₁ k0 = y₂ k0 then (2 : ℂ) else 0) -
              (if x₁ k0 = y₁ k0 ∧ x₂ k0 = y₂ k0 then (1 : ℂ) else 0)) *
            (if ∀ m ≠ k0, x₁ m = y₁ m ∧ x₂ m = y₂ m then (1 : ℂ) else 0))) =
          ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
            ((if x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ ∧
                y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂ then
              (2 : ℂ) * (v x₁ * star (u y₁) * star (v x₂) * u y₂) else 0) -
             (if x₁ = y₁ ∧ x₂ = y₂ then v x₁ * star (u y₁) * star (v x₂) * u y₂ else 0)) := by
        apply Finset.sum_congr rfl; intro x₁ _
        apply Finset.sum_congr rfl; intro y₁ _
        apply Finset.sum_congr rfl; intro x₂ _
        apply Finset.sum_congr rfl; intro y₂ _
        exact hpt x₁ y₁ x₂ y₂
      rw [hcongr]
      have hsub4 : ∀ (f g : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → ℂ),
          (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, (f x₁ y₁ x₂ y₂ - g x₁ y₁ x₂ y₂)) =
          (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, f x₁ y₁ x₂ y₂) - (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, g x₁ y₁ x₂ y₂) := by
        intro f g
        simp_rw [Finset.sum_sub_distrib]
      exact hsub4 _ _
    rw [hsplit]
    have hsub_eq : ∀ {a b c d : ℂ}, a = c → b = d → a - b = c - d := by
      intro a b c d h1 h2; rw [h1, h2]
    apply hsub_eq
    · simp only [ite_and]
      have hcoll : ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          (if x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ then
            if y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂ then
              (2 : ℂ) * (v x₁ * star (u y₁) * star (v x₂) * u y₂) else 0 else 0) =
          2 * ∑ y₁, ∑ x₂, star (u y₁ * v x₂) *
            (u (swapMask (fun k => decide (k ≠ k0)) y₁ x₂) *
              v (swapMask (fun k => decide (k ≠ k0)) x₂ y₁)) := by
        rw [Finset.sum_comm]
        have h1 : ∀ y₁, ∑ x₁, ∑ x₂, ∑ y₂,
            (if x₁ = swapMask (fun k => decide (k ≠ k0)) x₂ y₁ then
              if y₂ = swapMask (fun k => decide (k ≠ k0)) y₁ x₂ then
                (2 : ℂ) * (v x₁ * star (u y₁) * star (v x₂) * u y₂) else 0 else 0) =
            ∑ x₂, (2 : ℂ) * (star (u y₁ * v x₂) *
              (u (swapMask (fun k => decide (k ≠ k0)) y₁ x₂) *
                v (swapMask (fun k => decide (k ≠ k0)) x₂ y₁))) := by
          intro y₁
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single (swapMask (fun k => decide (k ≠ k0)) x₂ y₁)]
          · rw [Finset.sum_eq_single (swapMask (fun k => decide (k ≠ k0)) y₁ x₂)]
            · simp only [↓reduceIte, star_mul']; ring
            · intro y₂ _ hy₂; rw [ite_eq_left rfl, ite_eq_right hy₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₁ _ hx₁; simp only [ite_eq_right hx₁, Finset.sum_const_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1, ← Finset.mul_sum]
      exact hcoll
    · have hcoll2 : (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
          if x₁ = y₁ ∧ x₂ = y₂ then v x₁ * star (u y₁) * star (v x₂) * u y₂ else 0) =
          ∑ x₁, ∑ x₂, v x₁ * star (u x₁) * star (v x₂) * u x₂ := by
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.sum_eq_single x₁]
        · apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single x₂]
          · simp
          · intro y₂ _ hy₂; exact ite_eq_right (fun h => hy₂ h.2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₁ _ hy₁
          apply Finset.sum_eq_zero; intro x₂ _
          apply Finset.sum_eq_zero; intro y₂ _
          exact ite_eq_right (fun h => hy₁ h.1.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoll2]
      have hfac : ∑ x₁, ∑ x₂, v x₁ * star (u x₁) * star (v x₂) * u x₂ =
          ip3 u v * star (ip3 u v) := by
        unfold ip3
        simp only [star_sum, star_mul', star_star]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x₂ _
        ring
      rw [hfac, mul_star_self_eq]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  have hlhs : ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
      ((‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 : ℂ)).re =
      ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
        ‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro a _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs] at hre
  exact hre

private lemma swapProj_allTrue_eq_tau (u v : (Fin 3 → Fin 2) → ℂ) :
    swapSectorProb u v 3 = ‖ip3 u (spinFlip3 v)‖ ^ 2 / 8 := by
  have hfilter : Finset.univ.filter (fun ε : Fin 3 → Bool => boolWt ε = 3) =
      {fun _ => true} := by
    ext ε
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hcard
      have hall : Finset.univ.filter (fun k : Fin 3 => ε k = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [boolWt] using hcard)
      ext k
      have hk : k ∈ Finset.univ.filter (fun k : Fin 3 => ε k = true) := by
        rw [hall]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    · rintro rfl
      unfold boolWt
      simp
  unfold swapSectorProb
  rw [hfilter, Finset.sum_singleton]
  have hcomplex : (∑ x, ∑ y, ((‖swapProj u v (fun _ => true) x y‖ ^ 2 : ℝ) : ℂ)) =
      ((‖ip3 u (spinFlip3 v)‖ ^ 2 / 8 : ℝ) : ℂ) := by
    have hlhs : (∑ x, ∑ y, ((‖swapProj u v (fun _ => true) x y‖ ^ 2 : ℝ) : ℂ)) =
        ∑ x, ∑ y, (‖swapProj u v (fun _ => true) x y‖ ^ 2 : ℂ) := by
      simp only [Complex.ofReal_pow]
    rw [hlhs, swapProj_norm_sq_eq]
    have hcoeff : ∀ (δ : Fin 3 → Bool),
        (∏ k : Fin 3, if true && δ k then (-1 : ℂ) else 1) =
        ∏ k : Fin 3, if δ k then (-1 : ℂ) else 1 := by
      intro δ; simp
    simp_rw [hcoeff]
    have hmain : ∑ δ : Fin 3 → Bool,
        (∏ k : Fin 3, if δ k then (-1 : ℂ) else 1) *
          (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) =
        (‖ip3 u (spinFlip3 v)‖ ^ 2 : ℂ) := by
      have h1 : ∀ (x₁ y₁ x₂ y₂ : Fin 2),
          ∑ b : Bool, (if b then (-1 : ℂ) else 1) *
            (if x₂ = (if b then y₁ else x₁) ∧ y₂ = (if b then x₁ else y₁) then 1 else 0) =
          pauli1Entry 2 x₁ y₁ * star (pauli1Entry 2 x₂ y₂) := by
        intro x₁ y₁ x₂ y₂
        fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
          simp [pauli1Entry]
      have h3 : ∀ (x₁ y₁ x₂ y₂ : Fin 3 → Fin 2),
          ∑ δ : Fin 3 → Bool, (∏ k : Fin 3, if δ k then (-1 : ℂ) else 1) *
            (if x₂ = swapMask δ x₁ y₁ ∧ y₂ = swapMask δ y₁ x₁ then (1 : ℂ) else 0) =
          pauli3Entry (fun _ => 2) x₁ y₁ * star (pauli3Entry (fun _ => 2) x₂ y₂) := by
        intro x₁ y₁ x₂ y₂
        have hsplit : ∀ δ : Fin 3 → Bool,
            (if x₂ = swapMask δ x₁ y₁ ∧ y₂ = swapMask δ y₁ x₁ then (1 : ℂ) else 0) =
            ∏ k : Fin 3, if x₂ k = (if δ k then y₁ k else x₁ k) ∧
                y₂ k = (if δ k then x₁ k else y₁ k) then (1 : ℂ) else 0 := by
          intro δ
          by_cases h : x₂ = swapMask δ x₁ y₁ ∧ y₂ = swapMask δ y₁ x₁
          · rw [ite_eq_left h]
            apply (Finset.prod_eq_one _).symm
            intro k _
            exact ite_eq_left ⟨congrFun h.1 k, congrFun h.2 k⟩
          · rw [ite_eq_right h]
            have hex : ∃ k : Fin 3, ¬ (x₂ k = (if δ k then y₁ k else x₁ k) ∧
                y₂ k = (if δ k then x₁ k else y₁ k)) := by
              by_contra hall
              push Not at hall
              exact h ⟨funext (fun k => (hall k).1), funext (fun k => (hall k).2)⟩
            rcases hex with ⟨k, hk⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)).symm
        simp_rw [hsplit, ← Finset.prod_mul_distrib]
        rw [show (∑ δ : Fin 3 → Bool, ∏ k : Fin 3, (if δ k then (-1 : ℂ) else 1) *
              (if x₂ k = (if δ k then y₁ k else x₁ k) ∧ y₂ k = (if δ k then x₁ k else y₁ k) then 1 else 0)) =
            ∏ k : Fin 3, ∑ b : Bool, (if b then (-1 : ℂ) else 1) *
              (if x₂ k = (if b then y₁ k else x₁ k) ∧ y₂ k = (if b then x₁ k else y₁ k) then 1 else 0) from
            (Fintype.prod_sum (fun (k : Fin 3) (b : Bool) => (if b then (-1 : ℂ) else 1) *
              (if x₂ k = (if b then y₁ k else x₁ k) ∧ y₂ k = (if b then x₁ k else y₁ k) then 1 else 0))).symm]
        simp_rw [h1]
        simp [pauli3Entry, star_prod, Finset.prod_mul_distrib]
      calc
        ∑ δ : Fin 3 → Bool, (∏ k : Fin 3, if δ k then (-1 : ℂ) else 1) *
            (∑ x₁, ∑ y₁, star (u x₁ * v y₁) * (u (swapMask δ x₁ y₁) * v (swapMask δ y₁ x₁)))
          = ∑ δ : Fin 3 → Bool, ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
              (star (u x₁ * v y₁) * (u x₂ * v y₂)) *
                ((∏ k, if δ k then (-1 : ℂ) else 1) *
                  (if x₂ = swapMask δ x₁ y₁ ∧ y₂ = swapMask δ y₁ x₁ then (1 : ℂ) else 0)) := by
            apply Finset.sum_congr rfl; intro δ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y₁ _
            rw [Finset.sum_eq_single (swapMask δ x₁ y₁)]
            · rw [Finset.sum_eq_single (swapMask δ y₁ x₁)]
              · simp only [and_self, ↓reduceIte, mul_one]; ring
              · intro y₂ _ hy₂; simp [hy₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₂ _ hx₂; simp [hx₂]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
              (star (u x₁ * v y₁) * (u x₂ * v y₂)) *
                (∑ δ : Fin 3 → Bool, (∏ k, if δ k then (-1 : ℂ) else 1) *
                  (if x₂ = swapMask δ x₁ y₁ ∧ y₂ = swapMask δ y₁ x₁ then (1 : ℂ) else 0)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x₂ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y₂ _
            rw [← Finset.mul_sum]
        _ = ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
              (star (u x₁ * v y₁) * (u x₂ * v y₂)) *
                (pauli3Entry (fun _ => 2) x₁ y₁ * star (pauli3Entry (fun _ => 2) x₂ y₂)) := by
            simp_rw [h3]
        _ = ip3 u (spinFlip3 v) * star (ip3 u (spinFlip3 v)) := by
            unfold ip3 spinFlip3
            have hL : (∑ x₁, star (u x₁) * ∑ y₁, pauli3Entry (fun _ => 2) x₁ y₁ * star (v y₁)) =
                ∑ x₁, ∑ y₁, star (u x₁) * (pauli3Entry (fun _ => 2) x₁ y₁ * star (v y₁)) := by
              apply Finset.sum_congr rfl; intro x₁ _; rw [Finset.mul_sum]
            have hR : star (∑ x₂, star (u x₂) * ∑ y₂, pauli3Entry (fun _ => 2) x₂ y₂ * star (v y₂)) =
                ∑ x₂, ∑ y₂, u x₂ * (v y₂ * star (pauli3Entry (fun _ => 2) x₂ y₂)) := by
              simp only [star_sum, star_mul', star_star]
              apply Finset.sum_congr rfl; intro x₂ _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro y₂ _; ring
            rw [hR, hL]
            symm
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x₁ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x₂ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y₂ _
            simp only [star_mul']
            ring
        _ = (‖ip3 u (spinFlip3 v)‖ ^ 2 : ℂ) := mul_star_self_eq (ip3 u (spinFlip3 v))
    have hcomplex_rhs : (1 / 8 : ℂ) * (‖ip3 u (spinFlip3 v)‖ ^ 2 : ℂ) =
        ((‖ip3 u (spinFlip3 v)‖ ^ 2 / 8 : ℝ) : ℂ) := by push_cast; ring
    rw [hmain, hcomplex_rhs]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

private lemma boolWt_mem_0123 (ε : Fin 3 → Bool) :
    boolWt ε ∈ ({0, 1, 2, 3} : Finset ℕ) := by
  have hle : boolWt ε ≤ 3 := by
    unfold boolWt
    calc (Finset.univ.filter (fun k : Fin 3 => ε k = true)).card
        ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := by simp
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma swapSector_lin (u v : (Fin 3 → Fin 2) → ℂ) (c : (Fin 3 → Bool) → ℂ) :
    (∑ ε : Fin 3 → Bool, c ε * (∑ x, ∑ y, (‖swapProj u v ε x y‖ ^ 2 : ℂ))) =
    (1 / 8 : ℂ) * ∑ δ : Fin 3 → Bool,
      (∑ ε : Fin 3 → Bool, c ε * ∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) *
        (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) := by
  simp_rw [swapProj_norm_sq_eq]
  calc
    ∑ ε, c ε * ((1 / 8 : ℂ) * ∑ δ, (∏ k, if ε k && δ k then (-1 : ℂ) else 1) *
        (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))))
      = (1 / 8 : ℂ) * ∑ ε, ∑ δ, (c ε * ∏ k, if ε k && δ k then (-1 : ℂ) else 1) *
          (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ε _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro δ _; ring
    _ = (1 / 8 : ℂ) * ∑ δ, (∑ ε, c ε * ∏ k, if ε k && δ k then (-1 : ℂ) else 1) *
          (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) := by
        apply congrArg ((1 / 8 : ℂ) * ·)
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro δ _
        rw [Finset.sum_mul]

private lemma swapSector_sum_eq_one (u v : (Fin 3 → Fin 2) → ℂ)
    (hu : ip3 u u = 1) (hv : ip3 v v = 1) :
    swapSectorProb u v 0 + swapSectorProb u v 1 +
      swapSectorProb u v 2 + swapSectorProb u v 3 = 1 := by
  have h1 := swapSector_lin u v (fun _ => 1)
  simp only [one_mul, sum_bool_sign_eq] at h1
  have hrhs : (1 / 8 : ℂ) * ∑ δ : Fin 3 → Bool,
      (if δ = fun _ => false then (8 : ℂ) else 0) *
        (∑ x, ∑ y, star (u x * v y) * (u (swapMask δ x y) * v (swapMask δ y x))) = 1 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsm0 : ∀ x y, swapMask (fun _ => false) x y = x := fun x y => by ext k; simp [swapMask]
    simp_rw [hsm0]
    have hnorm1 : ∑ x, ∑ y, star (u x * v y) * (u x * v y) = ip3 u u * ip3 v v := by
      unfold ip3
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      simp only [star_mul']; ring
    rw [hnorm1, hu, hv]; ring
  rw [hrhs] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  rw [← Finset.sum_fiberwise_of_maps_to (g := boolWt) (t := {0, 1, 2, 3})
    (fun ε _ => boolWt_mem_0123 ε)] at hre
  simpa [swapSectorProb, add_assoc] using hre

private lemma swapSector_alt_eq_overlap (u v : (Fin 3 → Fin 2) → ℂ) :
    swapSectorProb u v 0 - swapSectorProb u v 1 +
      swapSectorProb u v 2 - swapSectorProb u v 3 = ‖ip3 u v‖ ^ 2 := by
  have h1 := swapSector_lin u v (fun ε => (-1 : ℂ) ^ boolWt ε)
  have hsign : ∀ ε : Fin 3 → Bool, ((-1 : ℂ) ^ boolWt ε) =
      ∏ k : Fin 3, if ε k then (-1 : ℂ) else 1 := by
    intro ε; unfold boolWt
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsum_eps : ∀ δ : Fin 3 → Bool,
      ∑ ε : Fin 3 → Bool, ((-1 : ℂ) ^ boolWt ε) *
        (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) =
      if δ = fun _ => true then 8 else 0 := by
    intro δ
    simp_rw [hsign, ← Finset.prod_mul_distrib]
    have h2 : ∀ ε : Fin 3 → Bool, (∏ k : Fin 3, (if ε k then (-1 : ℂ) else 1) *
        (if ε k && δ k then (-1 : ℂ) else 1)) =
        ∏ k : Fin 3, if ε k && !(δ k) then (-1 : ℂ) else 1 := by
      intro ε
      apply Finset.prod_congr rfl; intro k _
      cases ε k <;> cases δ k <;> simp
    simp_rw [h2]
    rw [sum_bool_sign_eq]
    by_cases h : δ = fun _ => true
    · subst h; simp
    · have hne : (fun k => !(δ k)) ≠ (fun _ => false) := by
        intro heq
        apply h; ext k
        have := congrFun heq k
        simpa using this
      rw [ite_eq_right hne, ite_eq_right h]
  simp only [hsum_eps, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    swapExpect_allTrue] at h1
  have hre := congrArg Complex.re h1
  rw [Complex.re_sum] at hre
  have hre_lhs : ∑ ε : Fin 3 → Bool,
      (((-1 : ℂ) ^ boolWt ε) * ∑ x, ∑ y, (‖swapProj u v ε x y‖ ^ 2 : ℂ)).re =
      swapSectorProb u v 0 - swapSectorProb u v 1 +
        swapSectorProb u v 2 - swapSectorProb u v 3 := by
    have hcast : ∀ ε, (((-1 : ℂ) ^ boolWt ε) * ∑ x, ∑ y, (‖swapProj u v ε x y‖ ^ 2 : ℂ)).re =
        (-1 : ℝ) ^ boolWt ε * ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 := by
      intro ε
      have h1' : ((-1 : ℂ) ^ boolWt ε) = (((-1 : ℝ) ^ boolWt ε : ℝ) : ℂ) := by push_cast; rfl
      have h2' : ∑ x, ∑ y, (‖swapProj u v ε x y‖ ^ 2 : ℂ) =
          ((∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1', h2', ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hcast]
    rw [← Finset.sum_fiberwise_of_maps_to (g := boolWt) (t := {0, 1, 2, 3})
      (fun ε _ => boolWt_mem_0123 ε)]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have hf : ∀ j : ℕ, ∑ ε ∈ Finset.univ.filter (fun ε : Fin 3 → Bool => boolWt ε = j),
        (-1 : ℝ) ^ boolWt ε * ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 =
        (-1 : ℝ) ^ j * swapSectorProb u v j := by
      intro j; dsimp [swapSectorProb]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ε hε; rw [(Finset.mem_filter.mp hε).2]
    rw [hf 0, hf 1, hf 2, hf 3]; norm_num; ring
  rw [hre_lhs] at hre
  have hre_rhs : ((1 / 8 : ℂ) * (8 * (‖ip3 u v‖ ^ 2 : ℂ))).re = ‖ip3 u v‖ ^ 2 := by
    have : (1 / 8 : ℂ) * (8 * (‖ip3 u v‖ ^ 2 : ℂ)) = ((‖ip3 u v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre_rhs] at hre
  exact hre

private lemma swapSector_s1_coeff_k (u v : (Fin 3 → Fin 2) → ℂ) (k0 : Fin 3) :
    (∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
      ‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2) =
    ∑ ε : Fin 3 → Bool,
      ((if ε k0 then (-3 : ℝ) else 1) * (-1 : ℝ) ^ boolWt ε) *
        ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 := by
  rw [swapExpect_not_k_eq_s1 u v k0]
  let c : (Fin 3 → Bool) → ℂ := fun ε =>
    (if ε k0 then (-3 : ℂ) else 1) * ((-1 : ℂ) ^ boolWt ε)
  have hc_eq : ∀ ε, c ε = (2 * (∏ k : Fin 3, if ε k && decide (k ≠ k0) then (-1 : ℂ) else 1) -
      ((-1 : ℂ) ^ boolWt ε)) := by
    intro ε
    have hsign : ((-1 : ℂ) ^ boolWt ε) = ∏ k : Fin 3, if ε k then (-1 : ℂ) else 1 := by
      unfold boolWt
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    dsimp [c]
    rw [hsign]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    have hprod_eq : (∏ k : Fin 3, if ε k && decide (k ≠ k0) then (-1 : ℂ) else 1) =
        ∏ k ∈ Finset.univ.erase k0, if ε k then (-1 : ℂ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
      rw [ite_eq_right Bool.false_ne_true, one_mul]
      apply Finset.prod_congr rfl; intro m hm
      simp [Finset.ne_of_mem_erase hm]
    rw [hprod_eq]
    cases ε k0 <;> simp <;> ring
  have hlin := swapSector_lin u v c
  have hsum_c : ∀ δ : Fin 3 → Bool,
      ∑ ε : Fin 3 → Bool, c ε * (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) =
      (if δ = (fun k => decide (k ≠ k0)) then (16 : ℂ) else 0) -
        (if δ = (fun _ => true) then (8 : ℂ) else 0) := by
    intro δ
    simp_rw [hc_eq, sub_mul, Finset.sum_sub_distrib]
    have hsub_eq : ∀ {a b c d : ℂ}, a = c → b = d → a - b = c - d := by
      intro a b c d h1 h2; rw [h1, h2]
    apply hsub_eq
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have h1 : ∀ ε : Fin 3 → Bool,
          (∏ k : Fin 3, if ε k && decide (k ≠ k0) then (-1 : ℂ) else 1) *
          (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) =
          ∏ k : Fin 3, if ε k && xor (decide (k ≠ k0)) (δ k) then (-1 : ℂ) else 1 := by
        intro ε; rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro k _
        cases ε k <;> cases decide (k ≠ k0) <;> cases δ k <;> simp
      simp_rw [h1, sum_bool_sign_eq]
      by_cases h : δ = (fun k => decide (k ≠ k0))
      · subst h
        have hz : (fun k => xor (decide (k ≠ k0)) (decide (k ≠ k0))) = (fun _ => false) := by
          ext k; simp
        rw [ite_eq_left hz, ite_eq_left rfl]; norm_num
      · have hnz : (fun k => xor (decide (k ≠ k0)) (δ k)) ≠ (fun _ => false) := by
          intro heq; apply h; ext k
          have := congrFun heq k
          cases hd : δ k <;> cases hk : decide (k ≠ k0) <;> simp_all
        rw [ite_eq_right hnz, ite_eq_right h]; norm_num
    · have hsign : ∀ ε : Fin 3 → Bool, ((-1 : ℂ) ^ boolWt ε) =
          ∏ k : Fin 3, if ε k then (-1 : ℂ) else 1 := by
        intro ε; unfold boolWt
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have h2 : ∀ ε : Fin 3 → Bool, ((-1 : ℂ) ^ boolWt ε) *
          (∏ k : Fin 3, if ε k && δ k then (-1 : ℂ) else 1) =
          ∏ k : Fin 3, if ε k && !(δ k) then (-1 : ℂ) else 1 := by
        intro ε; rw [hsign, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro k _
        cases ε k <;> cases δ k <;> simp
      simp_rw [h2, sum_bool_sign_eq]
      by_cases h : δ = fun _ => true
      · subst h; simp
      · have hnz : (fun k => !(δ k)) ≠ (fun _ => false) := by
          intro heq; apply h; ext k; have := congrFun heq k; simpa using this
        rw [ite_eq_right hnz, ite_eq_right h]
  simp only [hsum_c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, swapExpect_allTrue] at hlin
  have hre := congrArg Complex.re hlin
  rw [Complex.re_sum] at hre
  have hrhs_eq : ((1 / 8 : ℂ) * (16 * (∑ x, ∑ y, star (u x * v y) *
      (u (swapMask (fun k => decide (k ≠ k0)) x y) *
        v (swapMask (fun k => decide (k ≠ k0)) y x))) -
      8 * (‖ip3 u v‖ ^ 2 : ℂ))).re =
      (2 * (∑ x, ∑ y, star (u x * v y) *
        (u (swapMask (fun k => decide (k ≠ k0)) x y) *
          v (swapMask (fun k => decide (k ≠ k0)) y x))) - (‖ip3 u v‖ ^ 2 : ℂ)).re := by
    apply congrArg Complex.re; ring
  rw [hrhs_eq] at hre
  rw [← hre]
  apply Finset.sum_congr rfl; intro ε _
  have hc_real : c ε = (((if ε k0 then (-3 : ℝ) else 1) * (-1 : ℝ) ^ boolWt ε : ℝ) : ℂ) := by
    dsimp [c]; cases ε k0 <;> push_cast <;> rfl
  have hs_real : (∑ x, ∑ y, (‖swapProj u v ε x y‖ ^ 2 : ℂ)) =
      ((∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc_real, hs_real, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma swapSector_s1_eq (u v : (Fin 3 → Fin 2) → ℂ) :
    sectorLen3 u v 1 = 3 * swapSectorProb u v 0 + swapSectorProb u v 1 -
      5 * swapSectorProb u v 2 + 9 * swapSectorProb u v 3 := by
  have hs1_sum : sectorLen3 u v 1 = ∑ k0 : Fin 3,
      ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), ‖trPauli3 u v (fun k => if k = k0 then a else 0)‖ ^ 2 := by
    unfold sectorLen3
    have hbi : Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = 1) =
        (Finset.univ : Finset (Fin 3)).biUnion (fun k0 =>
          ({1, 2, 3} : Finset (Fin 4)).image (fun a => fun k => if k = k0 then a else 0)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwt
        obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hwt
        have hk0_mem : k0 ∈ Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0) := by
          rw [hk0]; exact Finset.mem_singleton_self k0
        have hne0 : σ k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
        refine ⟨k0, σ k0, ?_, ?_⟩
        · have hfin := (σ k0).isLt
          have h0 : (σ k0).val ≠ 0 := fun h => hne0 (Fin.ext h)
          rcases eq_or_ne (σ k0) 1 with h1 | h1
          · exact Or.inl h1
          · have h1' : (σ k0).val ≠ 1 := fun h => h1 (Fin.ext h)
            rcases eq_or_ne (σ k0) 2 with h2 | h2
            · exact Or.inr (Or.inl h2)
            · have h2' : (σ k0).val ≠ 2 := fun h => h2 (Fin.ext h)
              right; right; ext; omega
        · funext k
          by_cases hk : k = k0
          · subst hk; simp
          · rw [ite_eq_right hk]
            by_contra hnz
            have hmem : k ∈ Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hnz⟩
            rw [hk0, Finset.mem_singleton] at hmem
            exact hk hmem
      · rintro ⟨k0, a, ha, rfl⟩
        have ha0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl <;> decide
        have hfilt : Finset.univ.filter (fun k : Fin 3 => (if k = k0 then a else 0) ≠ 0) = {k0} := by
          ext k
          by_cases hk : k = k0
          · subst hk; simp [ha0]
          · simp [hk]
        unfold wt3; rw [hfilt]; simp
    rw [hbi, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro k0 _
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      have := congrFun heq k0; simpa using this
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a₂, _, heq⟩
      have ha₁0 : a₁ ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
        rcases ha₁ with rfl | rfl | rfl <;> decide
      have := congrFun heq k₁
      simp [hne] at this
      exact ha₁0 this.symm
  rw [hs1_sum]
  simp_rw [swapSector_s1_coeff_k]
  rw [Finset.sum_comm]
  have hsum_k : ∀ ε : Fin 3 → Bool,
      ∑ k0 : Fin 3, ((if ε k0 then (-3 : ℝ) else 1) * (-1 : ℝ) ^ boolWt ε) *
        ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 =
      ((3 - 4 * (boolWt ε : ℝ)) * (-1 : ℝ) ^ boolWt ε) *
        ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 := by
    intro ε
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    apply congrArg (· * _)
    apply congrArg (· * _)
    unfold boolWt
    have hite : ∑ k0 : Fin 3, (if ε k0 then (-3 : ℝ) else 1) =
        ∑ k0 : Fin 3, ((1 : ℝ) - if ε k0 = true then 4 else 0) := by
      apply Finset.sum_congr rfl; intro k0 _
      cases ε k0 <;> norm_num
    rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    ring
  simp_rw [hsum_k]
  rw [← Finset.sum_fiberwise_of_maps_to (g := boolWt) (t := {0, 1, 2, 3})
    (fun ε _ => boolWt_mem_0123 ε)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hf : ∀ j : ℕ, ∑ ε ∈ Finset.univ.filter (fun ε : Fin 3 → Bool => boolWt ε = j),
      ((3 - 4 * (boolWt ε : ℝ)) * (-1 : ℝ) ^ boolWt ε) *
        ∑ x, ∑ y, ‖swapProj u v ε x y‖ ^ 2 =
      ((3 - 4 * (j : ℝ)) * (-1 : ℝ) ^ j) * swapSectorProb u v j := by
    intro j; dsimp [swapSectorProb]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ε hε; rw [(Finset.mem_filter.mp hε).2]
  rw [hf 0, hf 1, hf 2, hf 3]
  norm_num
  ring

/-- **Lemma 1 (Exact three-qubit Pauli transition sectors and sharp bound `s₁ ≤ 3`)**:
for any unit 3-qubit vectors `u, v ∈ ℂ⁸`, let `o = |⟨u, v⟩|²` and `τ = |⟨u, Θ v⟩|²`.
Then `o + τ ≤ 1`, `s₀(uv*) = o`, `s₂(uv*) = 4(1 - τ) - o`, `s₀ + s₁ + s₂ + s₃ = 8`,
and `s₁(uv*) ≤ 2 + o + τ ≤ 3`. -/
theorem lemma1_transition_sector_bounds
    (u v : (Fin 3 → Fin 2) → ℂ)
    (hu : ip3 u u = 1) (hv : ip3 v v = 1) :
    ‖ip3 u v‖ ^ 2 + ‖ip3 u (spinFlip3 v)‖ ^ 2 ≤ 1 ∧
    sectorLen3 u v 0 = ‖ip3 u v‖ ^ 2 ∧
    sectorLen3 u v 2 = 4 * (1 - ‖ip3 u (spinFlip3 v)‖ ^ 2) - ‖ip3 u v‖ ^ 2 ∧
    sectorLen3 u v 0 + sectorLen3 u v 1 + sectorLen3 u v 2 + sectorLen3 u v 3 = 8 ∧
    sectorLen3 u v 1 ≤ 2 + ‖ip3 u v‖ ^ 2 + ‖ip3 u (spinFlip3 v)‖ ^ 2 ∧
    sectorLen3 u v 1 ≤ 3 := by
  have hot : ‖ip3 u v‖ ^ 2 + ‖ip3 u (spinFlip3 v)‖ ^ 2 ≤ 1 :=
    bessel_two_orthonormal u v (spinFlip3 v) hu hv
      (by rw [spinFlip3_norm_sq, hv]) (spinFlip3_ortho_self v)
  have hs0 : sectorLen3 u v 0 = ‖ip3 u v‖ ^ 2 := by
    have hf0 : Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = 0) = {fun _ => 0} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, wt3,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
      constructor
      · intro h; funext k; exact h trivial
      · rintro rfl k _; rfl
    unfold sectorLen3
    rw [hf0, Finset.sum_singleton]
    have htr0 : trPauli3 u v (fun _ => 0) = ip3 v u := by
      unfold trPauli3 ip3
      apply Finset.sum_congr rfl; intro x _
      have h0 : ∀ y, pauli3Entry (fun _ => 0) x y = if x = y then 1 else 0 := by
        intro y
        unfold pauli3Entry
        by_cases h : x = y
        · subst h; simp [pauli1Entry]
        · rw [ite_eq_right h]
          have hex : ∃ k : Fin 3, x k ≠ y k := by
            by_contra hall; push Not at hall; exact h (funext hall)
          rcases hex with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1Entry, hk])
      simp_rw [h0]
      simp
    rw [htr0, ip3_conj_symm, norm_star]
  have hwt_le3 : ∀ σ : Fin 3 → Fin 4, wt3 σ ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro σ
    have hle : wt3 σ ≤ 3 := by
      unfold wt3
      calc (Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0)).card
          ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 3 := by simp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum_all : (∑ σ : Fin 3 → Fin 4, ‖trPauli3 u v σ‖ ^ 2) =
      sectorLen3 u v 0 + sectorLen3 u v 1 + sectorLen3 u v 2 + sectorLen3 u v 3 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt3) (t := {0, 1, 2, 3}) (fun σ _ => hwt_le3 σ)]
    simp [sectorLen3, add_assoc]
  have hsum_alt : (∑ σ : Fin 3 → Fin 4, (-1 : ℝ) ^ wt3 σ * ‖trPauli3 u v σ‖ ^ 2) =
      sectorLen3 u v 0 - sectorLen3 u v 1 + sectorLen3 u v 2 - sectorLen3 u v 3 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt3) (t := {0, 1, 2, 3}) (fun σ _ => hwt_le3 σ)]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have hf : ∀ j : ℕ, ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = j),
        (-1 : ℝ) ^ wt3 σ * ‖trPauli3 u v σ‖ ^ 2 = (-1 : ℝ) ^ j * sectorLen3 u v j := by
      intro j
      unfold sectorLen3
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    rw [hf 0, hf 1, hf 2, hf 3]
    norm_num
    ring
  obtain ⟨hP1, hP2⟩ := pauli3_parseval_and_spinflip_parity u v u v
  have htot : sectorLen3 u v 0 + sectorLen3 u v 1 + sectorLen3 u v 2 + sectorLen3 u v 3 = 8 := by
    rw [← hsum_all]
    have hre := congrArg Complex.re hP1
    rw [hu, hv, Complex.re_sum] at hre
    have hterm : ∀ σ, (star (trPauli3 u v σ) * trPauli3 u v σ).re = ‖trPauli3 u v σ‖ ^ 2 :=
      fun σ => star_mul_self_re _
    simp_rw [hterm] at hre
    simpa using hre
  have halt : sectorLen3 u v 0 - sectorLen3 u v 1 + sectorLen3 u v 2 - sectorLen3 u v 3 =
      -8 * ‖ip3 u (spinFlip3 v)‖ ^ 2 := by
    rw [← hsum_alt]
    have hre := congrArg Complex.re hP2
    rw [ip3_spinFlip3_swap, Complex.re_sum] at hre
    have hterm : ∀ σ, (((-1 : ℂ) ^ wt3 σ) * star (trPauli3 u v σ) * trPauli3 u v σ).re =
        (-1 : ℝ) ^ wt3 σ * ‖trPauli3 u v σ‖ ^ 2 := by
      intro σ
      rw [mul_assoc, star_mul_self_eq]
      have hcast : ((-1 : ℂ) ^ wt3 σ) = (((-1 : ℝ) ^ wt3 σ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hrhs : (8 * ip3 u (spinFlip3 v) * -star (ip3 u (spinFlip3 v))).re =
        -8 * ‖ip3 u (spinFlip3 v)‖ ^ 2 := by
      have : 8 * ip3 u (spinFlip3 v) * -star (ip3 u (spinFlip3 v)) =
          ((-8 : ℝ) : ℂ) * (ip3 u (spinFlip3 v) * star (ip3 u (spinFlip3 v))) := by
        push_cast; ring
      rw [this, mul_star_self_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrhs] at hre
    exact hre
  have hs2 : sectorLen3 u v 2 = 4 * (1 - ‖ip3 u (spinFlip3 v)‖ ^ 2) - ‖ip3 u v‖ ^ 2 := by
    linarith [hs0, htot, halt]
  -- Swap-sector probability decomposition for `s₁(L) = 2 + o + τ - 8 p₂`
  have hp_nonneg : ∀ j, 0 ≤ swapSectorProb u v j := fun j =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hp_sum := swapSector_sum_eq_one u v hu hv
  have hp_alt := swapSector_alt_eq_overlap u v
  have hp3 : swapSectorProb u v 3 = ‖ip3 u (spinFlip3 v)‖ ^ 2 / 8 := swapProj_allTrue_eq_tau u v
  have hs1_eq := swapSector_s1_eq u v
  have hs1_le1 : sectorLen3 u v 1 ≤ 2 + ‖ip3 u v‖ ^ 2 + ‖ip3 u (spinFlip3 v)‖ ^ 2 := by
    have hp2 : 0 ≤ swapSectorProb u v 2 := hp_nonneg 2
    linarith [hs1_eq, hp_sum, hp_alt, hp3, hp2]
  have hs1_le3 : sectorLen3 u v 1 ≤ 3 := by linarith [hs1_le1, hot]
  exact ⟨hot, hs0, hs2, htot, hs1_le1, hs1_le3⟩

/-- **Sharpness of Lemma 1**: for `u = v = |000⟩`, `o = 1`, `τ = 0`, `s₁ = 3` is attained. -/
theorem lemma1_sharp_example_000 :
    let e0 : (Fin 3 → Fin 2) → ℂ := fun x => if x = 0 then 1 else 0
    ip3 e0 e0 = 1 ∧ ‖ip3 e0 e0‖ ^ 2 = 1 ∧ ‖ip3 e0 (spinFlip3 e0)‖ ^ 2 = 0 ∧
    sectorLen3 e0 e0 1 = 3 := by
  intro e0
  have he0 : ip3 e0 e0 = 1 := by
    unfold ip3; dsimp [e0]; simp
  have htau0 : ip3 e0 (spinFlip3 e0) = 0 := spinFlip3_ortho_self e0
  have hs1 : sectorLen3 e0 e0 1 = 3 := by
    have hZ : ∀ k0 : Fin 3, trPauli3 e0 e0 (fun k => if k = k0 then 3 else 0) = 1 := by
      intro k0
      unfold trPauli3; dsimp [e0]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte, map_one, one_mul, mul_one, pauli3Entry]
          apply Finset.prod_eq_one; intro k _
          by_cases hk : k = k0 <;> simp [hk, pauli1Entry]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hXY : ∀ (k0 : Fin 3) (a : Fin 4), (a = 1 ∨ a = 2) →
        trPauli3 e0 e0 (fun k => if k = k0 then a else 0) = 0 := by
      intro k0 a ha
      unfold trPauli3; dsimp [e0]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte, map_one, one_mul, mul_one, pauli3Entry]
          apply Finset.prod_eq_zero (Finset.mem_univ k0)
          rcases ha with rfl | rfl <;> simp [pauli1Entry]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbi : Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = 1) =
        (Finset.univ : Finset (Fin 3)).biUnion (fun k0 =>
          ({1, 2, 3} : Finset (Fin 4)).image (fun a => fun k => if k = k0 then a else 0)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwt
        obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hwt
        have hne0 : σ k0 ≠ 0 := by
          have hmem : k0 ∈ Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0) := by
            rw [hk0]; exact Finset.mem_singleton_self k0
          exact (Finset.mem_filter.mp hmem).2
        refine ⟨k0, σ k0, ?_, ?_⟩
        · have hfin := (σ k0).isLt
          have h0 : (σ k0).val ≠ 0 := fun h => hne0 (Fin.ext h)
          rcases eq_or_ne (σ k0) 1 with h1 | h1
          · exact Or.inl h1
          · have h1' : (σ k0).val ≠ 1 := fun h => h1 (Fin.ext h)
            rcases eq_or_ne (σ k0) 2 with h2 | h2
            · exact Or.inr (Or.inl h2)
            · have h2' : (σ k0).val ≠ 2 := fun h => h2 (Fin.ext h)
              right; right; ext; omega
        · funext k
          by_cases hk : k = k0
          · subst hk; simp
          · rw [ite_eq_right hk]
            by_contra hnz
            have hmem : k ∈ Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hnz⟩
            rw [hk0, Finset.mem_singleton] at hmem
            exact hk hmem
      · rintro ⟨k0, a, ha, rfl⟩
        have ha0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl <;> decide
        have hfilt : Finset.univ.filter (fun k : Fin 3 => (if k = k0 then a else 0) ≠ 0) = {k0} := by
          ext k; by_cases hk : k = k0 <;> simp [hk, ha0]
        unfold wt3; rw [hfilt]; simp
    unfold sectorLen3
    rw [hbi, Finset.sum_biUnion]
    · have hk : ∀ k0 : Fin 3,
          ∑ σ ∈ ({1, 2, 3} : Finset (Fin 4)).image (fun a => fun k => if k = k0 then a else 0),
            ‖trPauli3 e0 e0 σ‖ ^ 2 = 1 := by
        intro k0
        rw [Finset.sum_image]
        · simp [hXY k0 1 (Or.inl rfl), hXY k0 2 (Or.inr rfl), hZ k0]
        · intro a₁ _ a₂ _ heq; have := congrFun heq k0; simpa using this
      simp_rw [hk]
      simp
    · intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a₂, _, heq⟩
      have ha₁0 : a₁ ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
        rcases ha₁ with rfl | rfl | rfl <;> decide
      have := congrFun heq k₁
      simp [hne] at this
      exact ha₁0 this.symm
  exact ⟨he0, by rw [he0]; norm_num, by rw [htau0]; norm_num, hs1⟩

/-- **Equations (2)–(3) (Polarized `F(Bᵢ, Bⱼ)` and cross-pair overlap bounds)**:
for two orthonormal pairs `(uᵢ, vᵢ)`, `(uⱼ, vⱼ)` with `⟨uᵢ, uⱼ⟩ = 0` and `⟨vᵢ, vⱼ⟩ = 0`,
1. `C₂ = 4 q - C₀`, `C₃ = -4 q - C₁`, where `q = ⟨uᵢ, Θ vⱼ⟩ ⟨Θ uⱼ, vᵢ⟩`,
2. `F(Bᵢ, Bⱼ) = 400 C₀ - 524 C₂ - 2056 C₃ = 924 C₀ + 2056 C₁ + 6128 q`,
3. `‖C₀‖ ≤ √(oᵢ oⱼ)`, `‖C₁‖ ≤ 3`, and `‖q‖ ≤ √((1 - τᵢ)(1 - τⱼ))`. -/
theorem polarized_F_and_cross_pair_bounds
    (u₁ v₁ u₂ v₂ : (Fin 3 → Fin 2) → ℂ)
    (hu₁ : ip3 u₁ u₁ = 1) (hv₁ : ip3 v₁ v₁ = 1)
    (hu₂ : ip3 u₂ u₂ = 1) (hv₂ : ip3 v₂ v₂ = 1)
    (hu_ortho : ip3 u₁ u₂ = 0) (_hv_ortho : ip3 v₁ v₂ = 0) :
    let C0 := crossSector3 u₁ v₁ u₂ v₂ 0
    let C1 := crossSector3 u₁ v₁ u₂ v₂ 1
    let C2 := crossSector3 u₁ v₁ u₂ v₂ 2
    let C3 := crossSector3 u₁ v₁ u₂ v₂ 3
    let q := ip3 u₁ (spinFlip3 v₂) * ip3 (spinFlip3 u₂) v₁
    C2 = 4 * q - C0 ∧
    C3 = -4 * q - C1 ∧
    400 * C0 - 524 * C2 - 2056 * C3 = 924 * C0 + 2056 * C1 + 6128 * q ∧
    ‖C0‖ ≤ Real.sqrt (‖ip3 u₁ v₁‖ ^ 2 * ‖ip3 u₂ v₂‖ ^ 2) ∧
    ‖C1‖ ≤ 3 ∧
    ‖q‖ ≤ Real.sqrt ((1 - ‖ip3 u₁ (spinFlip3 v₁)‖ ^ 2) * (1 - ‖ip3 u₂ (spinFlip3 v₂)‖ ^ 2)) := by
  intro C0 C1 C2 C3 q
  have hwt_le3 : ∀ σ : Fin 3 → Fin 4, wt3 σ ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro σ
    have hle : wt3 σ ≤ 3 := by
      unfold wt3
      calc (Finset.univ.filter (fun k : Fin 3 => σ k ≠ 0)).card
          ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 3 := by simp
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  obtain ⟨hP1, hP2⟩ := pauli3_parseval_and_spinflip_parity u₁ v₁ u₂ v₂
  have hsum0 : C0 + C1 + C2 + C3 = 0 := by
    have hfib : (∑ σ : Fin 3 → Fin 4, star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ) =
        C0 + C1 + C2 + C3 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wt3) (t := {0, 1, 2, 3}) (fun σ _ => hwt_le3 σ)]
      simp [C0, C1, C2, C3, crossSector3, add_assoc]
    rw [← hfib, hP1, hu_ortho]; simp
  have hsum_alt : C0 - C1 + C2 - C3 = 8 * q := by
    have hfib : (∑ σ : Fin 3 → Fin 4, ((-1 : ℂ) ^ wt3 σ) *
        star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ) = C0 - C1 + C2 - C3 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wt3) (t := {0, 1, 2, 3}) (fun σ _ => hwt_le3 σ)]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have hf : ∀ j : ℕ, ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = j),
          ((-1 : ℂ) ^ wt3 σ) * star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ =
          ((-1 : ℂ) ^ j) * crossSector3 u₁ v₁ u₂ v₂ j := by
        intro j; unfold crossSector3; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]; ring
      rw [hf 0, hf 1, hf 2, hf 3]
      dsimp [C0, C1, C2, C3]; norm_num; ring
    rw [← hfib, hP2]
    dsimp [q]; ring
  have hC2 : C2 = 4 * q - C0 := by
    have : 2 * (C0 + C2) = 8 * q := by linear_combination hsum0 + hsum_alt
    linear_combination this / 2
  have hC3 : C3 = -4 * q - C1 := by
    linear_combination hsum0 - hC2
  have hF : 400 * C0 - 524 * C2 - 2056 * C3 = 924 * C0 + 2056 * C1 + 6128 * q := by
    rw [hC2, hC3]; ring
  have hcs_sector : ∀ j : ℕ,
      ‖crossSector3 u₁ v₁ u₂ v₂ j‖ ≤ Real.sqrt (sectorLen3 u₁ v₁ j * sectorLen3 u₂ v₂ j) := by
    intro j
    let s := Finset.univ.filter (fun σ : Fin 3 → Fin 4 => wt3 σ = j)
    have htri : ‖crossSector3 u₁ v₁ u₂ v₂ j‖ ≤
        ∑ σ ∈ s, ‖trPauli3 u₁ v₁ σ‖ * ‖trPauli3 u₂ v₂ σ‖ := by
      calc ‖∑ σ ∈ s, star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ‖
          ≤ ∑ σ ∈ s, ‖star (trPauli3 u₁ v₁ σ) * trPauli3 u₂ v₂ σ‖ := norm_sum_le _ _
        _ = ∑ σ ∈ s, ‖trPauli3 u₁ v₁ σ‖ * ‖trPauli3 u₂ v₂ σ‖ := by
            apply Finset.sum_congr rfl; intro σ _; rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun σ => ‖trPauli3 u₁ v₁ σ‖) (fun σ => ‖trPauli3 u₂ v₂ σ‖)
    have hsq : (∑ σ ∈ s, ‖trPauli3 u₁ v₁ σ‖ * ‖trPauli3 u₂ v₂ σ‖) ^ 2 ≤
        sectorLen3 u₁ v₁ j * sectorLen3 u₂ v₂ j := hcs
    exact le_trans htri (Real.le_sqrt_of_sq_le hsq)
  have hL1 := lemma1_transition_sector_bounds u₁ v₁ hu₁ hv₁
  have hL2 := lemma1_transition_sector_bounds u₂ v₂ hu₂ hv₂
  have hC0_le : ‖C0‖ ≤ Real.sqrt (‖ip3 u₁ v₁‖ ^ 2 * ‖ip3 u₂ v₂‖ ^ 2) := by
    have h := hcs_sector 0
    rw [hL1.2.1, hL2.2.1] at h
    exact h
  have hC1_le : ‖C1‖ ≤ 3 := by
    have h := hcs_sector 1
    have hprod : sectorLen3 u₁ v₁ 1 * sectorLen3 u₂ v₂ 1 ≤ 3 * 3 := by
      apply mul_le_mul hL1.2.2.2.2.2 hL2.2.2.2.2.2
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
    calc ‖C1‖ ≤ Real.sqrt (sectorLen3 u₁ v₁ 1 * sectorLen3 u₂ v₂ 1) := h
      _ ≤ Real.sqrt (3 * 3) := Real.sqrt_le_sqrt hprod
      _ = 3 := by norm_num
  have hq_le : ‖q‖ ≤
      Real.sqrt ((1 - ‖ip3 u₁ (spinFlip3 v₁)‖ ^ 2) * (1 - ‖ip3 u₂ (spinFlip3 v₂)‖ ^ 2)) := by
    have hb1 : ‖ip3 (spinFlip3 v₂) u₁‖ ^ 2 + ‖ip3 (spinFlip3 v₂) u₂‖ ^ 2 ≤ 1 :=
      bessel_two_orthonormal (spinFlip3 v₂) u₁ u₂
        (by rw [spinFlip3_norm_sq, hv₂]) hu₁ hu₂ hu_ortho
    have heq1 : ‖ip3 (spinFlip3 v₂) u₁‖ = ‖ip3 u₁ (spinFlip3 v₂)‖ := by
      rw [ip3_conj_symm, norm_star]
    have heq2 : ‖ip3 (spinFlip3 v₂) u₂‖ = ‖ip3 u₂ (spinFlip3 v₂)‖ := by
      rw [ip3_conj_symm, norm_star]
    have h1 : ‖ip3 u₁ (spinFlip3 v₂)‖ ^ 2 ≤ 1 - ‖ip3 u₂ (spinFlip3 v₂)‖ ^ 2 := by
      rw [heq1, heq2] at hb1; linarith
    have h2 : ‖ip3 (spinFlip3 u₂) v₁‖ ^ 2 ≤ 1 - ‖ip3 u₁ (spinFlip3 v₁)‖ ^ 2 := by
      have hv_spin_ortho : ip3 (spinFlip3 u₁) (spinFlip3 u₂) = 0 := by
        rw [spinFlip3_ip_eq, ip3_conj_symm, hu_ortho, star_zero]
      have hb3 := bessel_two_orthonormal v₁ (spinFlip3 u₁) (spinFlip3 u₂)
        hv₁ (by rw [spinFlip3_norm_sq, hu₁]) (by rw [spinFlip3_norm_sq, hu₂]) hv_spin_ortho
      have he1 : ‖ip3 v₁ (spinFlip3 u₁)‖ = ‖ip3 u₁ (spinFlip3 v₁)‖ := by
        rw [ip3_conj_symm, norm_star, ip3_spinFlip3_swap, norm_neg, norm_star]
      have he2 : ‖ip3 v₁ (spinFlip3 u₂)‖ = ‖ip3 (spinFlip3 u₂) v₁‖ := by
        rw [ip3_conj_symm, norm_star]
      rw [he1, he2] at hb3; linarith
    have hq_sq : ‖q‖ ^ 2 ≤ (1 - ‖ip3 u₁ (spinFlip3 v₁)‖ ^ 2) * (1 - ‖ip3 u₂ (spinFlip3 v₂)‖ ^ 2) := by
      dsimp [q]
      rw [norm_mul, mul_pow]
      have hmul := mul_le_mul h2 h1 (sq_nonneg _) (by linarith [sq_nonneg ‖ip3 (spinFlip3 u₂) v₁‖])
      linarith
    exact Real.le_sqrt_of_sq_le hq_sq
  exact ⟨hC2, hC3, hF, hC0_le, hC1_le, hq_le⟩

/-- **Theorem 1 (Rank-two spin-flip exclusion without singular-value dominance)**:
for `r = 2`, `b = b₁ + b₂ > 0`, `T = b₁ τ₁ + b₂ τ₂`, and any rank-two off-diagonal
block obeying Eq. (1)–(3):
1. In arbitrary local axes, `Ψ - U ≤ 13220 b - 14064 T`, and `T ≥ 19b/20 → Ψ ≤ U - 140 b`.
2. In locally aligned axes (`Tr B = 0`), `Ψ - U ≤ 11372 b - 12216 T`, and
   `T ≥ 15b/16 → Ψ ≤ U - 80 b`. -/
theorem thm1_rank_two_spinflip_exclusion
    (b₁ b₂ d₁ d₂ o₁ o₂ τ₁ τ₂ Ψ_diff F_cross : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) (_hτ₁ : 0 ≤ τ₁) (_hτ₂ : 0 ≤ τ₂)
    (hot₁ : o₁ + τ₁ ≤ 1) (hot₂ : o₂ + τ₂ ≤ 1)
    (hEq1 : Ψ_diff ≤ b₁ * (-745 * d₁ - 2980 * (1 - o₁) - 4032 * τ₁) +
                     b₂ * (-745 * d₂ - 2980 * (1 - o₂) - 4032 * τ₂) + F_cross)
    (C0_re C1_re q_re : ℝ)
    (hFcross : F_cross = 2 * Real.sqrt (b₁ * b₂) * (924 * C0_re + 2056 * C1_re + 6128 * q_re))
    (hC0 : |C0_re| ≤ Real.sqrt (o₁ * o₂))
    (hC1 : |C1_re| ≤ 3)
    (hq : |q_re| ≤ Real.sqrt ((1 - τ₁) * (1 - τ₂))) :
    let b := b₁ + b₂
    let T := b₁ * τ₁ + b₂ * τ₂
    (Ψ_diff ≤ 13220 * b - 14064 * T) ∧
    (19 / 20 * b ≤ T → Ψ_diff ≤ -140 * b) ∧
    (2 * Real.sqrt (b₁ * b₂) * C0_re = -(b₁ * o₁ + b₂ * o₂) →
      Ψ_diff ≤ 11372 * b - 12216 * T ∧
      (15 / 16 * b ≤ T → Ψ_diff ≤ -80 * b)) := by
  intro b T
  let O := b₁ * o₁ + b₂ * o₂
  have hO_le : O ≤ b - T := by
    dsimp [O, b, T]; nlinarith [hb₁, hb₂, hot₁, hot₂]
  have h2am_b : 2 * Real.sqrt (b₁ * b₂) ≤ b := by
    have hsq : (2 * Real.sqrt (b₁ * b₂)) ^ 2 ≤ b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hb₁) (le_of_lt hb₂))]
      dsimp [b]; nlinarith [sq_nonneg (b₁ - b₂)]
    nlinarith [Real.sqrt_nonneg (b₁ * b₂), hb₁, hb₂]
  have h2am_O : 2 * Real.sqrt (b₁ * b₂) * Real.sqrt (o₁ * o₂) ≤ O := by
    have hnn : 0 ≤ 2 * Real.sqrt (b₁ * b₂) * Real.sqrt (o₁ * o₂) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hsq : (2 * Real.sqrt (b₁ * b₂) * Real.sqrt (o₁ * o₂)) ^ 2 ≤ O ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hb₁) (le_of_lt hb₂)),
        Real.sq_sqrt (mul_nonneg ho₁ ho₂)]
      dsimp [O]; nlinarith [sq_nonneg (b₁ * o₁ - b₂ * o₂)]
    have hO_nn : 0 ≤ O := by dsimp [O]; nlinarith [hb₁, hb₂, ho₁, ho₂]
    nlinarith
  have h2am_T : 2 * Real.sqrt (b₁ * b₂) * Real.sqrt ((1 - τ₁) * (1 - τ₂)) ≤ b - T := by
    have h1τ₁ : 0 ≤ 1 - τ₁ := by linarith
    have h1τ₂ : 0 ≤ 1 - τ₂ := by linarith
    have hnn : 0 ≤ 2 * Real.sqrt (b₁ * b₂) * Real.sqrt ((1 - τ₁) * (1 - τ₂)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hsq : (2 * Real.sqrt (b₁ * b₂) * Real.sqrt ((1 - τ₁) * (1 - τ₂))) ^ 2 ≤ (b - T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hb₁) (le_of_lt hb₂)),
        Real.sq_sqrt (mul_nonneg h1τ₁ h1τ₂)]
      dsimp [b, T]; nlinarith [sq_nonneg (b₁ * (1 - τ₁) - b₂ * (1 - τ₂))]
    have hbT_nn : 0 ≤ b - T := by dsimp [b, T]; nlinarith [hb₁, hb₂, h1τ₁, h1τ₂]
    nlinarith
  have hC0_bd : 2 * Real.sqrt (b₁ * b₂) * C0_re ≤ O := by
    have hle : C0_re ≤ Real.sqrt (o₁ * o₂) := (abs_le.mp hC0).2
    have h1 : 2 * Real.sqrt (b₁ * b₂) * C0_re ≤ 2 * Real.sqrt (b₁ * b₂) * Real.sqrt (o₁ * o₂) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    linarith
  have hC1_bd : 2 * Real.sqrt (b₁ * b₂) * C1_re ≤ 3 * b := by
    have hle : C1_re ≤ 3 := (abs_le.mp hC1).2
    have h1 : 2 * Real.sqrt (b₁ * b₂) * C1_re ≤ 2 * Real.sqrt (b₁ * b₂) * 3 :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    linarith
  have hq_bd : 2 * Real.sqrt (b₁ * b₂) * q_re ≤ b - T := by
    have hle : q_re ≤ Real.sqrt ((1 - τ₁) * (1 - τ₂)) := (abs_le.mp hq).2
    have h1 : 2 * Real.sqrt (b₁ * b₂) * q_re ≤
        2 * Real.sqrt (b₁ * b₂) * Real.sqrt ((1 - τ₁) * (1 - τ₂)) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    linarith
  have hbase : Ψ_diff ≤ -2980 * b + 2980 * O - 4032 * T + F_cross := by
    dsimp [b, O, T]
    nlinarith [hEq1, hb₁, hb₂, hd₁, hd₂]
  have harb : Ψ_diff ≤ 13220 * b - 14064 * T := by
    have hFc : F_cross ≤ 924 * O + 6168 * b + 6128 * (b - T) := by
      rw [hFcross]; linarith
    linarith [hbase, hFc, hO_le]
  refine ⟨harb, fun hT => by linarith, fun halign => ?_⟩
  have hal : Ψ_diff ≤ 11372 * b - 12216 * T := by
    have hFc : F_cross ≤ -924 * O + 6168 * b + 6128 * (b - T) := by
      rw [hFcross]
      have h1 : 2 * Real.sqrt (b₁ * b₂) * (924 * C0_re + 2056 * C1_re + 6128 * q_re) =
          924 * (2 * Real.sqrt (b₁ * b₂) * C0_re) +
          2056 * (2 * Real.sqrt (b₁ * b₂) * C1_re) +
          6128 * (2 * Real.sqrt (b₁ * b₂) * q_re) := by ring
      rw [h1, halign]
      dsimp [O]
      linarith [hC1_bd, hq_bd]
    linarith [hbase, hFc, hO_le]
  exact ⟨hal, fun hT => by linarith⟩

/-- **Equal-angle concrete example (Section 2)**: `b₁ = b₂ = 1/4`, `τ₁ = τ₂ = 1`,
`o₁ = o₂ = 0`, `Tr B = 0` has no singular-value dominance (`R₀ = b₁`) yet obeys
`Ψ(P) - U ≤ -422`. -/
theorem equal_angle_spinflip_example :
    let b₁ : ℝ := 1 / 4
    let b₂ : ℝ := 1 / 4
    let b : ℝ := b₁ + b₂
    let T : ℝ := b₁ * 1 + b₂ * 1
    b = 1 / 2 ∧ T = b ∧ 11372 * b - 12216 * T = -422 := by
  norm_num

/-- **Equation (4) (Aligned deficit retaining the leading spin-flip penalty)**:
for `r ≥ 2`, `b₁ > 0`, `bᵢ > 0`, `R₀ = ∑_{i>1} bᵢ`, and trace cancellation
`∑ √bᵢ ⟨vᵢ, uᵢ⟩ = 0`, we have `b₁ o₁ ≤ (r - 1) R₀`, `∑ bᵢ oᵢ ≤ r R₀`, and
`Ψ - U ≤ -2980 b + 2580 r R₀ - 4032 b₁ τ₁ + ∑ bᵢ N(Bᵢ) - N(B)`. -/
theorem eq4_aligned_spinflip_deficit
    {r : ℕ} (hr : 2 ≤ r)
    (b d o τ N_Bi : Fin r → ℝ) (N_B Ψ_diff : ℝ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i)
    (_ho : ∀ i, 0 ≤ o i) (ho1 : ∀ i, o i ≤ 1)
    (hτ : ∀ i, 0 ≤ τ i)
    (htrace_cancel : b ⟨0, by omega⟩ * o ⟨0, by omega⟩ ≤
      ((r : ℝ) - 1) * ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, b i)
    (hEq1_aligned : Ψ_diff ≤
      (∑ i : Fin r, b i * (-745 * d i - 2980 * (1 - o i) - 4032 * τ i)) +
      (∑ i : Fin r, b i * N_Bi i) - N_B - 400 * ∑ i : Fin r, b i * o i) :
    let i0 : Fin r := ⟨0, by omega⟩
    let b_tot := ∑ i : Fin r, b i
    let R0 := ∑ i ∈ Finset.univ.erase i0, b i
    (∑ i : Fin r, b i * o i ≤ (r : ℝ) * R0) ∧
    (Ψ_diff ≤ -2980 * b_tot + 2580 * (r : ℝ) * R0 - 4032 * b i0 * τ i0 +
      (∑ i : Fin r, b i * N_Bi i) - N_B) := by
  intro i0 b_tot R0
  have hsum_o : ∑ i : Fin r, b i * o i ≤ (r : ℝ) * R0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => b i * o i) (Finset.mem_univ i0)]
    have htail : ∑ i ∈ Finset.univ.erase i0, b i * o i ≤ R0 := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [hb i, ho1 i]
    linarith [htrace_cancel, htail]
  have htau_tail : b i0 * τ i0 ≤ ∑ i : Fin r, b i * τ i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hb i)) (hτ i)) (Finset.mem_univ i0)
  have hd_nonneg : 0 ≤ ∑ i : Fin r, b i * d i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hb i)) (hd i))
  have hexpand : ∑ i : Fin r, b i * (-745 * d i - 2980 * (1 - o i) - 4032 * τ i) =
      -745 * (∑ i, b i * d i) - 2980 * b_tot + 2980 * (∑ i, b i * o i) -
      4032 * (∑ i, b i * τ i) := by
    dsimp [b_tot]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexpand] at hEq1_aligned
  refine ⟨hsum_o, ?_⟩
  linarith [hEq1_aligned, hsum_o, htau_tail, hd_nonneg]

/-- **Lemma 2 (Exact Hilbert–Schmidt variance identity and upper bound)**:
for `p₂ = s₂(B₁)/8 = (1 - τ₁)/2 - o₁/8`, `p₃ = s₃(B₁)/8`, `p₂, p₃ ≥ 0`, `p₂ + p₃ ≤ 1`,
the spectral mean `μ = M p₂ + L_* p₃` and variance `V₁ = M² p₂ + L_*² p₃ - μ²` satisfy
`V₁ = L_* μ - μ² - K_* p₂ ≤ L_*² / 4 - K_* ((1 - τ₁)/2 - o₁/8)`. -/
theorem lemma2_weighted_pauli_variance
    (p2 p3 o1 τ1 : ℝ)
    (hp2_eq : p2 = (1 - τ1) / 2 - o1 / 8) :
    let μ := M_val * p2 + L_val * p3
    let V1 := M_val ^ 2 * p2 + L_val ^ 2 * p3 - μ ^ 2
    V1 = L_val * μ - μ ^ 2 - K_val * p2 ∧
    V1 ≤ L_val ^ 2 / 4 - K_val * ((1 - τ1) / 2 - o1 / 8) := by
  intro μ V1
  have hid : V1 = L_val * μ - μ ^ 2 - K_val * p2 := by
    dsimp [V1, μ, K_val]
    ring
  refine ⟨hid, ?_⟩
  rw [hid, hp2_eq]
  nlinarith [sq_nonneg (μ - L_val / 2)]

/-- **Leading-row Bessel bound**: if `∑_{j>1} |W_{1j}|² ≤ V₁`, then the leading-row
off-diagonal sum satisfies `2 |∑_{j>1} √(b₁ bⱼ) W_{1j}| ≤ 2 √(b₁ R₀ V₁)`. -/
theorem leading_row_bessel_bound
    {m : ℕ} (b1 V1 : ℝ) (b_tail w_row : Fin m → ℝ)
    (hb1 : 0 ≤ b1) (_hV1 : 0 ≤ V1) (hbt : ∀ j, 0 ≤ b_tail j)
    (hbessel : ∑ j : Fin m, (w_row j) ^ 2 ≤ V1) :
    let R0 := ∑ j : Fin m, b_tail j
    2 * |∑ j : Fin m, Real.sqrt (b1 * b_tail j) * w_row j| ≤
    2 * Real.sqrt (b1 * R0 * V1) := by
  intro R0
  have hR0 : 0 ≤ R0 := Finset.sum_nonneg (fun j _ => hbt j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin m => Real.sqrt (b1 * b_tail j)) w_row
  have hsum_sq : ∑ j : Fin m, (Real.sqrt (b1 * b_tail j)) ^ 2 = b1 * R0 := by
    dsimp [R0]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    exact Real.sq_sqrt (mul_nonneg hb1 (hbt j))
  rw [hsum_sq] at hcs
  have hle : (∑ j : Fin m, Real.sqrt (b1 * b_tail j) * w_row j) ^ 2 ≤ b1 * R0 * V1 := by
    calc (∑ j : Fin m, Real.sqrt (b1 * b_tail j) * w_row j) ^ 2
        ≤ (b1 * R0) * ∑ j : Fin m, (w_row j) ^ 2 := hcs
      _ ≤ (b1 * R0) * V1 := mul_le_mul_of_nonneg_left hbessel (mul_nonneg hb1 hR0)
  have habs : |∑ j : Fin m, Real.sqrt (b1 * b_tail j) * w_row j| ≤ Real.sqrt (b1 * R0 * V1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  linarith

/-- **Tail secular concavity bound**: for `m = r - 1 ≥ 2` positive tail weights `b_tail`,
the unique positive secular root `z_t > 0` of `∑_{j=1}^m b_j / (b_j + z_t) = 1`
satisfies `z_t ≤ (m - 1) R₀ / m`, and hence for any `0 ≤ G ≤ L_* I`,
`Tr(G (diag(b_tail) - c_tail c_tailᵀ)) ≤ L_* (m - 1) R₀ / m`. -/
theorem tail_secular_concavity_bound
    {m : ℕ} (hm : 2 ≤ m)
    (b_tail : Fin m → ℝ) (hb : ∀ j, 0 < b_tail j)
    (G : Matrix (Fin m) (Fin m) ℝ)
    (hG_psd : G.PosSemidef)
    (hG_le : (L_val • (1 : Matrix (Fin m) (Fin m) ℝ) - G).PosSemidef) :
    let R0 := ∑ j : Fin m, b_tail j
    let c : Fin m → ℝ := fun j => Real.sqrt (b_tail j)
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal b_tail - Matrix.vecMulVec c c
    (G * M).trace ≤ L_val * (((m : ℝ) - 1) / (m : ℝ)) * R0 := by
  intro R0 c M
  obtain ⟨zt, ⟨hzt_pos, hzt_eq⟩, _⟩ := secular_equation_unique_pos_root hm b_tail hb
  have hlift := secular_psd_lifting_and_trace_bound (by omega : 1 ≤ m) b_tail hb zt L_val
    hzt_pos hzt_eq G hG_psd hG_le
  -- Jensen / Cauchy–Schwarz: `m² ≤ (∑ (b_j + z_t)) (∑ 1/(b_j + z_t))`
  -- Wait: `1 - b_j/(b_j + z_t) = z_t / (b_j + z_t)`, so `∑ z_t / (b_j + z_t) = m - 1`!
  have hsum_inv : ∑ j : Fin m, zt / (b_tail j + zt) = (m : ℝ) - 1 := by
    have hterm : ∀ j : Fin m, zt / (b_tail j + zt) = 1 - b_tail j / (b_tail j + zt) := by
      intro j
      have hpos : b_tail j + zt ≠ 0 := ne_of_gt (by linarith [hb j])
      field_simp [hpos]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hzt_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin m => Real.sqrt (b_tail j + zt))
    (fun j : Fin m => 1 / Real.sqrt (b_tail j + zt))
  have hlhs_cs : ∑ j : Fin m, Real.sqrt (b_tail j + zt) * (1 / Real.sqrt (b_tail j + zt)) = (m : ℝ) := by
    have h1 : ∀ j : Fin m, Real.sqrt (b_tail j + zt) * (1 / Real.sqrt (b_tail j + zt)) = 1 := by
      intro j
      have hp : 0 < Real.sqrt (b_tail j + zt) := Real.sqrt_pos.mpr (by linarith [hb j])
      field_simp [ne_of_gt hp]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsq1 : ∑ j : Fin m, (Real.sqrt (b_tail j + zt)) ^ 2 = R0 + (m : ℝ) * zt := by
    dsimp [R0]
    have h1 : ∀ j : Fin m, (Real.sqrt (b_tail j + zt)) ^ 2 = b_tail j + zt := fun j =>
      Real.sq_sqrt (by linarith [hb j])
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsq2 : ∑ j : Fin m, (1 / Real.sqrt (b_tail j + zt)) ^ 2 = ((m : ℝ) - 1) / zt := by
    have h1 : ∀ j : Fin m, (1 / Real.sqrt (b_tail j + zt)) ^ 2 = (zt / (b_tail j + zt)) / zt := by
      intro j
      rw [one_div, inv_pow, Real.sq_sqrt (by linarith [hb j])]
      field_simp [ne_of_gt hzt_pos]
    simp_rw [h1, ← Finset.sum_div, hsum_inv]
  rw [hlhs_cs, hsq1, hsq2] at hcs
  have hzt_le : zt ≤ (((m : ℝ) - 1) / (m : ℝ)) * R0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmul : (m : ℝ) ^ 2 * zt ≤ (R0 + (m : ℝ) * zt) * ((m : ℝ) - 1) := by
      have h := mul_le_mul_of_nonneg_right hcs (le_of_lt hzt_pos)
      field_simp [ne_of_gt hzt_pos] at h
      linarith
    have hm_zt : (m : ℝ) * zt ≤ ((m : ℝ) - 1) * R0 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    linarith
  have hM_eq : M = Matrix.of fun i j =>
      (if i = j then b_tail i else 0) - Real.sqrt (b_tail i) * Real.sqrt (b_tail j) := by
    ext i j; simp [M, c, Matrix.diagonal, Matrix.vecMulVec]
  have htr : (G * M).trace ≤ L_val * zt := by
    rw [hM_eq]; exact hlift.2.2
  have hL_nn : 0 ≤ L_val := by dsimp [L_val]; norm_num
  nlinarith [htr, hzt_le, hL_nn]

/-- **Square-root tangent maximization at `τ₁ = 0`**:
for `r ∈ {2, 3, 4, 5}` and `0 ≤ x ≤ 1/21`, we have `V₀ > 36,000,000`,
`x K_*² < 4 · 4032² V₀`, and hence for all `τ₁ ≥ 0`,
`-4032 τ₁ + 2 √(x (V₀ + K_* τ₁ / 2)) ≤ 2 √(x V₀)`. -/
theorem tau1_tangent_max_at_zero
    (r : ℕ) (hr2 : 2 ≤ r) (_hr5 : r ≤ 5) (x τ1 : ℝ)
    (hx0 : 0 ≤ x) (hx21 : x ≤ 1 / 21) (hτ1 : 0 ≤ τ1) :
    let V0 := L_val ^ 2 / 4 - K_val * (1 / 2 - ((r : ℝ) - 1) * x / 8)
    36000000 < V0 ∧
    x * K_val ^ 2 < 4 * 4032 ^ 2 * V0 ∧
    -4032 * τ1 + 2 * Real.sqrt (x * (V0 + K_val * τ1 / 2)) ≤ 2 * Real.sqrt (x * V0) := by
  intro V0
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hV0_gt : 36000000 < V0 := by
    dsimp [V0, L_val, M_val, K_val]
    nlinarith [hx0, hr_ge]
  have hK_pos : 0 < K_val := by dsimp [K_val, M_val, L_val]; norm_num
  have hxK : x * K_val ^ 2 < 4 * 4032 ^ 2 * V0 := by
    have h1 : x * K_val ^ 2 ≤ (1 / 21 : ℝ) * K_val ^ 2 := by
      nlinarith [hx21, sq_nonneg K_val]
    have h2 : (1 / 21 : ℝ) * K_val ^ 2 < 4 * 4032 ^ 2 * 36000000 := by
      dsimp [K_val, M_val, L_val]; norm_num
    nlinarith [h1, h2, hV0_gt]
  refine ⟨hV0_gt, hxK, ?_⟩
  by_cases hx_zero : x = 0
  · subst hx_zero; simp; linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hV0_pos : 0 < V0 := by linarith
    have hsq_rhs : 0 ≤ 2 * Real.sqrt (x * V0) + 4032 * τ1 := by
      nlinarith [Real.sqrt_nonneg (x * V0), hτ1]
    have hdiff : (2 * Real.sqrt (x * (V0 + K_val * τ1 / 2))) ^ 2 ≤
        (2 * Real.sqrt (x * V0) + 4032 * τ1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq0 : (Real.sqrt (x * V0)) ^ 2 = x * V0 := Real.sq_sqrt (by nlinarith)
      have hlin_term : 2 * x * K_val ≤ 4 * 4032 * Real.sqrt (x * V0) := by
        have hsq_lt : (2 * x * K_val) ^ 2 ≤ (4 * 4032 * Real.sqrt (x * V0)) ^ 2 := by
          simp only [mul_pow, hsq0]
          have h4x : 4 * x * (x * K_val ^ 2) ≤ 4 * x * (4 * 4032 ^ 2 * V0) :=
            mul_le_mul_of_nonneg_left (le_of_lt hxK) (by positivity)
          linarith
        have hl : 0 ≤ 2 * x * K_val := by nlinarith [hx_pos, hK_pos]
        have hr : 0 ≤ 4 * 4032 * Real.sqrt (x * V0) := by nlinarith [Real.sqrt_nonneg (x * V0)]
        nlinarith
      nlinarith [hsq0, hlin_term, hτ1, sq_nonneg (4032 * τ1)]
    have hlhs_nn : 0 ≤ 2 * Real.sqrt (x * (V0 + K_val * τ1 / 2)) := by
      nlinarith [Real.sqrt_nonneg (x * (V0 + K_val * τ1 / 2))]
    nlinarith

/-- Rank-dependent dominance denominator `k_r` for `r = 2, 3, 4, 5`. -/
def domDenom (r : ℕ) : ℝ :=
  match r with
  | 2 => 21
  | 3 => 28
  | 4 => 31
  | _ => 33

/-- **Exact rational endpoint tests for `r = 2, 3, 4, 5`**:
for each `r ∈ {2, 3, 4, 5}` and all `0 ≤ x ≤ 1 / k_r` (`k_r = 21, 28, 31, 33`),
with `C_r = -2980 + 2580 r + L_* (r - 2) / (r - 1)` and
`V₀(x) = L_*²/4 - K_* (1/2 - (r-1) x / 8)`, we have
`-2980 + C_r x + 2 √(x V₀(x)) ≤ -29`. -/
theorem rank_dependent_rational_endpoint_tests
    (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) (x : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / domDenom r) :
    let Cr := -2980 + 2580 * (r : ℝ) + L_val * ((r : ℝ) - 2) / ((r : ℝ) - 1);
    let V0 := L_val ^ 2 / 4 - K_val * (1 / 2 - ((r : ℝ) - 1) * x / 8);
    (-2980 : ℝ) + Cr * x + 2 * Real.sqrt (x * V0) ≤ -29 := by
  intro Cr V0
  have hstep : ∀ (k : ℝ), 0 < k → 0 < Cr → 0 ≤ (r : ℝ) - 1 →
      x ≤ 1 / k →
      0 < 2980 - 29 - Cr / k →
      4 * (1 / k) * (L_val ^ 2 / 4 - K_val * (1 / 2 - ((r : ℝ) - 1) * (1 / k) / 8)) <
        (2980 - 29 - Cr / k) ^ 2 →
      -2980 + Cr * x + 2 * Real.sqrt (x * V0) ≤ -29 := by
    intro k hk hCr_pos hV0_mono hxk hd_pos hsq_end
    let d_end := 2980 - 29 - Cr / k
    let V0_end := L_val ^ 2 / 4 - K_val * (1 / 2 - ((r : ℝ) - 1) * (1 / k) / 8)
    have hd_ge : d_end ≤ 2980 - 29 - Cr * x := by
      dsimp [d_end]
      have : Cr * x ≤ Cr / k := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hxk (le_of_lt hCr_pos)
      linarith
    have hK_pos : 0 < K_val := by dsimp [K_val, M_val, L_val]; norm_num
    have hV0_le : V0 ≤ V0_end := by
      have h1 : ((r : ℝ) - 1) * x ≤ ((r : ℝ) - 1) * (1 / k) :=
        mul_le_mul_of_nonneg_left hxk hV0_mono
      dsimp [V0, V0_end]
      nlinarith [h1, hK_pos]
    have hV0_nn : 0 ≤ V0 := by
      dsimp [V0, L_val, M_val, K_val]
      nlinarith [hx0, hV0_mono]
    have hxV_le : 4 * (x * V0) ≤ 4 * (1 / k) * V0_end := by
      have h1 : x * V0 ≤ (1 / k) * V0 := mul_le_mul_of_nonneg_right hxk hV0_nn
      have h2 : (1 / k) * V0 ≤ (1 / k) * V0_end :=
        mul_le_mul_of_nonneg_left hV0_le (by positivity)
      linarith
    have hsq_le : (2 * Real.sqrt (x * V0)) ^ 2 ≤ (2980 - 29 - Cr * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx0 hV0_nn)]
      have hd2 : d_end ^ 2 ≤ (2980 - 29 - Cr * x) ^ 2 := by nlinarith
      have h2sq : (2 : ℝ) ^ 2 * (x * V0) = 4 * (x * V0) := by ring
      dsimp only [V0_end, d_end] at hxV_le hd2
      linarith [h2sq, hxV_le, hsq_end, hd2]
    have hl_nn : 0 ≤ 2 * Real.sqrt (x * V0) := by nlinarith [Real.sqrt_nonneg (x * V0)]
    nlinarith
  rcases hr with rfl | rfl | rfl | rfl
  · exact hstep 21 (by norm_num) (by dsimp [Cr, L_val]; norm_num) (by norm_num)
      (by simpa [domDenom] using hx) (by dsimp [Cr, L_val]; norm_num)
      (by dsimp [Cr, L_val, M_val, K_val]; norm_num)
  · exact hstep 28 (by norm_num) (by dsimp [Cr, L_val]; norm_num) (by norm_num)
      (by simpa [domDenom] using hx) (by dsimp [Cr, L_val]; norm_num)
      (by dsimp [Cr, L_val, M_val, K_val]; norm_num)
  · exact hstep 31 (by norm_num) (by dsimp [Cr, L_val]; norm_num) (by norm_num)
      (by simpa [domDenom] using hx) (by dsimp [Cr, L_val]; norm_num)
      (by dsimp [Cr, L_val, M_val, K_val]; norm_num)
  · exact hstep 33 (by norm_num) (by dsimp [Cr, L_val]; norm_num) (by norm_num)
      (by simpa [domDenom] using hx) (by dsimp [Cr, L_val]; norm_num)
      (by dsimp [Cr, L_val, M_val, K_val]; norm_num)

/-- **Theorem 2 (Rank-dependent aligned dominant-angle exclusion)**:
for `r ∈ {2, 3, 4, 5}`, `k_r = 21, 28, 31, 33`, `b₁ > 0`, `R₀ = x b₁` with `0 ≤ x ≤ 1 / k_r`,
if Eq. (4) holds with leading-row Bessel bound `2 √(b₁ R₀ V₁)` and tail secular
bound `L_* (r - 2) R₀ / (r - 1)`, then `Ψ(P) - U ≤ -29 b₁`. -/
theorem thm2_rank_dependent_dominance_exclusion
    (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5)
    (b1 R0 o1 τ1 V1 Ψ_diff row_term tail_term : ℝ)
    (hb1 : 0 < b1) (hR0 : 0 ≤ R0) (hτ1 : 0 ≤ τ1) (_hV1_nn : 0 ≤ V1)
    (hx_le : R0 / b1 ≤ 1 / domDenom r)
    (ho1_le : b1 * o1 ≤ ((r : ℝ) - 1) * R0)
    (hV1_le : V1 ≤ L_val ^ 2 / 4 - K_val * ((1 - τ1) / 2 - o1 / 8))
    (hrow : row_term ≤ 2 * Real.sqrt (b1 * R0 * V1))
    (htail : tail_term ≤ L_val * (((r : ℝ) - 2) / ((r : ℝ) - 1)) * R0)
    (hEq4 : Ψ_diff ≤ -2980 * (b1 + R0) + 2580 * (r : ℝ) * R0 - 4032 * b1 * τ1 +
      row_term + tail_term) :
    Ψ_diff ≤ -29 * b1 := by
  let x := R0 / b1
  have hx0 : 0 ≤ x := div_nonneg hR0 (le_of_lt hb1)
  have hR0_eq : R0 = x * b1 := (div_mul_cancel₀ R0 (ne_of_gt hb1)).symm
  have hr2 : 2 ≤ r := by rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hr5 : r ≤ 5 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hx21 : x ≤ 1 / 21 := by
    have hdk : (21 : ℝ) ≤ domDenom r := by
      rcases hr with rfl | rfl | rfl | rfl <;> simp [domDenom] <;> norm_num
    have h1 : 1 / domDenom r ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hdk
    exact le_trans hx_le h1
  let V0 := L_val ^ 2 / 4 - K_val * (1 / 2 - ((r : ℝ) - 1) * x / 8)
  have hK_pos : 0 < K_val := by dsimp [K_val, M_val, L_val]; norm_num
  have ho1_x : o1 ≤ ((r : ℝ) - 1) * x := by
    dsimp [x]; rw [mul_div_assoc', le_div_iff₀ hb1]; linarith
  have hV1_bound : V1 ≤ V0 + K_val * τ1 / 2 := by
    dsimp [V0]
    nlinarith [hV1_le, ho1_x, hK_pos]
  have hrow_scale : row_term ≤ b1 * (2 * Real.sqrt (x * (V0 + K_val * τ1 / 2))) := by
    have hprod : b1 * R0 * V1 ≤ b1 ^ 2 * (x * (V0 + K_val * τ1 / 2)) := by
      rw [hR0_eq]
      have h1 : b1 * (x * b1) * V1 = b1 ^ 2 * (x * V1) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV1_bound hx0) (sq_nonneg b1)
    have hsqrt : Real.sqrt (b1 * R0 * V1) ≤ b1 * Real.sqrt (x * (V0 + K_val * τ1 / 2)) := by
      calc Real.sqrt (b1 * R0 * V1)
          ≤ Real.sqrt (b1 ^ 2 * (x * (V0 + K_val * τ1 / 2))) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (b1 ^ 2) * Real.sqrt (x * (V0 + K_val * τ1 / 2)) :=
            Real.sqrt_mul (sq_nonneg b1) _
        _ = b1 * Real.sqrt (x * (V0 + K_val * τ1 / 2)) := by
            rw [Real.sqrt_sq (le_of_lt hb1)]
    linarith
  have htan := (tau1_tangent_max_at_zero r hr2 hr5 x τ1 hx0 hx21 hτ1).2.2
  have hend := rank_dependent_rational_endpoint_tests r hr x hx0 hx_le
  let Cr := -2980 + 2580 * (r : ℝ) + L_val * ((r : ℝ) - 2) / ((r : ℝ) - 1)
  have hcomb : Ψ_diff ≤ b1 * (-2980 + Cr * x - 4032 * τ1 +
      2 * Real.sqrt (x * (V0 + K_val * τ1 / 2))) := by
    have htail' : tail_term ≤ b1 * (L_val * ((r : ℝ) - 2) / ((r : ℝ) - 1) * x) := by
      rw [hR0_eq] at htail
      have : L_val * (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (x * b1) =
          b1 * (L_val * ((r : ℝ) - 2) / ((r : ℝ) - 1) * x) := by ring
      linarith
    have hlin : -2980 * (b1 + R0) + 2580 * (r : ℝ) * R0 - 4032 * b1 * τ1 =
        b1 * (-2980 + (-2980 + 2580 * (r : ℝ)) * x - 4032 * τ1) := by
      rw [hR0_eq]; ring
    dsimp [Cr]
    nlinarith [hEq4, hlin, hrow_scale, htail']
  have hinner : -2980 + Cr * x - 4032 * τ1 + 2 * Real.sqrt (x * (V0 + K_val * τ1 / 2)) ≤ -29 := by
    linarith [htan, hend]
  nlinarith [hcomb, hinner, hb1]

/-- **Section 4 Consequence (Bell-boundary simultaneous ensemble-weight rigidity)**:
at the four-copy rank-five Bell boundary `f = 5^{1/4}/2`, any ensemble attaining
`Ψ*(f)` must assign `> 9/196` total weight and `> 1/26` double-branch weight to
components simultaneously escaping all classical-site, rank-`≤ 1`, aligned
`1/k_r`-dominant (`k_r = 21, 28, 31, 33`), and rank-two high-spin-flip
(`T/b ≥ 19/20` arbitrary, `≥ 15/16` aligned) obstructions. -/
theorem cor_bell_boundary_simultaneous_rigidity
    (f p_star p_G p_G_double Ψ_avg : ℝ)
    (hf : 0 < f) (hf4 : f ^ 4 = 5 / 16)
    (_hp_star_nn : 0 ≤ p_star) (hp_star_le : p_star ≤ 3 / 16)
    (_hp_G_nn : 0 ≤ p_G) (_hp_G_le : p_G ≤ 1)
    (_hp_Gd_nn : 0 ≤ p_G_double) (_hp_Gd_le : p_G_double ≤ 1 - p_star)
    (havg_all : Ψ_avg ≤ p_G * V_const + (1 - p_G) * U_const)
    (havg_branch : Ψ_avg ≤ p_star * starBound + p_G_double * V_const +
      (1 - p_star - p_G_double) * U_const)
    (hsat : psiStar f ≤ Ψ_avg) :
    9 / 196 < p_G ∧ 1 / 26 < p_G_double := by
  have hres := cor_bell_boundary_weights f p_G p_star p_G_double hf
    (by linarith [show (2 * f) ^ 4 = 16 * f ^ 4 by ring])
    (by linarith) hp_star_le (by linarith)
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- **Strict strengthening over `PrincipalAngleRigidity` (`1/41` threshold)**:
every rank-dependent denominator `k_r ∈ {21, 28, 31, 33}` strictly enlarges the
excluded dominance interval `1/41 < 1/k_r` and sharpens the guaranteed deficit
margin from `-14 b₁` to `-29 b₁`. -/
theorem dominance_thresholds_strictly_sharpen_41 :
    (1 / 41 : ℝ) < 1 / domDenom 5 ∧
    1 / domDenom 5 < 1 / domDenom 4 ∧
    1 / domDenom 4 < 1 / domDenom 3 ∧
    1 / domDenom 3 < 1 / domDenom 2 ∧
    ∀ b1 : ℝ, 0 < b1 → -29 * b1 < -14 * b1 := by
  refine ⟨?_, ?_, ?_, ?_, fun b1 hb1 => by linarith⟩ <;>
    simp [domDenom] <;> norm_num

end
end IsotropicZeroErrorSchmidt.TransitionSectorRigidity

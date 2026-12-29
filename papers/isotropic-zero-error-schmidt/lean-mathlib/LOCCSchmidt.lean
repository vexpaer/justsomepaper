import Mathlib
import KrausChannel

/-!
# Separable / LOCC Kraus Channels and Schmidt-Number Monotonicity

Lean 4.36.0 + Mathlib module formalizing bipartite local product operators,
the vectorization identity `(A ⊗ B) vec(X) = vec(A X Bᵀ)`, and unconditional
monotonicity of Schmidt number under arbitrary separable Kraus channels
(which strictly contains all finite-round LOCC protocols):

1. Product operator algebra (`kronOp_one`, `kronOp_mul`, `kronOp_conjTranspose`).
2. Vectorization and pure-state conjugation (`kronOp_mulVec_vecOfMat`,
   `kronOp_pureState_conj`).
3. Pure-state Schmidt-rank bound `HasSchmidtRankLe` monotonicity and closure
   under arbitrary local operators `A ⊗ B` (`hasSchmidtRankLe_mono`,
   `hasSchmidtRankLe_local_op`).
4. Mixed-state Schmidt-number bound `IsSchmidtNumberLe`: pure-state inclusion,
   rank monotonicity, convex-cone closure, and full monotonicity under
   separable/LOCC Kraus channels (`isSchmidtNumberLe_sep_kraus`).
-/

namespace IsotropicZeroErrorSchmidt.LOCCSchmidt

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel

/-- Bipartite local product operator `A ⊗ B` on `nA × nB`. -/
def kronOp {nA nB : Type*} (A : Matrix nA nA ℂ) (B : Matrix nB nB ℂ) :
    Matrix (nA × nB) (nA × nB) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Vectorization `vec(X)` identifying a bipartite coefficient matrix with a vector. -/
def vecOfMat {nA nB : Type*} (X : Matrix nA nB ℂ) : nA × nB → ℂ :=
  fun p => X p.1 p.2

/-- A bipartite coefficient matrix `X` has Schmidt rank at most `k` if it factors
through `Fin k` as `X = U * V`. -/
def HasSchmidtRankLe {nA nB : Type*} (k : ℕ) (X : Matrix nA nB ℂ) : Prop :=
  ∃ (U : Matrix nA (Fin k) ℂ) (V : Matrix (Fin k) nB ℂ), X = U * V

/-- A bipartite operator `ρ` has Schmidt number at most `k` if it admits a
nonnegative linear combination of pure states of Schmidt rank at most `k`. -/
def IsSchmidtNumberLe {nA nB : Type*} (k : ℕ)
    (ρ : Matrix (nA × nB) (nA × nB) ℂ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (X : Fin m → Matrix nA nB ℂ),
    (∀ j : Fin m, 0 ≤ w j) ∧
    (∀ j : Fin m, HasSchmidtRankLe k (X j)) ∧
    ρ = ∑ j : Fin m, ((w j : ℂ)) • pureState (vecOfMat (X j))

theorem kronOp_one {nA nB : Type*} [DecidableEq nA] [DecidableEq nB] :
    kronOp (1 : Matrix nA nA ℂ) (1 : Matrix nB nB ℂ) = 1 := by
  ext p q
  simp only [kronOp, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

theorem kronOp_mul {nA nB : Type*} [Fintype nA] [Fintype nB]
    (A₁ A₂ : Matrix nA nA ℂ) (B₁ B₂ : Matrix nB nB ℂ) :
    kronOp A₁ B₁ * kronOp A₂ B₂ = kronOp (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [Matrix.mul_apply, kronOp, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem kronOp_conjTranspose {nA nB : Type*}
    (A : Matrix nA nA ℂ) (B : Matrix nB nB ℂ) :
    (kronOp A B)ᴴ = kronOp Aᴴ Bᴴ := by
  ext p q
  simp [kronOp, Matrix.conjTranspose_apply]

theorem kronOp_mulVec_vecOfMat {nA nB : Type*} [Fintype nA] [Fintype nB]
    (A : Matrix nA nA ℂ) (B : Matrix nB nB ℂ) (X : Matrix nA nB ℂ) :
    (kronOp A B).mulVec (vecOfMat X) = vecOfMat (A * X * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kronOp, vecOfMat, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

private lemma mat_pureState_conj {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : n → ℂ) :
    M * pureState x * Mᴴ = pureState (M.mulVec x) := by
  ext p q
  simp only [Matrix.mul_apply, pureState, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem kronOp_pureState_conj {nA nB : Type*} [Fintype nA] [Fintype nB]
    (A : Matrix nA nA ℂ) (B : Matrix nB nB ℂ) (X : Matrix nA nB ℂ) :
    kronOp A B * pureState (vecOfMat X) * (kronOp A B)ᴴ =
      pureState (vecOfMat (A * X * Bᵀ)) := by
  rw [mat_pureState_conj, kronOp_mulVec_vecOfMat]

theorem hasSchmidtRankLe_mono {nA nB : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {X : Matrix nA nB ℂ} (hX : HasSchmidtRankLe k₁ X) :
    HasSchmidtRankLe k₂ X := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases hX with ⟨U, V, rfl⟩
  let U' : Matrix nA (Fin (k₁ + r)) ℂ :=
    fun i j => if hj : j.1 < k₁ then U i ⟨j.1, hj⟩ else 0
  let V' : Matrix (Fin (k₁ + r)) nB ℂ :=
    fun j l => if hj : j.1 < k₁ then V ⟨j.1, hj⟩ l else 0
  refine ⟨U', V', ?_⟩
  ext i l
  symm
  simp only [Matrix.mul_apply, U', V']
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin k₁,
      (if hj : (Fin.castAdd r j).1 < k₁ then U i ⟨(Fin.castAdd r j).1, hj⟩ else 0) *
      (if hj : (Fin.castAdd r j).1 < k₁ then V ⟨(Fin.castAdd r j).1, hj⟩ l else 0) =
      ∑ j : Fin k₁, U i j * V j l := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  have h2 : ∑ j : Fin r,
      (if hj : (Fin.natAdd k₁ j).1 < k₁ then U i ⟨(Fin.natAdd k₁ j).1, hj⟩ else 0) *
      (if hj : (Fin.natAdd k₁ j).1 < k₁ then V ⟨(Fin.natAdd k₁ j).1, hj⟩ l else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (Fin.natAdd k₁ j).1 < k₁ := by simp
    simp [hnot]
  rw [h1, h2, add_zero]

theorem hasSchmidtRankLe_local_op {nA nB : Type*} [Fintype nA] [Fintype nB]
    {k : ℕ} {X : Matrix nA nB ℂ} (hX : HasSchmidtRankLe k X)
    (A : Matrix nA nA ℂ) (B : Matrix nB nB ℂ) :
    HasSchmidtRankLe k (A * X * Bᵀ) := by
  rcases hX with ⟨U, V, rfl⟩
  exact ⟨A * U, V * Bᵀ, by simp [Matrix.mul_assoc]⟩

theorem isSchmidtNumberLe_pure {nA nB : Type*} {k : ℕ} {X : Matrix nA nB ℂ}
    (hX : HasSchmidtRankLe k X) :
    IsSchmidtNumberLe k (pureState (vecOfMat X)) := by
  refine ⟨1, fun _ => 1, fun _ => X, fun _ => zero_le_one, fun _ => hX, ?_⟩
  simp

theorem isSchmidtNumberLe_mono {nA nB : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ρ : Matrix (nA × nB) (nA × nB) ℂ} (hρ : IsSchmidtNumberLe k₁ ρ) :
    IsSchmidtNumberLe k₂ ρ := by
  rcases hρ with ⟨m, w, X, hw, hr, hsum⟩
  exact ⟨m, w, X, hw, fun j => hasSchmidtRankLe_mono hk (hr j), hsum⟩

theorem isSchmidtNumberLe_convex {nA nB : Type*} {k : ℕ}
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {ρ σ : Matrix (nA × nB) (nA × nB) ℂ}
    (hρ : IsSchmidtNumberLe k ρ) (hσ : IsSchmidtNumberLe k σ) :
    IsSchmidtNumberLe k ((p : ℂ) • ρ + (q : ℂ) • σ) := by
  rcases hρ with ⟨m₁, w₁, X₁, hw₁, hr₁, rfl⟩
  rcases hσ with ⟨m₂, w₂, X₂, hw₂, hr₂, rfl⟩
  refine ⟨m₁ + m₂,
    Fin.addCases (fun a => p * w₁ a) (fun b => q * w₂ b),
    Fin.addCases X₁ X₂, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simpa [Fin.addCases_left] using mul_nonneg hp (hw₁ a)
    · intro b
      simpa [Fin.addCases_right] using mul_nonneg hq (hw₂ b)
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simpa [Fin.addCases_left] using hr₁ a
    · intro b
      simpa [Fin.addCases_right] using hr₂ b
  · rw [Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fin.addCases_left, Complex.ofReal_mul, smul_smul]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.addCases_right, Complex.ofReal_mul, smul_smul]

/-- Separable / LOCC Kraus channels never increase the Schmidt number of a
bipartite state. -/
theorem isSchmidtNumberLe_sep_kraus {r : ℕ} {nA nB : Type*}
    [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    {k : ℕ} (A : Fin r → Matrix nA nA ℂ) (B : Fin r → Matrix nB nB ℂ)
    {ρ : Matrix (nA × nB) (nA × nB) ℂ} (hρ : IsSchmidtNumberLe k ρ) :
    IsSchmidtNumberLe k (krausMap (fun a => kronOp (A a) (B a)) ρ) := by
  rcases hρ with ⟨m, w, X, hw, hr, rfl⟩
  let e : Fin (r * m) ≃ Fin r × Fin m := finProdFinEquiv.symm
  refine ⟨r * m,
    fun idx => w (e idx).2,
    fun idx => A (e idx).1 * X (e idx).2 * (B (e idx).1)ᵀ,
    fun idx => hw (e idx).2,
    fun idx => hasSchmidtRankLe_local_op (hr (e idx).2) (A (e idx).1) (B (e idx).1), ?_⟩
  unfold krausMap
  have hexpand :
      ∑ a : Fin r, kronOp (A a) (B a) *
          (∑ j : Fin m, ((w j : ℂ)) • pureState (vecOfMat (X j))) *
          (kronOp (A a) (B a))ᴴ =
        ∑ p : Fin r × Fin m,
          ((w p.2 : ℂ)) • pureState (vecOfMat (A p.1 * X p.2 * (B p.1)ᵀ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kronOp_pureState_conj]
  rw [hexpand]
  symm
  exact Fintype.sum_equiv e
    (fun idx => ((w (e idx).2 : ℂ)) •
      pureState (vecOfMat (A (e idx).1 * X (e idx).2 * (B (e idx).1)ᵀ)))
    (fun p => ((w p.2 : ℂ)) •
      pureState (vecOfMat (A p.1 * X p.2 * (B p.1)ᵀ)))
    (fun _ => rfl)

end IsotropicZeroErrorSchmidt.LOCCSchmidt

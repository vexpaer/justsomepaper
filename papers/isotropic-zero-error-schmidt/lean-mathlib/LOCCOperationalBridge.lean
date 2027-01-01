import Mathlib
import IsotropicCost
import KrausChannel
import Twirling
import BellOverlap
import LOCCSchmidt

/-!
# Operational 1-Way LOCC Dilution, Unconditional Terhal–Horodecki Converse & Multi-Copy Bridge

Lean 4.36.0 + Mathlib module closing the operational Hilbert-space LOCC and
multi-copy isotropic bridge for `papers/isotropic-zero-error-schmidt` (§§1–2,
Theorems 1–3, Corollary 4):

1. Rectangular separable / 1-way LOCC channels (`rectKronOp`, `rectKrausMap`,
   `IsOneWayLOCC`): CPTP completeness, pure-state conjugation, and monotonicity
   of `IsSchmidtNumberLe` across arbitrary input/output dimensions.
2. Exact constructive 1-way LOCC dilution from `bellProj k` (`|Φ_k⟩⟨Φ_k|`) to
   every normalized pure state of Schmidt rank `≤ k` (using cyclic-shift
   generalized measurements on Alice and local isometries on Bob) and every
   finite convex mixture thereof (`oneWayLOCC_prepares_schmidt_pure`,
   `oneWayLOCC_prepares_schmidt_mixed`).
3. Unconditional Terhal–Horodecki converse via 1-step Gram–Schmidt induction
   (`unconditional_terhal_horodecki_pure`, `unconditional_terhal_horodecki_mixed`),
   eliminating the orthonormal-left-factor (`Aᴴ * A = 1`) and per-component
   normalization hypotheses of `BellOverlap.lean`, yielding the unconditional
   isotropic and LOCC lower bounds (`unconditional_isoState_schmidt_lower_bound`,
   `unconditional_locc_isoState_converse`).
4. Maximally correlated coherence-to-Schmidt embedding (`HasFactorWidthLe`,
   `mcEmbed`), Schmidt-number preservation under finite-ensemble isotropic
   twirling (`twirl_preserves_isSchmidtNumberLe`), tensor-product Schmidt-number
   submultiplicativity (`bipartiteTensor_isSchmidtNumberLe_mul`), and the
   unconditional two-copy joint Bell-fidelity lower bound
   (`bipartiteTensor_isoState_schmidt_lower_bound`).
-/

namespace IsotropicZeroErrorSchmidt.LOCCOperationalBridge

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib
  IsotropicZeroErrorSchmidt.KrausChannel IsotropicZeroErrorSchmidt.Twirling
  IsotropicZeroErrorSchmidt.LOCCSchmidt

/-- Rectangular bipartite local product operator `A ⊗ B : (nA × nB) → (mA × mB)`. -/
def rectKronOp {mA nA mB nB : Type*}
    (A : Matrix mA nA ℂ) (B : Matrix mB nB ℂ) :
    Matrix (mA × mB) (nA × nB) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Rectangular finite Kraus channel `Φ(ρ) = ∑ a, K_a ρ K_aᴴ`. -/
noncomputable def rectKrausMap {r : ℕ} {m n : Type*} [Fintype n]
    (K : Fin r → Matrix m n ℂ) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ a : Fin r, K a * ρ * (K a)ᴴ

/-- Operational CPTP 1-way LOCC protocol: Alice performs a generalized measurement
`{M_a}` (`∑ M_aᴴ M_a = 1`) and sends `a` to Bob, who applies a local isometry
`W_a` (`W_aᴴ W_a = 1`). -/
def IsOneWayLOCC {r : ℕ} {mA nA mB nB : Type*}
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB]
    [DecidableEq nA] [DecidableEq nB]
    (M : Fin r → Matrix mA nA ℂ) (W : Fin r → Matrix mB nB ℂ) : Prop :=
  (∑ a : Fin r, (M a)ᴴ * M a = 1) ∧ (∀ a : Fin r, (W a)ᴴ * W a = 1)

/-- Maximally correlated bipartite embedding `K ↦ ∑_{x,y} K_{xy} |x,x⟩⟨y,y|`. -/
def mcEmbed {D : Type*} [DecidableEq D] (K : Matrix D D ℂ) :
    Matrix (D × D) (D × D) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then K p.1 q.1 else 0

/-- Complex Hermitian factor-width bound `fw(K) ≤ k`: `K` is a nonnegative
combination of rank-1 outer products supported on at most `k` coordinates. -/
def HasFactorWidthLe {D : Type*} (k : ℕ) (K : Matrix D D ℂ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (v : Fin m → D → ℂ),
    (∀ j : Fin m, 0 ≤ w j) ∧
    (∀ j : Fin m, ∃ s : Finset D, s.card ≤ k ∧ ∀ x : D, x ∉ s → v j x = 0) ∧
    K = ∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v j)

/-- Bipartite tensor product `ρ₁ ⊗ ρ₂` on `(nA₁ × nA₂) × (nB₁ × nB₂)`. -/
def bipartiteTensor {nA₁ nB₁ nA₂ nB₂ : Type*}
    (ρ₁ : Matrix (nA₁ × nB₁) (nA₁ × nB₁) ℂ)
    (ρ₂ : Matrix (nA₂ × nB₂) (nA₂ × nB₂) ℂ) :
    Matrix ((nA₁ × nA₂) × (nB₁ × nB₂)) ((nA₁ × nA₂) × (nB₁ × nB₂)) ℂ :=
  fun p q => ρ₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * ρ₂ (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- Helper: `(star z * z).re = ‖z‖ ^ 2`. -/
private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  have h : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Helper: `Re Tr(Mᴴ * M) = ∑ i, ∑ j, ‖M i j‖ ^ 2`. -/
private lemma trace_conjTranspose_mul_self_re {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, star_mul_self_re]
  exact Finset.sum_comm

/-- Helper: `Re Tr(|vec X⟩⟨vec X|) = Re Tr(Xᴴ * X)`. -/
private lemma trace_pureState_vecOfMat_re {ι : Type*} [Fintype ι]
    (X : Matrix ι ι ℂ) :
    (Matrix.trace (pureState (vecOfMat X))).re = (Matrix.trace (Xᴴ * X)).re := by
  rw [trace_conjTranspose_mul_self_re]
  simp only [Matrix.trace, Matrix.diag_apply, pureState, vecOfMat,
    Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, star_mul_self_re]

/-- Helper: `(rectKronOp A B)ᴴ * rectKronOp A B = kronOp (Aᴴ * A) (Bᴴ * B)`. -/
private lemma rectKronOp_conjTranspose_mul {mA nA mB nB : Type*}
    [Fintype mA] [Fintype mB]
    (A : Matrix mA nA ℂ) (B : Matrix mB nB ℂ) :
    (rectKronOp A B)ᴴ * rectKronOp A B = kronOp (Aᴴ * A) (Bᴴ * B) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rectKronOp, kronOp,
    Fintype.sum_prod_type, star_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Helper: rectangular matrix conjugation of a pure state. -/
private lemma rect_mat_pureState_conj {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) :
    M * pureState x * Mᴴ = pureState (M.mulVec x) := by
  ext p q
  simp only [Matrix.mul_apply, pureState, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Helper: rectangular local product action on vectorized matrices. -/
private lemma rectKronOp_mulVec_vecOfMat {mA nA mB nB : Type*}
    [Fintype nA] [Fintype nB]
    (A : Matrix mA nA ℂ) (B : Matrix mB nB ℂ) (X : Matrix nA nB ℂ) :
    (rectKronOp A B).mulVec (vecOfMat X) = vecOfMat (A * X * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, rectKronOp, vecOfMat, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- 1. Every 1-way LOCC protocol `(M, W)` is jointly trace-preserving (CPTP). -/
theorem oneWayLOCC_is_cptp {r : ℕ} {mA nA mB nB : Type*}
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB]
    [DecidableEq nA] [DecidableEq nB]
    (M : Fin r → Matrix mA nA ℂ) (W : Fin r → Matrix mB nB ℂ)
    (hLOCC : IsOneWayLOCC M W)
    (ρ : Matrix (nA × nB) (nA × nB) ℂ) :
    (∑ a : Fin r, (rectKronOp (M a) (W a))ᴴ * rectKronOp (M a) (W a) = 1) ∧
    Matrix.trace (rectKrausMap (fun a => rectKronOp (M a) (W a)) ρ) = Matrix.trace ρ := by
  have hTP : ∑ a : Fin r, (rectKronOp (M a) (W a))ᴴ * rectKronOp (M a) (W a) = 1 := by
    have hterm : ∀ a : Fin r,
        (rectKronOp (M a) (W a))ᴴ * rectKronOp (M a) (W a) =
          kronOp ((M a)ᴴ * M a) 1 := fun a => by
      rw [rectKronOp_conjTranspose_mul, hLOCC.2 a]
    simp_rw [hterm]
    ext p q
    simp only [Matrix.sum_apply, kronOp, Matrix.one_apply, Prod.ext_iff]
    rw [← Finset.sum_mul]
    have hM := congr_fun (congr_fun hLOCC.1 p.1) q.1
    simp only [Matrix.sum_apply, Matrix.one_apply] at hM
    rw [hM]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
  refine ⟨hTP, ?_⟩
  unfold rectKrausMap
  rw [Matrix.trace_sum]
  have htr : ∀ a : Fin r,
      Matrix.trace (rectKronOp (M a) (W a) * ρ * (rectKronOp (M a) (W a))ᴴ) =
        Matrix.trace (((rectKronOp (M a) (W a))ᴴ * rectKronOp (M a) (W a)) * ρ) := fun a => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [htr]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hTP, Matrix.one_mul]

/-- 2. Rectangular local product operator conjugation on pure states and Schmidt rank. -/
theorem rectKronOp_pureState_conj {mA nA mB nB : Type*}
    [Fintype nA] [Fintype nB] {k : ℕ}
    (A : Matrix mA nA ℂ) (B : Matrix mB nB ℂ) (X : Matrix nA nB ℂ)
    (hX : HasSchmidtRankLe k X) :
    rectKronOp A B * pureState (vecOfMat X) * (rectKronOp A B)ᴴ =
      pureState (vecOfMat (A * X * Bᵀ)) ∧
    HasSchmidtRankLe k (A * X * Bᵀ) := by
  constructor
  · rw [rect_mat_pureState_conj, rectKronOp_mulVec_vecOfMat]
  · rcases hX with ⟨U, V, rfl⟩
    exact ⟨A * U, V * Bᵀ, by simp [Matrix.mul_assoc]⟩

/-- 3. Arbitrary rectangular separable / LOCC Kraus channels never increase Schmidt number. -/
theorem isSchmidtNumberLe_rect_sep_kraus {r : ℕ} {mA nA mB nB : Type*}
    [Fintype nA] [Fintype nB] {k : ℕ}
    (A : Fin r → Matrix mA nA ℂ) (B : Fin r → Matrix mB nB ℂ)
    {ρ : Matrix (nA × nB) (nA × nB) ℂ} (hρ : IsSchmidtNumberLe k ρ) :
    IsSchmidtNumberLe k (rectKrausMap (fun a => rectKronOp (A a) (B a)) ρ) := by
  rcases hρ with ⟨m, w, X, hw, hr, rfl⟩
  let e : Fin (r * m) ≃ Fin r × Fin m := finProdFinEquiv.symm
  refine ⟨r * m,
    fun idx => w (e idx).2,
    fun idx => A (e idx).1 * X (e idx).2 * (B (e idx).1)ᵀ,
    fun idx => hw (e idx).2,
    fun idx => (rectKronOp_pureState_conj (A (e idx).1) (B (e idx).1) (X (e idx).2) (hr (e idx).2)).2,
    ?_⟩
  unfold rectKrausMap
  have hexpand :
      ∑ a : Fin r, rectKronOp (A a) (B a) *
          (∑ j : Fin m, ((w j : ℂ)) • pureState (vecOfMat (X j))) *
          (rectKronOp (A a) (B a))ᴴ =
        ∑ p : Fin r × Fin m,
          ((w p.2 : ℂ)) • pureState (vecOfMat (A p.1 * X p.2 * (B p.1)ᵀ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul,
      (rectKronOp_pureState_conj (A a) (B a) (X j) (hr j)).1]
  rw [hexpand]
  symm
  exact Fintype.sum_equiv e
    (fun idx => ((w (e idx).2 : ℂ)) •
      pureState (vecOfMat (A (e idx).1 * X (e idx).2 * (B (e idx).1)ᵀ)))
    (fun p => ((w p.2 : ℂ)) •
      pureState (vecOfMat (A p.1 * X p.2 * (B p.1)ᵀ)))
    (fun _ => rfl)

/-- Helper: `bellProj k = (1/k) • pureState (vecOfMat 1)`. -/
private lemma bellProj_eq_smul_pureState_one (k : ℕ) :
    bellProj k = ((1 / (k : ℝ) : ℝ) : ℂ) • pureState (vecOfMat (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  ext p q
  simp only [bellProj, bellVec, pureState, vecOfMat, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_assoc]

/-- 4. The maximally entangled state `bellProj k` has Schmidt number at most `k`. -/
theorem bellProj_isSchmidtNumberLe (k : ℕ) (hk : 0 < k) :
    IsSchmidtNumberLe k (bellProj k) := by
  refine ⟨1, fun _ => 1 / (k : ℝ), fun _ => (1 : Matrix (Fin k) (Fin k) ℂ),
    fun _ => by positivity,
    fun _ => ⟨1, 1, (Matrix.mul_one 1).symm⟩, ?_⟩
  simp [bellProj_eq_smul_pureState_one]

/-- Cyclic modular addition on `Fin k` for `0 < k`. -/
def finAddMod (k : ℕ) (hk : 0 < k) (j a : Fin k) : Fin k :=
  ⟨(j.1 + a.1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic modular subtraction on `Fin k` for `0 < k`. -/
def finSubMod (k : ℕ) (hk : 0 < k) (i j : Fin k) : Fin k :=
  ⟨(i.1 + k - j.1) % k, Nat.mod_lt _ hk⟩

private lemma finAddMod_subMod (k : ℕ) (hk : 0 < k) (j i : Fin k) :
    finAddMod k hk j (finSubMod k hk i j) = i := by
  apply Fin.ext
  change (j.1 + (i.1 + k - j.1) % k) % k = i.1
  have hj : j.1 < k := j.isLt
  have hi : i.1 < k := i.isLt
  rw [Nat.add_mod_mod]
  have h1 : j.1 + (i.1 + k - j.1) = i.1 + k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma finSubMod_addMod (k : ℕ) (hk : 0 < k) (j a : Fin k) :
    finSubMod k hk (finAddMod k hk j a) j = a := by
  apply Fin.ext
  change ((j.1 + a.1) % k + k - j.1) % k = a.1
  have hj : j.1 < k := j.isLt
  have ha : a.1 < k := a.isLt
  by_cases h : j.1 + a.1 < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : j.1 + a.1 + k - j.1 = a.1 + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod : (j.1 + a.1) % k = j.1 + a.1 - k := by
      have hlt : j.1 + a.1 - k < k := by omega
      have heq : j.1 + a.1 = (j.1 + a.1 - k) + k := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h1 : j.1 + a.1 - k + k - j.1 = a.1 := by omega
    rw [h1, Nat.mod_eq_of_lt ha]

private lemma finAddMod_comm (k : ℕ) (hk : 0 < k) (j a : Fin k) :
    finAddMod k hk j a = finAddMod k hk a j := by
  apply Fin.ext
  change (j.1 + a.1) % k = (a.1 + j.1) % k
  rw [Nat.add_comm]

/-- Cyclic shift permutation matrix `X_a` on `Fin k`. -/
def cycShift (k : ℕ) (hk : 0 < k) (a : Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => if i = finAddMod k hk j a then 1 else 0

/-- 5. Unitarity, orthogonality, and diagonal-averaging identity of `cycShift`. -/
theorem cyclicShift_properties (k : ℕ) (hk : 0 < k) (lam : Fin k → ℝ) :
    (∀ a : Fin k, (cycShift k hk a)ᴴ * cycShift k hk a = 1) ∧
    (∀ a : Fin k, cycShift k hk a * (cycShift k hk a)ᵀ = 1) ∧
    (∑ a : Fin k, (cycShift k hk a)ᴴ * Matrix.diagonal (fun j => (lam j : ℂ)) * cycShift k hk a =
      ((∑ j : Fin k, lam j : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  have h1 : ∀ a : Fin k, (cycShift k hk a)ᴴ * cycShift k hk a = 1 := by
    intro a; ext j l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cycShift, Matrix.one_apply]
    rw [Finset.sum_eq_single (finAddMod k hk j a)]
    · by_cases hjl : j = l
      · subst hjl; simp
      · have hne : finAddMod k hk j a ≠ finAddMod k hk l a := by
          intro heq
          have := congr_arg (fun x => finSubMod k hk x a) heq
          rw [finAddMod_comm k hk j a, finAddMod_comm k hk l a,
            finSubMod_addMod, finSubMod_addMod] at this
          exact hjl this
        simp [hjl, hne]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∀ a : Fin k, cycShift k hk a * (cycShift k hk a)ᵀ = 1 := by
    intro a; ext i l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cycShift, Matrix.one_apply]
    rw [Finset.sum_eq_single (finSubMod k hk i a)]
    · have hid : finAddMod k hk (finSubMod k hk i a) a = i := by
        rw [finAddMod_comm, finAddMod_subMod]
      by_cases hil : i = l
      · subst hil; simp [hid]
      · have hne : l ≠ i := Ne.symm hil
        simp [hil, hid, hne]
    · intro j _ hj
      have hne : i ≠ finAddMod k hk j a := by
        intro heq
        apply hj
        rw [heq, finAddMod_comm, finSubMod_addMod]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨h1, h2, ?_⟩
  ext j l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, cycShift, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ a : Fin k,
      ∑ r : Fin k,
        (∑ i : Fin k, star (if i = finAddMod k hk j a then (1 : ℂ) else 0) *
          (if i = r then (lam i : ℂ) else 0)) *
        (if r = finAddMod k hk l a then (1 : ℂ) else 0) =
      if j = l then (lam (finAddMod k hk j a) : ℂ) else 0 := by
    intro a
    rw [Finset.sum_eq_single (finAddMod k hk l a)]
    · rw [Finset.sum_eq_single (finAddMod k hk j a)]
      · by_cases hjl : j = l
        · subst hjl; simp
        · have hne : finAddMod k hk j a ≠ finAddMod k hk l a := by
            intro heq
            have := congr_arg (fun x => finSubMod k hk x a) heq
            rw [finAddMod_comm k hk j a, finAddMod_comm k hk l a,
              finSubMod_addMod, finSubMod_addMod] at this
            exact hjl this
          simp [hjl, hne]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte, mul_one, Complex.ofReal_sum]
    let e : Fin k ≃ Fin k :=
      { toFun := fun a => finAddMod k hk j a
        invFun := fun i => finSubMod k hk i j
        left_inv := fun a => finSubMod_addMod k hk j a
        right_inv := fun i => finAddMod_subMod k hk j i }
    exact Fintype.sum_equiv e (fun a => (lam (finAddMod k hk j a) : ℂ))
      (fun i => (lam i : ℂ)) (fun _ => rfl)
  · simp [hjl]

/-- 6. Constructive 1-way LOCC preparation of ANY normalized pure state of Schmidt
rank `≤ k` from the maximally entangled resource `bellProj k` (`|Φ_k⟩⟨Φ_k|`). -/
theorem oneWayLOCC_prepares_schmidt_pure {dA dB k : ℕ} (hk : 0 < k)
    (UA : Matrix (Fin dA) (Fin k) ℂ) (UB : Matrix (Fin dB) (Fin k) ℂ)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (lam : Fin k → ℝ) (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : Fin k, lam j = 1) :
    let Dlam : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.diagonal (fun j => ((Real.sqrt (lam j) : ℝ) : ℂ))
    let M : Fin k → Matrix (Fin dA) (Fin k) ℂ := fun a => UA * Dlam * cycShift k hk a
    let W : Fin k → Matrix (Fin dB) (Fin k) ℂ := fun a => UB * cycShift k hk a
    IsOneWayLOCC M W ∧
    rectKrausMap (fun a => rectKronOp (M a) (W a)) (bellProj k) =
      pureState (vecOfMat (UA * Dlam * UBᵀ)) := by
  intro Dlam M W
  have hcyc := cyclicShift_properties k hk lam
  have hDlam_sq : Dlamᴴ * Dlam = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    ext i j
    simp only [Dlam, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nonneg i)]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hir : r = i
      · subst hir; simp [hij]
      · simp [hir]
  have hLOCC : IsOneWayLOCC M W := by
    constructor
    · have hterm : ∀ a : Fin k,
          (M a)ᴴ * M a =
            (cycShift k hk a)ᴴ * Matrix.diagonal (fun j => (lam j : ℂ)) * cycShift k hk a := by
        intro a
        dsimp only [M]
        calc
          (UA * Dlam * cycShift k hk a)ᴴ * (UA * Dlam * cycShift k hk a)
              = (cycShift k hk a)ᴴ * Dlamᴴ * (UAᴴ * UA) * Dlam * cycShift k hk a := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (cycShift k hk a)ᴴ * (Dlamᴴ * Dlam) * cycShift k hk a := by
                rw [hUA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (cycShift k hk a)ᴴ * Matrix.diagonal (fun j => (lam j : ℂ)) * cycShift k hk a := by
                rw [hDlam_sq]
      simp_rw [hterm]
      rw [hcyc.2.2, hlam_sum]
      simp
    · intro a
      dsimp only [W]
      calc
        (UB * cycShift k hk a)ᴴ * (UB * cycShift k hk a)
            = (cycShift k hk a)ᴴ * (UBᴴ * UB) * cycShift k hk a := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (cycShift k hk a)ᴴ * cycShift k hk a := by rw [hUB, Matrix.mul_one]
        _ = 1 := hcyc.1 a
  refine ⟨hLOCC, ?_⟩
  unfold rectKrausMap
  rw [bellProj_eq_smul_pureState_one]
  have hterm : ∀ a : Fin k,
      rectKronOp (M a) (W a) *
        (((1 / (k : ℝ) : ℝ) : ℂ) • pureState (vecOfMat (1 : Matrix (Fin k) (Fin k) ℂ))) *
        (rectKronOp (M a) (W a))ᴴ =
      ((1 / (k : ℝ) : ℝ) : ℂ) • pureState (vecOfMat (UA * Dlam * UBᵀ)) := by
    intro a
    rw [Matrix.mul_smul, Matrix.smul_mul,
      (rectKronOp_pureState_conj (M a) (W a) (1 : Matrix (Fin k) (Fin k) ℂ)
        ⟨1, 1, (Matrix.mul_one 1).symm⟩).1]
    congr 2
    apply congr_arg vecOfMat
    dsimp only [M, W]
    rw [Matrix.mul_one, Matrix.transpose_mul]
    calc
      UA * Dlam * cycShift k hk a * ((cycShift k hk a)ᵀ * UBᵀ)
          = UA * Dlam * (cycShift k hk a * (cycShift k hk a)ᵀ) * UBᵀ := by
            simp only [Matrix.mul_assoc]
      _ = UA * Dlam * UBᵀ := by rw [hcyc.2.1 a, Matrix.mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcoeff : (k : ℂ) * ((1 / (k : ℝ) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hk_ne]
  rw [hcoeff, one_smul]

/-- 7. Constructive 1-way LOCC preparation (with shared randomness) of ANY convex
mixture of `m` normalized Schmidt-rank-`≤ k` pure states from `bellProj k`. -/
theorem oneWayLOCC_prepares_schmidt_mixed {m dA dB k : ℕ} (hk : 0 < k)
    (p : Fin m → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin m, p j = 1)
    (UA : Fin m → Matrix (Fin dA) (Fin k) ℂ) (UB : Fin m → Matrix (Fin dB) (Fin k) ℂ)
    (hUA : ∀ j, (UA j)ᴴ * UA j = 1) (hUB : ∀ j, (UB j)ᴴ * UB j = 1)
    (lam : Fin m → Fin k → ℝ)
    (hlam_nonneg : ∀ j r, 0 ≤ lam j r) (hlam_sum : ∀ j, ∑ r : Fin k, lam j r = 1) :
    let e : Fin (m * k) ≃ Fin m × Fin k := finProdFinEquiv.symm
    let Dlam : Fin m → Matrix (Fin k) (Fin k) ℂ := fun j =>
      Matrix.diagonal (fun r => ((Real.sqrt (lam j r) : ℝ) : ℂ))
    let M : Fin (m * k) → Matrix (Fin dA) (Fin k) ℂ := fun idx =>
      ((Real.sqrt (p (e idx).1) : ℝ) : ℂ) • (UA (e idx).1 * Dlam (e idx).1 * cycShift k hk (e idx).2)
    let W : Fin (m * k) → Matrix (Fin dB) (Fin k) ℂ := fun idx =>
      UB (e idx).1 * cycShift k hk (e idx).2
    IsOneWayLOCC M W ∧
    rectKrausMap (fun idx => rectKronOp (M idx) (W idx)) (bellProj k) =
      ∑ j : Fin m, (p j : ℂ) • pureState (vecOfMat (UA j * Dlam j * (UB j)ᵀ)) := by
  intro e Dlam M W
  have hpure : ∀ j : Fin m,
      IsOneWayLOCC (fun a => UA j * Dlam j * cycShift k hk a) (fun a => UB j * cycShift k hk a) ∧
      rectKrausMap (fun a => rectKronOp (UA j * Dlam j * cycShift k hk a) (UB j * cycShift k hk a))
        (bellProj k) = pureState (vecOfMat (UA j * Dlam j * (UB j)ᵀ)) := fun j =>
    oneWayLOCC_prepares_schmidt_pure hk (UA j) (UB j) (hUA j) (hUB j) (lam j)
      (hlam_nonneg j) (hlam_sum j)
  constructor
  · constructor
    · rw [Fintype.sum_equiv e _ (fun q : Fin m × Fin k =>
          (((Real.sqrt (p q.1) : ℝ) : ℂ) • (UA q.1 * Dlam q.1 * cycShift k hk q.2))ᴴ *
          (((Real.sqrt (p q.1) : ℝ) : ℂ) • (UA q.1 * Dlam q.1 * cycShift k hk q.2)))
          (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin m,
          ∑ a : Fin k,
            (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a))ᴴ *
            (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a)) =
          (p j : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
        intro j
        have ht : ∀ a : Fin k,
            (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a))ᴴ *
            (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a)) =
            (p j : ℂ) • ((UA j * Dlam j * cycShift k hk a)ᴴ * (UA j * Dlam j * cycShift k hk a)) := by
          intro a
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          simp only [Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg j)]
        simp_rw [ht]
        rw [← Finset.smul_sum, (hpure j).1.1]
      simp_rw [hinner]
      rw [← Finset.sum_smul]
      have hsumC : ∑ j : Fin m, (p j : ℂ) = 1 := by exact_mod_cast hp_sum
      rw [hsumC, one_smul]
    · intro idx
      exact (hpure (e idx).1).1.2 (e idx).2
  · unfold rectKrausMap
    rw [Fintype.sum_equiv e _ (fun q : Fin m × Fin k =>
        rectKronOp (((Real.sqrt (p q.1) : ℝ) : ℂ) • (UA q.1 * Dlam q.1 * cycShift k hk q.2))
          (UB q.1 * cycShift k hk q.2) * bellProj k *
        (rectKronOp (((Real.sqrt (p q.1) : ℝ) : ℂ) • (UA q.1 * Dlam q.1 * cycShift k hk q.2))
          (UB q.1 * cycShift k hk q.2))ᴴ)
        (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsmul : ∀ a : Fin k,
        rectKronOp (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a))
          (UB j * cycShift k hk a) =
        ((Real.sqrt (p j) : ℝ) : ℂ) •
          rectKronOp (UA j * Dlam j * cycShift k hk a) (UB j * cycShift k hk a) := by
      intro a; ext x y
      simp only [rectKronOp, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    have ht : ∀ a : Fin k,
        rectKronOp (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a))
          (UB j * cycShift k hk a) * bellProj k *
        (rectKronOp (((Real.sqrt (p j) : ℝ) : ℂ) • (UA j * Dlam j * cycShift k hk a))
          (UB j * cycShift k hk a))ᴴ =
        (p j : ℂ) • (rectKronOp (UA j * Dlam j * cycShift k hk a) (UB j * cycShift k hk a) *
          bellProj k *
          (rectKronOp (UA j * Dlam j * cycShift k hk a) (UB j * cycShift k hk a))ᴴ) := by
      intro a
      rw [hsmul a, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg j)]
    simp_rw [ht]
    rw [← Finset.smul_sum]
    exact congr_arg ((p j : ℂ) • ·) (hpure j).2

/-- Helper: algebraic 2-term Cauchy–Schwarz inequality without square roots. -/
private lemma two_term_cs_step (k : ℕ) {x y a b : ℝ}
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hb : 0 ≤ b)
    (hxa : x ^ 2 ≤ a) (hyb : y ^ 2 ≤ (k : ℝ) * b) :
    (x + y) ^ 2 ≤ ((k : ℝ) + 1) * (a + b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_mul] at hyb
    have hy0 : y = 0 := by nlinarith
    subst hy0
    simp only [Nat.cast_zero, zero_add, add_zero, one_mul]
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hid : (k : ℝ) * (((k : ℝ) + 1) * (a + b) - (x + y) ^ 2) =
        (k : ℝ) * ((k : ℝ) + 1) * (a - x ^ 2) +
        ((k : ℝ) + 1) * ((k : ℝ) * b - y ^ 2) +
        ((k : ℝ) * x - y) ^ 2 := by ring
    have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * (a - x ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) * b - y ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ ((k : ℝ) * x - y) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ (k : ℝ) * (((k : ℝ) + 1) * (a + b) - (x + y) ^ 2) := by
      rw [hid]; linarith
    nlinarith

/-- 8. Unconditional Terhal–Horodecki pure-state bound (no `Aᴴ * A = 1` assumption):
for every finite index type `ι` and every `X : Matrix ι ι ℂ` of Schmidt rank `≤ k`,
`‖Tr X‖² ≤ k * Re Tr(Xᴴ X)`. -/
theorem unconditional_terhal_horodecki_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (X : Matrix ι ι ℂ) (hX : HasSchmidtRankLe k X) :
    ‖Matrix.trace X‖ ^ 2 ≤ (k : ℝ) * (Matrix.trace (Xᴴ * X)).re := by
  rcases hX with ⟨U, V, rfl⟩
  induction k with
  | zero =>
    have hUV : U * V = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hUV, Matrix.trace_zero]
    simp
  | succ k ih =>
    let u0 : ι → ℂ := fun i => U i 0
    let v0 : ι → ℂ := fun j => V 0 j
    let normSqU0 : ℝ := ∑ i : ι, ‖u0 i‖ ^ 2
    have hnormSq_nonneg : 0 ≤ normSqU0 := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_cases h0 : normSqU0 = 0
    · have hu0 : ∀ i : ι, u0 i = 0 := by
        intro i
        have hsq : ‖u0 i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖u0 j‖)).mp h0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      let U' : Matrix ι (Fin k) ℂ := fun i r => U i r.succ
      let V' : Matrix (Fin k) ι ℂ := fun r j => V r.succ j
      have hEq : U * V = U' * V' := by
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        have hzi : U i 0 = 0 := hu0 i
        rw [hzi, zero_mul, zero_add]
      rw [hEq]
      have hFrob_nonneg : 0 ≤ (Matrix.trace ((U' * V')ᴴ * (U' * V'))).re := by
        rw [trace_conjTranspose_mul_self_re]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hih := ih U' V'
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact le_trans hih (mul_le_mul_of_nonneg_right hk_le hFrob_nonneg)
    · have hnormSq_pos : 0 < normSqU0 := lt_of_le_of_ne hnormSq_nonneg (Ne.symm h0)
      let s : ℝ := Real.sqrt normSqU0
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hnormSq_pos
      have hs_sq : s ^ 2 = normSqU0 := Real.sq_sqrt hnormSq_nonneg
      let e : ι → ℂ := fun i => ((s⁻¹ : ℝ) : ℂ) * u0 i
      have he_norm_sq : ∑ i : ι, ‖e i‖ ^ 2 = 1 := by
        have hterm : ∀ i : ι, ‖e i‖ ^ 2 = (s ^ 2)⁻¹ * ‖u0 i‖ ^ 2 := fun i => by
          simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hs_pos)]
          ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        change (s ^ 2)⁻¹ * normSqU0 = 1
        rw [← hs_sq]
        field_simp [hs_pos.ne']
      have he_inner : ∑ i : ι, star (e i) * e i = 1 := by
        have hterm : ∀ i : ι, star (e i) * e i = ((‖e i‖ ^ 2 : ℝ) : ℂ) := fun i => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hterm]
        rw [← Complex.ofReal_sum, he_norm_sq, Complex.ofReal_one]
      let c : Fin k → ℂ := fun r => ∑ i : ι, star (e i) * U i r.succ
      let U'' : Matrix ι (Fin k) ℂ := fun i r => U i r.succ - c r * e i
      let V' : Matrix (Fin k) ι ℂ := fun r j => V r.succ j
      let w : ι → ℂ := fun j => ((s : ℝ) : ℂ) * v0 j + ∑ r : Fin k, c r * V r.succ j
      let Emat : Matrix ι ι ℂ := fun i j => e i * w j
      let X' : Matrix ι ι ℂ := U'' * V'
      have hdecomp : U * V = Emat + X' := by
        ext i j
        rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        dsimp only [Emat, X']
        rw [Matrix.mul_apply]
        dsimp only [U'', V', w]
        simp only [mul_add, Finset.mul_sum, sub_mul]
        have hes : e i * ((s : ℝ) : ℂ) = u0 i := by
          dsimp only [e]
          rw [mul_comm (((s⁻¹ : ℝ) : ℂ)) (u0 i), mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, mul_one]
        have hcancel :
            e i * ((s : ℝ) : ℂ) * v0 j +
              (∑ r : Fin k, e i * (c r * V r.succ j)) +
              (∑ r : Fin k, (U i r.succ * V r.succ j - c r * e i * V r.succ j)) =
            u0 i * v0 j + ∑ r : Fin k, U i r.succ * V r.succ j := by
          rw [hes, add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        simpa only [u0, v0, mul_assoc] using hcancel.symm
      have horth_U : ∀ r : Fin k, ∑ i : ι, star (e i) * U'' i r = 0 := by
        intro r
        simp only [U'', mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ i : ι, star (e i) * (c r * e i) = c r * ∑ i : ι, star (e i) * e i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, he_inner, mul_one]
        exact sub_self (c r)
      have horth_X' : Ematᴴ * X' = 0 := by
        ext a b
        rw [Matrix.mul_apply, Matrix.zero_apply]
        have hterm : ∀ i : ι, Ematᴴ a i * X' i b =
            star (e i) * star (w a) * ∑ r : Fin k, U'' i r * V' r b := fun i => by
          rw [Matrix.conjTranspose_apply]
          dsimp only [Emat, X']
          rw [Matrix.mul_apply, star_mul, mul_comm (star (w a)) (star (e i))]
        simp_rw [hterm]
        have hswap :
            ∑ i : ι, star (e i) * star (w a) * ∑ r : Fin k, U'' i r * V' r b =
            star (w a) * ∑ r : Fin k, (∑ i : ι, star (e i) * U'' i r) * V' r b := by
          rw [Finset.mul_sum]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
        rw [hswap]
        simp_rw [horth_U, zero_mul, Finset.sum_const_zero, mul_zero]
      have horth_X'_adj : X'ᴴ * Emat = 0 := by
        have h := congr_arg Matrix.conjTranspose horth_X'
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
      have hpyth : (Matrix.trace ((U * V)ᴴ * (U * V))).re =
          (∑ j : ι, ‖w j‖ ^ 2) + (Matrix.trace (X'ᴴ * X')).re := by
        rw [hdecomp, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          horth_X', horth_X'_adj, add_zero, zero_add, Matrix.trace_add, Complex.add_re]
        congr 1
        rw [trace_conjTranspose_mul_self_re]
        have hE : ∑ i : ι, ∑ j : ι, ‖Emat i j‖ ^ 2 =
            (∑ i : ι, ‖e i‖ ^ 2) * (∑ j : ι, ‖w j‖ ^ 2) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Emat, norm_mul, mul_pow]
        rw [hE, he_norm_sq, one_mul]
      have hE_tr : ‖Matrix.trace Emat‖ ^ 2 ≤ ∑ j : ι, ‖w j‖ ^ 2 := by
        have htri : ‖Matrix.trace Emat‖ ≤ ∑ i : ι, ‖e i‖ * ‖w i‖ := by
          simp only [Matrix.trace, Emat]
          calc
            ‖∑ i : ι, e i * w i‖ ≤ ∑ i : ι, ‖e i * w i‖ := norm_sum_le _ _
            _ = ∑ i : ι, ‖e i‖ * ‖w i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
        calc
          ‖Matrix.trace Emat‖ ^ 2 ≤ (∑ i : ι, ‖e i‖ * ‖w i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ i : ι, ‖e i‖ ^ 2) * (∑ i : ι, ‖w i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖e i‖) (fun i => ‖w i‖)
          _ = ∑ i : ι, ‖w i‖ ^ 2 := by rw [he_norm_sq, one_mul]
      have hX'_tr : ‖Matrix.trace X'‖ ^ 2 ≤ (k : ℝ) * (Matrix.trace (X'ᴴ * X')).re := ih U'' V'
      have hX'_frob_nonneg : 0 ≤ (Matrix.trace (X'ᴴ * X')).re := by
        rw [trace_conjTranspose_mul_self_re]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have htr_tri : ‖Matrix.trace (U * V)‖ ≤ ‖Matrix.trace Emat‖ + ‖Matrix.trace X'‖ := by
        rw [hdecomp, Matrix.trace_add]
        exact norm_add_le _ _
      rw [hpyth]
      have hstep := two_term_cs_step k (norm_nonneg _) (norm_nonneg _) hX'_frob_nonneg hE_tr hX'_tr
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htr_tri 2) hstep

/-- 9. Unconditional Terhal–Horodecki mixed-state bound: for every `d > 0` and
every bipartite matrix `ρ` with `IsSchmidtNumberLe k ρ`,
`Re Tr(bellProj d * ρ) ≤ (k / d) * Re Tr(ρ)`. -/
theorem unconditional_terhal_horodecki_mixed (d k : ℕ) (hd : 0 < d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hρ : IsSchmidtNumberLe k ρ) :
    (Matrix.trace (bellProj d * ρ)).re ≤ ((k : ℝ) / (d : ℝ)) * (Matrix.trace ρ).re := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases hρ with ⟨m, w, X, hw, hr, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    trace_mul_pureState, trace_pureState_vecOfMat_re]
  have hbell :
      (star (vecOfMat (X j)) ⬝ᵥ (bellProj d).mulVec (vecOfMat (X j))).re =
        ‖Matrix.trace (X j)‖ ^ 2 / (d : ℝ) := by
    have h := BellOverlap.bell_overlap_eq_trace_norm_sq d (X j)
    change (star (fun p : Fin d × Fin d => X j p.1 p.2) ⬝ᵥ
      (bellProj d).mulVec (fun p : Fin d × Fin d => X j p.1 p.2)).re = _
    rw [h, Complex.ofReal_re]
  rw [hbell]
  have hpure := unconditional_terhal_horodecki_pure (X j) (hr j)
  have hdiv : ‖Matrix.trace (X j)‖ ^ 2 / (d : ℝ) ≤
      ((k : ℝ) / (d : ℝ)) * (Matrix.trace ((X j)ᴴ * X j)).re := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpure hd_pos.le
  calc
    w j * (‖Matrix.trace (X j)‖ ^ 2 / (d : ℝ))
        ≤ w j * (((k : ℝ) / (d : ℝ)) * (Matrix.trace ((X j)ᴴ * X j)).re) :=
          mul_le_mul_of_nonneg_left hdiv (hw j)
    _ = ((k : ℝ) / (d : ℝ)) * (w j * (Matrix.trace ((X j)ᴴ * X j)).re) := by ring

/-- 10. Unconditional isotropic Schmidt-number lower bound: if `IsSchmidtNumberLe k (isoState d F)`
(`d ≥ 2`), then `d * F ≤ k`. -/
theorem unconditional_isoState_schmidt_lower_bound (d k : ℕ) (hd : 2 ≤ d) (F : ℝ)
    (hρ : IsSchmidtNumberLe k (isoState d F)) :
    (d : ℝ) * F ≤ (k : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have h := unconditional_terhal_horodecki_mixed d k hd_pos (isoState d F) hρ
  rw [isoState_fidelity d hd_pos F, isoState_trace d hd F] at h
  simp only [Complex.ofReal_re, Complex.one_re, mul_one] at h
  have hmul := mul_le_mul_of_nonneg_left h hdR_pos.le
  rwa [mul_div_cancel₀ _ hdR_pos.ne'] at hmul

/-- 11. Unconditional operational LOCC converse for isotropic states: if `isoState d F`
(`d ≥ 2`) is prepared from `bellProj k` (`0 < k`) by any separable / LOCC Kraus channel,
then `d * F ≤ k`. -/
theorem unconditional_locc_isoState_converse {r : ℕ} (d k : ℕ) (hd : 2 ≤ d) (hk : 0 < k) (F : ℝ)
    (A : Fin r → Matrix (Fin d) (Fin k) ℂ) (B : Fin r → Matrix (Fin d) (Fin k) ℂ)
    (hprep : rectKrausMap (fun a => rectKronOp (A a) (B a)) (bellProj k) = isoState d F) :
    (d : ℝ) * F ≤ (k : ℝ) := by
  have hSN : IsSchmidtNumberLe k (isoState d F) := by
    rw [← hprep]
    exact isSchmidtNumberLe_rect_sep_kraus A B (bellProj_isSchmidtNumberLe k hk)
  exact unconditional_isoState_schmidt_lower_bound d k hd F hSN

/-- Helper: a vector `v : Fin D → ℂ` supported on at most `k` coordinates gives a
diagonal matrix of Schmidt rank at most `k`. -/
private lemma hasSchmidtRankLe_diagonal_of_support {D k : ℕ}
    (v : Fin D → ℂ) (s : Finset (Fin D)) (hs : s.card ≤ k)
    (hsupp : ∀ x : Fin D, x ∉ s → v x = 0) :
    HasSchmidtRankLe k (Matrix.diagonal v) := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let U : Matrix (Fin D) (Fin k) ℂ :=
    fun x r => if hr : r.1 < s.card then (if x = (e ⟨r.1, hr⟩).1 then v x else 0) else 0
  let V : Matrix (Fin k) (Fin D) ℂ :=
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
            have hs_eq : (⟨x, hx⟩ : s) = e ⟨r.1, hlt⟩ := Subtype.ext heq
            have hj_eq : j0 = ⟨r.1, hlt⟩ := by
              dsimp only [j0]
              rw [hs_eq]
              exact s.equivFin.apply_symm_apply ⟨r.1, hlt⟩
            exact (congr_arg Fin.val hj_eq).symm
          simp [U, V, hlt, hne]
        · simp [U, V, hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hv0 : v x = 0 := hsupp x hx
      rw [hv0]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hlt : r.1 < s.card
      · by_cases hxe : x = (e ⟨r.1, hlt⟩).1
        · dsimp only [U, V]
          simp only [hlt, ↓reduceDIte, hxe, ↓reduceIte, mul_one]
          rw [← hxe, hv0]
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

/-- 12. Maximally correlated coherence-to-Schmidt embedding: `HasFactorWidthLe k K`
implies `IsSchmidtNumberLe k (mcEmbed K)`, with exact trace and Bell-fidelity preservation. -/
theorem hasFactorWidthLe_mcEmbed_schmidt {D k : ℕ} (K : Matrix (Fin D) (Fin D) ℂ)
    (hK : HasFactorWidthLe k K) :
    IsSchmidtNumberLe k (mcEmbed K) ∧
    Matrix.trace (mcEmbed K) = Matrix.trace K ∧
    Matrix.trace (bellProj D * mcEmbed K) =
      ((1 / (D : ℝ) : ℝ) : ℂ) * ∑ x : Fin D, ∑ y : Fin D, K x y := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hK with ⟨m, w, v, hw, hsupp, rfl⟩
    refine ⟨m, w, fun j => Matrix.diagonal (v j), hw, fun j => ?_, ?_⟩
    · rcases hsupp j with ⟨s, hs, hv⟩
      exact hasSchmidtRankLe_diagonal_of_support (v j) s hs hv
    · ext p q
      simp only [mcEmbed, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        pureState, vecOfMat, Matrix.diagonal_apply]
      by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]
  · simp only [Matrix.trace, Matrix.diag_apply, mcEmbed, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellProj, bellVec,
      mcEmbed, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin D,
        ∑ j : Fin D, ∑ a : Fin D, ∑ b : Fin D,
          ((1 / (D : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
            star (if a = b then (1 : ℂ) else 0) *
            (if a = b ∧ i = j then K a i else 0) =
        ((1 / (D : ℝ) : ℝ) : ℂ) * ∑ a : Fin D, K a i := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hji
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Finset.mul_sum, Finset.sum_comm]

/-- 13. Finite-ensemble isotropic twirling preserves `IsSchmidtNumberLe k`. -/
theorem twirl_preserves_isSchmidtNumberLe {m d k : ℕ}
    (p : Fin m → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a)
    (U : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hρ : IsSchmidtNumberLe k ρ) :
    IsSchmidtNumberLe k (twirl p U ρ) := by
  let A : Fin m → Matrix (Fin d) (Fin d) ℂ := fun a =>
    ((Real.sqrt (p a) : ℝ) : ℂ) • U a
  let B : Fin m → Matrix (Fin d) (Fin d) ℂ := fun a =>
    (U a).map star
  have htw : twirl p U ρ = krausMap (fun a => kronOp (A a) (B a)) ρ := by
    unfold twirl krausMap
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    have hK : kronOp (A a) (B a) = ((Real.sqrt (p a) : ℝ) : ℂ) • kronConj (U a) := by
      ext x y
      simp only [kronOp, kronConj, A, B, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, mul_assoc]
    rw [hK, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    congr 1
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg a)]
  rw [htw]
  exact isSchmidtNumberLe_sep_kraus A B hρ

/-- 14. Submultiplicativity of Schmidt number under bipartite tensor products. -/
theorem bipartiteTensor_isSchmidtNumberLe_mul {nA₁ nB₁ nA₂ nB₂ : Type*}
    {k₁ k₂ : ℕ}
    {ρ₁ : Matrix (nA₁ × nB₁) (nA₁ × nB₁) ℂ}
    {ρ₂ : Matrix (nA₂ × nB₂) (nA₂ × nB₂) ℂ}
    (h₁ : IsSchmidtNumberLe k₁ ρ₁) (h₂ : IsSchmidtNumberLe k₂ ρ₂) :
    IsSchmidtNumberLe (k₁ * k₂) (bipartiteTensor ρ₁ ρ₂) := by
  rcases h₁ with ⟨m₁, w₁, X₁, hw₁, hr₁, rfl⟩
  rcases h₂ with ⟨m₂, w₂, X₂, hw₂, hr₂, rfl⟩
  let em : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
  let ek : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  refine ⟨m₁ * m₂,
    fun idx => w₁ (em idx).1 * w₂ (em idx).2,
    fun idx a b => X₁ (em idx).1 a.1 b.1 * X₂ (em idx).2 a.2 b.2,
    fun idx => mul_nonneg (hw₁ (em idx).1) (hw₂ (em idx).2),
    fun idx => ?_, ?_⟩
  · rcases hr₁ (em idx).1 with ⟨U₁, V₁, hX₁⟩
    rcases hr₂ (em idx).2 with ⟨U₂, V₂, hX₂⟩
    let U12 : Matrix (nA₁ × nA₂) (Fin (k₁ * k₂)) ℂ :=
      fun a r => U₁ a.1 (ek r).1 * U₂ a.2 (ek r).2
    let V12 : Matrix (Fin (k₁ * k₂)) (nB₁ × nB₂) ℂ :=
      fun r b => V₁ (ek r).1 b.1 * V₂ (ek r).2 b.2
    refine ⟨U12, V12, ?_⟩
    ext a b
    dsimp only
    rw [hX₁, hX₂, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [U12, V12]
    symm
    rw [Fintype.sum_equiv ek _ (fun q : Fin k₁ × Fin k₂ =>
        (U₁ a.1 q.1 * U₂ a.2 q.2) * (V₁ q.1 b.1 * V₂ q.2 b.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  · ext p q
    simp only [bipartiteTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState, vecOfMat]
    rw [Fintype.sum_equiv em _ (fun s : Fin m₁ × Fin m₂ =>
        ((w₁ s.1 * w₂ s.2 : ℝ) : ℂ) *
        ((X₁ s.1 p.1.1 p.2.1 * X₂ s.2 p.1.2 p.2.2) *
          star (X₁ s.1 q.1.1 q.2.1 * X₂ s.2 q.1.2 q.2.2))) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_mul, star_mul]
    ring

/-- 15. Unconditional two-copy joint Bell-fidelity and Schmidt-number lower bound:
for `2 ≤ d₁`, `2 ≤ d₂`, if `IsSchmidtNumberLe k (bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂))`,
then `(d₁ * F₁) * (d₂ * F₂) ≤ k`. -/
theorem bipartiteTensor_isoState_schmidt_lower_bound (d₁ d₂ k : ℕ)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (F₁ F₂ : ℝ)
    (hSN : IsSchmidtNumberLe k (bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂))) :
    ((d₁ : ℝ) * F₁) * ((d₂ : ℝ) * F₂) ≤ (k : ℝ) := by
  have hd₁_pos : 0 < d₁ := by omega
  have hd₂_pos : 0 < d₂ := by omega
  have hd_pos : 0 < d₁ * d₂ := Nat.mul_pos hd₁_pos hd₂_pos
  have hdR_pos : (0 : ℝ) < ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hd_pos
  let e : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
  let ρ : Matrix (Fin (d₁ * d₂) × Fin (d₁ * d₂)) (Fin (d₁ * d₂) × Fin (d₁ * d₂)) ℂ :=
    fun p q => bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)
      (e.symm p.1, e.symm p.2) (e.symm q.1, e.symm q.2)
  have hρ_SN : IsSchmidtNumberLe k ρ := by
    rcases hSN with ⟨m, w, X, hw, hr, hsum⟩
    refine ⟨m, w, fun j a b => X j (e.symm a) (e.symm b), hw, fun j => ?_, ?_⟩
    · rcases hr j with ⟨U, V, hXj⟩
      refine ⟨fun a r => U (e.symm a) r, fun r b => V r (e.symm b), ?_⟩
      ext a b
      dsimp only
      rw [hXj]
      rfl
    · ext p q
      have h := congr_fun (congr_fun hsum (e.symm p.1, e.symm p.2)) (e.symm q.1, e.symm q.2)
      simpa only [ρ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, vecOfMat] using h
  have htr_ρ : Matrix.trace ρ = 1 := by
    have htr_tensor :
        Matrix.trace (bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)) =
          Matrix.trace (isoState d₁ F₁) * Matrix.trace (isoState d₂ F₂) := by
      simp only [Matrix.trace, Matrix.diag_apply, bipartiteTensor, Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul_sum]
    have hreindex : Matrix.trace ρ =
        Matrix.trace (bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)) := by
      simp only [Matrix.trace, Matrix.diag_apply, ρ]
      exact Fintype.sum_equiv (Equiv.prodCongr e.symm e.symm)
        (fun p => bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)
          (e.symm p.1, e.symm p.2) (e.symm p.1, e.symm p.2))
        (fun p => bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂) p p)
        (fun _ => rfl)
    rw [hreindex, htr_tensor, isoState_trace d₁ hd₁ F₁, isoState_trace d₂ hd₂ F₂, mul_one]
  have hfid_ρ : Matrix.trace (bellProj (d₁ * d₂) * ρ) = ((F₁ * F₂ : ℝ) : ℂ) := by
    have hbell_eq : ∀ p q : Fin (d₁ * d₂) × Fin (d₁ * d₂),
        bellProj (d₁ * d₂) p q =
          bipartiteTensor (bellProj d₁) (bellProj d₂)
            (e.symm p.1, e.symm p.2) (e.symm q.1, e.symm q.2) := by
      intro p q
      simp only [bellProj, bellVec, bipartiteTensor]
      have h1 : (p.1 = p.2) ↔ (e.symm p.1).1 = (e.symm p.2).1 ∧ (e.symm p.1).2 = (e.symm p.2).2 := by
        rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
      have h2 : (q.1 = q.2) ↔ (e.symm q.1).1 = (e.symm q.2).1 ∧ (e.symm q.1).2 = (e.symm q.2).2 := by
        rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
      by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
      · simp only [hp, hq, ↓reduceIte, star_one, mul_one]
        push_cast
        ring
      · have hq' : ¬((e.symm q.1).1 = (e.symm q.2).1 ∧ (e.symm q.1).2 = (e.symm q.2).2) :=
          mt h2.mpr hq
        simp only [hp, hq, ↓reduceIte, star_zero, mul_zero]
        by_cases hqa : (e.symm q.1).1 = (e.symm q.2).1
        · have hqb : (e.symm q.1).2 ≠ (e.symm q.2).2 := fun h => hq' ⟨hqa, h⟩
          simp [hqb]
        · simp [hqa]
      · have hp' : ¬((e.symm p.1).1 = (e.symm p.2).1 ∧ (e.symm p.1).2 = (e.symm p.2).2) :=
          mt h1.mpr hp
        simp only [hp, ↓reduceIte, mul_zero, zero_mul]
        by_cases hpa : (e.symm p.1).1 = (e.symm p.2).1
        · have hpb : (e.symm p.1).2 ≠ (e.symm p.2).2 := fun h => hp' ⟨hpa, h⟩
          simp [hpb]
        · simp [hpa]
      · have hp' : ¬((e.symm p.1).1 = (e.symm p.2).1 ∧ (e.symm p.1).2 = (e.symm p.2).2) :=
          mt h1.mpr hp
        simp only [hp, ↓reduceIte, mul_zero, zero_mul]
        by_cases hpa : (e.symm p.1).1 = (e.symm p.2).1
        · have hpb : (e.symm p.1).2 ≠ (e.symm p.2).2 := fun h => hp' ⟨hpa, h⟩
          simp [hpb]
        · simp [hpa]
    have hreindex :
        Matrix.trace (bellProj (d₁ * d₂) * ρ) =
          Matrix.trace (bipartiteTensor (bellProj d₁) (bellProj d₂) *
            bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      dsimp only [ρ]
      simp_rw [hbell_eq]
      let ep := Equiv.prodCongr e.symm e.symm
      change ∑ p : Fin (d₁ * d₂) × Fin (d₁ * d₂),
          ∑ r : Fin (d₁ * d₂) × Fin (d₁ * d₂),
            bipartiteTensor (bellProj d₁) (bellProj d₂) (ep p) (ep r) *
            bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂) (ep r) (ep p) = _
      rw [Fintype.sum_equiv ep _ (fun p =>
          ∑ r : Fin (d₁ * d₂) × Fin (d₁ * d₂),
            bipartiteTensor (bellProj d₁) (bellProj d₂) p (ep r) *
            bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂) (ep r) p) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact Fintype.sum_equiv ep
        (fun r => bipartiteTensor (bellProj d₁) (bellProj d₂) p (ep r) *
          bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂) (ep r) p)
        (fun r => bipartiteTensor (bellProj d₁) (bellProj d₂) p r *
          bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂) r p)
        (fun _ => rfl)
    have hmul_tr :
        Matrix.trace (bipartiteTensor (bellProj d₁) (bellProj d₂) *
          bipartiteTensor (isoState d₁ F₁) (isoState d₂ F₂)) =
        Matrix.trace (bellProj d₁ * isoState d₁ F₁) *
          Matrix.trace (bellProj d₂ * isoState d₂ F₂) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bipartiteTensor,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁' _ => Finset.sum_congr rfl fun d₂' _ => by ring
    rw [hreindex, hmul_tr, isoState_fidelity d₁ hd₁_pos F₁, isoState_fidelity d₂ hd₂_pos F₂,
      Complex.ofReal_mul]
  have h := unconditional_terhal_horodecki_mixed (d₁ * d₂) k hd_pos ρ hρ_SN
  rw [hfid_ρ, htr_ρ] at h
  simp only [Complex.ofReal_re, Complex.one_re, mul_one] at h
  have hmul := mul_le_mul_of_nonneg_left h hdR_pos.le
  rw [mul_div_cancel₀ _ hdR_pos.ne'] at hmul
  have hcast : ((d₁ * d₂ : ℕ) : ℝ) * (F₁ * F₂) = ((d₁ : ℝ) * F₁) * ((d₂ : ℝ) * F₂) := by
    push_cast; ring
  linarith

end IsotropicZeroErrorSchmidt.LOCCOperationalBridge

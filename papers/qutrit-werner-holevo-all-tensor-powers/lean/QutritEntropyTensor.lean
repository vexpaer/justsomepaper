import QutritEntropy

/-!
# n-copy grouped tensorization and separability preservation for the E9 finite twirl

Formalizes §2 of `LEAN-ENTROPY-BRIDGE.md`:
1. Grouped coordinates `CopyN n ≃ GroupedN n` (`A^n : B^n`), tensorized projector
   `P_n n = P_-^{⊗ n}` with `P_n_hermitian`, `P_n_idem`, and `P_n_trace = 3^n`.
2. Independent `n`-copy local signed-permutation twirl `twirlN n`, proving
   `twirlN_mul_P_n : twirlN n X * P_n n = (Tr(P_n n * X) / 3^n) • P_n n`
   for every complex matrix `X` by factoring product matrices and extending
   linearly over the elementary matrix basis.
3. Trace, `P_n`-overlap, Hermiticity, and positive-semidefiniteness (quadratic
   form) preservation under `twirlN n`.
4. Preservation of the convex hull of normalized pure product density matrices
   across the grouped cut `A^n : B^n` (`twirlN_preserves_separable`).
-/

open scoped BigOperators Matrix

namespace QutritWernerHolevo.Entropy.Tensor

open QutritWernerHolevo.Entropy

abbrev CopyN (n : ℕ) := Fin n → TwoQ
abbrev PartyN (n : ℕ) := Fin n → Fin 3
abbrev GroupedN (n : ℕ) := PartyN n × PartyN n
abbrev SignedPermN (n : ℕ) := Fin n → SignedPerm

/-- Explicit reindexing equivalence between `n` pairs `A_i B_i` and the
    grouped bipartition `A^n : B^n`. -/
def groupEquiv (n : ℕ) : CopyN n ≃ GroupedN n where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun g i := (g.1 i, g.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_signedPermN (n : ℕ) : Fintype.card (SignedPermN n) = 48 ^ n := by
  rw [Fintype.card_fun, card_signedPerm, Fintype.card_fin]

/-- Product matrix `(⊗ᵢ Mᵢ)` on `CopyN n`. -/
def prodMat {n : ℕ} (M : Fin n → Matrix TwoQ TwoQ ℂ) :
    Matrix (CopyN n) (CopyN n) ℂ :=
  fun p q => ∏ i : Fin n, M i (p i) (q i)

theorem prodMat_conjTranspose {n : ℕ} (M : Fin n → Matrix TwoQ TwoQ ℂ) :
    (prodMat M)ᴴ = prodMat (fun i => (M i)ᴴ) := by
  ext p q
  simp only [Matrix.conjTranspose_apply, prodMat, Complex.star_def, map_prod]

theorem prodMat_mul {n : ℕ} (M N : Fin n → Matrix TwoQ TwoQ ℂ) :
    prodMat M * prodMat N = prodMat (fun i => M i * N i) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [prodMat]
  trans ∑ r : CopyN n, ∏ i : Fin n, (M i (p i) (r i) * N i (r i) (q i))
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.prod_mul_distrib]
  · rw [← Fintype.prod_sum (fun i : Fin n => fun x : TwoQ => M i (p i) x * N i x (q i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Matrix.mul_apply]

theorem prodMat_trace {n : ℕ} (M : Fin n → Matrix TwoQ TwoQ ℂ) :
    Matrix.trace (prodMat M) = ∏ i : Fin n, Matrix.trace (M i) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, prodMat]
  rw [← Fintype.prod_sum (fun i : Fin n => fun x : TwoQ => M i x x)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.trace]
  rfl

theorem prodMat_one (n : ℕ) :
    prodMat (fun _ : Fin n => (1 : Matrix TwoQ TwoQ ℂ)) = 1 := by
  ext p q
  simp only [prodMat, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right (fun hp => (h hp).elim)]
    have hex : ∃ i : Fin n, p i ≠ q i := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Tensorized antisymmetric projector `P = P_-^{⊗ n}` on `CopyN n`. -/
noncomputable def P_n (n : ℕ) : Matrix (CopyN n) (CopyN n) ℂ :=
  prodMat (fun _ : Fin n => Pminus)

theorem P_n_hermitian (n : ℕ) : (P_n n)ᴴ = P_n n := by
  unfold P_n
  rw [prodMat_conjTranspose]
  simp [Pminus_hermitian]

theorem P_n_idem (n : ℕ) : P_n n * P_n n = P_n n := by
  unfold P_n
  rw [prodMat_mul]
  simp [Pminus_idem]

theorem P_n_trace (n : ℕ) : Matrix.trace (P_n n) = (3 : ℂ) ^ n := by
  unfold P_n
  rw [prodMat_trace]
  simp [Pminus_trace]

/-- Unitarity of the single-copy tensor action `U_g ⊗ U_g`. -/
theorem pairAction_conjTranspose_mul (g : SignedPerm) :
    (pairAction g)ᴴ * pairAction g = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (pairAction g)ᴴ (i, j) (a, b) * pairAction g (a, b) (k, l)) =
      ((signedPermMat g)ᴴ * signedPermMat g) i k *
      ((signedPermMat g)ᴴ * signedPermMat g) j l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairAction, star_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  calc
    (∑ a : Fin 3, ∑ b : Fin 3, (pairAction g)ᴴ (i, j) (a, b) * pairAction g (a, b) (k, l))
        = ((signedPermMat g)ᴴ * signedPermMat g) i k *
          ((signedPermMat g)ᴴ * signedPermMat g) j l := hfac
    _ = (1 : Matrix (Fin 3) (Fin 3) ℂ) i k * (1 : Matrix (Fin 3) (Fin 3) ℂ) j l := by
          rw [signedPermMat_conjTranspose_mul]
    _ = (1 : Matrix TwoQ TwoQ ℂ) (i, j) (k, l) := by
          simp only [Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

theorem pairAction_mul_conjTranspose (g : SignedPerm) :
    pairAction g * (pairAction g)ᴴ = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3, pairAction g (i, j) (a, b) * (pairAction g)ᴴ (a, b) (k, l)) =
      (signedPermMat g * (signedPermMat g)ᴴ) i k *
      (signedPermMat g * (signedPermMat g)ᴴ) j l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairAction, star_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfac, signedPermMat_mul_conjTranspose]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- Local `n`-copy signed-permutation tensor action `⊗ᵢ (U_{gᵢ} ⊗ U_{gᵢ})`. -/
def localActionN {n : ℕ} (g : SignedPermN n) : Matrix (CopyN n) (CopyN n) ℂ :=
  prodMat (fun i => pairAction (g i))

theorem localActionN_conjTranspose_mul {n : ℕ} (g : SignedPermN n) :
    (localActionN g)ᴴ * localActionN g = 1 := by
  unfold localActionN
  rw [prodMat_conjTranspose, prodMat_mul]
  simp_rw [pairAction_conjTranspose_mul]
  exact prodMat_one n

theorem localActionN_mul_conjTranspose {n : ℕ} (g : SignedPermN n) :
    localActionN g * (localActionN g)ᴴ = 1 := by
  unfold localActionN
  rw [prodMat_conjTranspose, prodMat_mul]
  simp_rw [pairAction_mul_conjTranspose]
  exact prodMat_one n

/-- Normalized `n`-copy local signed-permutation twirl `T_n = T^{⊗ n}`. -/
noncomputable def twirlN (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ) :
    Matrix (CopyN n) (CopyN n) ℂ :=
  ((48 : ℂ) ^ n)⁻¹ • ∑ g : SignedPermN n, localActionN g * X * (localActionN g)ᴴ

theorem twirlN_add (n : ℕ) (X Y : Matrix (CopyN n) (CopyN n) ℂ) :
    twirlN n (X + Y) = twirlN n X + twirlN n Y := by
  unfold twirlN
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

theorem twirlN_smul (n : ℕ) (c : ℂ) (X : Matrix (CopyN n) (CopyN n) ℂ) :
    twirlN n (c • X) = c • twirlN n X := by
  unfold twirlN
  have h : (∑ g : SignedPermN n, localActionN g * (c • X) * (localActionN g)ᴴ) =
      c • ∑ g : SignedPermN n, localActionN g * X * (localActionN g)ᴴ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h, smul_comm]

theorem twirlN_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (CopyN n) (CopyN n) ℂ) :
    twirlN n (∑ i ∈ s, f i) = ∑ i ∈ s, twirlN n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold twirlN
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, twirlN_add, ih, Finset.sum_insert ha]

theorem twirlN_prodMat {n : ℕ} (M : Fin n → Matrix TwoQ TwoQ ℂ) :
    twirlN n (prodMat M) = prodMat (fun i => twirl (M i)) := by
  ext p q
  unfold twirlN
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, prodMat, twirl]
  have hconj : ∀ g : SignedPermN n,
      (localActionN g * prodMat M * (localActionN g)ᴴ) p q =
      ∏ i : Fin n, (pairAction (g i) * M i * (pairAction (g i))ᴴ) (p i) (q i) := by
    intro g
    unfold localActionN
    rw [prodMat_conjTranspose, prodMat_mul, prodMat_mul]
    rfl
  simp_rw [hconj]
  rw [← Fintype.prod_sum
    (fun i : Fin n => fun gi : SignedPerm =>
      (pairAction gi * M i * (pairAction gi)ᴴ) (p i) (q i))]
  have h48 : ((48 : ℂ) ^ n)⁻¹ = ∏ _i : Fin n, (48 : ℂ)⁻¹ := by
    simp [Finset.prod_const]
  rw [h48, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [twirlSum, Matrix.sum_apply]

theorem twirlN_mul_P_n_prodMat {n : ℕ} (M : Fin n → Matrix TwoQ TwoQ ℂ) :
    twirlN n (prodMat M) * P_n n =
      (Matrix.trace (P_n n * prodMat M) / (3 : ℂ) ^ n) • P_n n := by
  rw [twirlN_prodMat]
  unfold P_n
  rw [prodMat_mul, prodMat_mul, prodMat_trace]
  ext p q
  simp only [prodMat, Matrix.smul_apply, smul_eq_mul]
  have hstep : ∀ i : Fin n,
      (twirl (M i) * Pminus) (p i) (q i) =
      (Matrix.trace (Pminus * M i) / 3) * Pminus (p i) (q i) := by
    intro i
    have h := congrArg (fun A : Matrix TwoQ TwoQ ℂ => A (p i) (q i)) (twirl_mul_Pminus (M i))
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  simp_rw [hstep]
  rw [Finset.prod_mul_distrib]
  apply congrArg (· * ∏ i : Fin n, Pminus (p i) (q i))
  have h3 : (∏ i : Fin n, Matrix.trace (Pminus * M i) / (3 : ℂ)) =
      (∏ i : Fin n, Matrix.trace (Pminus * M i)) / (3 : ℂ) ^ n := by
    rw [Finset.prod_div_distrib]
    simp [Finset.prod_const]
  exact h3

private def elemTwo (a b : TwoQ) : Matrix TwoQ TwoQ ℂ :=
  fun u v => if u = a ∧ v = b then 1 else 0

private lemma elem_decomp {n : ℕ} (X : Matrix (CopyN n) (CopyN n) ℂ) :
    X = ∑ r : CopyN n, ∑ s : CopyN n,
      X r s • prodMat (fun i => elemTwo (r i) (s i)) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, prodMat, elemTwo]
  have hprod : ∀ r s : CopyN n,
      (∏ i : Fin n, if p i = r i ∧ q i = s i then (1 : ℂ) else 0) =
      if p = r ∧ q = s then 1 else 0 := by
    intro r s
    by_cases h : p = r ∧ q = s
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]
      have hex : ∃ i : Fin n, ¬(p i = r i ∧ q i = s i) := by
        by_contra hall
        push_neg at hall
        exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hprod]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro s _
    simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Full `n`-copy grouped twirl identity (`LEAN-ENTROPY-BRIDGE.md` §2):
    `T_n(X) * P = (Tr(P * X) / 3^n) • P` for every complex matrix `X`. -/
theorem twirlN_mul_P_n (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ) :
    twirlN n X * P_n n = (Matrix.trace (P_n n * X) / (3 : ℂ) ^ n) • P_n n := by
  conv_lhs => rw [elem_decomp X]
  conv_rhs => rw [elem_decomp X]
  rw [twirlN_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_div, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [twirlN_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_div, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [twirlN_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc, ← smul_smul, twirlN_mul_P_n_prodMat]

theorem twirlN_trace (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ) :
    Matrix.trace (twirlN n X) = Matrix.trace X := by
  unfold twirlN
  rw [Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ g : SignedPermN n,
      Matrix.trace (localActionN g * X * (localActionN g)ᴴ) = Matrix.trace X := by
    intro g
    rw [Matrix.trace_mul_comm (localActionN g * X) (localActionN g)ᴴ,
      ← Matrix.mul_assoc, localActionN_conjTranspose_mul, Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_signedPermN, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, ← mul_assoc]
  have hne : ((48 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [inv_mul_cancel₀ hne, one_mul]

theorem twirlN_overlap (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ) :
    Matrix.trace (P_n n * twirlN n X) = Matrix.trace (P_n n * X) := by
  rw [Matrix.trace_mul_comm (P_n n) (twirlN n X), twirlN_mul_P_n,
    Matrix.trace_smul, P_n_trace, smul_eq_mul]
  have hne : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact div_mul_cancel₀ _ hne

theorem twirlN_hermitian (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ) (hX : Xᴴ = X) :
    (twirlN n X)ᴴ = twirlN n X := by
  unfold twirlN
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hinv : star (((48 : ℂ) ^ n)⁻¹) = ((48 : ℂ) ^ n)⁻¹ := by
    simp [map_inv₀, map_pow]
  rw [hinv]
  apply congrArg (((48 : ℂ) ^ n)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_assoc]

theorem twirlN_quad_nonneg (n : ℕ) (X : Matrix (CopyN n) (CopyN n) ℂ)
    (hpsd : ∀ v : CopyN n → ℂ, 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re) :
    ∀ v : CopyN n → ℂ, 0 ≤ (star v ⬝ᵥ (twirlN n X *ᵥ v)).re := by
  intro v
  unfold twirlN
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum]
  have hinv : (((48 : ℂ) ^ n)⁻¹ : ℂ) = (((48 : ℝ) ^ n)⁻¹ : ℝ) := by
    push_cast; rfl
  rw [hinv, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  apply mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n))
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro g _
  have hquad : star v ⬝ᵥ ((localActionN g * X * (localActionN g)ᴴ) *ᵥ v) =
      star ((localActionN g)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((localActionN g)ᴴ *ᵥ v)) := by
    symm
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hquad]
  exact hpsd ((localActionN g)ᴴ *ᵥ v)

/-! ### Separable density operators across `A^n : B^n` and twirl invariance -/

/-- Pure rank-1 operator `|v⟩⟨v|`. -/
def pureState {α : Type*} (v : α → ℂ) : Matrix α α ℂ :=
  fun p q => v p * star (v q)

/-- Product vector `a ⊗ b` viewed on `CopyN n` via `groupEquiv n`. -/
def prodVec {n : ℕ} (a b : PartyN n → ℂ) : CopyN n → ℂ :=
  fun p => a (groupEquiv n p).1 * b (groupEquiv n p).2

/-- Unit-norm vector condition `∑ |v_p|^2 = 1`. -/
def IsNormalizedVec {α : Type*} [Fintype α] (v : α → ℂ) : Prop :=
  ∑ p : α, ‖v p‖ ^ 2 = 1

/-- Normalized pure product state `|a⟩⟨a| ⊗ |b⟩⟨b|` across `A^n : B^n`. -/
def IsPureProdState (n : ℕ) (ρ : Matrix (CopyN n) (CopyN n) ℂ) : Prop :=
  ∃ a b : PartyN n → ℂ, IsNormalizedVec a ∧ IsNormalizedVec b ∧
    ρ = pureState (prodVec a b)

/-- Finite convex combination of normalized pure product states across `A^n : B^n`. -/
def IsSeparableState (n : ℕ) (ρ : Matrix (CopyN n) (CopyN n) ℂ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (ρs : Fin k → Matrix (CopyN n) (CopyN n) ℂ),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin k, w i = 1) ∧
    (∀ i, IsPureProdState n (ρs i)) ∧ ρ = ∑ i : Fin k, (w i : ℂ) • ρs i

/-- Single-party local unitary `U_g^A = ⊗ᵢ U_{gᵢ}` on `PartyN n`. -/
def localUnitA {n : ℕ} (g : SignedPermN n) : Matrix (PartyN n) (PartyN n) ℂ :=
  fun u v => ∏ i : Fin n, signedPermMat (g i) (u i) (v i)

theorem localUnitA_conjTranspose_mul {n : ℕ} (g : SignedPermN n) :
    (localUnitA g)ᴴ * localUnitA g = 1 := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, localUnitA, Complex.star_def, map_prod]
  trans ∑ w : PartyN n,
      ∏ i : Fin n, (starRingEnd ℂ (signedPermMat (g i) (w i) (u i)) *
        signedPermMat (g i) (w i) (v i))
  · apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_mul_distrib]
  · rw [← Fintype.prod_sum
      (fun i : Fin n => fun x : Fin 3 =>
        starRingEnd ℂ (signedPermMat (g i) x (u i)) * signedPermMat (g i) x (v i))]
    have hfac : ∀ i : Fin n,
        (∑ x : Fin 3,
          starRingEnd ℂ (signedPermMat (g i) x (u i)) * signedPermMat (g i) x (v i)) =
        if u i = v i then (1 : ℂ) else 0 := by
      intro i
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (u i) (v i))
        (signedPermMat_conjTranspose_mul (g i))
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using h
    simp_rw [hfac]
    rw [Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h]
      have hex : ∃ i : Fin n, u i ≠ v i := by
        by_contra hall
        push_neg at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem localUnitA_preserves_norm {n : ℕ} (g : SignedPermN n)
    (a : PartyN n → ℂ) (ha : IsNormalizedVec a) :
    IsNormalizedVec (localUnitA g *ᵥ a) := by
  unfold IsNormalizedVec at ha ⊢
  have hnorm : ∀ v : PartyN n → ℂ,
      ((∑ p : PartyN n, ‖v p‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    push_cast
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have hc : ((∑ p : PartyN n, ‖(localUnitA g *ᵥ a) p‖ ^ 2 : ℝ) : ℂ) =
      ((∑ p : PartyN n, ‖a p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, hnorm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, localUnitA_conjTranspose_mul, Matrix.vecMul_one]
  have hre : (∑ p : PartyN n, ‖(localUnitA g *ᵥ a) p‖ ^ 2) =
      ∑ p : PartyN n, ‖a p‖ ^ 2 := by
    exact_mod_cast hc
  rw [hre, ha]

theorem localActionN_mulVec_prodVec {n : ℕ} (g : SignedPermN n)
    (a b : PartyN n → ℂ) :
    localActionN g *ᵥ prodVec a b = prodVec (localUnitA g *ᵥ a) (localUnitA g *ᵥ b) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, localActionN, prodMat, pairAction, prodVec,
    groupEquiv, Equiv.coe_fn_mk, localUnitA]
  rw [Finset.sum_mul]
  trans ∑ u : PartyN n, ∑ v : PartyN n,
      (∏ i : Fin n, signedPermMat (g i) (p i).1 (u i) *
        signedPermMat (g i) (p i).2 (v i)) * (a u * b v)
  · rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (groupEquiv n) _ _ (fun q => by rfl)
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.prod_mul_distrib]
    ring

theorem localActionN_conj_pureState {n : ℕ} (g : SignedPermN n) (v : CopyN n → ℂ) :
    localActionN g * pureState v * (localActionN g)ᴴ =
      pureState (localActionN g *ᵥ v) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.mulVec,
    dotProduct, star_sum, star_mul]
  trans (∑ r : CopyN n, localActionN g p r * v r) *
      (∑ s : CopyN n, star (v s) * star (localActionN g q s))
  · calc
      ∑ s : CopyN n, (∑ r : CopyN n, localActionN g p r * (v r * star (v s))) *
          star (localActionN g q s)
        = ∑ s : CopyN n, ∑ r : CopyN n,
            (localActionN g p r * (v r * star (v s))) * star (localActionN g q s) := by
              apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_mul]
      _ = ∑ r : CopyN n, ∑ s : CopyN n,
            (localActionN g p r * (v r * star (v s))) * star (localActionN g q s) :=
              Finset.sum_comm
      _ = ∑ r : CopyN n, localActionN g p r * v r *
            ∑ s : CopyN n, star (v s) * star (localActionN g q s) := by
              apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro s _; ring
      _ = (∑ r : CopyN n, localActionN g p r * v r) *
            (∑ s : CopyN n, star (v s) * star (localActionN g q s)) := by
              rw [← Finset.sum_mul]
  · apply congrArg ((∑ r : CopyN n, localActionN g p r * v r) * ·)
    apply Finset.sum_congr rfl
    intro s _
    ring

theorem localActionN_conj_pureProd {n : ℕ} (g : SignedPermN n)
    (a b : PartyN n → ℂ) :
    localActionN g * pureState (prodVec a b) * (localActionN g)ᴴ =
      pureState (prodVec (localUnitA g *ᵥ a) (localUnitA g *ᵥ b)) := by
  rw [localActionN_conj_pureState, localActionN_mulVec_prodVec]

/-- Preservation of the convex hull of normalized pure product density matrices
    under the finite local-unitary twirl `twirlN` (`LEAN-ENTROPY-BRIDGE.md` §2). -/
theorem twirlN_preserves_separable (n : ℕ) (ρ : Matrix (CopyN n) (CopyN n) ℂ)
    (hsep : IsSeparableState n ρ) :
    IsSeparableState n (twirlN n ρ) := by
  rcases hsep with ⟨k, w, ρs, hw_nonneg, hw_sum, hpure, rfl⟩
  let e : Fin k × SignedPermN n ≃ Fin (Fintype.card (Fin k × SignedPermN n)) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Fin k × SignedPermN n),
    fun idx => w (e.symm idx).1 / (48 : ℝ) ^ n,
    fun idx =>
      localActionN (e.symm idx).2 * ρs (e.symm idx).1 * (localActionN (e.symm idx).2)ᴴ,
    ?_, ?_, ?_, ?_⟩
  · intro idx
    exact div_nonneg (hw_nonneg (e.symm idx).1) (pow_nonneg (by norm_num) n)
  · rw [Fintype.sum_equiv e.symm _ (fun p : Fin k × SignedPermN n => w p.1 / (48 : ℝ) ^ n)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k,
        (∑ _g : SignedPermN n, w i / (48 : ℝ) ^ n) = w i := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, card_signedPermN, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have hne : ((48 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      exact mul_div_cancel₀ _ hne
    simp_rw [hinner]
    exact hw_sum
  · intro idx
    rcases hpure (e.symm idx).1 with ⟨a, b, ha, hb, hρ⟩
    refine ⟨localUnitA (e.symm idx).2 *ᵥ a, localUnitA (e.symm idx).2 *ᵥ b,
      localUnitA_preserves_norm _ _ ha, localUnitA_preserves_norm _ _ hb, ?_⟩
    dsimp only
    rw [hρ, localActionN_conj_pureProd]
  · rw [twirlN_sum]
    rw [Fintype.sum_equiv e.symm _
      (fun p : Fin k × SignedPermN n =>
        ((w p.1 / (48 : ℝ) ^ n : ℝ) : ℂ) •
          (localActionN p.2 * ρs p.1 * (localActionN p.2)ᴴ))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [twirlN_smul]
    unfold twirlN
    rw [smul_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    push_cast
    ring

end QutritWernerHolevo.Entropy.Tensor

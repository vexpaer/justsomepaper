import WHTensorNorm.RatBasic
import WHTensorNorm.ChannelAndBounds
import WHTensorNorm.FinitePurityBound

/-!
# End-to-End Finite-Dimensional Matrix & Operator Bridges for Werner–Holevo Channels

Closes the concrete finite-dimensional operator-theoretic bridges connecting the
scalar/combinatorial formalization (`ChannelAndBounds`, `FinitePurityBound`, etc.)
to actual `d × d` and `d² × d²` matrices over any `OrderedField K`:

1. **Matrix & Bipartite Operator Algebra (`Mat K m n`, `BipMat K d₁ d₂`)**:
   - Finite-sum commutation (`fsum_swap`), Kronecker-delta sums, trace linearity,
     transpose invariance, and trace cyclicity `Tr(AB) = Tr(BA)`.
   - Bipartite matrix multiplication, Kronecker products `A ⊗ B`, partial transpose `X^Γ`,
     `Tr((A ⊗ B)) = Tr(A) Tr(B)`, `(A ⊗ B)^Γ = A ⊗ Bᵀ`, `(X^Γ)^Γ = X`, and
     `Tr(X^Γ Y^Γ) = Tr(X Y)`.
2. **Swap `F_d`, Maximally Entangled Operator `Ω_d`, and Projectors `P_±`**:
   - Exact algebraic identities `F_d² = I`, `Tr(F_d) = d`, `F_d^Γ = Ω_d`, `Ω_d^Γ = F_d`,
     `Ω_d² = d Ω_d`, `Tr(Ω_d) = d`.
   - Orthogonal projector identities `P_+ + P_- = I`, `P_+² = P_+`, `P_-² = P_-`,
     `P_+ P_- = 0`, `Tr(P_+) = d(d+1)/2`, `Tr(P_-) = d(d-1)/2`.
3. **Concrete Werner–Holevo Channel `Φ_d` & Choi Equivalence**:
   - `whChannel d X = (Tr(X) I - Xᵀ) / (d - 1)`: trace preservation `Tr(Φ_d(X)) = Tr(X)`,
     unitality `Φ_d(I) = I`, transpose equivariance `Φ_d(Xᵀ) = Φ_d(X)ᵀ`, and orthogonal
     covariance `Φ_d(O X Oᵀ) = O Φ_d(X) Oᵀ`.
   - **Choi Matrix Bridge**: `choiMat (whChannel d) = (2 / (d - 1)) P_-` entrywise for all
     `d ≥ 2`, and `Tr(B Φ_d(A)) = nuInfFromHsep d 1 (Tr((Aᵀ ⊗ B) P_-))`.
   - **Exact Output Purity & 1-Copy Attainment**:
     `Tr(Φ_d(X)²) = ((d - 2) (Tr X)² + Tr(X²)) / (d - 1)²`, yielding `Tr(Φ_d(X)²) ≤ 1/(d-1)`
     for unit-trace states with `Tr(X²) ≤ 1`, attained on `|0⟩⟨0|`, and
     `Tr(|1⟩⟨1| Φ_d(|0⟩⟨0|)) = 1/(d-1) = nuInfFromHsep d 1 (hsepPaired d 1)`.
4. **Concrete Two-Copy Channel `Φ_d^{⊗ 2}` & Heterogeneous `Φ_a ⊗ Φ_b` Bell Attainment**:
   - Explicit bipartite action `whChannel2 d` and `whChannelHetero2 a b`, proved equal to
     `Φ_d ⊗ Φ_d` and `Φ_a ⊗ Φ_b` on all product operators `A ⊗ B`, and trace-preserving.
   - Exact action on the normalized maximally entangled state `ρ_Bell = Ω_d / d`:
     `Tr(ρ_Bell · Φ_d^{⊗ 2}(ρ_Bell)) = 2 / (d(d - 1)) = nuInfFromHsep d 2 (hsepTwoCopy d)`.
   - Exact heterogeneous `(a, b)` rank-`b` Bell attainment (`a ≥ b ≥ 2`):
     `Tr(ρ_Bell(a, b) · (Φ_a ⊗ Φ_b)(ρ_Bell(a, b))) = 2 / (b(a - 1))`.
5. **Werner Operator Partial-Transpose Spectral Decomposition**:
   - `P_+^Γ = (I + Ω_d)/2`, `P_-^Γ = (I - Ω_d)/2`, and exact spectral decomposition
     `(p_+ P_+ + p_- P_-)^Γ = (((1 + d) p_+ + (1 - d) p_-)/2) Q_0 + ((p_+ + p_-)/2) Q_1`
     into orthogonal projectors `Q_0 = Ω_d / d` and `Q_1 = I - Ω_d / d`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

open OrderedField

local instance instGrindCommRingOpBridges {K : Type} [OrderedField K] : Lean.Grind.CommRing K :=
  orderedFieldGrindCommRing

-- ============================================================================
-- Section 1: Finite-Sum & Matrix Algebra Helpers over `OrderedField K`
-- ============================================================================

section FinSumHelpers

variable {K : Type} [OrderedField K]

theorem fsum_neg (n : Nat) (f : Fin n → K) :
    fsum n (fun i => -(f i)) = -(fsum n f) := by
  induction n with
  | zero => simp [fsum, neg_zero]
  | succ k ih =>
    simp only [fsum]
    rw [ih, neg_add]

theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
      fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n
  | succ k ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← fsum_add]

/-- Kronecker delta on `Fin n` in `OrderedField K`. -/
def kdelta {n : Nat} (i j : Fin n) : K :=
  if i = j then 1 else 0

theorem kdelta_symm {n : Nat} (i j : Fin n) : (kdelta i j : K) = kdelta j i := by
  unfold kdelta
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

theorem kdelta_self {n : Nat} (i : Fin n) : (kdelta i i : K) = 1 := by
  simp [kdelta]

theorem kdelta_of_ne {n : Nat} {i j : Fin n} (h : i ≠ j) : (kdelta i j : K) = 0 := by
  simp [kdelta, h]

theorem fsum_kdelta_mul_right {n : Nat} (i : Fin n) (f : Fin n → K) :
    fsum n (fun j => kdelta i j * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [fsum]
    by_cases hi : i.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      have hieq : i = i'.castSucc := Fin.ext rfl
      rw [hieq]
      have hne : i'.castSucc ≠ Fin.last k := by
        intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
      rw [kdelta_of_ne hne, zero_mul, add_zero]
      have hcongr : ∀ j : Fin k, (kdelta i'.castSucc j.castSucc : K) * f j.castSucc =
          kdelta i' j * f j.castSucc := by
        intro j
        unfold kdelta
        by_cases hj : i' = j
        · subst hj; simp
        · have hj' : i'.castSucc ≠ j.castSucc := fun h => hj (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          simp [hj, hj']
      rw [fsum_congr hcongr]
      exact ih i' (fun j => f j.castSucc)
    · have hieq : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hieq, kdelta_self, one_mul']
      have hzero : ∀ j : Fin k, (kdelta (Fin.last k) j.castSucc : K) * f j.castSucc = 0 := by
        intro j
        have hne : Fin.last k ≠ j.castSucc := by
          intro h; have := congrArg Fin.val h; simp [Fin.last, Fin.castSucc] at this; omega
        rw [kdelta_of_ne hne, zero_mul]
      rw [fsum_congr hzero, fsum_zero, zero_add']

theorem fsum_kdelta_mul_left {n : Nat} (j : Fin n) (f : Fin n → K) :
    fsum n (fun i => kdelta i j * f i) = f j := by
  have h : ∀ i : Fin n, (kdelta i j : K) * f i = kdelta j i * f i := by
    intro i; rw [kdelta_symm]
  rw [fsum_congr h]
  exact fsum_kdelta_mul_right j f

theorem fsum_mul_kdelta_right {n : Nat} (i : Fin n) (f : Fin n → K) :
    fsum n (fun j => f j * kdelta i j) = f i := by
  have h : ∀ j : Fin n, f j * (kdelta i j : K) = kdelta i j * f j := fun j => mul_comm _ _
  rw [fsum_congr h]
  exact fsum_kdelta_mul_right i f

theorem fsum_mul_kdelta_left {n : Nat} (j : Fin n) (f : Fin n → K) :
    fsum n (fun i => f i * kdelta i j) = f j := by
  have h : ∀ i : Fin n, f i * (kdelta i j : K) = kdelta i j * f i := fun i => mul_comm _ _
  rw [fsum_congr h]
  exact fsum_kdelta_mul_left j f

theorem fsum_kdelta_single {n : Nat} (i : Fin n) :
    fsum n (fun j => (kdelta i j : K)) = 1 := by
  have h := fsum_kdelta_mul_right (K := K) i (fun _ => (1 : K))
  simpa [mul_one] using h

end FinSumHelpers

-- ============================================================================
-- Section 2: Concrete Finite-Dimensional Matrix Algebra (`Mat K m n`)
-- ============================================================================

section MatrixAlgebra

variable {K : Type} [OrderedField K]

/-- `m × n` matrix over `K`. -/
abbrev Mat (K : Type) (m n : Nat) := Fin m → Fin n → K

def matAdd {m n : Nat} (A B : Mat K m n) : Mat K m n := fun i j => A i j + B i j
def matSub {m n : Nat} (A B : Mat K m n) : Mat K m n := fun i j => A i j - B i j
def matSmul {m n : Nat} (c : K) (A : Mat K m n) : Mat K m n := fun i j => c * A i j
def matTrans {m n : Nat} (A : Mat K m n) : Mat K n m := fun i j => A j i
def matId (d : Nat) : Mat K d d := fun i j => kdelta i j
def matUnit {d : Nat} (p q : Fin d) : Mat K d d := fun i j => kdelta i p * kdelta j q
def matMul {m k n : Nat} (A : Mat K m k) (B : Mat K k n) : Mat K m n :=
  fun i j => fsum k (fun r => A i r * B r j)
def matTrace {d : Nat} (A : Mat K d d) : K := fsum d (fun i => A i i)

omit [OrderedField K] in
theorem matTrans_trans {m n : Nat} (A : Mat K m n) : matTrans (matTrans A) = A := rfl

theorem matMul_id_left {m n : Nat} (A : Mat K m n) : matMul (matId m) A = A := by
  funext i j
  exact fsum_kdelta_mul_right i (fun r => A r j)

theorem matMul_id_right {m n : Nat} (A : Mat K m n) : matMul A (matId n) = A := by
  funext i j
  exact fsum_mul_kdelta_left j (fun r => A i r)

theorem matTrans_mul {m k n : Nat} (A : Mat K m k) (B : Mat K k n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  exact fsum_congr (fun r => mul_comm _ _)

theorem matMul_assoc {m k l n : Nat} (A : Mat K m k) (B : Mat K k l) (C : Mat K l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc fsum l (fun s => fsum k (fun r => A i r * B r s) * C s j)
      = fsum l (fun s => fsum k (fun r => (A i r * B r s) * C s j)) :=
          fsum_congr (fun s => (fsum_mul_right k (fun r => A i r * B r s) (C s j)).symm)
    _ = fsum k (fun r => fsum l (fun s => (A i r * B r s) * C s j)) := fsum_swap l k _
    _ = fsum k (fun r => A i r * fsum l (fun s => B r s * C s j)) :=
          fsum_congr (fun r => by
            rw [← fsum_mul_left l (A i r)]
            exact fsum_congr (fun s => mul_assoc _ _ _))

theorem matTrace_add {d : Nat} (A B : Mat K d d) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  fsum_add d (fun i => A i i) (fun i => B i i)

theorem matTrace_sub {d : Nat} (A B : Mat K d d) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  fsum_sub d (fun i => A i i) (fun i => B i i)

theorem matTrace_smul {d : Nat} (c : K) (A : Mat K d d) :
    matTrace (matSmul c A) = c * matTrace A :=
  fsum_mul_left d c (fun i => A i i)

theorem matTrace_trans {d : Nat} (A : Mat K d d) :
    matTrace (matTrans A) = matTrace A := rfl

theorem matTrace_id (d : Nat) : matTrace (matId d : Mat K d d) = ofNat K d := by
  unfold matTrace matId
  rw [fsum_congr (fun i => kdelta_self i), fsum_const, mul_one]

theorem matTrace_unit {d : Nat} (p q : Fin d) :
    matTrace (matUnit p q : Mat K d d) = kdelta p q := by
  unfold matTrace matUnit
  have h : ∀ i : Fin d, (kdelta i p : K) * kdelta i q = kdelta p i * kdelta i q := by
    intro i; rw [kdelta_symm]
  rw [fsum_congr h]
  exact fsum_kdelta_mul_right p (fun i => kdelta i q)

/-- Exact trace cyclicity `Tr(A B) = Tr(B A)` for rectangular matrices. -/
theorem matTrace_mul_comm {m n : Nat} (A : Mat K m n) (B : Mat K n m) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [fsum_swap m n]
  exact fsum_congr (fun j => fsum_congr (fun i => mul_comm _ _))

theorem matTrace_mul_trans_trans {d : Nat} (A B : Mat K d d) :
    matTrace (matMul (matTrans A) (matTrans B)) = matTrace (matMul B A) := by
  rw [← matTrans_mul, matTrace_trans]

theorem matTrace_sq_trans {d : Nat} (A : Mat K d d) :
    matTrace (matMul (matTrans A) (matTrans A)) = matTrace (matMul A A) :=
  matTrace_mul_trans_trans A A

end MatrixAlgebra

-- ============================================================================
-- Section 3: Concrete Bipartite Matrix Algebra (`BipMat K d₁ d₂`)
-- ============================================================================

section BipartiteAlgebra

variable {K : Type} [OrderedField K]

/-- Bipartite operator in `M_{d₁}(K) ⊗ M_{d₂}(K)`, indexed as `X i₁ i₂ j₁ j₂`. -/
abbrev BipMat (K : Type) (d₁ d₂ : Nat) := Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → K

def bipAdd {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => X i₁ i₂ j₁ j₂ + Y i₁ i₂ j₁ j₂

def bipSub {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => X i₁ i₂ j₁ j₂ - Y i₁ i₂ j₁ j₂

def bipSmul {d₁ d₂ : Nat} (c : K) (X : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => c * X i₁ i₂ j₁ j₂

def bipId (d₁ d₂ : Nat) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => kdelta i₁ j₁ * kdelta i₂ j₂

def bipTrans {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => X j₁ j₂ i₁ i₂

/-- Partial transpose on the second subsystem: `(X^Γ)_{i₁ i₂, j₁ j₂} = X_{i₁ j₂, j₁ i₂}`. -/
def bipPT {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => X i₁ j₂ j₁ i₂

def bipKron {d₁ d₂ : Nat} (A : Mat K d₁ d₁) (B : Mat K d₂ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ => A i₁ j₁ * B i₂ j₂

def bipMul {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) : BipMat K d₁ d₂ :=
  fun i₁ i₂ j₁ j₂ =>
    fsum d₁ (fun k₁ => fsum d₂ (fun k₂ => X i₁ i₂ k₁ k₂ * Y k₁ k₂ j₁ j₂))

def bipTrace {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : K :=
  fsum d₁ (fun i₁ => fsum d₂ (fun i₂ => X i₁ i₂ i₁ i₂))

/-- Partial trace over subsystem 1: `(Tr₁ X)_{i₂, j₂} = ∑_k X_{k i₂, k j₂}`. -/
def bipPartialTrace1 {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : Mat K d₂ d₂ :=
  fun i₂ j₂ => fsum d₁ (fun k => X k i₂ k j₂)

/-- Partial trace over subsystem 2: `(Tr₂ X)_{i₁, j₁} = ∑_l X_{i₁ l, j₁ l}`. -/
def bipPartialTrace2 {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : Mat K d₁ d₁ :=
  fun i₁ j₁ => fsum d₂ (fun l => X i₁ l j₁ l)

omit [OrderedField K] in
theorem bipPT_involutive {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) : bipPT (bipPT X) = X := rfl

theorem bipPT_add {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) :
    bipPT (bipAdd X Y) = bipAdd (bipPT X) (bipPT Y) := rfl

theorem bipPT_sub {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) :
    bipPT (bipSub X Y) = bipSub (bipPT X) (bipPT Y) := rfl

theorem bipPT_smul {d₁ d₂ : Nat} (c : K) (X : BipMat K d₁ d₂) :
    bipPT (bipSmul c X) = bipSmul c (bipPT X) := rfl

theorem bipPT_kron {d₁ d₂ : Nat} (A : Mat K d₁ d₁) (B : Mat K d₂ d₂) :
    bipPT (bipKron A B) = bipKron A (matTrans B) := rfl

theorem bipTrace_add {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) :
    bipTrace (bipAdd X Y) = bipTrace X + bipTrace Y := by
  unfold bipTrace bipAdd
  rw [fsum_congr (fun i₁ => fsum_add d₂ (fun i₂ => X i₁ i₂ i₁ i₂) (fun i₂ => Y i₁ i₂ i₁ i₂))]
  exact fsum_add d₁ _ _

theorem bipTrace_sub {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) :
    bipTrace (bipSub X Y) = bipTrace X - bipTrace Y := by
  unfold bipTrace bipSub
  rw [fsum_congr (fun i₁ => fsum_sub d₂ (fun i₂ => X i₁ i₂ i₁ i₂) (fun i₂ => Y i₁ i₂ i₁ i₂))]
  exact fsum_sub d₁ _ _

theorem bipTrace_smul {d₁ d₂ : Nat} (c : K) (X : BipMat K d₁ d₂) :
    bipTrace (bipSmul c X) = c * bipTrace X := by
  unfold bipTrace bipSmul
  rw [fsum_congr (fun i₁ => fsum_mul_left d₂ c (fun i₂ => X i₁ i₂ i₁ i₂))]
  exact fsum_mul_left d₁ c _

theorem bipTrace_pt {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) :
    bipTrace (bipPT X) = bipTrace X := rfl

theorem bipTrace_id (d₁ d₂ : Nat) :
    bipTrace (bipId d₁ d₂ : BipMat K d₁ d₂) = ofNat K d₁ * ofNat K d₂ := by
  unfold bipTrace bipId
  have h1 : ∀ i₁ : Fin d₁, fsum d₂ (fun i₂ => (kdelta i₁ i₁ : K) * kdelta i₂ i₂) = ofNat K d₂ := by
    intro i₁
    rw [fsum_congr (fun i₂ => by rw [kdelta_self, kdelta_self, mul_one]), fsum_const, mul_one]
  rw [fsum_congr h1, fsum_const]

theorem bipTrace_kron {d₁ d₂ : Nat} (A : Mat K d₁ d₁) (B : Mat K d₂ d₂) :
    bipTrace (bipKron A B) = matTrace A * matTrace B := by
  unfold bipTrace bipKron matTrace
  rw [fsum_congr (fun i₁ => fsum_mul_left d₂ (A i₁ i₁) (fun i₂ => B i₂ i₂))]
  exact fsum_mul_right d₁ (fun i₁ => A i₁ i₁) _

theorem bipMul_kron {d₁ d₂ : Nat} (A C : Mat K d₁ d₁) (B D : Mat K d₂ d₂) :
    bipMul (bipKron A B) (bipKron C D) = bipKron (matMul A C) (matMul B D) := by
  funext i₁ i₂ j₁ j₂
  simp only [bipMul, bipKron, matMul]
  have h1 : ∀ k₁ : Fin d₁,
      fsum d₂ (fun k₂ => (A i₁ k₁ * B i₂ k₂) * (C k₁ j₁ * D k₂ j₂)) =
        (A i₁ k₁ * C k₁ j₁) * fsum d₂ (fun k₂ => B i₂ k₂ * D k₂ j₂) := by
    intro k₁
    rw [← fsum_mul_left d₂ (A i₁ k₁ * C k₁ j₁)]
    exact fsum_congr (fun k₂ => by grind)
  rw [fsum_congr h1, fsum_mul_right]

theorem bipMul_id_left {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) :
    bipMul (bipId d₁ d₂) X = X := by
  funext i₁ i₂ j₁ j₂
  simp only [bipMul, bipId]
  have h1 : ∀ k₁ : Fin d₁,
      fsum d₂ (fun k₂ => (kdelta i₁ k₁ * kdelta i₂ k₂) * X k₁ k₂ j₁ j₂) =
        kdelta i₁ k₁ * X k₁ i₂ j₁ j₂ := by
    intro k₁
    have h2 : ∀ k₂ : Fin d₂, (kdelta i₁ k₁ * kdelta i₂ k₂ : K) * X k₁ k₂ j₁ j₂ =
        kdelta i₁ k₁ * (kdelta i₂ k₂ * X k₁ k₂ j₁ j₂) := fun k₂ => mul_assoc _ _ _
    rw [fsum_congr h2, fsum_mul_left, fsum_kdelta_mul_right]
  rw [fsum_congr h1, fsum_kdelta_mul_right]

theorem bipMul_id_right {d₁ d₂ : Nat} (X : BipMat K d₁ d₂) :
    bipMul X (bipId d₁ d₂) = X := by
  funext i₁ i₂ j₁ j₂
  simp only [bipMul, bipId]
  have h1 : ∀ k₁ : Fin d₁,
      fsum d₂ (fun k₂ => X i₁ i₂ k₁ k₂ * (kdelta k₁ j₁ * kdelta k₂ j₂)) =
        X i₁ i₂ k₁ j₂ * kdelta k₁ j₁ := by
    intro k₁
    have h2 : ∀ k₂ : Fin d₂, X i₁ i₂ k₁ k₂ * (kdelta k₁ j₁ * kdelta k₂ j₂ : K) =
        (X i₁ i₂ k₁ k₂ * kdelta k₂ j₂) * kdelta k₁ j₁ := fun k₂ => by grind
    rw [fsum_congr h2, fsum_mul_right, fsum_mul_kdelta_left]
  rw [fsum_congr h1, fsum_mul_kdelta_left]

/-- Exact partial-transpose inner-product invariance `Tr(X^Γ Y^Γ) = Tr(X Y)`. -/
theorem bipTrace_pt_mul_pt {d₁ d₂ : Nat} (X Y : BipMat K d₁ d₂) :
    bipTrace (bipMul (bipPT X) (bipPT Y)) = bipTrace (bipMul X Y) := by
  unfold bipTrace bipMul bipPT
  have hswap : ∀ i₁ : Fin d₁,
      fsum d₂ (fun i₂ => fsum d₁ (fun k₁ => fsum d₂ (fun k₂ => X i₁ k₂ k₁ i₂ * Y k₁ i₂ i₁ k₂))) =
        fsum d₁ (fun k₁ => fsum d₂ (fun i₂ => fsum d₂ (fun k₂ => X i₁ k₂ k₁ i₂ * Y k₁ i₂ i₁ k₂))) := by
    intro i₁; exact fsum_swap d₂ d₁ _
  have hswapR : ∀ i₁ : Fin d₁,
      fsum d₂ (fun i₂ => fsum d₁ (fun k₁ => fsum d₂ (fun k₂ => X i₁ i₂ k₁ k₂ * Y k₁ k₂ i₁ i₂))) =
        fsum d₁ (fun k₁ => fsum d₂ (fun i₂ => fsum d₂ (fun k₂ => X i₁ i₂ k₁ k₂ * Y k₁ k₂ i₁ i₂))) := by
    intro i₁; exact fsum_swap d₂ d₁ _
  rw [fsum_congr hswap, fsum_congr hswapR]
  exact fsum_congr (fun i₁ => fsum_congr (fun k₁ => fsum_swap d₂ d₂ _))

theorem bipPartialTrace1_kron {d₁ d₂ : Nat} (A : Mat K d₁ d₁) (B : Mat K d₂ d₂) :
    bipPartialTrace1 (bipKron A B) = matSmul (matTrace A) B := by
  funext i₂ j₂
  simp only [bipPartialTrace1, bipKron, matSmul, matTrace]
  rw [fsum_mul_right]

theorem bipPartialTrace2_kron {d₁ d₂ : Nat} (A : Mat K d₁ d₁) (B : Mat K d₂ d₂) :
    bipPartialTrace2 (bipKron A B) = matSmul (matTrace B) A := by
  funext i₁ j₁
  simp only [bipPartialTrace2, bipKron, matSmul, matTrace]
  rw [fsum_mul_left, mul_comm]

end BipartiteAlgebra

-- ============================================================================
-- Section 4: Swap `F_d`, Maximally Entangled `Ω_d`, and Projectors `P_±`
-- ============================================================================

section SwapAndProjectors

variable {K : Type} [OrderedField K]

/-- Swap (flip) operator `F_d` on `K^d ⊗ K^d`: `(F_d)_{i j, k l} = δ_{i l} δ_{j k}`. -/
def bipSwap (d : Nat) : BipMat K d d :=
  fun i j k l => kdelta i l * kdelta j k

/-- Unnormalized maximally entangled operator `Ω_d = |Ω_d⟩⟨Ω_d|`: `(Ω_d)_{i j, k l} = δ_{i j} δ_{k l}`. -/
def bipOmega (d : Nat) : BipMat K d d :=
  fun i j k l => kdelta i j * kdelta k l

/-- Symmetric projector `P_+ = (I + F_d) / 2`. -/
def bipSymProj (d : Nat) : BipMat K d d :=
  bipSmul (1 / ofNat K 2) (bipAdd (bipId d d) (bipSwap d))

/-- Antisymmetric projector `P_- = (I - F_d) / 2`. -/
def bipAntisymProj (d : Nat) : BipMat K d d :=
  bipSmul (1 / ofNat K 2) (bipSub (bipId d d) (bipSwap d))

theorem bipSwap_pt (d : Nat) : bipPT (bipSwap d : BipMat K d d) = bipOmega d := by
  funext i j k l; simp only [bipPT, bipSwap, bipOmega]; rw [kdelta_symm l k]

theorem bipOmega_pt (d : Nat) : bipPT (bipOmega d : BipMat K d d) = bipSwap d := by
  funext i j k l; simp only [bipPT, bipOmega, bipSwap]; rw [kdelta_symm k j]

theorem bipSwap_sq (d : Nat) : bipMul (bipSwap d : BipMat K d d) (bipSwap d) = bipId d d := by
  funext i j k l
  simp only [bipMul, bipSwap, bipId]
  have h1 : ∀ m : Fin d,
      fsum d (fun n => (kdelta i n * kdelta j m : K) * (kdelta m l * kdelta n k)) =
        kdelta j m * kdelta m l * kdelta i k := by
    intro m
    have h2 : ∀ n : Fin d, (kdelta i n * kdelta j m : K) * (kdelta m l * kdelta n k) =
        (kdelta j m * kdelta m l) * (kdelta i n * kdelta n k) := fun n => by grind
    rw [fsum_congr h2, fsum_mul_left, fsum_kdelta_mul_right]
  rw [fsum_congr h1]
  have h3 : ∀ m : Fin d, (kdelta j m : K) * kdelta m l * kdelta i k =
      (kdelta j m * kdelta m l) * kdelta i k := fun _ => rfl
  rw [fsum_congr h3, fsum_mul_right, fsum_kdelta_mul_right]
  exact mul_comm _ _

theorem bipSwap_trace (d : Nat) : bipTrace (bipSwap d : BipMat K d d) = ofNat K d := by
  unfold bipTrace bipSwap
  have h1 : ∀ i : Fin d, fsum d (fun j => (kdelta i j : K) * kdelta j i) = 1 := by
    intro i
    rw [fsum_kdelta_mul_right, kdelta_self]
  rw [fsum_congr h1, fsum_const, mul_one]

theorem bipOmega_sq (d : Nat) :
    bipMul (bipOmega d : BipMat K d d) (bipOmega d) = bipSmul (ofNat K d) (bipOmega d) := by
  funext i j k l
  simp only [bipMul, bipOmega, bipSmul]
  have h1 : ∀ m : Fin d,
      fsum d (fun n => (kdelta i j * kdelta m n : K) * (kdelta m n * kdelta k l)) =
        kdelta i j * kdelta k l := by
    intro m
    have h2 : ∀ n : Fin d, (kdelta i j * kdelta m n : K) * (kdelta m n * kdelta k l) =
        (kdelta i j * kdelta k l) * (kdelta m n * kdelta m n) := fun n => by grind
    rw [fsum_congr h2, fsum_mul_left, fsum_kdelta_mul_right, kdelta_self, mul_one]
  rw [fsum_congr h1, fsum_const]

theorem bipOmega_trace (d : Nat) : bipTrace (bipOmega d : BipMat K d d) = ofNat K d := by
  unfold bipTrace bipOmega
  have h1 : ∀ i : Fin d, fsum d (fun j => (kdelta i j : K) * kdelta i j) = 1 := by
    intro i
    rw [fsum_kdelta_mul_right, kdelta_self]
  rw [fsum_congr h1, fsum_const, mul_one]

theorem bipSymProj_add_antisymProj (d : Nat) :
    bipAdd (bipSymProj d : BipMat K d d) (bipAntisymProj d) = bipId d d := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  funext i j k l
  simp only [bipAdd, bipSymProj, bipAntisymProj, bipSmul, bipSub]
  rw [← left_distrib]
  have hsum : (bipId d d i j k l + bipSwap d i j k l) + (bipId d d i j k l - bipSwap d i j k l) =
      ofNat K 2 * bipId d d i j k l := by grind
  rw [hsum, ← mul_assoc, div_mul_cancel h2ne, one_mul']

theorem bipSymProj_trace (d : Nat) :
    bipTrace (bipSymProj d : BipMat K d d) =
      ofNat K d * (ofNat K d + 1) / ofNat K 2 := by
  unfold bipSymProj
  rw [bipTrace_smul, bipTrace_add, bipTrace_id, bipSwap_trace]
  rw [div_mul_eq_mul_div, one_mul']
  congr 1; grind

theorem bipAntisymProj_trace (d : Nat) :
    bipTrace (bipAntisymProj d : BipMat K d d) =
      ofNat K d * (ofNat K d - 1) / ofNat K 2 := by
  unfold bipAntisymProj
  rw [bipTrace_smul, bipTrace_sub, bipTrace_id, bipSwap_trace]
  rw [div_mul_eq_mul_div, one_mul']
  congr 1; grind

private theorem bipMul_linear_combo {d : Nat} (a b c e : K) :
    bipMul (bipAdd (bipSmul a (bipId d d)) (bipSmul b (bipSwap d)))
           (bipAdd (bipSmul c (bipId d d)) (bipSmul e (bipSwap d))) =
      bipAdd (bipSmul (a * c + b * e) (bipId d d))
             (bipSmul (a * e + b * c) (bipSwap d)) := by
  funext i j k l
  have hII := congrFun (congrFun (congrFun (congrFun (bipMul_id_left (K := K) (bipId d d)) i) j) k) l
  have hIF := congrFun (congrFun (congrFun (congrFun (bipMul_id_left (K := K) (bipSwap d)) i) j) k) l
  have hFI := congrFun (congrFun (congrFun (congrFun (bipMul_id_right (K := K) (bipSwap d)) i) j) k) l
  have hFF := congrFun (congrFun (congrFun (congrFun (bipSwap_sq (K := K) d) i) j) k) l
  simp only [bipMul, bipAdd, bipSmul] at hII hIF hFI hFF ⊢
  have hexp : ∀ m : Fin d,
      fsum d (fun n => (a * bipId d d i j m n + b * bipSwap d i j m n) *
                       (c * bipId d d m n k l + e * bipSwap d m n k l)) =
      (a * c) * fsum d (fun n => bipId d d i j m n * bipId d d m n k l) +
      (a * e) * fsum d (fun n => bipId d d i j m n * bipSwap d m n k l) +
      (b * c) * fsum d (fun n => bipSwap d i j m n * bipId d d m n k l) +
      (b * e) * fsum d (fun n => bipSwap d i j m n * bipSwap d m n k l) := by
    intro m
    have ht : ∀ n : Fin d,
        (a * bipId d d i j m n + b * bipSwap d i j m n) *
          (c * bipId d d m n k l + e * bipSwap d m n k l) =
        (a * c) * (bipId d d i j m n * bipId d d m n k l) +
        (a * e) * (bipId d d i j m n * bipSwap d m n k l) +
        (b * c) * (bipSwap d i j m n * bipId d d m n k l) +
        (b * e) * (bipSwap d i j m n * bipSwap d m n k l) := fun n => by grind
    rw [fsum_congr ht, fsum_add, fsum_add, fsum_add,
        fsum_mul_left, fsum_mul_left, fsum_mul_left, fsum_mul_left]
  rw [fsum_congr hexp, fsum_add, fsum_add, fsum_add,
      fsum_mul_left, fsum_mul_left, fsum_mul_left, fsum_mul_left,
      hII, hIF, hFI, hFF]
  grind

theorem bipSymProj_idem (d : Nat) :
    bipMul (bipSymProj d : BipMat K d d) (bipSymProj d) = bipSymProj d := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hform : (bipSymProj d : BipMat K d d) =
      bipAdd (bipSmul (1 / ofNat K 2) (bipId d d)) (bipSmul (1 / ofNat K 2) (bipSwap d)) := by
    funext i j k l; simp only [bipSymProj, bipSmul, bipAdd]; rw [left_distrib]
  rw [hform, bipMul_linear_combo]
  have hcoef : (1 / ofNat K 2 : K) * (1 / ofNat K 2) + (1 / ofNat K 2) * (1 / ofNat K 2) =
      1 / ofNat K 2 := by
    rw [div_mul_div _ _ _ _ h2ne h2ne, one_mul', ← add_div]
    rw [div_eq_div_iff (mul_ne_zero h2ne h2ne) h2ne]; grind
  rw [hcoef]

theorem bipAntisymProj_idem (d : Nat) :
    bipMul (bipAntisymProj d : BipMat K d d) (bipAntisymProj d) = bipAntisymProj d := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hform : (bipAntisymProj d : BipMat K d d) =
      bipAdd (bipSmul (1 / ofNat K 2) (bipId d d)) (bipSmul (-(1 / ofNat K 2)) (bipSwap d)) := by
    funext i j k l; simp only [bipAntisymProj, bipSmul, bipAdd, bipSub]; grind
  rw [hform, bipMul_linear_combo]
  have hc1 : (1 / ofNat K 2 : K) * (1 / ofNat K 2) + (-(1 / ofNat K 2)) * (-(1 / ofNat K 2)) =
      1 / ofNat K 2 := by
    rw [neg_mul_neg, div_mul_div _ _ _ _ h2ne h2ne, one_mul', ← add_div]
    rw [div_eq_div_iff (mul_ne_zero h2ne h2ne) h2ne]; grind
  have hc2 : (1 / ofNat K 2 : K) * (-(1 / ofNat K 2)) + (-(1 / ofNat K 2)) * (1 / ofNat K 2) =
      -(1 / ofNat K 2) := by
    rw [mul_neg, neg_mul, ← neg_add, div_mul_div _ _ _ _ h2ne h2ne, one_mul', ← add_div]
    congr 1; rw [div_eq_div_iff (mul_ne_zero h2ne h2ne) h2ne]; grind
  rw [hc1, hc2]

theorem bipSymProj_mul_antisymProj (d : Nat) :
    bipMul (bipSymProj d : BipMat K d d) (bipAntisymProj d) = fun _ _ _ _ => 0 := by
  have hform1 : (bipSymProj d : BipMat K d d) =
      bipAdd (bipSmul (1 / ofNat K 2) (bipId d d)) (bipSmul (1 / ofNat K 2) (bipSwap d)) := by
    funext i j k l; simp only [bipSymProj, bipSmul, bipAdd]; rw [left_distrib]
  have hform2 : (bipAntisymProj d : BipMat K d d) =
      bipAdd (bipSmul (1 / ofNat K 2) (bipId d d)) (bipSmul (-(1 / ofNat K 2)) (bipSwap d)) := by
    funext i j k l; simp only [bipAntisymProj, bipSmul, bipAdd, bipSub]; grind
  rw [hform1, hform2, bipMul_linear_combo]
  funext i j k l
  simp only [bipAdd, bipSmul]; grind

end SwapAndProjectors

-- ============================================================================
-- Section 5: Concrete Werner–Holevo Channel `Φ_d`, Choi Bridge & Purity
-- ============================================================================

section WernerHolevoChannel

variable {K : Type} [OrderedField K]

/-- Concrete Werner–Holevo channel `Φ_d(X) = (Tr(X) I_d - Xᵀ) / (d - 1)`. -/
def whChannel (d : Nat) (X : Mat K d d) : Mat K d d :=
  matSmul (1 / ofNat K (d - 1)) (matSub (matSmul (matTrace X) (matId d)) (matTrans X))

/-- Concrete Choi matrix `J(Φ)_{i j, k l} = (Φ(|i⟩⟨k|))_{j l}`. -/
def choiMat {d : Nat} (Φ : Mat K d d → Mat K d d) : BipMat K d d :=
  fun i j k l => Φ (matUnit i k) j l

/-- Trace preservation `Tr(Φ_d(X)) = Tr(X)` for every `d ≥ 2`. -/
theorem whChannel_trace {d : Nat} (hd : 2 ≤ d) (X : Mat K d d) :
    matTrace (whChannel d X) = matTrace X := by
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  unfold whChannel
  rw [matTrace_smul, matTrace_sub, matTrace_smul, matTrace_id, matTrace_trans]
  have hsub : matTrace X * ofNat K d - matTrace X = ofNat K (d - 1) * matTrace X := by
    rw [ofNat_sub (by omega : 1 ≤ d), ofNat_one]; grind
  rw [hsub, ← mul_assoc, div_mul_cancel hd1_ne, one_mul']

/-- Unitality `Φ_d(I_d) = I_d` for every `d ≥ 2`. -/
theorem whChannel_id {d : Nat} (hd : 2 ≤ d) :
    whChannel d (matId d : Mat K d d) = matId d := by
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  funext i j
  simp only [whChannel, matSmul, matSub, matTrace_id, matTrans, matId]
  rw [kdelta_symm j i]
  have hsub : ofNat K d * kdelta i j - kdelta i j = ofNat K (d - 1) * kdelta i j := by
    rw [ofNat_sub (by omega : 1 ≤ d), ofNat_one]; grind
  rw [hsub, ← mul_assoc, div_mul_cancel hd1_ne, one_mul']

/-- Transpose equivariance `Φ_d(Xᵀ) = (Φ_d(X))ᵀ`. -/
theorem whChannel_trans (d : Nat) (X : Mat K d d) :
    whChannel d (matTrans X) = matTrans (whChannel d X) := by
  funext i j
  simp only [whChannel, matSmul, matSub, matTrans, matTrace_trans, matId]
  rw [kdelta_symm j i]

/-- Orthogonal covariance `Φ_d(O X Oᵀ) = O Φ_d(X) Oᵀ` for any orthogonal `O`. -/
theorem whChannel_covariant_orth {d : Nat} (O X : Mat K d d)
    (hO1 : matMul (matTrans O) O = matId d)
    (hO2 : matMul O (matTrans O) = matId d) :
    whChannel d (matMul (matMul O X) (matTrans O)) =
      matMul (matMul O (whChannel d X)) (matTrans O) := by
  have htr : matTrace (matMul (matMul O X) (matTrans O)) = matTrace X := by
    rw [matTrace_mul_comm, ← matMul_assoc, hO1, matMul_id_left]
  have htrp : matTrans (matMul (matMul O X) (matTrans O)) =
      matMul (matMul O (matTrans X)) (matTrans O) := by
    rw [matTrans_mul, matTrans_trans, matTrans_mul, matMul_assoc]
  funext i j
  simp only [whChannel, htr, htrp, matSmul, matSub, matMul]
  have hinner : ∀ r : Fin d,
      fsum d (fun s => O i s * (1 / ofNat K (d - 1) * (matTrace X * matId d s r - matTrans X s r))) =
        1 / ofNat K (d - 1) *
          (matTrace X * O i r - fsum d (fun s => O i s * matTrans X s r)) := by
    intro r
    have h1 : ∀ s : Fin d,
        O i s * (1 / ofNat K (d - 1) * (matTrace X * matId d s r - matTrans X s r)) =
          1 / ofNat K (d - 1) * (matTrace X * (O i s * kdelta s r) - O i s * matTrans X s r) := by
      intro s; simp only [matId]; grind
    rw [fsum_congr h1, fsum_mul_left, fsum_sub, fsum_mul_left, fsum_mul_kdelta_left]
  symm
  rw [fsum_congr (fun r => by rw [hinner r])]
  have houter : ∀ r : Fin d,
      1 / ofNat K (d - 1) * (matTrace X * O i r - fsum d (fun s => O i s * matTrans X s r)) *
        matTrans O r j =
      1 / ofNat K (d - 1) *
        (matTrace X * (O i r * matTrans O r j) -
          fsum d (fun s => O i s * matTrans X s r) * matTrans O r j) := fun r => by grind
  rw [fsum_congr houter, fsum_mul_left, fsum_sub, fsum_mul_left]
  have hOO : fsum d (fun r => O i r * matTrans O r j) = matId d i j :=
    congrFun (congrFun hO2 i) j
  rw [hOO]

/-- **Exact Choi Matrix Bridge**:
For every `d ≥ 2`, the Choi matrix of `Φ_d` is identically `(2 / (d - 1)) P_-`. -/
theorem whChannel_choi_eq_antisymProj {d : Nat} (hd : 2 ≤ d) :
    choiMat (whChannel d : Mat K d d → Mat K d d) =
      bipSmul (ofNat K 2 / ofNat K (d - 1)) (bipAntisymProj d) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  funext i j k l
  simp only [choiMat, whChannel, matSmul, matSub, matTrace_unit, matId, matTrans, matUnit,
             bipSmul, bipAntisymProj, bipSub, bipId, bipSwap]
  have hcoef : (ofNat K 2 / ofNat K (d - 1)) * (1 / ofNat K 2) = 1 / ofNat K (d - 1) := by
    rw [div_mul_div _ _ _ _ hd1_ne h2ne, mul_one, mul_comm (ofNat K (d - 1)),
        div_eq_div_iff (mul_ne_zero h2ne hd1_ne) hd1_ne]
    grind
  rw [← mul_assoc, hcoef, kdelta_symm l i, kdelta_symm j k]

/-- **Exact Channel-Expectation to `nuInfFromHsep` Bridge**:
For any matrices `A, B : Mat K d d`, `Tr(B Φ_d(A)) = nuInfFromHsep d 1 (Tr((Aᵀ ⊗ B) P_-))`. -/
theorem whChannel_expectation_choi_bridge {d : Nat} (hd : 2 ≤ d) (A B : Mat K d d) :
    matTrace (matMul B (whChannel d A)) =
      nuInfFromHsep d 1 (bipTrace (bipMul (bipKron (matTrans A) B) (bipAntisymProj d))) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hLHS : matTrace (matMul B (whChannel d A)) =
      (1 / ofNat K (d - 1)) * (matTrace A * matTrace B - matTrace (matMul B (matTrans A))) := by
    unfold matTrace matMul whChannel matSmul matSub matId
    have h1 : ∀ i : Fin d,
        fsum d (fun j => B i j * (1 / ofNat K (d - 1) * (matTrace A * kdelta j i - matTrans A j i))) =
          1 / ofNat K (d - 1) *
            (matTrace A * B i i - fsum d (fun j => B i j * matTrans A j i)) := by
      intro i
      have h2 : ∀ j : Fin d,
          B i j * (1 / ofNat K (d - 1) * (matTrace A * kdelta j i - matTrans A j i)) =
            1 / ofNat K (d - 1) * (matTrace A * (B i j * kdelta j i) - B i j * matTrans A j i) :=
        fun j => by grind
      rw [fsum_congr h2, fsum_mul_left, fsum_sub, fsum_mul_left, fsum_mul_kdelta_left]
    rw [fsum_congr h1, fsum_mul_left, fsum_sub, fsum_mul_left]
    rfl
  have hRHS_tr : bipTrace (bipMul (bipKron (matTrans A) B) (bipAntisymProj d)) =
      (1 / ofNat K 2) * (matTrace A * matTrace B - matTrace (matMul B (matTrans A))) := by
    have h_id : bipTrace (bipMul (bipKron (matTrans A) B) (bipId d d)) =
        matTrace A * matTrace B := by
      rw [bipMul_id_right, bipTrace_kron, matTrace_trans]
    have h_swap : bipTrace (bipMul (bipKron (matTrans A) B) (bipSwap d)) =
        matTrace (matMul B (matTrans A)) := by
      unfold bipTrace bipMul bipKron bipSwap matTrace matMul
      have h1 : ∀ i j : Fin d,
          fsum d (fun k => fsum d (fun l => (matTrans A i k * B j l) * (kdelta k j * kdelta l i))) =
            B j i * matTrans A i j := by
        intro i j
        have h2 : ∀ k : Fin d,
            fsum d (fun l => (matTrans A i k * B j l) * (kdelta k j * kdelta l i)) =
              kdelta k j * (matTrans A i k * B j i) := by
          intro k
          have h3 : ∀ l : Fin d,
              (matTrans A i k * B j l) * (kdelta k j * kdelta l i) =
                (kdelta k j * matTrans A i k) * (B j l * kdelta l i) := fun l => by grind
          rw [fsum_congr h3, fsum_mul_left, fsum_mul_kdelta_left, mul_assoc]
        rw [fsum_congr h2, fsum_kdelta_mul_left, mul_comm]
      rw [fsum_congr (fun i => fsum_congr (fun j => h1 i j)), fsum_swap d d]
    unfold bipAntisymProj
    have hlin : bipMul (bipKron (matTrans A) B)
        (bipSmul (1 / ofNat K 2) (bipSub (bipId d d) (bipSwap d))) =
        bipSmul (1 / ofNat K 2)
          (bipSub (bipMul (bipKron (matTrans A) B) (bipId d d))
                  (bipMul (bipKron (matTrans A) B) (bipSwap d))) := by
      funext i j k l
      simp only [bipMul, bipSmul, bipSub]
      have h1 : ∀ m : Fin d,
          fsum d (fun n => bipKron (matTrans A) B i j m n *
            (1 / ofNat K 2 * (bipId d d m n k l - bipSwap d m n k l))) =
          1 / ofNat K 2 *
            (fsum d (fun n => bipKron (matTrans A) B i j m n * bipId d d m n k l) -
             fsum d (fun n => bipKron (matTrans A) B i j m n * bipSwap d m n k l)) := by
        intro m
        have h2 : ∀ n : Fin d,
            bipKron (matTrans A) B i j m n * (1 / ofNat K 2 * (bipId d d m n k l - bipSwap d m n k l)) =
              1 / ofNat K 2 * (bipKron (matTrans A) B i j m n * bipId d d m n k l -
                bipKron (matTrans A) B i j m n * bipSwap d m n k l) := fun n => by grind
        rw [fsum_congr h2, fsum_mul_left, fsum_sub]
      rw [fsum_congr h1, fsum_mul_left, fsum_sub]
    rw [hlin, bipTrace_smul, bipTrace_sub, h_id, h_swap]
  rw [hLHS, nuInfFromHsep, powK_one, hRHS_tr, ← mul_assoc]
  have hcoef : (ofNat K 2 / ofNat K (d - 1)) * (1 / ofNat K 2) = 1 / ofNat K (d - 1) := by
    rw [div_mul_div _ _ _ _ hd1_ne h2ne, mul_one, mul_comm (ofNat K (d - 1)),
        div_eq_div_iff (mul_ne_zero h2ne hd1_ne) hd1_ne]; grind
  rw [hcoef]

/-- **Exact Single-Copy Output Purity Formula**:
`Tr(Φ_d(X)²) = ((d - 2) (Tr X)² + Tr(X²)) / (d - 1)²` for every `d ≥ 2` and `X : Mat K d d`. -/
theorem whChannel_output_purity_exact {d : Nat} (hd : 2 ≤ d) (X : Mat K d d) :
    matTrace (matMul (whChannel d X) (whChannel d X)) =
      (ofNat K (d - 2) * (matTrace X * matTrace X) + matTrace (matMul X X)) /
        (ofNat K (d - 1) * ofNat K (d - 1)) := by
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  let c : K := 1 / ofNat K (d - 1)
  have hsq : matTrace (matMul (whChannel d X) (whChannel d X)) =
      (c * c) * (ofNat K d * (matTrace X * matTrace X) -
        ofNat K 2 * (matTrace X * matTrace X) + matTrace (matMul X X)) := by
    have hexp : ∀ i : Fin d,
        fsum d (fun j => whChannel d X i j * whChannel d X j i) =
          (c * c) * ((matTrace X * matTrace X) * kdelta i i -
            (matTrace X * matTrans X i i + matTrace X * matTrans X i i) +
            fsum d (fun j => matTrans X i j * matTrans X j i)) := by
      intro i
      have h1 : ∀ j : Fin d,
          whChannel d X i j * whChannel d X j i =
            (c * c) * ((matTrace X * matTrace X) * (kdelta i j * kdelta j i) -
              (matTrace X * (kdelta i j * matTrans X j i) +
               matTrace X * (matTrans X i j * kdelta j i)) +
              matTrans X i j * matTrans X j i) := by
        intro j
        simp only [whChannel, matSmul, matSub, matId, c]
        grind
      rw [fsum_congr h1, fsum_mul_left, fsum_add, fsum_sub, fsum_add,
          fsum_mul_left, fsum_mul_left, fsum_mul_left,
          fsum_kdelta_mul_right, fsum_kdelta_mul_right, fsum_mul_kdelta_left]
    change fsum d (fun i => fsum d (fun j => whChannel d X i j * whChannel d X j i)) = _
    rw [fsum_congr hexp, fsum_mul_left, fsum_add, fsum_sub, fsum_add,
        fsum_mul_left, fsum_mul_left]
    have hk : fsum d (fun i => (kdelta i i : K)) = ofNat K d := by
      rw [fsum_congr (fun i => kdelta_self i), fsum_const, mul_one]
    have ht1 : fsum d (fun i => matTrans X i i) = matTrace X := rfl
    have ht2 : fsum d (fun i => fsum d (fun j => matTrans X i j * matTrans X j i)) =
        matTrace (matMul X X) := matTrace_sq_trans X
    have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [hk, ht1, ht2]
    congr 1; grind
  rw [hsq]
  have hc2 : c * c = 1 / (ofNat K (d - 1) * ofNat K (d - 1)) := by
    simp only [c]; rw [div_mul_div _ _ _ _ hd1_ne hd1_ne, one_mul']
  rw [hc2, div_mul_eq_mul_div, one_mul']
  congr 1
  rw [ofNat_sub hd]; grind

/-- **Single-Copy Purity Upper Bound & Pure-State Attainment**:
For any unit-trace `X` (`Tr(X) = 1`) with `Tr(X²) ≤ 1`, `Tr(Φ_d(X)²) ≤ 1 / (d - 1)`,
attained with equality on the pure state `|0⟩⟨0|`. -/
theorem whChannel_single_copy_purity_bound_and_attainment {d : Nat} (hd : 2 ≤ d)
    (X : Mat K d d) (htr : matTrace X = 1) (hpurity : matTrace (matMul X X) ≤ 1) :
    matTrace (matMul (whChannel d X) (whChannel d X)) ≤ 1 / ofNat K (d - 1) ∧
      matTrace (matMul (whChannel d (matUnit ⟨0, by omega⟩ ⟨0, by omega⟩))
                       (whChannel d (matUnit ⟨0, by omega⟩ ⟨0, by omega⟩))) =
        1 / ofNat K (d - 1) := by
  have hd1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ne_of_gt hd1_pos
  have hden_pos : (0 : K) < ofNat K (d - 1) * ofNat K (d - 1) := mul_pos hd1_pos hd1_pos
  have hden_ne : ofNat K (d - 1) * ofNat K (d - 1) ≠ 0 := ne_of_gt hden_pos
  have hnum_eq : ofNat K (d - 2) * (1 * 1) + 1 = ofNat K (d - 1) := by
    rw [mul_one, mul_one, ← ofNat_one, ← ofNat_add]
    congr 1; omega
  constructor
  · rw [whChannel_output_purity_exact hd X, htr]
    have hle : ofNat K (d - 2) * (1 * 1) + matTrace (matMul X X) ≤ ofNat K (d - 1) := by
      rw [← hnum_eq]
      exact add_le_add_left _ hpurity
    have hdiv : (ofNat K (d - 2) * (1 * 1) + matTrace (matMul X X)) / (ofNat K (d - 1) * ofNat K (d - 1)) ≤ ofNat K (d - 1) / (ofNat K (d - 1) * ofNat K (d - 1)) := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos hden_pos))
    have hrhs : ofNat K (d - 1) / (ofNat K (d - 1) * ofNat K (d - 1)) = 1 / ofNat K (d - 1) := by
      rw [div_eq_div_iff hden_ne hd1_ne]; grind
    rwa [hrhs] at hdiv
  · let e0 : Fin d := ⟨0, by omega⟩
    have htr0 : matTrace (matUnit e0 e0 : Mat K d d) = 1 := by
      rw [matTrace_unit, kdelta_self]
    have hsq0 : matMul (matUnit e0 e0 : Mat K d d) (matUnit e0 e0) = matUnit e0 e0 := by
      funext i j
      simp only [matMul, matUnit]
      have h1 : ∀ r : Fin d, (kdelta i e0 * kdelta r e0 : K) * (kdelta r e0 * kdelta j e0) =
          (kdelta i e0 * kdelta j e0) * (kdelta r e0 * kdelta r e0) := fun r => by grind
      rw [fsum_congr h1, fsum_mul_left, fsum_kdelta_mul_left, kdelta_self, mul_one]
    rw [whChannel_output_purity_exact hd, htr0, hsq0, htr0, hnum_eq]
    rw [div_eq_div_iff hden_ne hd1_ne]; grind

/-- **Single-Copy Operator-Norm Attainment Bridge**:
`Tr(|1⟩⟨1| Φ_d(|0⟩⟨0|)) = 1 / (d - 1) = nuInfFromHsep d 1 (hsepPaired d 1)` for all `d ≥ 2`. -/
theorem whChannel_single_copy_op_norm_attainment {d : Nat} (hd : 2 ≤ d) :
    let e0 : Fin d := ⟨0, by omega⟩
    let e1 : Fin d := ⟨1, by omega⟩
    matTrace (matMul (matUnit e1 e1) (whChannel d (matUnit e0 e0))) =
      1 / ofNat K (d - 1) ∧
    (1 : K) / ofNat K (d - 1) = nuInfFromHsep d 1 (hsepPaired d 1) := by
  intro e0 e1
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hne : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  constructor
  · have htr0 : matTrace (matUnit e0 e0 : Mat K d d) = 1 := by rw [matTrace_unit, kdelta_self]
    have hprod : matMul (matUnit e1 e1 : Mat K d d) (whChannel d (matUnit e0 e0)) =
        matSmul (1 / ofNat K (d - 1)) (matUnit e1 e1) := by
      funext i j
      simp only [matMul, matUnit, whChannel, matSmul, matSub, htr0, one_mul', matId, matTrans]
      have h1 : ∀ r : Fin d,
          (kdelta i e1 * kdelta r e1 : K) * (1 / ofNat K (d - 1) * (kdelta r j - kdelta j e0 * kdelta r e0)) =
            kdelta r e1 * (1 / ofNat K (d - 1) * kdelta i e1 * (kdelta r j - kdelta j e0 * kdelta r e0)) :=
        fun r => by grind
      rw [fsum_congr h1, fsum_kdelta_mul_left, kdelta_of_ne hne.symm, mul_zero, sub_zero]
      rw [kdelta_symm e1 j]; grind
    rw [hprod, matTrace_smul, matTrace_unit, kdelta_self, mul_one]
  · change (1 : K) / ofNat K (d - 1) =
      powK (ofNat K 2 / ofNat K (d - 1)) 1 * ((1 : K) / ofNat K 2 * powK (ofNat K (d - 1) / (ofNat K 2 * ofNat K d)) 0)
    rw [powK_one, powK_zero, mul_one, div_mul_div _ _ _ _ hd1_ne h2ne, mul_one,
        mul_comm (ofNat K (d - 1)), div_eq_div_iff hd1_ne (mul_ne_zero h2ne hd1_ne)]
    grind

end WernerHolevoChannel

-- ============================================================================
-- Section 6: Concrete Two-Copy `Φ_d^{⊗ 2}` & Heterogeneous `Φ_a ⊗ Φ_b` Bridges
-- ============================================================================

section TwoCopyChannel

variable {K : Type} [OrderedField K]

/-- Concrete heterogeneous two-factor Werner–Holevo channel `Φ_a ⊗ Φ_b` on `BipMat K a b`:
`((Φ_a ⊗ Φ_b)(X))_{i₁ i₂, j₁ j₂} = (δ_{i₁ j₁} δ_{i₂ j₂} Tr(X) - δ_{i₁ j₁} (Tr₁ X)_{j₂ i₂}
  - δ_{i₂ j₂} (Tr₂ X)_{j₁ i₁} + X_{j₁ j₂, i₁ i₂}) / ((a - 1)(b - 1))`. -/
def whChannelHetero2 (a b : Nat) (X : BipMat K a b) : BipMat K a b :=
  let c := 1 / (ofNat K (a - 1) * ofNat K (b - 1))
  fun i₁ i₂ j₁ j₂ =>
    c * (kdelta i₁ j₁ * kdelta i₂ j₂ * bipTrace X
       - kdelta i₁ j₁ * bipPartialTrace1 X j₂ i₂
       - kdelta i₂ j₂ * bipPartialTrace2 X j₁ i₁
       + bipTrans X i₁ i₂ j₁ j₂)

/-- Homogeneous two-copy Werner–Holevo channel `Φ_d^{⊗ 2}`. -/
def whChannel2 (d : Nat) (X : BipMat K d d) : BipMat K d d :=
  whChannelHetero2 d d X

/-- **Exact Tensor-Product Identity**: `(Φ_a ⊗ Φ_b)(A ⊗ B) = Φ_a(A) ⊗ Φ_b(B)`. -/
theorem whChannelHetero2_on_kron {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (A : Mat K a a) (B : Mat K b b) :
    whChannelHetero2 a b (bipKron A B) = bipKron (whChannel a A) (whChannel b B) := by
  have ha1 : (ofNat K (a - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hb1 : (ofNat K (b - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  funext i₁ i₂ j₁ j₂
  simp only [whChannelHetero2, bipTrace_kron, bipPartialTrace1_kron, bipPartialTrace2_kron,
             bipTrans, bipKron, whChannel, matSmul, matSub, matId, matTrans]
  have hc : (1 / ofNat K (a - 1) : K) * (1 / ofNat K (b - 1)) =
      1 / (ofNat K (a - 1) * ofNat K (b - 1)) := by
    rw [div_mul_div _ _ _ _ ha1 hb1, one_mul']
  have hR : (1 / ofNat K (a - 1) * (matTrace A * kdelta i₁ j₁ - A j₁ i₁)) *
            (1 / ofNat K (b - 1) * (matTrace B * kdelta i₂ j₂ - B j₂ i₂)) =
            ((1 / ofNat K (a - 1)) * (1 / ofNat K (b - 1))) *
            ((matTrace A * kdelta i₁ j₁ - A j₁ i₁) * (matTrace B * kdelta i₂ j₂ - B j₂ i₂)) := by
    grind
  rw [hR, hc]
  congr 1; grind

/-- **Exact Trace Preservation of `Φ_a ⊗ Φ_b`**: `Tr((Φ_a ⊗ Φ_b)(X)) = Tr(X)`. -/
theorem whChannelHetero2_trace {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (X : BipMat K a b) :
    bipTrace (whChannelHetero2 a b X) = bipTrace X := by
  have ha1 : (ofNat K (a - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hb1 : (ofNat K (b - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hab : ofNat K (a - 1) * ofNat K (b - 1) ≠ 0 := mul_ne_zero ha1 hb1
  unfold bipTrace whChannelHetero2
  have h1 : ∀ i₁ : Fin a,
      fsum b (fun i₂ =>
        1 / (ofNat K (a - 1) * ofNat K (b - 1)) *
          (kdelta i₁ i₁ * kdelta i₂ i₂ * bipTrace X
           - kdelta i₁ i₁ * bipPartialTrace1 X i₂ i₂
           - kdelta i₂ i₂ * bipPartialTrace2 X i₁ i₁
           + bipTrans X i₁ i₂ i₁ i₂)) =
      1 / (ofNat K (a - 1) * ofNat K (b - 1)) *
        (ofNat K b * bipTrace X - bipTrace X - ofNat K b * bipPartialTrace2 X i₁ i₁
         + bipPartialTrace2 X i₁ i₁) := by
    intro i₁
    rw [fsum_mul_left]
    congr 1
    have hpt1 : fsum b (fun i₂ => bipPartialTrace1 X i₂ i₂) = bipTrace X := by
      unfold bipPartialTrace1 bipTrace
      exact fsum_swap b a _
    have htr2 : fsum b (fun i₂ => bipTrans X i₁ i₂ i₁ i₂) = bipPartialTrace2 X i₁ i₁ := rfl
    have hterm : ∀ i₂ : Fin b,
        kdelta i₁ i₁ * kdelta i₂ i₂ * bipTrace X
          - kdelta i₁ i₁ * bipPartialTrace1 X i₂ i₂
          - kdelta i₂ i₂ * bipPartialTrace2 X i₁ i₁
          + bipTrans X i₁ i₂ i₁ i₂ =
        bipTrace X - bipPartialTrace1 X i₂ i₂ - bipPartialTrace2 X i₁ i₁
          + bipTrans X i₁ i₂ i₁ i₂ := by
      intro i₂; rw [kdelta_self, kdelta_self, mul_one, one_mul', one_mul', one_mul']
    rw [fsum_congr hterm, fsum_add, fsum_sub, fsum_sub,
        fsum_const, fsum_const, hpt1, htr2]
  rw [fsum_congr h1, fsum_mul_left, fsum_add, fsum_sub, fsum_sub,
      fsum_const, fsum_const, fsum_mul_left]
  have hpt2 : fsum a (fun i₁ => bipPartialTrace2 X i₁ i₁) = bipTrace X := rfl
  rw [hpt2]
  have hnum : ofNat K a * (ofNat K b * bipTrace X) - ofNat K a * bipTrace X -
      ofNat K b * bipTrace X + bipTrace X =
      (ofNat K (a - 1) * ofNat K (b - 1)) * bipTrace X := by
    rw [ofNat_sub (by omega : 1 ≤ a), ofNat_sub (by omega : 1 ≤ b), ofNat_one]; grind
  rw [hnum, ← mul_assoc, div_mul_cancel hab, one_mul']
  rfl

/-- Normalized maximally entangled state `ρ_Bell(d) = Ω_d / d`. -/
def bellState (d : Nat) : BipMat K d d :=
  bipSmul (1 / ofNat K d) (bipOmega d)

theorem bellState_trace {d : Nat} (hd : 1 ≤ d) :
    bipTrace (bellState d : BipMat K d d) = 1 := by
  have hd_ne : (ofNat K d : K) ≠ 0 := ofNat_ne_zero (by omega)
  unfold bellState
  rw [bipTrace_smul, bipOmega_trace, div_mul_cancel hd_ne]

theorem bellState_pure {d : Nat} (hd : 1 ≤ d) :
    bipMul (bellState d : BipMat K d d) (bellState d) = bellState d := by
  have hd_ne : (ofNat K d : K) ≠ 0 := ofNat_ne_zero (by omega)
  funext i j k l
  have hOm := congrFun (congrFun (congrFun (congrFun (bipOmega_sq (K := K) d) i) j) k) l
  simp only [bellState, bipMul, bipSmul] at hOm ⊢
  have h1 : ∀ m : Fin d,
      fsum d (fun n => (1 / ofNat K d * bipOmega d i j m n) * (1 / ofNat K d * bipOmega d m n k l)) =
        (1 / ofNat K d * (1 / ofNat K d)) * fsum d (fun n => bipOmega d i j m n * bipOmega d m n k l) := by
    intro m
    rw [← fsum_mul_left]
    exact fsum_congr (fun n => by grind)
  rw [fsum_congr h1, fsum_mul_left, hOm]
  rw [← mul_assoc, mul_assoc (1 / ofNat K d), div_mul_cancel hd_ne, mul_one]

/-- **Exact Two-Copy Bell-State Output Formula & `nuInfFromHsep` Attainment Bridge**:
On `ρ_Bell = Ω_d / d`, the concrete bipartite matrix channel `Φ_d^{⊗ 2}` satisfies
`Tr(ρ_Bell · Φ_d^{⊗ 2}(ρ_Bell)) = 2 / (d (d - 1)) = nuInfFromHsep d 2 (hsepTwoCopy d)`
for every `d ≥ 2`. -/
theorem whChannel2_bell_state_attainment {d : Nat} (hd : 2 ≤ d) :
    bipTrace (bipMul (bellState d) (whChannel2 d (bellState d))) =
      ofNat K 2 / (ofNat K d * ofNat K (d - 1)) ∧
    ofNat K 2 / (ofNat K d * ofNat K (d - 1)) =
      nuInfFromHsep d 2 (hsepTwoCopy d) := by
  have hd_ne : (ofNat K d : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hd1_ne : (ofNat K (d - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hpt1 : bipPartialTrace1 (bellState d : BipMat K d d) = matSmul (1 / ofNat K d) (matId d) := by
    funext i₂ j₂
    simp only [bipPartialTrace1, bellState, bipSmul, bipOmega, matSmul, matId]
    rw [fsum_mul_left, fsum_kdelta_mul_left]
  have hpt2 : bipPartialTrace2 (bellState d : BipMat K d d) = matSmul (1 / ofNat K d) (matId d) := by
    funext i₁ j₁
    simp only [bipPartialTrace2, bellState, bipSmul, bipOmega, matSmul, matId]
    rw [fsum_mul_left, fsum_kdelta_mul_right, kdelta_symm]
  have htrans : bipTrans (bellState d : BipMat K d d) = bellState d := by
    funext i₁ i₂ j₁ j₂
    simp only [bipTrans, bellState, bipSmul, bipOmega]
    rw [mul_comm (kdelta j₁ j₂)]
  have hout : whChannel2 d (bellState d : BipMat K d d) =
      bipSmul (1 / (ofNat K (d - 1) * ofNat K (d - 1)))
        (bipAdd (bipSmul (1 - ofNat K 2 / ofNat K d) (bipId d d)) (bellState d)) := by
    funext i₁ i₂ j₁ j₂
    simp only [whChannel2, whChannelHetero2, bellState_trace (by omega : 1 ≤ d),
               hpt1, hpt2, htrans, bipSmul, bipAdd, bipId, matSmul, matId]
    congr 1
    rw [kdelta_symm j₂ i₂, kdelta_symm j₁ i₁]
    have h2d : (1 / ofNat K d : K) + 1 / ofNat K d = ofNat K 2 / ofNat K d := by
      rw [← add_div, h2]
    grind
  constructor
  · rw [hout]
    have hmul : bipMul (bellState d : BipMat K d d)
        (bipSmul (1 / (ofNat K (d - 1) * ofNat K (d - 1)))
          (bipAdd (bipSmul (1 - ofNat K 2 / ofNat K d) (bipId d d)) (bellState d))) =
        bipSmul (1 / (ofNat K (d - 1) * ofNat K (d - 1)))
          (bipAdd (bipSmul (1 - ofNat K 2 / ofNat K d) (bellState d)) (bellState d)) := by
      have hI := bipMul_id_right (K := K) (bellState d)
      have hP := bellState_pure (K := K) (by omega : 1 ≤ d)
      funext i₁ i₂ j₁ j₂
      have hI' := congrFun (congrFun (congrFun (congrFun hI i₁) i₂) j₁) j₂
      have hP' := congrFun (congrFun (congrFun (congrFun hP i₁) i₂) j₁) j₂
      simp only [bipMul, bipSmul, bipAdd] at hI' hP' ⊢
      have h1 : ∀ k₁ : Fin d,
          fsum d (fun k₂ => bellState d i₁ i₂ k₁ k₂ *
            (1 / (ofNat K (d - 1) * ofNat K (d - 1)) *
              ((1 - ofNat K 2 / ofNat K d) * bipId d d k₁ k₂ j₁ j₂ + bellState d k₁ k₂ j₁ j₂))) =
          1 / (ofNat K (d - 1) * ofNat K (d - 1)) *
            ((1 - ofNat K 2 / ofNat K d) * fsum d (fun k₂ => bellState d i₁ i₂ k₁ k₂ * bipId d d k₁ k₂ j₁ j₂) +
             fsum d (fun k₂ => bellState d i₁ i₂ k₁ k₂ * bellState d k₁ k₂ j₁ j₂)) := by
        intro k₁
        have h2' : ∀ k₂ : Fin d,
            bellState d i₁ i₂ k₁ k₂ *
              (1 / (ofNat K (d - 1) * ofNat K (d - 1)) *
                ((1 - ofNat K 2 / ofNat K d) * bipId d d k₁ k₂ j₁ j₂ + bellState d k₁ k₂ j₁ j₂)) =
            1 / (ofNat K (d - 1) * ofNat K (d - 1)) *
              ((1 - ofNat K 2 / ofNat K d) * (bellState d i₁ i₂ k₁ k₂ * bipId d d k₁ k₂ j₁ j₂) +
               bellState d i₁ i₂ k₁ k₂ * bellState d k₁ k₂ j₁ j₂) := fun k₂ => by grind
        rw [fsum_congr h2', fsum_mul_left, fsum_add, fsum_mul_left]
      rw [fsum_congr h1, fsum_mul_left, fsum_add, fsum_mul_left, hI', hP']
    rw [hmul, bipTrace_smul, bipTrace_add, bipTrace_smul, bellState_trace (by omega : 1 ≤ d),
        mul_one]
    have hnum : 1 - ofNat K 2 / ofNat K d + 1 = ofNat K 2 * ofNat K (d - 1) / ofNat K d := by
      rw [ofNat_sub (by omega : 1 ≤ d), ofNat_one]
      rw [eq_div_iff' hd_ne]
      have hmuld : (1 - ofNat K 2 / ofNat K d + 1) * ofNat K d =
          ofNat K d - ofNat K 2 + ofNat K d := by
        rw [right_distrib, sub_mul, one_mul', div_mul_cancel hd_ne]
      rw [hmuld]; grind
    rw [hnum, div_mul_div _ _ _ _ (mul_ne_zero hd1_ne hd1_ne) hd_ne, one_mul']
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd1_ne hd1_ne) hd_ne) (mul_ne_zero hd_ne hd1_ne)]
    grind
  · unfold nuInfFromHsep hsepTwoCopy
    rw [powK_two, div_mul_div _ _ _ _ hd1_ne hd1_ne,
        div_mul_div _ _ _ _ (mul_ne_zero hd1_ne hd1_ne) (mul_ne_zero h2_ne hd_ne)]
    rw [div_eq_div_iff (mul_ne_zero hd_ne hd1_ne)
        (mul_ne_zero (mul_ne_zero hd1_ne hd1_ne) (mul_ne_zero h2_ne hd_ne))]
    grind

/-- Rank-`b` embedded maximally entangled state `ρ_Bell(a, b)` on `Fin a × Fin b` (`a ≥ b ≥ 2`):
supported on the first `b` basis vectors of `Fin a`. -/
def heteroBellState {a b : Nat} (_hba : b ≤ a) : BipMat K a b :=
  fun i₁ i₂ j₁ j₂ =>
    if i₁.val = i₂.val ∧ j₁.val = j₂.val then 1 / ofNat K b else 0

/-- **Exact Heterogeneous Two-Factor `(a, b)` Bell-State Attainment Bridge**:
For any `2 ≤ b ≤ a`, the concrete channel `Φ_a ⊗ Φ_b` satisfies
`Tr(ρ_Bell(a, b) · (Φ_a ⊗ Φ_b)(ρ_Bell(a, b))) = 2 / (b (a - 1))`, matching the
Choi conversion `(2/(a-1))(2/(b-1)) · (b - 1)/(2 b)`. -/
theorem whChannelHetero2_bell_attainment {a b : Nat} (hb : 2 ≤ b) (hba : b ≤ a) :
    bipTrace (bipMul (heteroBellState hba) (whChannelHetero2 a b (heteroBellState hba))) =
      ofNat K 2 / (ofNat K b * ofNat K (a - 1)) := by
  have hb_ne : (ofNat K b : K) ≠ 0 := ofNat_ne_zero (by omega)
  have ha1_ne : (ofNat K (a - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have hb1_ne : (ofNat K (b - 1) : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hsum_eq_val : ∀ (j : Fin b) (f : Fin a → K),
      fsum a (fun i => if i.val = j.val then f i else 0) = f (Fin.castLE hba j) := by
    intro j f
    have h : ∀ i : Fin a, (if i.val = j.val then f i else 0) =
        kdelta i (Fin.castLE hba j) * f i := by
      intro i
      unfold kdelta
      by_cases hij : i = Fin.castLE hba j
      · subst hij; simp [one_mul']
      · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        simp [hv, hij, zero_mul]
    rw [fsum_congr h, fsum_kdelta_mul_left]
  have hsum_eq_val_b : ∀ (i : Fin a) (f : Fin b → K),
      fsum b (fun j => if i.val = j.val then f j else 0) =
        if hi : i.val < b then f ⟨i.val, hi⟩ else 0 := by
    intro i f
    by_cases hi : i.val < b
    · simp only [hi, ↓reduceDIte]
      have h : ∀ j : Fin b, (if i.val = j.val then f j else 0) =
          kdelta ⟨i.val, hi⟩ j * f j := by
        intro j
        unfold kdelta
        by_cases hj : (⟨i.val, hi⟩ : Fin b) = j
        · subst hj; simp [one_mul']
        · have hv : i.val ≠ j.val := fun hv => hj (Fin.ext hv)
          simp [hv, hj, zero_mul]
      rw [fsum_congr h, fsum_kdelta_mul_right]
    · simp only [hi, ↓reduceDIte]
      have h : ∀ j : Fin b, (if i.val = j.val then f j else 0) = 0 := by
        intro j; have : i.val ≠ j.val := by have := j.isLt; omega
        simp [this]
      rw [fsum_congr h, fsum_zero]
  have htr : bipTrace (heteroBellState (K := K) hba) = 1 := by
    unfold bipTrace heteroBellState
    rw [fsum_swap a b]
    have h1 : ∀ j : Fin b,
        fsum a (fun i => if i.val = j.val ∧ i.val = j.val then (1 / ofNat K b : K) else 0) =
          1 / ofNat K b := by
      intro j
      have hcongr : ∀ i : Fin a,
          (if i.val = j.val ∧ i.val = j.val then (1 / ofNat K b : K) else 0) =
            (if i.val = j.val then (1 / ofNat K b : K) else 0) := by
        intro i; by_cases h : i.val = j.val <;> simp [h]
      rw [fsum_congr hcongr]
      exact hsum_eq_val j (fun _ => 1 / ofNat K b)
    rw [fsum_congr h1, fsum_const, mul_comm, div_mul_cancel hb_ne]
  have hpt1 : bipPartialTrace1 (heteroBellState (K := K) hba) = matSmul (1 / ofNat K b) (matId b) := by
    funext i₂ j₂
    simp only [bipPartialTrace1, heteroBellState, matSmul, matId]
    have h1 : ∀ k : Fin a,
        (if k.val = i₂.val ∧ k.val = j₂.val then (1 / ofNat K b : K) else 0) =
          if k.val = i₂.val then (if i₂ = j₂ then 1 / ofNat K b else 0) else 0 := by
      intro k
      by_cases hk : k.val = i₂.val
      · by_cases hij : i₂ = j₂
        · subst hij; simp [hk]
        · have hv : i₂.val ≠ j₂.val := fun hv => hij (Fin.ext hv)
          simp [hk, hij, hv]
      · simp [hk]
    rw [fsum_congr h1, hsum_eq_val i₂]
    unfold kdelta
    by_cases hij : i₂ = j₂ <;> simp [hij, mul_one, mul_zero]
  have hpt2 : bipPartialTrace2 (heteroBellState (K := K) hba) =
      fun i₁ j₁ => if i₁.val < b then (1 / ofNat K b) * kdelta i₁ j₁ else 0 := by
    funext i₁ j₁
    simp only [bipPartialTrace2, heteroBellState]
    have h1 : ∀ l : Fin b,
        (if i₁.val = l.val ∧ j₁.val = l.val then (1 / ofNat K b : K) else 0) =
          if i₁.val = l.val then (if i₁ = j₁ then 1 / ofNat K b else 0) else 0 := by
      intro l
      by_cases hl : i₁.val = l.val
      · by_cases hij : i₁ = j₁
        · subst hij; simp [hl]
        · have hv : i₁.val ≠ j₁.val := fun hv => hij (Fin.ext hv)
          have hjl : j₁.val ≠ l.val := by omega
          simp [hl, hij, hjl]
      · simp [hl]
    rw [fsum_congr h1, hsum_eq_val_b i₁]
    unfold kdelta
    by_cases hi : i₁.val < b
    · by_cases hij : i₁ = j₁ <;> simp [hi, hij, mul_one, mul_zero]
    · simp [hi]
  have htrans : bipTrans (heteroBellState (K := K) hba) = heteroBellState hba := by
    funext i₁ i₂ j₁ j₂
    simp only [bipTrans, heteroBellState]
    by_cases h1 : j₁.val = j₂.val <;> by_cases h2' : i₁.val = i₂.val <;> simp [h1, h2']
  have hval : bipTrace (bipMul (heteroBellState (K := K) hba)
      (whChannelHetero2 a b (heteroBellState hba))) =
      1 / (ofNat K (a - 1) * ofNat K (b - 1)) * (1 - 1 / ofNat K b - 1 / ofNat K b + 1) := by
    unfold bipTrace bipMul whChannelHetero2
    rw [htr, hpt1, hpt2, htrans]
    let c := 1 / (ofNat K (a - 1) * ofNat K (b - 1) : K)
    rw [fsum_swap a b]
    have houter : ∀ i₂ : Fin b,
        fsum a (fun i₁ =>
          fsum a (fun k₁ =>
            fsum b (fun k₂ =>
              heteroBellState hba i₁ i₂ k₁ k₂ *
                (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                  - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                  - kdelta k₂ i₂ * (if i₁.val < b then 1 / ofNat K b * kdelta i₁ k₁ else 0)
                  + heteroBellState hba k₁ k₂ i₁ i₂))))) =
        (1 / ofNat K b) * (c * (1 - 1 / ofNat K b - 1 / ofNat K b + 1)) := by
      intro i₂
      have hcollapse_i1 : ∀ i₁ : Fin a,
          fsum a (fun k₁ =>
            fsum b (fun k₂ =>
              heteroBellState hba i₁ i₂ k₁ k₂ *
                (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                  - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                  - kdelta k₂ i₂ * (if i₁.val < b then 1 / ofNat K b * kdelta i₁ k₁ else 0)
                  + heteroBellState hba k₁ k₂ i₁ i₂)))) =
          if i₁.val = i₂.val then
            (1 / ofNat K b) * (c * (1 - 1 / ofNat K b - 1 / ofNat K b + 1))
          else 0 := by
        intro i₁
        by_cases hi12 : i₁.val = i₂.val
        · simp only [hi12, ↓reduceIte, i₂.isLt]
          rw [fsum_swap a b]
          have hk2_val : ∀ k₂ : Fin b,
              fsum a (fun k₁ =>
                heteroBellState hba i₁ i₂ k₁ k₂ *
                  (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                    - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                    - kdelta k₂ i₂ * (1 / ofNat K b * kdelta i₁ k₁)
                    + heteroBellState hba k₁ k₂ i₁ i₂))) =
              (1 / ofNat K b) *
                (c * (kdelta (Fin.castLE hba k₂) i₁ * kdelta k₂ i₂ * 1
                  - kdelta (Fin.castLE hba k₂) i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                  - kdelta k₂ i₂ * (1 / ofNat K b * kdelta i₁ (Fin.castLE hba k₂))
                  + 1 / ofNat K b)) := by
            intro k₂
            have hk1_c : ∀ k₁ : Fin a,
                heteroBellState hba i₁ i₂ k₁ k₂ *
                  (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                    - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                    - kdelta k₂ i₂ * (1 / ofNat K b * kdelta i₁ k₁)
                    + heteroBellState hba k₁ k₂ i₁ i₂)) =
                if k₁.val = k₂.val then
                  (1 / ofNat K b) *
                    (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                      - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                      - kdelta k₂ i₂ * (1 / ofNat K b * kdelta i₁ k₁)
                      + 1 / ofNat K b))
                else 0 := by
              intro k₁
              unfold heteroBellState
              by_cases hk : k₁.val = k₂.val
              · simp [hi12, hk]
              · simp [hi12, hk, zero_mul]
            rw [fsum_congr hk1_c, hsum_eq_val k₂]
          rw [fsum_congr hk2_val, fsum_mul_left, fsum_mul_left]
          congr 2
          have hkd : ∀ k₂ : Fin b,
              (kdelta (Fin.castLE hba k₂) i₁ : K) = kdelta k₂ i₂ := by
            intro k₂
            unfold kdelta
            by_cases h : k₂ = i₂
            · subst h
              have heq : Fin.castLE hba k₂ = i₁ := Fin.ext hi12.symm
              simp [heq]
            · have hne : Fin.castLE hba k₂ ≠ i₁ := by
                intro heq; apply h; apply Fin.ext
                have := congrArg Fin.val heq; simp at this; omega
              simp [h, hne]
          have hterm2 : ∀ k₂ : Fin b,
              kdelta (Fin.castLE hba k₂) i₁ * kdelta k₂ i₂ * 1
                - kdelta (Fin.castLE hba k₂) i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                - kdelta k₂ i₂ * (1 / ofNat K b * kdelta i₁ (Fin.castLE hba k₂))
                + 1 / ofNat K b =
              kdelta k₂ i₂ * kdelta k₂ i₂
                - (1 / ofNat K b) * (kdelta k₂ i₂ * kdelta k₂ i₂)
                - (1 / ofNat K b) * (kdelta k₂ i₂ * kdelta k₂ i₂)
                + 1 / ofNat K b := by
            intro k₂
            simp only [matSmul, matId]
            rw [kdelta_symm i₁ (Fin.castLE hba k₂), hkd k₂, kdelta_symm i₂ k₂, mul_one]
            grind
          rw [fsum_congr hterm2, fsum_add, fsum_sub, fsum_sub,
              fsum_mul_left, fsum_kdelta_mul_left, kdelta_self,
              fsum_const, mul_one, mul_comm (ofNat K b), div_mul_cancel hb_ne]
        · simp only [hi12, ↓reduceIte]
          have hz : ∀ k₁ : Fin a,
              fsum b (fun k₂ =>
                heteroBellState hba i₁ i₂ k₁ k₂ *
                  (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                    - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                    - kdelta k₂ i₂ * (if i₁.val < b then 1 / ofNat K b * kdelta i₁ k₁ else 0)
                    + heteroBellState hba k₁ k₂ i₁ i₂))) = 0 := by
            intro k₁
            have hz2 : ∀ k₂ : Fin b,
                heteroBellState hba i₁ i₂ k₁ k₂ *
                  (c * (kdelta k₁ i₁ * kdelta k₂ i₂ * 1
                    - kdelta k₁ i₁ * matSmul (1 / ofNat K b) (matId b) i₂ k₂
                    - kdelta k₂ i₂ * (if i₁.val < b then 1 / ofNat K b * kdelta i₁ k₁ else 0)
                    + heteroBellState hba k₁ k₂ i₁ i₂)) = 0 := by
              intro k₂
              simp [heteroBellState, hi12, zero_mul]
            rw [fsum_congr hz2, fsum_zero]
          rw [fsum_congr hz, fsum_zero]
      rw [fsum_congr hcollapse_i1, hsum_eq_val i₂]
    rw [fsum_congr houter, fsum_const, ← mul_assoc, mul_comm (ofNat K b), div_mul_cancel hb_ne, one_mul']
  rw [hval]
  have hnum : (1 : K) - 1 / ofNat K b - 1 / ofNat K b + 1 =
      ofNat K 2 * ofNat K (b - 1) / ofNat K b := by
    rw [ofNat_sub (by omega : 1 ≤ b), ofNat_one, eq_div_iff' hb_ne]
    have hm : (1 - 1 / ofNat K b - 1 / ofNat K b + 1) * ofNat K b =
        ofNat K b - 1 - 1 + ofNat K b := by
      rw [right_distrib, sub_mul, sub_mul, one_mul', div_mul_cancel hb_ne]
    rw [hm]; grind
  rw [hnum, div_mul_div _ _ _ _ (mul_ne_zero ha1_ne hb1_ne) hb_ne, one_mul']
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero ha1_ne hb1_ne) hb_ne) (mul_ne_zero hb_ne ha1_ne)]
  grind

end TwoCopyChannel

-- ============================================================================
-- Section 7: Werner Partial-Transpose Spectral Decomposition & Headline Bridge
-- ============================================================================

section WernerPTSpectral

variable {K : Type} [OrderedField K]

/-- Werner operator `W(p_+, p_-) = p_+ P_+ + p_- P_-` on `K^d ⊗ K^d`. -/
def wernerOp (d : Nat) (pPlus pMinus : K) : BipMat K d d :=
  bipAdd (bipSmul pPlus (bipSymProj d)) (bipSmul pMinus (bipAntisymProj d))

/-- Complementary isotropic projector `Q_1 = I - Ω_d / d`. -/
def isoCompProj (d : Nat) : BipMat K d d :=
  bipSub (bipId d d) (bellState d)

theorem bipSymProj_pt (d : Nat) :
    bipPT (bipSymProj d : BipMat K d d) =
      bipSmul (1 / ofNat K 2) (bipAdd (bipId d d) (bipOmega d)) := by
  funext i j k l
  simp only [bipPT, bipSymProj, bipSmul, bipAdd, bipId, bipSwap, bipOmega]
  rw [kdelta_symm l j, kdelta_symm l k]

theorem bipAntisymProj_pt (d : Nat) :
    bipPT (bipAntisymProj d : BipMat K d d) =
      bipSmul (1 / ofNat K 2) (bipSub (bipId d d) (bipOmega d)) := by
  funext i j k l
  simp only [bipPT, bipAntisymProj, bipSmul, bipSub, bipId, bipSwap, bipOmega]
  rw [kdelta_symm l j, kdelta_symm l k]

/-- **Orthogonal Projector Decomposition `{Q_0, Q_1}` of the Isotropic Algebra**:
`Q_0 + Q_1 = I`, `Q_0² = Q_0`, `Q_1² = Q_1`, `Q_0 Q_1 = 0`,
`Tr(Q_0) = 1`, `Tr(Q_1) = d² - 1`. -/
theorem iso_projectors_orthogonal {d : Nat} (hd : 1 ≤ d) :
    bipAdd (bellState d : BipMat K d d) (isoCompProj d) = bipId d d ∧
    bipMul (bellState d : BipMat K d d) (bellState d) = bellState d ∧
    bipMul (bellState d : BipMat K d d) (isoCompProj d) = (fun _ _ _ _ => 0) ∧
    bipTrace (bellState d : BipMat K d d) = 1 ∧
    bipTrace (isoCompProj d : BipMat K d d) = ofNat K d * ofNat K d - 1 := by
  refine ⟨?_, bellState_pure hd, ?_, bellState_trace hd, ?_⟩
  · funext i j k l; simp only [bipAdd, isoCompProj, bipSub]; grind
  · funext i j k l
    have hI := congrFun (congrFun (congrFun (congrFun (bipMul_id_right (K := K) (bellState d)) i) j) k) l
    have hP := congrFun (congrFun (congrFun (congrFun (bellState_pure (K := K) hd) i) j) k) l
    simp only [bipMul, isoCompProj, bipSub] at hI hP ⊢
    have h1 : ∀ m : Fin d,
        fsum d (fun n => (bellState d : BipMat K d d) i j m n * ((bipId d d : BipMat K d d) m n k l - (bellState d : BipMat K d d) m n k l)) =
          fsum d (fun n => (bellState d : BipMat K d d) i j m n * (bipId d d : BipMat K d d) m n k l) -
          fsum d (fun n => (bellState d : BipMat K d d) i j m n * (bellState d : BipMat K d d) m n k l) := by
      intro m
      rw [fsum_congr (fun n => mul_sub ((bellState d : BipMat K d d) i j m n) ((bipId d d : BipMat K d d) m n k l) ((bellState d : BipMat K d d) m n k l)), fsum_sub]
    rw [fsum_congr h1, fsum_sub, hI, hP, sub_self]
  · unfold isoCompProj
    rw [bipTrace_sub, bipTrace_id, bellState_trace hd]

/-- **Exact Werner Partial-Transpose Spectral Decomposition**:
For every `d ≥ 1` and `p_+, p_- ∈ K`,
`(p_+ P_+ + p_- P_-)^Γ = (((1 + d) p_+ + (1 - d) p_-) / 2) Q_0 + ((p_+ + p_-) / 2) Q_1`,
directly proving the exact Werner PPT eigenvalue criterion on `d² × d²` matrices! -/
theorem werner_pt_spectral_decomposition {d : Nat} (hd : 1 ≤ d) (pPlus pMinus : K) :
    bipPT (wernerOp d pPlus pMinus) =
      bipAdd
        (bipSmul (((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2)
                 (bellState d))
        (bipSmul ((pPlus + pMinus) / ofNat K 2) (isoCompProj d)) := by
  have hd_ne : (ofNat K d : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  funext i j k l
  simp only [bipPT, wernerOp, bipAdd, bipSmul, bipSymProj, bipAntisymProj, bipSub,
             bellState, isoCompProj, bipSwap, bipOmega, bipId]
  have hL : pPlus * (1 / ofNat K 2 * (kdelta i k * kdelta l j + kdelta i j * kdelta l k)) +
            pMinus * (1 / ofNat K 2 * (kdelta i k * kdelta l j - kdelta i j * kdelta l k)) =
            ((pPlus + pMinus) * (kdelta i k * kdelta j l) +
             (pPlus - pMinus) * (kdelta i j * kdelta k l)) / ofNat K 2 := by
    rw [kdelta_symm l j, kdelta_symm l k, div_eq_mul_inv, div_eq_mul_inv]
    grind
  have hR : ((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2 *
              (1 / ofNat K d * (kdelta i j * kdelta k l)) +
            (pPlus + pMinus) / ofNat K 2 *
              (kdelta i k * kdelta j l - 1 / ofNat K d * (kdelta i j * kdelta k l)) =
            ((pPlus + pMinus) * (kdelta i k * kdelta j l) +
             (pPlus - pMinus) * (kdelta i j * kdelta k l)) / ofNat K 2 := by
    have hcoeff :
        (((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2 -
         (pPlus + pMinus) / ofNat K 2) * (1 / ofNat K d) =
        (pPlus - pMinus) / ofNat K 2 := by
      rw [← sub_div, div_mul_div _ _ _ _ h2_ne hd_ne]
      rw [div_eq_div_iff (mul_ne_zero h2_ne hd_ne) h2_ne]
      grind
    have hre : ((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2 *
                (1 / ofNat K d * (kdelta i j * kdelta k l)) +
              (pPlus + pMinus) / ofNat K 2 *
                (kdelta i k * kdelta j l - 1 / ofNat K d * (kdelta i j * kdelta k l)) =
              (pPlus + pMinus) / ofNat K 2 * (kdelta i k * kdelta j l) +
              ((((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2 -
                (pPlus + pMinus) / ofNat K 2) * (1 / ofNat K d)) * (kdelta i j * kdelta k l) := by
      grind
    rw [hre, hcoeff]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  rw [hL, hR]

/-- **Bundled End-to-End Operator-Theoretic Bridge Theorem**:
Combines the concrete matrix-level Choi identity, single-copy output purity bound & attainment,
two-copy homogeneous Bell attainment matching `nuInfFromHsep d 2 (hsepTwoCopy d)`, and Werner
partial-transpose spectral decomposition into one unified verified package for all `d ≥ 2`. -/
theorem werner_holevo_end_to_end_operator_bridge {d : Nat} (hd : 2 ≤ d) :
    (choiMat (whChannel d : Mat K d d → Mat K d d) =
      bipSmul (ofNat K 2 / ofNat K (d - 1)) (bipAntisymProj d)) ∧
    (∀ A B : Mat K d d,
      matTrace (matMul B (whChannel d A)) =
        nuInfFromHsep d 1 (bipTrace (bipMul (bipKron (matTrans A) B) (bipAntisymProj d)))) ∧
    (bipTrace (bipMul (bellState d : BipMat K d d) (whChannel2 d (bellState d))) =
      nuInfFromHsep d 2 (hsepTwoCopy d)) ∧
    (∀ pPlus pMinus : K,
      bipPT (wernerOp d pPlus pMinus) =
        bipAdd
          (bipSmul (((1 + ofNat K d) * pPlus + (1 - ofNat K d) * pMinus) / ofNat K 2)
                   (bellState d))
          (bipSmul ((pPlus + pMinus) / ofNat K 2) (isoCompProj d))) := by
  refine ⟨whChannel_choi_eq_antisymProj hd,
          fun A B => whChannel_expectation_choi_bridge hd A B,
          ?_,
          fun pPlus pMinus => werner_pt_spectral_decomposition (by omega) pPlus pMinus⟩
  have h := whChannel2_bell_state_attainment (K := K) hd
  exact h.1.trans h.2

end WernerPTSpectral

end WHTensorNorm

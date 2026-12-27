import AntisymTwoCopySep.PolarizedMinors
import AntisymTwoCopySep.AllPureTargets

/-!
# End-to-End Concrete Matrix, Code, Protocol & Monogamy Bridges

Closes the concrete finite-dimensional matrix, Kraus-instrument, `4 × 4` involution,
protocol virtual-coordinate, binary-entropy grouping, and one-way LOCC indicator bridges
for *"Exact Two-Copy Separable Distillation of Antisymmetric States"* (Ximing Wang,
December 2026) in pure Lean 4.33.1 with zero Mathlib and zero `sorry`:

1. **Concrete `d × e` Matrix Space & Exact Swap-Overlap Identity (Eq. (4))**:
   - Concrete Frobenius inner product `matInner`, squared norm `matFrobSq`, Gram traces
     `leftGramTrace` (`Tr(A Aᵀ B Bᵀ)`) and `rightGramTrace` (`Tr(Aᵀ A Bᵀ B)`), and
     antisymmetrized overlap `antisymOverlap` built directly from `polarizedMinor`.
   - Exact sum-of-squares nonnegativity of `antisymOverlap`, `leftGramTrace`, `rightGramTrace`,
     and Frobenius Cauchy–Schwarz `(Tr(Aᵀ B))² ≤ ‖A‖_F² ‖B‖_F²`.
   - Exact concrete Eq. (4) identity `4 ⟨A ⊗ B | P_as^(d) ⊗ P_as^(e) | A ⊗ B⟩ = ‖A‖_F² ‖B‖_F² - Tr(A Aᵀ B Bᵀ) - Tr(Aᵀ A Bᵀ B) + (Tr(Aᵀ B))²`.
   - Direct concrete derivation of the unrestricted overlap ceiling `≤ 2 ‖A‖_F² ‖B‖_F²` and
     the diagonal-basis swap lower bound `(2 / D) (Tr(Aᵀ B))² ≤ Tr(A Aᵀ B Bᵀ) + Tr(Aᵀ A Bᵀ B)`.
   - Concrete finite Kraus-instrument completeness totals (Eqs. (5)–(7)) bridging directly into
     `ConverseBounds.branchCharge_eq`, `ConverseBounds.branchCharge_nonneg`, and
     `ConverseBounds.global_charge_budget`.

2. **Concrete `4 × 4` Anti-Diagonal Involution `J`, Weighted AM–GM (Eq. (17)) & Theorem 4
   Extreme-Point Realization**:
   - Concrete `4 × 4` matrix multiplication, transpose, trace, diagonal matrices, and the
     involution `J4` (`J4² = I4`, `J4ᵀ = J4`, trace invariance under `J4`-conjugation).
   - Exact concrete matrix trace `Tr(D⁻¹ J4 D J4) = d₃/d₀ + d₂/d₁ + d₁/d₂ + d₀/d₃ ≥ 4` and
     Schmidt-weighted concrete trace bound `Tr(Λ D⁻¹ J4 D J4) ≥ 2 (a₀ a₃ + a₁ a₂) = L_*`.
   - Convex realization of any `x ∈ [L_* p, p]` from the `J`-fixed (`R = N₀ p`) and
     `J`-paired (`R = N₀ L_* p`) branches of Theorem 4.

3. **Concrete Protocol Virtual Coordinates & Unequal-Dimension Werner-Twirl Eigenvalues
   (Eqs. (9), (10), (12), (15))**:
   - Exact axis-filter (Eq. (9)), opposite-corner (Eq. (10)), and omitted-corner rank-3
     (Eq. (12)) virtual-coordinate bounds and attainment.
   - Exact symbolic four-sector Werner-twirl eigenvalues `(--, -+, +-, ++)` for the
     unequal-dimension covariant failure map `(f, g₁, g₂, 1)` of Eq. (15):
     `(f, 0, 0, 2 (D + 1) / (D (d + 1) (e + 1)))`, proved nonnegative for all `d, e ≥ 2`
     and recovering `2 / (d (d + 1))` at `d = e`.

4. **Concrete `d = 2, e ≥ 3` Leaf Entropy Grouping Bridge (`paper.tex` §6)**:
   - Direct proof of `L_* = 2(a₀ a₃ + a₁ a₂) ≤ 1` and chaining of `H_k ≤ 1 + L_*` with
     `R_k ≥ N₀ p_k L_*` into `ConverseBounds.yield_converse_d2_e`.

5. **Concrete One-Way LOCC `(d - 1)`-Symmetric Extendibility Indicator Monogamy (`paper.tex` §8)**:
   - Direct proof from a finite probability space `P : Fin N → K` and mutually exclusive
     success indicators `I : Fin (d - 1) → Fin N → K` (`∑_j I j ω ≤ 1`) to
     `p ≤ 1 / (d - 1)` via `ConverseBounds.one_way_locc_monogamy_bound`.

6. **Master End-to-End Integration Theorems**:
   - Unifying concrete matrix/Kraus converses, concrete `4 × 4` Theorem 4 bridges, and
     concrete heterogeneous + monogamy bridges.
-/

namespace AntisymTwoCopySep

namespace EndToEndBridges

open OrderedField
open ConverseBounds
open ExplicitProtocols
open AllPureTargets

variable {K : Type} [OrderedField K]

/-! ## Section 0: Finite-Sum Interchange & Algebraic Helpers -/

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

/-- Double-sum interchange over `Fin m` and `Fin n`. -/
theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
      fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n
  | succ k ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

/-- A finite sum of squares is nonnegative. -/
theorem fsum_sq_nonneg {n : Nat} (f : Fin n → K) :
    (0 : K) ≤ fsum n (fun i => f i * f i) :=
  fsum_nonneg (fun i => sq_nonneg (f i))

/-- Double sum distributes over right multiplication by a constant. -/
theorem fsum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  have h1 : fsum n (fun i => f i * c) = fsum n (fun i => c * f i) :=
    fsum_congr (fun i => OrderedField.mul_comm (f i) c)
  rw [h1, fsum_mul_left, OrderedField.mul_comm]

/-- Product of two finite sums equals the double sum of products. -/
theorem fsum_mul_fsum {m n : Nat} (f : Fin m → K) (g : Fin n → K) :
    fsum m f * fsum n g = fsum m (fun i => fsum n (fun j => f i * g j)) := by
  rw [← fsum_mul_right]
  apply fsum_congr
  intro i
  rw [← fsum_mul_left]

/-- Extracting a single nonnegative term from a finite sum. -/
theorem term_le_fsum {n : Nat} (f : Fin n → K) (hf : ∀ i, (0 : K) ≤ f i) (j : Fin n) :
    f j ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [fsum]
    by_cases h : j.val < k
    · let j' : Fin k := ⟨j.val, h⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      rw [hj]
      have h1 := ih (fun x => f x.castSucc) (fun x => hf x.castSucc) j'
      have h2 := add_le_add h1 (hf (Fin.last k))
      rwa [add_zero] at h2
    · have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hj]
      have h1 := fsum_nonneg (fun x : Fin k => hf x.castSucc)
      have h2 := add_le_add h1 (le_refl (f (Fin.last k)))
      rwa [zero_add'] at h2

/-- Indicator sum `∑_j (if j = i then v else 0) = v`. -/
theorem fsum_ite_eq {n : Nat} (i : Fin n) (v : K) :
    fsum n (fun j => if j = i then v else (0 : K)) = v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [fsum]
    by_cases h : i.val < k
    · let i' : Fin k := ⟨i.val, h⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      rw [hi]
      have hlast : (Fin.last k ≠ i'.castSucc) := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      rw [if_neg hlast, add_zero]
      have hcongr : fsum k (fun j : Fin k => if j.castSucc = i'.castSucc then v else (0 : K)) =
          fsum k (fun j : Fin k => if j = i' then v else (0 : K)) := by
        apply fsum_congr
        intro j
        by_cases hj : j = i'
        · subst hj; simp
        · have hjc : j.castSucc ≠ i'.castSucc := by
            intro heq; apply hj; exact Fin.ext (by simpa using congrArg Fin.val heq)
          simp [hj, hjc]
      rw [hcongr]
      exact ih i'
    · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [hi, if_pos rfl]
      have hzero : fsum k (fun j : Fin k => if j.castSucc = Fin.last k then v else (0 : K)) = 0 := by
        rw [fsum_congr (g := fun _ => (0 : K)) (fun j => by
          have hj : j.castSucc ≠ Fin.last k := by
            intro heq; have hv := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
          simp [hj])]
        exact fsum_zero k
      rw [hzero, zero_add']

/-- `fsum` of subtraction equals difference of `fsum`s. -/
theorem fsum_sub {n : Nat} (f g : Fin n → K) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero =>
    simp only [fsum, sub_self]
  | succ k ih =>
    simp only [fsum]
    rw [ih]
    simp only [OrderedField.sub_eq_add_neg, neg_add]
    ac_rfl

/-- `fsum` of negation equals negation of `fsum`. -/
theorem fsum_neg {n : Nat} (f : Fin n → K) :
    fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => simp only [fsum, neg_zero]
  | succ k ih =>
    simp only [fsum]
    rw [ih, neg_add]

/-- `fsum` of division by a constant. -/
theorem fsum_div {n : Nat} (f : Fin n → K) (c : K) :
    fsum n (fun i => f i / c) = fsum n f / c := by
  have h1 : fsum n (fun i => f i / c) = fsum n (fun i => f i * inv c) :=
    fsum_congr (fun i => OrderedField.div_eq_mul_inv (f i) c)
  rw [h1, fsum_mul_right, ← OrderedField.div_eq_mul_inv]

/-! ## Section 1: Concrete `d × e` Matrix Space, Antisymmetrizer & Eq. (4) Swap-Overlap Identity -/

/-- Frobenius inner product `Tr(Aᵀ B) = ∑_{i,k} A_{ik} B_{ik}` for `d × e` matrices. -/
def matInner {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  fsum d (fun i => fsum e (fun k => A i k * B i k))

/-- Squared Frobenius norm `‖A‖_F² = Tr(Aᵀ A) = ∑_{i,k} A_{ik}²`. -/
def matFrobSq {d e : Nat} (A : Fin d → Fin e → K) : K :=
  matInner A A

/-- Left Gram trace `Tr(A Aᵀ B Bᵀ) = ∑_{i,j} (∑_k A_{ik} A_{jk}) (∑_l B_{il} B_{jl})`. -/
def leftGramTrace {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  fsum d (fun i => fsum d (fun j =>
    fsum e (fun k => A i k * A j k) * fsum e (fun l => B i l * B j l)))

/-- Right Gram trace `Tr(Aᵀ A Bᵀ B) = ∑_{k,l} (∑_i A_{ik} A_{il}) (∑_j B_{jk} B_{jl})`. -/
def rightGramTrace {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  fsum e (fun k => fsum e (fun l =>
    fsum d (fun i => A i k * A i l) * fsum d (fun j => B j k * B j l)))

/-- Unnormalized sum of squared polarized `2 × 2` minors `∑_{i,j,k,l} C(A,B)_{ij,kl}²`. -/
def antisymOverlapSum {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
    polarizedMinor A B i j k l * polarizedMinor A B i j k l))))

/-- Concrete antisymmetrized overlap `⟨A ⊗ B | P_as^(d) ⊗ P_as^(e) | A ⊗ B⟩ = (1/16) ∑ C(A,B)²`. -/
def antisymOverlap {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  antisymOverlapSum A B / ofNat K 16

/-- Concrete branch charge `C₁(A, B) = (X - (2/D) R) / N₀` of a separable Kraus pair `(A, B)`. -/
def concreteBranchCharge {d e : Nat} (A B : Fin d → Fin e → K) : K :=
  (leftGramTrace A B + rightGramTrace A B -
    (ofNat K 2 / ofNat K (DNat d e)) * (matInner A B * matInner A B)) / N0 K d e

theorem matFrobSq_nonneg {d e : Nat} (A : Fin d → Fin e → K) :
    (0 : K) ≤ matFrobSq A :=
  fsum_nonneg (fun i => fsum_sq_nonneg (fun k => A i k))

theorem antisymOverlapSum_nonneg {d e : Nat} (A B : Fin d → Fin e → K) :
    (0 : K) ≤ antisymOverlapSum A B :=
  fsum_nonneg (fun i => fsum_nonneg (fun j => fsum_nonneg (fun k =>
    fsum_sq_nonneg (fun l => polarizedMinor A B i j k l))))

theorem antisymOverlap_nonneg {d e : Nat} (A B : Fin d → Fin e → K) :
    (0 : K) ≤ antisymOverlap A B :=
  div_nonneg (antisymOverlapSum_nonneg A B) (ofNat_pos (by omega))

/-- Sum-of-squares identity for `leftGramTrace`:
`Tr(A Aᵀ B Bᵀ) = ∑_{k,l} (∑_i A_{ik} B_{il})²`. -/
theorem leftGramTrace_eq_sq_sum {d e : Nat} (A B : Fin d → Fin e → K) :
    leftGramTrace A B =
      fsum e (fun k => fsum e (fun l =>
        fsum d (fun i => A i k * B i l) * fsum d (fun j => A j k * B j l))) := by
  unfold leftGramTrace
  have h1 : ∀ i j : Fin d,
      fsum e (fun k => A i k * A j k) * fsum e (fun l => B i l * B j l) =
      fsum e (fun k => fsum e (fun l => (A i k * B i l) * (A j k * B j l))) := by
    intro i j
    rw [fsum_mul_fsum]
    apply fsum_congr; intro k
    apply fsum_congr; intro l
    ac_rfl
  rw [fsum_congr (fun i => fsum_congr (fun j => h1 i j))]
  have hswap1 : ∀ i : Fin d,
      fsum d (fun j => fsum e (fun k => fsum e (fun l => (A i k * B i l) * (A j k * B j l)))) =
      fsum e (fun k => fsum e (fun l => fsum d (fun j => (A i k * B i l) * (A j k * B j l)))) := by
    intro i
    rw [fsum_swap]
    apply fsum_congr; intro k
    rw [fsum_swap]
  rw [fsum_congr hswap1, fsum_swap]
  apply fsum_congr; intro k
  rw [fsum_swap]
  apply fsum_congr; intro l
  rw [fsum_mul_fsum]

theorem leftGramTrace_nonneg {d e : Nat} (A B : Fin d → Fin e → K) :
    (0 : K) ≤ leftGramTrace A B := by
  rw [leftGramTrace_eq_sq_sum]
  exact fsum_nonneg (fun k => fsum_nonneg (fun l => sq_nonneg (fsum d (fun i => A i k * B i l))))

/-- Sum-of-squares identity for `rightGramTrace`:
`Tr(Aᵀ A Bᵀ B) = ∑_{i,j} (∑_k A_{ik} B_{jk})²`. -/
theorem rightGramTrace_eq_sq_sum {d e : Nat} (A B : Fin d → Fin e → K) :
    rightGramTrace A B =
      fsum d (fun i => fsum d (fun j =>
        fsum e (fun k => A i k * B j k) * fsum e (fun l => A i l * B j l))) := by
  unfold rightGramTrace
  have h1 : ∀ k l : Fin e,
      fsum d (fun i => A i k * A i l) * fsum d (fun j => B j k * B j l) =
      fsum d (fun i => fsum d (fun j => (A i k * B j k) * (A i l * B j l))) := by
    intro k l
    rw [fsum_mul_fsum]
    apply fsum_congr; intro i
    apply fsum_congr; intro j
    ac_rfl
  rw [fsum_congr (fun k => fsum_congr (fun l => h1 k l))]
  have hswap1 : ∀ k : Fin e,
      fsum e (fun l => fsum d (fun i => fsum d (fun j => (A i k * B j k) * (A i l * B j l)))) =
      fsum d (fun i => fsum d (fun j => fsum e (fun l => (A i k * B j k) * (A i l * B j l)))) := by
    intro k
    rw [fsum_swap]
    apply fsum_congr; intro i
    rw [fsum_swap]
  rw [fsum_congr hswap1, fsum_swap]
  apply fsum_congr; intro i
  rw [fsum_swap]
  apply fsum_congr; intro j
  rw [fsum_mul_fsum]

theorem rightGramTrace_nonneg {d e : Nat} (A B : Fin d → Fin e → K) :
    (0 : K) ≤ rightGramTrace A B := by
  rw [rightGramTrace_eq_sq_sum]
  exact fsum_nonneg (fun i => fsum_nonneg (fun j => sq_nonneg (fsum e (fun k => A i k * B j k))))

/-- Helper: 4-fold sum `∑_{i,k,j,l} f(i,k) * g(j,l) = (∑_{i,k} f(i,k)) * (∑_{j,l} g(j,l))`. -/
theorem fsum4_prod_sep {d e : Nat} (f g : Fin d → Fin e → K) :
    fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l => f i k * g j l)))) =
      fsum d (fun i => fsum e (fun k => f i k)) * fsum d (fun j => fsum e (fun l => g j l)) := by
  rw [fsum_mul_fsum]
  apply fsum_congr; intro i
  rw [fsum_swap]
  apply fsum_congr; intro j
  rw [fsum_mul_fsum]

/-- Concrete Frobenius Cauchy–Schwarz inequality: `(Tr(Aᵀ B))² ≤ ‖A‖_F² ‖B‖_F²`. -/
theorem matInner_sq_le_frobSq {d e : Nat} (A B : Fin d → Fin e → K) :
    matInner A B * matInner A B ≤ matFrobSq A * matFrobSq B := by
  have hnonneg : (0 : K) ≤ fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
      (A i k * B j l - A j l * B i k) * (A i k * B j l - A j l * B i k))))) :=
    fsum_nonneg (fun i => fsum_nonneg (fun k => fsum_nonneg (fun j =>
      fsum_sq_nonneg (fun l => A i k * B j l - A j l * B i k))))
  have hexp : fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
      (A i k * B j l - A j l * B i k) * (A i k * B j l - A j l * B i k))))) =
      ofNat K 2 * (matFrobSq A * matFrobSq B - matInner A B * matInner A B) := by
    have hterm : ∀ i j : Fin d, ∀ k l : Fin e,
        (A i k * B j l - A j l * B i k) * (A i k * B j l - A j l * B i k) =
        ((A i k * A i k) * (B j l * B j l) + (A j l * A j l) * (B i k * B i k)) -
        ((A i k * B i k) * (A j l * B j l) + (A i k * B i k) * (A j l * B j l)) := by
      intro i j k l
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      have h1 : A i k * B j l * (A i k * B j l) = A i k * A i k * (B j l * B j l) := by ac_rfl
      have h2 : A j l * B i k * (A j l * B i k) = A j l * A j l * (B i k * B i k) := by ac_rfl
      have h3 : A i k * B j l * (A j l * B i k) = A i k * B i k * (A j l * B j l) := by ac_rfl
      have h4 : A j l * B i k * (A i k * B j l) = A i k * B i k * (A j l * B j l) := by ac_rfl
      rw [h1, h2, h3, h4]; ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun k => fsum_congr (fun j =>
      fsum_congr (fun l => hterm i j k l))))]
    simp only [fsum_sub, fsum_add]
    have hA1 : fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
        (A i k * A i k) * (B j l * B j l))))) = matFrobSq A * matFrobSq B :=
      fsum4_prod_sep (fun i k => A i k * A i k) (fun j l => B j l * B j l)
    have hA2 : fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
        (A j l * A j l) * (B i k * B i k))))) = matFrobSq A * matFrobSq B := by
      have hcomm : fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
          (A j l * A j l) * (B i k * B i k))))) =
          fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
          (B i k * B i k) * (A j l * A j l))))) :=
        fsum_congr (fun i => fsum_congr (fun k => fsum_congr (fun j => fsum_congr (fun l =>
          OrderedField.mul_comm _ _))))
      rw [hcomm, fsum4_prod_sep (fun i k => B i k * B i k) (fun j l => A j l * A j l)]
      exact OrderedField.mul_comm _ _
    have hC : fsum d (fun i => fsum e (fun k => fsum d (fun j => fsum e (fun l =>
        (A i k * B i k) * (A j l * B j l))))) = matInner A B * matInner A B :=
      fsum4_prod_sep (fun i k => A i k * B i k) (fun j l => A j l * B j l)
    rw [hA1, hA2, hC]
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2, right_distrib, one_mul']
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  rw [hexp] at hnonneg
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hsub : (0 : K) ≤ matFrobSq A * matFrobSq B - matInner A B * matInner A B := by
    have h := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos h2pos))
    rw [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2pos), one_mul'] at h
    exact h
  exact sub_nonneg.mp hsub

/-- **Equation (4) Concrete Matrix Swap-Overlap Identity**:
For arbitrary `d × e` matrices `A, B` over any `OrderedField K`,
`4 ⟨A ⊗ B | P_as^(d) ⊗ P_as^(e) | A ⊗ B⟩ = ‖A‖_F² ‖B‖_F² - Tr(A Aᵀ B Bᵀ) - Tr(Aᵀ A Bᵀ B) + (Tr(Aᵀ B))²`. -/
theorem concrete_swap_overlap_identity {d e : Nat} (A B : Fin d → Fin e → K) :
    ofNat K 4 * antisymOverlap A B =
      matFrobSq A * matFrobSq B - leftGramTrace A B - rightGramTrace A B +
        matInner A B * matInner A B := by
  have hsum : antisymOverlapSum A B =
      ofNat K 4 * (matFrobSq A * matFrobSq B - leftGramTrace A B - rightGramTrace A B +
        matInner A B * matInner A B) := by
    unfold antisymOverlapSum polarizedMinor
    have hterm : ∀ i j : Fin d, ∀ k l : Fin e,
        (A i k * B j l + A j l * B i k - A i l * B j k - A j k * B i l) *
        (A i k * B j l + A j l * B i k - A i l * B j k - A j k * B i l) =
        (((A i k * A i k) * (B j l * B j l) + (A j l * A j l) * (B i k * B i k)) +
         ((A i l * A i l) * (B j k * B j k) + (A j k * A j k) * (B i l * B i l))) +
        (((A i k * B i k) * (A j l * B j l) + (A i k * B i k) * (A j l * B j l)) +
         ((A i l * B i l) * (A j k * B j k) + (A i l * B i l) * (A j k * B j k))) -
        (((A i k * A j k) * (B i l * B j l) + (A i k * A j k) * (B i l * B j l)) +
         ((A j l * A i l) * (B j k * B i k) + (A j l * A i l) * (B j k * B i k))) -
        (((A i k * A i l) * (B j k * B j l) + (A i k * A i l) * (B j k * B j l)) +
         ((A j l * A j k) * (B i l * B i k) + (A j l * A j k) * (B i l * B i k))) := by
      intro i j k l
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      have p1 : A i k * B j l * (A i k * B j l) = A i k * A i k * (B j l * B j l) := by ac_rfl
      have p2 : A j l * B i k * (A j l * B i k) = A j l * A j l * (B i k * B i k) := by ac_rfl
      have p3 : A i l * B j k * (A i l * B j k) = A i l * A i l * (B j k * B j k) := by ac_rfl
      have p4 : A j k * B i l * (A j k * B i l) = A j k * A j k * (B i l * B i l) := by ac_rfl
      have r1 : A i k * B j l * (A j l * B i k) = A i k * B i k * (A j l * B j l) := by ac_rfl
      have r2 : A j l * B i k * (A i k * B j l) = A i k * B i k * (A j l * B j l) := by ac_rfl
      have r3 : A i l * B j k * (A j k * B i l) = A i l * B i l * (A j k * B j k) := by ac_rfl
      have r4 : A j k * B i l * (A i l * B j k) = A i l * B i l * (A j k * B j k) := by ac_rfl
      have l1 : A i k * B j l * (A j k * B i l) = A i k * A j k * (B i l * B j l) := by ac_rfl
      have l2 : A j k * B i l * (A i k * B j l) = A i k * A j k * (B i l * B j l) := by ac_rfl
      have l3 : A j l * B i k * (A i l * B j k) = A j l * A i l * (B j k * B i k) := by ac_rfl
      have l4 : A i l * B j k * (A j l * B i k) = A j l * A i l * (B j k * B i k) := by ac_rfl
      have g1 : A i k * B j l * (A i l * B j k) = A i k * A i l * (B j k * B j l) := by ac_rfl
      have g2 : A i l * B j k * (A i k * B j l) = A i k * A i l * (B j k * B j l) := by ac_rfl
      have g3 : A j l * B i k * (A j k * B i l) = A j l * A j k * (B i l * B i k) := by ac_rfl
      have g4 : A j k * B i l * (A j l * B i k) = A j l * A j k * (B i l * B i k) := by ac_rfl
      rw [p1, p2, p3, p4, r1, r2, r3, r4, l1, l2, l3, l4, g1, g2, g3, g4]
      ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun j => fsum_congr (fun k =>
      fsum_congr (fun l => hterm i j k l))))]
    simp only [fsum_sub, fsum_add]
    have hU1 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i k * A i k) * (B j l * B j l))))) = matFrobSq A * matFrobSq B := by
      unfold matFrobSq matInner
      rw [fsum_mul_fsum]
      apply fsum_congr; intro i
      apply fsum_congr; intro j
      rw [fsum_mul_fsum]
    have hU2 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A j l * A j l) * (B i k * B i k))))) = matFrobSq A * matFrobSq B := by
      rw [fsum_swap]
      have hcomm : fsum d (fun j => fsum d (fun i => fsum e (fun k => fsum e (fun l =>
          (A j l * A j l) * (B i k * B i k))))) =
          fsum d (fun j => fsum d (fun i => fsum e (fun l => fsum e (fun k =>
          (A j l * A j l) * (B i k * B i k))))) :=
        fsum_congr (fun j => fsum_congr (fun i => fsum_swap _))
      rw [hcomm]
      exact hU1
    have hU3 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i l * A i l) * (B j k * B j k))))) = matFrobSq A * matFrobSq B := by
      have hsw : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
          (A i l * A i l) * (B j k * B j k))))) =
          fsum d (fun i => fsum d (fun j => fsum e (fun l => fsum e (fun k =>
          (A i l * A i l) * (B j k * B j k))))) :=
        fsum_congr (fun i => fsum_congr (fun j => fsum_swap _))
      rw [hsw]
      exact hU1
    have hU4 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A j k * A j k) * (B i l * B i l))))) = matFrobSq A * matFrobSq B := by
      rw [fsum_swap]
      exact hU1
    have hR1 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i k * B i k) * (A j l * B j l))))) = matInner A B * matInner A B := by
      unfold matInner
      rw [fsum_mul_fsum]
      apply fsum_congr; intro i
      apply fsum_congr; intro j
      rw [fsum_mul_fsum]
    have hR2 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i l * B i l) * (A j k * B j k))))) = matInner A B * matInner A B := by
      have hsw : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
          (A i l * B i l) * (A j k * B j k))))) =
          fsum d (fun i => fsum d (fun j => fsum e (fun l => fsum e (fun k =>
          (A i l * B i l) * (A j k * B j k))))) :=
        fsum_congr (fun i => fsum_congr (fun j => fsum_swap _))
      rw [hsw]
      exact hR1
    have hL1 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i k * A j k) * (B i l * B j l))))) = leftGramTrace A B := by
      unfold leftGramTrace
      apply fsum_congr; intro i
      apply fsum_congr; intro j
      rw [fsum_mul_fsum]
    have hL2 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A j l * A i l) * (B j k * B i k))))) = leftGramTrace A B := by
      rw [fsum_swap]
      have hsw : fsum d (fun j => fsum d (fun i => fsum e (fun k => fsum e (fun l =>
          (A j l * A i l) * (B j k * B i k))))) =
          fsum d (fun j => fsum d (fun i => fsum e (fun l => fsum e (fun k =>
          (A j l * A i l) * (B j k * B i k))))) :=
        fsum_congr (fun j => fsum_congr (fun i => fsum_swap _))
      rw [hsw]
      exact hL1
    have hG1 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A i k * A i l) * (B j k * B j l))))) = rightGramTrace A B := by
      unfold rightGramTrace
      have hsw1 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
          (A i k * A i l) * (B j k * B j l))))) =
          fsum e (fun k => fsum e (fun l => fsum d (fun i => fsum d (fun j =>
          (A i k * A i l) * (B j k * B j l))))) := by
        have ha : ∀ i : Fin d,
            fsum d (fun j => fsum e (fun k => fsum e (fun l => (A i k * A i l) * (B j k * B j l)))) =
            fsum e (fun k => fsum e (fun l => fsum d (fun j => (A i k * A i l) * (B j k * B j l)))) := by
          intro i; rw [fsum_swap]; apply fsum_congr; intro k; rw [fsum_swap]
        rw [fsum_congr ha, fsum_swap]
        apply fsum_congr; intro k; rw [fsum_swap]
      rw [hsw1]
      apply fsum_congr; intro k
      apply fsum_congr; intro l
      rw [fsum_mul_fsum]
    have hG2 : fsum d (fun i => fsum d (fun j => fsum e (fun k => fsum e (fun l =>
        (A j l * A j k) * (B i l * B i k))))) = rightGramTrace A B := by
      rw [fsum_swap]
      have hsw : fsum d (fun j => fsum d (fun i => fsum e (fun k => fsum e (fun l =>
          (A j l * A j k) * (B i l * B i k))))) =
          fsum d (fun j => fsum d (fun i => fsum e (fun l => fsum e (fun k =>
          (A j l * A j k) * (B i l * B i k))))) :=
        fsum_congr (fun j => fsum_congr (fun i => fsum_swap _))
      rw [hsw]
      exact hG1
    rw [hU1, hU2, hU3, hU4, hR1, hR2, hL1, hL2, hG1, hG2]
    have h4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
    rw [h4]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_neg, neg_add]
    ac_rfl
  unfold antisymOverlap
  rw [hsum]
  have h16ne : ofNat K 16 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h16eq : ofNat K 16 = ofNat K 4 * ofNat K 4 := by
    rw [← ofNat_mul]
  rw [mul_div_assoc, ← OrderedField.mul_assoc, h16eq]
  have h44 : ofNat K 4 * ofNat K 4 ≠ (0 : K) := by rw [← h16eq]; exact h16ne
  rw [OrderedField.mul_comm (ofNat K 4 * ofNat K 4), mul_div_cancel h44]

/-- **Concrete Unrestricted Overlap Ceiling**:
Directly from the matrix identity Eq. (4), `4 ⟨A ⊗ B | P_as^(d) ⊗ P_as^(e) | A ⊗ B⟩ ≤ 2 ‖A‖_F² ‖B‖_F²`. -/
theorem concrete_unrestricted_overlap_le_two {d e : Nat} (A B : Fin d → Fin e → K) :
    ofNat K 4 * antisymOverlap A B ≤ ofNat K 2 * (matFrobSq A * matFrobSq B) := by
  rw [concrete_swap_overlap_identity]
  have hX : (0 : K) ≤ leftGramTrace A B + rightGramTrace A B :=
    add_nonneg' (leftGramTrace_nonneg A B) (rightGramTrace_nonneg A B)
  have hR : matInner A B * matInner A B ≤ matFrobSq A * matFrobSq B :=
    matInner_sq_le_frobSq A B
  have hsub : matFrobSq A * matFrobSq B - leftGramTrace A B - rightGramTrace A B +
      matInner A B * matInner A B =
      matFrobSq A * matFrobSq B - (leftGramTrace A B + rightGramTrace A B) +
      matInner A B * matInner A B := by
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  rw [hsub]
  exact unrestricted_overlap_le_two (matFrobSq A * matFrobSq B)
    (leftGramTrace A B + rightGramTrace A B) (matInner A B * matInner A B) hX hR

/-- Concrete `D × D` diagonal matrix with diagonal entries `a : Fin D → K`. -/
def diagMat {D : Nat} (a : Fin D → K) : Fin D → Fin D → K :=
  fun i j => if i = j then a i else 0

theorem matInner_diagMat {D : Nat} (a : Fin D → K) (B : Fin D → Fin D → K) :
    matInner (diagMat a) B = fsum D (fun i => a i * B i i) := by
  unfold matInner diagMat
  apply fsum_congr; intro i
  have hcongr : fsum D (fun k => (if i = k then a i else (0 : K)) * B i k) =
      fsum D (fun k => if k = i then a i * B i i else (0 : K)) := by
    apply fsum_congr; intro k
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun heq => h heq.symm
      simp [h, h', zero_mul]
  rw [hcongr, fsum_ite_eq]

theorem leftGramTrace_diagMat_ge {D : Nat} (a : Fin D → K) (B : Fin D → Fin D → K) :
    fsum D (fun i => (a i * B i i) * (a i * B i i)) ≤ leftGramTrace (diagMat a) B := by
  rw [leftGramTrace_eq_sq_sum]
  have hcol : ∀ k : Fin D,
      (a k * B k k) * (a k * B k k) ≤
        fsum D (fun l => fsum D (fun i => diagMat a i k * B i l) *
                         fsum D (fun j => diagMat a j k * B j l)) := by
    intro k
    have hdiag : fsum D (fun i => diagMat a i k * B i k) = a k * B k k := by
      unfold diagMat
      have hcongr : fsum D (fun i => (if i = k then a i else (0 : K)) * B i k) =
          fsum D (fun i => if i = k then a k * B k k else (0 : K)) := by
        apply fsum_congr; intro i
        by_cases h : i = k
        · subst h; simp
        · simp [h, zero_mul]
      rw [hcongr, fsum_ite_eq]
    have hle := term_le_fsum
      (fun l => fsum D (fun i => diagMat a i k * B i l) *
                fsum D (fun j => diagMat a j k * B j l))
      (fun l => sq_nonneg _) k
    rwa [hdiag] at hle
  exact fsum_le_fsum hcol

theorem rightGramTrace_diagMat_ge {D : Nat} (a : Fin D → K) (B : Fin D → Fin D → K) :
    fsum D (fun i => (a i * B i i) * (a i * B i i)) ≤ rightGramTrace (diagMat a) B := by
  rw [rightGramTrace_eq_sq_sum]
  have hrow : ∀ i : Fin D,
      (a i * B i i) * (a i * B i i) ≤
        fsum D (fun j => fsum D (fun k => diagMat a i k * B j k) *
                         fsum D (fun l => diagMat a i l * B j l)) := by
    intro i
    have hdiag : fsum D (fun k => diagMat a i k * B i k) = a i * B i i := by
      unfold diagMat
      have hcongr : fsum D (fun k => (if i = k then a i else (0 : K)) * B i k) =
          fsum D (fun k => if k = i then a i * B i i else (0 : K)) := by
        apply fsum_congr; intro k
        by_cases h : k = i
        · subst h; simp
        · have h' : i ≠ k := fun heq => h heq.symm
          simp [h, h', zero_mul]
      rw [hcongr, fsum_ite_eq]
    have hle := term_le_fsum
      (fun j => fsum D (fun k => diagMat a i k * B j k) *
                fsum D (fun l => diagMat a i l * B j l))
      (fun j => sq_nonneg _) i
    rwa [hdiag] at hle
  exact fsum_le_fsum hrow

/-- **Concrete Diagonal-Basis Swap Lower Bound (`paper.tex` §2–§3)**:
For any diagonal `D × D` matrix `A = diag(a)` (`D > 0`) and arbitrary `B`,
`(2 / D) (Tr(Aᵀ B))² ≤ Tr(A Aᵀ B Bᵀ) + Tr(Aᵀ A Bᵀ B)`. -/
theorem concrete_diag_swap_lower_bound {D : Nat} (hD : 0 < D)
    (a : Fin D → K) (B : Fin D → Fin D → K) :
    ofNat K 2 / ofNat K D * (matInner (diagMat a) B * matInner (diagMat a) B) ≤
      leftGramTrace (diagMat a) B + rightGramTrace (diagMat a) B := by
  rw [matInner_diagMat]
  exact unrestricted_swap_lower_bound hD a (fun i => B i i)
    (leftGramTrace (diagMat a) B) (rightGramTrace (diagMat a) B)
    (leftGramTrace_diagMat_ge a B) (rightGramTrace_diagMat_ge a B)

/-- For any diagonal-basis Kraus pair `(diag(a), B)` at dimension `D ≥ 2`, the concrete
branch charge `concreteBranchCharge (diagMat a) B` is nonnegative. -/
theorem concrete_diag_branchCharge_nonneg {D : Nat} (hD : 2 ≤ D)
    (a : Fin D → K) (B : Fin D → Fin D → K) :
    (0 : K) ≤ concreteBranchCharge (diagMat a) B := by
  unfold concreteBranchCharge
  have hDmin : DNat D D = D := by unfold DNat; exact Nat.min_self D
  rw [hDmin]
  have h := concrete_diag_swap_lower_bound (by omega : 0 < D) a B
  exact div_nonneg (sub_nonneg.mpr h) (N0_pos hD hD)

/-- **Concrete Separable Kraus Instrument Completeness & Global Charge Budget (Eqs. (5)–(7))**:
Given a finite family of concrete separable Kraus matrix pairs `(A_m, B_m)` (`m : Fin M`)
whose observables satisfy operator completeness `∑ R_m = de`, `∑ X_m = de(d + e)`,
every branch satisfies the exact Eq. (6) charge identity
`concreteBranchCharge (A_m) (B_m) = u_m / N₀ - p_m + v * (R_m / N₀)` (with
`p_m = 4 ⟨A_m ⊗ B_m | P_as^(d) ⊗ P_as^(e) | A_m ⊗ B_m⟩ / N₀`), and the global sum of
concrete branch charges equals `BParam K d e` (Eq. (7)). -/
theorem concrete_kraus_instrument_charge_budget {d e M : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (A B : Fin M → Fin d → Fin e → K)
    (hR_tot : fsum M (fun m => matInner (A m) (B m) * matInner (A m) (B m)) = ofNat K (d * e))
    (hX_tot : fsum M (fun m => leftGramTrace (A m) (B m) + rightGramTrace (A m) (B m)) =
      ofNat K (d * e * (d + e))) :
    (∀ m, concreteBranchCharge (A m) (B m) =
      (matFrobSq (A m) * matFrobSq (B m)) / N0 K d e -
        (ofNat K 4 * antisymOverlap (A m) (B m)) / N0 K d e +
        vParam K d e * ((matInner (A m) (B m) * matInner (A m) (B m)) / N0 K d e)) ∧
    fsum M (fun m => concreteBranchCharge (A m) (B m)) = BParam K d e := by
  refine ⟨?_, ?_⟩
  · intro m
    unfold concreteBranchCharge
    apply branchCharge_eq hd he
      (matFrobSq (A m) * matFrobSq (B m))
      (leftGramTrace (A m) (B m) + rightGramTrace (A m) (B m))
      (matInner (A m) (B m) * matInner (A m) (B m))
      (ofNat K 4 * antisymOverlap (A m) (B m) / N0 K d e)
    rw [concrete_swap_overlap_identity (A m) (B m)]
    congr 1
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  · unfold concreteBranchCharge
    rw [fsum_div, fsum_sub, fsum_mul_left]
    exact global_charge_budget hd he _ _ hX_tot hR_tot

/-! ## Section 2: Concrete `4 × 4` Involution `J4`, Weighted AM–GM & Theorem 4 Extreme Points -/

/-- Concrete `4 × 4` matrix multiplication. -/
def mat4Mul (A B : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun i j => fsum 4 (fun k => A i k * B k j)

/-- Concrete `4 × 4` matrix transpose. -/
def mat4Trans (A : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun i j => A j i

/-- Concrete `4 × 4` matrix trace. -/
def mat4Tr (A : Fin 4 → Fin 4 → K) : K :=
  fsum 4 (fun i => A i i)

/-- Concrete `4 × 4` identity matrix. -/
def mat4Id (K : Type) [OrderedField K] : Fin 4 → Fin 4 → K :=
  fun i j => if i = j then 1 else 0

/-- Concrete `4 × 4` diagonal matrix. -/
def diag4 (v : Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun i j => if i = j then v i else 0

/-- Concrete `4 × 4` anti-diagonal involution `J4` swapping `0 ↔ 3` and `1 ↔ 2`. -/
def J4 (K : Type) [OrderedField K] : Fin 4 → Fin 4 → K :=
  fun i j => if i.val + j.val = 3 then 1 else 0

/-- Explicit `4`-term expansion of `fsum 4`. -/
theorem fsum_four (f : Fin 4 → K) :
    fsum 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [fsum, zero_add']
  rfl

theorem J4_symm : mat4Trans (J4 K) = J4 K := by
  funext i j
  unfold mat4Trans J4
  by_cases h : j.val + i.val = 3
  · have h' : i.val + j.val = 3 := by omega
    simp [h, h']
  · have h' : i.val + j.val ≠ 3 := by omega
    simp [h, h']

theorem J4_sq : mat4Mul (J4 K) (J4 K) = mat4Id K := by
  funext i j
  unfold mat4Mul J4 mat4Id
  rw [fsum_four]
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 => simp [mul_zero, add_zero, zero_add', mul_one]
  | 0, 1 => simp [mul_zero, zero_mul, add_zero]
  | 0, 2 => simp [mul_zero, zero_mul, add_zero]
  | 0, 3 => simp [mul_zero, zero_mul, add_zero]
  | 1, 0 => simp [mul_zero, zero_mul, add_zero]
  | 1, 1 => simp [mul_zero, add_zero, zero_add', mul_one]
  | 1, 2 => simp [mul_zero, zero_mul, add_zero]
  | 1, 3 => simp [mul_zero, zero_mul, add_zero]
  | 2, 0 => simp [mul_zero, zero_mul, add_zero]
  | 2, 1 => simp [mul_zero, zero_mul, add_zero]
  | 2, 2 => simp [mul_zero, add_zero, zero_add', mul_one]
  | 2, 3 => simp [mul_zero, zero_mul, add_zero]
  | 3, 0 => simp [mul_zero, zero_mul, add_zero]
  | 3, 1 => simp [mul_zero, zero_mul, add_zero]
  | 3, 2 => simp [mul_zero, zero_mul, add_zero]
  | 3, 3 => simp [mul_zero, add_zero, mul_one]

/-- Exact concrete `4 × 4` trace of `J4 M J4` equals `Tr(M)`. -/
theorem mat4Tr_J4_conj (M : Fin 4 → Fin 4 → K) :
    mat4Tr (mat4Mul (J4 K) (mat4Mul M (J4 K))) = mat4Tr M := by
  unfold mat4Tr mat4Mul J4
  rw [fsum_four, fsum_four]
  simp only [fsum_four]
  simp [mul_zero, zero_mul, add_zero, zero_add', one_mul', mul_one]
  ac_rfl

/-- Exact diagonal entry formula for `D⁻¹ J4 D J4` on `Fin 4`:
`Tr(D⁻¹ J4 D J4) = d₃/d₀ + d₂/d₁ + d₁/d₂ + d₀/d₃`. -/
theorem concrete_J4_diag_conj_trace (d : Fin 4 → K) :
    mat4Tr (mat4Mul (diag4 (fun i => inv (d i)))
      (mat4Mul (J4 K) (mat4Mul (diag4 d) (J4 K)))) =
      d ⟨3, by omega⟩ / d ⟨0, by omega⟩ +
      d ⟨2, by omega⟩ / d ⟨1, by omega⟩ +
      d ⟨1, by omega⟩ / d ⟨2, by omega⟩ +
      d ⟨0, by omega⟩ / d ⟨3, by omega⟩ := by
  unfold mat4Tr mat4Mul diag4 J4
  rw [fsum_four]
  simp only [fsum_four]
  simp [mul_zero, zero_mul, add_zero, zero_add', one_mul', mul_one]
  have hdiv : ∀ x y : K, inv x * y = y / x := by
    intro x y
    rw [OrderedField.div_eq_mul_inv, OrderedField.mul_comm]
  rw [hdiv, hdiv, hdiv, hdiv]

/-- **Concrete `4 × 4` Unweighted `J4`-Conjugation Trace Bound**:
For any positive diagonal `D = diag(d₀, d₁, d₂, d₃)`, `Tr(D⁻¹ J4 D J4) ≥ 4`. -/
theorem concrete_J4_diag_conj_trace_ge_four (d : Fin 4 → K)
    (hd : ∀ i, (0 : K) < d i) :
    ofNat K 4 ≤ mat4Tr (mat4Mul (diag4 (fun i => inv (d i)))
      (mat4Mul (J4 K) (mat4Mul (diag4 d) (J4 K)))) := by
  rw [concrete_J4_diag_conj_trace]
  have hpair : ∀ x y : K, (0 : K) < x → (0 : K) < y → ofNat K 2 ≤ x / y + y / x := by
    intro x y hx hy
    have h := reciprocal_pair_am_gm (1 : K) (1 : K) (x / y) (div_pos hx hy)
    rw [one_mul', one_mul', mul_one] at h
    have hinv : (1 : K) / (x / y) = y / x := by
      have hxne : x ≠ 0 := ne_of_gt hx
      have hyne : y ≠ 0 := ne_of_gt hy
      have hxyne : x / y ≠ 0 := ne_of_gt (div_pos hx hy)
      rw [div_eq_div_iff hxyne hxne, one_mul', OrderedField.mul_comm, div_mul_cancel hyne]
    rwa [hinv] at h
  have h03 := hpair (d ⟨3, by omega⟩) (d ⟨0, by omega⟩) (hd ⟨3, by omega⟩) (hd ⟨0, by omega⟩)
  have h12 := hpair (d ⟨2, by omega⟩) (d ⟨1, by omega⟩) (hd ⟨2, by omega⟩) (hd ⟨1, by omega⟩)
  have hadd := add_le_add h03 h12
  have h4 : ofNat K 2 + ofNat K 2 = ofNat K 4 := by
    rw [← ofNat_add]
  rw [h4] at hadd
  have hr : d ⟨3, by omega⟩ / d ⟨0, by omega⟩ + d ⟨0, by omega⟩ / d ⟨3, by omega⟩ +
      (d ⟨2, by omega⟩ / d ⟨1, by omega⟩ + d ⟨1, by omega⟩ / d ⟨2, by omega⟩) =
      d ⟨3, by omega⟩ / d ⟨0, by omega⟩ + d ⟨2, by omega⟩ / d ⟨1, by omega⟩ +
      d ⟨1, by omega⟩ / d ⟨2, by omega⟩ + d ⟨0, by omega⟩ / d ⟨3, by omega⟩ := by ac_rfl
  rwa [hr] at hadd

/-- **Equation (17) Concrete `4 × 4` Schmidt-Weighted `J4`-Conjugation AM–GM Bound**:
For arbitrary Schmidt amplitudes `a : Fin 4 → K` and positive diagonal `D = diag(d₀, d₁, d₂, d₃)`,
`Tr(diag(a²) D⁻¹ J4 D J4) ≥ 2 (a₀ a₃ + a₁ a₂) = L_*`. -/
theorem concrete_J4_weighted_am_gm (a d : Fin 4 → K)
    (hd : ∀ i, (0 : K) < d i) :
    ofNat K 2 * (a ⟨0, by omega⟩ * a ⟨3, by omega⟩ + a ⟨1, by omega⟩ * a ⟨2, by omega⟩) ≤
      mat4Tr (mat4Mul (diag4 (fun i => a i * a i))
        (mat4Mul (diag4 (fun i => inv (d i)))
          (mat4Mul (J4 K) (mat4Mul (diag4 d) (J4 K))))) := by
  have htr : mat4Tr (mat4Mul (diag4 (fun i => a i * a i))
      (mat4Mul (diag4 (fun i => inv (d i)))
        (mat4Mul (J4 K) (mat4Mul (diag4 d) (J4 K))))) =
      a ⟨0, by omega⟩ * a ⟨0, by omega⟩ * (d ⟨3, by omega⟩ / d ⟨0, by omega⟩) +
      a ⟨1, by omega⟩ * a ⟨1, by omega⟩ * (d ⟨2, by omega⟩ / d ⟨1, by omega⟩) +
      a ⟨2, by omega⟩ * a ⟨2, by omega⟩ * (d ⟨1, by omega⟩ / d ⟨2, by omega⟩) +
      a ⟨3, by omega⟩ * a ⟨3, by omega⟩ * (d ⟨0, by omega⟩ / d ⟨3, by omega⟩) := by
    unfold mat4Tr mat4Mul diag4 J4
    rw [fsum_four]
    simp only [fsum_four]
    simp [mul_zero, zero_mul, add_zero, zero_add', one_mul', mul_one]
    have hdiv : ∀ u x y : K, u * (inv x * y) = u * (y / x) := by
      intro u x y
      rw [OrderedField.div_eq_mul_inv, OrderedField.mul_comm y (inv x)]
    rw [hdiv, hdiv, hdiv, hdiv]
  rw [htr]
  have hinv_pair : ∀ x y : K, (0 : K) < x → (0 : K) < y →
      ∀ u : K, u / (x / y) = u * (y / x) := by
    intro x y hx hy u
    have hxne : x ≠ 0 := ne_of_gt hx
    have hyne : y ≠ 0 := ne_of_gt hy
    have hxyne : x / y ≠ 0 := ne_of_gt (div_pos hx hy)
    rw [div_eq_iff hxyne, OrderedField.mul_assoc,
        div_mul_div _ _ _ _ hxne hyne, OrderedField.mul_comm y x,
        div_self (mul_ne_zero hxne hyne), mul_one]
  have h1 := reciprocal_pair_am_gm (a ⟨0, by omega⟩) (a ⟨3, by omega⟩)
    (d ⟨3, by omega⟩ / d ⟨0, by omega⟩) (div_pos (hd ⟨3, by omega⟩) (hd ⟨0, by omega⟩))
  rw [hinv_pair (d ⟨3, by omega⟩) (d ⟨0, by omega⟩) (hd ⟨3, by omega⟩) (hd ⟨0, by omega⟩)] at h1
  have h2 := reciprocal_pair_am_gm (a ⟨1, by omega⟩) (a ⟨2, by omega⟩)
    (d ⟨2, by omega⟩ / d ⟨1, by omega⟩) (div_pos (hd ⟨2, by omega⟩) (hd ⟨1, by omega⟩))
  rw [hinv_pair (d ⟨2, by omega⟩) (d ⟨1, by omega⟩) (hd ⟨2, by omega⟩) (hd ⟨1, by omega⟩)] at h2
  have hadd := add_le_add h1 h2
  rw [← OrderedField.left_distrib] at hadd
  have hr : a ⟨0, by omega⟩ * a ⟨0, by omega⟩ * (d ⟨3, by omega⟩ / d ⟨0, by omega⟩) +
      a ⟨3, by omega⟩ * a ⟨3, by omega⟩ * (d ⟨0, by omega⟩ / d ⟨3, by omega⟩) +
      (a ⟨1, by omega⟩ * a ⟨1, by omega⟩ * (d ⟨2, by omega⟩ / d ⟨1, by omega⟩) +
       a ⟨2, by omega⟩ * a ⟨2, by omega⟩ * (d ⟨1, by omega⟩ / d ⟨2, by omega⟩)) =
      a ⟨0, by omega⟩ * a ⟨0, by omega⟩ * (d ⟨3, by omega⟩ / d ⟨0, by omega⟩) +
      a ⟨1, by omega⟩ * a ⟨1, by omega⟩ * (d ⟨2, by omega⟩ / d ⟨1, by omega⟩) +
      a ⟨2, by omega⟩ * a ⟨2, by omega⟩ * (d ⟨1, by omega⟩ / d ⟨2, by omega⟩) +
      a ⟨3, by omega⟩ * a ⟨3, by omega⟩ * (d ⟨0, by omega⟩ / d ⟨3, by omega⟩) := by ac_rfl
  rwa [hr] at hadd

/-- **Theorem 4 Extreme-Point Convex Realization**:
For any `p, L_*, x` with `L_* p ≤ x ≤ p`, there exist convex weights
`t_fix, t_pair ≥ 0` with `t_fix + t_pair = 1` such that combining the `J`-fixed branch
(`R = N₀ p`) and the `J`-paired branch (`R = N₀ L_* p`) realizes `R = N₀ x`. -/
theorem allpure_j_extreme_convex_realization (N0_val p Lstar x : K)
    (hx_lo : Lstar * p ≤ x)
    (hx_hi : x ≤ p) :
    ∃ t_fix t_pair : K,
      0 ≤ t_fix ∧ 0 ≤ t_pair ∧ t_fix + t_pair = 1 ∧
      t_fix * (N0_val * p) + t_pair * (N0_val * (Lstar * p)) = N0_val * x := by
  by_cases hdeg : p - Lstar * p = 0
  · refine ⟨1, 0, le_of_lt zero_lt_one, le_refl 0, add_zero 1, ?_⟩
    have hEq : Lstar * p = p := by
      have h : (p - Lstar * p) + Lstar * p = 0 + Lstar * p :=
        congrArg (fun z => z + Lstar * p) hdeg
      rw [sub_add_cancel, zero_add'] at h
      exact h.symm
    have hx_eq : x = p := le_antisymm hx_hi (hEq ▸ hx_lo)
    rw [one_mul', zero_mul, add_zero, hx_eq]
  · have hden_nonneg : (0 : K) ≤ p - Lstar * p := sub_nonneg.mpr (le_trans hx_lo hx_hi)
    have hden_pos : (0 : K) < p - Lstar * p := by
      rw [lt_iff_le_not_le]
      exact ⟨hden_nonneg, fun hle => hdeg (le_antisymm hle hden_nonneg)⟩
    let t_fix : K := (x - Lstar * p) / (p - Lstar * p)
    let t_pair : K := (p - x) / (p - Lstar * p)
    refine ⟨t_fix, t_pair,
      div_nonneg (sub_nonneg.mpr hx_lo) hden_pos,
      div_nonneg (sub_nonneg.mpr hx_hi) hden_pos, ?_, ?_⟩
    · dsimp only [t_fix, t_pair]
      rw [← add_div]
      have hnum : (x - Lstar * p) + (p - x) = p - Lstar * p := by
        simp only [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := (p + -Lstar * p) + (x + -x)) ?_ ?_
        · rw [neg_mul]; ac_rfl
        · rw [add_neg_cancel', add_zero, neg_mul]
      rw [hnum, div_self hdeg]
    · dsimp only [t_fix, t_pair]
      have hfactor : (x - Lstar * p) / (p - Lstar * p) * (N0_val * p) +
          (p - x) / (p - Lstar * p) * (N0_val * (Lstar * p)) =
          N0_val * (((x - Lstar * p) * p + (p - x) * (Lstar * p)) / (p - Lstar * p)) := by
        rw [add_div, OrderedField.left_distrib,
            div_mul_eq_mul_div, div_mul_eq_mul_div,
            mul_div_assoc, mul_div_assoc]
        congr 1
        · congr 1; ac_rfl
        · congr 1; ac_rfl
      rw [hfactor]
      congr 1
      rw [div_eq_iff hdeg]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul]
      have hcancel : x * p + -(Lstar * p * p) + (p * (Lstar * p) + -(x * (Lstar * p))) =
          (x * p + -(x * (Lstar * p))) + (p * (Lstar * p) + -(p * (Lstar * p))) := by
        have h1 : Lstar * p * p = p * (Lstar * p) := by ac_rfl
        rw [h1]; ac_rfl
      rw [hcancel, add_neg_cancel', add_zero]

/-! ## Section 3: Concrete Protocol Virtual Coordinates & Unequal Werner-Twirl Eigenvalues -/

/-- **Equation (9) Axis-Filter Virtual Coordinates**:
At equal dimension `d ≥ 3` with `0 ≤ c` and `(d - 1) c a ≤ 2`,
the axis-filter coordinates `(a, (d - 1) c a / 2, 0)` lie in `[0, 1]^3`. -/
theorem axis_filter_virtual_coords {d : Nat} (hd : 3 ≤ d) (a c : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c)
    (hprod : ofNat K (d - 1) * c * a ≤ ofNat K 2) :
    let c0 : K := a
    let c1 : K := ofNat K (d - 1) * c * a / ofNat K 2
    let c2 : K := 0
    (0 ≤ c0 ∧ c0 ≤ 1) ∧ (0 ≤ c1 ∧ c1 ≤ 1) ∧ (0 ≤ c2 ∧ c2 ≤ 1) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hdm1 : (0 : K) ≤ ofNat K (d - 1) := le_of_lt (ofNat_pos (by omega))
  refine ⟨⟨ha0, ha1⟩, ⟨?_, ?_⟩, ⟨le_refl 0, le_of_lt zero_lt_one⟩⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg hdm1 hc0) ha0) h2pos
  · rw [div_le_iff h2pos, one_mul']
    exact hprod

/-- **Equation (10) Opposite-Corner Virtual Coordinates**:
At equal dimension `d ≥ 3` with `0 ≤ b ≤ 1`, `0 ≤ c`, and `(d - 1)² c b ≤ 1`,
the opposite-corner coordinates `(b, 0, (d - 1)² c b)` lie in `[0, 1]^3`. -/
theorem opposite_corner_virtual_coords {d : Nat} (hd : 3 ≤ d) (b c : K)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hprod : K0 K d d * c * b ≤ 1) :
    let c0 : K := b
    let c1 : K := 0
    let c2 : K := K0 K d d * c * b
    (0 ≤ c0 ∧ c0 ≤ 1) ∧ (0 ≤ c1 ∧ c1 ≤ 1) ∧ (0 ≤ c2 ∧ c2 ≤ 1) := by
  have hK0 : (0 : K) ≤ K0 K d d := le_of_lt (K0_pos (by omega) (by omega))
  exact ⟨⟨hb0, hb1⟩, ⟨le_refl 0, le_of_lt zero_lt_one⟩,
    ⟨mul_nonneg (mul_nonneg hK0 hc0) hb0, hprod⟩⟩

/-- **Equation (12) Rank-3 Omitted-Corner Filter Virtual Coordinates**:
At equal dimension `d ≥ 3`, setting `w = 1 / (2 (d - 1)²)` gives virtual coordinates
`(3w, 2(d - 1)w, 2(d - 1)² w) = (3 / (2 (d - 1)²), 1 / (d - 1), 1) ∈ [0, 1]^3`,
exact attainment of `p = 3 / (2 K₀)` in Theorem 2. -/
theorem rank3_omitted_corner_virtual_coords {d : Nat} (hd : 3 ≤ d) :
    let w : K := 1 / (ofNat K 2 * K0 K d d)
    let c0 : K := ofNat K 3 * w
    let c1 : K := ofNat K 2 * ofNat K (d - 1) * w
    let c2 : K := ofNat K 2 * K0 K d d * w
    c0 = ofNat K 3 / (ofNat K 2 * K0 K d d) ∧
    c1 = 1 / ofNat K (d - 1) ∧
    c2 = 1 ∧
    (0 ≤ c0 ∧ c0 ≤ 1) ∧ (0 ≤ c1 ∧ c1 ≤ 1) := by
  have hK0pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hdm1pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2K0pos : (0 : K) < ofNat K 2 * K0 K d d := mul_pos h2pos hK0pos
  have h2K0ne : ofNat K 2 * K0 K d d ≠ 0 := ne_of_gt h2K0pos
  have hK0eq : K0 K d d = ofNat K (d - 1) * ofNat K (d - 1) := by
    unfold K0 K0Nat; rw [ofNat_mul]
  have hc0 : ofNat K 3 * (1 / (ofNat K 2 * K0 K d d)) =
      ofNat K 3 / (ofNat K 2 * K0 K d d) := by
    rw [mul_div_assoc, mul_one]
  have hc1 : ofNat K 2 * ofNat K (d - 1) * (1 / (ofNat K 2 * K0 K d d)) =
      1 / ofNat K (d - 1) := by
    rw [mul_div_assoc, mul_one, div_eq_div_iff h2K0ne (ne_of_gt hdm1pos), one_mul', hK0eq]
    ac_rfl
  have hc2 : ofNat K 2 * K0 K d d * (1 / (ofNat K 2 * K0 K d d)) = 1 := by
    rw [mul_div_assoc, mul_one, div_self h2K0ne]
  refine ⟨hc0, hc1, hc2, ?_, ?_⟩
  · rw [hc0]
    refine ⟨div_nonneg (le_of_lt (ofNat_pos (by omega))) h2K0pos, ?_⟩
    rw [div_le_iff h2K0pos, one_mul', hK0eq, ← ofNat_mul, ← ofNat_mul]
    have hdm1 : 2 ≤ d - 1 := by omega
    have hsq : 4 ≤ (d - 1) * (d - 1) := Nat.mul_le_mul hdm1 hdm1
    exact ofNat_le_ofNat (by omega)
  · rw [hc1]
    refine ⟨div_nonneg (le_of_lt zero_lt_one) hdm1pos, ?_⟩
    rw [div_le_iff hdm1pos, one_mul']
    have h1 : (1 : K) = ofNat K 1 := by simp [ofNat, zero_add']
    rw [h1]
    exact ofNat_le_ofNat (by omega)

/-- The four unequal-dimension Werner-twirl sector eigenvalues `(--, -+, +-, ++)` for
virtual diagonal coordinates `(c0, c1_d, c1_e, c2)` at local dimensions `(d, e)`. -/
def unequalSectorValues (d e : Nat) (c0 c1_d c1_e c2 : K) : K × K × K × K :=
  let td : K := ofNat K 2 / ofNat K (d + 1)
  let sd : K := 1 - td
  let te : K := ofNat K 2 / ofNat K (e + 1)
  let se : K := 1 - te
  (c0,
   sd * c0 + td * c1_d,
   se * c0 + te * c1_e,
   sd * se * c0 + td * se * c1_d + sd * te * c1_e + td * te * c2)

/-- **Equation (15) Exact Unequal-Dimension Werner-Twirl Sector Eigenvalues (All `d, e ≥ 2`)**:
The unequal-dimension covariant failure map `(f, g₁, g₂, 1)` has exact sector eigenvalues
`(f, 0, 0, 2 (D + 1) / (D (d + 1) (e + 1)))` on `(--, -+, +-, ++)`, all strictly nonnegative
(and recovering `2 / (d (d + 1))` when `d = e`). -/
theorem unequal_covariant_failure_sector_values {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) :
    unequalSectorValues d e (fParam K d e) (g1Param K d e) (g2Param K d e) 1 =
      (fParam K d e, 0, 0,
       ofNat K 2 * ofNat K (DNat d e + 1) /
         (ofNat K (DNat d e) * ofNat K (d + 1) * ofNat K (e + 1))) := by
  unfold unequalSectorValues fParam g1Param g2Param
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hep1_ne : ofNat K (e + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hem1_ne : ofNat K (e - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hD_pos : 0 < DNat d e := by unfold DNat; omega
  have hD_ne : ofNat K (DNat d e) ≠ (0 : K) := ne_of_gt (ofNat_pos hD_pos)
  have hK0_ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  have hK0_eq : K0 K d e = ofNat K (d - 1) * ofNat K (e - 1) := by
    unfold K0 K0Nat; rw [ofNat_mul]
  have hsd : (1 : K) - ofNat K 2 / ofNat K (d + 1) = ofNat K (d - 1) / ofNat K (d + 1) := by
    rw [eq_div_iff hdp1_ne, sub_mul, one_mul', div_mul_cancel hdp1_ne]
    have hnat : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by
      rw [← ofNat_add]; congr 1; omega
    rw [hnat, add_sub_cancel]
  have hse : (1 : K) - ofNat K 2 / ofNat K (e + 1) = ofNat K (e - 1) / ofNat K (e + 1) := by
    rw [eq_div_iff hep1_ne, sub_mul, one_mul', div_mul_cancel hep1_ne]
    have hnat : ofNat K (e + 1) = ofNat K (e - 1) + ofNat K 2 := by
      rw [← ofNat_add]; congr 1; omega
    rw [hnat, add_sub_cancel]
  let w : K := 1 - 1 / ofNat K (DNat d e)
  have hmid1 : (1 - ofNat K 2 / ofNat K (d + 1)) * (ofNat K 2 * w / K0 K d e) +
      ofNat K 2 / ofNat K (d + 1) * -(w / ofNat K (e - 1)) = 0 := by
    rw [hsd, mul_neg]
    have h1 : ofNat K (d - 1) / ofNat K (d + 1) * (ofNat K 2 * w / K0 K d e) =
        ofNat K 2 * w / (ofNat K (d + 1) * ofNat K (e - 1)) := by
      rw [div_mul_div _ _ _ _ hdp1_ne hK0_ne,
          div_eq_div_iff (mul_ne_zero hdp1_ne hK0_ne) (mul_ne_zero hdp1_ne hem1_ne), hK0_eq]
      ac_rfl
    have h2 : ofNat K 2 / ofNat K (d + 1) * (w / ofNat K (e - 1)) =
        ofNat K 2 * w / (ofNat K (d + 1) * ofNat K (e - 1)) :=
      div_mul_div _ _ _ _ hdp1_ne hem1_ne
    rw [h1, h2, add_neg_cancel']
  have hmid2 : (1 - ofNat K 2 / ofNat K (e + 1)) * (ofNat K 2 * w / K0 K d e) +
      ofNat K 2 / ofNat K (e + 1) * -(w / ofNat K (d - 1)) = 0 := by
    rw [hse, mul_neg]
    have h1 : ofNat K (e - 1) / ofNat K (e + 1) * (ofNat K 2 * w / K0 K d e) =
        ofNat K 2 * w / (ofNat K (e + 1) * ofNat K (d - 1)) := by
      rw [div_mul_div _ _ _ _ hep1_ne hK0_ne,
          div_eq_div_iff (mul_ne_zero hep1_ne hK0_ne) (mul_ne_zero hep1_ne hdm1_ne), hK0_eq]
      ac_rfl
    have h2 : ofNat K 2 / ofNat K (e + 1) * (w / ofNat K (d - 1)) =
        ofNat K 2 * w / (ofNat K (e + 1) * ofNat K (d - 1)) :=
      div_mul_div _ _ _ _ hep1_ne hdm1_ne
    rw [h1, h2, add_neg_cancel']
  have hpp : (1 - ofNat K 2 / ofNat K (d + 1)) * (1 - ofNat K 2 / ofNat K (e + 1)) *
        (ofNat K 2 * w / K0 K d e) +
      ofNat K 2 / ofNat K (d + 1) * (1 - ofNat K 2 / ofNat K (e + 1)) * -(w / ofNat K (e - 1)) +
      (1 - ofNat K 2 / ofNat K (d + 1)) * (ofNat K 2 / ofNat K (e + 1)) * -(w / ofNat K (d - 1)) +
      ofNat K 2 / ofNat K (d + 1) * (ofNat K 2 / ofNat K (e + 1)) * 1 =
      ofNat K 2 * ofNat K (DNat d e + 1) /
        (ofNat K (DNat d e) * ofNat K (d + 1) * ofNat K (e + 1)) := by
    have h12 : (1 - ofNat K 2 / ofNat K (d + 1)) * (1 - ofNat K 2 / ofNat K (e + 1)) *
          (ofNat K 2 * w / K0 K d e) +
        ofNat K 2 / ofNat K (d + 1) * (1 - ofNat K 2 / ofNat K (e + 1)) * -(w / ofNat K (e - 1)) = 0 := by
      have hf : (1 - ofNat K 2 / ofNat K (d + 1)) * (1 - ofNat K 2 / ofNat K (e + 1)) *
            (ofNat K 2 * w / K0 K d e) +
          ofNat K 2 / ofNat K (d + 1) * (1 - ofNat K 2 / ofNat K (e + 1)) * -(w / ofNat K (e - 1)) =
          (1 - ofNat K 2 / ofNat K (e + 1)) *
            ((1 - ofNat K 2 / ofNat K (d + 1)) * (ofNat K 2 * w / K0 K d e) +
             ofNat K 2 / ofNat K (d + 1) * -(w / ofNat K (e - 1))) := by
        rw [OrderedField.left_distrib]; congr 1 <;> ac_rfl
      rw [hf, hmid1, mul_zero]
    rw [h12, zero_add', hsd, mul_one, mul_neg]
    have h3 : ofNat K (d - 1) / ofNat K (d + 1) * (ofNat K 2 / ofNat K (e + 1)) *
        (w / ofNat K (d - 1)) =
        ofNat K 2 * w / (ofNat K (d + 1) * ofNat K (e + 1)) := by
      rw [div_mul_div _ _ _ _ hdp1_ne hep1_ne,
          div_mul_div _ _ _ _ (mul_ne_zero hdp1_ne hep1_ne) hdm1_ne,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero hdp1_ne hep1_ne) hdm1_ne)
            (mul_ne_zero hdp1_ne hep1_ne)]
      ac_rfl
    have h4 : ofNat K 2 / ofNat K (d + 1) * (ofNat K 2 / ofNat K (e + 1)) =
        ofNat K 2 * ofNat K 2 / (ofNat K (d + 1) * ofNat K (e + 1)) :=
      div_mul_div _ _ _ _ hdp1_ne hep1_ne
    rw [h3, h4]
    have hcomb : -(ofNat K 2 * w / (ofNat K (d + 1) * ofNat K (e + 1))) +
        ofNat K 2 * ofNat K 2 / (ofNat K (d + 1) * ofNat K (e + 1)) =
        ofNat K 2 * (ofNat K 2 - w) / (ofNat K (d + 1) * ofNat K (e + 1)) := by
      rw [OrderedField.add_comm, ← OrderedField.sub_eq_add_neg, ← sub_div, ← mul_sub]
    rw [hcomb]
    have h2subw : ofNat K 2 - w = ofNat K (DNat d e + 1) / ofNat K (DNat d e) := by
      dsimp only [w]
      rw [eq_div_iff hD_ne]
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      have hDp1 : ofNat K (DNat d e + 1) = ofNat K (DNat d e) + 1 := by
        rw [ofNat_add]; simp [ofNat, zero_add']
      rw [h2eq, hDp1]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, right_distrib, one_mul', neg_mul]
      rw [div_mul_cancel hD_ne]
      refine Eq.trans (b := ofNat K (DNat d e) + 1 + (ofNat K (DNat d e) + -ofNat K (DNat d e))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rw [h2subw, mul_div_assoc, div_div _ _ _ hD_ne (mul_ne_zero hdp1_ne hep1_ne)]
    congr 1; ac_rfl
  exact Prod.ext rfl (Prod.ext hmid1 (Prod.ext hmid2 hpp))

/-- All four Werner-twirl sector eigenvalues of the unequal-dimension covariant failure map
are nonnegative for all `d, e ≥ 2`. -/
theorem unequal_covariant_failure_sector_nonneg {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) :
    let s := unequalSectorValues d e (fParam K d e) (g1Param K d e) (g2Param K d e) 1
    0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2 := by
  dsimp only
  rw [unequal_covariant_failure_sector_values hd he]
  have hD_pos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hD_ge2 : (1 : K) ≤ ofNat K (DNat d e) := by
    have h1 : (1 : K) = ofNat K 1 := by simp [ofNat, zero_add']
    rw [h1]; exact ofNat_le_ofNat (by unfold DNat; omega)
  have h1sub : (0 : K) ≤ 1 - 1 / ofNat K (DNat d e) := by
    rw [sub_nonneg, div_le_iff hD_pos, one_mul']
    exact hD_ge2
  refine ⟨?_, le_refl 0, le_refl 0, ?_⟩
  · unfold fParam
    exact div_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by omega))) h1sub) (K0_pos hd he)
  · exact div_nonneg
      (mul_nonneg (le_of_lt (ofNat_pos (by omega))) (le_of_lt (ofNat_pos (by omega))))
      (mul_pos (mul_pos hD_pos (ofNat_pos (by omega))) (ofNat_pos (by omega)))

/-! ## Section 4: Concrete `d = 2, e ≥ 3` Binary-Entropy Grouping Bridge (`paper.tex` §6) -/

/-- **Algebraic Grouping Bound `L_* ≤ 1`**:
For any four Schmidt amplitudes `a₀, a₁, a₂, a₃` with `∑ aᵢ² = 1`,
`L_* = 2 (a₀ a₃ + a₁ a₂) ≤ 1`. -/
theorem Lstar_le_one (a0 a1 a2 a3 : K)
    (hnorm : a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 = 1) :
    ofNat K 2 * (a0 * a3 + a1 * a2) ≤ 1 := by
  have h1 := reciprocal_pair_am_gm a0 a3 1 zero_lt_one
  have h2 := reciprocal_pair_am_gm a1 a2 1 zero_lt_one
  rw [mul_one, div_one] at h1 h2
  have hadd := add_le_add h1 h2
  rw [← OrderedField.left_distrib] at hadd
  have hsum : a0 * a0 + a3 * a3 + (a1 * a1 + a2 * a2) =
      a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 := by ac_rfl
  rwa [hsum, hnorm] at hadd

/-- **Concrete `d = 2, e ≥ 3` Leaf-to-Yield Converse Bridge**:
If every pure output leaf `k` satisfies `H_k ≤ 1 + L_k` (from binary-entropy grouping
`H₂(λ₀+λ₃, λ₁+λ₂) ≤ 1` plus `h₂ ≤ 2 √(uv)` on each pair) and `N₀ p_k L_k ≤ R_k`
(from the `J`-conjugation trace bound), with `∑ p_k ≤ 1` and `∑ R_k ≤ 2e`,
then `∑ p_k H_k ≤ 1 + 1 / (e - 1)`. -/
theorem d2_e_concrete_leaf_yield_converse {e n : Nat} (he : 3 ≤ e)
    (p H L R : Fin n → K)
    (hp0 : ∀ k, 0 ≤ p k)
    (hH_group : ∀ k, H k ≤ 1 + L k)
    (hR_lower : ∀ k, N0 K 2 e * (p k * L k) ≤ R k)
    (hp_sum : fsum n p ≤ 1)
    (hR_sum : fsum n R ≤ ofNat K (2 * e)) :
    fsum n (fun k => p k * H k) ≤ 1 + 1 / ofNat K (e - 1) := by
  have hN0pos : (0 : K) < N0 K 2 e := N0_pos (by omega) (by omega)
  apply yield_converse_d2_e he p H R _ hp_sum hR_sum
  intro k
  have h1 : p k * H k ≤ p k * (1 + L k) := mul_le_mul_of_nonneg_left (hH_group k) (hp0 k)
  rw [OrderedField.left_distrib, mul_one] at h1
  have h2 : p k * L k ≤ R k / N0 K 2 e := by
    rw [le_div_iff hN0pos, OrderedField.mul_comm]
    exact hR_lower k
  exact le_trans h1 (OrderedField.add_le_add_left (p k) h2)

/-! ## Section 5: Concrete One-Way LOCC `(d - 1)`-Symmetric Extendibility Indicator Monogamy -/

/-- **Concrete One-Way LOCC Indicator Monogamy (`paper.tex` §8 Proposition)**:
On any finite outcome space `Fin N` with probability weights `P : Fin N → K`
(`P ω ≥ 0`, `∑_ω P ω = 1`) and `d - 1` mutually exclusive success indicators
`I : Fin (d - 1) → Fin N → K` (`∑_j I j ω ≤ 1` for every `ω`) having identical
symmetric-extension marginal probability `∑_ω P ω * I j ω = p` for every `j`,
we have `p ≤ 1 / (d - 1)` for arbitrary copy count. -/
theorem concrete_one_way_locc_indicator_monogamy {d N : Nat} (hd : 2 ≤ d)
    (P : Fin N → K) (I : Fin (d - 1) → Fin N → K) (p : K)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : fsum N P = 1)
    (hI_excl : ∀ ω, fsum (d - 1) (fun j => I j ω) ≤ 1)
    (hI_sym : ∀ j, fsum N (fun ω => P ω * I j ω) = p) :
    p ≤ 1 / ofNat K (d - 1) := by
  apply one_way_locc_monogamy_bound hd p (fun j => fsum N (fun ω => P ω * I j ω)) hI_sym
  rw [fsum_swap]
  have hpt : ∀ ω : Fin N, fsum (d - 1) (fun j => P ω * I j ω) ≤ P ω := by
    intro ω
    rw [fsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (hI_excl ω) (hP_nonneg ω)
    rwa [mul_one] at h
  have hsum := fsum_le_fsum hpt
  rwa [hP_sum] at hsum

/-! ## Section 6: Master End-to-End Integration Theorems -/

/-- **Master End-to-End Bridge 1 (Concrete Kraus Matrices → Eq. (4) → Eq. (5)–(7) Charge Budget)**:
Unifies the concrete matrix overlap identity, unrestricted overlap ceiling `≤ 2`, Eq. (6)
branch-charge decomposition, and Eq. (7) global charge budget `BParam K d e` for all `d, e ≥ 2`. -/
theorem master_concrete_matrix_converse {d e M : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (A B : Fin M → Fin d → Fin e → K)
    (hR_tot : fsum M (fun m => matInner (A m) (B m) * matInner (A m) (B m)) = ofNat K (d * e))
    (hX_tot : fsum M (fun m => leftGramTrace (A m) (B m) + rightGramTrace (A m) (B m)) =
      ofNat K (d * e * (d + e))) :
    (∀ m, ofNat K 4 * antisymOverlap (A m) (B m) ≤
      ofNat K 2 * (matFrobSq (A m) * matFrobSq (B m))) ∧
    (∀ m, concreteBranchCharge (A m) (B m) =
      (matFrobSq (A m) * matFrobSq (B m)) / N0 K d e -
        (ofNat K 4 * antisymOverlap (A m) (B m)) / N0 K d e +
        vParam K d e * ((matInner (A m) (B m) * matInner (A m) (B m)) / N0 K d e)) ∧
    fsum M (fun m => concreteBranchCharge (A m) (B m)) = BParam K d e := by
  have hbudget := concrete_kraus_instrument_charge_budget hd he A B hR_tot hX_tot
  exact ⟨fun m => concrete_unrestricted_overlap_le_two (A m) (B m), hbudget.1, hbudget.2⟩

/-- **Master End-to-End Bridge 2 (Concrete `4 × 4` `J4`-Involution → Eq. (17) → Theorem 4 Realization)**:
Unifies `J4² = I4`, the concrete `4 × 4` Schmidt-weighted AM–GM trace bound `Tr(Λ D⁻¹ J4 D J4) ≥ L_*`,
and the convex `J`-fixed / `J`-paired realization of any `x ∈ [L_* p, p]`. -/
theorem master_concrete_equal_dim_allpure_bridge (a d : Fin 4 → K)
    (hd : ∀ i, (0 : K) < d i)
    (N0_val p x : K)
    (hx_lo : ofNat K 2 * (a ⟨0, by omega⟩ * a ⟨3, by omega⟩ + a ⟨1, by omega⟩ * a ⟨2, by omega⟩) * p ≤ x)
    (hx_hi : x ≤ p) :
    mat4Mul (J4 K) (J4 K) = mat4Id K ∧
    ofNat K 2 * (a ⟨0, by omega⟩ * a ⟨3, by omega⟩ + a ⟨1, by omega⟩ * a ⟨2, by omega⟩) ≤
      mat4Tr (mat4Mul (diag4 (fun i => a i * a i))
        (mat4Mul (diag4 (fun i => inv (d i)))
          (mat4Mul (J4 K) (mat4Mul (diag4 d) (J4 K))))) ∧
    ∃ t_fix t_pair : K,
      0 ≤ t_fix ∧ 0 ≤ t_pair ∧ t_fix + t_pair = 1 ∧
      t_fix * (N0_val * p) +
        t_pair * (N0_val * (ofNat K 2 * (a ⟨0, by omega⟩ * a ⟨3, by omega⟩ +
          a ⟨1, by omega⟩ * a ⟨2, by omega⟩) * p)) = N0_val * x :=
  ⟨J4_sq, concrete_J4_weighted_am_gm a d hd,
   allpure_j_extreme_convex_realization N0_val p _ x hx_lo hx_hi⟩

/-- **Master End-to-End Bridge 3 (Unequal-Dimension Werner-Twirl Positivity + `d = 2` Yield +
One-Way LOCC Indicator Monogamy)**:
Unifies Eq. (15) unequal-dimension sector positivity for all `d, e ≥ 2`, the `d = 2, e ≥ 3`
leaf-grouping yield converse, and the finite-probability-space one-way LOCC monogamy bound. -/
theorem master_concrete_unequal_and_monogamy_bridge {d e n N : Nat}
    (hd : 2 ≤ d) (he : 3 ≤ e)
    (p H L R : Fin n → K)
    (hp0 : ∀ k, 0 ≤ p k)
    (hH_group : ∀ k, H k ≤ 1 + L k)
    (hR_lower : ∀ k, N0 K 2 e * (p k * L k) ≤ R k)
    (hp_sum : fsum n p ≤ 1)
    (hR_sum : fsum n R ≤ ofNat K (2 * e))
    (P : Fin N → K) (I : Fin (d - 1) → Fin N → K) (p_locc : K)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : fsum N P = 1)
    (hI_excl : ∀ ω, fsum (d - 1) (fun j => I j ω) ≤ 1)
    (hI_sym : ∀ j, fsum N (fun ω => P ω * I j ω) = p_locc) :
    (let s := unequalSectorValues d e (fParam K d e) (g1Param K d e) (g2Param K d e) 1
     0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2) ∧
    fsum n (fun k => p k * H k) ≤ 1 + 1 / ofNat K (e - 1) ∧
    p_locc ≤ 1 / ofNat K (d - 1) :=
  ⟨unequal_covariant_failure_sector_nonneg hd (by omega),
   d2_e_concrete_leaf_yield_converse he p H L R hp0 hH_group hR_lower hp_sum hR_sum,
   concrete_one_way_locc_indicator_monogamy hd P I p_locc hP_nonneg hP_sum hI_excl hI_sym⟩

end EndToEndBridges

end AntisymTwoCopySep

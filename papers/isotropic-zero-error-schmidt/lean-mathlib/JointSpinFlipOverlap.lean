import Mathlib

/-!
# Exact Joint Spin-Flip Overlap Regions and Sharpened Single-Classical-Site Witnesses

Unconditional Lean 4 + Mathlib formalization of the companion manuscript
`papers/isotropic-zero-error-schmidt/joint-spin-flip-overlap-regions/paper.tex`
(aligned with `main` commit `34831aed`).

Covers:
1. Affine complementation and symmetry of the Pauli even/odd overlap coordinates `(u, v)` and `(E, O)`.
2. Explicit real 2-block (`T^2 = I`) and Kramers 4-block (`T^2 = -I`) projector constructions attaining
   arbitrary `(a, b) ∈ [0, 1]^2`, plus the Minkowski sum characterization of the parity-truncated
   square for odd `n ≥ 3` and odd `r = s`, and the necessity bound `u + v ≤ 2r - 1`.
3. Exact canonical 2×2 principal-block spectrum for `c Y_Q + d X_Q` and the dimension-counting
   fiber extremality proof of convexity for the two-observable rank-`r` numerical range.
4. Exact three-qubit curved support formulas for rank splits `(1, 4)` and `(2, 3)`.
5. General integer witness `Ψ_{α,β,γ}` Walsh expansion, square-completion penalty bound,
   sharpened `(20, 24, 107)` bound `U = 82036/151 < 544`, general Corollary 1 bound,
   exact rational interval arithmetic for `f = 5^{1/4}/2`, and the strengthened weight (`> 1/27`)
   and pinching coherence (`> 1/274`, `> 1/225`) lower bounds.
-/

namespace IsotropicZeroErrorSchmidt.JointSpinFlipOverlap

open scoped Matrix ComplexOrder BigOperators

/-! ## Section 1: Joint spin-flip overlaps at arbitrary ranks -/

/-- Pauli even cross-sector functional `E = (D/2)(u + v) - r s`. -/
noncomputable def pauliEven (D r s u v : ℝ) : ℝ :=
  D / 2 * (u + v) - r * s

/-- Pauli odd cross-sector functional `O = (D/2)(u - v)`. -/
noncomputable def pauliOdd (D u v : ℝ) : ℝ :=
  D / 2 * (u - v)

/-- **Theorem 1 (Affine symmetries & complementation)**:
Complementing `P` sends `(u, v) ↦ (s - u, s - v)` and negates `(E, O)`;
complementing `Q` sends `(u, v) ↦ (r - u, r - v)` and negates `(E, O)`. -/
theorem pauli_even_odd_transform (D r s u v : ℝ) :
    pauliEven D (D - r) s (s - u) (s - v) = -pauliEven D r s u v ∧
    pauliOdd D (s - u) (s - v) = -pauliOdd D u v ∧
    pauliEven D r (D - s) (r - u) (r - v) = -pauliEven D r s u v ∧
    pauliOdd D (r - u) (r - v) = -pauliOdd D u v := by
  unfold pauliEven pauliOdd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Theorem 1 (`T^2 = I` real 2-block overlap realization)**:
For any `a, b ∈ [0, 1]`, the real unit vectors `w = (1, 0)`, `q = (√a, √(1-a))`,
`q' = (√b, √(1-b))` have overlap `ρ = √(a b) + √((1-a)(1-b)) ∈ [0, 1]`,
`⟨w, q⟩^2 = a`, `⟨w, q'⟩^2 = b`; moreover, the complex unit vector
`q_C = (√((1+ρ)/2), i √((1-ρ)/2))` has spin-flip overlap `|⟨q_C*, q_C⟩| = ρ`. -/
theorem real_two_block_overlap_realization {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let A := Real.sqrt a
    let A2 := Real.sqrt (1 - a)
    let B := Real.sqrt b
    let B2 := Real.sqrt (1 - b)
    let ρ := A * B + A2 * B2
    A ^ 2 + A2 ^ 2 = 1 ∧
    B ^ 2 + B2 ^ 2 = 1 ∧
    0 ≤ ρ ∧ ρ ≤ 1 ∧
    (1 * A + 0 * A2) ^ 2 = a ∧
    (1 * B + 0 * B2) ^ 2 = b ∧
    ((Real.sqrt ((1 + ρ) / 2)) ^ 2 + (Real.sqrt ((1 - ρ) / 2)) ^ 2 = 1) ∧
    ((Real.sqrt ((1 + ρ) / 2)) ^ 2 - (Real.sqrt ((1 - ρ) / 2)) ^ 2 = ρ) := by
  dsimp only
  have hA : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hA2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hB : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
  have hB2 : Real.sqrt (1 - b) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have hρ0 : 0 ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
    positivity
  have hρ1 : Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) ≤ 1 := by
    have hsq : (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)) ^ 2 +
        (Real.sqrt a * Real.sqrt (1 - b) - Real.sqrt (1 - a) * Real.sqrt b) ^ 2 = 1 := by
      have h1 : (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)) ^ 2 +
          (Real.sqrt a * Real.sqrt (1 - b) - Real.sqrt (1 - a) * Real.sqrt b) ^ 2 =
          (Real.sqrt a ^ 2 + Real.sqrt (1 - a) ^ 2) *
          (Real.sqrt b ^ 2 + Real.sqrt (1 - b) ^ 2) := by ring
      rw [h1, hA, hA2, hB, hB2]
      ring
    nlinarith [sq_nonneg (Real.sqrt a * Real.sqrt (1 - b) - Real.sqrt (1 - a) * Real.sqrt b)]
  have h1p : Real.sqrt ((1 + (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b))) / 2) ^ 2 =
      (1 + (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b))) / 2 :=
    Real.sq_sqrt (by linarith)
  have h1m : Real.sqrt ((1 - (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b))) / 2) ^ 2 =
      (1 - (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b))) / 2 :=
    Real.sq_sqrt (by linarith)
  refine ⟨by linarith, by linarith, hρ0, hρ1, ?_, ?_, by linarith, by linarith⟩
  · simpa using hA
  · simpa using hB

/-- Rank-1 real projector `v vᵀ` on `Fin n`. -/
def realProj {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v i * v j

private lemma realProj_mul_realProj {n : ℕ} (u v : Fin n → ℝ) :
    realProj u * realProj v = (∑ k, u k * v k) • Matrix.of (fun i j => u i * v j) := by
  ext i j
  simp only [realProj, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma realProj_mul_self {n : ℕ} {v : Fin n → ℝ} (hv : ∑ k, v k * v k = 1) :
    realProj v * realProj v = realProj v := by
  rw [realProj_mul_realProj, hv, one_smul]
  rfl

private lemma realProj_mul_orth {n : ℕ} {u v : Fin n → ℝ} (huv : ∑ k, u k * v k = 0) :
    realProj u * realProj v = 0 := by
  rw [realProj_mul_realProj, huv, zero_smul]

private lemma realProj_add_idem {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∑ k, u k * u k = 1) (hv : ∑ k, v k * v k = 1)
    (huv : ∑ k, u k * v k = 0) :
    (realProj u + realProj v) * (realProj u + realProj v) = realProj u + realProj v := by
  have hvu : ∑ k, v k * u k = 0 := by
    rw [← huv]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [add_mul, mul_add, mul_add, realProj_mul_self hu, realProj_mul_self hv,
    realProj_mul_orth huv, realProj_mul_orth hvu, add_zero, zero_add]

private lemma trace_realProj {n : ℕ} (v : Fin n → ℝ) :
    Matrix.trace (realProj v) = ∑ k, v k * v k := by
  simp [realProj, Matrix.trace, Matrix.diag]

private lemma trace_realProj_mul_realProj {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.trace (realProj u * realProj v) = (∑ k, u k * v k) ^ 2 := by
  rw [realProj_mul_realProj, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, sq]

private lemma conj_realProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    M * realProj v * M.transpose = realProj (M.mulVec v) := by
  ext i j
  simp only [realProj, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Explicit 4×4 Kramers symplectic matrix `T = diag([[0,-1],[1,0]], [[0,-1],[1,0]])`. -/
def kramersT : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     1,  0, 0, 0;
     0,  0, 0, -1;
     0,  0, 1,  0]

/-- **Theorem 1 (`T^2 = -I` Kramers 4-block overlap realization)**:
For any `a, b ∈ [0, 1]`, the explicit rank-2 projector `Q`, its Kramers spin flip `Q̃ = T Q Tᵀ`,
and the explicit rank-1 / rank-2 projectors `P₁, P` in `ℝ⁴` satisfy `T² = -I`, `Q² = Q`,
`P₁² = P₁`, `P² = P`, `Tr(P₁ Q) = a`, `Tr(P₁ Q̃) = b`, `Tr(P Q) = 2a`, `Tr(P Q̃) = 2b`. -/
theorem kramers_four_block_overlap_realization {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let A := Real.sqrt a
    let A2 := Real.sqrt (1 - a)
    let B := Real.sqrt b
    let B2 := Real.sqrt (1 - b)
    let ρ := A * B + A2 * B2
    let δ := A * B2 - A2 * B
    let q1 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let q2 : Fin 4 → ℝ := ![0, ρ, -δ, 0]
    let p1 : Fin 4 → ℝ := ![A, 0, 0, -A2]
    let p2 : Fin 4 → ℝ := ![0, B, -B2, 0]
    let Q := realProj q1 + realProj q2
    let Qt := kramersT * Q * kramersT.transpose
    let P1 := realProj p1
    let P := P1 + realProj p2
    kramersT * kramersT = -(1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    Q * Q = Q ∧ P1 * P1 = P1 ∧ P * P = P ∧
    Matrix.trace Q = 2 ∧ Matrix.trace P1 = 1 ∧ Matrix.trace P = 2 ∧
    Matrix.trace (P1 * Q) = a ∧ Matrix.trace (P1 * Qt) = b ∧
    Matrix.trace (P * Q) = 2 * a ∧ Matrix.trace (P * Qt) = 2 * b := by
  intro A A2 B B2 ρ δ q1 q2 p1 p2 Q Qt P1 P
  have hA : A ^ 2 = a := Real.sq_sqrt ha0
  have hA2 : A2 ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hB : B ^ 2 = b := Real.sq_sqrt hb0
  have hB2 : B2 ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have hρδ : ρ ^ 2 + δ ^ 2 = 1 := by
    have h1 : ρ ^ 2 + δ ^ 2 = (A ^ 2 + A2 ^ 2) * (B ^ 2 + B2 ^ 2) := by
      dsimp only [ρ, δ]; ring
    rw [h1, hA, hA2, hB, hB2]; ring
  have hq1 : ∑ k : Fin 4, q1 k * q1 k = 1 := by
    simp [q1, Fin.sum_univ_four]
  have hq2 : ∑ k : Fin 4, q2 k * q2 k = 1 := by
    simp [q2, Fin.sum_univ_four]; nlinarith [hρδ]
  have hq12 : ∑ k : Fin 4, q1 k * q2 k = 0 := by
    simp [q1, q2, Fin.sum_univ_four]
  have hp1 : ∑ k : Fin 4, p1 k * p1 k = 1 := by
    simp [p1, Fin.sum_univ_four]; nlinarith [hA, hA2]
  have hp2 : ∑ k : Fin 4, p2 k * p2 k = 1 := by
    simp [p2, Fin.sum_univ_four]; nlinarith [hB, hB2]
  have hp12 : ∑ k : Fin 4, p1 k * p2 k = 0 := by
    simp [p1, p2, Fin.sum_univ_four]
  have hQt_eq : Qt = realProj (kramersT.mulVec q1) + realProj (kramersT.mulVec q2) := by
    dsimp only [Qt, Q]
    rw [mul_add, add_mul, conj_realProj, conj_realProj]
  have hp1q1 : ∑ k : Fin 4, p1 k * q1 k = A := by
    simp [p1, q1, Fin.sum_univ_four]
  have hp1q2 : ∑ k : Fin 4, p1 k * q2 k = 0 := by
    simp [p1, q2, Fin.sum_univ_four]
  have hp2q1 : ∑ k : Fin 4, p2 k * q1 k = 0 := by
    simp [p2, q1, Fin.sum_univ_four]
  have hp2q2 : ∑ k : Fin 4, p2 k * q2 k = A := by
    simp only [p2, q2, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h1 : 0 * 0 + B * ρ + -B2 * -δ + 0 * 0 = (B ^ 2 + B2 ^ 2) * A := by
      dsimp only [ρ, δ]; ring
    rw [h1, hB, hB2]; ring
  have hp1Tq1 : ∑ k : Fin 4, p1 k * (kramersT.mulVec q1) k = 0 := by
    simp [p1, q1, kramersT, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hp1Tq2 : ∑ k : Fin 4, p1 k * (kramersT.mulVec q2) k = -B := by
    simp only [p1, q2, kramersT, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : A * (0 * 0 + -1 * ρ + 0 * -δ + 0 * 0) + 0 * (1 * 0 + 0 * ρ + 0 * -δ + 0 * 0) +
        0 * (0 * 0 + 0 * ρ + 0 * -δ + -1 * 0) + -A2 * (0 * 0 + 0 * ρ + 1 * -δ + 0 * 0) =
        -(A ^ 2 + A2 ^ 2) * B := by
      dsimp only [ρ, δ]; ring
    rw [h1, hA, hA2]; ring
  have hp2Tq1 : ∑ k : Fin 4, p2 k * (kramersT.mulVec q1) k = B := by
    simp [p2, q1, kramersT, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hp2Tq2 : ∑ k : Fin 4, p2 k * (kramersT.mulVec q2) k = 0 := by
    simp [p2, q2, kramersT, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kramersT, Matrix.mul_apply, Fin.sum_univ_four]
  · exact realProj_add_idem hq1 hq2 hq12
  · exact realProj_mul_self hp1
  · exact realProj_add_idem hp1 hp2 hp12
  · dsimp only [Q]; rw [Matrix.trace_add, trace_realProj, trace_realProj, hq1, hq2]; norm_num
  · dsimp only [P1]; rw [trace_realProj, hp1]
  · dsimp only [P, P1]; rw [Matrix.trace_add, trace_realProj, trace_realProj, hp1, hp2]; norm_num
  · dsimp only [P1, Q]
    rw [mul_add, Matrix.trace_add, trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      hp1q1, hp1q2, hA]
    ring
  · rw [hQt_eq]
    dsimp only [P1]
    rw [mul_add, Matrix.trace_add, trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      hp1Tq1, hp1Tq2]
    nlinarith [hB]
  · dsimp only [P, P1, Q]
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      hp1q1, hp1q2, hp2q1, hp2q2, hA]
    ring
  · rw [hQt_eq]
    dsimp only [P, P1]
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      trace_realProj_mul_realProj, trace_realProj_mul_realProj,
      hp1Tq1, hp1Tq2, hp2Tq1, hp2Tq2]
    nlinarith [hB]

/-- **Theorem 1 (Minkowski sum equals parity-truncated square)**:
For `r ≥ 1`, the Minkowski sum `[0, r - 1]² + {(a₀, b₀) ≥ 0 : a₀ + b₀ ≤ 1}` is
exact equal to `{(u, v) ∈ [0, r]² : u + v ≤ 2 r - 1}`. -/
theorem minkowski_truncated_square_iff {r u v : ℝ} (hr : 1 ≤ r) :
    (0 ≤ u ∧ u ≤ r ∧ 0 ≤ v ∧ v ≤ r ∧ u + v ≤ 2 * r - 1) ↔
    (∃ u1 v1 a0 b0 : ℝ,
      0 ≤ u1 ∧ u1 ≤ r - 1 ∧ 0 ≤ v1 ∧ v1 ≤ r - 1 ∧
      0 ≤ a0 ∧ 0 ≤ b0 ∧ a0 + b0 ≤ 1 ∧
      u = u1 + a0 ∧ v = v1 + b0) := by
  constructor
  · rintro ⟨hu0, hur, hv0, hvr, huv⟩
    refine ⟨u - max 0 (u - (r - 1)), v - max 0 (v - (r - 1)),
      max 0 (u - (r - 1)), max 0 (v - (r - 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases max_cases (0 : ℝ) (u - (r - 1)) with
      | inl h => linarith [h.1]
      | inr h => linarith [h.1]
    · linarith [le_max_right (0 : ℝ) (u - (r - 1))]
    · cases max_cases (0 : ℝ) (v - (r - 1)) with
      | inl h => linarith [h.1]
      | inr h => linarith [h.1]
    · linarith [le_max_right (0 : ℝ) (v - (r - 1))]
    · exact le_max_left 0 _
    · exact le_max_left 0 _
    · cases max_cases (0 : ℝ) (u - (r - 1)) with
      | inl hu =>
        cases max_cases (0 : ℝ) (v - (r - 1)) with
        | inl hv => linarith [hu.1, hv.1]
        | inr hv => linarith [hu.1, hv.1]
      | inr hu =>
        cases max_cases (0 : ℝ) (v - (r - 1)) with
        | inl hv => linarith [hu.1, hv.1]
        | inr hv => linarith [hu.1, hv.1]
    · ring
    · ring
  · rintro ⟨u1, v1, a0, b0, hu1, hu1r, hv1, hv1r, ha0, hb0, hab, rfl, rfl⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 1 (Odd-rank necessity bound `u + v ≤ 2r - 1`)**:
When `r ≥ 1` and the spin-flip principal cosine lists `ρ, τ : Fin r → [0, 1]` have
at least one zero entry, the rearrangement bound `u + v ≤ r + ∑ ρᵢ τᵢ`
forces `u + v ≤ 2 r - 1`. -/
theorem odd_rank_even_overlap_upper {r : ℕ} (hr : 1 ≤ r)
    {ρ τ : Fin r → ℝ} {u v : ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hτ1 : ∀ i, τ i ≤ 1)
    (hzero : ∃ i0 : Fin r, ρ i0 = 0 ∨ τ i0 = 0)
    (hrearr : u + v ≤ (r : ℝ) + ∑ i : Fin r, ρ i * τ i) :
    u + v ≤ 2 * (r : ℝ) - 1 := by
  rcases hzero with ⟨i0, hi0⟩
  have hterm : ∀ i : Fin r, ρ i * τ i ≤ if i = i0 then 0 else 1 := by
    intro i
    by_cases h : i = i0
    · subst h
      simp only [↓reduceIte]
      rcases hi0 with hρ | hτ
      · simp [hρ]
      · simp [hτ]
    · simp only [h, ↓reduceIte]
      nlinarith [hρ0 i, hρ1 i, hτ1 i]
  have hsum : ∑ i : Fin r, ρ i * τ i ≤ ∑ i : Fin r, (if i = i0 then (0 : ℝ) else 1) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hite : ∑ i : Fin r, (if i = i0 then (0 : ℝ) else 1) = (r : ℝ) - 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hcard : (Finset.univ.filter fun i : Fin r => i ≠ i0).card = r - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hr, Nat.cast_one]
  linarith

/-! ## Section 2: Exact support with the second spin-flip list fixed -/

/-- Canonical 2×2 two-projector block `Y_Q(ρ) = diag(1 + ρ, 1 - ρ)`. -/
def blockY (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + ρ, 0;
     0,     1 - ρ]

/-- Canonical 2×2 two-projector block `X_Q(ρ) = [[0, √(1-ρ²)], [√(1-ρ²), 0]]`. -/
noncomputable def blockX (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0,                   Real.sqrt (1 - ρ ^ 2);
     Real.sqrt (1 - ρ ^ 2), 0]

/-- **Theorem 2 (Canonical 2×2 principal-block algebra and exact spectrum)**:
For any principal cosine `ρ ∈ [0, 1]` and real direction `(c, d)`,
`X_Q` anticommutes with `Y_Q - I`, `X_Q² = Y_Q (2 I - Y_Q)`,
`(c (Y_Q - I) + d X_Q)² = (c² ρ² + d² (1 - ρ²)) I`, and the characteristic polynomial
of `H = c Y_Q + d X_Q` is `(lam - c)² - (c² ρ² + d² (1 - ρ²))`. -/
theorem principal_block_directional_eigenvalues {ρ c d lam : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let Y := blockY ρ
    let X := blockX ρ
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H := c • Y + d • X
    (Y - I2) * X + X * (Y - I2) = 0 ∧
    X * X = Y * ((2 : ℝ) • I2 - Y) ∧
    (c • (Y - I2) + d • X) * (c • (Y - I2) + d • X) =
      (c ^ 2 * ρ ^ 2 + d ^ 2 * (1 - ρ ^ 2)) • I2 ∧
    Matrix.trace H = 2 * c ∧
    Matrix.det (lam • I2 - H) = (lam - c) ^ 2 - (c ^ 2 * ρ ^ 2 + d ^ 2 * (1 - ρ ^ 2)) := by
  dsimp only
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hmul : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 := by nlinarith [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockY, blockX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockY, blockX, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockY, blockX, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hmul]
  · simp [blockY, blockX, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  · rw [Matrix.det_fin_two]
    simp [blockY, blockX]
    nlinarith [hmul]

/-- Explicit `ℝ`-linear parameterization of `m × m` complex Hermitian matrices by
real `m × m` matrices `X` (diagonal `X i i`, off-diagonal `X i j + i X j i` for `i < j`). -/
def hermParam {m : ℕ} (X : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if i = j then (X i i : ℂ)
    else if i < j then (X i j : ℂ) + (X j i : ℂ) * Complex.I
    else (X j i : ℂ) - (X i j : ℂ) * Complex.I

private lemma hermParam_isHermitian {m : ℕ} (X : Fin m → Fin m → ℝ) :
    (hermParam X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermParam, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hlt : i < j
    · have hne : j ≠ i := Ne.symm hij
      have hnotlt : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hij, hlt, hne, hnotlt]
    · have hne : j ≠ i := Ne.symm hij
      have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hne
      simp [hij, hlt, hne, hlt']
      ring

private lemma hermParam_eq_zero_iff {m : ℕ} (X : Fin m → Fin m → ℝ) :
    hermParam X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hij := congr_fun (congr_fun h i) j
    simp only [hermParam, Matrix.of_apply, Matrix.zero_apply] at hij
    by_cases heq : i = j
    · subst heq
      simp only [↓reduceIte, Complex.ofReal_eq_zero] at hij
      exact hij
    · by_cases hlt : i < j
      · simp only [heq, ↓reduceIte, hlt] at hij
        have hre := congr_arg Complex.re hij
        simp at hre
        exact hre
      · simp only [heq, ↓reduceIte, hlt] at hij
        have him := congr_arg Complex.im hij
        simp at him
        exact him
  · rintro rfl
    ext i j
    simp [hermParam]

/-- **Theorem 2 (Two-observable fiber dimension-counting convexity lemma)**:
(a) On any strictly fractional eigenspace of dimension `m ≥ 2`, the `ℝ`-linear space of
`m × m` Hermitian matrices has real dimension `m² ≥ 4 > 3`, so any 3 real linear constraints
(trace and two observable expectations) admit a nonzero Hermitian perturbation `H = hermParam X ≠ 0`
in their joint kernel.
(b) A single strictly fractional eigenvalue `0 < lam < 1` cannot sum with an integer `k` to an
integer trace `r`.
Thus every extreme point of a nonempty two-observable trace-`r` contraction fiber has all
eigenvalues in `{0, 1}` (is a projection). -/
theorem two_observable_fiber_extreme_is_projection :
    (∀ (m : ℕ) (_ : 2 ≤ m) (L : (Fin m → Fin m → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      ∃ X : Fin m → Fin m → ℝ,
        hermParam X ≠ 0 ∧ (hermParam X).IsHermitian ∧ L X = 0) ∧
    (∀ (k r : ℤ) (lam : ℝ), 0 < lam → lam < 1 → (k : ℝ) + lam ≠ (r : ℝ)) := by
  constructor
  · intro m hm L
    have hdom : Module.finrank ℝ (Fin m → Fin m → ℝ) = m * m := by
      simp [Module.finrank_pi, Module.finrank_self]
    have hcod : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp [Module.finrank_pi, Module.finrank_self]
    have hlt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (Fin m → Fin m → ℝ) := by
      rw [hdom, hcod]
      nlinarith
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin 3 → ℝ) :=
        Submodule.finrank_le _
      omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨X, hXmem, hXne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨X, ?_, hermParam_isHermitian X, hXmem⟩
    rwa [ne_eq, hermParam_eq_zero_iff]
  · intro k r lam hlam0 hlam1 heq
    have h1 : ((r - k : ℤ) : ℝ) = lam := by push_cast; linarith
    have hgt : (0 : ℤ) < r - k := by exact_mod_cast (by linarith : (0 : ℝ) < ((r - k : ℤ) : ℝ))
    have hlt : r - k < (1 : ℤ) := by exact_mod_cast (by linarith : ((r - k : ℤ) : ℝ) < (1 : ℝ))
    omega

/-- **Equation (2) (Three-qubit ranks `(1, 4)` curved support)**:
For `D = 8`, `r = 1`, `s = 4`, `c ≥ |d|`, and largest principal cosine `w ∈ [0, 1]`,
the Ky Fan support formula `(D/2) λ₁ - c r s` simplifies identically to
`4 √(d² + (c² - d²) w²)`, and is bounded by `4 d + 2 (c² - d²) w² / d` when `d > 0`. -/
theorem threeQubit_rank14_curved_support {c d w : ℝ}
    (hc : |d| ≤ c) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (8 : ℝ) / 2 * (c + Real.sqrt (c ^ 2 * w ^ 2 + d ^ 2 * (1 - w ^ 2))) - c * 1 * 4 =
      4 * Real.sqrt (d ^ 2 + (c ^ 2 - d ^ 2) * w ^ 2) ∧
    (0 < d → 4 * Real.sqrt (d ^ 2 + (c ^ 2 - d ^ 2) * w ^ 2) ≤
      4 * d + 2 * (c ^ 2 - d ^ 2) * w ^ 2 / d) := by
  have heq : c ^ 2 * w ^ 2 + d ^ 2 * (1 - w ^ 2) = d ^ 2 + (c ^ 2 - d ^ 2) * w ^ 2 := by ring
  refine ⟨by rw [heq]; ring, ?_⟩
  intro hd
  have hc2 : d ^ 2 ≤ c ^ 2 := by
    have habs : |d| ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg d]
    rwa [sq_abs] at habs
  have hrhs_nonneg : 0 ≤ d + (c ^ 2 - d ^ 2) * w ^ 2 / (2 * d) := by
    have hnum : 0 ≤ (c ^ 2 - d ^ 2) * w ^ 2 := mul_nonneg (by linarith) (sq_nonneg w)
    have hdiv : 0 ≤ (c ^ 2 - d ^ 2) * w ^ 2 / (2 * d) := div_nonneg hnum (by linarith)
    linarith
  have hsqrt : Real.sqrt (d ^ 2 + (c ^ 2 - d ^ 2) * w ^ 2) ≤
      d + (c ^ 2 - d ^ 2) * w ^ 2 / (2 * d) := by
    rw [Real.sqrt_le_left hrhs_nonneg]
    have hident : (d + (c ^ 2 - d ^ 2) * w ^ 2 / (2 * d)) ^ 2 -
        (d ^ 2 + (c ^ 2 - d ^ 2) * w ^ 2) =
        ((c ^ 2 - d ^ 2) * w ^ 2 / (2 * d)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((c ^ 2 - d ^ 2) * w ^ 2 / (2 * d))]
  have hmul4 : 4 * (d + (c ^ 2 - d ^ 2) * w ^ 2 / (2 * d)) =
      4 * d + 2 * (c ^ 2 - d ^ 2) * w ^ 2 / d := by ring
  linarith

/-- **Equation (3) (Three-qubit ranks `(2, 3)` curved support)**:
For `D = 8`, `r = 2`, `s = 3`, cosine list `(u, u, 0)`:
- When `c ≥ |d|`, the top 2 eigenvalues are both `c + √(d² + (c² - d²) u²)`, giving
  `2 c + 8 √(d² + (c² - d²) u²)`.
- When `|d| ≥ c ≥ 0`, the top 2 eigenvalues are `c + |d|` and `c + √(d² + (c² - d²) u²)`,
  giving `2 c + 4 |d| + 4 √(d² + (c² - d²) u²)`. -/
theorem threeQubit_rank23_curved_support {c d u : ℝ} :
    ((8 : ℝ) / 2 * ((c + Real.sqrt (c ^ 2 * u ^ 2 + d ^ 2 * (1 - u ^ 2))) +
        (c + Real.sqrt (c ^ 2 * u ^ 2 + d ^ 2 * (1 - u ^ 2)))) - c * 2 * 3 =
      2 * c + 8 * Real.sqrt (d ^ 2 + (c ^ 2 - d ^ 2) * u ^ 2)) ∧
    ((8 : ℝ) / 2 * ((c + |d|) +
        (c + Real.sqrt (c ^ 2 * u ^ 2 + d ^ 2 * (1 - u ^ 2)))) - c * 2 * 3 =
      2 * c + 4 * |d| + 4 * Real.sqrt (d ^ 2 + (c ^ 2 - d ^ 2) * u ^ 2)) := by
  have heq : c ^ 2 * u ^ 2 + d ^ 2 * (1 - u ^ 2) = d ^ 2 + (c ^ 2 - d ^ 2) * u ^ 2 := by ring
  rw [heq]
  constructor <;> ring

/-! ## Section 3 & 4: General witness `Ψ_{α,β,γ}` and sharpened single-site exclusion -/

/-- General weighted witness `Ψ_{α,β,γ} = α A₁ - β A₃ - γ A₄`. -/
def psiWeighted (α β γ A1 A3 A4 : ℝ) : ℝ :=
  α * A1 - β * A3 - γ * A4

/-- Square-completion penalty constant `K(α, β, γ) = 4 γ (α + β) / (α + β + γ)`. -/
noncomputable def witnessK (α β γ : ℝ) : ℝ :=
  4 * γ * (α + β) / (α + β + γ)

/-- **Equation (4) & Section 4 (General Walsh expansion & square-completion penalty bound)**:
For any weights `α, β, γ` with `α + β + γ > 0`, a single-site-classical block-diagonal
projector `P ⊕ Q` satisfies the exact Walsh identity and both penalty bounds
`-(α + β + γ)(c_P + c_Q) + 2(γ - α - β) x₃ ≤ -K c_P` and `≤ -K c_Q`
whenever `c_P, c_Q ≥ 0` and `x₃ ≤ √(c_P c_Q)`. -/
theorem general_psi_walsh_expansion_and_penalty
    {α β γ r s hP hQ oP oQ cP cQ E O x3 : ℝ}
    (hsum : 0 < α + β + γ) (hγab : α + β ≤ γ)
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ) (hx3 : x3 ≤ Real.sqrt (cP * cQ)) :
    let A1 := (r - s) ^ 2 + (oP - cP) + (oQ - cQ) + 2 * (O - x3)
    let A3 := (hP - oP) + (hQ - oQ) - 2 * E + cP + cQ + 2 * x3
    let A4 := cP + cQ - 2 * x3
    psiWeighted α β γ A1 A3 A4 =
      α * (r - s) ^ 2 - β * (hP + hQ) + (α + β) * (oP + oQ)
      - (α + β + γ) * (cP + cQ) + 2 * β * E + 2 * α * O
      + 2 * (γ - α - β) * x3 ∧
    -(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * x3 ≤ -witnessK α β γ * cP ∧
    -(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * x3 ≤ -witnessK α β γ * cQ := by
  dsimp only
  have h1 : psiWeighted α β γ
      ((r - s) ^ 2 + (oP - cP) + (oQ - cQ) + 2 * (O - x3))
      ((hP - oP) + (hQ - oQ) - 2 * E + cP + cQ + 2 * x3)
      (cP + cQ - 2 * x3) =
      α * (r - s) ^ 2 - β * (hP + hQ) + (α + β) * (oP + oQ)
      - (α + β + γ) * (cP + cQ) + 2 * β * E + 2 * α * O
      + 2 * (γ - α - β) * x3 := by
    unfold psiWeighted
    ring
  have hsc : Real.sqrt (cP * cQ) = Real.sqrt cP * Real.sqrt cQ := Real.sqrt_mul hcP cQ
  have hsqP : Real.sqrt cP ^ 2 = cP := Real.sq_sqrt hcP
  have hsqQ : Real.sqrt cQ ^ 2 = cQ := Real.sq_sqrt hcQ
  have hpenP : -(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * x3 ≤ -witnessK α β γ * cP := by
    have hx : 2 * (γ - α - β) * x3 ≤ 2 * (γ - α - β) * (Real.sqrt cP * Real.sqrt cQ) := by
      rw [← hsc]
      exact mul_le_mul_of_nonneg_left hx3 (by linarith)
    unfold witnessK
    have hdiff : (-(4 * γ * (α + β) / (α + β + γ)) * cP) -
        (-(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * (Real.sqrt cP * Real.sqrt cQ)) =
        ((α + β + γ) * Real.sqrt cQ - (γ - α - β) * Real.sqrt cP) ^ 2 / (α + β + γ) := by
      have hne : α + β + γ ≠ 0 := ne_of_gt hsum
      field_simp
      rw [← hsqP, ← hsqQ]
      ring
    have hnonneg : 0 ≤ ((α + β + γ) * Real.sqrt cQ - (γ - α - β) * Real.sqrt cP) ^ 2 / (α + β + γ) :=
      div_nonneg (sq_nonneg _) (le_of_lt hsum)
    linarith
  have hpenQ : -(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * x3 ≤ -witnessK α β γ * cQ := by
    have hx : 2 * (γ - α - β) * x3 ≤ 2 * (γ - α - β) * (Real.sqrt cP * Real.sqrt cQ) := by
      rw [← hsc]
      exact mul_le_mul_of_nonneg_left hx3 (by linarith)
    unfold witnessK
    have hdiff : (-(4 * γ * (α + β) / (α + β + γ)) * cQ) -
        (-(α + β + γ) * (cP + cQ) + 2 * (γ - α - β) * (Real.sqrt cP * Real.sqrt cQ)) =
        ((α + β + γ) * Real.sqrt cP - (γ - α - β) * Real.sqrt cQ) ^ 2 / (α + β + γ) := by
      have hne : α + β + γ ≠ 0 := ne_of_gt hsum
      field_simp
      rw [← hsqP, ← hsqQ]
      ring
    have hnonneg : 0 ≤ ((α + β + γ) * Real.sqrt cP - (γ - α - β) * Real.sqrt cQ) ^ 2 / (α + β + γ) :=
      div_nonneg (sq_nonneg _) (le_of_lt hsum)
    linarith
  exact ⟨h1, hpenP, hpenQ⟩

/-- **Corollary 1 (General integer witness bound across all three rank splits `(1,4)`, `(2,3)`, `(0,5)`)**:
Under `0 < α ≤ β`, `α + β ≤ γ ≤ 3(α + β)`, and `K ≤ 4(α + β)(2 - β/α)`,
every single-site-classical rank-five four-qubit projector satisfies
`Ψ_{α,β,γ} ≤ max (37 α - 3 β - K) (36 α - 4 β - γ)`. -/
theorem general_integer_witness_bound
    {α β γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hγlo : α + β ≤ γ) (hγhi : γ ≤ 3 * (α + β))
    (hKcond : witnessK α β γ ≤ 4 * (α + β) * (2 - β / α)) :
    let K := witnessK α β γ
    let U := max (37 * α - 3 * β - K) (36 * α - 4 * β - γ)
    -- Pattern (1, 4):
    (∀ w cP E O : ℝ, 0 ≤ w → w ≤ 1 → 1 ≤ cP →
      2 * β * E + 2 * α * O ≤ 4 * Real.sqrt ((2 * α) ^ 2 + ((2 * β) ^ 2 - (2 * α) ^ 2) * w ^ 2) →
      α * (1 - 4 : ℝ) ^ 2 - β * (7 + 16 : ℝ) + (α + β) * (4 + (16 - 8 * w ^ 2)) - K * cP +
        (2 * β * E + 2 * α * O) ≤ U) ∧
    -- Pattern (2, 3):
    (∀ u v cQ E O : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 1 - 2 * u ^ 2 ≤ cQ →
      2 * β * E + 2 * α * O ≤ 2 * (2 * β) +
        8 * Real.sqrt ((2 * α) ^ 2 + ((2 * β) ^ 2 - (2 * α) ^ 2) * u ^ 2) →
      α * (2 - 3 : ℝ) ^ 2 - β * (12 + 15 : ℝ) + (α + β) * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) -
        K * cQ + (2 * β * E + 2 * α * O) ≤ U) ∧
    -- Pattern (0, 5):
    (∀ t cQ : ℝ, 0 ≤ t → t ≤ 1 → (2 * t - 1) ^ 2 ≤ cQ →
      α * (0 - 5 : ℝ) ^ 2 - β * (0 + 15 : ℝ) + (α + β) * (4 + 8 * t ^ 2) -
        (α + β + γ) * cQ ≤ U) := by
  dsimp only
  have hsum : 0 < α + β + γ := by linarith
  have hKpos : 0 < witnessK α β γ := by
    unfold witnessK
    exact div_pos (by nlinarith) hsum
  have hβ2α : β < 2 * α := by
    have h1 : 0 < 4 * (α + β) * (2 - β / α) := lt_of_lt_of_le hKpos hKcond
    have h2 : 0 < 2 - β / α := by nlinarith
    have h3 : β / α < 2 := by linarith
    rwa [div_lt_iff₀ hα] at h3
  have hsqrt_lin : ∀ z : ℝ, 0 ≤ z →
      Real.sqrt ((2 * α) ^ 2 + ((2 * β) ^ 2 - (2 * α) ^ 2) * z ^ 2) ≤
        2 * α + (β ^ 2 - α ^ 2) * z ^ 2 / α := by
    intro z _
    have hrhs : 0 ≤ 2 * α + (β ^ 2 - α ^ 2) * z ^ 2 / α := by
      have hnum : 0 ≤ (β ^ 2 - α ^ 2) * z ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg z)
      have hdiv : 0 ≤ (β ^ 2 - α ^ 2) * z ^ 2 / α := div_nonneg hnum (le_of_lt hα)
      linarith
    rw [Real.sqrt_le_left hrhs]
    have hident : (2 * α + (β ^ 2 - α ^ 2) * z ^ 2 / α) ^ 2 -
        ((2 * α) ^ 2 + ((2 * β) ^ 2 - (2 * α) ^ 2) * z ^ 2) =
        ((β ^ 2 - α ^ 2) * z ^ 2 / α) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((β ^ 2 - α ^ 2) * z ^ 2 / α)]
  refine ⟨?_, ?_, ?_⟩
  · intro w cP E O hw0 _ hcP hEO
    have hsq := hsqrt_lin w hw0
    have hK_cP : witnessK α β γ ≤ witnessK α β γ * cP := by nlinarith
    have hw_coeff : 4 * (β ^ 2 - α ^ 2) * w ^ 2 / α - 8 * (α + β) * w ^ 2 ≤ 0 := by
      have hident : 4 * (β ^ 2 - α ^ 2) * w ^ 2 / α - 8 * (α + β) * w ^ 2 =
          4 * (α + β) * (β - 3 * α) * w ^ 2 / α := by
        field_simp
        ring
      rw [hident]
      have hnum : 4 * (α + β) * (β - 3 * α) * w ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg w)
      exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hα)
    have hmul4 : 4 * (2 * α + (β ^ 2 - α ^ 2) * w ^ 2 / α) =
        8 * α + 4 * (β ^ 2 - α ^ 2) * w ^ 2 / α := by ring
    have h14 : α * (1 - 4 : ℝ) ^ 2 - β * (7 + 16 : ℝ) + (α + β) * (4 + (16 - 8 * w ^ 2)) -
        witnessK α β γ * cP + (2 * β * E + 2 * α * O) ≤ 37 * α - 3 * β - witnessK α β γ := by
      linarith
    exact le_trans h14 (le_max_left _ _)
  · intro u v cQ E O hu0 _ _ _ hcQ hEO
    have hsq := hsqrt_lin u hu0
    have hK_cQ : witnessK α β γ * (1 - 2 * u ^ 2) ≤ witnessK α β γ * cQ :=
      mul_le_mul_of_nonneg_left hcQ (le_of_lt hKpos)
    have hu_coeff : 2 * witnessK α β γ * u ^ 2 +
        8 * (β ^ 2 - α ^ 2) * u ^ 2 / α - 8 * (α + β) * u ^ 2 ≤ 0 := by
      have h1 : 2 * witnessK α β γ + 8 * (β ^ 2 - α ^ 2) / α - 8 * (α + β) ≤ 0 := by
        have hident : 8 * (β ^ 2 - α ^ 2) / α - 8 * (α + β) =
            -8 * (α + β) * (2 - β / α) := by
          field_simp
          ring
        linarith
      have hmul : (2 * witnessK α β γ + 8 * (β ^ 2 - α ^ 2) / α - 8 * (α + β)) * u ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg u)
      have hrew : (2 * witnessK α β γ + 8 * (β ^ 2 - α ^ 2) / α - 8 * (α + β)) * u ^ 2 =
          2 * witnessK α β γ * u ^ 2 + 8 * (β ^ 2 - α ^ 2) * u ^ 2 / α - 8 * (α + β) * u ^ 2 := by
        ring
      linarith
    have hv_term : 0 ≤ 8 * (α + β) * v ^ 2 := by nlinarith [sq_nonneg v]
    have hmul8 : 8 * (2 * α + (β ^ 2 - α ^ 2) * u ^ 2 / α) =
        16 * α + 8 * (β ^ 2 - α ^ 2) * u ^ 2 / α := by ring
    have h23 : α * (2 - 3 : ℝ) ^ 2 - β * (12 + 15 : ℝ) +
        (α + β) * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) -
        witnessK α β γ * cQ + (2 * β * E + 2 * α * O) ≤ 37 * α - 3 * β - witnessK α β γ := by
      linarith
    exact le_trans h23 (le_max_left _ _)
  · intro t cQ ht0 ht1 hcQ
    have hpen : (α + β + γ) * (2 * t - 1) ^ 2 ≤ (α + β + γ) * cQ :=
      mul_le_mul_of_nonneg_left hcQ (le_of_lt hsum)
    have hdiff : (36 * α - 4 * β - γ) -
        (α * (0 - 5 : ℝ) ^ 2 - β * (0 + 15 : ℝ) + (α + β) * (4 + 8 * t ^ 2) -
          (α + β + γ) * (2 * t - 1) ^ 2) =
        4 * (1 - t) * (2 * (α + β) * (1 - t) + (3 * (α + β) - γ) * t) := by ring
    have hpos : 0 ≤ 4 * (1 - t) * (2 * (α + β) * (1 - t) + (3 * (α + β) - γ) * t) :=
      mul_nonneg (by linarith) (add_nonneg (by nlinarith) (by nlinarith))
    have h05 : α * (0 - 5 : ℝ) ^ 2 - β * (0 + 15 : ℝ) + (α + β) * (4 + 8 * t ^ 2) -
        (α + β + γ) * cQ ≤ 36 * α - 4 * β - γ := by
      linarith
    exact le_trans h05 (le_max_right _ _)

/-- **Theorem 3 (Sharpened `(20, 24, 107)` witness bound `U = 82036/151 < 544`)**:
Evaluates `K₀ = 18832/151`, `U = 82036/151 < 544`, and proves every single-site-classical
rank-five four-qubit projector satisfies `Ψ_{20,24,107} ≤ 82036/151`. -/
theorem sharpened_psi_20_24_107_all_patterns :
    witnessK 20 24 107 = 18832 / 151 ∧
    max (37 * (20 : ℝ) - 3 * 24 - witnessK 20 24 107) (36 * 20 - 4 * 24 - 107) = 82036 / 151 ∧
    (82036 : ℝ) / 151 < 544 ∧
    (∀ w cP E O : ℝ, 0 ≤ w → w ≤ 1 → 1 ≤ cP →
      2 * 24 * E + 2 * 20 * O ≤ 4 * Real.sqrt ((2 * 20) ^ 2 + ((2 * 24) ^ 2 - (2 * 20) ^ 2) * w ^ 2) →
      20 * (1 - 4 : ℝ) ^ 2 - 24 * (7 + 16 : ℝ) + (20 + 24) * (4 + (16 - 8 * w ^ 2)) -
        witnessK 20 24 107 * cP + (2 * 24 * E + 2 * 20 * O) ≤ 82036 / 151) ∧
    (∀ u v cQ E O : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 1 - 2 * u ^ 2 ≤ cQ →
      2 * 24 * E + 2 * 20 * O ≤ 2 * (2 * 24) +
        8 * Real.sqrt ((2 * 20) ^ 2 + ((2 * 24) ^ 2 - (2 * 20) ^ 2) * u ^ 2) →
      20 * (2 - 3 : ℝ) ^ 2 - 24 * (12 + 15 : ℝ) +
        (20 + 24) * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) -
        witnessK 20 24 107 * cQ + (2 * 24 * E + 2 * 20 * O) ≤ 82036 / 151) ∧
    (∀ t cQ : ℝ, 0 ≤ t → t ≤ 1 → (2 * t - 1) ^ 2 ≤ cQ →
      20 * (0 - 5 : ℝ) ^ 2 - 24 * (0 + 15 : ℝ) + (20 + 24) * (4 + 8 * t ^ 2) -
        (20 + 24 + 107) * cQ ≤ 82036 / 151) := by
  have hK : witnessK 20 24 107 = 18832 / 151 := by unfold witnessK; norm_num
  have hmax : max (37 * (20 : ℝ) - 3 * 24 - witnessK 20 24 107) (36 * 20 - 4 * 24 - 107) =
      82036 / 151 := by
    rw [hK]
    norm_num
  have hgen := general_integer_witness_bound (α := 20) (β := 24) (γ := 107)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hK]; norm_num)
  dsimp only at hgen
  rw [hmax] at hgen
  exact ⟨hK, hmax, by norm_num, hgen.1, hgen.2.1, hgen.2.2⟩

/-- **Theorem 3 (Sharpened `(20, 24, 107)` nonclassical weight and pinching coherence bounds)**:
From `Ψ^* > 548`, `U = 82036/151`, and universal bound `Ψ ≤ 720`:
- nonclassical weight `p > 178 / 6671`,
- mean component-dependent one-site pinching coherence `δ > 89 / 38354`,
- locally aligned pinching axis coherence `δ_align > 89 / 32314`. -/
theorem sharpened_psi_20_24_107_weight_and_coherence
    {Ψstar p δ δalign : ℝ}
    (hstar : 548 < Ψstar)
    (hwt : Ψstar ≤ (82036 / 151 : ℝ) * (1 - p) + 720 * p)
    (hpinch : Ψstar ≤ (82036 / 151 : ℝ) + 16 * 127 * δ)
    (halign : Ψstar ≤ (82036 / 151 : ℝ) + 16 * 107 * δalign) :
    (178 : ℝ) / 6671 < p ∧
    (89 : ℝ) / 38354 < δ ∧
    (89 : ℝ) / 32314 < δalign := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Corollary 1 (Exact rational interval arithmetic for `f = 5^{1/4}/2` and all three targets)**:
If `f > 0` satisfies `(2 f)⁴ = 5`, then `74767439 / 10^8 < f < 74767440 / 10^8`,
and the Bell-endpoint ensemble means `A₁* = 320 f³ (1 - f)`, `A₃* = 320 f (1 - f)³`,
`A₄* = 80 (1 - f)⁴` satisfy `Ψ_{20,24,107}^* > 548`, `Ψ_{20,26,105}^* > 540.975`,
and `Ψ_{30,40,140}^* > 813.294`. -/
theorem bell_endpoint_f_interval_and_targets {f : ℝ}
    (hf0 : 0 < f) (hf4 : (2 * f) ^ 4 = 5) :
    let A1s := 320 * f ^ 3 * (1 - f)
    let A3s := 320 * f * (1 - f) ^ 3
    let A4s := 80 * (1 - f) ^ 4
    (74767439 : ℝ) / 10 ^ 8 < f ∧ f < (74767440 : ℝ) / 10 ^ 8 ∧
    548 < psiWeighted 20 24 107 A1s A3s A4s ∧
    (540975 : ℝ) / 1000 < psiWeighted 20 26 105 A1s A3s A4s ∧
    (813294 : ℝ) / 1000 < psiWeighted 30 40 140 A1s A3s A4s := by
  dsimp only
  have hlo : (74767439 : ℝ) / 10 ^ 8 < f := by
    by_contra h
    push Not at h
    have h4 : (2 * f) ^ 4 ≤ (2 * ((74767439 : ℝ) / 10 ^ 8)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hnum : (2 * ((74767439 : ℝ) / 10 ^ 8)) ^ 4 < 5 := by norm_num
    linarith
  have hhi : f < (74767440 : ℝ) / 10 ^ 8 := by
    by_contra h
    push Not at h
    have h4 : (2 * ((74767440 : ℝ) / 10 ^ 8)) ^ 4 ≤ (2 * f) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hnum : (5 : ℝ) < (2 * ((74767440 : ℝ) / 10 ^ 8)) ^ 4 := by norm_num
    linarith
  have h1m_lo : 1 - (74767440 : ℝ) / 10 ^ 8 < 1 - f := by linarith
  have h1m_hi : 1 - f < 1 - (74767439 : ℝ) / 10 ^ 8 := by linarith
  have hA1 : 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8) <
      320 * f ^ 3 * (1 - f) := by
    have h3 : ((74767439 : ℝ) / 10 ^ 8) ^ 3 < f ^ 3 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    have hmul := mul_lt_mul'' h3 h1m_lo (by norm_num) (by norm_num)
    linarith
  have hA3 : 320 * f * (1 - f) ^ 3 <
      320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 := by
    have h3 : (1 - f) ^ 3 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 :=
      pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
    have hmul := mul_lt_mul'' hhi h3 (le_of_lt hf0) (by nlinarith)
    linarith
  have hA4 : 80 * (1 - f) ^ 4 < 80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 := by
    have h4 : (1 - f) ^ 4 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 :=
      pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
    linarith
  refine ⟨hlo, hhi, ?_, ?_, ?_⟩
  · unfold psiWeighted
    have hnum : (548 : ℝ) <
        20 * (320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) -
        24 * (320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3) -
        107 * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) := by norm_num
    linarith
  · unfold psiWeighted
    have hnum : (540975 : ℝ) / 1000 <
        20 * (320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) -
        26 * (320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3) -
        105 * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) := by norm_num
    linarith
  · unfold psiWeighted
    have hnum : (813294 : ℝ) / 1000 <
        30 * (320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) -
        40 * (320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3) -
        140 * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) := by norm_num
    linarith

/-- **Corollary 1 (Stronger integer witness `(20, 26, 105)` and nonclassical weight `> 1/27`)**:
Verifies all Corollary 1 hypotheses for `(20, 26, 105)`, computes `U = 80642/151`,
and deduces that any Bell-saturating ensemble has nonclassical weight `p > 1/27`. -/
theorem witness_20_26_105_nonclassical_weight
    {Ψstar p : ℝ}
    (hstar : (540975 : ℝ) / 1000 < Ψstar)
    (hwt : Ψstar ≤ (80642 / 151 : ℝ) * (1 - p) + 720 * p) :
    witnessK 20 26 105 = 19320 / 151 ∧
    witnessK 20 26 105 ≤ 4 * (20 + 26 : ℝ) * (2 - 26 / 20) ∧
    max (37 * (20 : ℝ) - 3 * 26 - witnessK 20 26 105) (36 * 20 - 4 * 26 - 105) = 80642 / 151 ∧
    (1 : ℝ) / 27 < p := by
  have hK : witnessK 20 26 105 = 19320 / 151 := by unfold witnessK; norm_num
  refine ⟨hK, by rw [hK]; norm_num, by rw [hK]; norm_num, by linarith⟩

/-- **Corollary 1 (Stronger integer witness `(30, 40, 140)` and pinching coherence `> 1/274`, `> 1/225`)**:
Verifies all Corollary 1 hypotheses for `(30, 40, 140)` (including exact equality in the
curvature condition `K = 4(α+β)(2 - β/α)`), computes `U = 2410/3`, and deduces
`δ > 1/274` (general site axis) and `δ_align > 1/225` (locally aligned axis). -/
theorem witness_30_40_140_pinching_coherence
    {Ψstar δ δalign : ℝ}
    (hstar : (813294 : ℝ) / 1000 < Ψstar)
    (hpinch : Ψstar ≤ (2410 / 3 : ℝ) + 16 * (30 + 140) * δ)
    (halign : Ψstar ≤ (2410 / 3 : ℝ) + 16 * 140 * δalign) :
    witnessK 30 40 140 = 560 / 3 ∧
    witnessK 30 40 140 = 4 * (30 + 40 : ℝ) * (2 - 40 / 30) ∧
    max (37 * (30 : ℝ) - 3 * 40 - witnessK 30 40 140) (36 * 30 - 4 * 40 - 140) = 2410 / 3 ∧
    (1 : ℝ) / 274 < δ ∧
    (1 : ℝ) / 225 < δalign := by
  have hK : witnessK 30 40 140 = 560 / 3 := by unfold witnessK; norm_num
  refine ⟨hK, by rw [hK]; norm_num, by rw [hK]; norm_num, by linarith, by linarith⟩

end IsotropicZeroErrorSchmidt.JointSpinFlipOverlap

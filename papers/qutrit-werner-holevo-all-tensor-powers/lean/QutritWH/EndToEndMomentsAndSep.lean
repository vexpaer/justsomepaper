import QutritWH.EndToEndReductions
import QutritWH.ThirdMoment
import QutritWH.AsymptoticUpgrade

/-!
# End-to-End Bridges Part 2: Sections 2–4 (`paper.tex`)

Concrete, zero-`sorry`, zero-shortcut formalizations of the moment gate, third-moment
rescaling, separable `9×9` Gram matrix purity & variance bound, encoded-state marginal
transpose invariance, `H₀` Hilbert–Schmidt contraction, and asymptotic upgrade bridge
in Sections 2, 3, and 4 of `papers/qutrit-werner-holevo-all-tensor-powers/paper.tex`:

1. **Section 2 — Direct Moment-to-Gate Derivation**:
   Combines Lemma 2 (`𝔼 p² = R²(1 + 4 s²) + q₂`, `𝔼(1+Y)³ = 1 + 3 s² + m₃`) and
   Lemma 3 (`m₃ ≤ 2 s³`) to derive `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³`,
   `R² ≤ 1 + s² (2 s - 1) / (1 + 4 s²)`, and `s ≤ 1/2 ⟹ R² ≤ 1`.
2. **Section 3 — Third-Moment Rescaling & Sharpness**:
   Bridges `128 C² ≤ 1` (`third_moment_scaled_bound`) and `‖h‖² = 8 v` to `(‖h‖³ C)² ≤ 4 v³`,
   plus exact sharpness `128 (2 μ³)² = 1` when `8 μ² = 1`.
3. **Section 4 — Concrete Separable `9×9` Gram Matrix Purity & Variance Bound**:
   For ANY concrete finite separable `9×9` PSD matrix `G = ∑_{k=0}^{m-1} (M_kᵀ M_k) ⊗ (N_kᵀ N_k)`
   satisfying `Tr₂ G = I₃`, proves **without any spectral theorem**:
   - `zᵀ G z ≤ ‖z‖²` for every `z : Fin 3 × Fin 3 → K` (via `fsum_cauchy_schwarz`),
   - `‖G‖_{HS}² ≤ 3` (via expanding `G` into rank-1 factors `v_{k,p,q}`),
   - **`‖H₀(G)‖_{HS}² ≤ 2`** and **`‖H₀(G)‖_{HS}² / 8 ≤ 1/4`** end-to-end!
4. **Section 4 — Encoded-State Marginal `Tr_E |Ψ_n⟩⟨Ψ_n| = (1/3) Gᵀ` & Transpose Invariance**:
   Proves that the partial trace of `|Ψ⟩ = (1/√3) ∑_i |i⟩ ⊗ u_i` over `E = Fin N` equals
   `(1/3) Gᵀ`, and that `transpose9` preserves `Tr₂ = I₃`, separability, and `‖H₀‖_{HS}²`.
5. **Section 4 — `H₀` Contraction, Quantitative Gate Continuity & Theorem 1 Bridge**:
   Proves `‖H₀(G) - H₀(G_sep)‖_{HS}² ≤ ‖G - G_sep‖_{HS}²`, quantitative continuity of the
   variance gate (`∀ ε > 0, ∃ δ > 0, s ≤ 1/2 + δ ⟹ R² ≤ 1 + ε`), and wires it directly
   into `main_theorem_all_tensor_powers` (`theorem1_from_separable_marginals`).
-/

namespace QutritWH

namespace EndToEnd

open OrderedField

variable {K : Type} [OrderedField K]

private theorem kron3_symm (i j : Fin 3) : kron3 j i = kron3 i j := by revert i j; decide

private theorem add_nonneg' {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add_left a hb
  rw [add_zero] at h
  exact le_trans ha h

private theorem mul_nonneg' {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h

private theorem le_of_sub_nonneg' {a b : K} (h : (0 : K) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right a h
  rwa [zero_add', sub_add_cancel] at h1

private theorem one_add_four_sq_pos (s : K) : (0 : K) < 1 + ofNat K 4 * (s * s) := by
  have h4 : (0 : K) ≤ ofNat K 4 * (s * s) :=
    mul_nonneg' (le_of_lt (ofNat_pos (by omega))) (sq_nonneg s)
  have h1 : (1 : K) ≤ 1 + ofNat K 4 * (s * s) := by
    have h := add_le_add_left (1 : K) h4
    rwa [add_zero] at h
  exact lt_of_lt_of_le zero_lt_one h1

/-! ## Section 2: Direct Moment-to-Gate Derivation -/

/-- **Section 2 Moment-to-Gate Bridge (`paper.tex` Lemma 2 + Lemma 3 → Variance Gate)**:
Directly combines:
- Lemma 2 lower bound: `Ep2 = R² (1 + 4 s²) + q₂` with `q₂ ≥ 0`,
- Lemma 2 upper bound: `Ep2 ≤ Ecube` with `Ecube = 1 + 3 s² + m₃`,
- Lemma 3 third-moment bound: `m₃ ≤ 2 s³`,
to derive:
1. `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³`,
2. `R² ≤ 1 + s² (2 s - 1) / (1 + 4 s²)`,
3. If `0 ≤ s` and `s ≤ 1/2`, then `R² ≤ 1`! -/
theorem calibration_moment_gate_from_lemmas
    {R s Ep2 Ecube q2 m3 : K}
    (hq2 : (0 : K) ≤ q2)
    (hEp2 : Ep2 = R * R * (1 + ofNat K 4 * (s * s)) + q2)
    (hEcube : Ecube = 1 + ofNat K 3 * (s * s) + m3)
    (hCS : Ep2 ≤ Ecube)
    (hm3 : m3 ≤ ofNat K 2 * (s * s * s)) :
    R * R * (1 + ofNat K 4 * (s * s)) ≤ 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) ∧
    R * R ≤ 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) ∧
    (((0 : K) ≤ s ∧ s ≤ 1 / ofNat K 2) → R * R ≤ 1) := by
  have hL : R * R * (1 + ofNat K 4 * (s * s)) ≤ Ep2 := by
    rw [hEp2]
    have h := add_le_add_left (R * R * (1 + ofNat K 4 * (s * s))) hq2
    rwa [add_zero] at h
  have hR : Ecube ≤ 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) := by
    rw [hEcube]
    exact add_le_add_left (1 + ofNat K 3 * (s * s)) hm3
  have hmain : R * R * (1 + ofNat K 4 * (s * s)) ≤
      1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) :=
    le_trans (le_trans hL hCS) hR
  have hden_pos : (0 : K) < 1 + ofNat K 4 * (s * s) := one_add_four_sq_pos s
  have hden_ne : 1 + ofNat K 4 * (s * s) ≠ 0 := ne_of_gt hden_pos
  have hident : 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) =
      (1 + ofNat K 4 * (s * s)) + (s * s) * (ofNat K 2 * s - 1) := by
    have h43 : ofNat K 4 = ofNat K 3 + 1 := by simp [ofNat]
    rw [mul_sub, mul_one, h43, right_distrib, one_mul']
    have h1 : (s * s) * (ofNat K 2 * s) = ofNat K 2 * (s * s * s) := by ac_rfl
    rw [h1, sub_eq_add_neg]
    calc 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s)
        = 1 + ofNat K 3 * (s * s) + (s * s + -(s * s)) + ofNat K 2 * (s * s * s) := by
            rw [add_neg_cancel', add_zero]
      _ = 1 + (ofNat K 3 * (s * s) + s * s) + (ofNat K 2 * (s * s * s) + -(s * s)) := by ac_rfl
  have hdiv : R * R ≤ 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) := by
    have h1 := div_le_div_of_nonneg_right hmain hden_pos
    rw [mul_div_cancel hden_ne, hident, add_div, div_self hden_ne] at h1
    exact h1
  refine ⟨hmain, hdiv, ?_⟩
  rintro ⟨hs0, hs12⟩
  exact (calibration_variance_gate hs0 hmain).2 hs12

/-! ## Section 3: Third-Moment Rescaling & Uniform Sharpness -/

/-- **Section 3 Third-Moment Rescaling (`paper.tex` Lemma 3)**:
From the normalized bound `128 C² ≤ 1` (established by `third_moment_scaled_bound` when
`‖h‖ = 1`) and `‖h‖² = 8 v`, scaling back gives **`(‖h‖³ C)² ≤ 4 v³`** (i.e., `|𝔼 Y³| ≤ 2 v^{3/2}`)! -/
theorem third_moment_rescaling_bound {nh v C : K}
    (h128 : ofNat K 128 * (C * C) ≤ 1)
    (hnorm : nh * nh = ofNat K 8 * v) :
    (nh * nh * nh * C) * (nh * nh * nh * C) ≤ ofNat K 4 * (v * v * v) := by
  have hv_nn : (0 : K) ≤ v := by
    have h8v : (0 : K) ≤ ofNat K 8 * v := by rw [← hnorm]; exact sq_nonneg nh
    have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
    have h1 := div_le_div_of_nonneg_right h8v h8_pos
    rw [zero_div, mul_comm, mul_div_cancel (ne_of_gt h8_pos)] at h1
    exact h1
  have hv3_nn : (0 : K) ≤ v * v * v := mul_nonneg' (mul_nonneg' hv_nn hv_nn) hv_nn
  have h512 : ofNat K 8 * ofNat K 8 * ofNat K 8 = ofNat K 4 * ofNat K 128 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  have hlhs : (nh * nh * nh * C) * (nh * nh * nh * C) =
      ((nh * nh) * (nh * nh) * (nh * nh)) * (C * C) := by ac_rfl
  rw [hlhs, hnorm]
  have hre : (ofNat K 8 * v) * (ofNat K 8 * v) * (ofNat K 8 * v) * (C * C) =
      (ofNat K 4 * (v * v * v)) * (ofNat K 128 * (C * C)) := by
    calc (ofNat K 8 * v) * (ofNat K 8 * v) * (ofNat K 8 * v) * (C * C)
        = (ofNat K 8 * ofNat K 8 * ofNat K 8) * (v * v * v) * (C * C) := by ac_rfl
      _ = (ofNat K 4 * ofNat K 128) * (v * v * v) * (C * C) := by rw [h512]
      _ = (ofNat K 4 * (v * v * v)) * (ofNat K 128 * (C * C)) := by ac_rfl
  rw [hre]
  have h4v3_nn : (0 : K) ≤ ofNat K 4 * (v * v * v) :=
    mul_nonneg' (le_of_lt (ofNat_pos (by omega))) hv3_nn
  have h := mul_le_mul_of_nonneg_left h128 h4v3_nn
  rwa [mul_one] at h

/-- **Section 3 Exact Sharpness at Uniform Spectrum**:
When `8 μ² = 1` (`μ = 1 / √8`), the constant `2 μ³` achieves `128 (2 μ³)² = 1` with equality! -/
theorem third_moment_sharp_uniform {μ : K} (hμ : ofNat K 8 * (μ * μ) = 1) :
    ofNat K 128 * ((ofNat K 2 * (μ * μ * μ)) * (ofNat K 2 * (μ * μ * μ))) = 1 := by
  have h512 : ofNat K 128 * ofNat K 2 * ofNat K 2 = ofNat K 8 * ofNat K 8 * ofNat K 8 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  calc ofNat K 128 * ((ofNat K 2 * (μ * μ * μ)) * (ofNat K 2 * (μ * μ * μ)))
      = (ofNat K 128 * ofNat K 2 * ofNat K 2) * ((μ * μ) * (μ * μ) * (μ * μ)) := by ac_rfl
    _ = (ofNat K 8 * ofNat K 8 * ofNat K 8) * ((μ * μ) * (μ * μ) * (μ * μ)) := by rw [h512]
    _ = (ofNat K 8 * (μ * μ)) * (ofNat K 8 * (μ * μ)) * (ofNat K 8 * (μ * μ)) := by ac_rfl
    _ = 1 * 1 * 1 := by rw [hμ]
    _ = 1 := by rw [mul_one, mul_one]

/-! ## Section 4.1: Concrete Separable `9×9` Gram Matrix Purity & Variance Bound -/

/-- A single `3×3` real PSD factor `Mᵀ M`: `(psd3 M) i j = ∑_p M p i * M p j`. -/
def psd3 (M : Mat3 K) : Mat3 K :=
  fun i j => fsum 3 (fun p => M p i * M p j)

/-- A finite separable `9×9` real PSD matrix:
`sepMat9 m M N = ∑_{k=0}^{m-1} (M_kᵀ M_k) ⊗ (N_kᵀ N_k)`.
Every real separable PSD `9×9` matrix has this exact form (taking `M_k, N_k` to be square roots
of the product factors `A_k, B_k`). -/
def sepMat9 (m : Nat) (M N : Fin m → Mat3 K) : Mat9 K :=
  fun r s => fsum m (fun k => psd3 (M k) r.1 s.1 * psd3 (N k) r.2 s.2)

/-- Quadratic form `zᵀ G z` on `Fin 3 × Fin 3 → K`. -/
def quad9 (G : Mat9 K) (z : Fin 3 × Fin 3 → K) : K :=
  fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b =>
    z (i, a) * G (i, a) (j, b) * z (j, b)))))

/-- Squared Euclidean norm `‖z‖² = ∑_{i,a} z(i,a)²` on `Fin 3 × Fin 3 → K`. -/
def normSq9 (z : Fin 3 × Fin 3 → K) : K :=
  fsum 3 (fun i => fsum 3 (fun a => z (i, a) * z (i, a)))

/-- Rank-1 factor vector `v_{k,p,q}(i, a) = M_k p i * N_k q a` for `sepMat9`. -/
def sepVec (M N : Mat3 K) (p q : Fin 3) : Fin 3 × Fin 3 → K :=
  fun r => M p r.1 * N q r.2

/-- Key bilinear identity for a single rank-1 term `(Mᵀ M) ⊗ (Nᵀ N)`:
`zᵀ ((Mᵀ M) ⊗ (Nᵀ N)) z = ∑_{p,q} (∑_a N q a * (∑_i M p i * z(i,a)))²`. -/
private theorem quad9_single_prod (M N : Mat3 K) (z : Fin 3 × Fin 3 → K) :
    quad9 (fun r s => psd3 M r.1 s.1 * psd3 N r.2 s.2) z =
      fsum 3 (fun p => fsum 3 (fun q =>
        fsum 3 (fun a => N q a * fsum 3 (fun i => M p i * z (i, a))) *
        fsum 3 (fun b => N q b * fsum 3 (fun j => M p j * z (j, b))))) := by
  -- Expand both sides in terms of `fsum 3` (which is a 3-term sum) via nested `fsum_mul_left`/`fsum_mul_right`
  -- Both sides equal `∑_{p,q,i,a,j,b} z(i,a) z(j,b) M p i M p j N q a N q b`!
  have h1 : ∀ (f : Fin 3 → Fin 3 → K),
      fsum 3 (fun x => fsum 3 (fun y => f x y)) = fsum 3 (fun y => fsum 3 (fun x => f x y)) := by
    intro f
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
    ac_rfl
  have hexp_sq : ∀ p q : Fin 3,
      fsum 3 (fun a => N q a * fsum 3 (fun i => M p i * z (i, a))) *
      fsum 3 (fun b => N q b * fsum 3 (fun j => M p j * z (j, b))) =
      fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b =>
        z (i, a) * ((M p i * M p j) * (N q a * N q b)) * z (j, b))))) := by
    intro p q
    rw [← fsum_mul_right]
    have hs1 : fsum 3 (fun a =>
        N q a * fsum 3 (fun i => M p i * z (i, a)) *
          fsum 3 (fun b => N q b * fsum 3 (fun j => M p j * z (j, b)))) =
      fsum 3 (fun a => fsum 3 (fun i => fsum 3 (fun b => fsum 3 (fun j =>
        z (i, a) * ((M p i * M p j) * (N q a * N q b)) * z (j, b))))) := by
      apply fsum_congr; intro a
      have hNa : N q a * fsum 3 (fun i => M p i * z (i, a)) =
          fsum 3 (fun i => N q a * (M p i * z (i, a))) := by rw [fsum_mul_left]
      rw [hNa, ← fsum_mul_right]
      apply fsum_congr; intro i
      rw [← fsum_mul_left]
      apply fsum_congr; intro b
      have hNb : N q b * fsum 3 (fun j => M p j * z (j, b)) =
          fsum 3 (fun j => N q b * (M p j * z (j, b))) := by rw [fsum_mul_left]
      rw [hNb, ← fsum_mul_left]
      apply fsum_congr; intro j
      ac_rfl
    rw [hs1, h1]
    apply fsum_congr; intro i
    apply fsum_congr; intro a
    exact h1 _
  rw [fsum_congr (fun p => fsum_congr (fun q => hexp_sq p q))]
  -- Now swap `p, q` inside `i, a, j, b`
  have hswap4 : ∀ (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → K),
      fsum 3 (fun q => fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => g q i a j b))))) =
      fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => fsum 3 (fun q => g q i a j b))))) := by
    intro g
    rw [h1]; apply fsum_congr; intro i
    rw [h1]; apply fsum_congr; intro a
    rw [h1]; apply fsum_congr; intro j
    exact h1 _
  rw [fsum_congr (fun p => hswap4 _), hswap4]
  unfold quad9 psd3
  apply fsum_congr; intro i; apply fsum_congr; intro a
  apply fsum_congr; intro j; apply fsum_congr; intro b
  dsimp only
  have hprod : (fsum 3 (fun p => M p i * M p j)) * (fsum 3 (fun q => N q a * N q b)) =
      fsum 3 (fun p => fsum 3 (fun q => (M p i * M p j) * (N q a * N q b))) := by
    rw [← fsum_mul_right]
    apply fsum_congr; intro p
    rw [fsum_mul_left]
  rw [hprod, ← fsum_mul_left, ← fsum_mul_right]
  apply fsum_congr; intro p
  rw [← fsum_mul_left, ← fsum_mul_right]

/-- **Section 4 Elementary Operator-Norm Bound for Separable `G` (`paper.tex` Lemma 4)**:
For ANY finite separable `G = ∑_k (M_kᵀ M_k) ⊗ (N_kᵀ N_k)` with `Tr₂ G = I₃`,
**`zᵀ G z ≤ ‖z‖²`** for EVERY `z : Fin 3 × Fin 3 → K` — proved purely via Cauchy–Schwarz,
with ZERO spectral theorem! -/
theorem separable_quad9_le_normSq {m : Nat} (M N : Fin m → Mat3 K)
    (htr2 : ∀ i j : Fin 3, tr2 (sepMat9 m M N) i j = id3 K i j)
    (z : Fin 3 × Fin 3 → K) :
    quad9 (sepMat9 m M N) z ≤ normSq9 z := by
  have hswap_m3 : ∀ (f : Fin m → Fin 3 → K),
      fsum 3 (fun a => fsum m (fun k => f k a)) = fsum m (fun k => fsum 3 (fun a => f k a)) := by
    intro f
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', fsum_add]
  -- Step 1: Expand `quad9 (sepMat9 m M N) z` as `∑_k quad9 (prod_k) z`
  have hquad_sum : quad9 (sepMat9 m M N) z =
      fsum m (fun k => quad9 (fun r s => psd3 (M k) r.1 s.1 * psd3 (N k) r.2 s.2) z) := by
    unfold quad9 sepMat9
    have hpush : ∀ i a j b : Fin 3,
        z (i, a) * fsum m (fun k => psd3 (M k) i j * psd3 (N k) a b) * z (j, b) =
        fsum m (fun k => z (i, a) * (psd3 (M k) i j * psd3 (N k) a b) * z (j, b)) := by
      intro i a j b
      rw [← fsum_mul_left, ← fsum_mul_right]
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => fsum_congr (fun b => hpush i a j b))))]
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => hswap_m3 _)))]
    rw [fsum_congr (fun i => fsum_congr (fun a => hswap_m3 _))]
    rw [fsum_congr (fun i => hswap_m3 _)]
    exact hswap_m3 _
  -- Step 2: Bound each `k`-term via `fsum_cauchy_schwarz` over `a : Fin 3`
  have hterm_le : ∀ k : Fin m,
      quad9 (fun r s => psd3 (M k) r.1 s.1 * psd3 (N k) r.2 s.2) z ≤
      tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun p =>
        fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a)))) := by
    intro k
    rw [quad9_single_prod]
    have hcs : ∀ p q : Fin 3,
        fsum 3 (fun a => N k q a * fsum 3 (fun i => M k p i * z (i, a))) *
        fsum 3 (fun b => N k q b * fsum 3 (fun j => M k p j * z (j, b))) ≤
        fsum 3 (fun a => N k q a * N k q a) *
        fsum 3 (fun a => fsum 3 (fun i => M k p i * z (i, a)) *
          fsum 3 (fun j => M k p j * z (j, a))) := fun p q =>
      fsum_cauchy_schwarz (fun a => N k q a) (fun a => fsum 3 (fun i => M k p i * z (i, a)))
    have h1 := fsum_le_fsum (fun p => fsum_le_fsum (fun q => hcs p q))
    refine le_trans h1 ?_
    -- Factor out `∑_q ∑_a (N k q a)^2 = tr3 (psd3 (N k))`
    have htrN : fsum 3 (fun q => fsum 3 (fun a => N k q a * N k q a)) = tr3 (psd3 (N k)) := by
      unfold tr3 psd3
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
    have hfact : fsum 3 (fun p => fsum 3 (fun q =>
          fsum 3 (fun a => N k q a * N k q a) *
          fsum 3 (fun a => fsum 3 (fun i => M k p i * z (i, a)) *
            fsum 3 (fun j => M k p j * z (j, a))))) =
        tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun p =>
          fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a)))) := by
      have h2 : ∀ p : Fin 3,
          fsum 3 (fun q => fsum 3 (fun a => N k q a * N k q a) *
            fsum 3 (fun a => fsum 3 (fun i => M k p i * z (i, a)) *
              fsum 3 (fun j => M k p j * z (j, a)))) =
          tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun i => M k p i * z (i, a)) *
            fsum 3 (fun j => M k p j * z (j, a))) := fun p => by
        rw [fsum_mul_right, htrN]
      rw [fsum_congr h2, fsum_mul_left]
      congr 1
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
    rw [hfact]; exact le_refl _
  -- Step 3: Sum over `k` and use `∑_k tr3 (psd3 (N k)) * psd3 (M k) i j = tr2 (sepMat9 m M N) i j = id3 i j`
  have hsum_le : quad9 (sepMat9 m M N) z ≤
      fsum m (fun k => tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun p =>
        fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a))))) := by
    rw [hquad_sum]; exact fsum_le_fsum hterm_le
  refine le_trans hsum_le ?_
  -- Rewrite RHS as `∑_a ∑_{i,j} z(i,a) * tr2(sepMat9) i j * z(j,a)`
  have hrhs_eq :
      fsum m (fun k => tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun p =>
        fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a))))) =
      fsum 3 (fun a => fsum 3 (fun i => fsum 3 (fun j =>
        z (i, a) * tr2 (sepMat9 m M N) i j * z (j, a)))) := by
    have htr2_eq : ∀ i j : Fin 3,
        tr2 (sepMat9 m M N) i j = fsum m (fun k => tr3 (psd3 (N k)) * psd3 (M k) i j) := by
      intro i j
      unfold tr2 sepMat9 tr3
      rw [hswap_m3]
      apply fsum_congr; intro k
      dsimp only
      rw [fsum_mul_left, mul_comm]
    have hinner : ∀ k : Fin m,
        tr3 (psd3 (N k)) * fsum 3 (fun a => fsum 3 (fun p =>
          fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a)))) =
        fsum 3 (fun a => fsum 3 (fun i => fsum 3 (fun j =>
          z (i, a) * (tr3 (psd3 (N k)) * psd3 (M k) i j) * z (j, a)))) := by
      intro k
      rw [← fsum_mul_left]
      apply fsum_congr; intro a
      have hp : fsum 3 (fun p =>
            fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a))) =
          fsum 3 (fun i => fsum 3 (fun j => z (i, a) * psd3 (M k) i j * z (j, a))) := by
        have h1 : ∀ p : Fin 3,
            fsum 3 (fun i => M k p i * z (i, a)) * fsum 3 (fun j => M k p j * z (j, a)) =
            fsum 3 (fun i => fsum 3 (fun j => z (i, a) * (M k p i * M k p j) * z (j, a))) := by
          intro p
          rw [← fsum_mul_right]
          apply fsum_congr; intro i
          rw [← fsum_mul_left]
          apply fsum_congr; intro j; ac_rfl
        rw [fsum_congr h1]
        unfold psd3
        have h2 : ∀ i j : Fin 3,
            z (i, a) * fsum 3 (fun p => M k p i * M k p j) * z (j, a) =
            fsum 3 (fun p => z (i, a) * (M k p i * M k p j) * z (j, a)) := by
          intro i j; rw [← fsum_mul_left, ← fsum_mul_right]
        rw [fsum_congr (fun i => fsum_congr (fun j => h2 i j))]
        simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
      rw [hp, ← fsum_mul_left]
      apply fsum_congr; intro i
      rw [← fsum_mul_left]
      apply fsum_congr; intro j; ac_rfl
    rw [fsum_congr hinner]
    rw [← hswap_m3]
    apply fsum_congr; intro a
    rw [← hswap_m3]
    apply fsum_congr; intro i
    rw [← hswap_m3]
    apply fsum_congr; intro j
    rw [htr2_eq i j, ← fsum_mul_left, ← fsum_mul_right]
  rw [hrhs_eq]
  -- Now use `tr2 (sepMat9 m M N) i j = id3 K i j` to collapse to `normSq9 z`!
  have hcollapse :
      fsum 3 (fun a => fsum 3 (fun i => fsum 3 (fun j =>
        z (i, a) * tr2 (sepMat9 m M N) i j * z (j, a)))) = normSq9 z := by
    have h1 : ∀ a i : Fin 3,
        fsum 3 (fun j => z (i, a) * tr2 (sepMat9 m M N) i j * z (j, a)) =
        z (i, a) * z (i, a) := by
      intro a i
      rw [fsum_congr (fun j => by rw [htr2 i j])]
      unfold id3
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
      match i with
      | ⟨0, _⟩ =>
        have k0 : kron3 0 0 = 1 := rfl; have k1 : kron3 0 1 = 0 := rfl; have k2 : kron3 0 2 = 0 := rfl
        change z (0, a) * ofInt K (kron3 0 0) * z (0, a) + z (0, a) * ofInt K (kron3 0 1) * z (1, a) +
          z (0, a) * ofInt K (kron3 0 2) * z (2, a) = z (0, a) * z (0, a)
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, add_zero]
      | ⟨1, _⟩ =>
        have k0 : kron3 1 0 = 0 := rfl; have k1 : kron3 1 1 = 1 := rfl; have k2 : kron3 1 2 = 0 := rfl
        change z (1, a) * ofInt K (kron3 1 0) * z (0, a) + z (1, a) * ofInt K (kron3 1 1) * z (1, a) +
          z (1, a) * ofInt K (kron3 1 2) * z (2, a) = z (1, a) * z (1, a)
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, zero_add', add_zero]
      | ⟨2, _⟩ =>
        have k0 : kron3 2 0 = 0 := rfl; have k1 : kron3 2 1 = 0 := rfl; have k2 : kron3 2 2 = 1 := rfl
        change z (2, a) * ofInt K (kron3 2 0) * z (0, a) + z (2, a) * ofInt K (kron3 2 1) * z (1, a) +
          z (2, a) * ofInt K (kron3 2 2) * z (2, a) = z (2, a) * z (2, a)
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, zero_add']
    rw [fsum_congr (fun a => fsum_congr (fun i => h1 a i))]
    unfold normSq9
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
  rw [hcollapse]; exact le_refl _

/-- **Section 4 Complete End-to-End Separable Purity & Variance Bound (`paper.tex` Lemma 4)**:
For EVERY finite separable `9×9` PSD matrix `G = sepMat9 m M N` with `Tr₂ G = I₃`:
1. `‖G‖_{HS}² ≤ 3` (exact purity bound, zero spectral theorem),
2. `‖H₀(G)‖_{HS}² ≤ 2`,
3. **`‖H₀(G)‖_{HS}² / 8 ≤ 1/4`** (exact variance gate threshold `s² ≤ 1/4`, i.e., `s ≤ 1/2`)! -/
theorem separable_gram_purity_and_H0_bound {m : Nat} (M N : Fin m → Mat3 K)
    (htr2 : ∀ i j : Fin 3, tr2 (sepMat9 m M N) i j = id3 K i j) :
    let G := sepMat9 m M N
    hsNormSq9 G ≤ ofNat K 3 ∧
    hsNormSq9 (H0OfG G) ≤ ofNat K 2 ∧
    hsNormSq9 (H0OfG G) / ofNat K 8 ≤ 1 / ofNat K 4 := by
  dsimp only
  let G := sepMat9 m M N
  have hswap_m3 : ∀ (f : Fin m → Fin 3 → K),
      fsum 3 (fun a => fsum m (fun k => f k a)) = fsum m (fun k => fsum 3 (fun a => f k a)) := by
    intro f
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', fsum_add]
  -- Key identity: `hsNormSq9 G = ∑_k ∑_{p,q} quad9 G (sepVec (M k) (N k) p q)`
  have hnorm_eq : hsNormSq9 G =
      fsum m (fun k => fsum 3 (fun p => fsum 3 (fun q => quad9 G (sepVec (M k) (N k) p q)))) := by
    unfold hsNormSq9 hsInner9 quad9 sepVec
    -- Expand the FIRST factor `G (i, a) (j, b)` as `∑_k ∑_{p,q} M k p i M k p j N k q a N k q b`
    have hfactor : ∀ i a j b : Fin 3,
        G (i, a) (j, b) * G (i, a) (j, b) =
        fsum m (fun k => fsum 3 (fun p => fsum 3 (fun q =>
          (M k p i * N k q a) * G (i, a) (j, b) * (M k p j * N k q b)))) := by
      intro i a j b
      change sepMat9 m M N (i, a) (j, b) * G (i, a) (j, b) = _
      unfold sepMat9 psd3
      rw [← fsum_mul_right]
      apply fsum_congr; intro k
      rw [← fsum_mul_right, ← fsum_mul_right]
      apply fsum_congr; intro p
      rw [← fsum_mul_left, ← fsum_mul_right]
      apply fsum_congr; intro q; ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => fsum_congr (fun b => hfactor i a j b))))]
    -- Swap `k` out past `i, a, j, b`
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => hswap_m3 _)))]
    rw [fsum_congr (fun i => fsum_congr (fun a => hswap_m3 _))]
    rw [fsum_congr (fun i => hswap_m3 _)]
    rw [hswap_m3]
    apply fsum_congr; intro k
    -- Swap `p, q` out past `i, a, j, b`
    have hswap3 : ∀ (f : Fin 3 → Fin 3 → K),
        fsum 3 (fun x => fsum 3 (fun y => f x y)) = fsum 3 (fun y => fsum 3 (fun x => f x y)) := by
      intro f; simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
    have hpull2 : ∀ (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → K),
        fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => fsum 3 (fun x => g i a j b x))))) =
        fsum 3 (fun x => fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => g i a j b x))))) := by
      intro g
      rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => hswap3 _)))]
      rw [fsum_congr (fun i => fsum_congr (fun a => hswap3 _))]
      rw [fsum_congr (fun i => hswap3 _)]
      exact hswap3 _
    rw [hpull2]
    apply fsum_congr; intro p
    exact hpull2 _
  -- Also `∑_k ∑_{p,q} normSq9 (sepVec (M k) (N k) p q) = tr9 G`
  have htr_eq :
      fsum m (fun k => fsum 3 (fun p => fsum 3 (fun q => normSq9 (sepVec (M k) (N k) p q)))) =
      tr9 G := by
    unfold tr9 normSq9 sepVec
    have hdiag : ∀ i a : Fin 3,
        G (i, a) (i, a) =
        fsum m (fun k => fsum 3 (fun p => fsum 3 (fun q =>
          (M k p i * N k q a) * (M k p i * N k q a)))) := by
      intro i a
      change sepMat9 m M N (i, a) (i, a) = _
      unfold sepMat9 psd3
      apply fsum_congr; intro k
      rw [← fsum_mul_right]
      apply fsum_congr; intro p
      rw [← fsum_mul_left]
      apply fsum_congr; intro q; ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun a => hdiag i a))]
    rw [fsum_congr (fun i => hswap_m3 _), hswap_m3]
    apply fsum_congr; intro k
    have hswap3 : ∀ (f : Fin 3 → Fin 3 → K),
        fsum 3 (fun x => fsum 3 (fun y => f x y)) = fsum 3 (fun y => fsum 3 (fun x => f x y)) := by
      intro f; simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
    have hpull : ∀ (g : Fin 3 → Fin 3 → Fin 3 → K),
        fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun x => g i a x))) =
        fsum 3 (fun x => fsum 3 (fun i => fsum 3 (fun a => g i a x))) := by
      intro g; rw [fsum_congr (fun i => hswap3 _)]; exact hswap3 _
    symm
    rw [hpull]; apply fsum_congr; intro p; exact hpull _
  -- Apply `separable_quad9_le_normSq` to every `(k, p, q)`!
  have hprops := H0OfG_exact_properties G htr2
  have hG_le3 : hsNormSq9 G ≤ ofNat K 3 := by
    rw [hnorm_eq, ← hprops.1, ← htr_eq]
    exact fsum_le_fsum (fun k => fsum_le_fsum (fun p => fsum_le_fsum (fun q =>
      separable_quad9_le_normSq M N htr2 (sepVec (M k) (N k) p q))))
  have hGB_ge3 : ofNat K 3 ≤ hsNormSq3 (tr1 G) := hprops.2.2.2.2.2.2
  have hH0_eq : hsNormSq9 (H0OfG G) = hsNormSq9 G - hsNormSq3 (tr1 G) / ofNat K 3 := hprops.2.2.2.2.2.1
  have hH0_le2 : hsNormSq9 (H0OfG G) ≤ ofNat K 2 := by
    rw [hH0_eq]
    have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
    have h1_le : (1 : K) ≤ hsNormSq3 (tr1 G) / ofNat K 3 := by
      have h := div_le_div_of_nonneg_right hGB_ge3 h3_pos
      rwa [div_self (ne_of_gt h3_pos)] at h
    have hneg : -(hsNormSq3 (tr1 G) / ofNat K 3) ≤ -(1 : K) := neg_le_neg h1_le
    rw [sub_eq_add_neg]
    have hsum := le_trans (add_le_add_right (-(hsNormSq3 (tr1 G) / ofNat K 3)) hG_le3)
      (add_le_add_left (ofNat K 3) hneg)
    have h3m1 : ofNat K 3 + -(1 : K) = ofNat K 2 := by
      have h32 : ofNat K 3 = ofNat K 2 + 1 := by simp [ofNat]
      rw [h32, add_assoc, add_neg_cancel', add_zero]
    rwa [h3m1] at hsum
  have hvar_le : hsNormSq9 (H0OfG G) / ofNat K 8 ≤ 1 / ofNat K 4 := by
    have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
    have h := div_le_div_of_nonneg_right hH0_le2 h8_pos
    have h28 : ofNat K 2 / ofNat K 8 = 1 / ofNat K 4 := by
      have h824 : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
      have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
      have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
      rw [← mul_one (ofNat K 2), h824, ← div_mul_div (ofNat K 2) (ofNat K 2) 1 (ofNat K 4) h2_ne h4_ne,
        div_self h2_ne, one_mul']
    rwa [h28] at h
  exact ⟨hG_le3, hH0_le2, hvar_le⟩

/-! ## Section 4.2: Encoded-State Marginal `Tr_E |Ψ_n⟩⟨Ψ_n| = (1/3) Gᵀ` & Transpose Invariance -/

/-- Concrete Gram matrix `G_{(i,a),(j,b)} = ⟨u_{i,a}, u_{j,b}⟩` of 9 vectors `u : Fin 3 × Fin 3 → Fin N → K`. -/
def gramOfVectors {N : Nat} (u : Fin 3 × Fin 3 → Fin N → K) : Mat9 K :=
  fun r s => vecDot (u r) (u s)

/-- Concrete encoded-state marginal `(Tr_E |Ψ⟩⟨Ψ|)_{(i,a),(j,b)} = (1/3) ∑_e u_{i,a}(e) u_{j,b}(e)`
where `|Ψ⟩ = (1/√3) ∑_i |i⟩ ⊗ u_i` and `u_i = ∑_a |a⟩ ⊗ u_{i,a}` (here over real vectors `Fin N → K`,
where `⟨u_{j,b}, u_{i,a}⟩ = (Gᵀ)_{(i,a),(j,b)}`). -/
def encodedMarginal {N : Nat} (u : Fin 3 × Fin 3 → Fin N → K) : Mat9 K :=
  fun r s => (1 / ofNat K 3) * vecDot (u s) (u r)

/-- **Section 4 Encoded-State Marginal & Transpose Invariance (`paper.tex` §4)**:
1. `encodedMarginal u = (1/3) * transpose9 (gramOfVectors u)`,
2. `transpose9` preserves `Tr₂ = I₃`,
3. `transpose9` preserves `sepMat9` (every `sepMat9` is symmetric),
4. `transpose9` preserves `‖H₀‖_{HS}²` exactly! -/
theorem encoded_state_marginal_and_transpose {N : Nat} (u : Fin 3 × Fin 3 → Fin N → K) :
    (∀ r s, encodedMarginal u r s = (1 / ofNat K 3) * transpose9 (gramOfVectors u) r s) ∧
    (∀ G : Mat9 K, (∀ i j, tr2 G i j = id3 K i j) → ∀ i j, tr2 (transpose9 G) i j = id3 K i j) ∧
    (∀ (m : Nat) (M N' : Fin m → Mat3 K) (r s : Fin 3 × Fin 3),
      transpose9 (sepMat9 m M N') r s = sepMat9 m M N' r s) ∧
    (∀ G : Mat9 K, hsNormSq9 (H0OfG (transpose9 G)) = hsNormSq9 (H0OfG G)) := by
  refine ⟨fun r s => rfl, ?_, ?_, ?_⟩
  · intro G htr2 i j
    unfold tr2 transpose9
    have h := htr2 j i
    unfold tr2 at h; unfold id3 at h ⊢
    rw [h]
    have hsym : kron3 j i = kron3 i j := kron3_symm i j
    rw [hsym]
  · intro m M N' r s
    unfold transpose9 sepMat9 psd3
    apply fsum_congr; intro k
    have hM : fsum 3 (fun p => M k p s.1 * M k p r.1) = fsum 3 (fun p => M k p r.1 * M k p s.1) :=
      fsum_congr (fun p => mul_comm _ _)
    have hN : fsum 3 (fun p => N' k p s.2 * N' k p r.2) = fsum 3 (fun p => N' k p r.2 * N' k p s.2) :=
      fsum_congr (fun p => mul_comm _ _)
    rw [hM, hN]
  · intro G
    have hH0T : ∀ r s, H0OfG (transpose9 G) r s = H0OfG G s r := by
      intro ⟨i, a⟩ ⟨j, b⟩
      unfold H0OfG transpose9 kronId3 tr1 id3
      have hsym : kron3 i j = kron3 j i := (kron3_symm i j).symm
      rw [hsym]
    unfold hsNormSq9 hsInner9
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => fsum_congr (fun b =>
      by rw [hH0T (i, a) (j, b)]))))]
    have hswap3 : ∀ (f : Fin 3 → Fin 3 → K),
        fsum 3 (fun x => fsum 3 (fun y => f x y)) = fsum 3 (fun y => fsum 3 (fun x => f x y)) := by
      intro f; simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
    -- Swap `(i, a)` and `(j, b)` across the 4-fold `fsum 3`
    have hpull2 : ∀ (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → K),
        fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => g i a j b)))) =
        fsum 3 (fun j => fsum 3 (fun b => fsum 3 (fun i => fsum 3 (fun a => g i a j b)))) := by
      intro g
      rw [fsum_congr (fun i => hswap3 _), hswap3]
      apply fsum_congr; intro j
      rw [fsum_congr (fun i => hswap3 _), hswap3]
    exact hpull2 _

/-! ## Section 4.3: `H₀` Contraction, Quantitative Variance-Gate Continuity & Theorem 1 Bridge -/

/-- **Section 4 `H₀` Hilbert–Schmidt Contraction**:
`H₀(G) = G - (1/3) I₃ ⊗ Tr₁ G` is an orthogonal projection in Hilbert–Schmidt inner product,
so for ANY two `9×9` matrices `G, Gsep`,
**`‖H₀(G) - H₀(Gsep)‖_{HS}² ≤ ‖G - Gsep‖_{HS}²`**! -/
theorem H0_contraction_hs (G Gsep : Mat9 K) :
    hsNormSq9 (mat9Sub (H0OfG G) (H0OfG Gsep)) ≤ hsNormSq9 (mat9Sub G Gsep) := by
  let D : Mat9 K := mat9Sub G Gsep
  have hlin : mat9Sub (H0OfG G) (H0OfG Gsep) = H0OfG D := by
    funext r s
    unfold H0OfG D kronId3 tr1
    dsimp only [mat9Sub]
    rw [fsum_sub, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [hlin]
  -- Prove `hsNormSq9 (H0OfG D) = hsNormSq9 D - hsNormSq3 (tr1 D) / 3 ≤ hsNormSq9 D`
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have htr1_H0 : ∀ a b : Fin 3, tr1 (H0OfG D) a b = 0 := by
    intro a b
    unfold tr1 H0OfG kronId3 id3
    rw [fsum_sub]
    have hconst : fsum 3 (fun i => (1 / ofNat K 3) * (ofInt K (kron3 i i) * tr1 D a b)) = tr1 D a b := by
      have h1 : ∀ i : Fin 3, (1 / ofNat K 3) * (ofInt K (kron3 i i) * tr1 D a b) =
          (1 / ofNat K 3) * tr1 D a b := fun i => by
        have hk : kron3 i i = 1 := by revert i; decide
        rw [hk, ofInt_one, one_mul']
      rw [fsum_congr h1, fsum_const, ← mul_assoc, mul_div_assoc, mul_one, div_self h3_ne, one_mul']
    rw [hconst]; exact sub_self _
  let P : Mat9 K := fun r s => (1 / ofNat K 3) * kronId3 (tr1 D) r s
  have hinner_kron : ∀ (X : Mat9 K) (M : Mat3 K),
      hsInner9 X (kronId3 M) = hsInner3 (tr1 X) M := by
    intro X M
    unfold hsInner9 kronId3 id3 hsInner3 tr1
    have hinner_ij : ∀ i a : Fin 3,
        fsum 3 (fun j => fsum 3 (fun b => X (i, a) (j, b) * (ofInt K (kron3 i j) * M a b))) =
        fsum 3 (fun b => X (i, a) (i, b) * M a b) := by
      intro i a
      have hfactor : ∀ j : Fin 3,
          fsum 3 (fun b => X (i, a) (j, b) * (ofInt K (kron3 i j) * M a b)) =
          ofInt K (kron3 i j) * fsum 3 (fun b => X (i, a) (j, b) * M a b) := fun j => by
        rw [← fsum_mul_left]; apply fsum_congr; intro b; ac_rfl
      rw [fsum_congr hfactor]
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
      match i with
      | ⟨0, _⟩ =>
        have k0 : kron3 0 0 = 1 := rfl; have k1 : kron3 0 1 = 0 := rfl; have k2 : kron3 0 2 = 0 := rfl
        change ofInt K (kron3 0 0) * _ + ofInt K (kron3 0 1) * _ + ofInt K (kron3 0 2) * _ = _
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, add_zero]; rfl
      | ⟨1, _⟩ =>
        have k0 : kron3 1 0 = 0 := rfl; have k1 : kron3 1 1 = 1 := rfl; have k2 : kron3 1 2 = 0 := rfl
        change ofInt K (kron3 1 0) * _ + ofInt K (kron3 1 1) * _ + ofInt K (kron3 1 2) * _ = _
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, zero_add', add_zero]; rfl
      | ⟨2, _⟩ =>
        have k0 : kron3 2 0 = 0 := rfl; have k1 : kron3 2 1 = 0 := rfl; have k2 : kron3 2 2 = 1 := rfl
        change ofInt K (kron3 2 0) * _ + ofInt K (kron3 2 1) * _ + ofInt K (kron3 2 2) * _ = _
        simp only [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, zero_add']
    rw [fsum_congr (fun i => fsum_congr (fun a => hinner_ij i a))]
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', right_distrib]; ac_rfl
  have hortho : hsInner9 (H0OfG D) P = 0 := by
    have hscale : hsInner9 (H0OfG D) P = (1 / ofNat K 3) * hsInner3 (tr1 (H0OfG D)) (tr1 D) := by
      rw [← hinner_kron (H0OfG D) (tr1 D)]
      unfold hsInner9 P
      rw [← fsum_mul_left]; apply fsum_congr; intro i
      rw [← fsum_mul_left]; apply fsum_congr; intro a
      rw [← fsum_mul_left]; apply fsum_congr; intro j
      rw [← fsum_mul_left]; apply fsum_congr; intro b; ac_rfl
    rw [hscale]
    have hz : hsInner3 (tr1 (H0OfG D)) (tr1 D) = 0 := by
      unfold hsInner3
      rw [fsum_congr (fun a => by
        rw [fsum_congr (fun b => by rw [htr1_H0 a b, zero_mul]), fsum_const, mul_zero]),
        fsum_const, mul_zero]
    rw [hz, mul_zero]
  have hpythag : hsNormSq9 D = hsNormSq9 (H0OfG D) + hsNormSq9 P := by
    have hDeq : D = fun r s => H0OfG D r s + P r s := by
      funext r s; unfold H0OfG P; rw [sub_add_cancel]
    conv => lhs; rw [hDeq]
    unfold hsNormSq9 hsInner9
    have hexp : ∀ i a j b : Fin 3,
        (H0OfG D (i, a) (j, b) + P (i, a) (j, b)) * (H0OfG D (i, a) (j, b) + P (i, a) (j, b)) =
        H0OfG D (i, a) (j, b) * H0OfG D (i, a) (j, b) +
        H0OfG D (i, a) (j, b) * P (i, a) (j, b) +
        H0OfG D (i, a) (j, b) * P (i, a) (j, b) +
        P (i, a) (j, b) * P (i, a) (j, b) := fun i a j b => by
      rw [left_distrib, right_distrib, right_distrib, mul_comm (P (i, a) (j, b)) (H0OfG D (i, a) (j, b))]
      ac_rfl
    rw [fsum_congr (fun i => fsum_congr (fun a => fsum_congr (fun j => fsum_congr (fun b => hexp i a j b))))]
    simp only [fsum_add]
    change hsNormSq9 (H0OfG D) + hsInner9 (H0OfG D) P + hsInner9 (H0OfG D) P + hsNormSq9 P = _
    rw [hortho, add_zero, add_zero]; rfl
  have hP_nn : (0 : K) ≤ hsNormSq9 P := by
    unfold hsNormSq9 hsInner9
    exact fsum_nonneg (fun i => fsum_nonneg (fun a => fsum_nonneg (fun j => fsum_nonneg (fun b => sq_nonneg _))))
  rw [hpythag]
  have h := add_le_add_left (hsNormSq9 (H0OfG D)) hP_nn
  rwa [add_zero] at h

/-- **Section 4 Quantitative Continuity of the Variance Gate (`paper.tex` §4)**:
For EVERY `ε > 0`, choosing `δ = min(1/2, ε/2) > 0` ensures:
if `0 ≤ s ≤ 1/2 + δ` and `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³`, then **`R² ≤ 1 + ε`**!
(Directly bridges quantum de Finetti convergence `s_m → ≤ 1/2` to `R_m² ≤ 1 + ε`.) -/
theorem variance_gate_quantitative_continuity {ε : K} (hε : (0 : K) < ε) :
    ∃ δ : K, (0 : K) < δ ∧
      ∀ s r : K, (0 : K) ≤ s → s ≤ 1 / ofNat K 2 + δ →
        r * (1 + ofNat K 4 * (s * s)) ≤ 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) →
        r ≤ 1 + ε := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hhalf_pos : (0 : K) < 1 / ofNat K 2 := div_pos zero_lt_one h2_pos
  have heps2_pos : (0 : K) < ε / ofNat K 2 := div_pos hε h2_pos
  have hδ_ex : ∃ δ : K, (0 : K) < δ ∧ δ ≤ 1 / ofNat K 2 ∧ δ ≤ ε / ofNat K 2 := by
    rcases le_total (ε / ofNat K 2) (1 / ofNat K 2) with hle | hle
    · exact ⟨ε / ofNat K 2, heps2_pos, hle, le_refl _⟩
    · exact ⟨1 / ofNat K 2, hhalf_pos, le_refl _, hle⟩
  obtain ⟨δ, hδ_pos, hδ_le_half, hδ_le_eps2⟩ := hδ_ex
  refine ⟨δ, hδ_pos, ?_⟩
  intro s r hs0 hs_le hgate
  have hden_pos : (0 : K) < 1 + ofNat K 4 * (s * s) := one_add_four_sq_pos s
  have hden_ne : 1 + ofNat K 4 * (s * s) ≠ 0 := ne_of_gt hden_pos
  have hident : 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) =
      (1 + ofNat K 4 * (s * s)) + (s * s) * (ofNat K 2 * s - 1) := by
    have h43 : ofNat K 4 = ofNat K 3 + 1 := by simp [ofNat]
    rw [mul_sub, mul_one, h43, right_distrib, one_mul']
    have h1 : (s * s) * (ofNat K 2 * s) = ofNat K 2 * (s * s * s) := by ac_rfl
    rw [h1, sub_eq_add_neg]
    calc 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s)
        = 1 + ofNat K 3 * (s * s) + (s * s + -(s * s)) + ofNat K 2 * (s * s * s) := by
            rw [add_neg_cancel', add_zero]
      _ = 1 + (ofNat K 3 * (s * s) + s * s) + (ofNat K 2 * (s * s * s) + -(s * s)) := by ac_rfl
  have hR_le : r ≤ 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) := by
    have h1 := div_le_div_of_nonneg_right hgate hden_pos
    rw [mul_div_cancel hden_ne, hident, add_div, div_self hden_ne] at h1
    exact h1
  -- Note `s ≤ 1/2 + 1/2 = 1`, hence `s² ≤ 1 ≤ 1 + 4 s²` and `2s - 1 ≤ 2 δ ≤ ε`!
  have hs_le1 : s ≤ 1 := by
    have h1 : 1 / ofNat K 2 + 1 / ofNat K 2 = (1 : K) := by
      rw [← add_div]
      have h2 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
      rw [h2, div_self h2_ne]
    have hle2 := add_le_add_left (1 / ofNat K 2) hδ_le_half
    rw [h1] at hle2
    exact le_trans hs_le hle2
  have h2s_sub_le : ofNat K 2 * s - 1 ≤ ε := by
    have h1 : ofNat K 2 * s ≤ ofNat K 2 * (1 / ofNat K 2 + δ) :=
      mul_le_mul_of_nonneg_left hs_le (le_of_lt h2_pos)
    rw [left_distrib, mul_div_assoc, mul_one, div_self h2_ne] at h1
    have h2 : ofNat K 2 * δ ≤ ε := by
      have h3 := mul_le_mul_of_nonneg_left hδ_le_eps2 (le_of_lt h2_pos)
      rwa [mul_div_assoc, mul_comm (ofNat K 2) ε, mul_div_cancel h2_ne] at h3
    have h4 : ofNat K 2 * s ≤ 1 + ε := le_trans h1 (add_le_add_left 1 h2)
    have h5 := add_le_add_right (-(1 : K)) h4
    rw [← sub_eq_add_neg] at h5
    have h6 : 1 + ε + -(1 : K) = ε := by
      calc 1 + ε + -(1 : K) = ε + (1 + -(1 : K)) := by ac_rfl
        _ = ε := by rw [add_neg_cancel', add_zero]
    rwa [h6] at h5
  -- Show `(s * s) * (2s - 1) / (1 + 4 s²) ≤ ε`
  have hfrac_le : (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) ≤ ε := by
    have hnum_le : (s * s) * (ofNat K 2 * s - 1) ≤ (s * s) * ε :=
      mul_le_mul_of_nonneg_left h2s_sub_le (sq_nonneg s)
    have hs2_le1 : s * s ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hs_le1 hs0
      rw [mul_one] at h1
      exact le_trans h1 hs_le1
    have hs2_le_den : s * s ≤ 1 + ofNat K 4 * (s * s) := by
      have h4 : (0 : K) ≤ ofNat K 4 * (s * s) :=
        mul_nonneg' (le_of_lt (ofNat_pos (by omega))) (sq_nonneg s)
      have h := add_le_add_left (1 : K) h4
      rw [add_zero] at h
      exact le_trans hs2_le1 h
    have hnum_le2 : (s * s) * (ofNat K 2 * s - 1) ≤ ε * (1 + ofNat K 4 * (s * s)) := by
      refine le_trans hnum_le ?_
      rw [mul_comm (s * s) ε]
      exact mul_le_mul_of_nonneg_left hs2_le_den (le_of_lt hε)
    have hdiv := div_le_div_of_nonneg_right hnum_le2 hden_pos
    rwa [mul_div_cancel hden_ne] at hdiv
  exact le_trans hR_le (add_le_add_left 1 hfrac_le)

/-- **Section 4 → Theorem 1 Master Bridge (`paper.tex` Theorem 1)**:
Combines:
1. Supermultiplicativity `t2 n * t2 k ≤ t2 (n + k)` and base cases `t2 0 = t2 1 = 1`,
2. Exact even-step parity law `t2 (2m+2) = (4/3) t2 (2m+1)` (Section 1),
3. Odd-step calibration gate `R_m² (1 + 4 s_m²) ≤ 1 + 3 s_m² + 2 s_m³` with `R_m² = t2 (2m+1) / t2 (2m)`
   (Sections 2–3),
4. Asymptotic separability `∀ δ > 0, ∃ M₀, ∀ m ≥ M₀, s_m ≤ 1/2 + δ` (Section 4 quantum de Finetti +
   `separable_gram_purity_and_H0_bound` + `H0_contraction_hs`),
to conclude the **EXACT closed-form values of `t_n²`, `‖Φ_{WH}^{⊗ n}‖_{1→∞}`, and `Λ(E_n)`
for ALL `n ≥ 1`**! -/
theorem theorem1_from_separable_marginals (hArch : Archimedean K)
    (t2 : Nat → K) (s : Nat → K)
    (ht0 : t2 0 = 1) (ht1 : t2 1 = 1)
    (ht_pos : ∀ n, (0 : K) < t2 n)
    (hsuper : ∀ n k, t2 n * t2 k ≤ t2 (n + k))
    (hparity : ∀ m, t2 (2 * m + 2) = (ofNat K 4 / ofNat K 3) * t2 (2 * m + 1))
    (hs_nonneg : ∀ m, (0 : K) ≤ s m)
    (hgate : ∀ m, (t2 (2 * m + 1) / t2 (2 * m)) * (1 + ofNat K 4 * (s m * s m)) ≤
      1 + ofNat K 3 * (s m * s m) + ofNat K 2 * (s m * s m * s m))
    (hsep_lim : ∀ δ : K, (0 : K) < δ → ∃ M₀ : Nat, ∀ m, M₀ ≤ m → s m ≤ 1 / ofNat K 2 + δ) :
    ∀ m : Nat,
      t2 (2 * m) = fpow (ofNat K 4 / ofNat K 3) m ∧
      t2 (2 * m + 1) = fpow (ofNat K 4 / ofNat K 3) m ∧
      t2 (2 * m) / fpow (ofNat K 2) (2 * m) = fpow (1 / ofNat K 3) m ∧
      t2 (2 * m + 1) / fpow (ofNat K 2) (2 * m + 1) = fpow (1 / ofNat K 3) m / ofNat K 2 ∧
      t2 (2 * m) / fpow (ofNat K 6) (2 * m) = fpow (1 / ofNat K 27) m ∧
      t2 (2 * m + 1) / fpow (ofNat K 6) (2 * m + 1) = fpow (1 / ofNat K 27) m / ofNat K 6 := by
  apply main_theorem_all_tensor_powers hArch t2 ht0 ht1 hsuper hparity
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := variance_gate_quantitative_continuity hε
  obtain ⟨M₀, hM₀⟩ := hsep_lim δ hδ
  refine ⟨M₀, fun m hm => ?_⟩
  have h2m_pos : (0 : K) < t2 (2 * m) := ht_pos (2 * m)
  have h2m_ne : t2 (2 * m) ≠ 0 := ne_of_gt h2m_pos
  have hratio_le : t2 (2 * m + 1) / t2 (2 * m) ≤ 1 + ε :=
    hcont (s m) (t2 (2 * m + 1) / t2 (2 * m)) (hs_nonneg m) (hM₀ m hm) (hgate m)
  have hmul := mul_le_mul_of_nonneg_right hratio_le (le_of_lt h2m_pos)
  rwa [div_mul_cancel h2m_ne] at hmul

end EndToEnd

end QutritWH

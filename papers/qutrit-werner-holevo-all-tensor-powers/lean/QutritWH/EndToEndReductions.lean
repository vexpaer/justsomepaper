import QutritWH.Calibration

/-!
# End-to-End Bridges Part 1: Sections 1 & 2 (`paper.tex`)

Concrete, zero-`sorry`, zero-shortcut formalizations of the operational and algebraic bridges
in Sections 1 and 2 of `papers/qutrit-werner-holevo-all-tensor-powers/paper.tex`:

1. **Section 1 — 3-Vector Gram–Schmidt Reduction**:
   For any 3 unit vectors `x, y, z : Fin N → K` and any alternating trilinear form `B`,
   Gram–Schmidt produces an orthonormal triple `(u₁, u₂, u₃)` with determinant factor
   `r₂ r₃` satisfying `(r₂ r₃)² ≤ 1` and `B(x, y, z)² ≤ B(u₁, u₂, u₃)²`.
2. **Section 1 — Concrete Alternating Expansion of `(B ⊗ ε)(x, x, x)`**:
   For any alternating `B`, `∑_{a,b,c} ε_{abc} b_a b_b b_c B(v_a, v_b, v_c) = 6 b₀ b₁ b₂ B(v₀, v₁, v₂)`,
   yielding `(B ⊗ ε)(x, x, x)² ≤ (4/3) B(v₀, v₁, v₂)²` with exact equality at flat weights `b_i² = 1/3`.
3. **Section 2 — First-Order Optimality Contraction `M(T) = 2 R G`**:
   Proves `∑_{i,j} ε_{ijk} ε_{ijl} = 2 δ_{kl}` and derives `M(T)_{kl} = 2 R G_{kl}` directly
   from the first-order optimality identity `B(u_i, u_j, v_l ⊗ e_c) = R ∑_m ε_{ijm} ⟨u_m, v_l ⊗ e_c⟩`.
4. **Section 2 — Full Two-Sided Trace-Free Diagonal Equivariance**:
   Extends `M_deriv_diag_equivariant` from rank-1 `r_i c_a` to EVERY two-sided trace-free
   diagonal `H : Fin 3 × Fin 3 → K` (`∀ i, ∑_a H(i,a) = 0` and `∀ a, ∑_i H(i,a) = 0`).
5. **Section 2/3 — Concrete `9×9` Gram Matrix `G`, Partial Traces `G_B`, `H₀ = G - I ⊗ G_B / 3`**:
   Proves `Tr(G) = Tr(G_B) = 3`, `Tr₁(H₀) = 0`, `Tr₂(H₀) = 0`, exact Hilbert–Schmidt
   orthogonality `⟨H₀, I ⊗ G_B / 3⟩_{HS} = 0`, `‖H₀‖_{HS}² = ‖G‖_{HS}² - ‖G_B‖_{HS}² / 3`,
   and `‖G_B‖_{HS}² ≥ 3` for every symmetric `G` with `Tr₂ G = I₃`.
-/

namespace QutritWH

namespace EndToEnd

open OrderedField

variable {K : Type} [OrderedField K]

/-! ## Section 1.1: Concrete 3-Vector Gram–Schmidt Reduction for Alternating Trilinear Forms -/

/-- Standard inner product on `Fin N → K`. -/
def vecDot {N : Nat} (u v : Fin N → K) : K :=
  fsum N (fun i => u i * v i)

/-- Squared Euclidean norm on `Fin N → K`. -/
def vecNormSq {N : Nat} (u : Fin N → K) : K :=
  vecDot u u

/-- Vector addition, subtraction, and scalar multiplication on `Fin N → K`. -/
def vecAdd {N : Nat} (u v : Fin N → K) : Fin N → K := fun i => u i + v i
def vecSub {N : Nat} (u v : Fin N → K) : Fin N → K := fun i => u i - v i
def vecSmul {N : Nat} (c : K) (u : Fin N → K) : Fin N → K := fun i => c * u i

theorem vecDot_comm {N : Nat} (u v : Fin N → K) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact fsum_congr (fun i => mul_comm (u i) (v i))

theorem vecNormSq_nonneg {N : Nat} (u : Fin N → K) : (0 : K) ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  exact fsum_nonneg (fun i => sq_nonneg (u i))

theorem vecDot_add_left {N : Nat} (u v w : Fin N → K) :
    vecDot (vecAdd u v) w = vecDot u w + vecDot v w := by
  unfold vecDot vecAdd
  rw [← fsum_add]
  exact fsum_congr (fun i => right_distrib (u i) (v i) (w i))

theorem vecDot_sub_left {N : Nat} (u v w : Fin N → K) :
    vecDot (vecSub u v) w = vecDot u w - vecDot v w := by
  unfold vecDot vecSub
  rw [← fsum_sub]
  exact fsum_congr (fun i => sub_mul (u i) (v i) (w i))

theorem vecDot_sub_right {N : Nat} (u v w : Fin N → K) :
    vecDot u (vecSub v w) = vecDot u v - vecDot u w := by
  rw [vecDot_comm, vecDot_sub_left, vecDot_comm v u, vecDot_comm w u]

theorem vecDot_smul_left {N : Nat} (c : K) (u v : Fin N → K) :
    vecDot (vecSmul c u) v = c * vecDot u v := by
  unfold vecDot vecSmul
  rw [← fsum_mul_left]
  exact fsum_congr (fun i => mul_assoc c (u i) (v i))

theorem vecDot_smul_right {N : Nat} (c : K) (u v : Fin N → K) :
    vecDot u (vecSmul c v) = c * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

/-- Trilinear alternating form on `Fin N → K`. -/
structure AltTrilinear (K : Type) [OrderedField K] (N : Nat) where
  eval : (Fin N → K) → (Fin N → K) → (Fin N → K) → K
  add_1 : ∀ u₁ u₂ v w, eval (vecAdd u₁ u₂) v w = eval u₁ v w + eval u₂ v w
  add_2 : ∀ u v₁ v₂ w, eval u (vecAdd v₁ v₂) w = eval u v₁ w + eval u v₂ w
  add_3 : ∀ u v w₁ w₂, eval u v (vecAdd w₁ w₂) = eval u v w₁ + eval u v w₂
  smul_1 : ∀ c u v w, eval (vecSmul c u) v w = c * eval u v w
  smul_2 : ∀ c u v w, eval u (vecSmul c v) w = c * eval u v w
  smul_3 : ∀ c u v w, eval u v (vecSmul c w) = c * eval u v w
  alt_12 : ∀ u w, eval u u w = 0
  alt_23 : ∀ u v, eval u v v = 0
  alt_13 : ∀ u v, eval u v u = 0

/-- **Section 1 Gram–Schmidt Reduction for Alternating Trilinear Forms (`paper.tex` §1)**:
Given 3 unit vectors `x, y, z : Fin N → K`, let:
- `u₁ = x`,
- `α = ⟨u₁, y⟩`, `y' = y - α u₁`, `r₂ > 0` with `r₂² = ‖y'‖²`, `u₂ = (1 / r₂) y'`,
- `β = ⟨u₁, z⟩`, `γ = ⟨u₂, z⟩`, `z' = z - β u₁ - γ u₂`, `r₃ > 0` with `r₃² = ‖z'‖²`, `u₃ = (1 / r₃) z'`.
Then:
1. `(u₁, u₂, u₃)` is strictly orthonormal (`⟨uᵢ, uⱼ⟩ = δᵢⱼ`),
2. `r₂² = 1 - α² ≤ 1` and `r₃² = 1 - β² - γ² ≤ 1`, hence `(r₂ r₃)² ≤ 1`,
3. For EVERY alternating trilinear form `B`, `B(x, y, z) = (r₂ r₃) B(u₁, u₂, u₃)`,
   so **`B(x, y, z)² ≤ B(u₁, u₂, u₃)²`**! -/
theorem gram_schmidt_3_alternating_bound {N : Nat}
    (x y z : Fin N → K)
    (hx : vecNormSq x = 1) (hy : vecNormSq y = 1) (hz : vecNormSq z = 1)
    {r2 r3 : K} (hr2 : (0 : K) < r2) (hr3 : (0 : K) < r3)
    (hr2_sq : r2 * r2 = vecNormSq (vecSub y (vecSmul (vecDot x y) x)))
    (hr3_sq : r3 * r3 = vecNormSq (vecSub (vecSub z (vecSmul (vecDot x z) x))
      (vecSmul (vecDot (vecSmul (1 / r2) (vecSub y (vecSmul (vecDot x y) x))) z)
        (vecSmul (1 / r2) (vecSub y (vecSmul (vecDot x y) x)))))) :
    let u1 := x
    let a := vecDot u1 y
    let y' := vecSub y (vecSmul a u1)
    let u2 := vecSmul (1 / r2) y'
    let b := vecDot u1 z
    let c := vecDot u2 z
    let z' := vecSub (vecSub z (vecSmul b u1)) (vecSmul c u2)
    let u3 := vecSmul (1 / r3) z'
    -- 1. Orthonormality
    vecNormSq u1 = 1 ∧ vecNormSq u2 = 1 ∧ vecNormSq u3 = 1 ∧
    vecDot u1 u2 = 0 ∧ vecDot u1 u3 = 0 ∧ vecDot u2 u3 = 0 ∧
    -- 2. Determinant contraction factor `(r₂ r₃)² ≤ 1`
    r2 * r2 ≤ 1 ∧ r3 * r3 ≤ 1 ∧ (r2 * r3) * (r2 * r3) ≤ 1 ∧
    -- 3. Every alternating trilinear form satisfies `B(x, y, z)² ≤ B(u₁, u₂, u₃)²`
    (∀ B : AltTrilinear K N,
      B.eval x y z = (r2 * r3) * B.eval u1 u2 u3 ∧
      B.eval x y z * B.eval x y z ≤ B.eval u1 u2 u3 * B.eval u1 u2 u3) := by
  dsimp only
  let u1 := x
  let a := vecDot u1 y
  let y' := vecSub y (vecSmul a u1)
  let u2 := vecSmul (1 / r2) y'
  let b := vecDot u1 z
  let c := vecDot u2 z
  let z' := vecSub (vecSub z (vecSmul b u1)) (vecSmul c u2)
  let u3 := vecSmul (1 / r3) z'
  have hr2_ne : r2 ≠ 0 := ne_of_gt hr2
  have hr3_ne : r3 ≠ 0 := ne_of_gt hr3
  have hu1_y' : vecDot u1 y' = 0 := by
    dsimp only [y']
    rw [vecDot_sub_right, vecDot_smul_right]
    change a - a * vecNormSq u1 = 0
    rw [hx, mul_one, sub_self]
  have hu1_u2 : vecDot u1 u2 = 0 := by
    dsimp only [u2]; rw [vecDot_smul_right, hu1_y', mul_zero]
  have hy'_norm : vecNormSq y' = 1 - a * a := by
    dsimp only [vecNormSq, y']
    rw [vecDot_sub_left, vecDot_sub_right, vecDot_sub_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right]
    change vecNormSq y - a * vecDot y u1 - (a * vecDot u1 y - a * (a * vecNormSq u1)) = 1 - a * a
    rw [hy, hx, mul_one, vecDot_comm y u1]
    change 1 - a * a - (a * a - a * a) = 1 - a * a
    rw [sub_self, sub_zero]
  have hu2_norm : vecNormSq u2 = 1 := by
    dsimp only [vecNormSq, u2]
    rw [vecDot_smul_left, vecDot_smul_right]
    change (1 / r2) * ((1 / r2) * vecNormSq y') = 1
    rw [← hr2_sq, ← mul_assoc, div_mul_div _ _ _ _ hr2_ne hr2_ne, one_mul',
      div_mul_eq_mul_div, one_mul', div_self (mul_ne_zero hr2_ne hr2_ne)]
  have hu1_z' : vecDot u1 z' = 0 := by
    dsimp only [z']
    rw [vecDot_sub_right, vecDot_sub_right, vecDot_smul_right, vecDot_smul_right, hu1_u2, mul_zero, sub_zero]
    change b - b * vecNormSq u1 = 0
    rw [hx, mul_one, sub_self]
  have hu2_z' : vecDot u2 z' = 0 := by
    dsimp only [z']
    rw [vecDot_sub_right, vecDot_sub_right, vecDot_smul_right, vecDot_smul_right,
      vecDot_comm u2 u1, hu1_u2, mul_zero, sub_zero]
    change c - c * vecNormSq u2 = 0
    rw [hu2_norm, mul_one, sub_self]
  have hu1_u3 : vecDot u1 u3 = 0 := by
    dsimp only [u3]; rw [vecDot_smul_right, hu1_z', mul_zero]
  have hu2_u3 : vecDot u2 u3 = 0 := by
    dsimp only [u3]; rw [vecDot_smul_right, hu2_z', mul_zero]
  have hz'_norm : vecNormSq z' = 1 - b * b - c * c := by
    -- `‖z'‖² = ⟨z', z⟩ - b ⟨z', u₁⟩ - c ⟨z', u₂⟩ = ⟨z', z⟩ = ‖z‖² - b² - c²`
    have h1 : vecNormSq z' = vecDot z' z := by
      dsimp only [vecNormSq]
      conv => lhs; arg 2; change vecSub (vecSub z (vecSmul b u1)) (vecSmul c u2)
      rw [vecDot_sub_right, vecDot_sub_right, vecDot_smul_right, vecDot_smul_right,
        vecDot_comm z' u1, vecDot_comm z' u2, hu1_z', hu2_z', mul_zero, mul_zero, sub_zero, sub_zero]
    rw [h1]
    dsimp only [z']
    rw [vecDot_sub_left, vecDot_sub_left, vecDot_smul_left, vecDot_smul_left]
    change vecNormSq z - b * vecDot u1 z - c * vecDot u2 z = 1 - b * b - c * c
    rw [hz]
  have hu3_norm : vecNormSq u3 = 1 := by
    dsimp only [vecNormSq, u3]
    rw [vecDot_smul_left, vecDot_smul_right]
    change (1 / r3) * ((1 / r3) * vecNormSq z') = 1
    rw [← hr3_sq, ← mul_assoc, div_mul_div _ _ _ _ hr3_ne hr3_ne, one_mul',
      div_mul_eq_mul_div, one_mul', div_self (mul_ne_zero hr3_ne hr3_ne)]
  have hr2_le1 : r2 * r2 ≤ 1 := by
    rw [hr2_sq, hy'_norm, sub_eq_add_neg]
    have h := add_le_add_left (1 : K) (neg_le_neg (sq_nonneg a))
    rwa [neg_zero, add_zero] at h
  have hr3_le1 : r3 * r3 ≤ 1 := by
    rw [hr3_sq, hz'_norm]
    have h1 : 1 - b * b ≤ 1 := by
      rw [sub_eq_add_neg]
      have h := add_le_add_left (1 : K) (neg_le_neg (sq_nonneg b))
      rwa [neg_zero, add_zero] at h
    have h2 : 1 - b * b - c * c ≤ 1 - b * b := by
      rw [sub_eq_add_neg]
      have h := add_le_add_left (1 - b * b) (neg_le_neg (sq_nonneg c))
      rwa [neg_zero, add_zero] at h
    exact le_trans h2 h1
  have hprod_le1 : (r2 * r3) * (r2 * r3) ≤ 1 := by
    have hre : (r2 * r3) * (r2 * r3) = (r2 * r2) * (r3 * r3) := by ac_rfl
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hr3_le1 (sq_nonneg r2)
    rw [mul_one] at h1
    exact le_trans h1 hr2_le1
  refine ⟨hx, hu2_norm, hu3_norm, hu1_u2, hu1_u3, hu2_u3, hr2_le1, hr3_le1, hprod_le1, ?_⟩
  intro B
  have hy_eq : y = vecAdd (vecSmul r2 u2) (vecSmul a u1) := by
    funext i
    dsimp only [vecAdd, vecSmul, u2, y', vecSub]
    rw [← mul_assoc, mul_div_assoc, mul_one, div_self hr2_ne, one_mul', sub_add_cancel]
  have hz_eq : z = vecAdd (vecAdd (vecSmul r3 u3) (vecSmul b u1)) (vecSmul c u2) := by
    funext i
    dsimp only [vecAdd, vecSmul, u3, z', vecSub]
    rw [← mul_assoc, mul_div_assoc, mul_one, div_self hr3_ne, one_mul']
    simp only [sub_eq_add_neg]
    calc z i = z i + (b * u1 i + -(b * u1 i)) + (c * u2 i + -(c * u2 i)) := by
          rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
      _ = z i + -(b * u1 i) + -(c * u2 i) + b * u1 i + c * u2 i := by ac_rfl
  have hBeq : B.eval x y z = (r2 * r3) * B.eval u1 u2 u3 := by
    calc B.eval x y z
        = B.eval u1 (vecAdd (vecSmul r2 u2) (vecSmul a u1)) z := by
            show B.eval u1 y z = _; rw [hy_eq]
      _ = r2 * B.eval u1 u2 z := by
            rw [B.add_2, B.smul_2 r2, B.smul_2 a, B.alt_12, mul_zero, add_zero]
      _ = r2 * B.eval u1 u2 (vecAdd (vecAdd (vecSmul r3 u3) (vecSmul b u1)) (vecSmul c u2)) := by
            rw [hz_eq]
      _ = (r2 * r3) * B.eval u1 u2 u3 := by
            rw [B.add_3, B.add_3, B.smul_3 r3, B.smul_3 b, B.smul_3 c, B.alt_13, B.alt_23,
              mul_zero, mul_zero, add_zero, add_zero, ← mul_assoc]
  refine ⟨hBeq, ?_⟩
  rw [hBeq]
  have hre : (r2 * r3 * B.eval u1 u2 u3) * (r2 * r3 * B.eval u1 u2 u3) =
      ((r2 * r3) * (r2 * r3)) * (B.eval u1 u2 u3 * B.eval u1 u2 u3) := by ac_rfl
  rw [hre]
  have h := mul_le_mul_of_nonneg_right hprod_le1 (sq_nonneg (B.eval u1 u2 u3))
  rwa [one_mul'] at h

/-! ## Section 1.2: Concrete Alternating Expansion of `(B ⊗ ε)(x, x, x)` & Full Parity Law -/

/-- Concrete diagonal evaluation of `(B ⊗ ε)(x, x, x)` where `x = ∑_{i=0}^2 b_i v_i ⊗ e_i`. -/
def tensorEpsDiag {H : Type} (B : H → H → H → K) (b : Fin 3 → K) (v : Fin 3 → H) : K :=
  fsum 3 (fun i => fsum 3 (fun j => fsum 3 (fun k =>
    ofInt K (eps i j k) * (b i * b j * b k) * B (v i) (v j) (v k))))

/-- **Section 1 Exact Alternating Expansion (`paper.tex` §1, eq. (1))**:
For ANY alternating trilinear function `B` (`B(x,y,z)` changes sign on swapping slots),
`∑_{i,j,k} ε_{ijk} b_i b_j b_k B(v_i, v_j, v_k) = 6 b₀ b₁ b₂ B(v₀, v₁, v₂)`! -/
theorem tensorEpsDiag_eq_six {H : Type} (B : H → H → H → K)
    (h12 : ∀ x y z, B y x z = -(B x y z))
    (h23 : ∀ x y z, B x z y = -(B x y z))
    (b : Fin 3 → K) (v : Fin 3 → H) :
    tensorEpsDiag B b v = ofNat K 6 * b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by
  have h012 : B (v 0) (v 2) (v 1) = -(B (v 0) (v 1) (v 2)) := h23 (v 0) (v 1) (v 2)
  have h102 : B (v 1) (v 0) (v 2) = -(B (v 0) (v 1) (v 2)) := h12 (v 0) (v 1) (v 2)
  have h120 : B (v 1) (v 2) (v 0) = B (v 0) (v 1) (v 2) := by
    rw [h23, h12, neg_neg]
  have h201 : B (v 2) (v 0) (v 1) = B (v 0) (v 1) (v 2) := by
    rw [h12, h23, neg_neg]
  have h210 : B (v 2) (v 1) (v 0) = -(B (v 0) (v 1) (v 2)) := by
    rw [h23, h12, h23, neg_neg]
  unfold tensorEpsDiag
  simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one]
  -- Evaluate the 27 concrete `eps` values via `decide` / `rfl`
  have e000 : eps 0 0 0 = 0 := rfl; have e001 : eps 0 0 1 = 0 := rfl; have e002 : eps 0 0 2 = 0 := rfl
  have e010 : eps 0 1 0 = 0 := rfl; have e011 : eps 0 1 1 = 0 := rfl; have e012 : eps 0 1 2 = 1 := rfl
  have e020 : eps 0 2 0 = 0 := rfl; have e021 : eps 0 2 1 = -1 := rfl; have e022 : eps 0 2 2 = 0 := rfl
  have e100 : eps 1 0 0 = 0 := rfl; have e101 : eps 1 0 1 = 0 := rfl; have e102 : eps 1 0 2 = -1 := rfl
  have e110 : eps 1 1 0 = 0 := rfl; have e111 : eps 1 1 1 = 0 := rfl; have e112 : eps 1 1 2 = 0 := rfl
  have e120 : eps 1 2 0 = 1 := rfl; have e121 : eps 1 2 1 = 0 := rfl; have e122 : eps 1 2 2 = 0 := rfl
  have e200 : eps 2 0 0 = 0 := rfl; have e201 : eps 2 0 1 = 1 := rfl; have e202 : eps 2 0 2 = 0 := rfl
  have e210 : eps 2 1 0 = -1 := rfl; have e211 : eps 2 1 1 = 0 := rfl; have e212 : eps 2 1 2 = 0 := rfl
  have e220 : eps 2 2 0 = 0 := rfl; have e221 : eps 2 2 1 = 0 := rfl; have e222 : eps 2 2 2 = 0 := rfl
  -- Normalize `⟨0, _⟩`, `⟨1, _⟩`, `⟨2, _⟩`
  change (0 + (0 + (0 + ofInt K (eps 0 0 0) * (b 0 * b 0 * b 0) * B (v 0) (v 0) (v 0) +
      ofInt K (eps 0 0 1) * (b 0 * b 0 * b 1) * B (v 0) (v 0) (v 1) +
      ofInt K (eps 0 0 2) * (b 0 * b 0 * b 2) * B (v 0) (v 0) (v 2)) +
      (0 + ofInt K (eps 0 1 0) * (b 0 * b 1 * b 0) * B (v 0) (v 1) (v 0) +
      ofInt K (eps 0 1 1) * (b 0 * b 1 * b 1) * B (v 0) (v 1) (v 1) +
      ofInt K (eps 0 1 2) * (b 0 * b 1 * b 2) * B (v 0) (v 1) (v 2)) +
      (0 + ofInt K (eps 0 2 0) * (b 0 * b 2 * b 0) * B (v 0) (v 2) (v 0) +
      ofInt K (eps 0 2 1) * (b 0 * b 2 * b 1) * B (v 0) (v 2) (v 1) +
      ofInt K (eps 0 2 2) * (b 0 * b 2 * b 2) * B (v 0) (v 2) (v 2))) +
      (0 + (0 + ofInt K (eps 1 0 0) * (b 1 * b 0 * b 0) * B (v 1) (v 0) (v 0) +
      ofInt K (eps 1 0 1) * (b 1 * b 0 * b 1) * B (v 1) (v 0) (v 1) +
      ofInt K (eps 1 0 2) * (b 1 * b 0 * b 2) * B (v 1) (v 0) (v 2)) +
      (0 + ofInt K (eps 1 1 0) * (b 1 * b 1 * b 0) * B (v 1) (v 1) (v 0) +
      ofInt K (eps 1 1 1) * (b 1 * b 1 * b 1) * B (v 1) (v 1) (v 1) +
      ofInt K (eps 1 1 2) * (b 1 * b 1 * b 2) * B (v 1) (v 1) (v 2)) +
      (0 + ofInt K (eps 1 2 0) * (b 1 * b 2 * b 0) * B (v 1) (v 2) (v 0) +
      ofInt K (eps 1 2 1) * (b 1 * b 2 * b 1) * B (v 1) (v 2) (v 1) +
      ofInt K (eps 1 2 2) * (b 1 * b 2 * b 2) * B (v 1) (v 2) (v 2))) +
      (0 + (0 + ofInt K (eps 2 0 0) * (b 2 * b 0 * b 0) * B (v 2) (v 0) (v 0) +
      ofInt K (eps 2 0 1) * (b 2 * b 0 * b 1) * B (v 2) (v 0) (v 1) +
      ofInt K (eps 2 0 2) * (b 2 * b 0 * b 2) * B (v 2) (v 0) (v 2)) +
      (0 + ofInt K (eps 2 1 0) * (b 2 * b 1 * b 0) * B (v 2) (v 1) (v 0) +
      ofInt K (eps 2 1 1) * (b 2 * b 1 * b 1) * B (v 2) (v 1) (v 1) +
      ofInt K (eps 2 1 2) * (b 2 * b 1 * b 2) * B (v 2) (v 1) (v 2)) +
      (0 + ofInt K (eps 2 2 0) * (b 2 * b 2 * b 0) * B (v 2) (v 2) (v 0) +
      ofInt K (eps 2 2 1) * (b 2 * b 2 * b 1) * B (v 2) (v 2) (v 1) +
      ofInt K (eps 2 2 2) * (b 2 * b 2 * b 2) * B (v 2) (v 2) (v 2)))) = _
  rw [e000, e001, e002, e010, e011, e012, e020, e021, e022,
      e100, e101, e102, e110, e111, e112, e120, e121, e122,
      e200, e201, e202, e210, e211, e212, e220, e221, e222]
  simp only [ofInt_zero, ofInt_one, ofInt_neg, zero_mul, one_mul', zero_add', add_zero,
    h012, h102, h120, h201, h210, neg_mul, mul_neg, neg_neg]
  have h6 : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
  rw [h6]
  simp only [right_distrib, one_mul']
  have t1 : b 0 * b 2 * b 1 * B (v 0) (v 1) (v 2) = b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by ac_rfl
  have t2 : b 1 * b 0 * b 2 * B (v 0) (v 1) (v 2) = b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by ac_rfl
  have t3 : b 1 * b 2 * b 0 * B (v 0) (v 1) (v 2) = b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by ac_rfl
  have t4 : b 2 * b 0 * b 1 * B (v 0) (v 1) (v 2) = b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by ac_rfl
  have t5 : b 2 * b 1 * b 0 * B (v 0) (v 1) (v 2) = b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2) := by ac_rfl
  rw [t1, t2, t3, t4, t5]; ac_rfl

/-- **Section 1 Full Parity Bound & Tightness (`paper.tex` eq. (1))**:
Combines `tensorEpsDiag_eq_six` with `schmidt_parity_bound` and `schmidt_parity_tight`. -/
theorem section1_parity_bound_and_tight {H : Type} (B : H → H → H → K)
    (h12 : ∀ x y z, B y x z = -(B x y z))
    (h23 : ∀ x y z, B x z y = -(B x y z))
    (b : Fin 3 → K) (v : Fin 3 → H)
    (hnorm : b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = 1) :
    tensorEpsDiag B b v * tensorEpsDiag B b v ≤
      (ofNat K 4 / ofNat K 3) * (B (v 0) (v 1) (v 2) * B (v 0) (v 1) (v 2)) ∧
    ((b 0 * b 0 = 1 / ofNat K 3 ∧ b 1 * b 1 = 1 / ofNat K 3 ∧ b 2 * b 2 = 1 / ofNat K 3) →
      tensorEpsDiag B b v * tensorEpsDiag B b v =
        (ofNat K 4 / ofNat K 3) * (B (v 0) (v 1) (v 2) * B (v 0) (v 1) (v 2))) := by
  rw [tensorEpsDiag_eq_six B h12 h23 b v]
  have hre : (ofNat K 6 * b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2)) *
      (ofNat K 6 * b 0 * b 1 * b 2 * B (v 0) (v 1) (v 2)) =
      ((ofNat K 6 * b 0 * b 1 * b 2) * (ofNat K 6 * b 0 * b 1 * b 2)) *
      (B (v 0) (v 1) (v 2) * B (v 0) (v 1) (v 2)) := by ac_rfl
  rw [hre]
  refine ⟨mul_le_mul_of_nonneg_right (schmidt_parity_bound hnorm) (sq_nonneg _), ?_⟩
  rintro ⟨h0, h1, h2⟩
  rw [schmidt_parity_tight h0 h1 h2]

/-! ## Section 2.1: First-Order Optimality Contraction `M(T) = 2 R G` -/

/-- Exact double contraction of Levi-Civita symbols: `∑_{i,j} ε_{ijk} ε_{ijl} = 2 δ_{kl}`. -/
def epsDoubleContract (k l : Fin 3) : Int :=
  (eps 0 0 k * eps 0 0 l + eps 0 1 k * eps 0 1 l + eps 0 2 k * eps 0 2 l) +
  (eps 1 0 k * eps 1 0 l + eps 1 1 k * eps 1 1 l + eps 1 2 k * eps 1 2 l) +
  (eps 2 0 k * eps 2 0 l + eps 2 1 k * eps 2 1 l + eps 2 2 k * eps 2 2 l)

theorem eps_double_contraction_int (k l : Fin 3) :
    epsDoubleContract k l = 2 * kron3 k l := by
  revert k l; decide

private theorem kron3_self (i : Fin 3) : kron3 i i = 1 := by
  revert i; decide

private theorem nonneg_add {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add_left a hb
  rw [add_zero] at h
  exact le_trans ha h

/-- **Section 2 First-Order Optimality Contraction (`paper.tex` Lemma 2)**:
If `T` and `G` satisfy the first-order optimality identity
`∑_{a,b} ε_{abc} T_{(i,a),(j,b),l} = R ∑_m ε_{ijm} G_{(m,c),l}` for all `i, j, c, l`,
then contracting against `ε_{ijk}` gives **`M(T)_{(k,c), l} = 2 R G_{(k,c), l}`**! -/
theorem first_order_optimality_implies_M_eq_2RG
    (T : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K)
    (G : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K) (R : K)
    (hopt : ∀ i j c : Fin 3, ∀ l : Fin 3 × Fin 3,
      fsum 3 (fun a => fsum 3 (fun b => ofInt K (eps a b c) * T (i, a) (j, b) l)) =
        R * fsum 3 (fun m => ofInt K (eps i j m) * G (m, c) l)) :
    ∀ k c : Fin 3, ∀ l : Fin 3 × Fin 3,
      fsum 3 (fun i => fsum 3 (fun j => fsum 3 (fun a => fsum 3 (fun b =>
        ofInt K (E9 (i, a) (j, b) (k, c)) * T (i, a) (j, b) l)))) =
        ofNat K 2 * R * G (k, c) l := by
  intro k c l
  have hinner : ∀ i j : Fin 3,
      fsum 3 (fun a => fsum 3 (fun b =>
        ofInt K (E9 (i, a) (j, b) (k, c)) * T (i, a) (j, b) l)) =
      ofInt K (eps i j k) * (R * fsum 3 (fun m => ofInt K (eps i j m) * G (m, c) l)) := by
    intro i j
    rw [← hopt i j c l, ← fsum_mul_left]
    apply fsum_congr; intro a
    rw [← fsum_mul_left]
    apply fsum_congr; intro b
    unfold E9
    rw [ofInt_mul, mul_assoc]
  have hstep1 :
      fsum 3 (fun i => fsum 3 (fun j => fsum 3 (fun a => fsum 3 (fun b =>
        ofInt K (E9 (i, a) (j, b) (k, c)) * T (i, a) (j, b) l)))) =
      R * fsum 3 (fun m =>
        (fsum 3 (fun i => fsum 3 (fun j => ofInt K (eps i j k * eps i j m)))) * G (m, c) l) := by
    have h1 : fsum 3 (fun i => fsum 3 (fun j => fsum 3 (fun a => fsum 3 (fun b =>
        ofInt K (E9 (i, a) (j, b) (k, c)) * T (i, a) (j, b) l)))) =
      R * fsum 3 (fun i => fsum 3 (fun j => fsum 3 (fun m =>
        ofInt K (eps i j k * eps i j m) * G (m, c) l))) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro i
      rw [← fsum_mul_left]
      apply fsum_congr; intro j
      rw [hinner i j, ← mul_assoc, mul_comm (ofInt K (eps i j k)) R, mul_assoc, ← fsum_mul_left]
      congr 1
      apply fsum_congr; intro m
      rw [ofInt_mul, mul_assoc]
    rw [h1]; congr 1
    -- Swap finite sums over `i, j, m : Fin 3`
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', right_distrib]
    ac_rfl
  rw [hstep1]
  have hsum_eps : ∀ m : Fin 3,
      fsum 3 (fun i => fsum 3 (fun j => ofInt K (eps i j k * eps i j m))) =
        ofNat K 2 * ofInt K (kron3 k m) := by
    intro m
    have hfold : fsum 3 (fun i => fsum 3 (fun j => ofInt K (eps i j k * eps i j m))) =
        ofInt K (epsDoubleContract k m) := by
      unfold epsDoubleContract
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', ofInt_add]
      rfl
    rw [hfold, eps_double_contraction_int k m, ofInt_mul]; rfl
  have hcollapse :
      fsum 3 (fun m =>
        (fsum 3 (fun i => fsum 3 (fun j => ofInt K (eps i j k * eps i j m)))) * G (m, c) l) =
      ofNat K 2 * G (k, c) l := by
    have hrw : fsum 3 (fun m =>
        (fsum 3 (fun i => fsum 3 (fun j => ofInt K (eps i j k * eps i j m)))) * G (m, c) l) =
        fsum 3 (fun m => (ofNat K 2 * ofInt K (kron3 k m)) * G (m, c) l) :=
      fsum_congr (fun m => by rw [hsum_eps m])
    rw [hrw]
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
    match k with
    | ⟨0, _⟩ =>
      have k0 : kron3 0 0 = 1 := rfl; have k1 : kron3 0 1 = 0 := rfl; have k2 : kron3 0 2 = 0 := rfl
      change ofNat K 2 * ofInt K (kron3 0 0) * G (0, c) l +
        ofNat K 2 * ofInt K (kron3 0 1) * G (1, c) l +
        ofNat K 2 * ofInt K (kron3 0 2) * G (2, c) l = ofNat K 2 * G (0, c) l
      simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩ =>
      have k0 : kron3 1 0 = 0 := rfl; have k1 : kron3 1 1 = 1 := rfl; have k2 : kron3 1 2 = 0 := rfl
      change ofNat K 2 * ofInt K (kron3 1 0) * G (0, c) l +
        ofNat K 2 * ofInt K (kron3 1 1) * G (1, c) l +
        ofNat K 2 * ofInt K (kron3 1 2) * G (2, c) l = ofNat K 2 * G (1, c) l
      simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, zero_add', add_zero]
    | ⟨2, _⟩ =>
      have k0 : kron3 2 0 = 0 := rfl; have k1 : kron3 2 1 = 0 := rfl; have k2 : kron3 2 2 = 1 := rfl
      change ofNat K 2 * ofInt K (kron3 2 0) * G (0, c) l +
        ofNat K 2 * ofInt K (kron3 2 1) * G (1, c) l +
        ofNat K 2 * ofInt K (kron3 2 2) * G (2, c) l = ofNat K 2 * G (2, c) l
      simp only [k0, k1, k2, ofInt_one, ofInt_zero, mul_one, mul_zero, zero_mul, zero_add']
  rw [hcollapse]; ac_rfl

/-! ## Section 2.2: Full Two-Sided Trace-Free Diagonal Equivariance (All `H`, Not Just Rank-1) -/

/-- **Section 2 General Two-Sided Trace-Free Diagonal Equivariance (`paper.tex` Lemma 2)**:
For EVERY diagonal endomorphism `H : Fin 3 × Fin 3 → K` whose row sums and column sums vanish
(`∀ i, H(i,0) + H(i,1) + H(i,2) = 0` and `∀ a, H(0,a) + H(1,a) + H(2,a) = 0`),
`M(T_H)_{kl} = δ_{kl} H_k`! (Removes the rank-1 `r_i c_a` restriction of `M_deriv_diag_equivariant`.) -/
theorem M_deriv_general_diag_equivariant
    (H : Fin 3 × Fin 3 → K)
    (hrow : ∀ i : Fin 3, H (i, 0) + H (i, 1) + H (i, 2) = 0)
    (hcol : ∀ a : Fin 3, H (0, a) + H (1, a) + H (2, a) = 0) :
    let TH : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K :=
      fun p q l => (ofInt K (E9 p q l) / ofNat K 6) * (H p + H q + H l)
    ∀ k l : Fin 3 × Fin 3, M_field TH k l = if k = l then H k else 0 := by
  intro TH k l
  have hterm : ∀ p q : Fin 3 × Fin 3,
      ofInt K (E9 p q k) * TH p q l =
        (ofInt K (E9 p q k * E9 p q l) / ofNat K 6) * (H p + H q + H l) := by
    intro p q; dsimp only [TH]; rw [← mul_assoc, mul_div_assoc, ← ofInt_mul]
  by_cases hkl : k = l
  · subst hkl; rw [if_pos rfl]
    rcases k with ⟨i, a⟩
    have h6_ne : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
    have h4plus2 : ∀ x : K, (x + x + x + x + (x + x)) / ofNat K 6 = x := fun x => by
      have h6x : x + x + x + x + (x + x) = ofNat K 6 * x := by
        have h6 : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
        rw [h6]; simp only [right_distrib, one_mul']; ac_rfl
      rw [h6x, mul_comm, mul_div_cancel h6_ne]
    -- Key identity: for any two-sided trace-free 3×3 array, the complementary 2×2 rectangle sum = H(i0, a0)!
    have hrect_gen : ∀ (i0 i1 i2 a0 a1 a2 : Fin 3),
        H (i1, a0) + H (i1, a1) + H (i1, a2) = 0 →
        H (i2, a0) + H (i2, a1) + H (i2, a2) = 0 →
        H (i0, a0) + H (i1, a0) + H (i2, a0) = 0 →
        H (i1, a1) + H (i1, a2) + H (i2, a1) + H (i2, a2) = H (i0, a0) := by
      intro i0 i1 i2 a0 a1 a2 hr1 hr2 hc0
      have s1 : H (i1, a1) + H (i1, a2) = -(H (i1, a0)) := by
        apply add_left_cancel (c := H (i1, a0)); rw [add_neg_cancel', ← add_assoc, hr1]
      have s2 : H (i2, a1) + H (i2, a2) = -(H (i2, a0)) := by
        apply add_left_cancel (c := H (i2, a0)); rw [add_neg_cancel', ← add_assoc, hr2]
      have s3 : H (i1, a0) + H (i2, a0) = -(H (i0, a0)) := by
        apply add_left_cancel (c := H (i0, a0)); rw [add_neg_cancel', ← add_assoc, hc0]
      calc H (i1, a1) + H (i1, a2) + H (i2, a1) + H (i2, a2)
          = (H (i1, a1) + H (i1, a2)) + (H (i2, a1) + H (i2, a2)) := by ac_rfl
        _ = -(H (i1, a0)) + -(H (i2, a0)) := by rw [s1, s2]
        _ = -(H (i1, a0) + H (i2, a0)) := (neg_add _ _).symm
        _ = -(-(H (i0, a0))) := by rw [s3]
        _ = H (i0, a0) := neg_neg _
    have hfin_eval : ∀ (i0 i1 i2 a0 a1 a2 : Fin 3),
        H (i1, a0) + H (i1, a1) + H (i1, a2) = 0 →
        H (i2, a0) + H (i2, a1) + H (i2, a2) = 0 →
        H (i0, a0) + H (i1, a0) + H (i2, a0) = 0 →
        ((1 / ofNat K 6) * (H (i1, a1) + H (i2, a2) + H (i0, a0)) +
         (1 / ofNat K 6) * (H (i1, a2) + H (i2, a1) + H (i0, a0)) +
         (1 / ofNat K 6) * (H (i2, a1) + H (i1, a2) + H (i0, a0)) +
         (1 / ofNat K 6) * (H (i2, a2) + H (i1, a1) + H (i0, a0))) = H (i0, a0) := by
      intro i0 i1 i2 a0 a1 a2 hr1 hr2 hc0
      rw [← left_distrib, ← left_distrib, ← left_distrib, div_mul_eq_mul_div, one_mul']
      have hrec := hrect_gen i0 i1 i2 a0 a1 a2 hr1 hr2 hc0
      have htot : (H (i1, a1) + H (i2, a2) + H (i0, a0)) +
                  (H (i1, a2) + H (i2, a1) + H (i0, a0)) +
                  (H (i2, a1) + H (i1, a2) + H (i0, a0)) +
                  (H (i2, a2) + H (i1, a1) + H (i0, a0)) =
                  (H (i0, a0) + H (i0, a0) + H (i0, a0) + H (i0, a0)) +
                  ((H (i1, a1) + H (i1, a2) + H (i2, a1) + H (i2, a2)) +
                   (H (i1, a1) + H (i1, a2) + H (i2, a1) + H (i2, a2))) := by ac_rfl
      rw [htot, hrec]
      exact h4plus2 (H (i0, a0))
    have hreduce : M_field TH (i, a) (i, a) =
        (comp4 i a).foldl (fun acc pq => acc + (1 / ofNat K 6) * (H pq.1 + H pq.2 + H (i, a))) 0 := by
      rw [← activePairs_eq_comp4 i a]
      unfold activePairs
      rw [← foldl_filter_ite]
      unfold pairs81
      rw [foldl_flatMap_eq]
      unfold M_field
      congr 1; funext acc p
      rw [foldl_map_eq]
      congr 1; funext acc2 q
      have h01 := E9_sq_zero_or_one p q (i, a)
      rw [hterm p q]
      rcases h01 with hz | ho
      · rw [hz, ofInt_zero, zero_div, zero_mul, add_zero]
        have hfalse : ((0 : Int) == 1) = false := rfl
        rw [hfalse]; rfl
      · rw [ho, ofInt_one]
        have htrue : ((1 : Int) == 1) = true := rfl
        rw [htrue]; rfl
    rw [hreduce]; unfold comp4
    have hr_perm : ∀ j : Fin 3,
        H (j, 0) + H (j, 1) + H (j, 2) = 0 ∧
        H (j, 1) + H (j, 0) + H (j, 2) = 0 ∧
        H (j, 2) + H (j, 0) + H (j, 1) = 0 := fun j =>
      ⟨hrow j, by rw [add_comm (H (j, 1)) (H (j, 0))]; exact hrow j,
        by calc H (j, 2) + H (j, 0) + H (j, 1) = H (j, 0) + H (j, 1) + H (j, 2) := by ac_rfl
          _ = 0 := hrow j⟩
    have hc_perm : ∀ b : Fin 3,
        H (0, b) + H (1, b) + H (2, b) = 0 ∧
        H (1, b) + H (0, b) + H (2, b) = 0 ∧
        H (2, b) + H (0, b) + H (1, b) = 0 := fun b =>
      ⟨hcol b, by rw [add_comm (H (1, b)) (H (0, b))]; exact hcol b,
        by calc H (2, b) + H (0, b) + H (1, b) = H (0, b) + H (1, b) + H (2, b) := by ac_rfl
          _ = 0 := hcol b⟩
    match i, a with
    | ⟨0, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 0 1 2 0 1 2 (hr_perm 1).1 (hr_perm 2).1 (hc_perm 0).1
    | ⟨0, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 0 1 2 1 0 2 (hr_perm 1).2.1 (hr_perm 2).2.1 (hc_perm 1).1
    | ⟨0, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 0 1 2 2 0 1 (hr_perm 1).2.2 (hr_perm 2).2.2 (hc_perm 2).1
    | ⟨1, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 1 0 2 0 1 2 (hr_perm 0).1 (hr_perm 2).1 (hc_perm 0).2.1
    | ⟨1, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 1 0 2 1 0 2 (hr_perm 0).2.1 (hr_perm 2).2.1 (hc_perm 1).2.1
    | ⟨1, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 1 0 2 2 0 1 (hr_perm 0).2.2 (hr_perm 2).2.2 (hc_perm 2).2.1
    | ⟨2, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 2 0 1 0 1 2 (hr_perm 0).1 (hr_perm 1).1 (hc_perm 0).2.2
    | ⟨2, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 2 0 1 1 0 2 (hr_perm 0).2.1 (hr_perm 1).2.1 (hc_perm 1).2.2
    | ⟨2, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add']; exact hfin_eval 2 0 1 2 0 1 (hr_perm 0).2.2 (hr_perm 1).2.2 (hc_perm 2).2.2
  · rw [if_neg hkl]
    unfold M_field
    have hfold_add : ∀ (L : List (Fin 3 × Fin 3)) (init : K) (f : Fin 3 × Fin 3 → K),
        (∀ x, f x = 0) → L.foldl (fun acc x => acc + f x) init = init := by
      intro L init f hf
      induction L generalizing init with
      | nil => rfl
      | cons a tl ih => simp only [List.foldl, hf a, add_zero]; exact ih init
    have houter : ∀ (L : List (Fin 3 × Fin 3)) (init : K),
        L.foldl (fun acc r => coords9.foldl (fun acc2 s => acc2 + ofInt K (E9 r s k) * TH r s l) acc) init = init := by
      intro L init
      induction L generalizing init with
      | nil => rfl
      | cons a tl ih =>
          simp only [List.foldl]
          rw [hfold_add coords9 init _ (fun s => by
            rw [hterm a s, E9_mul_eq_zero_of_ne a s k l hkl, ofInt_zero, zero_div, zero_mul])]
          exact ih init
    exact houter coords9 0

/-! ## Section 2.3: Concrete `9×9` Gram Matrix `G`, Partial Traces `G_B`, and `H₀ = G - I ⊗ G_B / 3` -/

/-- `3×3` matrices over `K`. -/
abbrev Mat3 (K : Type) := Fin 3 → Fin 3 → K

/-- `9×9` bipartite matrices on `Fin 3 × Fin 3` over `K`. -/
abbrev Mat9 (K : Type) := (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K

def tr3 (M : Mat3 K) : K := fsum 3 (fun a => M a a)
def hsInner3 (A B : Mat3 K) : K := fsum 3 (fun a => fsum 3 (fun b => A a b * B a b))
def hsNormSq3 (A : Mat3 K) : K := hsInner3 A A

def tr9 (G : Mat9 K) : K := fsum 3 (fun i => fsum 3 (fun a => G (i, a) (i, a)))
def hsInner9 (A B : Mat9 K) : K :=
  fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b => A (i, a) (j, b) * B (i, a) (j, b)))))
def hsNormSq9 (A : Mat9 K) : K := hsInner9 A A

/-- Partial trace over first factor: `(Tr₁ G)_{a,b} = ∑_i G_{(i,a),(i,b)}`. -/
def tr1 (G : Mat9 K) : Mat3 K := fun a b => fsum 3 (fun i => G (i, a) (i, b))

/-- Partial trace over second factor: `(Tr₂ G)_{i,j} = ∑_a G_{(i,a),(j,a)}`. -/
def tr2 (G : Mat9 K) : Mat3 K := fun i j => fsum 3 (fun a => G (i, a) (j, a))

/-- `3×3` identity matrix over `K`. -/
def id3 (K : Type) [OrderedField K] : Mat3 K := fun i j => ofInt K (kron3 i j)

/-- Tensor product `I₃ ⊗ M` on `Fin 3 × Fin 3`. -/
def kronId3 (M : Mat3 K) : Mat9 K := fun r s => id3 K r.1 s.1 * M r.2 s.2

/-- Centered bipartite operator `H₀(G) = G - (1/3) (I₃ ⊗ Tr₁ G)` (`paper.tex` §2). -/
def H0OfG (G : Mat9 K) : Mat9 K :=
  fun r s => G r s - (1 / ofNat K 3) * kronId3 (tr1 G) r s

/-- Matrix subtraction on `Mat9 K`. -/
def mat9Sub (A B : Mat9 K) : Mat9 K := fun r s => A r s - B r s

/-- Full transpose `(Gᵀ)_{r,s} = G_{s,r}` on `Mat9 K`. -/
def transpose9 (G : Mat9 K) : Mat9 K := fun r s => G s r

/-- **Section 2 Concrete `H₀` Properties & Orthogonal Decomposition (`paper.tex` §2–§3)**:
For ANY `G : Mat9 K` with `Tr₂ G = I₃`:
1. `Tr(G) = 3` and `Tr(G_B) = 3`,
2. Both partial traces of `H₀ = G - (1/3) I₃ ⊗ G_B` vanish: `Tr₁(H₀) = 0` and `Tr₂(H₀) = 0`,
3. Exact Hilbert–Schmidt orthogonality `⟨H₀, (1/3) I₃ ⊗ G_B⟩_{HS} = 0`,
4. Exact variance numerator identity **`‖H₀‖_{HS}² = ‖G‖_{HS}² - ‖G_B‖_{HS}² / 3`**,
5. Lower bound **`3 ≤ ‖G_B‖_{HS}²`** directly from `Tr(G_B) = 3`! -/
theorem H0OfG_exact_properties (G : Mat9 K) (htr2 : ∀ i j : Fin 3, tr2 G i j = id3 K i j) :
    tr9 G = ofNat K 3 ∧
    tr3 (tr1 G) = ofNat K 3 ∧
    (∀ a b : Fin 3, tr1 (H0OfG G) a b = 0) ∧
    (∀ i j : Fin 3, tr2 (H0OfG G) i j = 0) ∧
    hsInner9 (H0OfG G) (fun r s => (1 / ofNat K 3) * kronId3 (tr1 G) r s) = 0 ∧
    hsNormSq9 (H0OfG G) = hsNormSq9 G - hsNormSq3 (tr1 G) / ofNat K 3 ∧
    ofNat K 3 ≤ hsNormSq3 (tr1 G) := by
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have htr9 : tr9 G = ofNat K 3 := by
    unfold tr9
    have hdiag : ∀ i : Fin 3, fsum 3 (fun a => G (i, a) (i, a)) = 1 := fun i => by
      have h := htr2 i i
      unfold tr2 id3 at h
      have hk : kron3 i i = 1 := kron3_self i
      rw [hk, ofInt_one] at h; exact h
    rw [fsum_congr hdiag, fsum_const, mul_one]
  have htrGB : tr3 (tr1 G) = ofNat K 3 := by
    rw [← htr9]; unfold tr3 tr1 tr9
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']; ac_rfl
  have htr1_H0 : ∀ a b : Fin 3, tr1 (H0OfG G) a b = 0 := by
    intro a b
    unfold tr1 H0OfG kronId3 id3
    rw [fsum_sub]
    have hconst : fsum 3 (fun i => (1 / ofNat K 3) * (ofInt K (kron3 i i) * tr1 G a b)) = tr1 G a b := by
      have h1 : ∀ i : Fin 3, (1 / ofNat K 3) * (ofInt K (kron3 i i) * tr1 G a b) =
          (1 / ofNat K 3) * tr1 G a b := fun i => by
        have hk : kron3 i i = 1 := kron3_self i
        rw [hk, ofInt_one, one_mul']
      rw [fsum_congr h1, fsum_const, ← mul_assoc, mul_div_assoc, mul_one, div_self h3_ne, one_mul']
    rw [hconst]; exact sub_self _
  have htr2_H0 : ∀ i j : Fin 3, tr2 (H0OfG G) i j = 0 := by
    intro i j
    unfold tr2 H0OfG kronId3
    rw [fsum_sub]
    have hleft : fsum 3 (fun a => G (i, a) (j, a)) = id3 K i j := htr2 i j
    have hright : fsum 3 (fun a => (1 / ofNat K 3) * (id3 K i j * tr1 G a a)) = id3 K i j := by
      have hre : ∀ a : Fin 3, (1 / ofNat K 3) * (id3 K i j * tr1 G a a) =
          ((1 / ofNat K 3) * id3 K i j) * tr1 G a a := fun a => by ac_rfl
      rw [fsum_congr hre, fsum_mul_left]
      change (1 / ofNat K 3) * id3 K i j * tr3 (tr1 G) = id3 K i j
      rw [htrGB, mul_comm ((1 / ofNat K 3) * id3 K i j), ← mul_assoc,
        mul_div_assoc, mul_one, div_self h3_ne, one_mul']
    rw [hleft, hright, sub_self]
  -- Helper: `hsInner9 X (kronId3 M) = hsInner3 (tr1 X) M`!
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
          ofInt K (kron3 i j) * fsum 3 (fun b => X (i, a) (j, b) * M a b) := by
        intro j
        rw [← fsum_mul_left]
        apply fsum_congr; intro b; ac_rfl
      rw [fsum_congr hfactor]
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
      match i with
      | ⟨0, _⟩ =>
        have k0 : kron3 0 0 = 1 := rfl; have k1 : kron3 0 1 = 0 := rfl; have k2 : kron3 0 2 = 0 := rfl
        change ofInt K (kron3 0 0) * _ + ofInt K (kron3 0 1) * _ + ofInt K (kron3 0 2) * _ = _
        rw [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, zero_mul, add_zero, add_zero]; rfl
      | ⟨1, _⟩ =>
        have k0 : kron3 1 0 = 0 := rfl; have k1 : kron3 1 1 = 1 := rfl; have k2 : kron3 1 2 = 0 := rfl
        change ofInt K (kron3 1 0) * _ + ofInt K (kron3 1 1) * _ + ofInt K (kron3 1 2) * _ = _
        rw [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, zero_mul, zero_add', add_zero]; rfl
      | ⟨2, _⟩ =>
        have k0 : kron3 2 0 = 0 := rfl; have k1 : kron3 2 1 = 0 := rfl; have k2 : kron3 2 2 = 1 := rfl
        change ofInt K (kron3 2 0) * _ + ofInt K (kron3 2 1) * _ + ofInt K (kron3 2 2) * _ = _
        rw [k0, k1, k2, ofInt_one, ofInt_zero, one_mul', zero_mul, zero_mul, zero_add', zero_add']
    have h1 : fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b =>
        X (i, a) (j, b) * (ofInt K (kron3 i j) * M a b))))) =
        fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun b => X (i, a) (i, b) * M a b))) := by
      apply fsum_congr; intro i
      apply fsum_congr; intro a
      exact hinner_ij i a
    rw [h1]
    simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add', right_distrib]
    ac_rfl
  let P : Mat9 K := fun r s => (1 / ofNat K 3) * kronId3 (tr1 G) r s
  have hinner_scale : ∀ (X : Mat9 K),
      hsInner9 X P = (1 / ofNat K 3) * hsInner3 (tr1 X) (tr1 G) := by
    intro X
    rw [← hinner_kron X (tr1 G)]
    unfold hsInner9 P
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    rw [← fsum_mul_left]
    apply fsum_congr; intro a
    rw [← fsum_mul_left]
    apply fsum_congr; intro j
    rw [← fsum_mul_left]
    apply fsum_congr; intro b
    ac_rfl
  have hortho : hsInner9 (H0OfG G) P = 0 := by
    rw [hinner_scale]
    have hz : hsInner3 (tr1 (H0OfG G)) (tr1 G) = 0 := by
      unfold hsInner3
      have h0 : ∀ a : Fin 3, fsum 3 (fun b => tr1 (H0OfG G) a b * tr1 G a b) = 0 := fun a => by
        have h0' : ∀ b : Fin 3, tr1 (H0OfG G) a b * tr1 G a b = 0 := fun b => by
          rw [htr1_H0 a b, zero_mul]
        rw [fsum_congr h0', fsum_const, mul_zero]
      rw [fsum_congr h0, fsum_const, mul_zero]
    rw [hz, mul_zero]
  have htr1_P : ∀ a b : Fin 3, tr1 P a b = tr1 G a b := by
    intro a b
    unfold tr1 P kronId3 id3
    have h1 : ∀ i : Fin 3, (1 / ofNat K 3) * (ofInt K (kron3 i i) * tr1 G a b) =
        (1 / ofNat K 3) * tr1 G a b := fun i => by
      have hk : kron3 i i = 1 := kron3_self i
      rw [hk, ofInt_one, one_mul']
    rw [fsum_congr h1, fsum_const, ← mul_assoc, mul_div_assoc, mul_one, div_self h3_ne, one_mul']; rfl
  have hnorm_P : hsNormSq9 P = hsNormSq3 (tr1 G) / ofNat K 3 := by
    unfold hsNormSq9
    rw [hinner_scale]
    have htr_eq : hsInner3 (tr1 P) (tr1 G) = hsNormSq3 (tr1 G) := by
      unfold hsNormSq3 hsInner3
      apply fsum_congr; intro a
      apply fsum_congr; intro b
      rw [htr1_P a b]
    rw [htr_eq, div_mul_eq_mul_div, one_mul']
  have hpythag : hsNormSq9 G = hsNormSq9 (H0OfG G) + hsNormSq9 P := by
    have hsplit : ∀ r s, G r s = H0OfG G r s + P r s := fun r s => by
      unfold H0OfG P; rw [sub_add_cancel]
    have hsub_add : ∀ A B : Mat9 K,
        hsNormSq9 (fun r s => A r s + B r s) =
          hsNormSq9 A + hsInner9 A B + hsInner9 A B + hsNormSq9 B := by
      intro A B
      unfold hsNormSq9 hsInner9
      have hexp : ∀ i a j b : Fin 3,
          (A (i, a) (j, b) + B (i, a) (j, b)) * (A (i, a) (j, b) + B (i, a) (j, b)) =
          A (i, a) (j, b) * A (i, a) (j, b) + A (i, a) (j, b) * B (i, a) (j, b) +
          A (i, a) (j, b) * B (i, a) (j, b) + B (i, a) (j, b) * B (i, a) (j, b) := fun i a j b => by
        rw [left_distrib, right_distrib, right_distrib, mul_comm (B (i, a) (j, b)) (A (i, a) (j, b))]
        ac_rfl
      have hcongr : fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b =>
          (A (i, a) (j, b) + B (i, a) (j, b)) * (A (i, a) (j, b) + B (i, a) (j, b)))))) =
        fsum 3 (fun i => fsum 3 (fun a => fsum 3 (fun j => fsum 3 (fun b =>
          A (i, a) (j, b) * A (i, a) (j, b) + A (i, a) (j, b) * B (i, a) (j, b) +
          A (i, a) (j, b) * B (i, a) (j, b) + B (i, a) (j, b) * B (i, a) (j, b))))) := by
        apply fsum_congr; intro i; apply fsum_congr; intro a
        apply fsum_congr; intro j; apply fsum_congr; intro b; exact hexp i a j b
      rw [hcongr]
      simp only [fsum_add]
    have hGeq : G = fun r s => H0OfG G r s + P r s := by
      funext r s; exact hsplit r s
    conv => lhs; rw [hGeq]
    rw [hsub_add, hortho, add_zero, add_zero]
  have hnorm_H0 : hsNormSq9 (H0OfG G) = hsNormSq9 G - hsNormSq3 (tr1 G) / ofNat K 3 := by
    rw [hpythag, hnorm_P, add_sub_cancel]
  have hGB_ge3 : ofNat K 3 ≤ hsNormSq3 (tr1 G) := by
    -- `hsNormSq3 (tr1 G) ≥ d₀² + d₁² + d₂²` where `d₀ + d₁ + d₂ = 3`
    have hdiag_le : tr1 G 0 0 * tr1 G 0 0 + tr1 G 1 1 * tr1 G 1 1 + tr1 G 2 2 * tr1 G 2 2 ≤
        hsNormSq3 (tr1 G) := by
      unfold hsNormSq3 hsInner3
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add']
      have hnn : (0 : K) ≤
          tr1 G 0 1 * tr1 G 0 1 + tr1 G 0 2 * tr1 G 0 2 +
          tr1 G 1 0 * tr1 G 1 0 + tr1 G 1 2 * tr1 G 1 2 +
          tr1 G 2 0 * tr1 G 2 0 + tr1 G 2 1 * tr1 G 2 1 :=
        nonneg_add (nonneg_add (nonneg_add (nonneg_add (nonneg_add
          (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
      have hre : (tr1 G 0 0 * tr1 G 0 0 + tr1 G 0 1 * tr1 G 0 1 + tr1 G 0 2 * tr1 G 0 2) +
          (tr1 G 1 0 * tr1 G 1 0 + tr1 G 1 1 * tr1 G 1 1 + tr1 G 1 2 * tr1 G 1 2) +
          (tr1 G 2 0 * tr1 G 2 0 + tr1 G 2 1 * tr1 G 2 1 + tr1 G 2 2 * tr1 G 2 2) =
          (tr1 G 0 0 * tr1 G 0 0 + tr1 G 1 1 * tr1 G 1 1 + tr1 G 2 2 * tr1 G 2 2) +
          (tr1 G 0 1 * tr1 G 0 1 + tr1 G 0 2 * tr1 G 0 2 +
           tr1 G 1 0 * tr1 G 1 0 + tr1 G 1 2 * tr1 G 1 2 +
           tr1 G 2 0 * tr1 G 2 0 + tr1 G 2 1 * tr1 G 2 1) := by ac_rfl
      change _ ≤ (tr1 G 0 0 * tr1 G 0 0 + tr1 G 0 1 * tr1 G 0 1 + tr1 G 0 2 * tr1 G 0 2) +
          (tr1 G 1 0 * tr1 G 1 0 + tr1 G 1 1 * tr1 G 1 1 + tr1 G 1 2 * tr1 G 1 2) +
          (tr1 G 2 0 * tr1 G 2 0 + tr1 G 2 1 * tr1 G 2 1 + tr1 G 2 2 * tr1 G 2 2)
      rw [hre]
      have h := add_le_add_left (tr1 G 0 0 * tr1 G 0 0 + tr1 G 1 1 * tr1 G 1 1 + tr1 G 2 2 * tr1 G 2 2) hnn
      rwa [add_zero] at h
    have htr_sum : tr1 G 0 0 + tr1 G 1 1 + tr1 G 2 2 = ofNat K 3 := by
      have h := htrGB
      unfold tr3 at h
      simp only [fsum, Fin.castSucc, Fin.last, Fin.mk_zero, Fin.mk_one, zero_add'] at h
      exact h
    exact le_trans (tr_sq_ge_three_of_tr_three htr_sum) hdiag_le
  exact ⟨htr9, htrGB, htr1_H0, htr2_H0, hortho, hnorm_H0, hGB_ge3⟩

end EndToEnd

end QutritWH

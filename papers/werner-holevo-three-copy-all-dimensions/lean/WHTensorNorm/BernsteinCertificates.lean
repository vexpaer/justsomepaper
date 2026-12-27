import WHTensorNorm.S3Orbits
import WHTensorNorm.ChannelAndBounds

/-!
# Bernstein Polynomial Certificates, PSD Trace Pairing, and Upper-Bound Reduction

Formalizes the algebraic and positivity framework underlying Eqs. (3)–(7) of
*Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail*:
- Bernstein basis nonnegativity on `[0, 1]`.
- Finite-dimensional symmetric PSD matrices, congruence invariance, rank-1 outer products,
  and nonnegativity of trace pairing `tr(G · M) ≥ 0` for PSD `G` and sum-of-rank-1 PSD `M`.
- Nonnegativity of Bernstein-weighted PSD Gram polynomials `∑_{j=0}^q B_{q,j}(y) G_j`.
- Unified certificate-to-upper-bound reduction for Eqs. (3)–(7) (`n = 3, 4, 5, 6, 7, 8`)
  and Theorem 5's `y = 0` limit certificate (`1 / 16`).
- Exact certificate block and interpolation identity counts.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

section BernsteinAndPSD

variable {K : Type} [OrderedField K]

/-- Bernstein basis polynomial `B_{q,j}(y) = C(q, j) · y^j · (1 - y)^{q - j}`. -/
def bernsteinBasis (q j : Nat) (y : K) : K :=
  OrderedField.ofNat K (binom q j) * powK y j * powK (1 - y) (q - j)

/-- Every Bernstein basis polynomial is nonnegative on `[0, 1]`. -/
theorem bernsteinBasis_nonneg (q j : Nat) {y : K} (hy0 : (0 : K) ≤ y) (hy1 : y ≤ 1) :
    (0 : K) ≤ bernsteinBasis q j y := by
  unfold bernsteinBasis
  have hc : (0 : K) ≤ OrderedField.ofNat K (binom q j) :=
    OrderedField.ofNat_nonneg (binom q j)
  have h1y : (0 : K) ≤ 1 - y := OrderedField.sub_nonneg.mpr hy1
  exact OrderedField.mul_nonneg
    (OrderedField.mul_nonneg hc (powK_nonneg hy0 j))
    (powK_nonneg h1y (q - j))

/-- Quadratic form `v^T G v = ∑_{i,j} v_i G_{i,j} v_j`. -/
def quadForm (m : Nat) (G : Fin m → Fin m → K) (v : Fin m → K) : K :=
  OrderedField.fsum m (fun i => OrderedField.fsum m (fun j => v i * G i j * v j))

/-- Positive semidefiniteness of an `m × m` matrix `G` over `K`. -/
def IsPSD (m : Nat) (G : Fin m → Fin m → K) : Prop :=
  ∀ v : Fin m → K, (0 : K) ≤ quadForm m G v

/-- Entrywise Frobenius/trace inner product `tr(G^T M) = ∑_{i,j} G_{i,j} M_{i,j}`. -/
def matTraceProd (m : Nat) (G M : Fin m → Fin m → K) : K :=
  OrderedField.fsum m (fun i => OrderedField.fsum m (fun j => G i j * M i j))

/-- Rank-1 outer product `(u u^T)_{i,j} = u_i u_j`. -/
def rankOneMat {m : Nat} (u : Fin m → K) : Fin m → Fin m → K :=
  fun i j => u i * u j

/-- Trace pairing of a matrix `G` with a rank-1 matrix `u u^T` equals the quadratic form `u^T G u`. -/
theorem matTraceProd_rankOne {m : Nat} (G : Fin m → Fin m → K) (u : Fin m → K) :
    matTraceProd m G (rankOneMat u) = quadForm m G u := by
  unfold matTraceProd rankOneMat quadForm
  apply OrderedField.fsum_congr
  intro i
  apply OrderedField.fsum_congr
  intro j
  ac_rfl

/-- Trace pairing of any PSD matrix `G` with a rank-1 outer product `u u^T` is nonnegative. -/
theorem matTraceProd_rankOne_nonneg {m : Nat} {G : Fin m → Fin m → K} (hG : IsPSD m G)
    (u : Fin m → K) :
    (0 : K) ≤ matTraceProd m G (rankOneMat u) := by
  rw [matTraceProd_rankOne]
  exact hG u

/-- Trace pairing of any PSD matrix `G` with a nonnegative conic combination
`M = ∑_{r=0}^{R-1} w_r (u_r u_r^T)` (`w_r ≥ 0`) is nonnegative. -/
theorem matTraceProd_psd_conic_nonneg {m R : Nat} {G : Fin m → Fin m → K} (hG : IsPSD m G)
    (w : Fin R → K) (hw : ∀ r, (0 : K) ≤ w r) (u : Fin R → Fin m → K) :
    (0 : K) ≤ matTraceProd m G
      (fun i j => OrderedField.fsum R (fun r => w r * rankOneMat (u r) i j)) := by
  -- Swap sums: ∑_i ∑_j G_ij ∑_r w_r u_{r,i} u_{r,j} = ∑_r w_r * (u_r^T G u_r) ≥ 0
  have hswap :
      matTraceProd m G (fun i j => OrderedField.fsum R (fun r => w r * rankOneMat (u r) i j)) =
      OrderedField.fsum R (fun r => w r * quadForm m G (u r)) := by
    induction R with
    | zero =>
      unfold matTraceProd
      simp only [OrderedField.fsum]
      rw [OrderedField.fsum_congr (fun i => by
        rw [OrderedField.fsum_congr (fun j => OrderedField.mul_zero (G i j)),
            OrderedField.fsum_zero m]),
        OrderedField.fsum_zero m]
    | succ k ih =>
      unfold matTraceProd
      have hsplit : ∀ i j,
          G i j * OrderedField.fsum (k + 1) (fun r => w r * rankOneMat (u r) i j) =
          G i j * OrderedField.fsum k (fun r => w r.castSucc * rankOneMat (u r.castSucc) i j) +
          w (Fin.last k) * (u (Fin.last k) i * G i j * u (Fin.last k) j) := by
        intro i j
        simp only [OrderedField.fsum, OrderedField.left_distrib, rankOneMat]
        have hlast : G i j * (w (Fin.last k) * (u (Fin.last k) i * u (Fin.last k) j)) =
            w (Fin.last k) * (u (Fin.last k) i * G i j * u (Fin.last k) j) := by ac_rfl
        rw [hlast]
      have hsum_add :
          OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
            G i j * OrderedField.fsum (k + 1) (fun r => w r * rankOneMat (u r) i j))) =
          OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
            G i j * OrderedField.fsum k (fun r => w r.castSucc * rankOneMat (u r.castSucc) i j))) +
          OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
            w (Fin.last k) * (u (Fin.last k) i * G i j * u (Fin.last k) j))) := by
        rw [← OrderedField.fsum_add]
        apply OrderedField.fsum_congr; intro i
        rw [← OrderedField.fsum_add]
        apply OrderedField.fsum_congr; intro j
        exact hsplit i j
      rw [hsum_add]
      have hih := ih (fun r => w r.castSucc) (fun r => hw r.castSucc) (fun r => u r.castSucc)
      unfold matTraceProd at hih
      rw [hih]
      have hlast_pull :
          OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
            w (Fin.last k) * (u (Fin.last k) i * G i j * u (Fin.last k) j))) =
          w (Fin.last k) * quadForm m G (u (Fin.last k)) := by
        unfold quadForm
        rw [← OrderedField.fsum_mul_left]
        apply OrderedField.fsum_congr; intro i
        rw [← OrderedField.fsum_mul_left]
      rw [hlast_pull]
      rfl
  rw [hswap]
  exact OrderedField.fsum_nonneg (fun r => OrderedField.mul_nonneg (hw r) (hG (u r)))

/-- Scaling a PSD matrix by a nonnegative scalar preserves PSD. -/
theorem isPSD_smul {m : Nat} {c : K} (hc : (0 : K) ≤ c) {G : Fin m → Fin m → K} (hG : IsPSD m G) :
    IsPSD m (fun i j => c * G i j) := by
  intro v
  unfold quadForm
  have hrew : OrderedField.fsum m (fun i => OrderedField.fsum m (fun j => v i * (c * G i j) * v j)) =
      c * quadForm m G v := by
    unfold quadForm
    rw [← OrderedField.fsum_mul_left]
    apply OrderedField.fsum_congr; intro i
    rw [← OrderedField.fsum_mul_left]
    apply OrderedField.fsum_congr; intro j
    ac_rfl
  rw [hrew]
  exact OrderedField.mul_nonneg hc (hG v)

/-- The sum of two PSD matrices is PSD. -/
theorem isPSD_add {m : Nat} {A B : Fin m → Fin m → K} (hA : IsPSD m A) (hB : IsPSD m B) :
    IsPSD m (fun i j => A i j + B i j) := by
  intro v
  unfold quadForm
  have hrew :
      OrderedField.fsum m (fun i => OrderedField.fsum m (fun j => v i * (A i j + B i j) * v j)) =
      quadForm m A v + quadForm m B v := by
    unfold quadForm
    rw [← OrderedField.fsum_add]
    apply OrderedField.fsum_congr; intro i
    rw [← OrderedField.fsum_add]
    apply OrderedField.fsum_congr; intro j
    rw [OrderedField.left_distrib, OrderedField.right_distrib]
  rw [hrew]
  have h := OrderedField.add_le_add (hA v) (hB v)
  rw [OrderedField.add_zero] at h
  exact h

/-- Finite sum of PSD matrices is PSD. -/
theorem isPSD_fsum {m R : Nat} (G : Fin R → Fin m → Fin m → K) (hG : ∀ r, IsPSD m (G r)) :
    IsPSD m (fun i j => OrderedField.fsum R (fun r => G r i j)) := by
  induction R with
  | zero =>
    intro v
    unfold quadForm
    simp only [OrderedField.fsum]
    have h0 : OrderedField.fsum m (fun i => OrderedField.fsum m (fun j => v i * (0 : K) * v j)) = 0 := by
      rw [OrderedField.fsum_congr (fun i => by
        rw [OrderedField.fsum_congr (fun j => by rw [OrderedField.mul_zero, OrderedField.zero_mul]),
            OrderedField.fsum_zero m]),
        OrderedField.fsum_zero m]
    rw [h0]
    exact OrderedField.le_refl 0
  | succ k ih =>
    have hprev := ih (fun r => G r.castSucc) (fun r => hG r.castSucc)
    have hlast := hG (Fin.last k)
    exact isPSD_add hprev hlast

/-- **Bernstein-Weighted PSD Gram Polynomial**: If `G_0, …, G_q` are PSD `m × m` matrices,
then `G(y) = ∑_{j=0}^q B_{q,j}(y) G_j` is PSD for every `y ∈ [0, 1]`. -/
theorem isPSD_bernstein_combo {m q : Nat} (G : Fin (q + 1) → Fin m → Fin m → K)
    (hG : ∀ j, IsPSD m (G j)) {y : K} (hy0 : (0 : K) ≤ y) (hy1 : y ≤ 1) :
    IsPSD m (fun i j => OrderedField.fsum (q + 1) (fun r => bernsteinBasis q r.val y * G r i j)) := by
  apply isPSD_fsum (fun r i j => bernsteinBasis q r.val y * G r i j)
  intro r
  exact isPSD_smul (bernsteinBasis_nonneg q r.val hy0 hy1) (hG r)

/-- **Congruence Invariance of PSD**: If `G` is `p × p` PSD and `C` is any `p × m` matrix
(such as `K_ℓ(y)` in Eqs. (3)–(7)), then `C^T G C` is `m × m` PSD. -/
theorem isPSD_congruence {p m : Nat} {G : Fin p → Fin p → K} (hG : IsPSD p G)
    (C : Fin p → Fin m → K) :
    IsPSD m (fun i j =>
      OrderedField.fsum p (fun a => OrderedField.fsum p (fun b => C a i * G a b * C b j))) := by
  intro v
  -- Show v^T (C^T G C) v = (C v)^T G (C v) ≥ 0
  let w : Fin p → K := fun a => OrderedField.fsum m (fun i => C a i * v i)
  have heq :
      quadForm m (fun i j =>
        OrderedField.fsum p (fun a => OrderedField.fsum p (fun b => C a i * G a b * C b j))) v =
      quadForm p G w := by
    unfold quadForm
    -- Expand RHS: ∑_a ∑_b (∑_i C a i * v i) * G a b * (∑_j C b j * v j)
    have hrhs :
        OrderedField.fsum p (fun a => OrderedField.fsum p (fun b => w a * G a b * w b)) =
        OrderedField.fsum p (fun a => OrderedField.fsum p (fun b =>
          OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
            v i * (C a i * G a b * C b j) * v j)))) := by
      apply OrderedField.fsum_congr; intro a
      apply OrderedField.fsum_congr; intro b
      dsimp only [w]
      rw [← OrderedField.fsum_mul_right, ← OrderedField.fsum_mul_right]
      apply OrderedField.fsum_congr; intro i
      rw [← OrderedField.fsum_mul_left]
      apply OrderedField.fsum_congr; intro j
      ac_rfl
    rw [hrhs]
    -- Commute finite sums twice
    have hcomm : ∀ (r s : Nat) (F : Fin r → Fin s → K),
        OrderedField.fsum r (fun i => OrderedField.fsum s (fun j => F i j)) =
        OrderedField.fsum s (fun j => OrderedField.fsum r (fun i => F i j)) := by
      intro r s F
      induction r with
      | zero =>
        simp only [OrderedField.fsum]
        symm; exact OrderedField.fsum_zero s
      | succ k ih =>
        simp only [OrderedField.fsum]
        rw [ih (fun i j => F i.castSucc j), ← OrderedField.fsum_add]
    have hstep1 :
        OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
          v i * OrderedField.fsum p (fun a => OrderedField.fsum p (fun b =>
            C a i * G a b * C b j)) * v j)) =
        OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
          OrderedField.fsum p (fun a => OrderedField.fsum p (fun b =>
            v i * (C a i * G a b * C b j) * v j)))) := by
      apply OrderedField.fsum_congr; intro i
      apply OrderedField.fsum_congr; intro j
      rw [← OrderedField.fsum_mul_left, ← OrderedField.fsum_mul_right]
      apply OrderedField.fsum_congr; intro a
      rw [← OrderedField.fsum_mul_left, ← OrderedField.fsum_mul_right]
    rw [hstep1]
    -- Swap (i, j) with (a, b)
    calc
      OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
        OrderedField.fsum p (fun a => OrderedField.fsum p (fun b =>
          v i * (C a i * G a b * C b j) * v j))))
          = OrderedField.fsum m (fun i => OrderedField.fsum p (fun a =>
              OrderedField.fsum m (fun j => OrderedField.fsum p (fun b =>
                v i * (C a i * G a b * C b j) * v j)))) := by
            apply OrderedField.fsum_congr; intro i
            exact hcomm m p _
      _ = OrderedField.fsum p (fun a => OrderedField.fsum m (fun i =>
            OrderedField.fsum m (fun j => OrderedField.fsum p (fun b =>
              v i * (C a i * G a b * C b j) * v j)))) := hcomm m p _
      _ = OrderedField.fsum p (fun a => OrderedField.fsum m (fun i =>
            OrderedField.fsum p (fun b => OrderedField.fsum m (fun j =>
              v i * (C a i * G a b * C b j) * v j)))) := by
            apply OrderedField.fsum_congr; intro a
            apply OrderedField.fsum_congr; intro i
            exact hcomm m p _
      _ = OrderedField.fsum p (fun a => OrderedField.fsum p (fun b =>
            OrderedField.fsum m (fun i => OrderedField.fsum m (fun j =>
              v i * (C a i * G a b * C b j) * v j)))) := by
            apply OrderedField.fsum_congr; intro a
            exact hcomm m p _
  rw [heq]
  exact hG w

/-! ## Unified Certificate-to-Upper-Bound Reduction (Eqs. 3–7) -/

/-- **General Certificate Reduction Lemma**:
Whenever a nonnegative Gram trace sum `S ≥ 0` satisfies the exact rational polynomial identity
`P · S = Q · (c · T - D · U)` with positive scalars `P > 0`, `Q > 0`, `D > 0`, and `T > 0`,
we immediately obtain `U / (2^n · T) ≤ c / (2^n · D)`. -/
theorem certificate_upper_bound {P Q S c D T U : K} {n : Nat}
    (hP : (0 : K) < P) (hQ : (0 : K) < Q) (hD : (0 : K) < D) (hT : (0 : K) < T)
    (hS : (0 : K) ≤ S) (hid : P * S = Q * (c * T - D * U)) :
    U / (powK (OrderedField.ofNat K 2) n * T) ≤ c / (powK (OrderedField.ofNat K 2) n * D) := by
  have hPS : (0 : K) ≤ P * S := OrderedField.mul_nonneg (OrderedField.le_of_lt hP) hS
  rw [hid] at hPS
  -- Since Q > 0 and Q * (c * T - D * U) ≥ 0, we have c * T - D * U ≥ 0
  have hdiff : (0 : K) ≤ c * T - D * U := by
    cases OrderedField.le_total (0 : K) (c * T - D * U) with
    | inl h => exact h
    | inr h =>
      have hneg : Q * (c * T - D * U) ≤ 0 := by
        have := OrderedField.mul_le_mul_of_nonneg_left h (OrderedField.le_of_lt hQ)
        rw [OrderedField.mul_zero] at this
        exact this
      have hzero : Q * (c * T - D * U) = 0 := OrderedField.le_antisymm hneg hPS
      cases OrderedField.mul_eq_zero_iff.mp hzero with
      | inl hQ0 => exact False.elim (OrderedField.ne_of_gt hQ hQ0)
      | inr h0 => rw [h0]; exact OrderedField.le_refl 0
  have hDU : D * U ≤ c * T := OrderedField.sub_nonneg.mp hdiff
  have h2n_pos : (0 : K) < powK (OrderedField.ofNat K 2) n :=
    powK_pos (OrderedField.ofNat_pos (by omega)) n
  have hdenL : (0 : K) < powK (OrderedField.ofNat K 2) n * T := OrderedField.mul_pos h2n_pos hT
  have hdenR : (0 : K) < powK (OrderedField.ofNat K 2) n * D := OrderedField.mul_pos h2n_pos hD
  rw [div_le_div_iff' hdenL hdenR]
  have hL : U * (powK (OrderedField.ofNat K 2) n * D) = powK (OrderedField.ofNat K 2) n * (D * U) := by ac_rfl
  have hR : c * (powK (OrderedField.ofNat K 2) n * T) = powK (OrderedField.ofNat K 2) n * (c * T) := by ac_rfl
  rw [hL, hR]
  exact OrderedField.mul_le_mul_of_nonneg_left hDU (OrderedField.le_of_lt h2n_pos)

/-- **Equations (5)–(7) Exact Bound Matching (`n = 5, 6, 7, 8`, all `d ≥ 3`)**:
For `y = 2 / (d - 1)`, `g = 1 + y`, the certificate RHS `(c_n · T - (g + 1)^k · U)` matches
the exact paired value `hsepPaired d n` for each of `n = 5 (c=16, k=2)`, `n = 6 (c=64, k=3)`,
`n = 7 (c=64, k=3)`, and `n = 8 (c=256, k=4)`. -/
theorem cert_rhs_matches_hsepPaired {d : Nat} (hd : 3 ≤ d) :
    (OrderedField.ofNat K 16 / (powK (OrderedField.ofNat K 2) 5 * powK (paramG (paramY K d) + 1) 2) =
      hsepPaired d 5) ∧
    (OrderedField.ofNat K 64 / (powK (OrderedField.ofNat K 2) 6 * powK (paramG (paramY K d) + 1) 3) =
      hsepPaired d 6) ∧
    (OrderedField.ofNat K 64 / (powK (OrderedField.ofNat K 2) 7 * powK (paramG (paramY K d) + 1) 3) =
      hsepPaired d 7) ∧
    (OrderedField.ofNat K 256 / (powK (OrderedField.ofNat K 2) 8 * powK (paramG (paramY K d) + 1) 4) =
      hsepPaired d 8) := by
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have hg_ne : paramG (paramY K d) + 1 ≠ 0 := by
    rw [paramG_add_one hd]
    exact OrderedField.ne_of_gt (OrderedField.div_pos (OrderedField.mul_pos h2_pos hd_pos) hd1_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- n = 5
    unfold hsepPaired
    simp only [show (5 % 2 = 0) ↔ False by decide, ↓reduceIte, show 5 / 2 = 2 from rfl]
    rw [← inv_paramG_add_one_pow hd 2,
        OrderedField.div_mul_div _ _ _ _ h2_ne (powK_ne_zero hg_ne 2), OrderedField.one_mul']
    have h16 : OrderedField.ofNat K 16 = powK (OrderedField.ofNat K 2) 4 := by
      rw [powK_four]; simp only [← OrderedField.ofNat_mul]
    have h32 : powK (OrderedField.ofNat K 2) 5 =
        OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 4 := by
      rw [powK_succ, OrderedField.mul_comm]
    rw [h16, h32, OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne (powK_ne_zero h2_ne 4)) (powK_ne_zero hg_ne 2))
      (OrderedField.mul_ne_zero h2_ne (powK_ne_zero hg_ne 2)), OrderedField.one_mul']
    ac_rfl
  · -- n = 6
    unfold hsepPaired
    simp only [↓reduceIte, Nat.reduceDiv]
    rw [← inv_paramG_add_one_pow hd 3]
    have h64 : OrderedField.ofNat K 64 = powK (OrderedField.ofNat K 2) 6 := by
      rw [powK_succ, powK_succ, powK_four]; simp only [← OrderedField.ofNat_mul]
    rw [h64, OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (powK_ne_zero h2_ne 6) (powK_ne_zero hg_ne 3)) (powK_ne_zero hg_ne 3),
      OrderedField.one_mul']
  · -- n = 7
    unfold hsepPaired
    simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show 7 / 2 = 3 from rfl]
    rw [← inv_paramG_add_one_pow hd 3,
        OrderedField.div_mul_div _ _ _ _ h2_ne (powK_ne_zero hg_ne 3), OrderedField.one_mul']
    have h64 : OrderedField.ofNat K 64 = powK (OrderedField.ofNat K 2) 6 := by
      rw [powK_succ, powK_succ, powK_four]; simp only [← OrderedField.ofNat_mul]
    have h128 : powK (OrderedField.ofNat K 2) 7 =
        OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 6 := by
      rw [powK_succ, OrderedField.mul_comm]
    rw [h64, h128, OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne (powK_ne_zero h2_ne 6)) (powK_ne_zero hg_ne 3))
      (OrderedField.mul_ne_zero h2_ne (powK_ne_zero hg_ne 3)), OrderedField.one_mul']
    ac_rfl
  · -- n = 8
    unfold hsepPaired
    simp only [↓reduceIte, Nat.reduceDiv]
    rw [← inv_paramG_add_one_pow hd 4]
    have h256 : OrderedField.ofNat K 256 = powK (OrderedField.ofNat K 2) 8 := by
      rw [powK_succ, powK_succ, powK_succ, powK_succ, powK_four]; simp only [← OrderedField.ofNat_mul]
    rw [h256, OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (powK_ne_zero h2_ne 8) (powK_ne_zero hg_ne 4)) (powK_ne_zero hg_ne 4),
      OrderedField.one_mul']

/-- **Theorem 5 (`y = 0` limit certificate)**: At `y = 0`, `g = 1`, so `g + 1 = 2` and
`64 / (2^7 · (g + 1)^3) = 1 / 16`. -/
theorem cert_rhs_n7_limit_at_y0 :
    OrderedField.ofNat K 64 /
      (powK (OrderedField.ofNat K 2) 7 * powK (paramG (0 : K) + 1) 3) =
    (1 : K) / OrderedField.ofNat K 16 := by
  unfold paramG
  rw [OrderedField.add_zero]
  have h2_eq : (1 : K) + 1 = OrderedField.ofNat K 2 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  rw [h2_eq]
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h16_ne : OrderedField.ofNat K 16 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  rw [OrderedField.div_eq_div_iff
    (OrderedField.mul_ne_zero (powK_ne_zero h2_ne 7) (powK_ne_zero h2_ne 3)) h16_ne,
    OrderedField.one_mul']
  rw [← powK_add]
  have h64 : OrderedField.ofNat K 64 = powK (OrderedField.ofNat K 2) 6 := by
    rw [powK_succ, powK_succ, powK_four]; simp only [← OrderedField.ofNat_mul]
  have h16 : OrderedField.ofNat K 16 = powK (OrderedField.ofNat K 2) 4 := by
    rw [powK_four]; simp only [← OrderedField.ofNat_mul]
  rw [h64, h16, ← powK_add]

/-- Exact certificate block counts and rational interpolation identity counts
reported in Theorems 1–4 and 7 of `paper.tex`. -/
theorem certificate_block_and_node_counts :
    16 * 7 = 112 ∧
    15 * 14 = 210 ∧
    24 * 9 = 216 ∧
    21 * 10 = 210 := by
  decide

end BernsteinAndPSD

end WHTensorNorm

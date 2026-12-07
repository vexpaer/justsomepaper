/-
  OddMoments/EulerAndRefTemp.lean
  Theorem 5: Euler-Scaling Sign Obstruction & Unconditional Reference-Temperature
  Global Strict Hyperbolicity for ALL Odd Moment Orders M = 2n - 1 ≥ 3 (n ≥ 2).

  Proves:
  1. **Theorem 5a (Euler-Scaling Sign Obstruction)**:
     For ANY n ≥ 2 and ANY positive, density-homogeneous (degree 1 in α), velocity-scaling
     covariant (degree 2n in γ) pure Schur margin Φ(σ₀, ..., σ_{n-1}) > 0, its Euler
     identities ∑ σ_j g_j = Φ and ∑ (2j) σ_j g_j = 2n Φ force
       ∑_{j=0}^{n-2} (2n - 2 - 2j) σ_j g_j = -2 Φ < 0,
     hence AT LEAST ONE lower Schur sensitivity g_j = ∂Φ/∂σ_j (j ≤ n - 2) MUST be strictly negative.
  2. **Theorem 5b (Unconditional Global Strict Hyperbolicity of the Reference-Temperature Closure)**:
     For ANY n ≥ 2, ANY reference temperature θ₀ > 0, and ANY realizable moment state
     parametrized by its Jacobi three-term recurrence coefficients (a_k : F) and (b_k > 0 : F)
     (which exist for EVERY strictly positive-definite Hankel matrix H_{n-1} ≻ 0), the
     reference-temperature closure D(U) = n θ₀ σ_{n-1,n-1}(U) yields characteristic polynomial
       P_ref(x) = p_n(x)² - n θ₀ p_{n-1}(x)²
     with **2n strictly ordered, pairwise distinct real roots** on the ENTIRE realizability interior!

  100% pure Lean 4.36.0 (zero Mathlib, zero sorry, core axioms only).
-/
import OddMoments.OrderedField
import OddMoments.HermiteCD

namespace OddMoments

section EulerObstruction

variable {F : Type} [OrdField F]

/-- **Theorem 5a (Euler-Scaling Sign Obstruction)**:
    For EVERY `n ≥ 2`, EVERY positive Schur vector `σ : Fin n → F` (`σ j > 0`),
    EVERY positive margin value `Φ > 0`, and EVERY gradient vector `g : Fin n → F`
    satisfying the two exact affine-covariance Euler identities:
    - Density homogeneity (degree `1` in `α`): `∑_{j=0}^{n-1} σ_j g_j = Φ`,
    - Velocity scaling (degree `2n` in `γ`): `∑_{j=0}^{n-1} (2j) σ_j g_j = 2n Φ`,
    there MUST exist a strictly lower Schur index `j : Fin n` with `j.val ≤ n - 2` and `g j < 0`! -/
theorem theorem5a_euler_scaling_sign_obstruction
    {n : Nat} (hn : 2 ≤ n)
    (sigma g : Fin n → F) (Phi : F)
    (hsigma : ∀ j, 0 < sigma j) (hPhi : 0 < Phi)
    (heuler_alpha : sumFin n (fun j => sigma j * g j) = Phi)
    (heuler_gamma : sumFin n (fun j => natCast (2 * j.val) * (sigma j * g j)) = natCast (2 * n) * Phi) :
    ∃ j : Fin n, j.val ≤ n - 2 ∧ g j < 0 := by
  -- Subtract (2n - 2) * heuler_alpha from heuler_gamma, negated:
  -- ∑_{j=0}^{n-1} (2n - 2 - 2j) σ_j g_j = (2n - 2) Φ - 2n Φ = -2 Φ < 0!
  -- And the j = n - 1 term has weight 2n - 2 - 2(n-1) = 0!
  have hsum_neg : sumFin n (fun j => natCast (2 * (n - 1) - 2 * j.val) * (sigma j * g j)) = -(2 * Phi) := by
    have hcoeff : ∀ j : Fin n,
        natCast (2 * (n - 1) - 2 * j.val) * (sigma j * g j) =
        natCast (2 * (n - 1)) * (sigma j * g j) - natCast (2 * j.val) * (sigma j * g j) := by
      intro j
      have hadd : (2 * (n - 1) - 2 * j.val) + 2 * j.val = 2 * (n - 1) := by omega
      have hF : (natCast (2 * (n - 1) - 2 * j.val) : F) + natCast (2 * j.val) = natCast (2 * (n - 1)) := by
        rw [← natCast_add, hadd]
      have hsub : (natCast (2 * (n - 1) - 2 * j.val) : F) =
          natCast (2 * (n - 1)) - natCast (2 * j.val) := by
        have h1 := congrArg (· + -(natCast (2 * j.val) : F)) hF
        rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', ← OrdField.sub_eq_add_neg] at h1
        exact h1
      rw [hsub, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, right_distrib', neg_mul']
    rw [sumFin_congr hcoeff]
    have hsum_sub : ∀ (m : Nat) (f1 f2 : Fin m → F),
        sumFin m (fun i => f1 i - f2 i) = sumFin m f1 - sumFin m f2 := by
      intro m f1 f2
      induction m with
      | zero => simp [sumFin, OrdField.sub_eq_add_neg, neg_zero', add_zero']
      | succ m ih =>
          rw [sumFin, sumFin, sumFin, ih (fun i => f1 i.castSucc) (fun i => f2 i.castSucc)]
          simp only [OrdField.sub_eq_add_neg, neg_add']; ac_rfl
    rw [hsum_sub, sumFin_mul_left, heuler_alpha, heuler_gamma]
    -- (2*(n-1)) * Phi - (2*n) * Phi = -(2 * Phi)
    have h2n : (natCast (2 * n) : F) = natCast (2 * (n - 1)) + 2 := by
      have h : 2 * n = 2 * (n - 1) + 2 := by omega
      rw [h, natCast_add]; rfl
    rw [h2n, right_distrib', OrdField.sub_eq_add_neg, neg_add']
    have k : natCast (2 * (n - 1)) * Phi + -(natCast (2 * (n - 1)) * Phi) = 0 :=
      OrdField.add_neg_cancel _
    calc natCast (2 * (n - 1)) * Phi + (-(natCast (2 * (n - 1)) * Phi) + -(2 * Phi))
        = (natCast (2 * (n - 1)) * Phi + -(natCast (2 * (n - 1)) * Phi)) + -(2 * Phi) := by ac_rfl
      _ = -(2 * Phi) := by rw [k, OrdField.zero_add]
  -- If g j ≥ 0 for all j ≤ n - 2, then every term in the sum is ≥ 0, contradicting -(2 * Phi) < 0!
  by_cases hex : ∃ j : Fin n, j.val ≤ n - 2 ∧ g j < 0
  · exact hex
  · exfalso
    have hall : ∀ j : Fin n, 0 ≤ natCast (2 * (n - 1) - 2 * j.val) * (sigma j * g j) := by
      intro j
      by_cases hlast : j.val = n - 1
      · have h0 : 2 * (n - 1) - 2 * j.val = 0 := by omega
        rw [h0, natCast_zero, zero_mul']; exact le_refl' 0
      · have hle : j.val ≤ n - 2 := by omega
        have hgnn : 0 ≤ g j := by
          rcases OrdField.lt_total (g j) 0 with hlt | heq | hgt
          · exact absurd ⟨j, hle, hlt⟩ hex
          · rw [heq]; exact le_refl' 0
          · exact le_of_lt' hgt
        have hw : (0 : F) ≤ natCast (2 * (n - 1) - 2 * j.val) :=
          le_of_lt' (natCast_pos (by omega : 0 < 2 * (n - 1) - 2 * j.val))
        exact mul_nonneg' hw (mul_nonneg' (le_of_lt' (hsigma j)) hgnn)
    have hnn := sumFin_nonneg hall
    rw [hsum_neg] at hnn
    have hneg : -(2 * Phi) < 0 := neg_neg_of_pos' (OrdField.mul_pos (pos_of_natCast_succ 1) hPhi)
    exact OrdField.lt_irrefl (0 : F) (lt_of_le_of_lt' hnn hneg)

end EulerObstruction

-- ============================================================================
-- Theorem 5b: General Jacobi Orthogonal Polynomials & Reference-Temperature Closure
-- ============================================================================

section RefTempClosure

variable {F : Type} [OrdField F]

/-- General monic orthogonal polynomials generated by arbitrary Jacobi recurrence
    coefficients `(a : Nat → F)` and `(b : Nat → F)` (`b_k > 0` for `k ≥ 1`):
    `p_0 = 1`, `p_1 = x - a_0`, `p_{k+2} = (x - a_{k+1}) p_{k+1} - b_{k+1} p_k`. -/
def jacobiPoly (a b : Nat → F) : Nat → Poly F
  | 0 => [1]
  | 1 => [-(a 0), 1]
  | k + 2 =>
      polySub (polyMul [-(a (k + 1)), 1] (jacobiPoly a b (k + 1)))
              (polyScale (b (k + 1)) (jacobiPoly a b k))

theorem eval_jacobiPoly_0 (a b : Nat → F) (x : F) :
    evalPoly (jacobiPoly a b 0) x = 1 := evalPoly_const 1 x

theorem eval_jacobiPoly_1 (a b : Nat → F) (x : F) :
    evalPoly (jacobiPoly a b 1) x = x - a 0 := by
  simp only [jacobiPoly, evalPoly, mul_zero', add_zero', mul_one', OrdField.sub_eq_add_neg]
  exact OrdField.add_comm _ _

theorem eval_jacobiPoly_succ2 (a b : Nat → F) (k : Nat) (x : F) :
    evalPoly (jacobiPoly a b (k + 2)) x =
      (x - a (k + 1)) * evalPoly (jacobiPoly a b (k + 1)) x -
      b (k + 1) * evalPoly (jacobiPoly a b k) x := by
  change evalPoly (polySub (polyMul [-(a (k + 1)), 1] (jacobiPoly a b (k + 1)))
    (polyScale (b (k + 1)) (jacobiPoly a b k))) x = _
  rw [evalPoly_sub, evalPoly_mul, evalPoly_scale]
  congr 1; congr 1
  simp only [evalPoly, mul_zero', add_zero', mul_one', OrdField.sub_eq_add_neg]
  exact OrdField.add_comm _ _

/-- Length bound `(jacobiPoly a b k).length ≤ k + 1`. -/
theorem length_jacobiPoly_le (a b : Nat → F) : ∀ k : Nat, (jacobiPoly a b k).length ≤ k + 1
  | 0 => Nat.le_refl 1
  | 1 => Nat.le_refl 2
  | k + 2 => by
      change (polySub (polyMul [-(a (k + 1)), 1] (jacobiPoly a b (k + 1)))
        (polyScale (b (k + 1)) (jacobiPoly a b k))).length ≤ k + 3
      have h1 := length_polySub_le (polyMul [-(a (k + 1)), 1] (jacobiPoly a b (k + 1)))
        (polyScale (b (k + 1)) (jacobiPoly a b k))
      have h2 : (polyMul [-(a (k + 1)), 1] (jacobiPoly a b (k + 1))).length ≤ max ((jacobiPoly a b (k + 1)).length + 1) 2 := by
        have hlin : ∀ (c : F) (p : Poly F), (polyMul [c, 1] p).length ≤ max (p.length + 1) 2 := by
          intro c p
          change (polyAdd (polyScale c p) (0 :: polyAdd (polyScale 1 p) (0 :: []))).length ≤ max (p.length + 1) 2
          have ha := length_polyAdd_le (polyScale c p) (0 :: polyAdd (polyScale 1 p) (0 :: []))
          have hb : (polyScale c p).length = p.length := length_polyScale c p
          have hc := length_polyAdd_le (polyScale (1 : F) p) [0]
          have hd : (polyScale (1 : F) p).length = p.length := length_polyScale 1 p
          simp only [List.length_cons, List.length_nil] at ha hc ⊢
          omega
        exact hlin (-(a (k + 1))) (jacobiPoly a b (k + 1))
      have h3 : (polyScale (b (k + 1)) (jacobiPoly a b k)).length = (jacobiPoly a b k).length :=
        length_polyScale _ _
      have ih1 := length_jacobiPoly_le a b (k + 1)
      have ih0 := length_jacobiPoly_le a b k
      omega

/-- Every `jacobiPoly a b n` is monic of degree `n`: `evalPoly (jacobiPoly a b n) x = x^n + evalPoly q x`
    with `q.length = n`. -/
theorem jacobiPoly_monic_decomp (a b : Nat → F) : ∀ n : Nat,
    ∃ q : Poly F, q.length = n ∧ ∀ x : F, evalPoly (jacobiPoly a b n) x = powF x n + evalPoly q x
  | 0 => ⟨[], rfl, fun x => by simp [eval_jacobiPoly_0, evalPoly, powF, add_zero']⟩
  | 1 => ⟨[-(a 0)], rfl, fun x => by
      rw [eval_jacobiPoly_1, powF, powF, mul_one', OrdField.sub_eq_add_neg]
      simp [evalPoly, mul_zero', add_zero']⟩
  | k + 2 => by
      rcases jacobiPoly_monic_decomp a b (k + 1) with ⟨q1, hq1_len, hq1_ev⟩

      let q : Poly F :=
        polySub (polySub (shiftX 1 q1) (polyScale (a (k + 1)) (jacobiPoly a b (k + 1))))
                (polyScale (b (k + 1)) (jacobiPoly a b k))
      have hq_le : q.length ≤ k + 2 := by
        unfold q
        have h1 := length_polySub_le (polySub (shiftX 1 q1) (polyScale (a (k + 1)) (jacobiPoly a b (k + 1))))
          (polyScale (b (k + 1)) (jacobiPoly a b k))
        have h2 := length_polySub_le (shiftX 1 q1) (polyScale (a (k + 1)) (jacobiPoly a b (k + 1)))
        have h3 : (shiftX 1 q1).length = 1 + q1.length := length_shiftX 1 q1
        have h4 : (polyScale (a (k + 1)) (jacobiPoly a b (k + 1))).length = (jacobiPoly a b (k + 1)).length :=
          length_polyScale _ _
        have h5 : (polyScale (b (k + 1)) (jacobiPoly a b k)).length = (jacobiPoly a b k).length :=
          length_polyScale _ _
        have hl1 := length_jacobiPoly_le a b (k + 1)
        have hl0 := length_jacobiPoly_le a b k
        omega
      refine ⟨normalizeLen q (k + 2), length_normalizeLen q (k + 2) hq_le, fun x => ?_⟩
      rw [evalPoly_normalizeLen, eval_jacobiPoly_succ2]
      unfold q
      rw [evalPoly_sub, evalPoly_sub, evalPoly_shiftX, evalPoly_scale, evalPoly_scale]
      have hstep : (x - a (k + 1)) * evalPoly (jacobiPoly a b (k + 1)) x =
          powF x (k + 2) + (powF x 1 * evalPoly q1 x - a (k + 1) * evalPoly (jacobiPoly a b (k + 1)) x) := by
        rw [OrdField.sub_eq_add_neg, right_distrib', neg_mul', hq1_ev x, OrdField.left_distrib,
            OrdField.sub_eq_add_neg]
        have hx1 : powF x 1 = x := by simp [powF, mul_one']
        have hx2 : powF x (k + 2) = x * powF x (k + 1) := rfl
        rw [hx1, hx2, ← hq1_ev x]; ac_rfl
      rw [hstep]; simp only [OrdField.sub_eq_add_neg]; ac_rfl

/-- Adjacent Jacobi orthogonal polynomials have NO common root when all `b_j > 0` (`j ≥ 1`). -/
theorem jacobiPoly_no_common_root (a b : Nat → F) (hb : ∀ j, 1 ≤ j → 0 < b j) :
    ∀ (n : Nat) (r : F),
      evalPoly (jacobiPoly a b (n + 1)) r = 0 → evalPoly (jacobiPoly a b n) r ≠ 0 := by
  intro n
  induction n with
  | zero =>
      intro r _ h0
      rw [eval_jacobiPoly_0] at h0
      exact ne_of_gt' OrdField.zero_lt_one h0
  | succ n ih =>
      intro r hr1 hr0
      have hrec := eval_jacobiPoly_succ2 a b n r
      rw [hr1, hr0, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add] at hrec
      have hb_pos : 0 < b (n + 1) := hb (n + 1) (by omega)
      have hprev0 : evalPoly (jacobiPoly a b n) r = 0 := by
        have h1 := congrArg (fun z => -(OrdField.inv (b (n + 1)) * z)) hrec.symm
        rw [mul_zero', neg_zero', mul_neg', neg_neg', ← OrdField.mul_assoc,
            OrdField.mul_comm (OrdField.inv (b (n + 1))),
            OrdField.mul_inv_cancel (ne_of_gt' hb_pos), OrdField.one_mul] at h1
        exact h1
      exact ih r hr0 hprev0

/-- Reference-temperature closure characteristic polynomial
    `P_ref(a, b, n, θ₀; x) = p_n(x)² - n θ₀ p_{n-1}(x)²`. -/
def P_ref (a b : Nat → F) (n : Nat) (theta0 : F) : Poly F :=
  polySub (polyMul (jacobiPoly a b n) (jacobiPoly a b n))
          (polyScale (natCast n * theta0) (polyMul (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1))))

theorem eval_P_ref (a b : Nat → F) (n : Nat) (theta0 x : F) :
    evalPoly (P_ref a b n theta0) x =
      evalPoly (jacobiPoly a b n) x * evalPoly (jacobiPoly a b n) x -
      natCast n * theta0 * (evalPoly (jacobiPoly a b (n - 1)) x * evalPoly (jacobiPoly a b (n - 1)) x) := by
  unfold P_ref
  rw [evalPoly_sub, evalPoly_mul, evalPoly_scale, evalPoly_mul]

/-- Monic degree-`2n` decomposition of `P_ref a b n theta0`. -/
theorem P_ref_monic_decomp (a b : Nat → F) {n : Nat} (hn : 2 ≤ n) (theta0 : F) :
    ∃ q : Poly F, q.length = 2 * n ∧
      ∀ x : F, evalPoly (P_ref a b n theta0) x = powF x (2 * n) + evalPoly q x := by
  rcases jacobiPoly_monic_decomp a b n with ⟨qn, hqn_len, hqn_ev⟩
  let p_low : Poly F :=
    polySub (polyAdd (polyScale 2 (shiftX n qn)) (polyMul qn qn))
            (polyScale (natCast n * theta0) (polyMul (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1))))
  have hplen : p_low.length ≤ 2 * n := by
    unfold p_low
    have h1 := length_polySub_le (polyAdd (polyScale (2 : F) (shiftX n qn)) (polyMul qn qn))
      (polyScale (natCast n * theta0) (polyMul (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1))))
    have h2 := length_polyAdd_le (polyScale (2 : F) (shiftX n qn)) (polyMul qn qn)
    have h3 : (polyScale (2 : F) (shiftX n qn)).length = n + qn.length := by
      rw [length_polyScale, length_shiftX]
    have h4 := length_polyMul_le qn qn
    have h5 : (polyScale (natCast n * theta0) (polyMul (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1)))).length =
        (polyMul (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1))).length := length_polyScale _ _
    have h6 := length_polyMul_le (jacobiPoly a b (n - 1)) (jacobiPoly a b (n - 1))
    have h7 := length_jacobiPoly_le a b (n - 1)
    omega
  refine ⟨normalizeLen p_low (2 * n), length_normalizeLen p_low (2 * n) hplen, fun x => ?_⟩
  rw [evalPoly_normalizeLen, eval_P_ref, hqn_ev x]
  unfold p_low
  rw [evalPoly_sub, evalPoly_add, evalPoly_scale, evalPoly_shiftX, evalPoly_mul, evalPoly_scale, evalPoly_mul]
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have hsq : (powF x n + evalPoly qn x) * (powF x n + evalPoly qn x) =
      powF x (2 * n) + (2 * (powF x n * evalPoly qn x) + evalPoly qn x * evalPoly qn x) := by
    have h2n : powF x (2 * n) = powF x n * powF x n := by rw [show 2 * n = n + n by omega, powF_add]
    rw [h2n, h2]; simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul]
    rw [OrdField.mul_comm (evalPoly qn x) (powF x n)]; ac_rfl
  rw [hsq, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.add_assoc]

end RefTempClosure

section RefTempIVT

variable {F : Type} [IVTOrdField F]

/-- **General Jacobi Root-Interlacing Theorem**:
    For EVERY Jacobi recurrence `(a : Nat → F)` and `(b : Nat → F)` with `b_j > 0` (`j ≥ 1`),
    and EVERY `n : Nat`, `jacobiPoly a b (n + 1)` has `n + 1` strictly ordered real roots `r`
    and `jacobiPoly a b n` has `n` strictly ordered real roots `s` that strictly interlace `r`:
    `r_0 < s_0 < r_1 < ... < s_{n-1} < r_n`! -/
theorem jacobiPoly_interlacing_roots (a b : Nat → F) (hb : ∀ j, 1 ≤ j → 0 < b j) :
    ∀ n : Nat,
      ∃ (r : Fin (n + 1) → F) (s : Fin n → F),
        (∀ i j : Fin (n + 1), i.val < j.val → r i < r j) ∧
        (∀ i : Fin (n + 1), evalPoly (jacobiPoly a b (n + 1)) (r i) = 0) ∧
        (∀ i j : Fin n, i.val < j.val → s i < s j) ∧
        (∀ i : Fin n, evalPoly (jacobiPoly a b n) (s i) = 0) ∧
        (∀ i : Fin n, r ⟨i.val, by omega⟩ < s i ∧ s i < r ⟨i.val + 1, by omega⟩) := by
  intro n
  induction n with
  | zero =>
      refine ⟨fun _ => a 0, fun i => absurd i.isLt (by omega),
        fun i j hij => by omega,
        fun i => by rw [eval_jacobiPoly_1, OrdField.sub_eq_add_neg, OrdField.add_neg_cancel],
        fun i => absurd i.isLt (by omega),
        fun i => absurd i.isLt (by omega),
        fun i => absurd i.isLt (by omega)⟩
  | succ n ih =>
      rcases ih with ⟨r, s, hr_inc, hr_zero, hs_inc, hs_zero, hinter⟩
      -- p_{n+2}(r_i) = -b_{n+1} * p_n(r_i), and p_n(r_i) alternates in sign because
      -- p_n is monic of degree n with roots s_0 < ... < s_{n-1} interlacing r_0 < ... < r_n!
      rcases jacobiPoly_monic_decomp a b n with ⟨qn, hqn_len, hqn_ev⟩
      have hpn_fac : ∀ x : F, evalPoly (jacobiPoly a b n) x = prodFin n (fun j => x - s j) := fun x => by
        rw [hqn_ev x]
        exact monic_eq_prodFin_of_roots n qn hqn_len s hs_inc (fun i => by rw [← hqn_ev (s i)]; exact hs_zero i) x
      have hbn1 : 0 < b (n + 1) := hb (n + 1) (by omega)
      -- Sign of p_{n+2}(r_i): (-1)^{n + 1 - i}!
      have hsign_r : ∀ i : Fin (n + 1),
          ((n + 1 - i.val) % 2 = 0 → 0 < evalPoly (jacobiPoly a b (n + 2)) (r i)) ∧
          ((n + 1 - i.val) % 2 = 1 → evalPoly (jacobiPoly a b (n + 2)) (r i) < 0) := by
        intro i
        rw [eval_jacobiPoly_succ2, hr_zero i, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add,
            hpn_fac (r i)]
        have hgap := prodFin_sign_at_gap s hs_inc i.val (by omega) (r i)
          (fun j hj => by
            have h1 := (hinter j).2
            rcases (Nat.lt_or_eq_of_le (by omega : j.val + 1 ≤ i.val)) with hlt | heq
            · exact OrdField.lt_trans h1 (hr_inc ⟨j.val + 1, by omega⟩ i hlt)
            · have heq' : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext heq
              rw [heq'] at h1; exact h1)
          (fun j hj => by
            have h1 := (hinter j).1
            rcases (Nat.lt_or_eq_of_le hj) with hlt | heq
            · exact OrdField.lt_trans (hr_inc i ⟨j.val, by omega⟩ hlt) h1
            · have heq' : (⟨j.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext heq.symm
              rw [heq'] at h1; exact h1)
        refine ⟨fun hev => ?_, fun hodd => ?_⟩
        · have hodd_n : (n - i.val) % 2 = 1 := by omega
          exact neg_pos_of_neg' (mul_neg_of_pos_of_neg' hbn1 (hgap.2 hodd_n))
        · have hev_n : (n - i.val) % 2 = 0 := by omega
          exact neg_neg_of_pos' (OrdField.mul_pos hbn1 (hgap.1 hev_n))
      -- Asymptotic endpoints -M < r_0 and r_n < M where p_{n+2}(M) > 0 and sign(p_{n+2}(-M)) = (-1)^{n+2}
      rcases jacobiPoly_monic_decomp a b (n + 2) with ⟨qn2, hqn2_len, hqn2_ev⟩
      let bd : F := absMax (absF (r ⟨0, by omega⟩)) (absF (r ⟨n, by omega⟩))
      rcases monic_asymptotic_pos qn2 (n + 2) hqn2_len bd with ⟨M, hM_gt, _, hM_ev, hNM_even, hNM_odd⟩
      have hNM_lt : -M < r ⟨0, by omega⟩ :=
        lt_of_lt_of_le' (neg_lt_neg' (lt_of_le_of_lt' (le_absMax_left _ _) hM_gt)) (neg_absF_le _)
      have hrn_lt : r ⟨n, by omega⟩ < M :=
        lt_of_le_of_lt' (le_absF _) (lt_of_le_of_lt' (le_absMax_right _ _) hM_gt)
      -- Define endpoints e_0 = -M, e_{k+1} = r_k, e_{n+2} = M and apply IVT on each (e_k, e_{k+1})!
      let e : Fin (n + 3) → F := fun k =>
        if h0 : k.val = 0 then -M
        else if hlast : k.val = n + 2 then M
        else r ⟨k.val - 1, by omega⟩
      have he0 : e ⟨0, by omega⟩ = -M := by simp [e]
      have he_last : e ⟨n + 2, by omega⟩ = M := by simp [e]
      have he_mid : ∀ j : Nat, (hj : j < n + 1) → e ⟨j + 1, by omega⟩ = r ⟨j, hj⟩ := by
        intro j hj
        have h1 : j + 1 ≠ 0 := by omega
        have h2 : j + 1 ≠ n + 2 := by omega
        simp only [e, h1, h2, dite_false]; rfl
      have he_lt : ∀ k : Fin (n + 2), e ⟨k.val, by omega⟩ < e ⟨k.val + 1, by omega⟩ := by
        intro k
        by_cases h0 : k.val = 0
        · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext h0
          have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 3)) = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hk0, hk1, he0, he_mid 0 (by omega)]; exact hNM_lt
        · by_cases hlast : k.val = n + 1
          · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨n + 1, by omega⟩ := Fin.ext hlast
            have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 3)) = ⟨n + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk0, hk1, he_mid n (by omega), he_last]; exact hrn_lt
          · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨(k.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk0, he_mid (k.val - 1) (by omega), he_mid k.val (by omega)]
            exact hr_inc ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩ (by dsimp only; omega)
      have he_opp : ∀ k : Fin (n + 2),
          evalPoly (jacobiPoly a b (n + 2)) (e ⟨k.val, by omega⟩) *
          evalPoly (jacobiPoly a b (n + 2)) (e ⟨k.val + 1, by omega⟩) < 0 := by
        intro k
        by_cases h0 : k.val = 0
        · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext h0
          have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 3)) = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hk0, hk1, he0, he_mid 0 (by omega)]
          by_cases hpar : (n + 2) % 2 = 0
          · exact mul_neg_of_pos_of_neg' (by rw [hqn2_ev (-M)]; exact hNM_even hpar)
              ((hsign_r ⟨0, by omega⟩).2 (by dsimp only; omega))
          · exact mul_neg_of_neg_of_pos' (by rw [hqn2_ev (-M)]; exact hNM_odd (by omega))
              ((hsign_r ⟨0, by omega⟩).1 (by dsimp only; omega))
        · by_cases hlast : k.val = n + 1
          · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨n + 1, by omega⟩ := Fin.ext hlast
            have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 3)) = ⟨n + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk0, hk1, he_mid n (by omega), he_last]
            exact mul_neg_of_neg_of_pos' ((hsign_r ⟨n, by omega⟩).2 (by dsimp only; omega))
              (by rw [hqn2_ev M]; exact hM_ev)
          · have hk0 : (⟨k.val, by omega⟩ : Fin (n + 3)) = ⟨(k.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk0, he_mid (k.val - 1) (by omega), he_mid k.val (by omega)]
            by_cases hpar : (n + 1 - (k.val - 1)) % 2 = 0
            · exact mul_neg_of_pos_of_neg' ((hsign_r ⟨k.val - 1, by omega⟩).1 (by dsimp only; omega))
                ((hsign_r ⟨k.val, by omega⟩).2 (by dsimp only; omega))
            · exact mul_neg_of_neg_of_pos' ((hsign_r ⟨k.val - 1, by omega⟩).2 (by dsimp only; omega))
                ((hsign_r ⟨k.val, by omega⟩).1 (by dsimp only; omega))
      -- Extract root r' k in (e k, e (k+1)) via Classical.choose on IVTOrdField.poly_ivt!
      have hroot_ex : ∀ k : Fin (n + 2),
          ∃ z : F, e ⟨k.val, by omega⟩ < z ∧ z < e ⟨k.val + 1, by omega⟩ ∧
            evalPoly (jacobiPoly a b (n + 2)) z = 0 :=
        fun k => IVTOrdField.poly_ivt (jacobiPoly a b (n + 2)) _ _ (he_lt k) (he_opp k)
      let r' : Fin (n + 2) → F := fun k => Classical.choose (hroot_ex k)
      have hr'_spec : ∀ k : Fin (n + 2),
          e ⟨k.val, by omega⟩ < r' k ∧ r' k < e ⟨k.val + 1, by omega⟩ ∧
          evalPoly (jacobiPoly a b (n + 2)) (r' k) = 0 :=
        fun k => Classical.choose_spec (hroot_ex k)
      have he_le : ∀ i j : Fin (n + 3), i.val ≤ j.val → e i ≤ e j := by
        have hmono : ∀ (d : Nat) (i : Nat), (hi : i + d < n + 3) →
            e ⟨i, by omega⟩ ≤ e ⟨i + d, hi⟩ := by
          intro d
          induction d with
          | zero => intro i hi; exact le_refl' _
          | succ d ihd =>
              intro i hi
              exact le_trans' (ihd i (by omega)) (le_of_lt' (he_lt ⟨i + d, by omega⟩))
        intro i j hij
        have h := hmono (j.val - i.val) i.val (by omega)
        have hidx : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 3)) = j := Fin.ext (by dsimp only; omega)
        rw [hidx] at h; exact h
      refine ⟨r', r, ?_, fun k => (hr'_spec k).2.2, hr_inc, hr_zero, ?_⟩
      · intro i j hij
        exact lt_of_lt_of_le' (hr'_spec i).2.1
          (le_trans' (he_le ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega))
            (le_of_lt' (hr'_spec j).1))
      · intro i
        have h1 : e ⟨i.val + 1, by omega⟩ = r i := he_mid i.val i.isLt
        refine ⟨?_, ?_⟩
        · rw [← h1]; exact (hr'_spec ⟨i.val, by omega⟩).2.1
        · rw [← h1]; exact (hr'_spec ⟨i.val + 1, by omega⟩).1

/-- **Theorem 5b (Unconditional Global Strict Hyperbolicity of the Reference-Temperature Closure
    for ALL Odd Moment Orders `M = 2n - 1 ≥ 3`)**:
    For EVERY `n ≥ 2`, EVERY reference temperature `θ₀ > 0`, and EVERY realizable moment state
    parametrized by Jacobi coefficients `(a : Nat → F)` and `(b : Nat → F)` (`b_j > 0` for `j ≥ 1`),
    the reference-temperature closure `D(U) = n θ₀ σ_{n-1,n-1}(U)` has **2n strictly ordered,
    pairwise distinct real eigenvalues**! -/
theorem theorem5b_reftemp_globally_strictly_hyperbolic
    (a b : Nat → F) (hb : ∀ j, 1 ≤ j → 0 < b j)
    {n : Nat} (hn : 2 ≤ n) {theta0 : F} (htheta0 : 0 < theta0) :
    HasStrictRealRoots (P_ref a b n theta0) (2 * n) := by
  have hm_ex : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hm_ex with ⟨m, rfl⟩
  rcases jacobiPoly_interlacing_roots a b hb m with ⟨r, s, hr_inc, hr_zero, hs_inc, hs_zero, hinter⟩
  let pts : Fin (2 * (m + 1) - 1) → F := fun i =>
    if h : i.val % 2 = 0 then r ⟨i.val / 2, by omega⟩
    else s ⟨i.val / 2, by omega⟩
  have hpts_even : ∀ (i : Fin (2 * (m + 1) - 1)), i.val % 2 = 0 → pts i = r ⟨i.val / 2, by omega⟩ := by
    intro i hi; simp only [pts, hi, dite_true]
  have hpts_odd : ∀ (i : Fin (2 * (m + 1) - 1)), (hi : i.val % 2 ≠ 0) → pts i = s ⟨i.val / 2, by omega⟩ := by
    intro i hi; simp only [pts, hi, dite_false]
  have hpts_step : ∀ k : Fin (2 * (m + 1) - 2), pts ⟨k.val, by omega⟩ < pts ⟨k.val + 1, by omega⟩ := by
    intro k
    by_cases hpar : k.val % 2 = 0
    · rw [hpts_even ⟨k.val, by omega⟩ hpar, hpts_odd ⟨k.val + 1, by omega⟩ (by dsimp only; omega)]
      have hdiv : (k.val + 1) / 2 = k.val / 2 := by omega
      rw [show (⟨(k.val + 1) / 2, by omega⟩ : Fin m) = ⟨k.val / 2, by omega⟩ from Fin.ext hdiv]
      exact (hinter ⟨k.val / 2, by omega⟩).1
    · rw [hpts_odd ⟨k.val, by omega⟩ hpar, hpts_even ⟨k.val + 1, by omega⟩ (by dsimp only; omega)]
      have hdiv : (k.val + 1) / 2 = k.val / 2 + 1 := by omega
      rw [show (⟨(k.val + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨k.val / 2 + 1, by omega⟩ from Fin.ext hdiv]
      exact (hinter ⟨k.val / 2, by omega⟩).2
  have hpts_inc : ∀ i j : Fin (2 * (m + 1) - 1), i.val < j.val → pts i < pts j := by
    have hstep : ∀ (d : Nat) (i : Nat), (hi : i + d + 1 < 2 * (m + 1) - 1) →
        pts ⟨i, by omega⟩ < pts ⟨i + d + 1, hi⟩ := by
      intro d
      induction d with
      | zero => intro i hi; exact hpts_step ⟨i, by omega⟩
      | succ d ihd =>
          intro i hi
          exact OrdField.lt_trans (ihd i (by omega)) (hpts_step ⟨i + d + 1, by omega⟩)
    intro i j hij
    have h := hstep (j.val - i.val - 1) i.val (by omega)
    have hidx : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (2 * (m + 1) - 1)) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hidx] at h; exact h
  rcases P_ref_monic_decomp a b hn theta0 with ⟨q, hq_len, hq_ev⟩
  let bd : F := absMax (absF (r ⟨0, by omega⟩)) (absF (r ⟨m, by omega⟩))
  rcases monic_asymptotic_pos q (2 * (m + 1)) hq_len bd with ⟨M, hM_gt, _, hM_ev, hNM_even, _⟩
  have hNM_lt : -M < pts ⟨0, by omega⟩ := by
    rw [hpts_even ⟨0, by omega⟩ rfl]
    have h0 : (⟨(⟨0, by omega⟩ : Fin (2 * (m + 1) - 1)).val / 2, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by change 0 / 2 = 0; rfl)
    rw [h0]
    exact lt_of_lt_of_le' (neg_lt_neg' (lt_of_le_of_lt' (le_absMax_left _ _) hM_gt)) (neg_absF_le _)
  have hlast_lt : pts ⟨2 * (m + 1) - 2, by omega⟩ < M := by
    rw [hpts_even ⟨2 * (m + 1) - 2, by omega⟩ (by dsimp only; omega)]
    have hdiv : (2 * (m + 1) - 2) / 2 = m := by omega
    rw [show (⟨(2 * (m + 1) - 2) / 2, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from Fin.ext hdiv]
    exact lt_of_le_of_lt' (le_absF _) (lt_of_le_of_lt' (le_absMax_right _ _) hM_gt)
  have hn1 : 1 ≤ m + 1 := by omega
  exact roots_from_alternating_signs (P_ref a b (m + 1) theta0) (m + 1) hn1 (-M) M pts
    hNM_lt hlast_lt hpts_inc
    (by rw [hq_ev (-M)]; exact hNM_even (by omega))
    (by rw [hq_ev M]; exact hM_ev)
    (fun i => by
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · rw [hpts_even i hev, eval_P_ref]
        have hr0 := hr_zero ⟨i.val / 2, by omega⟩
        have hne := jacobiPoly_no_common_root a b hb m _ hr0
        simp only [Nat.add_sub_cancel, hr0, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add]
        exact neg_neg_of_pos' (OrdField.mul_pos
          (OrdField.mul_pos (natCast_pos (by omega : 0 < m + 1)) htheta0) (sq_pos_of_ne_zero' hne))
      · rw [hpts_odd i (by omega), eval_P_ref]
        have hs0 := hs_zero ⟨i.val / 2, by omega⟩
        have hne : evalPoly (jacobiPoly a b (m + 1)) (s ⟨i.val / 2, by omega⟩) ≠ 0 :=
          fun h0 => jacobiPoly_no_common_root a b hb m _ h0 hs0
        simp only [Nat.add_sub_cancel, hs0, mul_zero', OrdField.sub_eq_add_neg, neg_zero', add_zero']
        exact sq_pos_of_ne_zero' hne)

end RefTempIVT

end OddMoments

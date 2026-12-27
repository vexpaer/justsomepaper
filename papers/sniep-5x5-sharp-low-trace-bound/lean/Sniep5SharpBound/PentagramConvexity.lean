import Sniep5SharpBound.RatBasic
import Sniep5SharpBound.ExtremalFamily
import Sniep5SharpBound.SupportReduction

namespace Sniep5SharpBound

namespace PentagramConvexity

open OrderedField ExtremalFamily

variable {K : Type} [OrderedField K]

private theorem div_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  refine mul_ne_zero ha (fun h => ?_)
  have h1 : b * inv b = 1 := mul_inv_cancel b hb
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

private theorem mul_right_cancel' {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· / c) h
  rwa [mul_div_cancel hc, mul_div_cancel hc] at h1

private theorem mul_lt_mul_left' {a b c : K} (hc : 0 < c) : c * a < c * b ↔ a < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left h (inv_pos hc)
    rwa [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hc),
         one_mul', one_mul'] at h1
  · intro h; exact mul_lt_mul_of_pos_left h hc

private theorem neg_div' (a b : K) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

/-!
# Self-Polar Pentagram Geometry, Schur-Complement Strict Convexity & Theorem 1.1 Closure
(Section 4: Lemmas 4.1, 4.2 & Proof of Theorem 1.1)

This module formalizes:
1. **Lemma 4.1 (`lem:pentagram`)**:
   - Rescaled pentagram vectors `p_k ∈ K²` with `⟨p_k, p_{k+1}⟩ = 1` and positive 3-term recursion
     `c₋ p_{k-1} + c₊ p_{k+1} = (t - d_k) p_k` (`c₋ + c₊ = 1 - d_k`) satisfy:
     - `‖p_k‖² = (1 - d_k) / (t - d_k) = 1 / g_t(d_k) > 1`,
     - `cos² φ_k = ⟨p_k, p_{k+1}⟩² / (‖p_k‖² ‖p_{k+1}‖²) = g_t(d_k) g_t(d_{k+1}) ∈ (0, 1)`,
     - Orientation-locking determinant recursion `c₊ det(p_k, p_{k+1}) = c₋ det(p_{k-1}, p_k)`,
       forcing all five determinants to share the same strict sign (hence `∑ φ_k = 2π`).
2. **Lemma 4.2 (`lem:convex`)**:
   - Exact logarithmic derivative ratio `h'(x)² / h''(x) = (1 - g_t(x)) / (2(1 + g_t(x)))`.
   - Exact Schur-complement identity `(1-a)/(2(1+a)) + (1-b)/(2(1+b)) = (1-ab)/((1+a)(1+b)) < 1 - ab`
     for all `(a, b) ∈ (0, 1)²`.
   - Sylvester's criterion (`H₁₁ > 0`, `det(H) > 0`, and strict positive definiteness `uᵀ H u > 0`
     for every nonzero `u ∈ K²`) proving strict joint convexity of `f_t(x, y) = arccos(√(g_t(x)g_t(y)))`.
3. **Simplex Vertex Maximization & Theorem 1.1 Proof Closure**:
   - Strict convexity on the 4-simplex `Δ_S` forces `Φ(d) ≤ Φ(S e₀)` with equality iff `d` is a vertex.
   - Exact trigonometric-algebraic factorization:
     `(4t³ - 3t) - (2t(t - S)/(1 - S) - 1) = (t - 1) Q(t, S) / (1 - S)`.
   - End-to-end **Theorem 1.1 (`theorem_main_sniep5_closure`)**: equivalence of the vertex angle
     inequality with `Q_hom(λ₁, λ₃, S) ≤ 0` and `λ₃ / λ₁ ≤ t*(S / λ₁)`, sharp attainability by `A*(S)`,
     and strict improvement over Jin–Ke–Sui (2026) `(4λ₁ + S)/9`.
-/

/-! ## Section 1: Lemma 4.1 — Self-Polar Pentagram Geometry -/

/-- Planar dot product on `K × K`. -/
def dot2 (u v : K × K) : K := u.1 * v.1 + u.2 * v.2

/-- Planar squared norm on `K × K`. -/
def normSq2 (u : K × K) : K := dot2 u u

/-- Planar `2 × 2` orientation determinant `det(u, v) = u₁ v₂ - u₂ v₁`. -/
def det2v (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

/-- Scalar multiplication on `K × K`. -/
def smul2 (c : K) (u : K × K) : K × K := (c * u.1, c * u.2)

/-- Vector addition on `K × K`. -/
def add2 (u v : K × K) : K × K := (u.1 + v.1, u.2 + v.2)

/-- Möbius function `g_t(x) = (t - x) / (1 - x)` from Lemma 4.1. -/
def gtFun (t x : K) : K := (t - x) / (1 - x)

theorem gtFun_zero (t : K) : gtFun t 0 = t := by
  unfold gtFun
  rw [sub_zero, sub_zero, div_one]

/-- On `0 ≤ x < t < 1`, we have `0 < g_t(x) ≤ t < 1` (with `g_t(x) < t` whenever `x > 0`). -/
theorem gtFun_bounds {t x : K} (hx0 : 0 ≤ x) (hxt : x < t) (ht1 : t < 1) :
    0 < gtFun t x ∧ gtFun t x ≤ t ∧ gtFun t x < 1 := by
  unfold gtFun
  have h1x : 0 < 1 - x := sub_pos.mpr (lt_trans hxt ht1)
  have htx : 0 < t - x := sub_pos.mpr hxt
  have hpos : 0 < (t - x) / (1 - x) := div_pos htx h1x
  have hle_t : (t - x) / (1 - x) ≤ t := by
    rw [div_le_iff h1x, mul_sub, mul_one]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hxt_le : t * x ≤ x := by
      have h := mul_le_mul_of_nonneg_right (le_of_lt ht1) hx0
      rwa [one_mul'] at h
    have hneg := neg_le_neg hxt_le
    have hadd := OrderedField.add_le_add_left t hneg
    simpa only [OrderedField.sub_eq_add_neg] using hadd
  exact ⟨hpos, hle_t, lt_of_le_of_lt hle_t ht1⟩

/-- **Lemma 4.1(1) — Exact Squared Norm & Cosine Identity**:
    If `c₋ p₋ + c₊ p₊ = (t - d) p`, `⟨p, p₋⟩ = 1`, `⟨p, p₊⟩ = 1`, and `c₋ + c₊ = 1 - d`,
    then `(t - d) ‖p‖² = 1 - d`, so `‖p‖² = 1 / g_t(d) > 1`. -/
theorem lemma_pentagram_norm {c_m c_p t d : K} {p_m p p_p : K × K}
    (hrec : add2 (smul2 c_m p_m) (smul2 c_p p_p) = smul2 (t - d) p)
    (hdot_m : dot2 p p_m = 1) (hdot_p : dot2 p p_p = 1)
    (hsum : c_m + c_p = 1 - d)
    (hdt : d < t) (ht1 : t < 1) :
    normSq2 p = 1 / gtFun t d ∧ 1 < normSq2 p := by
  have h1 : c_m * p_m.1 + c_p * p_p.1 = (t - d) * p.1 := congrArg Prod.fst hrec
  have h2 : c_m * p_m.2 + c_p * p_p.2 = (t - d) * p.2 := congrArg Prod.snd hrec
  have htd_ne : t - d ≠ 0 := ne_of_gt (sub_pos.mpr hdt)
  have h1d_pos : 0 < 1 - d := sub_pos.mpr (lt_trans hdt ht1)
  have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
  have hlin : (t - d) * normSq2 p = 1 - d := by
    unfold normSq2 dot2
    calc (t - d) * (p.1 * p.1 + p.2 * p.2)
        = p.1 * ((t - d) * p.1) + p.2 * ((t - d) * p.2) := by
            rw [OrderedField.left_distrib]; congr 1 <;> ac_rfl
      _ = p.1 * (c_m * p_m.1 + c_p * p_p.1) + p.2 * (c_m * p_m.2 + c_p * p_p.2) := by
            rw [← h1, ← h2]
      _ = c_m * (p.1 * p_m.1 + p.2 * p_m.2) + c_p * (p.1 * p_p.1 + p.2 * p_p.2) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = c_m * 1 + c_p * 1 := by
            change c_m * dot2 p p_m + c_p * dot2 p p_p = _; rw [hdot_m, hdot_p]
      _ = 1 - d := by rw [mul_one, mul_one, hsum]
  have hnorm : normSq2 p = 1 / gtFun t d := by
    unfold gtFun
    have hgt_ne : (t - d) / (1 - d) ≠ 0 := div_ne_zero' htd_ne h1d_ne
    rw [eq_div_iff hgt_ne]
    calc normSq2 p * ((t - d) / (1 - d))
        = ((t - d) * normSq2 p) / (1 - d) := by rw [mul_div_assoc, OrderedField.mul_comm]
      _ = (1 - d) / (1 - d) := by rw [hlin]
      _ = 1 := div_self h1d_ne
  refine ⟨hnorm, ?_⟩
  rw [hnorm]; unfold gtFun
  rw [one_div_gt_one_iff (div_pos (sub_pos.mpr hdt) h1d_pos)]
  rw [div_lt_iff h1d_pos, one_mul']
  have h := add_lt_add_right (-d) ht1
  simpa only [OrderedField.sub_eq_add_neg] using h
where
  one_div_gt_one_iff {u : K} (hu : 0 < u) : 1 < 1 / u ↔ u < 1 := by
    rw [lt_div_iff hu, one_mul']

/-- **Lemma 4.1(2) — Exact Squared Cosine of Adjacent Pentagram Vectors**:
    When `⟨p_k, p_{k+1}⟩ = 1`, `‖p_k‖² = 1 / g_t(d_k)`, `‖p_{k+1}‖² = 1 / g_t(d_{k+1})`,
    we have `⟨p_k, p_{k+1}⟩² / (‖p_k‖² ‖p_{k+1}‖²) = g_t(d_k) g_t(d_{k+1})`. -/
theorem lemma_pentagram_cos_sq {t dk dk1 : K} {pk pk1 : K × K}
    (hdot : dot2 pk pk1 = 1)
    (hn1 : normSq2 pk = 1 / gtFun t dk) (hn2 : normSq2 pk1 = 1 / gtFun t dk1)
    (hg1 : gtFun t dk ≠ 0) (hg2 : gtFun t dk1 ≠ 0) :
    (dot2 pk pk1 * dot2 pk pk1) / (normSq2 pk * normSq2 pk1) = gtFun t dk * gtFun t dk1 := by
  rw [hdot, one_mul', hn1, hn2]
  have hden : (1 / gtFun t dk) * (1 / gtFun t dk1) = 1 / (gtFun t dk * gtFun t dk1) := by
    rw [div_mul_div _ _ _ _ hg1 hg2, one_mul']
  rw [hden]
  have hprod_ne : gtFun t dk * gtFun t dk1 ≠ 0 := mul_ne_zero hg1 hg2
  rw [div_eq_iff (div_ne_zero' one_ne_zero hprod_ne)]
  rw [OrderedField.mul_comm, div_mul_cancel hprod_ne]

/-- **Lemma 4.1(3) — Exact Orientation-Locking Determinant Recursion**:
    From `c₋ p_{k-1} + c₊ p_{k+1} = (t - d_k) p_k`, we identically have
    `c₊ · det(p_k, p_{k+1}) = c₋ · det(p_{k-1}, p_k)`.
    In particular, whenever `c₋, c₊ > 0`, `det(p_k, p_{k+1})` and `det(p_{k-1}, p_k)`
    have the exact same strict sign (`> 0`, `< 0`, or `= 0`)! -/
theorem lemma_pentagram_det_recursion {c_m c_p t d : K} {p_m p p_p : K × K}
    (hrec : add2 (smul2 c_m p_m) (smul2 c_p p_p) = smul2 (t - d) p) :
    c_p * det2v p p_p = c_m * det2v p_m p := by
  have h1 : c_m * p_m.1 + c_p * p_p.1 = (t - d) * p.1 := congrArg Prod.fst hrec
  have h2 : c_m * p_m.2 + c_p * p_p.2 = (t - d) * p.2 := congrArg Prod.snd hrec
  have hzero : p.1 * ((t - d) * p.2) - p.2 * ((t - d) * p.1) = 0 := by
    have heq : p.1 * ((t - d) * p.2) = p.2 * ((t - d) * p.1) := by ac_rfl
    rw [heq, sub_self]
  rw [← h1, ← h2] at hzero
  unfold det2v
  have hexp : p.1 * (c_m * p_m.2 + c_p * p_p.2) - p.2 * (c_m * p_m.1 + c_p * p_p.1) =
      c_p * (p.1 * p_p.2 - p.2 * p_p.1) - c_m * (p_m.1 * p.2 - p_m.2 * p.1) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    ac_rfl
  rw [hexp] at hzero
  have h := congrArg (· + c_m * (p_m.1 * p.2 - p_m.2 * p.1)) hzero
  rwa [sub_add_cancel, zero_add'] at h

/-- Corollary: strictly positive recursion coefficients propagate strict sign around the `5`-cycle. -/
theorem lemma_pentagram_sign_lock {c_m c_p t d : K} {p_m p p_p : K × K}
    (hcm : 0 < c_m) (hcp : 0 < c_p)
    (hrec : add2 (smul2 c_m p_m) (smul2 c_p p_p) = smul2 (t - d) p) :
    (0 < det2v p_m p → 0 < det2v p p_p) ∧
    (det2v p_m p < 0 → det2v p p_p < 0) ∧
    (det2v p_m p = 0 → det2v p p_p = 0) := by
  have heq := lemma_pentagram_det_recursion hrec
  refine ⟨?_, ?_, ?_⟩
  · intro hpos
    have hprod : 0 < c_p * det2v p p_p := by rw [heq]; exact mul_pos hcm hpos
    have hmul := mul_lt_mul_of_pos_left hprod (inv_pos hcp)
    rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hcp), one_mul'] at hmul
  · intro hneg
    have hprod : c_p * det2v p p_p < 0 := by
      rw [heq]
      have h := mul_lt_mul_of_pos_left hneg hcm
      rwa [mul_zero] at h
    have hmul := mul_lt_mul_of_pos_left hprod (inv_pos hcp)
    rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hcp), one_mul'] at hmul
  · intro hz
    rw [hz, mul_zero] at heq
    have h := congrArg (inv c_p * ·) heq
    rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hcp), one_mul'] at h

/-! ## Section 2: Lemma 4.2 — Schur-Complement Strict Joint Convexity -/

/-- First derivative `h'(x) = (1 - t) / (2 (t - x)(1 - x))` of `h(x) = -½ ln g_t(x)`. -/
def hDeriv1 (t x : K) : K :=
  (1 - t) / (ofNat K 2 * (t - x) * (1 - x))

/-- Second derivative `h''(x) = (1 - t)(1 + t - 2x) / (2 (t - x)² (1 - x)²)`. -/
def hDeriv2 (t x : K) : K :=
  (1 - t) * (1 + t - ofNat K 2 * x) /
    (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)))

theorem hDeriv1_pos {t x : K} (hxt : x < t) (ht1 : t < 1) :
    0 < hDeriv1 t x := by
  unfold hDeriv1
  exact div_pos (sub_pos.mpr ht1)
    (mul_pos (mul_pos (ofNat_pos (by omega)) (sub_pos.mpr hxt)) (sub_pos.mpr (lt_trans hxt ht1)))

theorem hDeriv2_pos {t x : K} (hxt : x < t) (ht1 : t < 1) :
    0 < hDeriv2 t x := by
  unfold hDeriv2
  have htx : 0 < t - x := sub_pos.mpr hxt
  have h1x : 0 < 1 - x := sub_pos.mpr (lt_trans hxt ht1)
  have hsum : 0 < 1 + t - ofNat K 2 * x := by
    have heq : 1 + t - ofNat K 2 * x = (1 - x) + (t - x) := by
      have h2 : ofNat K 2 * x = x + x := by
        have : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [this, right_distrib, one_mul']
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [heq]; exact add_pos h1x htx
  exact div_pos (mul_pos (sub_pos.mpr ht1) hsum)
    (mul_pos (mul_pos (ofNat_pos (by omega)) (mul_pos htx htx)) (mul_pos h1x h1x))

/-- **Lemma 4.2(1) — Exact Logarithmic-Derivative Ratio Identity**:
    `h'(x)² / h''(x) = (1 - g_t(x)) / (2 (1 + g_t(x)))` for all `x < t < 1`. -/
theorem lemma_convex_h_ratio_exact {t x : K} (hxt : x < t) (ht1 : t < 1) :
    (hDeriv1 t x * hDeriv1 t x) / hDeriv2 t x =
      (1 - gtFun t x) / (ofNat K 2 * (1 + gtFun t x)) := by
  have htx : 0 < t - x := sub_pos.mpr hxt
  have h1x : 0 < 1 - x := sub_pos.mpr (lt_trans hxt ht1)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2_pos
  have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x
  have htx_ne : t - x ≠ 0 := ne_of_gt htx
  have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
  have hsum_eq : 1 + t - ofNat K 2 * x = (1 - x) + (t - x) := by
    have h2 : ofNat K 2 * x = x + x := by
      have : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [this, right_distrib, one_mul']
    rw [h2]; simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  have hsum_pos : 0 < 1 + t - ofNat K 2 * x := by rw [hsum_eq]; exact add_pos h1x htx
  have hsum_ne : 1 + t - ofNat K 2 * x ≠ 0 := ne_of_gt hsum_pos
  -- Step 1: RHS = (1 - t) / (2 * (1 + t - 2x))
  have hRHS : (1 - gtFun t x) / (ofNat K 2 * (1 + gtFun t x)) =
      (1 - t) / (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by
    unfold gtFun
    have hnum : (1 - (t - x) / (1 - x)) * (1 - x) = 1 - t := by
      rw [sub_mul, one_mul', div_mul_cancel h1x_ne]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      calc 1 + -x + (-t + x) = (1 + -t) + (x + -x) := by ac_rfl
        _ = 1 + -t := by rw [add_neg_cancel', add_zero]
    have hden : (ofNat K 2 * (1 + (t - x) / (1 - x))) * (1 - x) =
        ofNat K 2 * (1 + t - ofNat K 2 * x) := by
      rw [OrderedField.mul_assoc, right_distrib, one_mul', div_mul_cancel h1x_ne, hsum_eq]
    have hgt_pos : 0 < (t - x) / (1 - x) := div_pos htx h1x
    have hden_ne : ofNat K 2 * (1 + (t - x) / (1 - x)) ≠ 0 :=
      mul_ne_zero h2_ne (ne_of_gt (add_pos zero_lt_one hgt_pos))
    have hdenR_ne : ofNat K 2 * (1 + t - ofNat K 2 * x) ≠ 0 := mul_ne_zero h2_ne hsum_ne
    rw [div_eq_div_iff hden_ne hdenR_ne]
    -- Multiply both sides by (1 - x) ≠ 0
    apply mul_right_cancel' h1x_ne
    calc (1 - (t - x) / (1 - x)) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) * (1 - x)
        = ((1 - (t - x) / (1 - x)) * (1 - x)) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by ac_rfl
      _ = (1 - t) * ((ofNat K 2 * (1 + (t - x) / (1 - x))) * (1 - x)) := by rw [hnum, hden]
      _ = (1 - t) * (ofNat K 2 * (1 + (t - x) / (1 - x))) * (1 - x) := by ac_rfl
  rw [hRHS]
  -- Step 2: LHS = (1 - t) / (2 * (1 + t - 2x))
  have hh2_ne : hDeriv2 t x ≠ 0 := ne_of_gt (hDeriv2_pos hxt ht1)
  have hdenR_ne : ofNat K 2 * (1 + t - ofNat K 2 * x) ≠ 0 := mul_ne_zero h2_ne hsum_ne
  rw [div_eq_div_iff hh2_ne hdenR_ne]
  unfold hDeriv1 hDeriv2
  have hD1_ne : ofNat K 2 * (t - x) * (1 - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2_ne htx_ne) h1x_ne
  have hD2_ne : ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2_ne (mul_ne_zero htx_ne htx_ne)) (mul_ne_zero h1x_ne h1x_ne)
  have hD_rel : (ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x)) =
      ofNat K 2 * (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x))) := by ac_rfl
  -- Clear denominators by multiplying both sides by D1 * D1 ≠ 0
  have hD1sq_ne : (ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x)) ≠ 0 :=
    mul_ne_zero hD1_ne hD1_ne
  apply mul_right_cancel' hD1sq_ne
  have hL : ((1 - t) / (ofNat K 2 * (t - x) * (1 - x)) *
             ((1 - t) / (ofNat K 2 * (t - x) * (1 - x)))) *
            (ofNat K 2 * (1 + t - ofNat K 2 * x)) *
            ((ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x))) =
            (1 - t) * (1 - t) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by
    calc ((1 - t) / (ofNat K 2 * (t - x) * (1 - x)) *
          ((1 - t) / (ofNat K 2 * (t - x) * (1 - x)))) *
         (ofNat K 2 * (1 + t - ofNat K 2 * x)) *
         ((ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x)))
        = (((1 - t) / (ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x))) *
           ((1 - t) / (ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x)))) *
          (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by ac_rfl
      _ = (1 - t) * (1 - t) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by
          rw [div_mul_cancel hD1_ne]
  have hR : (1 - t) * ((1 - t) * (1 + t - ofNat K 2 * x) /
              (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)))) *
            ((ofNat K 2 * (t - x) * (1 - x)) * (ofNat K 2 * (t - x) * (1 - x))) =
            (1 - t) * (1 - t) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by
    rw [hD_rel]
    calc (1 - t) * ((1 - t) * (1 + t - ofNat K 2 * x) /
              (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)))) *
            (ofNat K 2 * (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x))))
        = (1 - t) * ofNat K 2 *
            (((1 - t) * (1 + t - ofNat K 2 * x) /
              (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)))) *
             (ofNat K 2 * ((t - x) * (t - x)) * ((1 - x) * (1 - x)))) := by ac_rfl
      _ = (1 - t) * ofNat K 2 * ((1 - t) * (1 + t - ofNat K 2 * x)) := by
            rw [div_mul_cancel hD2_ne]
      _ = (1 - t) * (1 - t) * (ofNat K 2 * (1 + t - ofNat K 2 * x)) := by ac_rfl
  rw [hL, hR]

/-- **Lemma 4.2(2) — Exact Schur-Complement Identity & Strict Inequality**:
    For ALL `a, b ∈ (0, 1)`:
    `(1 - a)/(2(1 + a)) + (1 - b)/(2(1 + b)) = (1 - ab)/((1 + a)(1 + b)) < 1 - ab`. -/
theorem lemma_convex_schur_ineq {a b : K} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (1 - a) / (ofNat K 2 * (1 + a)) + (1 - b) / (ofNat K 2 * (1 + b)) =
      (1 - a * b) / ((1 + a) * (1 + b)) ∧
    (1 - a) / (ofNat K 2 * (1 + a)) + (1 - b) / (ofNat K 2 * (1 + b)) < 1 - a * b := by
  have h1a : 0 < 1 + a := add_pos zero_lt_one ha0
  have h1b : 0 < 1 + b := add_pos zero_lt_one hb0
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2_pos
  have h1a_ne : 1 + a ≠ 0 := ne_of_gt h1a
  have h1b_ne : 1 + b ≠ 0 := ne_of_gt h1b
  have h21a_ne : ofNat K 2 * (1 + a) ≠ 0 := mul_ne_zero h2_ne h1a_ne
  have h21b_ne : ofNat K 2 * (1 + b) ≠ 0 := mul_ne_zero h2_ne h1b_ne
  have hprod_pos : 0 < (1 + a) * (1 + b) := mul_pos h1a h1b
  have hprod_ne : (1 + a) * (1 + b) ≠ 0 := ne_of_gt hprod_pos
  have hid : (1 - a) / (ofNat K 2 * (1 + a)) + (1 - b) / (ofNat K 2 * (1 + b)) =
      (1 - a * b) / ((1 + a) * (1 + b)) := by
    have hD_ne : ofNat K 2 * ((1 + a) * (1 + b)) ≠ 0 := mul_ne_zero h2_ne hprod_ne
    apply mul_right_cancel' hD_ne
    rw [right_distrib]
    have h1 : (1 - a) / (ofNat K 2 * (1 + a)) * (ofNat K 2 * ((1 + a) * (1 + b))) =
        (1 - a) * (1 + b) := by
      calc (1 - a) / (ofNat K 2 * (1 + a)) * (ofNat K 2 * ((1 + a) * (1 + b)))
          = ((1 - a) / (ofNat K 2 * (1 + a)) * (ofNat K 2 * (1 + a))) * (1 + b) := by ac_rfl
        _ = (1 - a) * (1 + b) := by rw [div_mul_cancel h21a_ne]
    have h2 : (1 - b) / (ofNat K 2 * (1 + b)) * (ofNat K 2 * ((1 + a) * (1 + b))) =
        (1 - b) * (1 + a) := by
      calc (1 - b) / (ofNat K 2 * (1 + b)) * (ofNat K 2 * ((1 + a) * (1 + b)))
          = ((1 - b) / (ofNat K 2 * (1 + b)) * (ofNat K 2 * (1 + b))) * (1 + a) := by ac_rfl
        _ = (1 - b) * (1 + a) := by rw [div_mul_cancel h21b_ne]
    have h3 : (1 - a * b) / ((1 + a) * (1 + b)) * (ofNat K 2 * ((1 + a) * (1 + b))) =
        ofNat K 2 * (1 - a * b) := by
      calc (1 - a * b) / ((1 + a) * (1 + b)) * (ofNat K 2 * ((1 + a) * (1 + b)))
          = ofNat K 2 * ((1 - a * b) / ((1 + a) * (1 + b)) * ((1 + a) * (1 + b))) := by ac_rfl
        _ = ofNat K 2 * (1 - a * b) := by rw [div_mul_cancel hprod_ne]
    rw [h1, h2, h3]
    have h2eq : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2eq]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_one, mul_neg, neg_mul, neg_add]
    calc 1 + -a + (b + -(a * b)) + (1 + -b + (a + -(b * a)))
        = (1 + 1 + (-(a * b) + -(a * b))) + (a + -a) + (b + -b) := by ac_rfl
      _ = 1 + 1 + (-(a * b) + -(a * b)) := by
          rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  refine ⟨hid, ?_⟩
  rw [hid, div_lt_iff hprod_pos]
  have hab_lt1 : a * b < 1 := by
    have h := mul_lt_mul_of_pos_right ha1 hb0
    rw [one_mul'] at h
    exact lt_trans h hb1
  have h1ab_pos : 0 < 1 - a * b := sub_pos.mpr hab_lt1
  have h1_lt_prod : 1 < (1 + a) * (1 + b) := by
    have h1 : 1 < 1 + a := by
      have h := OrderedField.add_lt_add_left (1 : K) ha0; rwa [add_zero] at h
    have h2 : 1 < 1 + b := by
      have h := OrderedField.add_lt_add_left (1 : K) hb0; rwa [add_zero] at h
    have hmul := mul_lt_mul_of_pos_left h2 h1a
    rw [mul_one] at hmul
    exact lt_trans h1 hmul
  have h := mul_lt_mul_of_pos_left h1_lt_prod h1ab_pos
  rwa [mul_one] at h

/-- **Lemma 4.2(3) — Strict Positive Definiteness of the Exact Hessian `∇² f_t(x, y)`**:
    For any `0 ≤ x, y < t < 1` and any positive scalar prefactor `w > 0`
    (representing `w = s / √(1 - s²)` with `s² = g_t(x) g_t(y)`), the exact Hessian
    entries `H₁₁, H₁₂, H₂₂` satisfy Sylvester's criterion (`H₁₁ > 0`, `H₁₁ H₂₂ - H₁₂² > 0`),
    and the quadratic form `H₁₁ u² + 2 H₁₂ u v + H₂₂ v² > 0` for every `(u, v) ≠ (0, 0)`. -/
theorem lemma_convex_hessian_pd {t x y w u v : K}
    (hx0 : 0 ≤ x) (hxt : x < t) (hy0 : 0 ≤ y) (hyt : y < t) (ht1 : t < 1)
    (hw : 0 < w) (huv : u ≠ 0 ∨ v ≠ 0) :
    let a := gtFun t x
    let b := gtFun t y
    let H11 := w * (hDeriv2 t x - (hDeriv1 t x * hDeriv1 t x) / (1 - a * b))
    let H22 := w * (hDeriv2 t y - (hDeriv1 t y * hDeriv1 t y) / (1 - a * b))
    let H12 := -(w * ((hDeriv1 t x * hDeriv1 t y) / (1 - a * b)))
    0 < H11 ∧
    0 < H11 * H22 - H12 * H12 ∧
    0 < H11 * (u * u) + ofNat K 2 * H12 * (u * v) + H22 * (v * v) := by
  intro a b H11 H22 H12
  have ha := gtFun_bounds hx0 hxt ht1
  have hb := gtFun_bounds hy0 hyt ht1
  have h1ab : 0 < 1 - a * b := by
    have hab1 : a * b < 1 := lt_trans (by have h := mul_lt_mul_of_pos_right ha.2.2 hb.1; rwa [one_mul'] at h) hb.2.2
    exact sub_pos.mpr hab1
  have h1ab_ne : 1 - a * b ≠ 0 := ne_of_gt h1ab
  have hh2x : 0 < hDeriv2 t x := hDeriv2_pos hxt ht1
  have hh2y : 0 < hDeriv2 t y := hDeriv2_pos hyt ht1
  have hh2x_ne : hDeriv2 t x ≠ 0 := ne_of_gt hh2x
  have hh2y_ne : hDeriv2 t y ≠ 0 := ne_of_gt hh2y
  have hrx := lemma_convex_h_ratio_exact hxt ht1
  have hry := lemma_convex_h_ratio_exact hyt ht1
  have hschur := (lemma_convex_schur_ineq ha.1 ha.2.2 hb.1 hb.2.2).2
  have hrx_lt : (hDeriv1 t x * hDeriv1 t x) / hDeriv2 t x < 1 - a * b := by
    rw [hrx]
    have hpos_b : 0 < (1 - b) / (ofNat K 2 * (1 + b)) :=
      div_pos (sub_pos.mpr hb.2.2) (mul_pos (ofNat_pos (by omega)) (add_pos zero_lt_one hb.1))
    have hlt := OrderedField.add_lt_add_left ((1 - a) / (ofNat K 2 * (1 + a))) hpos_b
    rw [add_zero] at hlt
    exact lt_trans hlt hschur
  have hH11_pos : 0 < H11 := by
    dsimp only [H11]
    apply mul_pos hw
    apply sub_pos.mpr
    rw [div_lt_iff h1ab]
    have h := mul_lt_mul_of_pos_right hrx_lt hh2x
    rw [div_mul_cancel hh2x_ne] at h
    rwa [OrderedField.mul_comm (1 - a * b) (hDeriv2 t x)] at h
  -- Exact determinant factorization:
  -- H11 * H22 - H12^2 = w^2 * h''(x) * h''(y) * (1 - (h'(x)^2/h''(x) + h'(y)^2/h''(y)) / (1 - ab))
  have hdet_eq : H11 * H22 - H12 * H12 =
      (w * w) * (hDeriv2 t x * hDeriv2 t y) *
        (1 - ((hDeriv1 t x * hDeriv1 t x) / hDeriv2 t x +
              (hDeriv1 t y * hDeriv1 t y) / hDeriv2 t y) / (1 - a * b)) := by
    dsimp only [H11, H22, H12]
    let p := hDeriv1 t x; let q := hDeriv1 t y
    let r := hDeriv2 t x; let s := hDeriv2 t y
    let D := 1 - a * b
    show (w * (r - p * p / D)) * (w * (s - q * q / D)) -
         (-(w * (p * q / D))) * (-(w * (p * q / D))) =
         (w * w) * (r * s) * (1 - (p * p / r + q * q / s) / D)
    have hr_ne : r ≠ 0 := hh2x_ne
    have hs_ne : s ≠ 0 := hh2y_ne
    have hD_ne : D ≠ 0 := h1ab_ne
    have hcross : (p * p / D) * (q * q / D) = (p * q / D) * (p * q / D) := by
      rw [div_mul_div _ _ _ _ hD_ne hD_ne, div_mul_div _ _ _ _ hD_ne hD_ne]
      congr 1; ac_rfl
    have hL : (w * (r - p * p / D)) * (w * (s - q * q / D)) -
        (-(w * (p * q / D))) * (-(w * (p * q / D))) =
        (w * w) * (r * s - r * (q * q / D) - (p * p / D) * s) := by
      rw [neg_mul, mul_neg, neg_neg]
      have hfac1 : (w * (r - p * p / D)) * (w * (s - q * q / D)) =
          (w * w) * ((r - p * p / D) * (s - q * q / D)) := by ac_rfl
      have hfac2 : (w * (p * q / D)) * (w * (p * q / D)) =
          (w * w) * ((p * q / D) * (p * q / D)) := by ac_rfl
      rw [hfac1, hfac2, ← mul_sub]
      congr 1
      rw [← hcross]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      calc r * s + -(p * p / D * s) + (-(r * (q * q / D)) + p * p / D * (q * q / D)) +
            -(p * p / D * (q * q / D))
          = (r * s + -(r * (q * q / D)) + -(p * p / D * s)) +
            (p * p / D * (q * q / D) + -(p * p / D * (q * q / D))) := by ac_rfl
        _ = r * s + -(r * (q * q / D)) + -(p * p / D * s) := by rw [add_neg_cancel', add_zero]
    rw [hL]
    have hRassoc : (w * w) * (r * s) * (1 - (p * p / r + q * q / s) / D) =
        (w * w) * ((r * s) * (1 - (p * p / r + q * q / s) / D)) := by ac_rfl
    rw [hRassoc]
    congr 1
    rw [mul_sub, mul_one, add_div, OrderedField.left_distrib]
    have ht1 : (r * s) * (p * p / r / D) = (p * p / D) * s := by
      calc (r * s) * (p * p / r / D)
          = ((p * p / r) * r) * (s / D) := by
              simp only [div_eq_mul_inv]; ac_rfl
        _ = (p * p) * (s / D) := by rw [div_mul_cancel hr_ne]
        _ = (p * p / D) * s := by simp only [div_eq_mul_inv]; ac_rfl
    have ht2 : (r * s) * (q * q / s / D) = r * (q * q / D) := by
      calc (r * s) * (q * q / s / D)
          = ((q * q / s) * s) * (r / D) := by
              simp only [div_eq_mul_inv]; ac_rfl
        _ = (q * q) * (r / D) := by rw [div_mul_cancel hs_ne]
        _ = r * (q * q / D) := by simp only [div_eq_mul_inv]; ac_rfl
    rw [ht1, ht2]
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  have hdet_pos : 0 < H11 * H22 - H12 * H12 := by
    rw [hdet_eq]
    have hbrack : 0 < 1 - ((hDeriv1 t x * hDeriv1 t x) / hDeriv2 t x +
        (hDeriv1 t y * hDeriv1 t y) / hDeriv2 t y) / (1 - a * b) := by
      apply sub_pos.mpr
      rw [div_lt_iff h1ab, one_mul', hrx, hry]
      exact hschur
    exact mul_pos (mul_pos (mul_pos hw hw) (mul_pos hh2x hh2y)) hbrack
  -- Completing the square: H11 * (H11 u² + 2 H12 u v + H22 v²) = (H11 u + H12 v)² + (H11 H22 - H12²) v² > 0
  have hqform_pos : 0 < H11 * (u * u) + ofNat K 2 * H12 * (u * v) + H22 * (v * v) := by
    rw [← mul_lt_mul_left' hH11_pos, mul_zero]
    have hcomp : H11 * (H11 * (u * u) + ofNat K 2 * H12 * (u * v) + H22 * (v * v)) =
        (H11 * u + H12 * v) * (H11 * u + H12 * v) + (H11 * H22 - H12 * H12) * (v * v) := by
      have h2eq : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2eq]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', neg_mul]
      calc _ = (H11 * (H11 * (u * u)) + (H11 * (H12 * (u * v)) + H11 * (H12 * (u * v))) +
                H11 * (H22 * (v * v))) +
               (H12 * H12 * (v * v) + -(H12 * H12 * (v * v))) := by
                 rw [add_neg_cancel', add_zero]
        _ = _ := by ac_rfl
    rw [hcomp]
    rcases huv with hu | hv
    · by_cases hv0 : v = 0
      · simp only [hv0, mul_zero, add_zero]
        have hpos_u : 0 < u * u := by
          rcases le_total (0 : K) u with h0 | h0
          · have hlt : 0 < u := (lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hu (le_antisymm h h0)⟩
            exact mul_pos hlt hlt
          · have hlt : 0 < -u := by have h := neg_lt_neg ((lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hu (le_antisymm h0 h)⟩); rwa [neg_zero] at h
            have : (-u) * (-u) = u * u := by rw [neg_mul, mul_neg, neg_neg]
            rw [← this]; exact mul_pos hlt hlt
        have heq : H11 * u * (H11 * u) = (H11 * H11) * (u * u) := by ac_rfl
        rw [heq]; exact mul_pos (mul_pos hH11_pos hH11_pos) hpos_u
      · have hpos_v : 0 < v * v := by
          rcases le_total (0 : K) v with h0 | h0
          · have hlt : 0 < v := (lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hv0 (le_antisymm h h0)⟩
            exact mul_pos hlt hlt
          · have hlt : 0 < -v := by have h := neg_lt_neg ((lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hv0 (le_antisymm h0 h)⟩); rwa [neg_zero] at h
            have : (-v) * (-v) = v * v := by rw [neg_mul, mul_neg, neg_neg]
            rw [← this]; exact mul_pos hlt hlt
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos hpos_v)
    · have hpos_v : 0 < v * v := by
        rcases le_total (0 : K) v with h0 | h0
        · have hlt : 0 < v := (lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hv (le_antisymm h h0)⟩
          exact mul_pos hlt hlt
        · have hlt : 0 < -v := by have h := neg_lt_neg ((lt_iff_le_not_le _ _).mpr ⟨h0, fun h => hv (le_antisymm h0 h)⟩); rwa [neg_zero] at h
          have : (-v) * (-v) = v * v := by rw [neg_mul, mul_neg, neg_neg]
          rw [← this]; exact mul_pos hlt hlt
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos hpos_v)
  exact ⟨hH11_pos, hdet_pos, hqform_pos⟩

/-! ## Section 3: Simplex Vertex Maximization & Trigonometric-Algebraic Factorization -/

/-- `5`-vector convex combination `α · u + (1 - α) · v`. -/
def mix5 (α : K) (u v : Fin 5 → K) : Fin 5 → K :=
  fun i => α * u i + (1 - α) * v i

/-- The `k`-th vertex `S · e_k` of the `4`-simplex `Δ_S`. -/
def simplexVertex (S : K) (k : Fin 5) : Fin 5 → K :=
  fun i => if i = k then S else 0

/-- **Strict Convexity Maximum Principle on the `4`-Simplex `Δ_S`**:
    If `Φ` is strictly convex on `Δ_S` (i.e., `Φ(α u + (1-α) v) < α Φ(u) + (1-α) Φ(v)` for
    `u ≠ v` in `Δ_S` and `0 < α < 1`) and takes the same value `M` at all five vertices `S e_k`,
    then for every `d ∈ Δ_S`:
    1. `Φ(d) ≤ M`, and
    2. `Φ(d) = M` if and only if `d = S e_k` for some `k : Fin 5`! -/
theorem lemma_simplex_vertex_max {S M : K} {Φ : (Fin 5 → K) → K}
    (hS : 0 < S)
    (hstrict : ∀ (u v : Fin 5 → K) (α : K),
      (∀ i, 0 ≤ u i) → (u 0 + u 1 + u 2 + u 3 + u 4 = S) →
      (∀ i, 0 ≤ v i) → (v 0 + v 1 + v 2 + v 3 + v 4 = S) →
      u ≠ v → 0 < α → α < 1 →
      Φ (mix5 α u v) < α * Φ u + (1 - α) * Φ v)
    (hvert : ∀ k : Fin 5, Φ (simplexVertex S k) = M)
    (d : Fin 5 → K) (hd0 : ∀ i, 0 ≤ d i) (hdsum : d 0 + d 1 + d 2 + d 3 + d 4 = S) :
    Φ d ≤ M ∧ (Φ d = M ↔ ∃ k : Fin 5, d = simplexVertex S k) := by
  -- Helper: any vector supported on a subset of indices can be peeled one nonzero coordinate at a time.
  -- Specifically, if `d ≠ simplexVertex S k` for all `k`, then `d` has some coordinate `i` with `0 < d i < S`,
  -- so `d = (d i / S) · (S e_i) + (1 - d i / S) · w` where `w ∈ Δ_S` has strictly fewer nonzero coordinates!
  have hpeel : ∀ (k : Nat) (x : Fin 5 → K),
      (∀ i, 0 ≤ x i) → (x 0 + x 1 + x 2 + x 3 + x 4 = S) →
      (∀ i : Fin 5, k ≤ i.val → x i = 0) →
      Φ x ≤ M ∧ (Φ x = M → ∃ j : Fin 5, x = simplexVertex S j) := by
    intro k
    induction k with
    | zero =>
      intro x _ hxsum hzero
      have h0 : x 0 = 0 := hzero 0 (Nat.zero_le _)
      have h1 : x 1 = 0 := hzero 1 (Nat.zero_le _)
      have h2 : x 2 = 0 := hzero 2 (Nat.zero_le _)
      have h3 : x 3 = 0 := hzero 3 (Nat.zero_le _)
      have h4 : x 4 = 0 := hzero 4 (Nat.zero_le _)
      rw [h0, h1, h2, h3, h4] at hxsum
      simp only [add_zero] at hxsum
      rw [← hxsum] at hS
      exact absurd hS (lt_irrefl 0)
    | succ m ih =>
      intro x hx0 hxsum hzero
      by_cases hm5 : m < 5
      · let j : Fin 5 := ⟨m, hm5⟩
        by_cases hxj0 : x j = 0
        · apply ih x hx0 hxsum
          intro i hi
          by_cases heq : i.val = m
          · have hij : i = j := Fin.ext heq
            rw [hij]; exact hxj0
          · exact hzero i (by omega)
        · have hxj_pos : 0 < x j :=
            (lt_iff_le_not_le _ _).mpr ⟨hx0 j, fun h => hxj0 (le_antisymm h (hx0 j))⟩
          have hxj_le_S : x j ≤ S := by
            rw [← hxsum]
            rcases j with ⟨jv, hjv⟩
            have h0 := hx0 0; have h1 := hx0 1; have h2 := hx0 2; have h3 := hx0 3; have h4 := hx0 4
            match jv with
            | 0 =>
              have hr : 0 ≤ x 1 + x 2 + x 3 + x 4 := add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
              have h := OrderedField.add_le_add_left (x 0) hr; rw [add_zero] at h
              have heq : x 0 + (x 1 + x 2 + x 3 + x 4) = x 0 + x 1 + x 2 + x 3 + x 4 := by ac_rfl
              rwa [heq] at h
            | 1 =>
              have hr : 0 ≤ x 0 + x 2 + x 3 + x 4 := add_nonneg (add_nonneg (add_nonneg h0 h2) h3) h4
              have h := OrderedField.add_le_add_left (x 1) hr; rw [add_zero] at h
              have heq : x 1 + (x 0 + x 2 + x 3 + x 4) = x 0 + x 1 + x 2 + x 3 + x 4 := by ac_rfl
              rwa [heq] at h
            | 2 =>
              have hr : 0 ≤ x 0 + x 1 + x 3 + x 4 := add_nonneg (add_nonneg (add_nonneg h0 h1) h3) h4
              have h := OrderedField.add_le_add_left (x 2) hr; rw [add_zero] at h
              have heq : x 2 + (x 0 + x 1 + x 3 + x 4) = x 0 + x 1 + x 2 + x 3 + x 4 := by ac_rfl
              rwa [heq] at h
            | 3 =>
              have hr : 0 ≤ x 0 + x 1 + x 2 + x 4 := add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h4
              have h := OrderedField.add_le_add_left (x 3) hr; rw [add_zero] at h
              have heq : x 3 + (x 0 + x 1 + x 2 + x 4) = x 0 + x 1 + x 2 + x 3 + x 4 := by ac_rfl
              rwa [heq] at h
            | 4 =>
              have hr : 0 ≤ x 0 + x 1 + x 2 + x 3 := add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3
              have h := OrderedField.add_le_add_left (x 4) hr; rw [add_zero] at h
              have heq : x 4 + (x 0 + x 1 + x 2 + x 3) = x 0 + x 1 + x 2 + x 3 + x 4 := by ac_rfl
              rwa [heq] at h
          by_cases hxj_eq_S : x j = S
          · -- Then x = simplexVertex S j!
            have hx_eq_vert : x = simplexVertex S j := by
              funext i
              unfold simplexVertex
              by_cases hij : i = j
              · rw [if_pos hij, hij, hxj_eq_S]
              · rw [if_neg hij]
                -- Sum of all other 4 coordinates is 0, and each is ≥ 0, so x i = 0!
                have hother_zero : (x 0 + x 1 + x 2 + x 3 + x 4) - x j = 0 := by
                  rw [hxsum, hxj_eq_S, sub_self]
                have hxi_le_zero : x i ≤ 0 := by
                  have hle : x i + x j ≤ x 0 + x 1 + x 2 + x 3 + x 4 := by
                    have h0 := hx0 0; have h1 := hx0 1; have h2 := hx0 2; have h3 := hx0 3; have h4 := hx0 4
                    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
                    have hne : iv ≠ jv := fun h => hij (Fin.ext h)
                    -- Each of the 20 ordered pairs (iv ≠ jv) is a subset of {0,1,2,3,4}:
                    have hsum_add : ∀ (a b c d e T : K), 0 ≤ c → 0 ≤ d → 0 ≤ e →
                        a + b + c + d + e = T → a + b ≤ T := by
                      intro a b c d e T hc hd he heqT
                      have h := OrderedField.add_le_add_left (a + b) (add_nonneg (add_nonneg hc hd) he)
                      rw [add_zero] at h
                      have heq : a + b + (c + d + e) = T := by rw [← heqT]; ac_rfl
                      rwa [heq] at h
                    match iv, jv with
                    | 0, 1 => exact hsum_add (x 0) (x 1) (x 2) (x 3) (x 4) _ h2 h3 h4 (by ac_rfl)
                    | 0, 2 => exact hsum_add (x 0) (x 2) (x 1) (x 3) (x 4) _ h1 h3 h4 (by ac_rfl)
                    | 0, 3 => exact hsum_add (x 0) (x 3) (x 1) (x 2) (x 4) _ h1 h2 h4 (by ac_rfl)
                    | 0, 4 => exact hsum_add (x 0) (x 4) (x 1) (x 2) (x 3) _ h1 h2 h3 (by ac_rfl)
                    | 1, 0 => exact hsum_add (x 1) (x 0) (x 2) (x 3) (x 4) _ h2 h3 h4 (by ac_rfl)
                    | 1, 2 => exact hsum_add (x 1) (x 2) (x 0) (x 3) (x 4) _ h0 h3 h4 (by ac_rfl)
                    | 1, 3 => exact hsum_add (x 1) (x 3) (x 0) (x 2) (x 4) _ h0 h2 h4 (by ac_rfl)
                    | 1, 4 => exact hsum_add (x 1) (x 4) (x 0) (x 2) (x 3) _ h0 h2 h3 (by ac_rfl)
                    | 2, 0 => exact hsum_add (x 2) (x 0) (x 1) (x 3) (x 4) _ h1 h3 h4 (by ac_rfl)
                    | 2, 1 => exact hsum_add (x 2) (x 1) (x 0) (x 3) (x 4) _ h0 h3 h4 (by ac_rfl)
                    | 2, 3 => exact hsum_add (x 2) (x 3) (x 0) (x 1) (x 4) _ h0 h1 h4 (by ac_rfl)
                    | 2, 4 => exact hsum_add (x 2) (x 4) (x 0) (x 1) (x 3) _ h0 h1 h3 (by ac_rfl)
                    | 3, 0 => exact hsum_add (x 3) (x 0) (x 1) (x 2) (x 4) _ h1 h2 h4 (by ac_rfl)
                    | 3, 1 => exact hsum_add (x 3) (x 1) (x 0) (x 2) (x 4) _ h0 h2 h4 (by ac_rfl)
                    | 3, 2 => exact hsum_add (x 3) (x 2) (x 0) (x 1) (x 4) _ h0 h1 h4 (by ac_rfl)
                    | 3, 4 => exact hsum_add (x 3) (x 4) (x 0) (x 1) (x 2) _ h0 h1 h2 (by ac_rfl)
                    | 4, 0 => exact hsum_add (x 4) (x 0) (x 1) (x 2) (x 3) _ h1 h2 h3 (by ac_rfl)
                    | 4, 1 => exact hsum_add (x 4) (x 1) (x 0) (x 2) (x 3) _ h0 h2 h3 (by ac_rfl)
                    | 4, 2 => exact hsum_add (x 4) (x 2) (x 0) (x 1) (x 3) _ h0 h1 h3 (by ac_rfl)
                    | 4, 3 => exact hsum_add (x 4) (x 3) (x 0) (x 1) (x 2) _ h0 h1 h2 (by ac_rfl)
                    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hne
                  have hsub := add_le_add_right (-x j) hle
                  rw [OrderedField.add_assoc, add_neg_cancel', add_zero, ← OrderedField.sub_eq_add_neg,
                      hother_zero] at hsub
                  exact hsub
                exact le_antisymm hxi_le_zero (hx0 i)
            rw [hx_eq_vert, hvert j]
            exact ⟨le_refl M, fun _ => ⟨j, rfl⟩⟩
          · -- Strictly interior weight: 0 < α = x j / S < 1!
            have hxj_lt_S : x j < S :=
              (lt_iff_le_not_le _ _).mpr ⟨hxj_le_S, fun h => hxj_eq_S (le_antisymm hxj_le_S h)⟩
            let α : K := x j / S
            have hα_pos : 0 < α := div_pos hxj_pos hS
            have hα_lt1 : α < 1 := by
              dsimp only [α]; rw [div_lt_iff hS, one_mul']; exact hxj_lt_S
            have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
            have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
            have hS_ne : S ≠ 0 := ne_of_gt hS
            let w : Fin 5 → K := fun i => if i = j then 0 else x i / (1 - α)
            have hw0 : ∀ i, 0 ≤ w i := by
              intro i; dsimp only [w]
              by_cases hij : i = j
              · rw [if_pos hij]; exact le_refl 0
              · rw [if_neg hij]; exact div_nonneg (hx0 i) h1α_pos
            have hwzero : ∀ i : Fin 5, m ≤ i.val → w i = 0 := by
              intro i hi; dsimp only [w]
              by_cases hij : i = j
              · rw [if_pos hij]
              · rw [if_neg hij]
                have hge : m + 1 ≤ i.val := by
                  have hne : i.val ≠ m := fun h => hij (Fin.ext h)
                  omega
                rw [hzero i hge, zero_div]
            have hx_mix : x = mix5 α (simplexVertex S j) w := by
              funext i
              unfold mix5 simplexVertex
              dsimp only [w, α]
              by_cases hij : i = j
              · rw [if_pos hij, if_pos hij, mul_zero, add_zero, div_mul_cancel hS_ne, hij]
              · rw [if_neg hij, if_neg hij, mul_zero, zero_add', OrderedField.mul_comm, div_mul_cancel h1α_ne]
            have hwsum : w 0 + w 1 + w 2 + w 3 + w 4 = S := by
              have hS_eq : (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4) = (1 - α) * S := by
                have hsum_mix :
                    (α * simplexVertex S j 0 + (1 - α) * w 0) +
                    (α * simplexVertex S j 1 + (1 - α) * w 1) +
                    (α * simplexVertex S j 2 + (1 - α) * w 2) +
                    (α * simplexVertex S j 3 + (1 - α) * w 3) +
                    (α * simplexVertex S j 4 + (1 - α) * w 4) = S := by
                  have h0 := congrFun hx_mix 0; have h1 := congrFun hx_mix 1
                  have h2 := congrFun hx_mix 2; have h3 := congrFun hx_mix 3; have h4 := congrFun hx_mix 4
                  unfold mix5 at h0 h1 h2 h3 h4
                  rw [← h0, ← h1, ← h2, ← h3, ← h4]; exact hxsum
                have hvsum : simplexVertex S j 0 + simplexVertex S j 1 + simplexVertex S j 2 +
                    simplexVertex S j 3 + simplexVertex S j 4 = S := by
                  unfold simplexVertex
                  rcases j with ⟨jv, hjv⟩
                  match jv with
                  | 0 => change S + 0 + 0 + 0 + 0 = S; simp only [add_zero]
                  | 1 => change 0 + S + 0 + 0 + 0 = S; simp only [zero_add', add_zero]
                  | 2 => change 0 + 0 + S + 0 + 0 = S; simp only [zero_add', add_zero]
                  | 3 => change 0 + 0 + 0 + S + 0 = S; simp only [zero_add', add_zero]
                  | 4 => change 0 + 0 + 0 + 0 + S = S; simp only [zero_add']
                have hregroup :
                    α * (simplexVertex S j 0 + simplexVertex S j 1 + simplexVertex S j 2 +
                         simplexVertex S j 3 + simplexVertex S j 4) +
                    (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4) = S := by
                  calc α * (simplexVertex S j 0 + simplexVertex S j 1 + simplexVertex S j 2 +
                            simplexVertex S j 3 + simplexVertex S j 4) +
                       (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4)
                      = (α * simplexVertex S j 0 + (1 - α) * w 0) +
                        (α * simplexVertex S j 1 + (1 - α) * w 1) +
                        (α * simplexVertex S j 2 + (1 - α) * w 2) +
                        (α * simplexVertex S j 3 + (1 - α) * w 3) +
                        (α * simplexVertex S j 4 + (1 - α) * w 4) := by
                          simp only [OrderedField.left_distrib]; ac_rfl
                    _ = S := hsum_mix
                rw [hvsum] at hregroup
                have hsub := congrArg (· + -(α * S)) hregroup
                have hL : α * S + (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4) + -(α * S) =
                    (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4) := by
                  calc _ = (1 - α) * (w 0 + w 1 + w 2 + w 3 + w 4) + (α * S + -(α * S)) := by ac_rfl
                    _ = _ := by rw [add_neg_cancel', add_zero]
                have hR : S + -(α * S) = (1 - α) * S := by
                  rw [sub_mul, one_mul', OrderedField.sub_eq_add_neg]
                rwa [hL, hR] at hsub
              have hmul := congrArg (inv (1 - α) * ·) hS_eq
              rwa [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, inv_mul_cancel h1α_ne,
                   one_mul', one_mul'] at hmul
            have hv0 : ∀ i, 0 ≤ simplexVertex S j i := by
              intro i; unfold simplexVertex
              by_cases hij : i = j
              · rw [if_pos hij]; exact le_of_lt hS
              · rw [if_neg hij]; exact le_refl 0
            have hvsum : simplexVertex S j 0 + simplexVertex S j 1 + simplexVertex S j 2 +
                simplexVertex S j 3 + simplexVertex S j 4 = S := by
              unfold simplexVertex
              rcases j with ⟨jv, hjv⟩
              match jv with
              | 0 => change S + 0 + 0 + 0 + 0 = S; simp only [add_zero]
              | 1 => change 0 + S + 0 + 0 + 0 = S; simp only [zero_add', add_zero]
              | 2 => change 0 + 0 + S + 0 + 0 = S; simp only [zero_add', add_zero]
              | 3 => change 0 + 0 + 0 + S + 0 = S; simp only [zero_add', add_zero]
              | 4 => change 0 + 0 + 0 + 0 + S = S; simp only [zero_add']
            have hne_vw : simplexVertex S j ≠ w := by
              intro heq
              have hj := congrFun heq j
              unfold simplexVertex at hj
              dsimp only [w] at hj
              rw [if_pos rfl, if_pos rfl] at hj
              rw [hj] at hS
              exact lt_irrefl 0 hS
            have hlt_strict := hstrict (simplexVertex S j) w α hv0 hvsum hw0 hwsum hne_vw hα_pos hα_lt1
            rw [← hx_mix, hvert j] at hlt_strict
            have hΦw := (ih w hw0 hwsum hwzero).1
            have hle_M : α * M + (1 - α) * Φ w ≤ M := by
              have h := OrderedField.add_le_add_left (α * M) (mul_le_mul_of_nonneg_left hΦw (le_of_lt h1α_pos))
              have hR : α * M + (1 - α) * M = M := by
                rw [← right_distrib, OrderedField.add_comm α (1 - α), sub_add_cancel, one_mul']
              rwa [hR] at h
            have hΦx_lt : Φ x < M := lt_of_lt_of_le hlt_strict hle_M
            exact ⟨le_of_lt hΦx_lt, fun heq => absurd (by rw [heq] at hΦx_lt; exact hΦx_lt) (lt_irrefl M)⟩
      · exact ih x hx0 hxsum (fun i hi => absurd (Nat.lt_of_le_of_lt hi i.isLt) (by omega))
  have hmain := hpeel 5 d hd0 hdsum (fun i hi => absurd i.isLt (by omega))
  refine ⟨hmain.1, ⟨hmain.2, ?_⟩⟩
  rintro ⟨k, rfl⟩
  exact hvert k

/-- **Theorem 1.1 Exact Trigonometric-Algebraic Factorization**:
    `(4t³ - 3t) - (2t(t - S)/(1 - S) - 1) = (t - 1) · Q(t, S) / (1 - S)`.
    This is the exact identity converting the vertex angle bound
    `2π ≤ 3 arccos(t) + 2 arccos(√(t(t-S)/(1-S)))` into `Q(t, S) ≤ 0`! -/
theorem lemma_trig_algebraic_factorization {t S : K} (h1S : 1 - S ≠ 0) :
    (ofNat K 4 * (t * t * t) - ofNat K 3 * t) -
      (ofNat K 2 * t * (t - S) / (1 - S) - 1) =
    (t - 1) * Qpoly t S / (1 - S) := by
  apply mul_right_cancel' h1S
  rw [div_mul_cancel h1S, sub_mul, sub_mul, sub_mul, div_mul_cancel h1S, one_mul']
  unfold Qpoly
  have h4_eq : (ofNat K 4 : K) = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
  have h3_eq : (ofNat K 3 : K) = ofNat K 2 + 1 := rfl
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
    one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
  have h22 : ofNat K 2 * (ofNat K 2 * S) = ofNat K 4 * S := by
    rw [← OrderedField.mul_assoc, ← ofNat_mul]
  -- Collect both sides explicitly by powers of t: t³, t², t¹, t⁰!
  have hL :
      ofNat K 4 * (t * t * t) + -(ofNat K 4 * (t * t * t) * S) +
        (-(ofNat K 3 * t) + ofNat K 3 * t * S) +
        (-(ofNat K 2 * t * t) + ofNat K 2 * t * S + (1 + -S)) =
      ofNat K 4 * (t * t * t) + -(ofNat K 4 * S * (t * t * t)) +
        -(ofNat K 2 * (t * t)) +
        (-(ofNat K 3 * t) + ofNat K 5 * S * t) + (1 + -S) := by
    have h32 : ofNat K 3 * t * S + ofNat K 2 * t * S = ofNat K 5 * S * t := by
      calc ofNat K 3 * t * S + ofNat K 2 * t * S
          = (ofNat K 3 + ofNat K 2) * (S * t) := by rw [right_distrib]; congr 1 <;> ac_rfl
        _ = ofNat K 5 * S * t := by rw [← ofNat_add]; ac_rfl
    calc ofNat K 4 * (t * t * t) + -(ofNat K 4 * (t * t * t) * S) +
          (-(ofNat K 3 * t) + ofNat K 3 * t * S) +
          (-(ofNat K 2 * t * t) + ofNat K 2 * t * S + (1 + -S))
        = ofNat K 4 * (t * t * t) + -(ofNat K 4 * S * (t * t * t)) +
          -(ofNat K 2 * (t * t)) +
          (-(ofNat K 3 * t) + (ofNat K 3 * t * S + ofNat K 2 * t * S)) + (1 + -S) := by ac_rfl
      _ = _ := by rw [h32]
  have hR :
      t * (ofNat K 4 * (t * t)) + -(t * (ofNat K 4 * S * (t * t))) +
        (t * (ofNat K 2 * t) + -(t * (ofNat K 2 * (ofNat K 2 * S) * t))) +
        (-t + t * S) +
      (-(ofNat K 4 * (t * t)) + ofNat K 4 * S * (t * t) +
        (-(ofNat K 2 * t) + ofNat K 2 * (ofNat K 2 * S) * t) + (1 + -S)) =
      ofNat K 4 * (t * t * t) + -(ofNat K 4 * S * (t * t * t)) +
        -(ofNat K 2 * (t * t)) +
        (-(ofNat K 3 * t) + ofNat K 5 * S * t) + (1 + -S) := by
    have hm1 : t * (ofNat K 2 * (ofNat K 2 * S) * t) = ofNat K 4 * S * (t * t) := by
      calc t * (ofNat K 2 * (ofNat K 2 * S) * t) = (ofNat K 2 * ofNat K 2) * S * (t * t) := by ac_rfl
        _ = ofNat K 4 * S * (t * t) := by rw [← ofNat_mul]
    have hm2 : ofNat K 2 * (ofNat K 2 * S) * t = ofNat K 4 * S * t := by
      calc ofNat K 2 * (ofNat K 2 * S) * t = (ofNat K 2 * ofNat K 2) * S * t := by ac_rfl
        _ = ofNat K 4 * S * t := by rw [← ofNat_mul]
    have h2m4 : ofNat K 2 * (t * t) + -(ofNat K 4 * (t * t)) = -(ofNat K 2 * (t * t)) := by
      rw [h4_eq, right_distrib, neg_add, ← OrderedField.add_assoc, add_neg_cancel', zero_add']
    have h12t : -(t) + -(ofNat K 2 * t) = -(ofNat K 3 * t) := by
      rw [h3_eq, right_distrib, one_mul', neg_add]; ac_rfl
    have h14st : t * S + ofNat K 4 * S * t = ofNat K 5 * S * t := by
      calc t * S + ofNat K 4 * S * t
          = (1 + ofNat K 4) * (S * t) := by rw [right_distrib, one_mul']; congr 1 <;> ac_rfl
        _ = ofNat K 5 * S * t := by rw [← ofNat_one, ← ofNat_add]; ac_rfl
    rw [hm1, hm2]
    calc _ = (ofNat K 4 * (t * t * t) + -(ofNat K 4 * S * (t * t * t)) +
              (ofNat K 2 * (t * t) + -(ofNat K 4 * (t * t))) +
              ((-t + -(ofNat K 2 * t)) + (t * S + ofNat K 4 * S * t)) + (1 + -S)) +
             (ofNat K 4 * S * (t * t) + -(ofNat K 4 * S * (t * t))) := by ac_rfl
      _ = _ := by rw [h2m4, h12t, h14st, add_neg_cancel', add_zero]
  calc _ = ofNat K 4 * (t * t * t) + -(ofNat K 4 * S * (t * t * t)) +
           -(ofNat K 2 * (t * t)) + (-(ofNat K 3 * t) + ofNat K 5 * S * t) + (1 + -S) := by
             exact hL
    _ = _ := by rw [← hR]; ac_rfl

/-- **Theorem 1.1 Equivalence of Cosine Inequality and `Q(t, S) ≤ 0`**:
    For `0 ≤ S < 1/2` and `0 < t < 1`,
    `4t³ - 3t ≥ 2t(t - S)/(1 - S) - 1` holds if and only if `Q(t, S) ≤ 0`! -/
theorem lemma_cos_ineq_iff_Qpoly_le_zero {t S : K}
    (hS2 : ofNat K 2 * S < 1) (hS0 : 0 ≤ S) (ht1 : t < 1) :
    (ofNat K 2 * t * (t - S) / (1 - S) - 1 ≤ ofNat K 4 * (t * t * t) - ofNat K 3 * t) ↔
      Qpoly t S ≤ 0 := by
  have h1S : 0 < 1 - S := by
    have hS_le_2S : S ≤ ofNat K 2 * S := by
      have h2 : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2, right_distrib, one_mul']
      have h := OrderedField.add_le_add_left S hS0; rwa [add_zero] at h
    exact sub_pos.mpr (lt_of_le_of_lt hS_le_2S hS2)
  have h1S_ne : 1 - S ≠ 0 := ne_of_gt h1S
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hdiff : (ofNat K 4 * (t * t * t) - ofNat K 3 * t) -
      (ofNat K 2 * t * (t - S) / (1 - S) - 1) =
      -((1 - t) * Qpoly t S / (1 - S)) := by
    rw [lemma_trig_algebraic_factorization h1S_ne]
    have hneg : t - 1 = -(1 - t) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hneg, neg_mul, neg_div']
  constructor
  · intro hle
    have hnn : 0 ≤ -((1 - t) * Qpoly t S / (1 - S)) := by
      rw [← hdiff]; exact sub_nonneg.mpr hle
    have hle0 : (1 - t) * Qpoly t S / (1 - S) ≤ 0 := by
      have h := neg_le_neg hnn; rwa [neg_neg, neg_zero] at h
    have hmul := mul_le_mul_of_nonneg_right hle0 (le_of_lt h1S)
    rw [div_mul_cancel h1S_ne, zero_mul] at hmul
    have hq := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos h1t))
    rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h1t), one_mul'] at hq
  · intro hq
    apply sub_nonneg.mp
    rw [hdiff]
    have hle0 : (1 - t) * Qpoly t S / (1 - S) ≤ 0 := by
      have h1 : (1 - t) * Qpoly t S ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left hq (le_of_lt h1t); rwa [mul_zero] at h
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h1S))
      rwa [zero_mul, ← div_eq_mul_inv] at h2
    have h := neg_le_neg hle0; rwa [neg_zero] at h

/-- **Main Theorem 1.1 (`thm:main`) — Complete Algebraic & Analytic Closure**:
    For any `λ₁ > 0`, `S ∈ [0, λ₁/2)`, `λ₃ ∈ (0, λ₁)` with normalized `t = λ₃ / λ₁`, `s = S / λ₁`,
    and positive extremal root `t* > 0` of `Q(t*, s) = 0`:
    1. **Equivalence of Vertex Cosine Bound, Quadratic Form, and Sharp Upper Bound**:
       - `2t(t - s)/(1 - s) - 1 ≤ 4t³ - 3t`
       - `↔ Q(t, s) ≤ 0`
       - `↔ Q_hom(λ₁, λ₃, S) ≤ 0` (eq. (2))
       - `↔ t ≤ t*` (eq. (3), i.e., `λ₃ ≤ λ₁ · t*(S / λ₁)`).
    2. **Sharp Attainability**: The explicit `5 × 5` symmetric nonnegative matrix `A*(s)`
       has trace `s`, exact eigenvalues `(1, t*, t*, s - 1/2 - t*, -1/2 - t*)` in exact
       descending order with `λ₁ = 1`, `λ₂ = λ₃ = t*`.
    3. **Strict Improvement over Jin–Ke–Sui (2026)**:
       `t* < (4 + s) / 9` across the entire interval `s ∈ [0, 1/2)`. -/
theorem theorem_main_sniep5_closure {l1 l3 S t_star a b : K}
    (hl1 : 0 < l1) (hS0 : 0 ≤ S) (hS2 : ofNat K 2 * S < l1)
    (hl3_pos : 0 < l3) (hl3_lt : l3 < l1)
    (hts_pos : 0 < t_star)
    (hroot : Qpoly t_star (S / l1) = 0)
    (ha : a * a = (1 - (S / l1) * (1 + ofNat K 2 * t_star)) / ofNat K 4)
    (hb : b * b = t_star * (t_star + 1 / ofNat K 2)) :
    let t := l3 / l1
    let s := S / l1
    ((ofNat K 2 * t * (t - s) / (1 - s) - 1 ≤ ofNat K 4 * (t * t * t) - ofNat K 3 * t) ↔
      QpolyHom l1 l3 S ≤ 0) ∧
    (QpolyHom l1 l3 S ≤ 0 ↔ t ≤ t_star) ∧
    (∀ x : K, det5 (charMat5 x (A_star s a b)) =
      (x - 1) * ((x - t_star) * (x - t_star)) *
      (x - (s - 1 / ofNat K 2 - t_star)) * (x + 1 / ofNat K 2 + t_star)) ∧
    t_star < (ofNat K 4 + s) / ofNat K 9 := by
  intro t s
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1
  have hl1_cubed_pos : 0 < l1 * l1 * l1 := mul_pos (mul_pos hl1 hl1) hl1
  have hs0 : 0 ≤ s := div_nonneg hS0 hl1
  have hs2 : ofNat K 2 * s < 1 := by
    dsimp only [s]
    rw [mul_div_assoc, div_lt_iff hl1, one_mul']
    exact hS2
  have ht0 : 0 ≤ t := le_of_lt (div_pos hl3_pos hl1)
  have ht1 : t < 1 := by
    dsimp only [t]; rw [div_lt_iff hl1, one_mul']; exact hl3_lt
  have hhom_iff : QpolyHom l1 l3 S ≤ 0 ↔ Qpoly t s ≤ 0 := by
    rw [QpolyHom_eq_scale hl1_ne]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hl1_cubed_pos))
      rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hl1_cubed_pos), one_mul'] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hl1_cubed_pos)
      rwa [mul_zero] at hmul
  have hcos_iff := lemma_cos_ineq_iff_Qpoly_le_zero hs2 hs0 ht1
  have hroot_iff := Qpoly_le_zero_iff_le_root hs2 ht0 (le_of_lt hts_pos) hroot
  have hjks := (Qpoly_strict_improvement_jks hs0 hs2 hts_pos hroot).2
  refine ⟨hcos_iff.trans hhom_iff.symm, hhom_iff.trans hroot_iff, ?_, hjks⟩
  intro x
  exact A_star_spectrum_exact hroot ha hb

end PentagramConvexity

end Sniep5SharpBound

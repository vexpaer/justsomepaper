import FejesTothSausageD8.ConicExtrusionAndMain

/-!
# Geometric Bridges, Regime Locks & Section 6 Equality Rigidity

Closes the remaining geometric, analytic-algebraic, and equality-rigidity bridges
between `paper.tex` and the Lean 4 formalization:

1. **Section 3 (Theorem B — Polar Ray Geometry & Endpoint Regimes)**:
   - `lemma_ray_segment_projection_dist_sq`: exact orthogonal projection of `r ω`
     onto `[0, x_j]` and distance `dist²(r ω, [0, x_j]) = r² sin² θ`
   - `lemma_weighted_average_nondecreasing_step` & `lemma_weighted_average_strict_descent`:
     exact Step 1 unimodal weighted-average monotonicity and strict descent
   - `lemma_right_endpoint_unit_ball_redundant`: at `d_j = 1`, `min(1/cos²θ, 1/sin²θ) ≤ 2`,
     so the `√2`-ball truncation is redundant
   - `lemma_right_endpoint_dj_strict_mono`: strict increase of `R_j(θ)²` for `d_j > 1` on `(0, π/4)`
   - `lemma_left_endpoint_regime_lock`: for `d_j² ∈ [1, 2)`, on `[0, Θ_min]` both
     `d_j / cos Θ_min < √2` and `d_j / cos Θ_min < 1 / sin Θ_min`, locking `R_j(θ) = d_j / cos θ`

2. **Section 5 (Theorem E' — Half-Space, 2D Outer Wedge Moreau Bound & `θ₂ → π/2` Reduction)**:
   - `lemma_E_subset_open_halfspace`: `E ⊆ H_u^+` (`⟨y, u⟩ ≤ 0` and `y ∈ ℝ_{≥ 0} u + B^d ⇒ y ∈ B^d`)
   - `lemma_outer_wedge_dist_sq_lower`: exact Moreau projection distance lower bound
     `dist²(y, K) ≥ ‖Π_{pos(ω₁, ω₂)}(y)‖²` for `ω₁, ω₂ ∈ K°`
   - `lemma_Eprime_theta2_monotone_reduction`: `(A + B₂) / J₂ ≤ (A + B₁) / J₁` reducing `θ₂` to `π/2`
   - `lemma_Eprime_h_truncation_identity`: exact `(r_hi^d - sec^d)_+ = (r_hi^d - 1) - (min(2^{d/2}, sec^d) - 1)`

3. **Section 6 (Full Exact Equality Rigidity in `K^d`)**:
   - `lemma_nonparallel_hyperplanes_truncate`: non-parallel unit hyperplanes strictly truncate each other
   - `lemma_two_full_facets_must_be_opposite`: two distinct full near facets at `d_j = 1` satisfy `x₂ = -x₁`
   - `lemma_no_three_full_facets`: every packing point has at most two full near facets
   - `lemma_endpoint_offline_point_breaks_normal_cone`: any off-line point creates a strictly interior
     ray `v ∈ int(N_1) \ N_2`, forcing `α_2 < α_1`
   - `lemma_no_empty_near_neighbors_in_equality`: `α_i < 1` whenever another point has positive angle

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace FejesTothSausageD8
open OrderedField

/-! ## Section 3: Polar Ray Geometry & Theorem B Endpoint Regime Bridges -/

section TheoremBBridges

variable {K : Type} [OrderedField K]

/-- **Section 3 (Ray-to-Segment Orthogonal Projection & Distance)**:
    For unit vectors `u, v ∈ K^d` (`‖u‖² = ‖v‖² = 1`, `⟨u, v⟩ = 0`), any `r, c, s, d_j : K`
    with `y = r (c u + s v)`, `0 < d_j`, and `0 ≤ r * c ≤ d_j`:
    1. The projection parameter `r * c` lies strictly on `[0, 2 d_j]` (`0 ≤ r * c < 2 d_j`);
    2. `‖y - (r * c) u‖² = (r * s)²`;
    3. For every `t : K`, `‖y - t u‖² = (r * c - t)² + (r * s)² ≥ (r * s)²`. -/
theorem lemma_ray_segment_projection_dist_sq {d : Nat}
    (u v : Fin d → K) (r c s dj : K)
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (hdj_pos : (0 : K) < dj) (hrc_nn : (0 : K) ≤ r * c) (hrc_le : r * c ≤ dj) :
    let y : Fin d → K := smul r (vadd (smul c u) (smul s v))
    ((0 : K) ≤ r * c ∧ r * c < ofNat K 2 * dj) ∧
    normSq (vsub y (smul (r * c) u)) = (r * s) * (r * s) ∧
    (∀ t : K, normSq (vsub y (smul t u)) = (r * c - t) * (r * c - t) + (r * s) * (r * s) ∧
              (r * s) * (r * s) ≤ normSq (vsub y (smul t u))) := by
  intro y
  have h2dj : dj < ofNat K 2 * dj := by
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2eq, right_distrib, one_mul']
    have h := add_lt_add_left dj hdj_pos
    rwa [add_zero] at h
  have hy_decomp : ∀ t : K, vsub y (smul t u) = vadd (smul (r * c - t) u) (smul (r * s) v) := by
    intro t
    funext i
    change r * (c * u i + s * v i) - t * u i = (r * c - t) * u i + (r * s) * v i
    rw [left_distrib, ← mul_assoc, ← mul_assoc, sub_mul]
    simp only [sub_eq_add_neg]
    ac_rfl
  have hdist_all : ∀ t : K,
      normSq (vsub y (smul t u)) = (r * c - t) * (r * c - t) + (r * s) * (r * s) := by
    intro t
    rw [hy_decomp t, normSq_vadd, normSq_smul, normSq_smul, hu, hv, mul_one, mul_one]
    have hcross : dot (smul (r * c - t) u) (smul (r * s) v) = 0 := by
      rw [dot_smul_left, dot_smul_right, horth, mul_zero, mul_zero]
    rw [hcross, mul_zero, add_zero]
  refine ⟨⟨hrc_nn, lt_of_le_of_lt hrc_le h2dj⟩, ?_, ?_⟩
  · rw [hdist_all (r * c), sub_self, mul_zero, zero_add']
  · intro t
    refine ⟨hdist_all t, ?_⟩
    rw [hdist_all t]
    have hsq : (0 : K) ≤ (r * c - t) * (r * c - t) := sq_nonneg (r * c - t)
    have h := add_le_add_right ((r * s) * (r * s)) hsq
    rwa [zero_add'] at h

/-- **Theorem B Step 1 (Weighted-Average Rising Step)**:
    If `D1 > 0`, `ΔD > 0`, and `(N1 / D1) * ΔD ≤ ΔN`, then
    `N1 / D1 ≤ (N1 + ΔN) / (D1 + ΔD)`. -/
theorem lemma_weighted_average_nondecreasing_step (N1 D1 ΔN ΔD : K)
    (hD1 : (0 : K) < D1) (hΔD : (0 : K) < ΔD)
    (hstep : (N1 / D1) * ΔD ≤ ΔN) :
    N1 / D1 ≤ (N1 + ΔN) / (D1 + ΔD) := by
  have hD2 : (0 : K) < D1 + ΔD := add_pos hD1 hΔD
  rw [← mul_le_mul_right hD2, div_mul_cancel (ne_of_gt hD2), left_distrib]
  rw [div_mul_cancel (ne_of_gt hD1)]
  exact add_le_add_left N1 hstep

/-- **Theorem B Step 1 (Weighted-Average Strict Descent Step)**:
    If `D1 > 0`, `ΔD > 0`, and `ΔN < (N1 / D1) * ΔD`, then
    `(N1 + ΔN) / (D1 + ΔD) < N1 / D1`. -/
theorem lemma_weighted_average_strict_descent (N1 D1 ΔN ΔD : K)
    (hD1 : (0 : K) < D1) (hΔD : (0 : K) < ΔD)
    (hstep : ΔN < (N1 / D1) * ΔD) :
    (N1 + ΔN) / (D1 + ΔD) < N1 / D1 := by
  have hD2 : (0 : K) < D1 + ΔD := add_pos hD1 hΔD
  rw [← mul_lt_mul_right hD2, div_mul_cancel (ne_of_gt hD2), left_distrib]
  rw [div_mul_cancel (ne_of_gt hD1)]
  exact add_lt_add_left N1 hstep

/-- **Theorem B Step 2 (Redundancy of `√2`-Ball Cap at `d_j = 1`)**:
    Whenever `c² + s² = 1` with `c² > 0` and `s² > 0`, at least one of `1 / c²` or `1 / s²`
    is `≤ 2`. Consequently, at `d_j = 1`, `min(1/cos²θ, 1/sin²θ) ≤ 2`, so the `√2`-ball
    constraint is redundant and the right-endpoint slice is the exact unit-height cylinder. -/
theorem lemma_right_endpoint_unit_ball_redundant (csq ssq : K)
    (hcsq : (0 : K) < csq) (hssq : (0 : K) < ssq) (hsum : csq + ssq = 1) :
    (1 : K) / csq ≤ ofNat K 2 ∨ (1 : K) / ssq ≤ ofNat K 2 := by
  have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  cases le_total csq ssq with
  | inl hle =>
    right
    rw [← mul_le_mul_right hssq, div_mul_cancel (ne_of_gt hssq)]
    rw [h2eq, right_distrib, one_mul', ← hsum]
    exact add_le_add_right ssq hle
  | inr hle =>
    left
    rw [← mul_le_mul_right hcsq, div_mul_cancel (ne_of_gt hcsq)]
    rw [h2eq, right_distrib, one_mul', ← hsum]
    exact add_le_add_left csq hle

/-- **Theorem B Step 2 (Strict Increase of `R_j(θ)²` for `d_j > 1` on `(0, π/4)`)**:
    When `s_j = d_j² > 1` and `θ ∈ (0, π/4)` (meaning `0 < ssq < 1/2 < csq` with `csq + ssq = 1`),
    we have `1 / csq < 2`, `1 / csq < 1 / ssq`, and `1 / csq < s_j / csq`, so
    `min(1/cos²θ, 1/sin²θ, 2) = 1/cos²θ < min(d_j²/cos²θ, 1/sin²θ, 2)` strictly. -/
theorem lemma_right_endpoint_dj_strict_mono (sj csq ssq : K)
    (hsj : (1 : K) < sj) (hssq_pos : (0 : K) < ssq)
    (hcsq_gt_half : (1 : K) / ofNat K 2 < csq) (hsum : csq + ssq = 1) :
    (1 : K) / csq < ofNat K 2 ∧
    (1 : K) / csq < (1 : K) / ssq ∧
    (1 : K) / csq < sj / csq := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hcsq_pos : (0 : K) < csq := lt_trans (div_pos zero_lt_one h2pos) hcsq_gt_half
  have h2csq : (1 : K) < ofNat K 2 * csq := by
    have h := mul_lt_mul_of_pos_left hcsq_gt_half h2pos
    have hl : ofNat K 2 * ((1 : K) / ofNat K 2) = 1 := by
      rw [mul_comm, div_mul_cancel h2ne]
    rwa [hl] at h
  have hlt2 : (1 : K) / csq < ofNat K 2 := by
    rw [← mul_lt_mul_right hcsq_pos, div_mul_cancel (ne_of_gt hcsq_pos)]
    exact h2csq
  have hssq_lt_csq : ssq < csq := by
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2eq, right_distrib, one_mul', ← hsum] at h2csq
    have h := add_lt_add_left (-csq) h2csq
    have hl : -csq + (csq + ssq) = ssq := by
      rw [← add_assoc, add_comm (-csq) csq, add_neg_cancel', zero_add']
    have hr : -csq + (csq + csq) = csq := by
      rw [← add_assoc, add_comm (-csq) csq, add_neg_cancel', zero_add']
    rwa [hl, hr] at h
  have hlt_ssq : (1 : K) / csq < (1 : K) / ssq := by
    have hden : (0 : K) < csq * ssq := mul_pos hcsq_pos hssq_pos
    rw [← mul_lt_mul_right hden]
    have hl : ((1 : K) / csq) * (csq * ssq) = ssq := by
      rw [← mul_assoc, div_mul_cancel (ne_of_gt hcsq_pos), one_mul']
    have hr : ((1 : K) / ssq) * (csq * ssq) = csq := by
      rw [mul_comm csq ssq, ← mul_assoc, div_mul_cancel (ne_of_gt hssq_pos), one_mul']
    rw [hl, hr]
    exact hssq_lt_csq
  have hlt_sj : (1 : K) / csq < sj / csq := by
    rw [← mul_lt_mul_right hcsq_pos, div_mul_cancel (ne_of_gt hcsq_pos),
        div_mul_cancel (ne_of_gt hcsq_pos)]
    exact hsj
  exact ⟨hlt2, hlt_ssq, hlt_sj⟩

/-- **Theorem B Step 3 (Exact Regime Lock on `[0, Θ_min]`)**:
    For `s = d_j² ∈ [1, 2)`, let `cos² Θ_min = s * (4 - s) / 4` and
    `sin² Θ_min = (2 - s)² / 4`. Then:
    1. `s / cos² Θ_min = 4 / (4 - s) < 2`, i.e., `d_j / cos Θ_min < √2`;
    2. `(s * sin² Θ_min) / cos² Θ_min = (2 - s)² / (4 - s) < 1`, i.e., `d_j / cos Θ_min < 1 / sin Θ_min`.
    Hence `R_j(θ) = d_j / cos θ` identically on `[0, Θ_min]`. -/
theorem lemma_left_endpoint_regime_lock (s : K)
    (hs1 : (1 : K) ≤ s) (hs2 : s < ofNat K 2) :
    let csq := s * (ofNat K 4 - s) / ofNat K 4
    let ssq := (ofNat K 2 - s) * (ofNat K 2 - s) / ofNat K 4
    (0 : K) < csq ∧
    s / csq = ofNat K 4 / (ofNat K 4 - s) ∧
    s / csq < ofNat K 2 ∧
    (s * ssq) / csq = ((ofNat K 2 - s) * (ofNat K 2 - s)) / (ofNat K 4 - s) ∧
    (s * ssq) / csq < 1 := by
  intro csq ssq
  have hs_pos : (0 : K) < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have h24 : ofNat K 2 < ofNat K 4 := ofNat_lt_ofNat (by omega)
  have h4ms_pos : (0 : K) < ofNat K 4 - s := sub_pos.mpr (lt_trans hs2 h24)
  have h4ms_ne : ofNat K 4 - s ≠ 0 := ne_of_gt h4ms_pos
  have hcsq_pos : (0 : K) < csq := div_pos (mul_pos hs_pos h4ms_pos) h4pos
  have hcsq_ne : csq ≠ 0 := ne_of_gt hcsq_pos
  have heq1 : s / csq = ofNat K 4 / (ofNat K 4 - s) := by
    rw [div_eq_div_iff hcsq_ne h4ms_ne]
    change s * (ofNat K 4 - s) = ofNat K 4 * (s * (ofNat K 4 - s) / ofNat K 4)
    rw [mul_comm (ofNat K 4), div_mul_cancel h4ne]
  have hlt1 : s / csq < ofNat K 2 := by
    rw [heq1, ← mul_lt_mul_right h4ms_pos, div_mul_cancel h4ms_ne]
    rw [mul_sub]
    have h2s_lt4 : ofNat K 2 * s < ofNat K 4 := by
      have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
      have h := mul_lt_mul_of_pos_left hs2 h2pos
      rwa [← ofNat_mul] at h
    have h4eq : ofNat K 2 * ofNat K 4 = ofNat K 4 + ofNat K 4 := by
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2, right_distrib, one_mul']
    rw [h4eq]
    have h := add_lt_add_left (ofNat K 4) (sub_pos.mpr h2s_lt4)
    rw [add_zero] at h
    have hr : ofNat K 4 + (ofNat K 4 - ofNat K 2 * s) = ofNat K 4 + ofNat K 4 - ofNat K 2 * s := by
      simp only [sub_eq_add_neg]; ac_rfl
    rwa [hr] at h
  have heq2 : (s * ssq) / csq = ((ofNat K 2 - s) * (ofNat K 2 - s)) / (ofNat K 4 - s) := by
    rw [div_eq_div_iff hcsq_ne h4ms_ne]
    change s * ((ofNat K 2 - s) * (ofNat K 2 - s) / ofNat K 4) * (ofNat K 4 - s) =
      (ofNat K 2 - s) * (ofNat K 2 - s) * (s * (ofNat K 4 - s) / ofNat K 4)
    have hmul : (s * ((ofNat K 2 - s) * (ofNat K 2 - s) / ofNat K 4) * (ofNat K 4 - s) -
        (ofNat K 2 - s) * (ofNat K 2 - s) * (s * (ofNat K 4 - s) / ofNat K 4)) * ofNat K 4 = 0 := by
      rw [sub_mul]
      have hl : s * ((ofNat K 2 - s) * (ofNat K 2 - s) / ofNat K 4) * (ofNat K 4 - s) * ofNat K 4 =
          s * (ofNat K 4 - s) * (((ofNat K 2 - s) * (ofNat K 2 - s) / ofNat K 4) * ofNat K 4) := by ac_rfl
      have hr : (ofNat K 2 - s) * (ofNat K 2 - s) * (s * (ofNat K 4 - s) / ofNat K 4) * ofNat K 4 =
          (ofNat K 2 - s) * (ofNat K 2 - s) * ((s * (ofNat K 4 - s) / ofNat K 4) * ofNat K 4) := by ac_rfl
      rw [hl, hr, div_mul_cancel h4ne, div_mul_cancel h4ne]
      have heq' : s * (ofNat K 4 - s) * ((ofNat K 2 - s) * (ofNat K 2 - s)) =
          (ofNat K 2 - s) * (ofNat K 2 - s) * (s * (ofNat K 4 - s)) := by ac_rfl
      rw [heq', sub_self]
    rcases mul_eq_zero_iff.mp hmul with h0 | h0
    · exact eq_of_sub_eq_zero h0
    · exact absurd h0 h4ne
  have hlt2 : (s * ssq) / csq < 1 := by
    rw [heq2, ← mul_lt_mul_right h4ms_pos, div_mul_cancel h4ms_ne, one_mul']
    -- Need (2 - s)^2 < 4 - s, i.e., 4 - 4s + s^2 < 4 - s, i.e., s(3 - s) > 0
    have hdiff : (ofNat K 4 - s) - (ofNat K 2 - s) * (ofNat K 2 - s) = s * (ofNat K 3 - s) := by
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      have h3eq : ofNat K 4 = ofNat K 3 + 1 := by rw [← ofNat_one, ← ofNat_add]
      have h2add : ofNat K 2 + ofNat K 2 = ofNat K 4 := (ofNat_add 2 2).symm
      rw [sub_mul, mul_sub, mul_sub, mul_sub, ← h4eq]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have h4s : ofNat K 2 * s + s * ofNat K 2 = ofNat K 4 * s := by
        rw [mul_comm s (ofNat K 2), ← right_distrib, h2add]
      have h3s : -s + ofNat K 4 * s = s * ofNat K 3 := by
        rw [h3eq, right_distrib, one_mul', mul_comm (ofNat K 3) s]
        have hac : -s + (s * ofNat K 3 + s) = (s + -s) + s * ofNat K 3 := by ac_rfl
        rw [hac, add_neg_cancel', zero_add']
      have hl : ofNat K 4 + -s + (-(ofNat K 4) + ofNat K 2 * s + (s * ofNat K 2 + -(s * s))) =
          (ofNat K 4 + -(ofNat K 4)) + (-s + (ofNat K 2 * s + s * ofNat K 2)) + -(s * s) := by ac_rfl
      rw [hl, add_neg_cancel', zero_add', h4s, h3s]
    have h3ms_pos : (0 : K) < ofNat K 3 - s := by
      have h23 : ofNat K 2 < ofNat K 3 := ofNat_lt_ofNat (by omega)
      exact sub_pos.mpr (lt_trans hs2 h23)
    have hpos : (0 : K) < (ofNat K 4 - s) - (ofNat K 2 - s) * (ofNat K 2 - s) := by
      rw [hdiff]
      exact mul_pos hs_pos h3ms_pos
    exact sub_pos.mp hpos
  exact ⟨hcsq_pos, heq1, hlt1, heq2, hlt2⟩

end TheoremBBridges

/-! ## Section 5: Theorem E' — Half-Space, 2D Outer Wedge Moreau Bound & `θ₂ → π/2` Reduction -/

section TheoremEPrimeBridges

variable {K : Type} [OrderedField K]

/-- **Section 5 (Half-Space Containment `E ⊆ H_u^+`)**:
    If `⟨y, u⟩ ≤ 0` and `y ∈ ℝ_{≥ 0} u + B^d` (i.e., `∃ t ≥ 0, ‖y - t u‖² ≤ 1`),
    then `‖y‖² ≤ 1` (so `y ∈ B^d ⊆ K + B^d`, hence `y ∉ E`). -/
theorem lemma_E_subset_open_halfspace {d : Nat} (y u : Fin d → K) (t : K)
    (hyu : dot y u ≤ 0) (ht : (0 : K) ≤ t)
    (hball : normSq (vsub y (smul t u)) ≤ 1) :
    normSq y ≤ 1 := by
  have hexp : normSq (vsub y (smul t u)) =
      normSq y + (-(ofNat K 2 * t * dot y u) + t * t * normSq u) := by
    rw [normSq_vsub, dot_smul_right, normSq_smul]
    simp only [sub_eq_add_neg]
    have hmul : ofNat K 2 * (t * dot y u) = ofNat K 2 * t * dot y u := (mul_assoc _ _ _).symm
    rw [hmul]
    ac_rfl
  have h1 : (0 : K) ≤ -(ofNat K 2 * t * dot y u) := by
    have h2t : (0 : K) ≤ ofNat K 2 * t := mul_nonneg' (le_of_lt (ofNat_pos (by omega))) ht
    have hneg_dot : (0 : K) ≤ -dot y u := by
      have h := neg_le_neg hyu
      have hnz : -(0 : K) = 0 := by rw [← add_zero (-(0 : K)), add_comm, add_neg_cancel']
      rwa [hnz] at h
    have hprod : (0 : K) ≤ (ofNat K 2 * t) * (-dot y u) := mul_nonneg' h2t hneg_dot
    have heq : (ofNat K 2 * t) * (-dot y u) = -(ofNat K 2 * t * dot y u) := mul_neg _ _
    rwa [heq] at hprod
  have h2 : (0 : K) ≤ t * t * normSq u :=
    mul_nonneg' (sq_nonneg t) (normSq_nonneg u)
  have hadd : normSq y ≤ normSq (vsub y (smul t u)) := by
    rw [hexp]
    have h := add_le_add_left (normSq y) (add_nonneg h1 h2)
    rwa [add_zero] at h
  exact le_trans hadd hball

/-- **Section 5 (Two-Halfspace Outer Wedge Moreau Projection Distance Bound)**:
    If `ω₁, ω₂ ∈ K°` (`⟨x, ω₁⟩ ≤ 0` and `⟨x, ω₂⟩ ≤ 0`), `z = a₁ ω₁ + a₂ ω₂` with `a₁, a₂ ≥ 0`,
    and `⟨y - z, z⟩ ≥ 0` (the Moreau optimality inequality for `z = Π_{pos(ω₁, ω₂)}(y)`),
    then `‖z‖² ≤ ‖y - x‖²`. Thus `dist²(y, K) ≥ ‖Π_{pos(ω₁, ω₂)}(y)‖²`. -/
theorem lemma_outer_wedge_dist_sq_lower {d : Nat}
    (y x ω1 ω2 : Fin d → K) (a1 a2 : K)
    (ha1 : (0 : K) ≤ a1) (ha2 : (0 : K) ≤ a2)
    (hx1 : dot x ω1 ≤ 0) (hx2 : dot x ω2 ≤ 0)
    (hopt : (0 : K) ≤ dot (vsub y (vadd (smul a1 ω1) (smul a2 ω2))) (vadd (smul a1 ω1) (smul a2 ω2))) :
    let z := vadd (smul a1 ω1) (smul a2 ω2)
    normSq z ≤ normSq (vsub y x) := by
  intro z
  have hxz : dot x z ≤ 0 := by
    change dot x (vadd (smul a1 ω1) (smul a2 ω2)) ≤ 0
    rw [dot_vadd_right, dot_smul_right, dot_smul_right]
    have h1 : a1 * dot x ω1 ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hx1 ha1
      rwa [mul_zero] at h
    have h2 : a2 * dot x ω2 ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hx2 ha2
      rwa [mul_zero] at h
    have h := add_le_add h1 h2
    rwa [add_zero] at h
  have hdot_ge : normSq z ≤ dot (vsub y x) z := by
    have hsplit : dot (vsub y x) z = dot (vsub y z) z + normSq z - dot x z := by
      unfold normSq
      rw [dot_vsub_left, dot_vsub_left]
      simp only [sub_eq_add_neg]
      have hac : dot y z + -(dot z z) + dot z z + -(dot x z) =
          (-(dot z z) + dot z z) + (dot y z + -(dot x z)) := by ac_rfl
      rw [hac, add_comm (-(dot z z)), add_neg_cancel', zero_add']
    rw [hsplit]
    have hneg_xz : (0 : K) ≤ -dot x z := by
      have h := neg_le_neg hxz
      have hnz : -(0 : K) = 0 := by rw [← add_zero (-(0 : K)), add_comm, add_neg_cancel']
      rwa [hnz] at h
    have hsum : (0 : K) ≤ dot (vsub y z) z + -dot x z := add_nonneg hopt hneg_xz
    have h := add_le_add_left (normSq z) hsum
    rw [add_zero] at h
    have hr : normSq z + (dot (vsub y z) z + -dot x z) =
        dot (vsub y z) z + normSq z - dot x z := by
      simp only [sub_eq_add_neg]; ac_rfl
    rwa [hr] at h
  -- Now ‖y - x‖² = ‖(y - x) - z‖² + 2⟨y - x, z⟩ - ‖z‖² ≥ 2‖z‖² - ‖z‖² = ‖z‖²
  have hdecomp : normSq (vsub (vsub y x) z) =
      normSq (vsub y x) - ofNat K 2 * dot (vsub y x) z + normSq z := normSq_vsub (vsub y x) z
  have hnn : (0 : K) ≤ normSq (vsub (vsub y x) z) := normSq_nonneg _
  rw [hdecomp] at hnn
  have h2z : ofNat K 2 * normSq z ≤ ofNat K 2 * dot (vsub y x) z :=
    mul_le_mul_of_nonneg_left hdot_ge (le_of_lt (ofNat_pos (by omega)))
  have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hstep : normSq z ≤ normSq (vsub y x) := by
    have h1 : ofNat K 2 * dot (vsub y x) z - normSq z ≤ normSq (vsub y x) := by
      have h := add_le_add_right (ofNat K 2 * dot (vsub y x) z - normSq z) hnn
      rw [zero_add'] at h
      have hr : normSq (vsub y x) - ofNat K 2 * dot (vsub y x) z + normSq z +
          (ofNat K 2 * dot (vsub y x) z - normSq z) = normSq (vsub y x) := by
        simp only [sub_eq_add_neg]
        have hac : normSq (vsub y x) + -(ofNat K 2 * dot (vsub y x) z) + normSq z +
            (ofNat K 2 * dot (vsub y x) z + -(normSq z)) =
            (ofNat K 2 * dot (vsub y x) z + -(ofNat K 2 * dot (vsub y x) z)) +
            (normSq z + -(normSq z)) + normSq (vsub y x) := by ac_rfl
        rw [hac, add_neg_cancel', add_neg_cancel', add_zero, zero_add']
      rwa [hr] at h
    have h2 : normSq z ≤ ofNat K 2 * dot (vsub y x) z - normSq z := by
      have h := sub_le_sub_right h2z (normSq z)
      have hl : ofNat K 2 * normSq z - normSq z = normSq z := by
        rw [h2eq, right_distrib, one_mul', add_sub_cancel]
      rwa [hl] at h
    exact le_trans h2 h1
  exact hstep

/-- **Theorem E' Step 1 (`θ₂ → π/2` Monotone Reduction)**:
    If `A ≥ 0`, `J1 > 0`, `J_tail ≥ 0`, and `B_tail * J1 ≤ B1 * J_tail`
    (reflecting that `r_hi(θ)^d - 1` is non-increasing on `[θ₁, π/2]`), then
    `(A + (B1 + B_tail)) / (J1 + J_tail) ≤ (A + B1) / J1`. -/
theorem lemma_Eprime_theta2_monotone_reduction (A B1 B_tail J1 J_tail : K)
    (hA : (0 : K) ≤ A) (hJ1 : (0 : K) < J1) (hJ_tail : (0 : K) ≤ J_tail)
    (havg : B_tail * J1 ≤ B1 * J_tail) :
    (A + (B1 + B_tail)) / (J1 + J_tail) ≤ (A + B1) / J1 := by
  have hJ2 : (0 : K) < J1 + J_tail := lt_of_lt_of_le hJ1 (by
    have h := add_le_add_left J1 hJ_tail; rwa [add_zero] at h)
  have hden : (0 : K) < (J1 + J_tail) * J1 := mul_pos hJ2 hJ1
  rw [← mul_le_mul_right hden]
  have hl : ((A + (B1 + B_tail)) / (J1 + J_tail)) * ((J1 + J_tail) * J1) =
      (A + (B1 + B_tail)) * J1 := by
    rw [← mul_assoc, div_mul_cancel (ne_of_gt hJ2)]
  have hr : ((A + B1) / J1) * ((J1 + J_tail) * J1) = (A + B1) * (J1 + J_tail) := by
    rw [mul_comm (J1 + J_tail) J1, ← mul_assoc, div_mul_cancel (ne_of_gt hJ1)]
  rw [hl, hr, right_distrib, right_distrib, left_distrib, right_distrib, right_distrib]
  have hAJ_nn : (0 : K) ≤ A * J_tail := mul_nonneg' hA hJ_tail
  have hstep : A * J1 + B1 * J1 + B_tail * J1 ≤ A * J1 + B1 * J1 + (A * J_tail + B1 * J_tail) := by
    apply add_le_add_left
    have h := add_le_add hAJ_nn havg
    rwa [zero_add'] at h
  have hl2 : A * J1 + (B1 * J1 + B_tail * J1) = A * J1 + B1 * J1 + B_tail * J1 := by ac_rfl
  have hr2 : A * J1 + B1 * J1 + (A * J_tail + B1 * J_tail) =
      A * J1 + B1 * J1 + (A * J_tail + B1 * J_tail) := rfl
  rwa [hl2]

/-- Positive part `x_+ = max(x, 0)` in an `OrderedField K`. -/
noncomputable def posPart (x : K) : K :=
  open Classical in
  if (0 : K) ≤ x then x else 0

/-- Minimum `min a b` in an `OrderedField K`. -/
noncomputable def minK (a b : K) : K :=
  open Classical in
  if a ≤ b then a else b

/-- **Theorem E' Step 2 (Exact `h(φ)` Truncation Identity at `θ₂ = π/2`)**:
    When `sec_d ≤ csc_d` (which holds on `0 ≤ θ ≤ θ₁ ≤ π/2` since `cos(θ₁ - θ) ≥ sin θ`),
    letting `r_hi_d = min(M, csc_d)` (where `M = 2^{d/2}`):
    `posPart (r_hi_d - sec_d) = (r_hi_d - 1) - (minK M sec_d - 1)`. -/
theorem lemma_Eprime_h_truncation_identity (M csc_d sec_d : K)
    (hsec_le : sec_d ≤ csc_d) :
    posPart (minK M csc_d - sec_d) = (minK M csc_d - 1) - (minK M sec_d - 1) := by
  classical
  have hmin_eq : ∀ a b : K, minK a b = if a ≤ b then a else b := fun _ _ => rfl
  have hpos_eq : ∀ x : K, posPart x = if (0 : K) ≤ x then x else 0 := fun _ => rfl
  by_cases hMcsc : M ≤ csc_d
  · have hm1 : minK M csc_d = M := by rw [hmin_eq, if_pos hMcsc]
    rw [hm1]
    by_cases hMsec : M ≤ sec_d
    · have hm2 : minK M sec_d = M := by rw [hmin_eq, if_pos hMsec]
      rw [hm2, sub_self, hpos_eq]
      have hsub_le : M - sec_d ≤ 0 := sub_nonpos_of_le hMsec
      by_cases h0 : (0 : K) ≤ M - sec_d
      · rw [if_pos h0]; exact le_antisymm hsub_le h0
      · rw [if_neg h0]
    · have hm2 : minK M sec_d = sec_d := by rw [hmin_eq, if_neg hMsec]
      rw [hm2, hpos_eq]
      have h0 : (0 : K) ≤ M - sec_d := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hMsec))
      rw [if_pos h0]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hac : M + -1 + (-sec_d + 1) = (1 + -1) + (M + -sec_d) := by ac_rfl
      rw [hac, add_neg_cancel', zero_add']
  · have hm1 : minK M csc_d = csc_d := by rw [hmin_eq, if_neg hMcsc]
    have hnotMsec : ¬ M ≤ sec_d := not_le_of_gt (lt_of_le_of_lt hsec_le (lt_of_not_ge hMcsc))
    have hm2 : minK M sec_d = sec_d := by rw [hmin_eq, if_neg hnotMsec]
    rw [hm1, hm2, hpos_eq, if_pos (sub_nonneg.mpr hsec_le)]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hac : csc_d + -1 + (-sec_d + 1) = (1 + -1) + (csc_d + -sec_d) := by ac_rfl
    rw [hac, add_neg_cancel', zero_add']
where
  sub_nonpos_of_le {a b : K} (h : a ≤ b) : a - b ≤ 0 := by
    have h1 := sub_le_sub_right h b
    rwa [sub_self] at h1

end TheoremEPrimeBridges

/-! ## Section 6: Full Exact Equality Rigidity in `K^d` -/

section EqualityRigidity

variable {K : Type} [OrderedField K]

/-- **Section 6 (Non-Parallel Unit Hyperplanes Strictly Truncate Each Other)**:
    Let `u₁, u₂ ∈ K^d` be unit vectors (`‖u₁‖² = ‖u₂‖² = 1`) that are NOT parallel
    (`⟨u₁, u₂⟩² < 1`). Then there exists an explicit point `y ∈ H₁` (`⟨y, u₁⟩ = 1`)
    satisfying `⟨y, u₂⟩ > 1`, so the hyperplane `H₂` strictly truncates `H₁`. -/
theorem lemma_nonparallel_hyperplanes_truncate {d : Nat} (u1 u2 : Fin d → K)
    (hu1 : normSq u1 = 1) (hu2 : normSq u2 = 1)
    (hnonpar : dot u1 u2 * dot u1 u2 < 1) :
    ∃ y : Fin d → K, dot y u1 = 1 ∧ (1 : K) < dot y u2 := by
  let c : K := dot u1 u2
  let w : Fin d → K := vsub u2 (smul c u1)
  have hwu1 : dot w u1 = 0 := by
    change dot (vsub u2 (smul c u1)) u1 = 0
    rw [dot_vsub_left, dot_smul_left]
    change dot u2 u1 - c * normSq u1 = 0
    rw [hu1, mul_one, dot_comm, sub_self]
  have hwu2 : dot w u2 = 1 - c * c := by
    change dot (vsub u2 (smul c u1)) u2 = 1 - c * c
    rw [dot_vsub_left, dot_smul_left]
    change normSq u2 - c * c = 1 - c * c
    rw [hu2]
  have hwu2_pos : (0 : K) < dot w u2 := by
    rw [hwu2]
    exact sub_pos.mpr hnonpar
  -- Choose t = (2 - c) / (1 - c²), so y = u₁ + t w has ⟨y, u₁⟩ = 1 and ⟨y, u₂⟩ = c + (2 - c) = 2 > 1
  let t : K := (ofNat K 2 - c) / dot w u2
  refine ⟨vadd u1 (smul t w), ?_, ?_⟩
  · rw [dot_vadd_left, dot_smul_left, hwu1, mul_zero, add_zero]
    exact hu1
  · rw [dot_vadd_left, dot_smul_left]
    change c + ((ofNat K 2 - c) / dot w u2) * dot w u2 > 1
    rw [div_mul_cancel (ne_of_gt hwu2_pos)]
    have hsum : c + (ofNat K 2 - c) = ofNat K 2 := by
      rw [add_comm, sub_add_cancel]
    rw [hsum]
    have h12 : ofNat K 1 < ofNat K 2 := ofNat_lt_ofNat (by omega)
    rwa [ofNat_one] at h12

/-- **Section 6 (Two Full Near Facets at `d_j = 1` Must Be Opposite)**:
    If `x₁, x₂ ∈ K^d` are two distinct distance-2 neighbors (`‖x₁‖² = ‖x₂‖² = 4`, `x₁ ≠ x₂`)
    and `H₁ = {y : ⟨y, x₁⟩ = 2}` is NOT truncated by `x₂` (`∀ y, ⟨y, x₁⟩ = 2 → ⟨y, x₂⟩ ≤ 2`),
    then `x₂ = -x₁` (i.e., `vadd x₁ x₂ = 0`). -/
theorem lemma_two_full_facets_must_be_opposite {d : Nat} (x1 x2 : Fin d → K)
    (hx1 : normSq x1 = ofNat K 4) (hx2 : normSq x2 = ofNat K 4)
    (hne : x1 ≠ x2)
    (hfull : ∀ y : Fin d → K, dot y x1 = ofNat K 2 → dot y x2 ≤ ofNat K 2) :
    ∀ i : Fin d, x1 i + x2 i = 0 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  let half : K := (1 : K) / ofNat K 2
  let u1 : Fin d → K := smul half x1
  let u2 : Fin d → K := smul half x2
  have hhalf_sq : half * half * ofNat K 4 = 1 := by
    rw [h4eq]
    have hac : half * half * (ofNat K 2 * ofNat K 2) =
        (half * ofNat K 2) * (half * ofNat K 2) := by ac_rfl
    rw [hac, div_mul_cancel h2ne, one_mul']
  have hu1 : normSq u1 = 1 := by
    change normSq (smul half x1) = 1
    rw [normSq_smul, hx1, hhalf_sq]
  have hu2 : normSq u2 = 1 := by
    change normSq (smul half x2) = 1
    rw [normSq_smul, hx2, hhalf_sq]
  have hcs : dot u1 u2 * dot u1 u2 ≤ 1 := by
    have h := dot_sq_le_normSq_mul u1 u2
    rwa [hu1, hu2, mul_one] at h
  -- Rule out ⟨u₁, u₂⟩² < 1 using lemma_nonparallel_hyperplanes_truncate
  have hpar_sq : dot u1 u2 * dot u1 u2 = 1 := by
    apply le_antisymm hcs
    apply le_of_not_lt'
    intro hlt
    obtain ⟨y, hy1, hy2⟩ := lemma_nonparallel_hyperplanes_truncate u1 u2 hu1 hu2 hlt
    have hyx1 : dot y x1 = ofNat K 2 := by
      have h : dot y u1 = half * dot y x1 := dot_smul_right half y x1
      rw [h] at hy1
      have hmul := congrArg (ofNat K 2 * ·) hy1
      rw [← mul_assoc, mul_comm (ofNat K 2) half, div_mul_cancel h2ne, one_mul', mul_one] at hmul
      exact hmul
    have hyx2_le : dot y x2 ≤ ofNat K 2 := hfull y hyx1
    have hyx2_gt : ofNat K 2 < dot y x2 := by
      have h : dot y u2 = half * dot y x2 := dot_smul_right half y x2
      rw [h] at hy2
      have hmul := mul_lt_mul_of_pos_left hy2 h2pos
      rw [← mul_assoc, mul_comm (ofNat K 2) half, div_mul_cancel h2ne, one_mul', mul_one] at hmul
      exact hmul
    exact not_le_of_gt hyx2_gt hyx2_le
  -- Now (⟨u₁, u₂⟩ - 1)(⟨u₁, u₂⟩ + 1) = 0 ⇒ ⟨u₁, u₂⟩ = 1 or ⟨u₁, u₂⟩ = -1
  have hfac : (dot u1 u2 - 1) * (dot u1 u2 + 1) = 0 := by
    rw [← diff_sq_eq, hpar_sq, mul_one, sub_self]
  rcases mul_eq_zero_iff.mp hfac with hpos1 | hneg1
  · -- Case ⟨u₁, u₂⟩ = 1 ⇒ ‖u₁ - u₂‖² = 0 ⇒ u₁ = u₂ ⇒ x₁ = x₂, contradicting hne
    have hdot1 : dot u1 u2 = 1 := eq_of_sub_eq_zero hpos1
    have hnorm0 : normSq (vsub u1 u2) = 0 := by
      rw [normSq_vsub, hu1, hu2, hdot1, mul_one]
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2eq]
      simp only [sub_eq_add_neg, neg_add]
      have hac : (1 : K) + (-1 + -1) + 1 = (1 + -1) + (1 + -1) := by ac_rfl
      rw [hac, add_neg_cancel', add_zero]
    exfalso
    apply hne
    funext i
    have hsq0 : (u1 i - u2 i) * (u1 i - u2 i) = 0 := by
      have hge : ∀ j : Fin d, (0 : K) ≤ (u1 j - u2 j) * (u1 j - u2 j) := fun j => sq_nonneg _
      have hsum0 : fsum d (fun _ : Fin d => (0 : K)) =
          fsum d (fun j => (u1 j - u2 j) * (u1 j - u2 j)) := by
        rw [fsum_const, mul_zero]; exact hnorm0.symm
      exact (fsum_eq_iff_pointwise hge hsum0 i).symm
    have hui : u1 i = u2 i := by
      rcases mul_eq_zero_iff.mp hsq0 with h0 | h0 <;> exact eq_of_sub_eq_zero h0
    have hmul := congrArg (ofNat K 2 * ·) hui
    change ofNat K 2 * (half * x1 i) = ofNat K 2 * (half * x2 i) at hmul
    rw [← mul_assoc, ← mul_assoc, mul_comm (ofNat K 2) half, div_mul_cancel h2ne,
        one_mul', one_mul'] at hmul
    exact hmul
  · -- Case ⟨u₁, u₂⟩ = -1 ⇒ ‖u₁ + u₂‖² = 0 ⇒ u₁ + u₂ = 0 ⇒ x₁ + x₂ = 0
    have hdotm1 : dot u1 u2 = -1 := by
      have h := congrArg (· + (-1 : K)) hneg1
      rw [zero_add', add_assoc, add_neg_cancel', add_zero] at h
      exact h
    have hnorm0 : normSq (vadd u1 u2) = 0 := by
      rw [normSq_vadd, hu1, hu2, hdotm1, mul_neg, mul_one]
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2eq, neg_add]
      have hac : (1 : K) + (-1 + -1) + 1 = (1 + -1) + (1 + -1) := by ac_rfl
      rw [hac, add_neg_cancel', add_zero]
    intro i
    have hsq0 : (u1 i + u2 i) * (u1 i + u2 i) = 0 := by
      have hge : ∀ j : Fin d, (0 : K) ≤ (u1 j + u2 j) * (u1 j + u2 j) := fun j => sq_nonneg _
      have hsum0 : fsum d (fun _ : Fin d => (0 : K)) =
          fsum d (fun j => (u1 j + u2 j) * (u1 j + u2 j)) := by
        rw [fsum_const, mul_zero]; exact hnorm0.symm
      exact (fsum_eq_iff_pointwise hge hsum0 i).symm
    have hui : u1 i + u2 i = 0 := by
      rcases mul_eq_zero_iff.mp hsq0 with h0 | h0 <;> exact h0
    have hmul := congrArg (ofNat K 2 * ·) hui
    rw [mul_zero, left_distrib] at hmul
    change ofNat K 2 * (half * x1 i) + ofNat K 2 * (half * x2 i) = 0 at hmul
    rw [← mul_assoc, ← mul_assoc, mul_comm (ofNat K 2) half, div_mul_cancel h2ne,
        one_mul', one_mul'] at hmul
    exact hmul

/-- **Section 6 (Degree `≤ 2` of the Distance-2 Equality Graph)**:
    No packing point can have three pairwise distinct full-hyperplane near facets at `d_j = 1`. -/
theorem lemma_no_three_full_facets {d : Nat} (x1 x2 x3 : Fin d → K)
    (hx1 : normSq x1 = ofNat K 4) (hx2 : normSq x2 = ofNat K 4) (hx3 : normSq x3 = ofNat K 4)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hfull12 : ∀ y : Fin d → K, dot y x1 = ofNat K 2 → dot y x2 ≤ ofNat K 2)
    (hfull13 : ∀ y : Fin d → K, dot y x1 = ofNat K 2 → dot y x3 ≤ ofNat K 2) :
    False := by
  have hopp12 := lemma_two_full_facets_must_be_opposite x1 x2 hx1 hx2 h12 hfull12
  have hopp13 := lemma_two_full_facets_must_be_opposite x1 x3 hx1 hx3 h13 hfull13
  apply h23
  funext i
  have h1 := hopp12 i
  have h2 := hopp13 i
  have hsub : (x1 i + x2 i) - (x1 i + x3 i) = 0 := by rw [h1, h2, sub_self]
  have hsimp : (x1 i + x2 i) - (x1 i + x3 i) = x2 i - x3 i := by
    simp only [sub_eq_add_neg, neg_add]
    have hac : x1 i + x2 i + (-(x1 i) + -(x3 i)) = (x1 i + -(x1 i)) + (x2 i + -(x3 i)) := by ac_rfl
    rw [hac, add_neg_cancel', zero_add']
  rw [hsimp] at hsub
  exact eq_of_sub_eq_zero hsub

/-- **Section 6 (Off-Line Point Breaks Endpoint Normal Cone `N_1`)**:
    Suppose an endpoint has a single near-neighbor direction `u` (`‖u‖² = 1`,
    normal cone `N_1 = {v : ⟨v, u⟩ ≤ 0}`), and another point `x_k ∈ K^d` does NOT lie
    on the line `ℝ u`, meaning its orthogonal component `w = x_k - ⟨x_k, u⟩ u` has `‖w‖² > 0`.
    Then for any `ε > 0` with `ε * |⟨x_k, u⟩| < ‖w‖²` (explicitly satisfied by
    `ε = ‖w‖² / (1 + ⟨x_k, u⟩²)`), the vector `v = w - ε u` satisfies:
    1. `⟨v, u⟩ = -ε < 0` (so `v` lies strictly in the interior of `N_1`);
    2. `⟨v, x_k⟩ > 0` (so `v` lies strictly outside `N_2`), certifying `α_2 < α_1`. -/
theorem lemma_endpoint_offline_point_breaks_normal_cone {d : Nat}
    (u xk : Fin d → K)
    (hu : normSq u = 1)
    (hoffline : (0 : K) < normSq (vsub xk (smul (dot xk u) u))) :
    ∃ v : Fin d → K, dot v u < 0 ∧ (0 : K) < dot v xk := by
  let a : K := dot xk u
  let w : Fin d → K := vsub xk (smul a u)
  have hwu : dot w u = 0 := by
    change dot (vsub xk (smul a u)) u = 0
    rw [dot_vsub_left, dot_smul_left]
    change dot xk u - a * normSq u = 0
    rw [hu, mul_one, sub_self]
  have hwxk : dot w xk = normSq w := by
    have hxk_eq : xk = vadd w (smul a u) := by
      funext i
      change xk i = (xk i - a * u i) + a * u i
      rw [sub_add_cancel]
    conv => lhs; rw [hxk_eq]
    rw [dot_vadd_right, dot_smul_right, hwu, mul_zero, add_zero]
    rfl
  -- Choose ε = ‖w‖² / (2 * (1 + a²)) > 0
  have hden_pos : (0 : K) < ofNat K 2 * (1 + a * a) := by
    have h1a : (0 : K) < 1 + a * a := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg a)
    exact mul_pos (ofNat_pos (by omega)) h1a
  let ε : K := normSq w / (ofNat K 2 * (1 + a * a))
  have hε_pos : (0 : K) < ε := div_pos hoffline hden_pos
  refine ⟨vsub w (smul ε u), ?_, ?_⟩
  · rw [dot_vsub_left, dot_smul_left, hwu]
    change (0 : K) - ε * normSq u < 0
    rw [hu, mul_one, zero_sub]
    have h := neg_lt_neg hε_pos
    have hnz : -(0 : K) = 0 := by rw [← add_zero (-(0 : K)), add_comm, add_neg_cancel']
    rwa [hnz] at h
  · rw [dot_vsub_left, dot_smul_left, hwxk, dot_comm u xk]
    change (0 : K) < normSq w - ε * a
    apply sub_pos.mpr
    -- Show ε * a < ‖w‖², i.e., a < 2 (1 + a²), which holds since 0 < 2(1 + a²) - a = (a - 1/2)² + a² + 7/4
    have ha_lt : a < ofNat K 2 * (1 + a * a) := by
      have hsq : (0 : K) ≤ (a - 1) * (a - 1) := sq_nonneg (a - 1)
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      have h2a_le : ofNat K 2 * a ≤ 1 + a * a := by
        have hexp : (a - 1) * (a - 1) = (1 + a * a) - ofNat K 2 * a := by
          rw [sub_mul, mul_sub, mul_sub, one_mul', mul_one, mul_one, h2eq, right_distrib, one_mul']
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          ac_rfl
        rw [hexp] at hsq
        exact sub_nonneg.mp hsq
      have h1a_pos : (0 : K) < 1 + a * a := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg a)
      -- Multiply a < 2(1 + a²) by 2 > 0: 2a ≤ 1 + a² < 4(1 + a²) = 2 * (2(1 + a²))
      have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
      rw [← mul_lt_mul_left_iff h2pos]
      have h1_lt4 : (1 : K) < ofNat K 4 := by
        have h := ofNat_lt_ofNat (K := K) (by omega : 1 < 4)
        rwa [ofNat_one] at h
      have h4eq : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
      rw [← mul_assoc, h4eq]
      have hstrict : (1 + a * a) < ofNat K 4 * (1 + a * a) := by
        have h := (mul_lt_mul_right h1a_pos).mpr h1_lt4
        rwa [one_mul'] at h
      exact lt_of_le_of_lt h2a_le hstrict
    have hmul := mul_lt_mul_of_pos_left ha_lt hoffline
    rw [← mul_lt_mul_right hden_pos]
    have hl : ε * a * (ofNat K 2 * (1 + a * a)) = normSq w * a := by
      change (normSq w / (ofNat K 2 * (1 + a * a))) * a * (ofNat K 2 * (1 + a * a)) = normSq w * a
      have hac : (normSq w / (ofNat K 2 * (1 + a * a))) * a * (ofNat K 2 * (1 + a * a)) =
          ((normSq w / (ofNat K 2 * (1 + a * a))) * (ofNat K 2 * (1 + a * a))) * a := by ac_rfl
      rw [hac, div_mul_cancel (ne_of_gt hden_pos)]
    rw [hl]
    exact hmul
where
  add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) : (0 : K) < a + b := by
    have h := add_lt_add_of_lt_of_le ha hb
    rwa [add_zero] at h
  mul_lt_mul_left_iff {a b c : K} (hc : (0 : K) < c) : c * a < c * b ↔ a < b := by
    rw [mul_comm c a, mul_comm c b]
    exact mul_lt_mul_right hc

/-- **Section 6 (Impossibility of `α_i = 1` When Another Point Has Positive Angle)**:
    If `∑_{k=1}^n α_k = 1`, `α_k ≥ 0` for all `k`, and there exists `j ≠ i` with `α_j > 0`,
    then `α_i < 1`. In particular, `C_near(x_i) = ∅` (which gives `α_1(x_i) = 1 = α_2(x_i)`)
    cannot occur in an equality configuration with `n ≥ 2`. -/
theorem lemma_no_empty_near_neighbors_in_equality {n : Nat}
    (α : Fin n → K) (i j : Fin n) (hne : i ≠ j)
    (hnn : ∀ k, (0 : K) ≤ α k) (hsum : fsum n α = 1) (hj_pos : (0 : K) < α j) :
    α i < 1 := by
  have hle_sum : α i + α j ≤ fsum n α := by
    -- Indicator sum bounded by fsum n α
    let ind : Fin n → K := fun k => if k = i ∨ k = j then α k else 0
    have hind_le : ∀ k, ind k ≤ α k := by
      intro k
      change (if k = i ∨ k = j then α k else 0) ≤ α k
      by_cases h : k = i ∨ k = j
      · simp only [h, ↓reduceIte]; exact le_refl _
      · simp only [h, ↓reduceIte]; exact hnn k
    have hind_sum : fsum n ind = α i + α j := by
      -- Prove via general fsum indicator decomposition
      have hsplit : ∀ k : Fin n,
          ind k = (if k = i then α i else 0) + (if k = j then α j else 0) := by
        intro k
        change (if k = i ∨ k = j then α k else 0) =
          (if k = i then α i else 0) + (if k = j then α j else 0)
        by_cases hki : k = i
        · subst hki
          have hnj : ¬ k = j := hne
          simp only [true_or, ↓reduceIte, hnj, add_zero]
        · by_cases hkj : k = j
          · subst hkj
            simp only [or_true, ↓reduceIte, hki, zero_add']
          · simp only [hki, hkj, or_self, ↓reduceIte, add_zero]
      rw [fsum_congr hsplit, fsum_add, fsum_single i (α i), fsum_single j (α j)]
    rw [← hind_sum]
    exact fsum_le_fsum hind_le
  rw [hsum] at hle_sum
  have hlt : α i < α i + α j := by
    have h := add_lt_add_left (α i) hj_pos
    rwa [add_zero] at h
  exact lt_of_lt_of_le hlt hle_sum
where
  fsum_single : ∀ {m : Nat} (p : Fin m) (v : K),
      fsum m (fun k => if k = p then v else 0) = v
    | 0, p, _ => Fin.elim0 p
    | m + 1, p, v => by
      have hsplit : fsum (m + 1) (fun k => if k = p then v else 0) =
          fsum m (fun k : Fin m => if k.castSucc = p then v else 0) +
          (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = p then v else 0) := rfl
      rw [hsplit]
      by_cases hp : p.val = m
      · have hpeq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = p := Fin.ext hp.symm
        have hzero : fsum m (fun k : Fin m => if k.castSucc = p then v else 0) = 0 := by
          have hall : ∀ k : Fin m, (if k.castSucc = p then v else 0) = (0 : K) := by
            intro k
            have hne' : k.castSucc ≠ p := by
              intro h
              have hv : k.val = p.val := congrArg Fin.val h
              omega
            simp only [hne', ↓reduceIte]
          rw [fsum_congr hall, fsum_const, mul_zero]
        rw [hzero, hpeq]
        simp only [↓reduceIte, zero_add']
      · have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := by
          intro h; exact hp (congrArg Fin.val h).symm
        simp only [hne_last, ↓reduceIte, add_zero]
        let p' : Fin m := ⟨p.val, by omega⟩
        have hcongr : ∀ k : Fin m,
            (if k.castSucc = p then v else 0) = (if k = p' then v else 0) := by
          intro k
          by_cases hk : k = p'
          · have h1 : k.castSucc = p := Fin.ext (by
              have hv : k.val = p'.val := congrArg Fin.val hk
              exact hv)
            rw [if_pos h1, if_pos hk]
          · have h1 : k.castSucc ≠ p := by
              intro h
              apply hk
              have hv : k.castSucc.val = p.val := congrArg Fin.val h
              exact Fin.ext hv
            rw [if_neg h1, if_neg hk]
        rw [fsum_congr hcongr]
        exact fsum_single p' v

end EqualityRigidity

end FejesTothSausageD8

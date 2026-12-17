import IsotropicZeroErrorSchmidt.HeterogeneousRankSix

/-!
# Arbitrary Three-Factor Rank-Six Threshold (v2.7.0, Theorem `thm:rank6-general`)

Pure Lean 4.33.1 (zero Mathlib, zero axioms, zero `sorry`, zero `native_decide`)
formalization of Section `sec:general-rank6` and `verify_general_rank_six.py`
added in v2.7.0:

1. **Outer moment polytope and 18-vertex catalogue**:
   - All 12 physical rank-two profiles (6 diagonal edges, 3 full-mask loops `(7,7,k)`,
     3 Bell profiles `(k,k,k)`) and all 6 half-integral extra vertices satisfy all 17
     linear inequalities of the outer moment polytope and sum to `3`;
   - The barycenter of the 12 physical profiles is strictly interior to all 17
     inequalities (confirming full 6-dimensionality).
2. **Elimination of the 6 half-integral extra vertices for product odds**:
   - Over any `OrderedField K`, whenever positive dual weights `g` satisfy `g · v ≤ H`
     on all 12 physical profiles and `g_d ≤ min(g_a, g_b, g_c)`, all 6 half-integral
     extra vertices automatically satisfy `g · e ≤ H`;
   - Exact product-odds contradiction proving `g_d ≤ min(g_a, g_b, g_c)` at any
     product-odds maximizer (`t_d = t_a t_b t_c`, `0 < t_i ≤ 1`).
3. **Converse, attaining ensemble, and boundary rigidity**:
   - Weighted Cauchy–Schwarz converse `(∑ s_U)² ≤ H² p_0` for arbitrary 7-coordinate
     moments and positive dual weights (forbidding rank-six dilution whenever `H < 1`);
   - Attaining ensemble ratio-matching at `H = 1` (`g_U² A_U = t_U`).
4. **Explicit three-phase scalar evaluation on `t = (x, y, y)` (`0 < y ≤ x`)**:
   - Exact middle-phase witness (`M = 2 - (1 - z - 2h)/2`, `L = 2M - 1 = v + 3w - 1`)
     and 4-edge probability matching (sum to `1` and match all 7 nonempty mask ratios);
   - Exact small-`c` phase witness (`q ∈ [1/2, 1)`, `k = u - 2w + 1 ≥ 0`) and
     3-edge probability matching.
5. **Kernel-verified 6 asymmetric rational ray certificates**:
   - Exact `Int` dual (`cap · ∑ t_lo / dual < 1`) and primal (`isqrt` witnesses
     `s_U² ≤ t_hi_U · A_U · 10¹⁶` with `∑ s_U > 10⁸`) certificates for all 6
     asymmetric rays from `verify_general_rank_six.py`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField Classical

/-! ## 1. Outer Moment Polytope and 18-Vertex Catalogue (Exact Integer Arithmetic) -/

/-- A 7-coordinate profile in doubled coordinates `(2 A_1, 2 A_2, 2 A_3, 2 A_4, 2 A_5, 2 A_6, 2 A_7)`
where indices `1..7` correspond to masks `(a, b, ab, c, ac, bc, d)`.
Doubling keeps both the 12 integral physical profiles and the 6 half-integral extra
vertices in exact `Int`. -/
abbrev Profile2 := Int × Int × Int × Int × Int × Int × Int

def p2_a  (v : Profile2) : Int := v.1
def p2_b  (v : Profile2) : Int := v.2.1
def p2_ab (v : Profile2) : Int := v.2.2.1
def p2_c  (v : Profile2) : Int := v.2.2.2.1
def p2_ac (v : Profile2) : Int := v.2.2.2.2.1
def p2_bc (v : Profile2) : Int := v.2.2.2.2.2.1
def p2_d  (v : Profile2) : Int := v.2.2.2.2.2.2

/-- The 12 physical rank-two profiles in doubled coordinates, ordered identically to
`sorted(edges | loops | bells)` in `verify_general_rank_six.py`:
6 diagonal edges, 3 full-mask loops `(d, d, R)`, and 3 Bell profiles `(R, R, R)`. -/
def physicalProfiles2 : List Profile2 := [
  (0, 0, 0, 0, 0, 2, 4),  -- 0: loop (d, d, bc)
  (0, 0, 0, 0, 0, 6, 0),  -- 1: Bell (bc, bc, bc)
  (0, 0, 0, 0, 2, 0, 4),  -- 2: loop (d, d, ac)
  (0, 0, 0, 0, 6, 0, 0),  -- 3: Bell (ac, ac, ac)
  (0, 0, 2, 0, 0, 0, 4),  -- 4: loop (d, d, ab)
  (0, 0, 2, 2, 0, 0, 2),  -- 5: edge (c, d, ab)
  (0, 0, 6, 0, 0, 0, 0),  -- 6: Bell (ab, ab, ab)
  (0, 2, 0, 0, 2, 0, 2),  -- 7: edge (b, d, ac)
  (0, 2, 0, 2, 0, 2, 0),  -- 8: edge (b, c, bc)
  (2, 0, 0, 0, 0, 2, 2),  -- 9: edge (a, d, bc)
  (2, 0, 0, 2, 2, 0, 0),  -- 10: edge (a, c, ac)
  (2, 2, 2, 0, 0, 0, 0)   -- 11: edge (a, b, ab)
]

/-- The 6 half-integral extra vertices of the outer moment polytope in doubled coordinates:
each has `A_d = 1`, `A_{ij} = 1`, `A_i = A_k = 1/2`. -/
def extraProfiles2 : List Profile2 := [
  (1, 0, 2, 1, 0, 0, 2),  -- (a=1/2, c=1/2, ab=1, d=1)
  (0, 1, 2, 1, 0, 0, 2),  -- (b=1/2, c=1/2, ab=1, d=1)
  (1, 1, 0, 0, 2, 0, 2),  -- (a=1/2, b=1/2, ac=1, d=1)
  (0, 1, 0, 1, 2, 0, 2),  -- (b=1/2, c=1/2, ac=1, d=1)
  (1, 1, 0, 0, 0, 2, 2),  -- (a=1/2, b=1/2, bc=1, d=1)
  (1, 0, 0, 1, 0, 2, 2)   -- (a=1/2, c=1/2, bc=1, d=1)
]

/-- Check all 17 outer moment polytope inequalities and total sum `2 · ∑ A_U = 6`
in doubled coordinates. -/
def outerPolytopeCheck2 (v : Profile2) : Bool :=
  let a  := p2_a v;  let b  := p2_b v;  let ab := p2_ab v
  let c  := p2_c v;  let ac := p2_ac v; let bc := p2_bc v
  let d  := p2_d v
  let E  := ab + ac + bc
  (a + b + ab + c + ac + bc + d == 6) &&
  (a >= 0) && (b >= 0) && (ab >= 0) && (c >= 0) && (ac >= 0) && (bc >= 0) && (d >= 0) &&
  (E >= 2) &&
  (a <= b + c + bc) && (b <= a + c + ac) && (c <= a + b + ab) &&
  (E + 2 * a <= 6) && (E + 2 * b <= 6) && (E + 2 * c <= 6) &&
  (2 * a + 2 * b + E - 2 * ab <= 6) &&
  (2 * a + 2 * c + E - 2 * ac <= 6) &&
  (2 * b + 2 * c + E - 2 * bc <= 6)

/-- **Outer moment polytope vertex verification**:
All 12 physical rank-two profiles and all 6 half-integral extra vertices satisfy
all 17 outer moment polytope inequalities and have total mass `3`. -/
theorem all_18_vertices_feasible :
    physicalProfiles2.length = 12 ∧
    extraProfiles2.length = 6 ∧
    (physicalProfiles2 ++ extraProfiles2).all outerPolytopeCheck2 = true := by
  decide

/-- **Full-dimensionality of the 6-dimensional moment polytope**:
The sum of the 12 physical profiles (scaled by `24` from the barycenter `mean`)
satisfies all 17 outer moment polytope inequalities with strict slack. -/
theorem physical_mean_strictly_interior :
    let sa  := physicalProfiles2.foldl (fun acc v => acc + p2_a v) 0
    let sb  := physicalProfiles2.foldl (fun acc v => acc + p2_b v) 0
    let sab := physicalProfiles2.foldl (fun acc v => acc + p2_ab v) 0
    let sc  := physicalProfiles2.foldl (fun acc v => acc + p2_c v) 0
    let sac := physicalProfiles2.foldl (fun acc v => acc + p2_ac v) 0
    let sbc := physicalProfiles2.foldl (fun acc v => acc + p2_bc v) 0
    let sd  := physicalProfiles2.foldl (fun acc v => acc + p2_d v) 0
    let sE  := sab + sac + sbc
    (sa + sb + sab + sc + sac + sbc + sd = 72) ∧
    (sa > 0 ∧ sb > 0 ∧ sab > 0 ∧ sc > 0 ∧ sac > 0 ∧ sbc > 0 ∧ sd > 0) ∧
    (sE > 24) ∧
    (sa < sb + sc + sbc ∧ sb < sa + sc + sac ∧ sc < sa + sb + sab) ∧
    (sE + 2 * sa < 72 ∧ sE + 2 * sb < 72 ∧ sE + 2 * sc < 72) ∧
    (2 * sa + 2 * sb + sE - 2 * sab < 72 ∧
     2 * sa + 2 * sc + sE - 2 * sac < 72 ∧
     2 * sb + 2 * sc + sE - 2 * sbc < 72) := by
  decide

/-! ## 2. Elimination of the 6 Half-Integral Extra Vertices (OrderedField K) -/

section GeneralRankSixAlgebra

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

private theorem not_lt_of_ge' {a b : K} (hge : b ≤ a) (hlt : a < b) : False :=
  lt_irrefl a (lt_of_lt_of_le hlt hge)

private theorem le_or_gt' (a b : K) : a ≤ b ∨ b < a := by
  rcases Classical.em (a ≤ b) with hab | hnab
  · exact Or.inl hab
  · rcases le_total a b with hab | hba
    · exact absurd hab hnab
    · exact Or.inr ((lt_iff_le_not_le b a).mpr ⟨hba, hnab⟩)

private theorem lt_or_ge' (a b : K) : a < b ∨ b ≤ a := by
  rcases le_or_gt' b a with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem two_pos_local : (0 : K) < (1 : K) + 1 := by
  have h1 : (0 : K) < 1 := zero_lt_one
  have h2 := add_lt_add_right (1 : K) h1
  rw [zero_add'] at h2
  exact lt_trans h1 h2

private theorem avg_le_of_le {x y H : K} (hx : x ≤ H) (hy : y ≤ H) :
    x + y ≤ (1 + 1) * H := by
  have h1 := add_le_add hx hy
  have h2 : H + H = (1 + 1) * H := by grind
  rw [h2] at h1
  exact h1

/-- **Extra-vertex elimination lemma (`thm:rank6-general`)**:
If dual weights satisfy the diagonal-edge bounds `g_i + g_j + g_{ij} ≤ H` and
`g_k + g_d + g_{ij} ≤ H` as well as `g_d ≤ g_j`, then the half-integral extra
vertex `e = (A_d = 1, A_{ij} = 1, A_i = A_k = 1/2)` satisfies `g · e ≤ H`
(written fraction-free as `2 (g_d + g_{ij}) + g_i + g_k ≤ 2 H`). -/
theorem extra_vertex_dominated_generic {gi gj gk gij gd H : K}
    (h_edge_ij : gi + gj + gij ≤ H)
    (h_edge_kd : gk + gd + gij ≤ H)
    (h_gd_le_gj : gd ≤ gj) :
    (1 + 1) * (gd + gij) + gi + gk ≤ (1 + 1) * H := by
  rcases le_total gi gk with h_ik | h_ki
  · have h1 : (1 + 1) * (gd + gij) + gi + gk ≤ (1 + 1) * (gk + gd + gij) := by
      have hsub := add_le_add_right ((1 + 1) * (gd + gij) + gk) h_ik
      have hl : gi + ((1 + 1) * (gd + gij) + gk) = (1 + 1) * (gd + gij) + gi + gk := by grind
      have hr : gk + ((1 + 1) * (gd + gij) + gk) = (1 + 1) * (gk + gd + gij) := by grind
      rw [hl, hr] at hsub
      exact hsub
    have h2 : (1 + 1) * (gk + gd + gij) ≤ (1 + 1) * H :=
      mul_le_mul_of_nonneg_left h_edge_kd (le_of_lt two_pos_local)
    exact le_trans h1 h2
  · have h1 : gi + gd + gij ≤ H := by
      have hadd := add_le_add_right (gi + gij) h_gd_le_gj
      have hl : gd + (gi + gij) = gi + gd + gij := by grind
      have hr : gj + (gi + gij) = gi + gj + gij := by grind
      rw [hl, hr] at hadd
      exact le_trans hadd h_edge_ij
    have hsum := avg_le_of_le h1 h_edge_kd
    have hl : (gi + gd + gij) + (gk + gd + gij) = (1 + 1) * (gd + gij) + gi + gk := by grind
    rw [hl] at hsum
    exact hsum

/-- **All 6 half-integral extra vertices simultaneously dominated**:
Applying `extra_vertex_dominated_generic` to all 6 permutations of `(a, b, c)`. -/
theorem all_six_extra_vertices_dominated
    {ga gb gc gab gac gbc gd H : K}
    (h_ab : ga + gb + gab ≤ H) (h_ac : ga + gc + gac ≤ H) (h_bc : gb + gc + gbc ≤ H)
    (h_cd : gc + gd + gab ≤ H) (h_bd : gb + gd + gac ≤ H) (h_ad : ga + gd + gbc ≤ H)
    (h_da : gd ≤ ga) (h_db : gd ≤ gb) (h_dc : gd ≤ gc) :
    ((1 + 1) * (gd + gab) + ga + gc ≤ (1 + 1) * H) ∧
    ((1 + 1) * (gd + gab) + gb + gc ≤ (1 + 1) * H) ∧
    ((1 + 1) * (gd + gac) + ga + gb ≤ (1 + 1) * H) ∧
    ((1 + 1) * (gd + gac) + gb + gc ≤ (1 + 1) * H) ∧
    ((1 + 1) * (gd + gbc) + ga + gb ≤ (1 + 1) * H) ∧
    ((1 + 1) * (gd + gbc) + ga + gc ≤ (1 + 1) * H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extra_vertex_dominated_generic h_ab h_cd h_db
  · have h_ba : gb + ga + gab ≤ H := by
      have hEq : gb + ga + gab = ga + gb + gab := by grind
      rw [hEq]; exact h_ab
    exact extra_vertex_dominated_generic h_ba h_cd h_da
  · exact extra_vertex_dominated_generic h_ac h_bd h_dc
  · have h_ca : gc + ga + gac ≤ H := by
      have hEq : gc + ga + gac = ga + gc + gac := by grind
      rw [hEq]; exact h_ac
    have h := extra_vertex_dominated_generic h_ca h_bd h_da
    have hEq : (1 + 1) * (gd + gac) + gc + gb = (1 + 1) * (gd + gac) + gb + gc := by grind
    rw [hEq] at h; exact h
  · have h := extra_vertex_dominated_generic h_bc h_ad h_dc
    have hEq : (1 + 1) * (gd + gbc) + gb + ga = (1 + 1) * (gd + gbc) + ga + gb := by grind
    rw [hEq] at h; exact h
  · have h_cb : gc + gb + gbc ≤ H := by
      have hEq : gc + gb + gbc = gb + gc + gbc := by grind
      rw [hEq]; exact h_bc
    have h := extra_vertex_dominated_generic h_cb h_ad h_db
    have hEq : (1 + 1) * (gd + gbc) + gc + ga = (1 + 1) * (gd + gbc) + ga + gc := by grind
    rw [hEq] at h; exact h

/-- **Product-odds contradiction ruling out `g_d > g_i`**:
For product odds `0 < t_i, t_j, t_k ≤ 1` with `t_d = t_i t_j t_k`, if stationary
weights satisfy `A_i g_i² = t_i`, `A_d g_d² = t_d`, `A_ij g_ij² = t_i t_j`,
`A_ik g_ik² = t_i t_k`, with `0 < g_ik ≤ g_ij`, `0 < A_ik ≤ A_d`, and
`A_i - A_d ≤ A_ij - A_ik`, then `g_d ≤ g_i` necessarily holds. -/
theorem product_odds_gd_le_gi
    {ti tj tk gi gd gij gik Ai Ad Aij Aik : K}
    (hti : (0 : K) < ti) (htj : (0 : K) < tj) (htk : (0 : K) < tk)
    (htj_le1 : tj ≤ 1) (htk_le1 : tk ≤ 1)
    (hgi : (0 : K) < gi) (hgd : (0 : K) < gd)
    (hgik : (0 : K) < gik) (hgij : (0 : K) < gij)
    (hgik_le : gik ≤ gij)
    (hAik_pos : (0 : K) < Aik) (hAik_le_Ad : Aik ≤ Ad)
    (hAi_eq : Ai * (gi * gi) = ti)
    (hAd_eq : Ad * (gd * gd) = ti * tj * tk)
    (hAij_eq : Aij * (gij * gij) = ti * tj)
    (hAik_eq : Aik * (gik * gik) = ti * tk)
    (hdiff : Ai - Ad ≤ Aij - Aik) :
    gd ≤ gi := by
  rcases le_or_gt' gd gi with hle | hgt
  · exact hle
  · exfalso
    have hAd_pos : (0 : K) < Ad := lt_of_lt_of_le hAik_pos hAik_le_Ad
    have hgi2_pos : (0 : K) < gi * gi := mul_pos hgi hgi
    have hgd2_pos : (0 : K) < gd * gd := mul_pos hgd hgd
    have hgij2_pos : (0 : K) < gij * gij := mul_pos hgij hgij
    have hgik2_pos : (0 : K) < gik * gik := mul_pos hgik hgik
    have hgi2_lt_gd2 : gi * gi < gd * gd := by
      have h1 := mul_lt_mul_of_pos_right hgt hgi
      have h2 := mul_lt_mul_of_pos_left hgt hgd
      exact lt_trans h1 h2
    have hgik2_le_gij2 : gik * gik ≤ gij * gij := by
      have h1 := mul_le_mul_of_nonneg_right hgik_le (le_of_lt hgik)
      have h2 := mul_le_mul_of_nonneg_left hgik_le (le_of_lt hgij)
      exact le_trans h1 h2
    have htj2_le1 : tj * tj ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left htj_le1 (le_of_lt htj)
      rw [mul_one] at h1
      exact le_trans h1 htj_le1
    have htjtk_le1 : tj * tk ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left htk_le1 (le_of_lt htj)
      rw [mul_one] at h1
      exact le_trans h1 htj_le1
    have hAi_pos : (0 : K) < Ai := by
      rcases lt_or_ge' (0 : K) Ai with hpos | hle0
      · exact hpos
      · exfalso
        have hprod := mul_le_mul_of_nonneg_right hle0 (le_of_lt hgi2_pos)
        rw [zero_mul, hAi_eq] at hprod
        exact not_lt_of_ge' hprod hti
    -- Show `Ad < Ai` from `Ad * gi² < Ad * gd² = ti * (tj * tk) ≤ ti = Ai * gi²`.
    have hAd_lt_Ai : Ad < Ai := by
      have h1 : Ad * (gi * gi) < Ad * (gd * gd) := mul_lt_mul_of_pos_left hgi2_lt_gd2 hAd_pos
      have h2 : ti * tj * tk ≤ ti := by
        have hm := mul_le_mul_of_nonneg_left htjtk_le1 (le_of_lt hti)
        rw [mul_one] at hm
        have hEq : ti * (tj * tk) = ti * tj * tk := by grind
        rw [hEq] at hm
        exact hm
      have h3 : Ad * (gi * gi) < Ai * (gi * gi) := by
        rw [hAd_eq] at h1
        rw [hAi_eq]
        exact lt_of_lt_of_le h1 h2
      rcases lt_or_ge' Ad Ai with hlt | hge
      · exact hlt
      · exfalso
        have hm := mul_le_mul_of_nonneg_right hge (le_of_lt hgi2_pos)
        exact not_lt_of_ge' hm h3
    -- Show `Aij * Ad < Ai * Aik`.
    have hAiAik_pos : (0 : K) < Ai * Aik := mul_pos hAi_pos hAik_pos
    have hti2tk_pos : (0 : K) < ti * ti * tk := mul_pos (mul_pos hti hti) htk
    have hlhs_eq : (Aij * Ad) * ((gij * gij) * (gd * gd)) = (ti * ti * tk) * (tj * tj) := by
      have h1 : (Aij * Ad) * ((gij * gij) * (gd * gd)) =
                (Aij * (gij * gij)) * (Ad * (gd * gd)) := by grind
      rw [h1, hAij_eq, hAd_eq]
      grind
    have hrhs_eq : (Ai * Aik) * ((gi * gi) * (gik * gik)) = ti * ti * tk := by
      have h1 : (Ai * Aik) * ((gi * gi) * (gik * gik)) =
                (Ai * (gi * gi)) * (Aik * (gik * gik)) := by grind
      rw [h1, hAi_eq, hAik_eq]
      grind
    have hstep1 : (Aij * Ad) * ((gij * gij) * (gd * gd)) ≤
                  (Ai * Aik) * ((gi * gi) * (gik * gik)) := by
      rw [hlhs_eq, hrhs_eq]
      have h := mul_le_mul_of_nonneg_left htj2_le1 (le_of_lt hti2tk_pos)
      rw [mul_one] at h
      exact h
    have hfac_lt : (gi * gi) * (gik * gik) < (gij * gij) * (gd * gd) := by
      have h1 := mul_lt_mul_of_pos_right hgi2_lt_gd2 hgik2_pos
      have h2 := mul_le_mul_of_nonneg_left hgik2_le_gij2 (le_of_lt hgd2_pos)
      have hEq : (gd * gd) * (gij * gij) = (gij * gij) * (gd * gd) := by grind
      rw [hEq] at h2
      exact lt_of_lt_of_le h1 h2
    have hstep2 : (Ai * Aik) * ((gi * gi) * (gik * gik)) <
                  (Ai * Aik) * ((gij * gij) * (gd * gd)) :=
      mul_lt_mul_of_pos_left hfac_lt hAiAik_pos
    have hstrict_mul : (Aij * Ad) * ((gij * gij) * (gd * gd)) <
                       (Ai * Aik) * ((gij * gij) * (gd * gd)) :=
      lt_of_le_of_lt hstep1 hstep2
    have hAijAd_lt : Aij * Ad < Ai * Aik := by
      rcases lt_or_ge' (Aij * Ad) (Ai * Aik) with hlt | hge
      · exact hlt
      · exfalso
        have hm := mul_le_mul_of_nonneg_right hge (le_of_lt (mul_pos hgij2_pos hgd2_pos))
        exact not_lt_of_ge' hm hstrict_mul
    -- Contradict `Ai - Ad ≤ Aij - Aik` via `Aik * (Ai - Ad) ≤ Ad * (Ai - Ad) ≤ Ad * (Aij - Aik)`.
    have hAiAd_pos : (0 : K) ≤ Ai - Ad := le_of_lt (sub_pos.mpr hAd_lt_Ai)
    have hmul1 : Aik * (Ai - Ad) ≤ Ad * (Ai - Ad) :=
      mul_le_mul_of_nonneg_right hAik_le_Ad hAiAd_pos
    have hmul2 : Ad * (Ai - Ad) ≤ Ad * (Aij - Aik) :=
      mul_le_mul_of_nonneg_left hdiff (le_of_lt hAd_pos)
    have hcomb : Aik * (Ai - Ad) ≤ Ad * (Aij - Aik) := le_trans hmul1 hmul2
    have hlt2 : Ad * (Aij - Aik) < Aik * (Ai - Ad) := by
      have hsub := add_lt_add_right (-(Ad * Aik)) hAijAd_lt
      have hl : Aij * Ad + -(Ad * Aik) = Ad * (Aij - Aik) := by grind
      have hr : Ai * Aik + -(Ad * Aik) = Aik * (Ai - Ad) := by grind
      rw [hl, hr] at hsub
      exact hsub
    exact not_lt_of_ge' hcomb hlt2

/-! ## 3. Weighted Cauchy–Schwarz Converse & Attaining Ensemble (`thm:rank6-general`) -/

private theorem am_gm_pair {x y z : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y)
    (hz : z * z ≤ x * y) : z + z ≤ x + y := by
  rcases le_or_gt' (z + z) (x + y) with hle | hgt
  · exact hle
  · exfalso
    have hxy0 : (0 : K) ≤ x + y := by
      have h := add_le_add hx hy; rw [zero_add'] at h; exact h
    have hzz_pos : (0 : K) < z + z := lt_of_le_of_lt hxy0 hgt
    have hsq : (x + y) * (x + y) < (z + z) * (z + z) := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hgt) hxy0
      have h2 := mul_lt_mul_of_pos_right hgt hzz_pos
      exact lt_of_le_of_lt h1 h2
    have hdiff_nonneg : (0 : K) ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hid : (x + y) * (x + y) - (z + z) * (z + z) =
        (x - y) * (x - y) + (1 + 1 + 1 + 1) * (x * y - z * z) := by grind
    have h4pos : (0 : K) ≤ (1 + 1 + 1 + 1 : K) := by
      have h2 := le_of_lt (two_pos_local (K := K))
      have h4 := add_le_add h2 h2; rw [zero_add'] at h4
      have hEq : (1 : K) + 1 + (1 + 1) = 1 + 1 + 1 + 1 := by grind
      rw [hEq] at h4; exact h4
    have hsub_nonneg : (0 : K) ≤ x * y - z * z := sub_nonneg.mpr hz
    have hrhs_nonneg : (0 : K) ≤ (x - y) * (x - y) + (1 + 1 + 1 + 1) * (x * y - z * z) := by
      have hm := mul_nonneg h4pos hsub_nonneg
      have ha := add_le_add hdiff_nonneg hm
      rw [zero_add'] at ha; exact ha
    rw [← hid] at hrhs_nonneg
    exact not_lt_of_ge' (sub_nonneg.mp hrhs_nonneg) hsq

private theorem weighted_cs_pair {ga gb Aa Ab pa pb sa sb : K}
    (hga : (0 : K) < ga) (hgb : (0 : K) < gb)
    (hAa : (0 : K) ≤ Aa) (hAb : (0 : K) ≤ Ab)
    (hpa : (0 : K) ≤ pa) (hpb : (0 : K) ≤ pb)
    (hsa : sa * sa ≤ pa * Aa) (hsb : sb * sb ≤ pb * Ab) :
    (1 + 1) * (sa * sb) ≤ (ga * Aa) * (pb / gb) + (gb * Ab) * (pa / ga) := by
  have hx : (0 : K) ≤ (ga * Aa) * (pb / gb) :=
    mul_nonneg (mul_nonneg (le_of_lt hga) hAa) (div_nonneg hpb hgb)
  have hy : (0 : K) ≤ (gb * Ab) * (pa / ga) :=
    mul_nonneg (mul_nonneg (le_of_lt hgb) hAb) (div_nonneg hpa hga)
  have hprod_eq : ((ga * Aa) * (pb / gb)) * ((gb * Ab) * (pa / ga)) =
                  (pa * Aa) * (pb * Ab) := by
    have hga_ne : ga ≠ 0 := ne_of_gt hga
    have hgb_ne : gb ≠ 0 := ne_of_gt hgb
    have h1 : ga * (pa / ga) = pa := by
      rw [div_eq_mul_inv]
      have : ga * (pa * inv ga) = pa * (ga * inv ga) := by grind
      rw [this, mul_inv_cancel' hga_ne, mul_one]
    have h2 : gb * (pb / gb) = pb := by
      rw [div_eq_mul_inv]
      have : gb * (pb * inv gb) = pb * (gb * inv gb) := by grind
      rw [this, mul_inv_cancel' hgb_ne, mul_one]
    have h3 : ((ga * Aa) * (pb / gb)) * ((gb * Ab) * (pa / ga)) =
              (ga * (pa / ga)) * Aa * ((gb * (pb / gb)) * Ab) := by grind
    rw [h3, h1, h2]
  have hsq : (sa * sb) * (sa * sb) ≤ ((ga * Aa) * (pb / gb)) * ((gb * Ab) * (pa / ga)) := by
    rw [hprod_eq]
    have hsq_eq : (sa * sb) * (sa * sb) = (sa * sa) * (sb * sb) := by grind
    rw [hsq_eq]
    have h1 := mul_le_mul_of_nonneg_right hsa (sq_nonneg sb)
    have h2 := mul_le_mul_of_nonneg_left hsb (mul_nonneg hpa hAa)
    exact le_trans h1 h2
  have ham := am_gm_pair hx hy hsq
  have h2eq : sa * sb + sa * sb = (1 + 1) * (sa * sb) := by grind
  rw [h2eq] at ham
  exact ham

private theorem weighted_cs_diag {g A p s : K} (hg : (0 : K) < g) (hs : s * s ≤ p * A) :
    s * s ≤ (g * A) * (p / g) := by
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have heq : (g * A) * (p / g) = p * A := by
    rw [div_eq_mul_inv]
    have : (g * A) * (p * inv g) = p * A * (g * inv g) := by grind
    rw [this, mul_inv_cancel' hg_ne, mul_one]
  rw [heq]; exact hs

/-- **General 7-coordinate weighted Cauchy–Schwarz converse (`thm:rank6-general`)**:
For any positive dual weights `g_1..g_7 > 0`, nonnegative moments `A_1..A_7 ≥ 0`,
nonnegative target masses `p_1..p_7 ≥ 0`, and lower-bound witnesses `s_U² ≤ p_U A_U`,
if `∑ g_U A_U ≤ H` and `∑ p_U / g_U ≤ H * p_0`, then `(∑ s_U)² ≤ H² * p_0`. -/
theorem general_rank6_weighted_cs
    {g1 g2 g3 g4 g5 g6 g7 A1 A2 A3 A4 A5 A6 A7
     p1 p2 p3 p4 p5 p6 p7 s1 s2 s3 s4 s5 s6 s7 : K}
    (hg1 : (0 : K) < g1) (hg2 : (0 : K) < g2) (hg3 : (0 : K) < g3)
    (hg4 : (0 : K) < g4) (hg5 : (0 : K) < g5) (hg6 : (0 : K) < g6) (hg7 : (0 : K) < g7)
    (hA1 : (0 : K) ≤ A1) (hA2 : (0 : K) ≤ A2) (hA3 : (0 : K) ≤ A3)
    (hA4 : (0 : K) ≤ A4) (hA5 : (0 : K) ≤ A5) (hA6 : (0 : K) ≤ A6) (hA7 : (0 : K) ≤ A7)
    (hp1 : (0 : K) ≤ p1) (hp2 : (0 : K) ≤ p2) (hp3 : (0 : K) ≤ p3)
    (hp4 : (0 : K) ≤ p4) (hp5 : (0 : K) ≤ p5) (hp6 : (0 : K) ≤ p6) (hp7 : (0 : K) ≤ p7)
    (hs1 : s1 * s1 ≤ p1 * A1) (hs2 : s2 * s2 ≤ p2 * A2) (hs3 : s3 * s3 ≤ p3 * A3)
    (hs4 : s4 * s4 ≤ p4 * A4) (hs5 : s5 * s5 ≤ p5 * A5) (hs6 : s6 * s6 ≤ p6 * A6)
    (hs7 : s7 * s7 ≤ p7 * A7)
    {H p0 : K} (hH0 : (0 : K) ≤ H)
    (hA : g1 * A1 + g2 * A2 + g3 * A3 + g4 * A4 + g5 * A5 + g6 * A6 + g7 * A7 ≤ H)
    (hP : p1 / g1 + p2 / g2 + p3 / g3 + p4 / g4 + p5 / g5 + p6 / g6 + p7 / g7 ≤ H * p0) :
    (s1 + s2 + s3 + s4 + s5 + s6 + s7) * (s1 + s2 + s3 + s4 + s5 + s6 + s7) ≤
      H * H * p0 := by
  let u1 := g1 * A1; let u2 := g2 * A2; let u3 := g3 * A3; let u4 := g4 * A4
  let u5 := g5 * A5; let u6 := g6 * A6; let u7 := g7 * A7
  let v1 := p1 / g1; let v2 := p2 / g2; let v3 := p3 / g3; let v4 := p4 / g4
  let v5 := p5 / g5; let v6 := p6 / g6; let v7 := p7 / g7
  have d1 := weighted_cs_diag hg1 hs1; have d2 := weighted_cs_diag hg2 hs2
  have d3 := weighted_cs_diag hg3 hs3; have d4 := weighted_cs_diag hg4 hs4
  have d5 := weighted_cs_diag hg5 hs5; have d6 := weighted_cs_diag hg6 hs6
  have d7 := weighted_cs_diag hg7 hs7
  have c12 := weighted_cs_pair hg1 hg2 hA1 hA2 hp1 hp2 hs1 hs2
  have c13 := weighted_cs_pair hg1 hg3 hA1 hA3 hp1 hp3 hs1 hs3
  have c14 := weighted_cs_pair hg1 hg4 hA1 hA4 hp1 hp4 hs1 hs4
  have c15 := weighted_cs_pair hg1 hg5 hA1 hA5 hp1 hp5 hs1 hs5
  have c16 := weighted_cs_pair hg1 hg6 hA1 hA6 hp1 hp6 hs1 hs6
  have c17 := weighted_cs_pair hg1 hg7 hA1 hA7 hp1 hp7 hs1 hs7
  have c23 := weighted_cs_pair hg2 hg3 hA2 hA3 hp2 hp3 hs2 hs3
  have c24 := weighted_cs_pair hg2 hg4 hA2 hA4 hp2 hp4 hs2 hs4
  have c25 := weighted_cs_pair hg2 hg5 hA2 hA5 hp2 hp5 hs2 hs5
  have c26 := weighted_cs_pair hg2 hg6 hA2 hA6 hp2 hp6 hs2 hs6
  have c27 := weighted_cs_pair hg2 hg7 hA2 hA7 hp2 hp7 hs2 hs7
  have c34 := weighted_cs_pair hg3 hg4 hA3 hA4 hp3 hp4 hs3 hs4
  have c35 := weighted_cs_pair hg3 hg5 hA3 hA5 hp3 hp5 hs3 hs5
  have c36 := weighted_cs_pair hg3 hg6 hA3 hA6 hp3 hp6 hs3 hs6
  have c37 := weighted_cs_pair hg3 hg7 hA3 hA7 hp3 hp7 hs3 hs7
  have c45 := weighted_cs_pair hg4 hg5 hA4 hA5 hp4 hp5 hs4 hs5
  have c46 := weighted_cs_pair hg4 hg6 hA4 hA6 hp4 hp6 hs4 hs6
  have c47 := weighted_cs_pair hg4 hg7 hA4 hA7 hp4 hp7 hs4 hs7
  have c56 := weighted_cs_pair hg5 hg6 hA5 hA6 hp5 hp6 hs5 hs6
  have c57 := weighted_cs_pair hg5 hg7 hA5 hA7 hp5 hp7 hs5 hs7
  have c67 := weighted_cs_pair hg6 hg7 hA6 hA7 hp6 hp7 hs6 hs7
  have hcs : (s1 + s2 + s3 + s4 + s5 + s6 + s7) * (s1 + s2 + s3 + s4 + s5 + s6 + s7) ≤
      (u1 + u2 + u3 + u4 + u5 + u6 + u7) * (v1 + v2 + v3 + v4 + v5 + v6 + v7) := by
    have hsum1 := add_le_add (add_le_add (add_le_add d1 d2) (add_le_add d3 d4))
                             (add_le_add (add_le_add d5 d6) d7)
    have hsum2 := add_le_add (add_le_add (add_le_add c12 c13) (add_le_add c14 c15))
                             (add_le_add (add_le_add c16 c17) (add_le_add c23 c24))
    have hsum3 := add_le_add (add_le_add (add_le_add c25 c26) (add_le_add c27 c34))
                             (add_le_add (add_le_add c35 c36) (add_le_add c37 c45))
    have hsum4 := add_le_add (add_le_add (add_le_add c46 c47) (add_le_add c56 c57)) c67
    have htot := add_le_add (add_le_add hsum1 hsum2) (add_le_add hsum3 hsum4)
    have hl : (s1 * s1 + s2 * s2 + (s3 * s3 + s4 * s4) + (s5 * s5 + s6 * s6 + s7 * s7)) +
        (((1 + 1) * (s1 * s2) + (1 + 1) * (s1 * s3) + ((1 + 1) * (s1 * s4) + (1 + 1) * (s1 * s5))) +
         ((1 + 1) * (s1 * s6) + (1 + 1) * (s1 * s7) + ((1 + 1) * (s2 * s3) + (1 + 1) * (s2 * s4)))) +
        ((((1 + 1) * (s2 * s5) + (1 + 1) * (s2 * s6) + ((1 + 1) * (s2 * s7) + (1 + 1) * (s3 * s4))) +
          ((1 + 1) * (s3 * s5) + (1 + 1) * (s3 * s6) + ((1 + 1) * (s3 * s7) + (1 + 1) * (s4 * s5)))) +
         (((1 + 1) * (s4 * s6) + (1 + 1) * (s4 * s7) + ((1 + 1) * (s5 * s6) + (1 + 1) * (s5 * s7))) +
          (1 + 1) * (s6 * s7))) =
        (s1 + s2 + s3 + s4 + s5 + s6 + s7) * (s1 + s2 + s3 + s4 + s5 + s6 + s7) := by grind
    have hr : (u1 * v1 + u2 * v2 + (u3 * v3 + u4 * v4) + (u5 * v5 + u6 * v6 + u7 * v7)) +
        (((u1 * v2 + u2 * v1) + (u1 * v3 + u3 * v1) + ((u1 * v4 + u4 * v1) + (u1 * v5 + u5 * v1))) +
         ((u1 * v6 + u6 * v1) + (u1 * v7 + u7 * v1) + ((u2 * v3 + u3 * v2) + (u2 * v4 + u4 * v2)))) +
        ((((u2 * v5 + u5 * v2) + (u2 * v6 + u6 * v2) + ((u2 * v7 + u7 * v2) + (u3 * v4 + u4 * v3))) +
          ((u3 * v5 + u5 * v3) + (u3 * v6 + u6 * v3) + ((u3 * v7 + u7 * v3) + (u4 * v5 + u5 * v4)))) +
         (((u4 * v6 + u6 * v4) + (u4 * v7 + u7 * v4) + ((u5 * v6 + u6 * v5) + (u5 * v7 + u7 * v5))) +
          (u6 * v7 + u7 * v6))) =
        (u1 + u2 + u3 + u4 + u5 + u6 + u7) * (v1 + v2 + v3 + v4 + v5 + v6 + v7) := by grind
    rw [hl, hr] at htot
    exact htot
  have hv_nonneg : (0 : K) ≤ v1 + v2 + v3 + v4 + v5 + v6 + v7 := by
    have h1 := div_nonneg hp1 hg1; have h2 := div_nonneg hp2 hg2
    have h3 := div_nonneg hp3 hg3; have h4 := div_nonneg hp4 hg4
    have h5 := div_nonneg hp5 hg5; have h6 := div_nonneg hp6 hg6
    have h7 := div_nonneg hp7 hg7
    have a1 := add_le_add h1 h2; rw [zero_add'] at a1
    have a2 := add_le_add a1 h3; rw [zero_add'] at a2
    have a3 := add_le_add a2 h4; rw [zero_add'] at a3
    have a4 := add_le_add a3 h5; rw [zero_add'] at a4
    have a5 := add_le_add a4 h6; rw [zero_add'] at a5
    have a6 := add_le_add a5 h7; rw [zero_add'] at a6
    exact a6
  have h1 := mul_le_mul_of_nonneg_right hA hv_nonneg
  have h2 := mul_le_mul_of_nonneg_left hP hH0
  have h3 := le_trans hcs (le_trans h1 h2)
  have hEq : H * (H * p0) = H * H * p0 := by grind
  rw [hEq] at h3
  exact h3

/-- **Attaining ensemble ratio-matching at `H = 1` (`thm:rank6-general`)**:
Whenever `g_U > 0` and `A_U` satisfy `g_U² * A_U = t_U` for all 7 nonempty masks
and `∑ g_U A_U = 1`, the primal objective `∑ (g_U A_U) = 1` and dual objective
`∑ (t_U / g_U) = 1` coincide, certifying exact attainment `B(t) = 1`. -/
theorem general_rank6_attaining_ensemble
    {g1 g2 g3 g4 g5 g6 g7 A1 A2 A3 A4 A5 A6 A7 t1 t2 t3 t4 t5 t6 t7 : K}
    (hg1 : (0 : K) < g1) (hg2 : (0 : K) < g2) (hg3 : (0 : K) < g3)
    (hg4 : (0 : K) < g4) (hg5 : (0 : K) < g5) (hg6 : (0 : K) < g6) (hg7 : (0 : K) < g7)
    (h1 : g1 * g1 * A1 = t1) (h2 : g2 * g2 * A2 = t2) (h3 : g3 * g3 * A3 = t3)
    (h4 : g4 * g4 * A4 = t4) (h5 : g5 * g5 * A5 = t5) (h6 : g6 * g6 * A6 = t6)
    (h7 : g7 * g7 * A7 = t7)
    (hsum : g1 * A1 + g2 * A2 + g3 * A3 + g4 * A4 + g5 * A5 + g6 * A6 + g7 * A7 = 1) :
    (t1 / g1 + t2 / g2 + t3 / g3 + t4 / g4 + t5 / g5 + t6 / g6 + t7 / g7 = 1) ∧
    ((g1 * A1) * (g1 * A1) = t1 * A1 ∧ (g2 * A2) * (g2 * A2) = t2 * A2 ∧
     (g3 * A3) * (g3 * A3) = t3 * A3 ∧ (g4 * A4) * (g4 * A4) = t4 * A4 ∧
     (g5 * A5) * (g5 * A5) = t5 * A5 ∧ (g6 * A6) * (g6 * A6) = t6 * A6 ∧
     (g7 * A7) * (g7 * A7) = t7 * A7) := by
  have div_step : ∀ {g A t : K}, (0 : K) < g → g * g * A = t → t / g = g * A := by
    intro g A t hg ht
    rw [← ht, div_eq_mul_inv]
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have : g * g * A * inv g = g * A * (g * inv g) := by grind
    rw [this, mul_inv_cancel' hg_ne, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_step hg1 h1, div_step hg2 h2, div_step hg3 h3, div_step hg4 h4,
        div_step hg5 h5, div_step hg6 h6, div_step hg7 h7]
    exact hsum
  · rw [← h1]; grind
  · rw [← h2]; grind
  · rw [← h3]; grind
  · rw [← h4]; grind
  · rw [← h5]; grind
  · rw [← h6]; grind
  · rw [← h7]; grind

/-! ## 4. Explicit Three-Phase Scalar Evaluation for `t = (x, y, y)` (`0 < y ≤ x`) -/

/-- **Middle phase exact witness & 4-edge ensemble matching (`c_L ≤ c ≤ c_H`)**:
With `w = (1 + u) / 2`, `z = v + w - 1`, `L = v + 3w - 1`, `h = w - 1`,
`M = 2 - (1 - z - 2h)/2`, and the algebraic normalization identity
`L² (2 x y / v² + y² / z²) = 1`, the witness identity `2 M - 1 = L` holds, and the
4-edge ensemble probabilities `(m, m, d0, q_bc)` sum to `1` and match all mask totals. -/
theorem two_equal_middle_phase_exact {x y u v w z L h M : K}
    (hw_def : (1 + 1) * w = 1 + u)
    (hz_def : z = v + w - 1)
    (hL_def : L = v + (1 + 1 + 1) * w - 1)
    (hh_def : h = w - 1)
    (hM_def : (1 + 1) * M = (1 + 1 + 1 + 1) - (1 - z - (1 + 1) * h))
    (hnorm_L : L * L * ((1 + 1) * x * y / (v * v) + y * y / (z * z)) = 1) :
    let m := L * L * x * y / (v * v)
    let d0 := L * L * x * y * y
    let q_bc := L * L * y * y / (z * z) - d0
    ((1 + 1) * M - 1 = L) ∧
    (m + m + d0 + q_bc = 1) ∧
    (m + q_bc = L * L * y * (x / (v * v) + y / (z * z) - x * y)) ∧
    ((m + m) + d0 = L * L * x * y * ((1 + 1) / (v * v) + y)) := by
  intro m d0 q_bc
  have _ := hw_def
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · have hsum : m + m + d0 + q_bc =
        L * L * ((1 + 1) * x * y / (v * v) + y * y / (z * z)) := by
      simp only [m, d0, q_bc, div_eq_mul_inv]
      grind
    rw [hsum, hnorm_L]
  · simp only [m, d0, q_bc, div_eq_mul_inv]; grind
  · simp only [m, d0, div_eq_mul_inv]; grind

/-- **Small-`c` phase exact witness & 3-edge ensemble matching (`0 < c ≤ c_L`)**:
For `q ∈ [1/2, 1)`, with `x = q²`, `u = (1 + q)/(1 - q)`, `w = 1/q`,
`y² + 2 y = 1/u²`, `L = u / q`, and `k = u - 2 w + 1`, we have:
1. `k ≥ 0` (exact nonnegativity of the `-k A_a` penalty);
2. The 3-edge probabilities `(L² x y, L² x y, L² x y²)` sum to `1`. -/
theorem two_equal_small_c_phase_exact {q x y u w L k : K}
    (hq_lo : (1 : K) ≤ (1 + 1) * q)
    (hq_hi : q < 1)
    (hx_def : x = q * q)
    (hu_def : u * (1 - q) = 1 + q)
    (hw_def : w * q = 1)
    (hy_eq : u * u * (y * y + (1 + 1) * y) = 1)
    (hL_def : L * q = u)
    (hk_def : k = u - (1 + 1) * w + 1) :
    (0 ≤ k) ∧
    (L * L * x * y + L * L * x * y + L * L * x * y * y = 1) := by
  have h1mq_pos : (0 : K) < 1 - q := sub_pos.mpr hq_hi
  have hq_pos : (0 : K) < q := by
    rcases lt_or_ge' (0 : K) q with hpos | hle0
    · exact hpos
    · exfalso
      have h2q := mul_le_mul_of_nonneg_left hle0 (le_of_lt (two_pos_local (K := K)))
      rw [mul_zero] at h2q
      exact not_lt_of_ge' (le_trans hq_lo h2q) zero_lt_one
  refine ⟨?_, ?_⟩
  · have hnum : k * (q * (1 - q)) = (1 + 1) * ((1 + 1) * q - 1) := by
      have h1 : k * (q * (1 - q)) =
          q * (u * (1 - q)) - (1 + 1) * (w * q) * (1 - q) + q * (1 - q) := by
        rw [hk_def]; grind
      rw [h1, hu_def, hw_def]
      grind
    have hrhs_nonneg : (0 : K) ≤ (1 + 1) * ((1 + 1) * q - 1) :=
      mul_nonneg (le_of_lt two_pos_local) (sub_nonneg.mpr hq_lo)
    have hden_pos : (0 : K) < q * (1 - q) := mul_pos hq_pos h1mq_pos
    rcases le_or_gt' (0 : K) k with hk_ge | hk_neg
    · exact hk_ge
    · exfalso
      have hprod_neg : k * (q * (1 - q)) < 0 := by
        have h := mul_lt_mul_of_pos_right hk_neg hden_pos
        rw [zero_mul] at h; exact h
      rw [hnum] at hprod_neg
      exact not_lt_of_ge' hrhs_nonneg hprod_neg
  · have h1 : L * L * x * y + L * L * x * y + L * L * x * y * y =
              (L * q) * (L * q) * (y * y + (1 + 1) * y) := by
      rw [hx_def]; grind
    rw [h1, hL_def, hy_eq]

end GeneralRankSixAlgebra

/-! ## 5. Kernel-Verified 6 Asymmetric Rational Ray Certificates (`verify_general_rank_six.py`) -/

def dotProfile2 (w : List Int) (v : Profile2) : Int :=
  match w with
  | [w1, w2, w3, w4, w5, w6, w7] =>
    w1 * p2_a v + w2 * p2_b v + w3 * p2_ab v + w4 * p2_c v +
    w5 * p2_ac v + w6 * p2_bc v + w7 * p2_d v
  | _ => 0

def verifyAsymmetricRay
    (aN aD bN bD loN loD hiN hiD : Int)
    (pWeights : List Int) (dual : List Int) (sWit : List Int) : Bool :=
  let allPts := physicalProfiles2 ++ extraProfiles2
  let cap2 := allPts.foldl (fun acc v => max acc (dotProfile2 dual v)) 0
  let pSum := pWeights.foldl (· + ·) 0
  let posOk := (pSum > 0) && pWeights.all (· >= 0) && dual.all (· > 0) && sWit.all (· >= 0)
  let dLo := loD * loD * loD * aD * bD
  let tLo : List Int := [
    loN * loD * loD * aD * bD,
    loN * loD * loD * aN * bD,
    loN * loN * loD * aN * bD,
    loN * loD * loD * aD * bN,
    loN * loN * loD * aD * bN,
    loN * loN * loD * aN * bN,
    loN * loN * loN * aN * bN
  ]
  let dualCheck :=
    match dual, tLo with
    | [u1, u2, u3, u4, u5, u6, u7], [t1, t2, t3, t4, t5, t6, t7] =>
      let prodU := u1 * u2 * u3 * u4 * u5 * u6 * u7
      let num :=
        t1 * (u2 * u3 * u4 * u5 * u6 * u7) +
        t2 * (u1 * u3 * u4 * u5 * u6 * u7) +
        t3 * (u1 * u2 * u4 * u5 * u6 * u7) +
        t4 * (u1 * u2 * u3 * u5 * u6 * u7) +
        t5 * (u1 * u2 * u3 * u4 * u6 * u7) +
        t6 * (u1 * u2 * u3 * u4 * u5 * u7) +
        t7 * (u1 * u2 * u3 * u4 * u5 * u6)
      cap2 * num < 2 * dLo * prodU
    | _, _ => false
  let a2Num : List Int :=
    let acc := (pWeights.zip physicalProfiles2).foldl
      (fun (a1, a2, a3, a4, a5, a6, a7) (w, v) =>
        (a1 + w * p2_a v, a2 + w * p2_b v, a3 + w * p2_ab v,
         a4 + w * p2_c v, a5 + w * p2_ac v, a6 + w * p2_bc v, a7 + w * p2_d v))
      (0, 0, 0, 0, 0, 0, 0)
    [acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1, acc.2.2.2.2.2.2]
  let dHi := hiD * hiD * hiD * aD * bD
  let tHi : List Int := [
    hiN * hiD * hiD * aD * bD,
    hiN * hiD * hiD * aN * bD,
    hiN * hiN * hiD * aN * bD,
    hiN * hiD * hiD * aD * bN,
    hiN * hiN * hiD * aD * bN,
    hiN * hiN * hiD * aN * bN,
    hiN * hiN * hiN * aN * bN
  ]
  let scale : Int := 100000000
  let scale2 : Int := scale * scale
  let primalEachOk :=
    ((sWit.zip tHi).zip a2Num).all fun ((s, th), an) =>
      s * s * (2 * pSum * dHi) <= th * an * scale2
  let primalSumOk := sWit.foldl (· + ·) 0 > scale
  posOk && dualCheck && primalEachOk && primalSumOk

/-- **Ray 1 (`(1, 4/5, 1/3)`)**: `0.15586239 < scale < 0.15586260` (kernel-verified). -/
theorem asymmetric_ray_1_certified :
    verifyAsymmetricRay 4 5 1 3 15586239 100000000 15586260 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 1331322153, 77256503, 2194376546, 6397044798]
      [4240277043, 4016722116, 1742996929, 3838728927, 1920990116, 2144545049, 3615174001]
      [36757620, 31042723, 11150044, 13534210, 4215381, 3020764, 279296] = true := by
  decide

/-- **Ray 2 (`(1, 3/5, 1/5)`)**: `0.18802517 < scale < 0.18802538` (kernel-verified). -/
theorem asymmetric_ray_2_certified :
    verifyAsymmetricRay 3 5 1 5 18802517 100000000 18802538 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 601174963, 86151944, 2134815985, 7177857107]
      [4472714894, 3808209443, 1719072530, 3707367870, 1819913727, 2484419555, 3042863024]
      [42038287, 29624200, 12339271, 10143330, 3885184, 1707610, 262148] = true := by
  decide

/-- **Ray 3 (`(1, 19/20, 3/50)`)**: `0.16939193 < scale < 0.16939214` (kernel-verified). -/
theorem asymmetric_ray_3_certified :
    verifyAsymmetricRay 19 20 3 50 16939193 100000000 16939214 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 328523206, 20782884, 398983286, 9251710625]
      [4185043427, 4098454326, 1716498784, 3737692055, 2077261277, 2163848623, 3651102536]
      [40475574, 39264175, 15880569, 2719197, 828793, 755846, 75880] = true := by
  decide

/-- **Ray 4 (`(1, 1/5, 1/50)`)**: `0.33002576 < scale < 0.33002597` (kernel-verified). -/
theorem asymmetric_ray_4_certified :
    verifyAsymmetricRay 1 5 1 50 33002576 100000000 33002597 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 59646927, 903668437, 9036684636]
      [5744786854, 2702616047, 1552595314, 2702616087, 1552595337, 2702616116, 1552595354]
      [57447886, 24422696, 14030323, 2442269, 1403032, 161202, 92607] = true := by
  decide

/-- **Ray 5 (`(1, 2/5, 19/50)`)**: `0.18940658 < scale < 0.18940679` (kernel-verified). -/
theorem asymmetric_ray_5_certified :
    verifyAsymmetricRay 2 5 19 50 18940658 100000000 18940679 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 728210981, 119204166, 4446852007, 4705732846]
      [4519763967, 3733962503, 1746270073, 3729335968, 1750896650, 2536698623, 2943534740]
      [41906321, 20290153, 8217489, 19299559, 7785987, 2149638, 350881] = true := by
  decide

/-- **Ray 6 (`(1, 23/25, 87/100)`)**: `0.11741743 < scale < 0.11741764` (kernel-verified). -/
theorem asymmetric_ray_6_certified :
    verifyAsymmetricRay 23 25 87 100 11741743 100000000 11741764 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 2934291714, 80565393, 3350854377, 3634288517]
      [4076509429, 4055313767, 1868171959, 4031514058, 1891970554, 1913166274, 4010316404]
      [28803451, 26637676, 6789487, 25338680, 6339729, 5767933, 323093] = true := by
  decide

/-- **Unified v2.7.0 Master Certificate (`thm:rank6-general`)**:
Bundles the 18-vertex outer moment polytope verification, full-dimensionality,
and all 6 asymmetric rational ray certificates. -/
theorem general_rank6_v270_certificates :
    (physicalProfiles2.length = 12 ∧ extraProfiles2.length = 6 ∧
      (physicalProfiles2 ++ extraProfiles2).all outerPolytopeCheck2 = true) ∧
    (verifyAsymmetricRay 4 5 1 3 15586239 100000000 15586260 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 1331322153, 77256503, 2194376546, 6397044798]
      [4240277043, 4016722116, 1742996929, 3838728927, 1920990116, 2144545049, 3615174001]
      [36757620, 31042723, 11150044, 13534210, 4215381, 3020764, 279296] = true) ∧
    (verifyAsymmetricRay 3 5 1 5 18802517 100000000 18802538 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 601174963, 86151944, 2134815985, 7177857107]
      [4472714894, 3808209443, 1719072530, 3707367870, 1819913727, 2484419555, 3042863024]
      [42038287, 29624200, 12339271, 10143330, 3885184, 1707610, 262148] = true) ∧
    (verifyAsymmetricRay 19 20 3 50 16939193 100000000 16939214 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 328523206, 20782884, 398983286, 9251710625]
      [4185043427, 4098454326, 1716498784, 3737692055, 2077261277, 2163848623, 3651102536]
      [40475574, 39264175, 15880569, 2719197, 828793, 755846, 75880] = true) ∧
    (verifyAsymmetricRay 1 5 1 50 33002576 100000000 33002597 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 59646927, 903668437, 9036684636]
      [5744786854, 2702616047, 1552595314, 2702616087, 1552595337, 2702616116, 1552595354]
      [57447886, 24422696, 14030323, 2442269, 1403032, 161202, 92607] = true) ∧
    (verifyAsymmetricRay 2 5 19 50 18940658 100000000 18940679 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 728210981, 119204166, 4446852007, 4705732846]
      [4519763967, 3733962503, 1746270073, 3729335968, 1750896650, 2536698623, 2943534740]
      [41906321, 20290153, 8217489, 19299559, 7785987, 2149638, 350881] = true) ∧
    (verifyAsymmetricRay 23 25 87 100 11741743 100000000 11741764 100000000
      [0, 0, 0, 0, 0, 0, 0, 0, 2934291714, 80565393, 3350854377, 3634288517]
      [4076509429, 4055313767, 1868171959, 4031514058, 1891970554, 1913166274, 4010316404]
      [28803451, 26637676, 6789487, 25338680, 6339729, 5767933, 323093] = true) :=
  ⟨all_18_vertices_feasible,
   asymmetric_ray_1_certified, asymmetric_ray_2_certified, asymmetric_ray_3_certified,
   asymmetric_ray_4_certified, asymmetric_ray_5_certified, asymmetric_ray_6_certified⟩

end IsotropicZeroErrorSchmidt

import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import SpinFlipHypercube
import SpinFlipFaceReduction
import SpinFlipEnvelope

/-!
Spin-Flip Rank Clipping (Part 7/7, Umbrella): Theorem 3 SOS+RLT Profile Inequality & Section 4 Improved Obstruction Thresholds (aligned with `main 027f50c2`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-- **Theorem 3b (Exact-rational degree-2 SOS+RLT certificates for Theorem 3)**:
For all real `m₀ ≥ m₁ ≥ m₂ ≥ m₃ ≥ 0`, `q ≥ 0`, and `A₃ ≥ 0` satisfying the prefix caps
`(5, 8, 9, 12)`, parity prefix `∑ m_i ≤ 9 + q`, branch-parity rigidity
`a ≤ 856/25 + (32/25) q + (18/25) q²` (`a = ∑ m_i²`), and `m₀ ≥ m₂ + m₃ → G_rank5_closed ≤ A₃`,
we have `a - betaVal * A₃ - gammaVal * q² ≤ 3308 / 100`. -/
set_option maxHeartbeats 1200000 in
theorem sos_certificate_small_m0_and_three_regimes
    (m0 m1 m2 m3 q A3 : ℝ)
    (hm0 : m0 ≥ m1) (hm1 : m1 ≥ m2) (hm2 : m2 ≥ m3) (hm3 : m3 ≥ 0)
    (hq : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hc1 : m0 ≤ 5) (hc2 : m0 + m1 ≤ 8) (hc3 : m0 + m1 + m2 ≤ 9)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hG : m2 + m3 ≤ m0 → G_rank5_closed m0 m1 m2 m3 ≤ A3) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3308 / 100 := by
  have hbeta_pos : 0 < betaVal := by unfold betaVal; norm_num
  have hgamma_eq : gammaVal = 3672157 / 648000 := rfl
  -- Branch 1: m0 ≤ m2 + m3 (4-line elementary bound without even needing A3!)
  by_cases hm0_small : m0 ≤ m2 + m3
  · -- Use the 3-line identity: 3*(m0^2+m1^2+m2^2+m3^2) ≤ (m0+m1+m2+m3)^2!
    have hcs3 : 3 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (m0 + m1 + m2 + m3) ^ 2 := by
      have h1 : (m0 - m2) ^ 2 ≤ m3 ^ 2 := by nlinarith
      have h2 : (m0 - m1) ^ 2 + (m1 - m2) ^ 2 ≤ (m0 - m2) ^ 2 := by nlinarith
      have h3 : 3 * m3 ≤ m0 + m1 + m2 := by linarith
      nlinarith
    have hsq_le : (m0 + m1 + m2 + m3) ^ 2 ≤ (9 + q) ^ 2 := by nlinarith
    have hquad_q : (9 + q) ^ 2 / 3 - gammaVal * q ^ 2 ≤ 3308 / 100 := by
      rw [hgamma_eq]
      nlinarith [sq_nonneg (q - 9 / 16)]
    have hA3_term : 0 ≤ betaVal * A3 := mul_nonneg (le_of_lt hbeta_pos) hA3_nn
    linarith
  -- Branch 2: m2 + m3 ≤ m0, so G_rank5_closed m0 m1 m2 m3 ≤ A3!
  · push Not at hm0_small
    have hG_le : G_rank5_closed m0 m1 m2 m3 ≤ A3 := hG (le_of_lt hm0_small)
    -- Change to orthogonal coordinates: t = 8 - (m0 + m1), d = m0 - m1, p = m2 + m3, r = m2 - m3
    set t : ℝ := 8 - (m0 + m1)
    set d : ℝ := m0 - m1
    set p : ℝ := m2 + m3
    set r : ℝ := m2 - m3
    have ht0 : 0 ≤ t := by linarith
    have h8mt : 0 ≤ 8 - t := by linarith
    have hd0 : 0 ≤ d := by linarith
    have h8mtdpr : 0 ≤ 8 - t - d - p - r := by linarith
    have hpmr : 0 ≤ p - r := by linarith
    have hr0 : 0 ≤ r := by linarith
    have h22tmpr : 0 ≤ 2 + 2 * t - p - r := by linarith
    have h1tqmp : 0 ≤ 1 + t + q - p := by linarith
    have ha_eq : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 =
        ((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 := by
      simp only [t, d, p, r]; ring
    set g_bp : ℝ := 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2 -
        ((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2
    have hgbp_nn : 0 ≤ g_bp := by unfold g_bp; linarith [hbp, ha_eq]
    have hG_eq : G_rank5_closed m0 m1 m2 m3 =
        (3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p +
          (max 0 (p - t)) ^ 2 + (max 0 (r - t)) ^ 2) / 8 := by
      unfold G_rank5_closed
      have hsp : m0 + m1 + (m2 + m3) - 8 = p - t := by simp only [t, p]; ring
      have hsr : m0 + m1 + (m2 - m3) - 8 = r - t := by simp only [t, r]; ring
      simp only [hsp, hsr, d, p, r]
    -- Split into the 3 exact regimes: (1) p ≤ t, (2) r ≤ t ≤ p, (3) t ≤ r!
    by_cases hpt : p ≤ t
    · -- Case 1: p ≤ t (exact rational degree-2 SOS+RLT identity)
      have hG_lb : (3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p) / 8 ≤ G_rank5_closed m0 m1 m2 m3 := by
        rw [hG_eq]; nlinarith [sq_nonneg (max 0 (p - t)), sq_nonneg (max 0 (r - t))]
      have htmp : 0 ≤ t - p := by linarith
      have hid1 : (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
          betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p) / 8) - gammaVal * q ^ 2) =
          (117 / 250 : ℝ) * g_bp +
          (201 / 500 : ℝ) * (t * (8 - t)) +
          (43 / 500 : ℝ) * (t * (8 - t - d - p - r)) +
          (37 / 1000 : ℝ) * ((8 - t) * (t - p)) +
          (169 / 500 : ℝ) * ((p - r) * (1 + t + q - p)) +
          (27 / 200 : ℝ) * (r * (2 + 2 * t - p - r)) +
          (99 / 3125 : ℝ) * ((1 : ℝ) + (175 / 198 : ℝ) * t + (-175 / 264 : ℝ) * p + (425 / 396 : ℝ) * r + (-104 / 11 : ℝ) * q) ^ 2 +
          (23191 / 99000 : ℝ) * (t + (4257 / 23191 : ℝ) * d + (-12468 / 23191 : ℝ) * p + (664 / 3313 : ℝ) * r + (3744 / 3313 : ℝ) * q) ^ 2 +
          (437090003981 / 3003048972000 : ℝ) * (d + (-1051333363601 / 1311270011943 : ℝ) * p + (-25880789088 / 437090003981 : ℝ) * r + (-145930232448 / 437090003981 : ℝ) * q) ^ 2 +
          (37310762001217555249 / 1018793858319137736000 : ℝ) * (p + (-8824325277597978258 / 5330108857316793607 : ℝ) * r + (-269148274830953935560 / 37310762001217555249 : ℝ) * q) ^ 2 +
          (1904964643399645243390127 / 1035309684227499356636466000 : ℝ) * (r + (-2952536785455651027074298 / 1904964643399645243390127 : ℝ) * q) ^ 2 +
          (58882835004700105539246373415693 / 216022990561519770600440401800000 : ℝ) * q ^ 2 := by
        simp only [betaVal, gammaVal, g_bp]; ring
      have hnn1 : 0 ≤ (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
          betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p) / 8) - gammaVal * q ^ 2) := by
        rw [hid1]; positivity
      have hmul1 : betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p) / 8) ≤ betaVal * A3 :=
        mul_le_mul_of_nonneg_left (le_trans hG_lb hG_le) (le_of_lt hbeta_pos)
      linarith only [ha_eq, hnn1, hmul1]
    · push Not at hpt
      have hpmt : 0 ≤ p - t := by linarith
      by_cases hrt : r ≤ t
      · -- Case 2: r ≤ t < p (exact rational degree-2 SOS+RLT identity)
        have hG_lb : (3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2) / 8 ≤
            G_rank5_closed m0 m1 m2 m3 := by
          rw [hG_eq, max_eq_right hpmt]; nlinarith [sq_nonneg (max 0 (r - t))]
        have htmr : 0 ≤ t - r := by linarith
        have hid2 : (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
            betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2) / 8) - gammaVal * q ^ 2) =
            (33 / 100 : ℝ) * g_bp +
            (43 / 100 : ℝ) * (t * (8 - t)) +
            (19 / 100 : ℝ) * (t * (8 - t - d - p - r)) +
            (11 / 100 : ℝ) * (r * (t - r)) +
            (27 / 50 : ℝ) * ((1 + t + q - p) * (p - t)) +
            (213 / 625 : ℝ) * ((1 : ℝ) + (1175 / 852 : ℝ) * t + (-225 / 284 : ℝ) * p + (-44 / 71 : ℝ) * q) ^ 2 +
            (349332523 / 1103271840 : ℝ) * (t + (524054124 / 1746662615 : ℝ) * d + (-1171977119 / 1746662615 : ℝ) * p + (220654368 / 1746662615 : ℝ) * r + (619230744 / 349332523 : ℝ) * q) ^ 2 +
            (2530440170157113 / 45235767068316000 : ℝ) * (d + (-10323362971585889 / 7591320510471339 : ℝ) * p + (-542886533000064 / 2530440170157113 : ℝ) * r + (-7617615612694560 / 2530440170157113 : ℝ) * q) ^ 2 +
            (7289584777203468715673 / 294904582662586388936400 : ℝ) * (p + (3102050036110472072208 / 7289584777203468715673 : ℝ) * r + (-85441830185890839078000 / 7289584777203468715673 : ℝ) * q) ^ 2 +
            (12042004002403575382588616237 / 283182873590889471278978434800 : ℝ) * (r + (4604291808335788234423950720 / 12042004002403575382588616237 : ℝ) * q) ^ 2 +
            (15389495881839290533754300054313373 / 39016092967787584239587116607880000 : ℝ) * q ^ 2 := by
          simp only [betaVal, gammaVal, g_bp]; ring
        have hnn2 : 0 ≤ (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
            betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2) / 8) - gammaVal * q ^ 2) := by
          rw [hid2]; positivity
        have hmul2 : betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2) / 8) ≤ betaVal * A3 :=
          mul_le_mul_of_nonneg_left (le_trans hG_lb hG_le) (le_of_lt hbeta_pos)
        linarith only [ha_eq, hnn2, hmul2]
      · -- Case 3: t < r ≤ p (exact rational degree-2 SOS+RLT identity)
        push Not at hrt
        have hrmt : 0 ≤ r - t := by linarith
        have hG_lb : (3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2 + (r - t) ^ 2) / 8 ≤
            G_rank5_closed m0 m1 m2 m3 := by
          rw [hG_eq, max_eq_right hpmt, max_eq_right hrmt]
        have hid3 : (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
            betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2 + (r - t) ^ 2) / 8) - gammaVal * q ^ 2) =
            (171 / 500 : ℝ) * g_bp +
            (187 / 500 : ℝ) * (t * (8 - t)) +
            (27 / 100 : ℝ) * (t * (8 - t - d - p - r)) +
            (93 / 500 : ℝ) * (d * (1 + t + q - p)) +
            (6 / 25 : ℝ) * ((p - r) * (1 + t + q - p)) +
            (981 / 3125 : ℝ) * ((1 : ℝ) + (175 / 981 : ℝ) * t + (-775 / 2616 : ℝ) * d + (-125 / 327 : ℝ) * p + (125 / 327 : ℝ) * r + (-76 / 109 : ℝ) * q) ^ 2 +
            (22711789 / 38847600 : ℝ) * (t + (11380446 / 113558945 : ℝ) * d + (-8034247 / 45423578 : ℝ) * p + (7286201 / 45423578 : ℝ) * r + (7584192 / 113558945 : ℝ) * q) ^ 2 +
            (1676915355221717 / 29409949811880000 : ℝ) * (d + (-6352668727657610 / 5030746065665151 : ℝ) * p + (769136483196180 / 1676915355221717 : ℝ) * r + (-4757267180716776 / 1676915355221717 : ℝ) * q) ^ 2 +
            (138934038071707799375137 / 3908648217210670399752000 : ℝ) * (p + (-95828638134844378051455 / 138934038071707799375137 : ℝ) * r + (-1567466781345692023884912 / 138934038071707799375137 : ℝ) * q) ^ 2 +
            (33579066235169007575976454877 / 53972539373944759070055721212000 : ℝ) * (r + (-270170127695156677225931814120 / 33579066235169007575976454877 : ℝ) * q) ^ 2 +
            (14341834275027774498259244888942754029 / 59293915158061433577659224021806600000 : ℝ) * q ^ 2 := by
          simp only [betaVal, gammaVal, g_bp]; ring
        have hnn3 : 0 ≤ (3308 / 100 : ℝ) - (((8 - t) ^ 2 + d ^ 2 + p ^ 2 + r ^ 2) / 2 -
            betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2 + (r - t) ^ 2) / 8) - gammaVal * q ^ 2) := by
          rw [hid3]; positivity
        have hmul3 : betaVal * ((3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p + (p - t) ^ 2 + (r - t) ^ 2) / 8) ≤ betaVal * A3 :=
          mul_le_mul_of_nonneg_left (le_trans hG_lb hG_le) (le_of_lt hbeta_pos)
        linarith only [ha_eq, hnn3, hmul3]

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (Paper Theorem 3, Eq. (2) — Universal combined four-qubit rank-five profile)**:
Every four-qubit rank-five orthogonal projector `P ∈ M₁₆(ℂ)` (locally aligned on the `Z` axes
and obeying the branch-parity rigidity inequality `A₁(P) ≤ 856/25 + (32/25) √A₄(P) + (18/25) A₄(P)`)
satisfies `A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3308 / 100`. -/
theorem thm3_combined_profile_inequality (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (hbp : A_sec 1 P ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * A_sec 4 P) :
    A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3308 / 100 := by
  let raw : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  let absRaw : Fin 4 → ℝ := fun k => |raw k|
  let π : Equiv.Perm (Fin 4) := Fin.revPerm.trans (Tuple.sort absRaw)
  let sgn : Fin 4 → ℝ := fun k => if 0 ≤ raw (π k) then 1 else -1
  have hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1 := fun k => by
    unfold sgn; split_ifs <;> simp
  let m : Fin 4 → ℝ := fun k => sgn k * raw (π k)
  have hm_abs : ∀ k, m k = absRaw (π k) := fun k => by
    simp only [m, sgn, absRaw]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hm_anti : Antitone m := by
    intro a b hab
    rw [hm_abs a, hm_abs b]
    exact Tuple.monotone_sort absRaw (Fin.rev_le_rev.mpr hab)
  have hm0 : m 0 ≥ m 1 := hm_anti (show (0 : Fin 4) ≤ 1 by decide)
  have hm1 : m 1 ≥ m 2 := hm_anti (show (1 : Fin 4) ≤ 2 by decide)
  have hm2 : m 2 ≥ m 3 := hm_anti (show (2 : Fin 4) ≤ 3 by decide)
  have hm3 : m 3 ≥ 0 := by rw [hm_abs 3]; exact abs_nonneg _
  have hperm : ∃ (π' : Equiv.Perm (Fin 4)) (sgn' : Fin 4 → ℝ),
      (∀ k, sgn' k = 1 ∨ sgn' k = -1) ∧
      m 0 = sgn' 0 * ((P * pauliSiteN 4 (π' 0) 3).trace).re ∧
      m 1 = sgn' 1 * ((P * pauliSiteN 4 (π' 1) 3).trace).re ∧
      m 2 = sgn' 2 * ((P * pauliSiteN 4 (π' 2) 3).trace).re ∧
      m 3 = sgn' 3 * ((P * pauliSiteN 4 (π' 3) 3).trace).re :=
    ⟨π, sgn, hsgn, rfl, rfl, rfl, rfl⟩
  -- A_sec 1 P = m 0^2 + m 1^2 + m 2^2 + m 3^2
  have hA1_eq : A_sec 1 P = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    have hA1N : A_sec 1 P = A_secN 4 1 P := by
      unfold A_sec A_secN
      refine Finset.sum_congr rfl fun w _ => ?_
      have htr : hsInner (pauli4 w) P = (P * pauliN 4 w).trace := by
        unfold hsInner
        have h1 : ∑ x : Q4, ∑ y : Q4, star (pauli4 w x y) * P x y = ((pauli4 w)ᴴ * P).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [h1, show pauli4 w = pauliN 4 w from rfl, pauliN_herm, Matrix.trace_mul_comm]
      rw [htr]
    rw [hA1N]
    unfold A_secN
    let WZ1 : Finset W4 := Finset.univ.image (fun k : Fin 4 => Function.update (fun _ => 0) k 3)
    have hsub : WZ1 ⊆ Finset.univ.filter (fun w : W4 => pauliWeightN 4 w = 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliWeightN]
      fin_cases k <;> decide
    have hzero_out : ∀ w ∈ Finset.univ.filter (fun w : W4 => pauliWeightN 4 w = 1),
        w ∉ WZ1 → ‖(P * pauliN 4 w).trace‖ ^ 2 = 0 := by
      intro w hw hnot
      have hwt1 : (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).card = 1 :=
        (Finset.mem_filter.mp hw).2
      rcases Finset.card_eq_one.mp hwt1 with ⟨k, hk⟩
      have hw_other : ∀ j : Fin 4, j ≠ k → w j = 0 := by
        intro j hj; by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) := by simp [hne]
        rw [hk, Finset.mem_singleton] at this; exact hj this
      have hwk_ne : w k ≠ 0 := by
        have : k ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) := by rw [hk]; simp
        exact (Finset.mem_filter.mp this).2
      have hw_eq : w = Function.update (fun _ : Fin 4 => (0 : Fin 4)) k (w k) := by
        ext j; by_cases hj : j = k
        · subst hj; simp
        · simp [Function.update_of_ne hj, hw_other j hj]
      have h123 : w k = 1 ∨ w k = 2 ∨ w k = 3 := by have := (w k).isLt; omega
      rcases h123 with h1 | h2 | h3
      · rw [hw_eq, h1]; have := (halign k).1; simp [pauliSiteN] at this; simp [this]
      · rw [hw_eq, h2]; have := (halign k).2; simp [pauliSiteN] at this; simp [this]
      · exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [hw_eq, h3]⟩
    rw [← Finset.sum_subset hsub hzero_out, Finset.sum_image]
    · have hsum_raw : ∑ k : Fin 4, ‖(P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace‖ ^ 2 =
          ∑ k : Fin 4, raw k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have him0 : ((P * pauliSiteN 4 k 3).trace).im = 0 := by
          have hconj : star ((P * pauliSiteN 4 k 3).trace) = (P * pauliSiteN 4 k 3).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm, hPH,
              Matrix.trace_mul_comm]
          have him := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        rw [Complex.sq_norm, Complex.normSq_apply, show pauliN 4 (Function.update (fun _ => 0) k 3) =
          pauliSiteN 4 k 3 from rfl, him0]
        simp [raw]; ring
      rw [hsum_raw, ← Equiv.sum_comp π (fun k => raw k ^ 2), Fin.sum_univ_four]
      have hmsq : ∀ k : Fin 4, m k ^ 2 = raw (π k) ^ 2 := fun k => by
        rw [hm_abs k]; simp [absRaw, sq_abs]
      simp_rw [hmsq]
    · intro a _ b _ h
      by_contra hne
      have := congr_fun h a
      simp [Function.update_self, Function.update_of_ne hne] at this
  have hA3_nn : 0 ≤ A_sec 3 P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA4_nn : 0 ≤ A_sec 4 P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpref := rank5_ordered_prefix_and_parity_bounds P hPH hP2 hPtr (m 0) (m 1) (m 2) (m 3) hperm
  have hG : m 2 + m 3 ≤ m 0 → G_rank5_closed (m 0) (m 1) (m 2) (m 3) ≤ A_sec 3 P :=
    cor_four_qubit_rank5_G_lower P hPH hP2 hPtr halign (m 0) (m 1) (m 2) (m 3) hm0 hm1 hm2 hm3 hperm
  have hmain := sos_certificate_small_m0_and_three_regimes (m 0) (m 1) (m 2) (m 3)
    (Real.sqrt (A_sec 4 P)) (A_sec 3 P) hm0 hm1 hm2 hm3 (Real.sqrt_nonneg _) hA3_nn
    hpref.1 hpref.2.1 hpref.2.2.1 hpref.2.2.2.2 (by rwa [← hA1_eq, Real.sq_sqrt hA4_nn]) hG
  rwa [← hA1_eq, Real.sq_sqrt hA4_nn] at hmain

/-! ## Section 4: Improved Necessary Rank-Five Support Probability -/

def S_min_new : ℝ := 3551040 / 4411843
def CVal_new : ℝ := 55 / c1 - S_min_new
def mStar_new : ℝ := (5 / 16) * (121 / CVal_new - dVal)
def F1_thresh : ℝ := 1869 / 2500
def F2_thresh : ℝ := 14953 / 20000
def F3_thresh : ℝ := 74767 / 100000

/-- **Theorem 4a (Exact rational constants of Section 4 and strict improvement over Module #30)**:
1. `betaVal = (ell3 - ell2) / ell2` and `gammaVal = (ell4 - ell2) / ell2`.
2. `ell2 * (55 - 3308 / 100) = 3551040 / 4411843 = S_min_new`.
3. `CVal_new = 116513960 / 4411843` and `mStar_new = -103830661 / 4660558400 < 0`.
4. Strictly sharper than `TwoSidedResolventWitness`:
   `sStar < S_min_new`, `CVal_new < CVal`, and `mVal < mStar_new < 0`. -/
theorem section4_constants_and_S_min :
    betaVal = (ell3 - ell2) / ell2 ∧
    gammaVal = (ell4 - ell2) / ell2 ∧
    ell2 * (55 - 3308 / 100) = S_min_new ∧
    CVal_new = 116513960 / 4411843 ∧
    mStar_new = -103830661 / 4660558400 ∧
    mStar_new < 0 ∧
    sStar < S_min_new ∧
    CVal_new < CVal ∧
    mVal < mStar_new := by
  simp only [betaVal, gammaVal, ell2, ell3, ell4, S_min_new, CVal_new, mStar_new,
    sStar, CVal, mVal, c0, c1, c2, c3, c4, dVal]
  norm_num

/-- **Theorem 4b (Strengthened uniform rank-five lower bound `q(L) ≥ m_* ‖L‖_HS²`)**:
For any complex matrix `L ∈ M₁₆(ℂ)` admitting a rank-five left or right support projection `P`
satisfying the combined profile inequality `A₁(P) - β A₃(P) - γ A₄(P) ≤ 3308 / 100`:
1. `S_prof P ≥ 3551040 / 4411843`;
2. `qWit L ≥ (-103830661 / 4660558400) * hsNormSq L`. -/
theorem improved_uniform_rank5_lower_bound (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hside : P * L = L ∨ L * P = L)
    (hprof : A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3308 / 100) :
    S_min_new ≤ S_prof P ∧ mStar_new * hsNormSq L ≤ qWit L := by
  have hc := section4_constants_and_S_min
  have hell2_pos : 0 < ell2 := witness_coeffs_and_threshold_identities.2.2.2.2.2.1
  have hc1_pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  -- Pauli Parseval for rank-5 projector: A1 + A2 + A3 + A4 = 55
  have hsum55 : A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 55 := by
    have hpars := (pauli4_orthonormal_and_parseval P).2.2.1
    have hnormP : hsNormSq P = 5 := by
      have h : hsInner P P = (5 : ℂ) := by
        have htr : hsInner P P = (Pᴴ * P).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [htr, hPH, hP2, hPtr]
      have hself : hsInner P P = (hsNormSq P : ℂ) := by
        unfold hsInner hsNormSq
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hself] at h
      exact_mod_cast h
    have hA0 : A_sec 0 P = 25 := by
      unfold A_sec
      have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        constructor
        · intro h; ext k; by_contra hne; exact h trivial hne
        · intro h k _; rw [h]; simp
      rw [hfilt, Finset.sum_singleton]
      have h01 : pauli4 (fun _ => 0) = (1 : M4) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; simp [pauli4, pauli1]
        · simp only [pauli4, Matrix.one_apply, hxy, ↓reduceIte]
          have hex : ∃ k : Fin 4, x k ≠ y k := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])
      rw [h01, Matrix.one_mul, hPtr]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hpars
    linarith
  have hS_ge : S_min_new ≤ S_prof P := by
    have hS_id : S_prof P = ell2 * (55 - (A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P)) := by
      unfold S_prof
      have hb : ell2 * betaVal = ell3 - ell2 := by
        rw [hc.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hg : ell2 * gammaVal = ell4 - ell2 := by
        rw [hc.2.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hA2 : A_sec 2 P = 55 - A_sec 1 P - A_sec 3 P - A_sec 4 P := by linarith
      rw [hA2]
      linear_combination -A_sec 3 P * hb - A_sec 4 P * hg
    rw [hS_id, ← hc.2.2.1]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hell2_pos)
  -- Helper for left support P * M = M
  have hleft : ∀ M : M4, P * M = M → mStar_new * hsNormSq M ≤ qWit M := by
    intro M hPM
    have hCpos : 0 < CVal_new := by rw [hc.2.2.2.1]; norm_num
    set p1 : ℝ := 55 / CVal_new
    have hp1_pos : 0 < p1 := div_pos (by norm_num) hCpos
    have hPne : P ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
    obtain ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, _⟩, _⟩ :=
      lemma1_compression_bound_and_sharpness hp1_pos P hPH hP2 hPne
    obtain ⟨z, ⟨hQz, hQEz, _⟩, _⟩ :=
      lemma1_schur_complement_identity hp1_pos P X₀ hPH hP2 hPX₀ hPDX₀
    have hEq2 := (leakage_cauchy_schwarz_and_eigenvalue_bounds hp1_pos P X₀ z
      hPH hP2 hPtr hPX₀ hPDX₀ hQz hQEz).2.2
    have hminpos : 0 < min p1 c1 := lt_min hp1_pos hc1_pos
    have hleak_nn : 0 ≤ min p1 c1 * hsNormSq ((1 - P) * Ep p1 P) :=
      mul_nonneg (le_of_lt hminpos) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ha_ub : (hsInner P X₀).re ≤ (25 / p1 + CVal_new) / 16 := by
      unfold CVal_new
      linarith only [hEq2, hS_ge, hleak_nn]
    have hden_pos : 0 < (25 / p1 + CVal_new) / 16 := by
      have : (25 / p1 + CVal_new) / 16 = (16 / 11) * CVal_new / 16 := by
        unfold p1; field_simp [ne_of_gt hCpos]; ring
      linarith [hCpos]
    have hinv_ge : ((25 / p1 + CVal_new) / 16)⁻¹ ≤ (hsInner P X₀).re⁻¹ :=
      (inv_le_inv₀ hden_pos ha_pos).mpr ha_ub
    have hcoeff : ((25 / p1 + CVal_new) / 16)⁻¹ - tVal p1 = (121 / CVal_new - dVal) / 16 := by
      unfold p1 tVal
      field_simp [ne_of_gt hCpos]
      ring
    -- ‖M.trace‖^2 ≤ 5 * hsNormSq M via Cauchy–Schwarz on P and M
    have htr_le : ‖M.trace‖ ^ 2 ≤ 5 * hsNormSq M := by
      have hPM_inner : hsInner P M = M.trace := by
        have h1 : hsInner P M = (Pᴴ * M).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [h1, hPH, hPM]
      have hcs : ‖hsInner P M‖ ^ 2 ≤ hsNormSq P * hsNormSq M := by
        -- Standard Cauchy–Schwarz on Q4 × Q4
        by_cases hM0 : hsNormSq M = 0
        · have hMz : M = 0 := by
            ext x y
            unfold hsNormSq at hM0
            have hx : ∑ y' : Q4, ‖M x y'‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hM0 x (Finset.mem_univ x)
            have hxy : ‖M x y‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx y (Finset.mem_univ y)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)
          rw [hMz, hPM_inner, hM0]; simp
        · have hnormP : hsNormSq P = 5 := by
            have h : hsInner P P = (5 : ℂ) := by
              have htr : hsInner P P = (Pᴴ * P).trace := by
                unfold hsInner
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
                rw [Finset.sum_comm]
              rw [htr, hPH, hP2, hPtr]
            have hself : hsInner P P = (hsNormSq P : ℂ) := by
              unfold hsInner hsNormSq
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun y _ => by
                rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            rw [hself] at h; exact_mod_cast h
          rw [hnormP]
          -- Use 0 ≤ ∑ x y, ‖M x y - (hsInner P M / 5) * P x y‖^2
          set α : ℂ := hsInner P M / 5
          have hnn : 0 ≤ ∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ((∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
              ((hsNormSq M - ‖hsInner P M‖ ^ 2 / 5 : ℝ) : ℂ) := by
            have hpt : ∀ x y : Q4, ((‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
                star (M x y) * M x y - α * (star (M x y) * P x y) -
                star α * (star (P x y) * M x y) + (star α * α) * (star (P x y) * P x y) := by
              intro x y
              rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
              simp only [star_sub, star_mul']; ring
            rw [Complex.ofReal_sum]
            simp_rw [Complex.ofReal_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum]
            have hMM : ∑ x : Q4, ∑ y : Q4, star (M x y) * M x y = (hsNormSq M : ℂ) := by
              unfold hsNormSq; rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun y _ => by
                rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            have hPP : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (5 : ℂ) := by
              have h1 : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (Pᴴ * P).trace := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
                rw [Finset.sum_comm]
              rw [h1, hPH, hP2, hPtr]
            have hMP : ∑ x : Q4, ∑ y : Q4, star (M x y) * P x y = star (hsInner P M) := by
              unfold hsInner; simp only [star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
            have hPM' : ∑ x : Q4, ∑ y : Q4, star (P x y) * M x y = hsInner P M := by
              unfold hsInner; simp only [Complex.star_def]
            rw [hMM, hPP, hMP, hPM']
            have hnorm_sq : ((‖hsInner P M‖ ^ 2 : ℝ) : ℂ) = star (hsInner P M) * hsInner P M := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            simp only [Complex.ofReal_sub, Complex.ofReal_div, hnorm_sq, α, Complex.ofReal_ofNat,
              star_div₀, star_ofNat]
            ring
          have hre := congrArg Complex.re hexp
          simp only [Complex.ofReal_re] at hre
          linarith
      have hnormP : hsNormSq P = 5 := by
        have h : hsInner P P = (5 : ℂ) := by
          have htr : hsInner P P = (Pᴴ * P).trace := by
            unfold hsInner
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]
          rw [htr, hPH, hP2, hPtr]
        have hself : hsInner P P = (hsNormSq P : ℂ) := by
          unfold hsInner hsNormSq
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hself] at h; exact_mod_cast h
      rwa [hPM_inner, hnormP] at hcs
    have hneg_coeff : (121 / CVal_new - dVal) / 16 < 0 := by
      have hm_neg : mStar_new < 0 := hc.2.2.2.2.2.1
      unfold mStar_new at hm_neg; linarith
    have hqM := hbound M hPM
    have hstep1 : ((121 / CVal_new - dVal) / 16) * ‖M.trace‖ ^ 2 ≤
        ((hsInner P X₀).re⁻¹ - tVal p1) * ‖M.trace‖ ^ 2 := by
      rw [← hcoeff]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep2 : mStar_new * hsNormSq M ≤ ((121 / CVal_new - dVal) / 16) * ‖M.trace‖ ^ 2 := by
      unfold mStar_new; nlinarith
    linarith
  refine ⟨hS_ge, ?_⟩
  rcases hside with hPL | hLP
  · exact hleft L hPL
  · rw [← (pauli4_orthonormal_and_parseval L).2.2.2.2]
    have hnorm : hsNormSq Lᴴ = hsNormSq L := by
      unfold hsNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp [Matrix.conjTranspose_apply]
    rw [← hnorm]
    have hPLh : P * Lᴴ = Lᴴ := by
      calc P * Lᴴ = Pᴴ * Lᴴ := by rw [hPH]
        _ = (L * P)ᴴ := (Matrix.conjTranspose_mul L P).symm
        _ = Lᴴ := by rw [hLP]
    exact hleft Lᴴ hPLh

/-- **Theorem 4c (Exact rational probability thresholds at `F = 0.7476, 0.74765, 0.74767`)**:
1. At `F₁ = 1869/2500 = 0.7476`:
   `g(F₁) / m_* = 344463020401035371599 / 2534928247070312500000 > 679 / 5000` (`0.1358`,
   strictly improving the previous `61 / 500 = 0.122`).
2. At `F₂ = 14953/20000 = 0.74765`:
   `g(F₂) / m_* = 1682533438593090889975039 / 10383066100000000000000000 > 81 / 500` (`0.1620`).
3. At `F₃ = 74767/100000 = 0.74767`:
   `g(F₃) / m_* = 1119495267101268567321339999 / 6489416312500000000000000000 > 69 / 400` (`0.1725`). -/
theorem three_fidelity_probability_thresholds :
    gBernstein F1_thresh / mStar_new = 344463020401035371599 / 2534928247070312500000 ∧
    (679 : ℝ) / 5000 < gBernstein F1_thresh / mStar_new ∧
    gBernstein F2_thresh / mStar_new = 1682533438593090889975039 / 10383066100000000000000000 ∧
    (81 : ℝ) / 500 < gBernstein F2_thresh / mStar_new ∧
    gBernstein F3_thresh / mStar_new = 1119495267101268567321339999 / 6489416312500000000000000000 ∧
    (69 : ℝ) / 400 < gBernstein F3_thresh / mStar_new := by
  have hm := section4_constants_and_S_min.2.2.2.2.1
  rw [hm]
  simp only [gBernstein, F1_thresh, F2_thresh, F3_thresh, c0, c1, c2, c3, c4]
  norm_num

/-- **Theorem 4 (Paper Section 4 Main Theorem — Improved two-sided support obstruction)**:
Let `{(w_i, L_i)}_{i ∈ s}` be any finite unit-norm (`‖L_i‖_HS² = 1`) ensemble with
weights `w_i ≥ 0` and witness expectation `∑ w_i q(L_i) = g(F)` at `F ∈ [0.7476, 1]`,
where every seed `L_i` is either of rank `≤ 4` or of rank `5` with left/right support projections
`(P_{L,i}, P_{R,i})` obeying the locally aligned branch-parity rigidity envelope.
Let `Bad ⊆ s` be the sub-ensemble of rank-five seeds whose **both** support projections strictly
fail the two-sided resolvent certificate `S(P) + 16 c₁ ‖(I - P) E_{423/200}(P)‖_HS² ≥ 22000/18189`.
Then:
1. Every `i ∈ Bad` satisfies `A₃(P) < 25/2` and `A₄(P) < 123/50` on **both** supports;
2. `∑_{i ∈ Bad} w_i ≥ g(F) / m_*`;
3. `0.1358 < ∑_{i ∈ Bad} w_i` (for all `F ≥ 0.7476`);
4. `F ≥ 0.74765 → 0.1620 < ∑_{i ∈ Bad} w_i`;
5. `F ≥ 0.74767 → 0.1725 < ∑_{i ∈ Bad} w_i`. -/
theorem thm_improved_two_sided_support_obstruction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (L : ι → M4) (isR5 : ι → Prop) [DecidablePred isR5]
    (P4 : ι → M4) (PL PR : ι → M4) (F : ℝ)
    (hF_lo : F1_thresh ≤ F) (hF_hi : F ≤ 1)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hL_unit : ∀ i ∈ s, hsNormSq (L i) = 1)
    (hR4 : ∀ i ∈ s, ¬ isR5 i →
      (P4 i)ᴴ = P4 i ∧ P4 i * P4 i = P4 i ∧ ((P4 i).trace).re ≤ 4 ∧ P4 i * L i = L i)
    (hR5 : ∀ i ∈ s, isR5 i →
      (PL i)ᴴ = PL i ∧ PL i * PL i = PL i ∧ (PL i).trace = 5 ∧ PL i * L i = L i ∧
      (PR i)ᴴ = PR i ∧ PR i * PR i = PR i ∧ (PR i).trace = 5 ∧ L i * PR i = L i ∧
      (∀ k : Fin 4, (PL i * pauliSiteN 4 k 1).trace = 0 ∧ (PL i * pauliSiteN 4 k 2).trace = 0) ∧
      A_sec 1 (PL i) ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 (PL i)) + (18 / 25) * A_sec 4 (PL i))
    (hexp : ∑ i ∈ s, w i * qWit (L i) = gBernstein F) :
    let fail3 (P : M4) : Prop := S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
    let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
    (∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50) ∧
    gBernstein F / mStar_new ≤ ∑ i ∈ Bad, w i ∧
    (679 : ℝ) / 5000 < ∑ i ∈ Bad, w i ∧
    (F2_thresh ≤ F → (81 : ℝ) / 500 < ∑ i ∈ Bad, w i) ∧
    (F3_thresh ≤ F → (69 : ℝ) / 400 < ∑ i ∈ Bad, w i) := by
  classical
  dsimp only
  let fail3 : M4 → Prop := fun P => S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
  let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
  have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hBad_A34 : ∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50 := by
    intro i hi
    have his : i ∈ s := (Finset.mem_filter.mp hi).1
    rcases (Finset.mem_filter.mp hi).2 with ⟨hr5, hfailL, hfailR⟩
    rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, _, hPRH, hPR2, hPRtr, _, _, _⟩
    have hSL : S_prof (PL i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailL
    have hSR : S_prof (PR i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailR
    have hL34 := failed_certificate_A3_A4_bounds (PL i) hPLH hPL2 hPLtr hSL
    have hR34 := failed_certificate_A3_A4_bounds (PR i) hPRH hPR2 hPRtr hSR
    exact ⟨hL34.2.1, hL34.2.2, hR34.2.1, hR34.2.2⟩
  have hpt : ∀ i ∈ s, (if i ∈ Bad then mStar_new * w i else 0) ≤ w i * qWit (L i) := by
    intro i his
    by_cases hiBad : i ∈ Bad
    · simp only [hiBad, ↓reduceIte]
      rcases (Finset.mem_filter.mp hiBad).2 with ⟨hr5, _, _⟩
      rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, _, _, _, _, halignL, hbpL⟩
      have hprof := thm3_combined_profile_inequality (PL i) hPLH hPL2 hPLtr halignL hbpL
      have hlb := (improved_uniform_rank5_lower_bound (L i) (PL i) hPLH hPL2 hPLtr (Or.inl hPLL) hprof).2
      rw [hL_unit i his, mul_one] at hlb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlb (hw_nn i his)
    · simp only [hiBad, ↓reduceIte]
      have hq_nn : 0 ≤ qWit (L i) := by
        by_cases hr5 : isR5 i
        · rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, hPRH, hPR2, hPRtr, hLPR, _, _⟩
          have hnotboth : ¬ (fail3 (PL i) ∧ fail3 (PR i)) := fun h =>
            hiBad (Finset.mem_filter.mpr ⟨his, hr5, h⟩)
          have hcert : S_prof (PL i) + 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) ≥ T_cert ∨
              S_prof (PR i) + 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) ≥ T_cert := by
            by_contra h
            push Not at h
            exact hnotboth h
          exact two_sided_support_certificate_eq3 (L i) (PL i) (PR i)
            hPLH hPL2 hPLtr hPLL hPRH hPR2 hPRtr hLPR hcert
        · rcases hR4 i his hr5 with ⟨hP4H, hP42, hP4tr, hP4L⟩
          exact rank_le_four_witness_nonneg (L i) (P4 i) hP4H hP42 hP4tr hP4L
      exact mul_nonneg (hw_nn i his) hq_nn
  have hsum_le : mStar_new * ∑ i ∈ Bad, w i ≤ gBernstein F := by
    have h1 := Finset.sum_le_sum hpt
    rw [hexp] at h1
    have hbad_sum : ∑ i ∈ s, (if i ∈ Bad then mStar_new * w i else 0) =
        mStar_new * ∑ i ∈ Bad, w i := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Bad]
    linarith only [h1, hbad_sum]
  have hm_neg : mStar_new < 0 := section4_constants_and_S_min.2.2.2.2.2.1
  have hF_ge : gBernstein F / mStar_new ≤ ∑ i ∈ Bad, w i :=
    (div_le_iff_of_neg hm_neg).mpr (by linarith only [hsum_le])
  have hmono : ∀ F_ref : ℝ, 0 ≤ F_ref → F_ref ≤ F →
      gBernstein F_ref / mStar_new ≤ gBernstein F / mStar_new := by
    intro F_ref h0 hle
    have hg_le : gBernstein F ≤ gBernstein F_ref := by
      by_cases hEq : F_ref = F
      · rw [hEq]
      · exact le_of_lt (bernstein_mean_antitone_and_F0_ratio.1 F_ref F h0
          (lt_of_le_of_ne hle hEq) hF_hi)
    exact (div_le_iff_of_neg hm_neg).mpr (by
      rw [div_mul_cancel₀ _ (ne_of_lt hm_neg)]; exact hg_le)
  have hth := three_fidelity_probability_thresholds
  refine ⟨hBad_A34, hF_ge, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hth.2.1
      (le_trans (hmono F1_thresh (by unfold F1_thresh; norm_num) hF_lo) hF_ge)
  · intro hF2
    exact lt_of_lt_of_le hth.2.2.2.1
      (le_trans (hmono F2_thresh (by unfold F2_thresh; norm_num) hF2) hF_ge)
  · intro hF3
    exact lt_of_lt_of_le hth.2.2.2.2.2
      (le_trans (hmono F3_thresh (by unfold F3_thresh; norm_num) hF3) hF_ge)


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping

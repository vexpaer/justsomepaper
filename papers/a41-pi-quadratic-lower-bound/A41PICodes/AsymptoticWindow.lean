import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import A41PICodes.Basic
import A41PICodes.WeightsMoments

/-!
# Analytic Asymptotic Window Theorem (`M ≥ 42`, `N ∈ [1.505 M², 1.580 M²]`) (A41)

Proves via three explicit positive-coefficient degree-6 Bernstein polynomial identities that
for EVERY `M ≥ 42`, EVERY `n : ℕ` with `N = n + 1 ∈ [1.505 M², 1.580 M²]`, and EVERY
`t ≤ 2M - 2`, we have:
  `alphaWeight M t < (2 / (n + 1)) * lb3Sum M t n`.
-/

namespace A41PICodes

noncomputable section

lemma bernstein_sub1 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 200 : ℝ) ≤
      (2 / (153 / 100 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (301 / 200 : ℝ)) * (4 * x ^ 2 / (301 / 200 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (153 / 100 : ℝ)) * (4 * x ^ 4 / (153 / 100 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (301 / 200 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (301 / 200 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) := by
  have hident :
      (2 / (153 / 100 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (301 / 200 : ℝ)) * (4 * x ^ 2 / (301 / 200 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (153 / 100 : ℝ)) * (4 * x ^ 4 / (153 / 100 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (301 / 200 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (301 / 200 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) - (3 / 200 : ℝ) =
    (4223 / 91800 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (34823 / 15300 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (9982257092861 / 1168285398840 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (10226037387641 / 876214049130 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (122872457004777010476047 / 17285360294608356079080 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (98449923402988026634207 / 43213400736520890197700 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (431556185073680599295064289937 / 1114831081197602913838626382804200 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by ring
  have h1x : 0 ≤ 1 - x := by linarith
  have hnn : 0 ≤
    (4223 / 91800 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (34823 / 15300 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (9982257092861 / 1168285398840 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (10226037387641 / 876214049130 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (122872457004777010476047 / 17285360294608356079080 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (98449923402988026634207 / 43213400736520890197700 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (431556185073680599295064289937 / 1114831081197602913838626382804200 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by positivity
  linarith

lemma bernstein_sub2 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (19 / 500 : ℝ) ≤
      (2 / (311 / 200 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (153 / 100 : ℝ)) * (4 * x ^ 2 / (153 / 100 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (311 / 200 : ℝ)) * (4 * x ^ 4 / (311 / 200 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (153 / 100 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (153 / 100 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) := by
  have hident :
      (2 / (311 / 200 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (153 / 100 : ℝ)) * (4 * x ^ 2 / (153 / 100 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (311 / 200 : ℝ)) * (4 * x ^ 4 / (311 / 200 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (153 / 100 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (153 / 100 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) - (19 / 500 : ℝ) =
    (91 / 155500 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (155773 / 77750 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (6211617522647 / 779709312900 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (2178556476899 / 194927328225 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (16891852905012804078109 / 2431381024052900016300 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (5779028705930190333161 / 2605051097199535731750 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (268830529704062293537915061662039 / 17806874966253053501445336575209500 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by ring
  have h1x : 0 ≤ 1 - x := by linarith
  have hnn : 0 ≤
    (91 / 155500 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (155773 / 77750 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (6211617522647 / 779709312900 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (2178556476899 / 194927328225 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (16891852905012804078109 / 2431381024052900016300 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (5779028705930190333161 / 2605051097199535731750 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (268830529704062293537915061662039 / 17806874966253053501445336575209500 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by positivity
  linarith

lemma bernstein_sub3 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 / 125 : ℝ) ≤
      (2 / (79 / 50 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (311 / 200 : ℝ)) * (4 * x ^ 2 / (311 / 200 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (79 / 50 : ℝ)) * (4 * x ^ 4 / (79 / 50 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (311 / 200 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (311 / 200 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) := by
  have hident :
      (2 / (79 / 50 : ℝ)) * (16 / 15 : ℝ)
      - (2 / (311 / 200 : ℝ)) * (4 * x ^ 2 / (311 / 200 : ℝ) ^ 2) * (32 / 35 : ℝ)
      + (2 / (79 / 50 : ℝ)) * (4 * x ^ 4 / (79 / 50 : ℝ) ^ 4) * (256 / 189 : ℝ)
      - (2 / (311 / 200 : ℝ)) * ((16 / 9 : ℝ) * x ^ 6 / (311 / 200 : ℝ) ^ 6) * (256 / 99 : ℝ)
      - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2) - (2 / 125 : ℝ) =
    (26 / 29625 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (19802 / 9875 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (3355106537792 / 415859193575 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (4811403878506 / 415859193575 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (3254679901366995739304 / 437339230407205098525 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (5303029866798651872708 / 2186696152036025492625 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (48066934098953484948615312404854 / 675062427375502075158320797196625 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by ring
  have h1x : 0 ≤ 1 - x := by linarith
  have hnn : 0 ≤
    (26 / 29625 : ℝ) * x ^ 0 * (1 - x) ^ 6 +
    (19802 / 9875 : ℝ) * x ^ 1 * (1 - x) ^ 5 +
    (3355106537792 / 415859193575 : ℝ) * x ^ 2 * (1 - x) ^ 4 +
    (4811403878506 / 415859193575 : ℝ) * x ^ 3 * (1 - x) ^ 3 +
    (3254679901366995739304 / 437339230407205098525 : ℝ) * x ^ 4 * (1 - x) ^ 2 +
    (5303029866798651872708 / 2186696152036025492625 : ℝ) * x ^ 5 * (1 - x) ^ 1 +
    (48066934098953484948615312404854 / 675062427375502075158320797196625 : ℝ) * x ^ 6 * (1 - x) ^ 0 := by positivity
  linarith


lemma bound_S0 (M : ℕ) (N c2 : ℝ) (hM : 42 ≤ M) (hc2 : (301 / 200 : ℝ) ≤ c2)
    (hNpos : 0 < N) (hN_hi : N ≤ c2 * (M : ℝ) ^ 2) :
    (2 / c2) * (16 / 15 : ℝ) * (M : ℝ) ^ 3 - (1 / 10000 : ℝ) * (M : ℝ) ^ 3 ≤
      (2 / N) * S0 M := by
  have hM42 : (42 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (42 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM4 : (42 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by nlinarith
  have hc2_pos : 0 < c2 := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  unfold S0
  have h1 : (2 / c2) * (16 / 15 : ℝ) * (M : ℝ) ^ 3 - 2 / (15 * c2 * (M : ℝ)) =
      (2 / (c2 * (M : ℝ) ^ 2)) * ((16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15) := by
    field_simp
  have hS0_nn : 0 ≤ (16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15 := by
    have : (1 : ℝ) ≤ 16 * (M : ℝ) ^ 4 := by linarith
    nlinarith
  have h2 : (2 / (c2 * (M : ℝ) ^ 2)) * ((16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15) ≤
      (2 / N) * ((16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hNpos hN_hi) hS0_nn
  have h3 : 2 / (15 * c2 * (M : ℝ)) ≤ (1 / 10000 : ℝ) * (M : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : (2 : ℝ) ≤ (1 / 10000 : ℝ) * (15 * (301 / 200 : ℝ)) * (42 : ℝ) ^ 4 := by norm_num
    have h5 : (1 / 10000 : ℝ) * (15 * (301 / 200 : ℝ)) * (42 : ℝ) ^ 4 ≤
        (1 / 10000 : ℝ) * (M : ℝ) ^ 3 * (15 * c2 * (M : ℝ)) := by
      have : (1 / 10000 : ℝ) * (M : ℝ) ^ 3 * (15 * c2 * (M : ℝ)) =
          (1 / 10000 : ℝ) * (15 * c2) * (M : ℝ) ^ 4 := by ring
      rw [this]
      exact mul_le_mul (by linarith) hM4 (by positivity) (by positivity)
    linarith
  linarith

lemma bound_T1 (M t : ℕ) (N c1 : ℝ) (hM : 42 ≤ M) (ht2 : t ≤ 2 * M - 2)
    (hc1 : (301 / 200 : ℝ) ≤ c1) (hN_lo : c1 * (M : ℝ) ^ 2 ≤ N) :
    let y : ℝ := (2 * (t : ℝ) + 1) / (4 * (M : ℝ))
    (2 / N) * (((t : ℝ) * ((t : ℝ) + 1) / (N ^ 2 - 1)) * S1 M) ≤
      (2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ) * (M : ℝ) ^ 3 + (1 / 10000 : ℝ) * (M : ℝ) ^ 3 := by
  intro y
  have hM42 : (42 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hc1_pos : 0 < c1 := by linarith
  have hM2 : (42 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM4 : (42 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by nlinarith
  have hN2 : c1 ^ 2 * (M : ℝ) ^ 4 ≤ N ^ 2 := by
    have hsq : (c1 * (M : ℝ) ^ 2) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN_lo 2
    linarith
  have hN2_1 : (999999 / 1000000 : ℝ) * (c1 ^ 2 * (M : ℝ) ^ 4) ≤ N ^ 2 - 1 := by
    have hc1_2 : (301 / 200 : ℝ) ^ 2 ≤ c1 ^ 2 := by nlinarith
    have hprod : (1000000 : ℝ) ≤ c1 ^ 2 * (M : ℝ) ^ 4 := by
      have : (1000000 : ℝ) ≤ (301 / 200 : ℝ) ^ 2 * (42 : ℝ) ^ 4 := by norm_num
      have hmul := mul_le_mul hc1_2 hM4 (by positivity) (by positivity)
      linarith
    linarith
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one (by positivity)]
    have : 2 * t + 1 ≤ 4 * M := by omega
    exact_mod_cast this
  have htt1 : (t : ℝ) * ((t : ℝ) + 1) ≤ 4 * (M : ℝ) ^ 2 * y ^ 2 := by
    have : (t : ℝ) * ((t : ℝ) + 1) = 4 * (M : ℝ) ^ 2 * y ^ 2 - 1 / 4 := by
      dsimp only [y]; field_simp; ring
    linarith
  have hS1_nn : 0 ≤ S1 M := by
    unfold S1
    have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by linarith
    have h2 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 1 := by linarith
    positivity
  have hstep1 : (2 / N) * (((t : ℝ) * ((t : ℝ) + 1) / (N ^ 2 - 1)) * S1 M) ≤
      (2 / (c1 * (M : ℝ) ^ 2)) *
        ((4 * (M : ℝ) ^ 2 * y ^ 2) / ((999999 / 1000000 : ℝ) * (c1 ^ 2 * (M : ℝ) ^ 4)) *
          ((32 / 35 : ℝ) * (M : ℝ) ^ 7)) := by
    apply mul_le_mul
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_lo
    · apply mul_le_mul _ (S1_le_leading M (by omega)) hS1_nn (by positivity)
      exact div_le_div₀ (by positivity) htt1 (by positivity) hN2_1
    · have : 0 < N ^ 2 - 1 := by
        have : 0 < (999999 / 1000000 : ℝ) * (c1 ^ 2 * (M : ℝ) ^ 4) := by positivity
        linarith
      positivity
    · positivity
  have hsimp : (2 / (c1 * (M : ℝ) ^ 2)) *
      ((4 * (M : ℝ) ^ 2 * y ^ 2) / ((999999 / 1000000 : ℝ) * (c1 ^ 2 * (M : ℝ) ^ 4)) *
        ((32 / 35 : ℝ) * (M : ℝ) ^ 7)) =
      (1000000 / 999999 : ℝ) * ((2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ) * (M : ℝ) ^ 3) := by
    field_simp
  have herr : (1 / 999999 : ℝ) * ((2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ) * (M : ℝ) ^ 3) ≤
      (1 / 10000 : ℝ) * (M : ℝ) ^ 3 := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hc1_3 : (301 / 200 : ℝ) ^ 3 ≤ c1 ^ 3 := pow_le_pow_left₀ (by positivity) hc1 3
    have hdiv : (2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ) ≤ 10 := by
      have h1 : (2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ) = (256 / 35 : ℝ) * y ^ 2 / c1 ^ 3 := by ring
      rw [h1, div_le_iff₀ (by positivity)]
      have : (256 / 35 : ℝ) * y ^ 2 ≤ 256 / 35 := by linarith
      have : (256 / 35 : ℝ) ≤ 10 * (301 / 200 : ℝ) ^ 3 := by norm_num
      linarith
    have hM3 : 0 ≤ (M : ℝ) ^ 3 := by positivity
    have hcoef : (1 / 999999 : ℝ) * ((2 / c1) * (4 * y ^ 2 / c1 ^ 2) * (32 / 35 : ℝ)) ≤ 1 / 10000 := by linarith
    have := mul_le_mul_of_nonneg_right hcoef hM3
    linarith
  linarith

lemma bound_T2 (M t : ℕ) (N c2 : ℝ) (hM : 42 ≤ M) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * M - 2)
    (hc2_lo : (301 / 200 : ℝ) ≤ c2) (hN_ge : (2000 : ℝ) ≤ N) (hN_hi : N ≤ c2 * (M : ℝ) ^ 2) :
    let y : ℝ := (2 * (t : ℝ) + 1) / (4 * (M : ℝ))
    (2 / c2) * (4 * y ^ 4 / c2 ^ 4) * (256 / 189 : ℝ) * (M : ℝ) ^ 3 - (4 / 1000 : ℝ) * (M : ℝ) ^ 3 ≤
      (2 / N) * ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
        (4 * (N ^ 2 - 1) * (N ^ 2 - 4)) * S2 M) := by
  intro y
  have hM42 : (42 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hc2_pos : 0 < c2 := by linarith
  have hNpos : 0 < N := by linarith
  have hM2 : (42 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one (by positivity)]
    have : 2 * t + 1 ≤ 4 * M := by omega
    exact_mod_cast this
  have ht_nn : 0 ≤ ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have : 0 ≤ (t : ℝ) - 1 := by linarith
    positivity
  have hS2_lb := S2_ge_bound M (by omega)
  have hS2_lb_nn : 0 ≤ (256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7 := by
    have : (256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7 =
        (M : ℝ) ^ 7 * ((256 / 189 : ℝ) * (M : ℝ) ^ 2 - 1472 / 315) := by ring
    rw [this]
    have : 0 ≤ (256 / 189 : ℝ) * (M : ℝ) ^ 2 - 1472 / 315 := by linarith
    positivity
  have hN2_ge : (4000000 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2_1_pos : 0 < N ^ 2 - 1 := by linarith
  have hN2_4_pos : 0 < N ^ 2 - 4 := by linarith
  have hden_pos : 0 < 4 * (N ^ 2 - 1) * (N ^ 2 - 4) := by positivity
  have hden_le : 4 * (N ^ 2 - 1) * (N ^ 2 - 4) ≤ 4 * (c2 * (M : ℝ) ^ 2) ^ 4 := by
    have hN2_le : N ^ 2 ≤ (c2 * (M : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hNpos) hN_hi 2
    have h1 : (N ^ 2 - 1) * (N ^ 2 - 4) ≤ N ^ 2 * N ^ 2 :=
      mul_le_mul (by linarith) (by linarith) (le_of_lt hN2_4_pos) (by positivity)
    have h2 : N ^ 2 * N ^ 2 ≤ (c2 * (M : ℝ) ^ 2) ^ 2 * (c2 * (M : ℝ) ^ 2) ^ 2 :=
      mul_le_mul hN2_le hN2_le (by positivity) (by positivity)
    have h3 : (c2 * (M : ℝ) ^ 2) ^ 2 * (c2 * (M : ℝ) ^ 2) ^ 2 = (c2 * (M : ℝ) ^ 2) ^ 4 := by ring
    linarith
  have hstep1 : (2 / (c2 * (M : ℝ) ^ 2)) *
      ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) / (4 * (c2 * (M : ℝ) ^ 2) ^ 4) *
        ((256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7)) ≤
      (2 / N) * ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
        (4 * (N ^ 2 - 1) * (N ^ 2 - 4)) * S2 M) := by
    apply mul_le_mul
    · exact div_le_div_of_nonneg_left (by positivity) hNpos hN_hi
    · apply mul_le_mul _ hS2_lb hS2_lb_nn (by positivity)
      exact div_le_div_of_nonneg_left ht_nn hden_pos hden_le
    · positivity
    · positivity
  have ht4_ge : 16 * (M : ℝ) ^ 4 * y ^ 4 - 10 * (M : ℝ) ^ 2 * y ^ 2 ≤
      ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
    have : ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) =
        16 * (M : ℝ) ^ 4 * y ^ 4 - 10 * (M : ℝ) ^ 2 * y ^ 2 + 9 / 16 := by
      dsimp only [y]; field_simp; ring
    linarith
  have hstep2 : (2 / (c2 * (M : ℝ) ^ 2)) *
      ((16 * (M : ℝ) ^ 4 * y ^ 4 - 10 * (M : ℝ) ^ 2 * y ^ 2) / (4 * (c2 * (M : ℝ) ^ 2) ^ 4) *
        ((256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7)) ≤
      (2 / (c2 * (M : ℝ) ^ 2)) *
      ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) / (4 * (c2 * (M : ℝ) ^ 2) ^ 4) *
        ((256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hS2_lb_nn
    exact div_le_div_of_nonneg_right ht4_ge (by positivity)
  have hsimp : (2 / (c2 * (M : ℝ) ^ 2)) *
      ((16 * (M : ℝ) ^ 4 * y ^ 4 - 10 * (M : ℝ) ^ 2 * y ^ 2) / (4 * (c2 * (M : ℝ) ^ 2) ^ 4) *
        ((256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7)) =
      (2 / c2) * (4 * y ^ 4 / c2 ^ 4) * (256 / 189 : ℝ) * (M : ℝ) ^ 3 -
      ((2 / c2 ^ 5) * ((4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2) / (M : ℝ) ^ 2) * (M : ℝ) ^ 3) +
      (2 / c2 ^ 5) * ((5 / 2 : ℝ) * (1472 / 315 : ℝ) * y ^ 2 / (M : ℝ) ^ 4) * (M : ℝ) ^ 3 := by
    field_simp; ring
  have hplus_nn : 0 ≤ (2 / c2 ^ 5) * ((5 / 2 : ℝ) * (1472 / 315 : ℝ) * y ^ 2 / (M : ℝ) ^ 4) * (M : ℝ) ^ 3 := by
    positivity
  have herr2 : (2 / c2 ^ 5) * ((4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2) / (M : ℝ) ^ 2) * (M : ℝ) ^ 3 ≤
      (4 / 1000 : ℝ) * (M : ℝ) ^ 3 := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hy4 : y ^ 4 ≤ 1 := by nlinarith
    have hc2_5 : (301 / 200 : ℝ) ^ 5 ≤ c2 ^ 5 := pow_le_pow_left₀ (by positivity) hc2_lo 5
    have hnum : 4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2 ≤ 23 := by linarith
    have hdenom : (301 / 200 : ℝ) ^ 5 * (42 : ℝ) ^ 2 ≤ c2 ^ 5 * (M : ℝ) ^ 2 :=
      mul_le_mul hc2_5 hM2 (by positivity) (by positivity)
    have hcoef : (2 / c2 ^ 5) * ((4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2) / (M : ℝ) ^ 2) ≤ (4 / 1000 : ℝ) := by
      have h1 : (2 / c2 ^ 5) * ((4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2) / (M : ℝ) ^ 2) =
          2 * (4 * (1472 / 315 : ℝ) * y ^ 4 + (5 / 2 : ℝ) * (256 / 189 : ℝ) * y ^ 2) / (c2 ^ 5 * (M : ℝ) ^ 2) := by ring
      rw [h1, div_le_iff₀ (by positivity)]
      have h46 : (46 : ℝ) ≤ (4 / 1000 : ℝ) * ((301 / 200 : ℝ) ^ 5 * (42 : ℝ) ^ 2) := by norm_num
      linarith
    have hM3 : 0 ≤ (M : ℝ) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right hcoef hM3
    linarith
  linarith

lemma bound_T3 (M t : ℕ) (N c1 : ℝ) (hM : 42 ≤ M) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * M - 2)
    (hc1 : (301 / 200 : ℝ) ≤ c1) (hN_ge : (2000 : ℝ) ≤ N) (hN_lo : c1 * (M : ℝ) ^ 2 ≤ N) :
    let y : ℝ := (2 * (t : ℝ) + 1) / (4 * (M : ℝ))
    (2 / N) * ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
      (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9)) * S3 M) ≤
      (2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ) * (M : ℝ) ^ 3 + (1 / 10000 : ℝ) * (M : ℝ) ^ 3 := by
  intro y
  have hM42 : (42 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hc1_pos : 0 < c1 := by linarith
  have hM2 : (42 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one (by positivity)]
    have : 2 * t + 1 ≤ 4 * M := by omega
    exact_mod_cast this
  have hS3_nn : 0 ≤ S3 M := by
    unfold S3
    have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 4 := by linarith
    have h2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by linarith
    have h3 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 9 := by linarith
    have h4 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 1 := by linarith
    positivity
  have hN2_ge : (4000000 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2_1_pos : 0 < N ^ 2 - 1 := by linarith
  have hN2_4_pos : 0 < N ^ 2 - 4 := by linarith
  have hN2_9_pos : 0 < N ^ 2 - 9 := by linarith
  have hden_pos : 0 < 36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9) := by positivity
  by_cases ht2' : t ≤ 2
  · have hzero : ((t : ℝ) - 2) * ((t : ℝ) - 1) = 0 := by
      have : t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    have hlhs0 : (2 / N) * ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
        (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9)) * S3 M) = 0 := by
      have : ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) =
          (((t : ℝ) - 2) * ((t : ℝ) - 1)) * ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := by ring
      rw [this, hzero, zero_mul, zero_div, zero_mul, mul_zero]
    rw [hlhs0]; positivity
  · have ht3 : 3 ≤ t := by omega
    have ht3R : (3 : ℝ) ≤ t := by exact_mod_cast ht3
    have h1 : ((t : ℝ) - 2) * ((t : ℝ) + 3) ≤ 4 * (M : ℝ) ^ 2 * y ^ 2 := by
      have : ((t : ℝ) - 2) * ((t : ℝ) + 3) = 4 * (M : ℝ) ^ 2 * y ^ 2 - 25 / 4 := by
        dsimp only [y]; field_simp; ring
      linarith
    have h2 : ((t : ℝ) - 1) * ((t : ℝ) + 2) ≤ 4 * (M : ℝ) ^ 2 * y ^ 2 := by
      have : ((t : ℝ) - 1) * ((t : ℝ) + 2) = 4 * (M : ℝ) ^ 2 * y ^ 2 - 9 / 4 := by
        dsimp only [y]; field_simp; ring
      linarith
    have h3 : (t : ℝ) * ((t : ℝ) + 1) ≤ 4 * (M : ℝ) ^ 2 * y ^ 2 := by
      have : (t : ℝ) * ((t : ℝ) + 1) = 4 * (M : ℝ) ^ 2 * y ^ 2 - 1 / 4 := by
        dsimp only [y]; field_simp; ring
      linarith
    have hn1 : 0 ≤ ((t : ℝ) - 2) * ((t : ℝ) + 3) := by
      have : 0 ≤ (t : ℝ) - 2 := by linarith
      positivity
    have hn2 : 0 ≤ ((t : ℝ) - 1) * ((t : ℝ) + 2) := by
      have : 0 ≤ (t : ℝ) - 1 := by linarith
      positivity
    have hn3 : 0 ≤ (t : ℝ) * ((t : ℝ) + 1) := by positivity
    have ht6_le : ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) ≤
        64 * (M : ℝ) ^ 6 * y ^ 6 := by
      have h12 := mul_le_mul h1 h2 hn2 (by positivity)
      have h123 := mul_le_mul h12 h3 hn3 (by positivity)
      linarith
    have ht6_nn : 0 ≤ ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) := by
      have : ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) =
          (((t : ℝ) - 2) * ((t : ℝ) + 3)) * (((t : ℝ) - 1) * ((t : ℝ) + 2)) * ((t : ℝ) * ((t : ℝ) + 1)) := by ring
      rw [this]; positivity
    have hden_ge : 36 * (99999 / 100000 : ℝ) * (c1 * (M : ℝ) ^ 2) ^ 6 ≤
        36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9) := by
      have hpoly : (99999 / 100000 : ℝ) * N ^ 6 ≤ (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9) := by
        have hEq : (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9) = N ^ 6 - 14 * N ^ 4 + 49 * N ^ 2 - 36 := by ring
        rw [hEq]
        have hN4 : (4000000 : ℝ) * N ^ 4 ≤ N ^ 6 := by
          have : N ^ 6 = N ^ 2 * N ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hN2_ge (by positivity)
        have : (1 / 100000 : ℝ) * N ^ 6 ≥ 40 * N ^ 4 := by linarith
        have : 36 ≤ 49 * N ^ 2 := by linarith
        linarith
      have hN6 : (c1 * (M : ℝ) ^ 2) ^ 6 ≤ N ^ 6 := pow_le_pow_left₀ (by positivity) hN_lo 6
      linarith
    have hstep1 : (2 / N) * ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
        (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9)) * S3 M) ≤
        (2 / (c1 * (M : ℝ) ^ 2)) * ((64 * (M : ℝ) ^ 6 * y ^ 6) / (36 * (99999 / 100000 : ℝ) * (c1 * (M : ℝ) ^ 2) ^ 6) *
          ((256 / 99 : ℝ) * (M : ℝ) ^ 11)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_lo
      · apply mul_le_mul _ (S3_le_leading M (by omega)) hS3_nn (by positivity)
        exact div_le_div₀ (by positivity) ht6_le (by positivity) hden_ge
      · positivity
      · positivity
    have hsimp : (2 / (c1 * (M : ℝ) ^ 2)) * ((64 * (M : ℝ) ^ 6 * y ^ 6) / (36 * (99999 / 100000 : ℝ) * (c1 * (M : ℝ) ^ 2) ^ 6) *
        ((256 / 99 : ℝ) * (M : ℝ) ^ 11)) =
        (100000 / 99999 : ℝ) * ((2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ) * (M : ℝ) ^ 3) := by
      field_simp; ring
    have herr3 : (1 / 99999 : ℝ) * ((2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ) * (M : ℝ) ^ 3) ≤
        (1 / 10000 : ℝ) * (M : ℝ) ^ 3 := by
      have hy6 : y ^ 6 ≤ 1 := pow_le_one₀ hy0 hy1
      have hc1_7 : (301 / 200 : ℝ) ^ 7 ≤ c1 ^ 7 := pow_le_pow_left₀ (by positivity) hc1 7
      have hcoef : (2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ) ≤ 5 := by
        have h1 : (2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ) = (8192 / 891 : ℝ) * y ^ 6 / c1 ^ 7 := by ring
        rw [h1, div_le_iff₀ (by positivity)]
        have : (8192 / 891 : ℝ) * y ^ 6 ≤ 8192 / 891 := by linarith
        have : (8192 / 891 : ℝ) ≤ 5 * (301 / 200 : ℝ) ^ 7 := by norm_num
        linarith
      have hM3 : 0 ≤ (M : ℝ) ^ 3 := by positivity
      have h2 : (1 / 99999 : ℝ) * ((2 / c1) * ((16 / 9 : ℝ) * y ^ 6 / c1 ^ 6) * (256 / 99 : ℝ)) ≤ 1 / 10000 := by linarith
      have := mul_le_mul_of_nonneg_right h2 hM3
      linarith
    linarith

/-- Master decoupled sub-interval lemma combining `bound_S0`, `bound_T1`, `bound_T2`, `bound_T3`,
`alphaWeight_le_asymp`, and the positive Bernstein certificate `hbern`. -/
lemma subinterval_lb3_gt_alpha (M t n : ℕ) (c1 c2 : ℝ)
    (hM : 42 ≤ M) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * M - 2)
    (hc1_lo : (301 / 200 : ℝ) ≤ c1) (hc12 : c1 ≤ c2)
    (hN_lo : c1 * (M : ℝ) ^ 2 ≤ (n : ℝ) + 1)
    (hN_hi : (n : ℝ) + 1 ≤ c2 * (M : ℝ) ^ 2)
    (hbern : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (3 / 200 : ℝ) ≤
        (2 / c2) * (16 / 15 : ℝ)
        - (2 / c1) * (4 * x ^ 2 / c1 ^ 2) * (32 / 35 : ℝ)
        + (2 / c2) * (4 * x ^ 4 / c2 ^ 4) * (256 / 189 : ℝ)
        - (2 / c1) * ((16 / 9 : ℝ) * x ^ 6 / c1 ^ 6) * (256 / 99 : ℝ)
        - (2 / 3 : ℝ) * (1 - x) ^ 2 * (x + 2)) :
    alphaWeight M t < (2 / ((n : ℝ) + 1)) * lb3Sum M t n := by
  set N : ℝ := (n : ℝ) + 1
  set y : ℝ := (2 * (t : ℝ) + 1) / (4 * (M : ℝ))
  have hM42 : (42 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (42 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hN_ge : (2000 : ℝ) ≤ N := by
    have : (2000 : ℝ) ≤ (301 / 200 : ℝ) * (42 : ℝ) ^ 2 := by norm_num
    have hmul := mul_le_mul hc1_lo hM2 (by positivity) (by positivity)
    linarith
  have hNpos : 0 < N := by linarith
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one (by positivity)]
    have : 2 * t + 1 ≤ 4 * M := by omega
    exact_mod_cast this
  have hS0 := bound_S0 M N c2 hM (by linarith) hNpos hN_hi
  have hT1 := bound_T1 M t N c1 hM ht2 hc1_lo hN_lo
  have hT2 := bound_T2 M t N c2 hM ht1 ht2 (by linarith) hN_ge hN_hi
  have hT3 := bound_T3 M t N c1 hM ht1 ht2 hc1_lo hN_ge hN_lo
  have halpha := alphaWeight_le_asymp M t (by omega) ht1 ht2
  have halpha_err : (M : ℝ) ^ 2 / 6 ≤ (4 / 1000 : ℝ) * (M : ℝ) ^ 3 := by
    have : (1 / 6 : ℝ) ≤ (4 / 1000 : ℝ) * (M : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ (M : ℝ) ^ 2 by positivity)
    linarith
  have hM3_pos : 0 < (M : ℝ) ^ 3 := by positivity
  have hb_scaled := mul_le_mul_of_nonneg_right (hbern y hy0 hy1) (le_of_lt hM3_pos)
  have hlb3_expand : (2 / N) * lb3Sum M t n =
      (2 / N) * S0 M
      - (2 / N) * (((t : ℝ) * ((t : ℝ) + 1) / (N ^ 2 - 1)) * S1 M)
      + (2 / N) * ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) / (4 * (N ^ 2 - 1) * (N ^ 2 - 4)) * S2 M)
      - (2 / N) * ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
          (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9)) * S3 M) := by
    unfold lb3Sum; ring
  rw [hlb3_expand]
  have hmargin : (0 : ℝ) < (67 / 10000 : ℝ) * (M : ℝ) ^ 3 := by positivity
  linarith

/-- Exact `t = 0` strict inequality: for all `M ≥ 1` and `5 * (n + 1) < 8 * M² + 2`,
`alphaWeight M 0 < (2 / (n + 1)) * lb3Sum M 0 n`. -/
lemma lb3_gt_alpha_zero (M n : ℕ) (hM : 1 ≤ M)
    (hN_lt : 5 * ((n : ℝ) + 1) < 8 * (M : ℝ) ^ 2 + 2) :
    alphaWeight M 0 < (2 / ((n : ℝ) + 1)) * lb3Sum M 0 n := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h1 : alphaWeight M 0 = (4 * (M : ℝ) ^ 3 - (M : ℝ)) / 3 := by
    unfold alphaWeight wWeight; simp; ring
  have h2 : lb3Sum M 0 n = (16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15 := by
    unfold lb3Sum S0; simp
  rw [h1, h2]
  have ha_pos : 0 < (4 * (M : ℝ) ^ 3 - (M : ℝ)) / 3 := by nlinarith
  have hmul : (2 / ((n : ℝ) + 1)) * ((16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15) =
      ((4 * (M : ℝ) ^ 3 - (M : ℝ)) / 3) * ((8 * (M : ℝ) ^ 2 + 2) / (5 * ((n : ℝ) + 1))) := by
    field_simp; ring
  rw [hmul]
  have hgt1 : (1 : ℝ) < (8 * (M : ℝ) ^ 2 + 2) / (5 * ((n : ℝ) + 1)) := by
    rw [one_lt_div (by positivity)]
    exact hN_lt
  nlinarith

/-- **Theorem 3 (`asymptotic_window_lb3_gt_alpha`)**:
For EVERY `M ≥ 42`, EVERY `n : ℕ` with `1.505 M² ≤ n + 1 ≤ 1.580 M²`, and EVERY `t ≤ 2M - 2`,
`alphaWeight M t < (2 / (n + 1)) * lb3Sum M t n`. -/
theorem asymptotic_window_lb3_gt_alpha (M t n : ℕ) (hM : 42 ≤ M) (ht : t ≤ 2 * M - 2)
    (hN_lo : (301 / 200 : ℝ) * (M : ℝ) ^ 2 ≤ (n : ℝ) + 1)
    (hN_hi : (n : ℝ) + 1 ≤ (79 / 50 : ℝ) * (M : ℝ) ^ 2) :
    alphaWeight M t < (2 / ((n : ℝ) + 1)) * lb3Sum M t n := by
  by_cases ht0 : t = 0
  · subst ht0
    apply lb3_gt_alpha_zero M n (by omega)
    nlinarith
  · have ht1 : 1 ≤ t := by omega
    by_cases h1 : (n : ℝ) + 1 ≤ (153 / 100 : ℝ) * (M : ℝ) ^ 2
    · exact subinterval_lb3_gt_alpha M t n (301 / 200) (153 / 100) hM ht1 ht
        (by norm_num) (by norm_num) hN_lo h1 bernstein_sub1
    · by_cases h2 : (n : ℝ) + 1 ≤ (311 / 200 : ℝ) * (M : ℝ) ^ 2
      · exact subinterval_lb3_gt_alpha M t n (153 / 100) (311 / 200) hM ht1 ht
          (by norm_num) (by norm_num) (le_of_not_ge h1) h2
          (fun x hx0 hx1 => le_trans (by norm_num : (3 / 200 : ℝ) ≤ 19 / 500) (bernstein_sub2 x hx0 hx1))
      · exact subinterval_lb3_gt_alpha M t n (311 / 200) (79 / 50) hM ht1 ht
          (by norm_num) (by norm_num) (le_of_not_ge h2) hN_hi
          (fun x hx0 hx1 => le_trans (by norm_num : (3 / 200 : ℝ) ≤ 2 / 125) (bernstein_sub3 x hx0 hx1))

/-- **Theorem 4 (`asymptotic_overlap_cover`)**:
For every `M ≥ 42` and every `N : ℕ` with `2655 ≤ N` and `1000 * N ≤ 1580 * M²`,
there exists `M'` with `42 ≤ M' ≤ M` such that `1.505 (M')² ≤ N ≤ 1.580 (M')²`. -/
theorem asymptotic_overlap_cover (M N : ℕ) (hM : 42 ≤ M)
    (hN_lo : 2655 ≤ N) (hN_hi : 1000 * N ≤ 1580 * M ^ 2) :
    ∃ M' : ℕ, 42 ≤ M' ∧ M' ≤ M ∧
      (301 / 200 : ℝ) * (M' : ℝ) ^ 2 ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (79 / 50 : ℝ) * (M' : ℝ) ^ 2 := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 42
    · have hkeq : k + 1 = 42 := by omega
      rw [hkeq] at hN_hi ⊢
      refine ⟨42, le_rfl, le_rfl, ?_, ?_⟩
      · have : (2655 : ℝ) ≤ N := by exact_mod_cast hN_lo
        norm_num; linarith
      · have : (1000 : ℝ) * N ≤ 1580 * (42 : ℝ) ^ 2 := by exact_mod_cast hN_hi
        linarith
    · by_cases hle : 1000 * N ≤ 1580 * k ^ 2
      · rcases ih (by omega) hle with ⟨M', hM'1, hM'2, hlo, hhi⟩
        exact ⟨M', hM'1, by omega, hlo, hhi⟩
      · refine ⟨k + 1, by omega, le_rfl, ?_, ?_⟩
        · have hk42 : 42 ≤ k := by omega
          have hov : 1505 * (k + 1) ^ 2 ≤ 1580 * k ^ 2 := by
            have hkR : (42 : ℝ) ≤ k := by exact_mod_cast hk42
            have : (1505 : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 1580 * (k : ℝ) ^ 2 := by nlinarith
            exact_mod_cast this
          have h1 : 1505 * (k + 1) ^ 2 ≤ 1000 * N := by omega
          have h1R : (1505 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1000 * (N : ℝ) := by exact_mod_cast h1
          linarith
        · have h2R : (1000 : ℝ) * (N : ℝ) ≤ 1580 * ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN_hi
          linarith

end
end A41PICodes

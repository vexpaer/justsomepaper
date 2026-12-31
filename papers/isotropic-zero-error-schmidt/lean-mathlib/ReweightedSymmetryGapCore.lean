import Mathlib
import TwoSidedResolventWitness
import SingleBitCoherenceCore
import SingleBitCoherenceThm1

/-!
# Reweighted Local-Symmetry Exclusion at the Four-Copy Rank-Five Isotropic Endpoint

Unconditional Lean 4 + Mathlib formalization of
`papers/isotropic-zero-error-schmidt/rank-five-reweighted-symmetry-gap/paper.tex`
(aligned with `main` commit `d10fbdf3`).

Module 1 (`ReweightedSymmetryGapCore`):
- Exact reweighted profile parameters `b = 9/8`, `c = 87/20`, `p = 17/8`, `K = 1479/259`,
  `M = 57839/2072`, `Ψ_rw(P) = A₁(P) - (9/8) A₃(P) - (87/20) A₄(P)`.
- Section 1 (One active factor): `sec1_one_active_completing_square`, `sec1_one_active_bounds`.
- Section 1 (Two active factors): `sec1_two_active_singular_rounding`,
  `sec1_two_active_full_rank_bounds`.
- Section 2 (Three active factors — algebraic reduction): `sec2_three_active_master_reduction`.
- Section 3 (Arbitrary product phases): `sec3_arbitrary_phases_three_and_four_active`.

Note: Jiarong Ma's weight-independent geometric inequalities (PC-91399 #15494) are credited
explicitly as structural inputs where applicable, matching the paper's credit and scope.
The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SingleBitCoherence

noncomputable section

namespace IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

/-! ## Section 0: Reweighted Parameters and Three-Site Scalar Expressions -/

def b_rw : ℝ := 9 / 8
def c_rw : ℝ := 87 / 20
def p_rw : ℝ := 1 + b_rw
def K_rw : ℝ := 4 * c_rw * p_rw / (p_rw + c_rw)
def M_rw : ℝ := 37 - 3 * b_rw - K_rw

/-- Reweighted Pauli profile `Ψ_rw(L) = A₁(L) - (9/8) A₃(L) - (87/20) A₄(L)`. -/
def Psi_rw (L : M4) : ℝ := A_sec 1 L - b_rw * A_sec 3 L - c_rw * A_sec 4 L

/-- Three-site excess functional `g(x, y, u, v) = (2u - u² - x²)₊ + (2v - v² - y²)₊`. -/
def g_rw (x y u v : ℝ) : ℝ :=
  max 0 (2 * u - u ^ 2 - x ^ 2) + max 0 (2 * v - v ^ 2 - y ^ 2)

/-- Three-site square-root cross term `h(x, y, u, v) = (√((1-v)(x-u)) + √(y-v))²`. -/
def h_rw (x y u v : ℝ) : ℝ :=
  (Real.sqrt ((1 - v) * (x - u)) + Real.sqrt (y - v)) ^ 2

/-- Expanded Section 2 witness `D(x, y, u, v)`. -/
def D_rw (x y u v : ℝ) : ℝ :=
  1741 - 904 * x - 2296 * y - 56 * (x ^ 2 + y ^ 2) + 2032 * x * y +
    320 * (u ^ 2 + v ^ 2) - 400 * g_rw x y u v

/-- Expanded Section 2 witness `B(x, y, u, v)`. -/
def B_rw (x y u v : ℝ) : ℝ :=
  1221 - 104 * x - 1496 * y - 536 * (x ^ 2 + y ^ 2) + 1712 * x * y +
    320 * (u ^ 2 + v ^ 2 + (u + v - u * v)) - 720 * g_rw x y u v

/-- Expanded Section 2 witness `H(x, y, u, v)`. -/
def H_rw (x y u v : ℝ) : ℝ :=
  1086 - 1004 * x - 2396 * y + 4 * (x ^ 2 + y ^ 2) + 2072 * x * y +
    320 * (u ^ 2 + v ^ 2) + 680 * (u + v - u * v) - 360 * g_rw x y u v +
    720 * h_rw x y u v

/-! ## Section 1: One Active Factor -/

/-- **Section 1 (One active factor — completing the square)**:
For `d_R, d_S ≥ 0` and `x₃² ≤ d_R d_S` (Cauchy--Schwarz), the second line of Ma's identity (2)
satisfies `-(p + c)(d_R + d_S) + 2(c - p) x₃ ≤ -K d_R` and `≤ -K d_S`, with
`p = 17/8`, `K = 1479/259`, `M = 57839/2072`. -/
theorem sec1_one_active_completing_square (dR dS x3 : ℝ)
    (hdR : 0 ≤ dR) (hdS : 0 ≤ dS) (hcs : x3 ^ 2 ≤ dR * dS) :
    p_rw = 17 / 8 ∧ K_rw = 1479 / 259 ∧ M_rw = 57839 / 2072 ∧
    -(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3 ≤ -K_rw * dR ∧
    -(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3 ≤ -K_rw * dS := by
  have hp : p_rw = 17 / 8 := by unfold p_rw b_rw; norm_num
  have hK : K_rw = 1479 / 259 := by unfold K_rw c_rw p_rw b_rw; norm_num
  have hM : M_rw = 57839 / 2072 := by unfold M_rw K_rw c_rw p_rw b_rw; norm_num
  have h1 : -(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3 ≤ -K_rw * dR := by
    have hsq : 0 ≤ ((p_rw + c_rw) * Real.sqrt dS - (c_rw - p_rw) * Real.sqrt dR) ^ 2 :=
      sq_nonneg _
    have hx : x3 ≤ Real.sqrt dR * Real.sqrt dS := by
      have hsr : Real.sqrt (dR * dS) = Real.sqrt dR * Real.sqrt dS := Real.sqrt_mul hdR dS
      calc x3 ≤ |x3| := le_abs_self x3
        _ = Real.sqrt (x3 ^ 2) := (Real.sqrt_sq_eq_abs x3).symm
        _ ≤ Real.sqrt (dR * dS) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt dR * Real.sqrt dS := hsr
    have hsdR : Real.sqrt dR ^ 2 = dR := Real.sq_sqrt hdR
    have hsdS : Real.sqrt dS ^ 2 = dS := Real.sq_sqrt hdS
    have hcp : 0 ≤ c_rw - p_rw := by unfold c_rw p_rw b_rw; norm_num
    have hmul : (p_rw + c_rw) * (-(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3) ≤
        (p_rw + c_rw) * (-K_rw * dR) := by
      rw [hp, hK]; unfold c_rw
      nlinarith [hsq, hx, hsdR, hsdS]
    have hpos : (0 : ℝ) < p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
    nlinarith
  have h2 : -(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3 ≤ -K_rw * dS := by
    have hsq : 0 ≤ ((p_rw + c_rw) * Real.sqrt dR - (c_rw - p_rw) * Real.sqrt dS) ^ 2 :=
      sq_nonneg _
    have hx : x3 ≤ Real.sqrt dR * Real.sqrt dS := by
      have hsr : Real.sqrt (dR * dS) = Real.sqrt dR * Real.sqrt dS := Real.sqrt_mul hdR dS
      calc x3 ≤ |x3| := le_abs_self x3
        _ = Real.sqrt (x3 ^ 2) := (Real.sqrt_sq_eq_abs x3).symm
        _ ≤ Real.sqrt (dR * dS) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt dR * Real.sqrt dS := hsr
    have hsdR : Real.sqrt dR ^ 2 = dR := Real.sq_sqrt hdR
    have hsdS : Real.sqrt dS ^ 2 = dS := Real.sq_sqrt hdS
    have hmul : (p_rw + c_rw) * (-(p_rw + c_rw) * (dR + dS) + 2 * (c_rw - p_rw) * x3) ≤
        (p_rw + c_rw) * (-K_rw * dS) := by
      rw [hp, hK]; unfold c_rw
      nlinarith [hsq, hx, hsdR, hsdS]
    have hpos : (0 : ℝ) < p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
    nlinarith
  exact ⟨hp, hK, hM, h1, h2⟩

private lemma sqrt_one_add_le (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (1 + t) ≤ 1 + t / 2 := by
  have h1 : 0 ≤ 1 + t / 2 := by linarith
  have h2 : 1 + t ≤ (1 + t / 2) ^ 2 := by nlinarith [sq_nonneg t]
  calc Real.sqrt (1 + t) ≤ Real.sqrt ((1 + t / 2) ^ 2) := Real.sqrt_le_sqrt h2
    _ = 1 + t / 2 := Real.sqrt_sq h1

/-- **Section 1 (One active factor — all three rank splits)**:
Under the weight-independent geometric bounds for `(r, s) ∈ {(1, 4), (2, 3), (0, 5)}`,
all three cases satisfy `Ψ ≤ M_rw = 57839 / 2072`. -/
theorem sec1_one_active_bounds :
    (∀ z oS dR cross : ℝ,
      oS ≤ 16 - 8 * z ^ 2 → 1 ≤ dR →
      cross ≤ 8 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 2 * b_rw * 4 →
      9 - b_rw * (7 + 16) + p_rw * (4 + oS) + cross - K_rw * dR ≤ M_rw) ∧
    (∀ z oR oS dS cross : ℝ,
      oR ≤ 8 → oS = 12 - 8 * z ^ 2 → 1 - 2 * z ^ 2 ≤ dS →
      cross ≤ 16 * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 2 * b_rw * 6 →
      1 - b_rw * (12 + 15) + p_rw * (oR + oS) + cross - K_rw * dS ≤ M_rw) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      25 - 15 * b_rw + p_rw * (4 + 8 * t ^ 2) - (p_rw + c_rw) * (2 * t - 1) ^ 2 ≤ 36 - 4 * b_rw - c_rw ∧
      36 - 4 * b_rw - c_rw < M_rw) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z oS dR cross hoS hdR hcross
    have hsq : Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2) ≤ 1 + (b_rw ^ 2 - 1) * z ^ 2 / 2 :=
      sqrt_one_add_le ((b_rw ^ 2 - 1) * z ^ 2) (by unfold b_rw; nlinarith [sq_nonneg z])
    unfold M_rw K_rw p_rw b_rw c_rw at *
    nlinarith [sq_nonneg z]
  · intro z oR oS dS cross hoR hoS hdS hcross
    have hsq : Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2) ≤ 1 + (b_rw ^ 2 - 1) * z ^ 2 / 2 :=
      sqrt_one_add_le ((b_rw ^ 2 - 1) * z ^ 2) (by unfold b_rw; nlinarith [sq_nonneg z])
    unfold M_rw K_rw p_rw b_rw c_rw at *
    nlinarith [sq_nonneg z]
  · intro t ht0 ht1
    constructor
    · unfold p_rw b_rw c_rw
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht0]
    · unfold M_rw K_rw p_rw b_rw c_rw
      norm_num

/-! ## Section 1: Two Active Factors -/

/-- **Section 1 (Two active factors — singular-block weighted Cauchy--Schwarz)**:
With `n = 1 + 3b - c = 1/40`, `d₁ = n + 4(c - b) - 2b = 427/40`, `d₄ = 2n + 4(c - b) = 259/20`,
we have `(2c/3) max(3/d₁, 2/d₁ + 2/d₄) = 15660/15799 < 1`. Consequently, for any `x ∈ [0, 1]`
and nonnegative leading/border squared norms `L, B` with `t ≤ (2 + x) L + 2(1 - x) B` (weighted
Cauchy--Schwarz against a symmetric unitary with leading squared norm `2 + x` and off-corner
border squared norm `2(1 - x)`), we have `(2c/3) t ≤ d₁ L + d₄ B`. -/
theorem sec1_two_active_singular_rounding :
    let n := 1 + 3 * b_rw - c_rw
    let d1 := n + 4 * (c_rw - b_rw) - 2 * b_rw
    let d4 := 2 * n + 4 * (c_rw - b_rw)
    n = 1 / 40 ∧ d1 = 427 / 40 ∧ d4 = 259 / 20 ∧
    (2 * c_rw / 3) * max (3 / d1) (2 / d1 + 2 / d4) = 15660 / 15799 ∧
    (15660 : ℝ) / 15799 < 1 ∧
    ∀ (x L B t : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ L → 0 ≤ B →
      t ≤ ((2 + x) / d1 + 2 * (1 - x) / d4) * (d1 * L + d4 * B) →
      (2 * c_rw / 3) * t ≤ d1 * L + d4 * B := by
  intro n d1 d4
  have hn : n = 1 / 40 := by unfold n b_rw c_rw; norm_num
  have hd1 : d1 = 427 / 40 := by unfold d1 n b_rw c_rw; norm_num
  have hd4 : d4 = 259 / 20 := by unfold d4 n b_rw c_rw; norm_num
  have hmax : (2 * c_rw / 3) * max (3 / d1) (2 / d1 + 2 / d4) = 15660 / 15799 := by
    rw [hd1, hd4]; unfold c_rw; norm_num
  refine ⟨hn, hd1, hd4, hmax, by norm_num, ?_⟩
  intro x L B t hx0 hx1 hL hB ht
  have hcoeff : (2 * c_rw / 3) * ((2 + x) / d1 + 2 * (1 - x) / d4) ≤ 1 := by
    rw [hd1, hd4]; unfold c_rw; nlinarith
  have hrhs_nn : 0 ≤ d1 * L + d4 * B := by rw [hd1, hd4]; nlinarith
  have hc_nn : 0 ≤ 2 * c_rw / 3 := by unfold c_rw; norm_num
  calc (2 * c_rw / 3) * t
      ≤ (2 * c_rw / 3) * (((2 + x) / d1 + 2 * (1 - x) / d4) * (d1 * L + d4 * B)) :=
        mul_le_mul_of_nonneg_left ht hc_nn
    _ = ((2 * c_rw / 3) * ((2 + x) / d1 + 2 * (1 - x) / d4)) * (d1 * L + d4 * B) := by ring
    _ ≤ 1 * (d1 * L + d4 * B) := mul_le_mul_of_nonneg_right hcoeff hrhs_nn
    _ = d1 * L + d4 * B := one_mul _

/-- **Section 1 (Two active factors — full-rank cases)**:
1. Rank `(0, 5)`: `18 < M_rw`.
2. Rank `(1, 4)`, `z ≤ 6/5`: `2 + 2 z² + 4 a M₀ < M_rw` for `a ≤ √2`, `M₀ ≤ 4`.
3. Rank `(1, 4)`, `6/5 ≤ z ≤ 14/5`: `26 + 2 (z - 2)² < M_rw`.
4. Rank `(1, 4)`, `z > 14/5` (`ℓ₀ = (4 - z)/2 ∈ [0, 3/5]`): with `k = (c² - p²)/(2c) = 23051/13920`,
   the spectral width satisfies `2c + 2 √(c² - (c² - p²) h₀ / 2) ≤ 4c - k h₀` for `0 ≤ h₀ ≤ 2`,
   and substituting `h₀ ≤ 1 + r₀²`, `r₀² ≤ 1` yields
   `Ψ ≤ 36 - 4b - c + (8c - 32 - 4k) ℓ₀ + 8 ℓ₀² ≤ 160867/5800 < M_rw`. -/
theorem sec1_two_active_full_rank_bounds :
    (18 : ℝ) < M_rw ∧
    (∀ z a M0 : ℝ, 0 ≤ z → z ≤ 6 / 5 → 0 ≤ a → a ≤ Real.sqrt 2 → 0 ≤ M0 → M0 ≤ 4 →
      2 + 2 * z ^ 2 + 4 * a * M0 < M_rw) ∧
    (∀ z : ℝ, 6 / 5 ≤ z → z ≤ 14 / 5 → 26 + 2 * (z - 2) ^ 2 < M_rw) ∧
    (let k := (c_rw ^ 2 - p_rw ^ 2) / (2 * c_rw)
     k = 23051 / 13920 ∧
     (∀ h0 : ℝ, 0 ≤ h0 → h0 ≤ 2 →
       2 * c_rw + 2 * Real.sqrt (c_rw ^ 2 - (c_rw ^ 2 - p_rw ^ 2) * h0 / 2) ≤ 4 * c_rw - k * h0) ∧
     (∀ ℓ0 r0 h0 widthL : ℝ,
       0 ≤ ℓ0 → ℓ0 ≤ 3 / 5 → 0 ≤ r0 ^ 2 → r0 ^ 2 ≤ 1 →
       h0 ≤ 1 + r0 ^ 2 → widthL ≤ 4 * c_rw - k * h0 →
       32 - c_rw - 8 * b_rw + (2 - 2 * c_rw + 2 * b_rw) * r0 ^ 2 + (p_rw + c_rw) * h0 +
         (-8 * ℓ0 * (4 - ℓ0) + 2 * ℓ0 * widthL) ≤ 160867 / 5800 ∧
       (160867 : ℝ) / 5800 < M_rw)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold M_rw K_rw p_rw b_rw c_rw; norm_num
  · intro z a M0 hz0 hz1 ha0 ha1 hM0 hM1
    have hsq2 : Real.sqrt 2 < 141422 / 100000 := by
      have h : (2 : ℝ) < (141422 / 100000 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 < Real.sqrt ((141422 / 100000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) h
        _ = 141422 / 100000 := Real.sqrt_sq (by norm_num)
    have h1 : a * M0 ≤ Real.sqrt 2 * 4 :=
      mul_le_mul ha1 hM1 hM0 (Real.sqrt_nonneg 2)
    unfold M_rw K_rw p_rw b_rw c_rw
    nlinarith
  · intro z hz1 hz2
    unfold M_rw K_rw p_rw b_rw c_rw
    nlinarith
  · intro k
    have hk : k = 23051 / 13920 := by unfold k c_rw p_rw b_rw; norm_num
    refine ⟨hk, ?_, ?_⟩
    · intro h0 hh0 hh2
      have hrhs : 0 ≤ c_rw - k * h0 / 2 := by rw [hk]; unfold c_rw; nlinarith
      have hsq : c_rw ^ 2 - (c_rw ^ 2 - p_rw ^ 2) * h0 / 2 ≤ (c_rw - k * h0 / 2) ^ 2 := by
        rw [hk]; unfold c_rw p_rw b_rw; nlinarith [sq_nonneg h0]
      have hrt : Real.sqrt (c_rw ^ 2 - (c_rw ^ 2 - p_rw ^ 2) * h0 / 2) ≤ c_rw - k * h0 / 2 := by
        calc Real.sqrt (c_rw ^ 2 - (c_rw ^ 2 - p_rw ^ 2) * h0 / 2)
            ≤ Real.sqrt ((c_rw - k * h0 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = c_rw - k * h0 / 2 := Real.sqrt_sq hrhs
      linarith
    · intro ℓ0 r0 h0 widthL hℓ0 hℓ1 hr0 hr1 hh0 hwL
      have hc1 : 0 ≤ p_rw + c_rw - 2 * k * ℓ0 := by rw [hk]; unfold p_rw b_rw c_rw; nlinarith
      have hc2 : 0 ≤ (2 - 2 * c_rw + 2 * b_rw) + (p_rw + c_rw - 2 * k * ℓ0) := by
        rw [hk]; unfold p_rw b_rw c_rw; nlinarith
      have hstep1 : 32 - c_rw - 8 * b_rw + (2 - 2 * c_rw + 2 * b_rw) * r0 ^ 2 +
          (p_rw + c_rw) * h0 + (-8 * ℓ0 * (4 - ℓ0) + 2 * ℓ0 * widthL) ≤
          36 - 4 * b_rw - c_rw + (8 * c_rw - 32 - 4 * k) * ℓ0 + 8 * ℓ0 ^ 2 := by
        have hw : 2 * ℓ0 * widthL ≤ 2 * ℓ0 * (4 * c_rw - k * h0) :=
          mul_le_mul_of_nonneg_left hwL (by linarith)
        have hh : (p_rw + c_rw - 2 * k * ℓ0) * h0 ≤ (p_rw + c_rw - 2 * k * ℓ0) * (1 + r0 ^ 2) :=
          mul_le_mul_of_nonneg_left hh0 hc1
        have hr : ((2 - 2 * c_rw + 2 * b_rw) + (p_rw + c_rw - 2 * k * ℓ0)) * r0 ^ 2 ≤
            ((2 - 2 * c_rw + 2 * b_rw) + (p_rw + c_rw - 2 * k * ℓ0)) * 1 :=
          mul_le_mul_of_nonneg_left hr1 hc2
        unfold p_rw at *
        linarith
      have hstep2 : 36 - 4 * b_rw - c_rw + (8 * c_rw - 32 - 4 * k) * ℓ0 + 8 * ℓ0 ^ 2 ≤
          160867 / 5800 := by
        rw [hk]; unfold b_rw c_rw
        nlinarith [mul_nonneg hℓ0 (sub_nonneg.mpr hℓ1)]
      constructor
      · linarith
      · unfold M_rw K_rw p_rw b_rw c_rw; norm_num

/-! ## Section 2: Three Active Factors — Algebraic Reduction -/

/-- **Section 2 (Three active factors — master inequalities (1)–(2) and reduction to `D, B, H`)**:
1. Rank imbalance `|r₁ - r₂| ≥ 3`: `36 - 9b < M_rw`.
2. For ranks `(3, 2)`, master inequality (1) combined with `C + d ≥ 0` and
   `d ≥ z² / 8 - (R - V) / 2` yields both inequalities in (2).
3. Inserting the weight-independent geometric inequalities on `0 ≤ u ≤ x ≤ 1`, `0 ≤ v ≤ y ≤ 1`
   into (1)–(2) yields `40 Ψ ≤ min(D_rw, min(B_rw, H_rw))`. -/
theorem sec2_three_active_master_reduction :
    36 - 9 * b_rw < M_rw ∧
    (279 : ℝ) / 10 < M_rw ∧
    (∀ (Ψ z w R Q V C d : ℝ),
      Ψ ≤ 39 - b_rw + (1 + b_rw) * z ^ 2 - c_rw * w ^ 2 - 4 * (1 + b_rw) * R - 4 * Q -
        4 * b_rw * V - 8 * C - 8 * b_rw * d →
      0 ≤ C + d →
      z ^ 2 / 8 - (R - V) / 2 ≤ d →
      Ψ ≤ 39 - b_rw + 2 * z ^ 2 - c_rw * w ^ 2 - 8 * R - 4 * Q - (8 * b_rw - 4) * V ∧
      Ψ ≤ 39 - b_rw + z ^ 2 - c_rw * w ^ 2 - 4 * (R + Q) - 8 * b_rw * V - 8 * C) ∧
    (∀ (Ψ z w R Q V C d x y u v : ℝ),
      Ψ ≤ 39 - b_rw + (1 + b_rw) * z ^ 2 - c_rw * w ^ 2 - 4 * (1 + b_rw) * R - 4 * Q -
        4 * b_rw * V - 8 * C - 8 * b_rw * d →
      0 ≤ C + d →
      z ^ 2 / 8 - (R - V) / 2 ≤ d →
      z = 5 - 2 * x - 2 * y →
      (1 - 2 * x + 2 * y) ^ 2 ≤ w ^ 2 →
      5 - 2 * x ^ 2 - 2 * y ^ 2 ≤ R →
      5 - 2 * u ^ 2 - 2 * v ^ 2 ≤ R + Q →
      2 * g_rw x y u v ≤ V →
      (1 - u) * (1 - v) ≤ C →
      (1 - u) * (1 - v) - 2 * h_rw x y u v ≤ d →
      40 * Ψ ≤ min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v))) := by
  have h1 : 36 - 9 * b_rw < M_rw := by unfold M_rw K_rw p_rw b_rw c_rw; norm_num
  have h2 : (279 : ℝ) / 10 < M_rw := by unfold M_rw K_rw p_rw b_rw c_rw; norm_num
  have h3 : ∀ (Ψ z w R Q V C d : ℝ),
      Ψ ≤ 39 - b_rw + (1 + b_rw) * z ^ 2 - c_rw * w ^ 2 - 4 * (1 + b_rw) * R - 4 * Q -
        4 * b_rw * V - 8 * C - 8 * b_rw * d →
      0 ≤ C + d →
      z ^ 2 / 8 - (R - V) / 2 ≤ d →
      Ψ ≤ 39 - b_rw + 2 * z ^ 2 - c_rw * w ^ 2 - 8 * R - 4 * Q - (8 * b_rw - 4) * V ∧
      Ψ ≤ 39 - b_rw + z ^ 2 - c_rw * w ^ 2 - 4 * (R + Q) - 8 * b_rw * V - 8 * C := by
    intro Ψ z w R Q V C d hΨ hCd hd
    unfold b_rw c_rw at *
    constructor <;> linarith
  refine ⟨h1, h2, h3, ?_⟩
  intro Ψ z w R Q V C d x y u v hΨ hCd hd hz hw hR hRQ hV hC hd_geom
  have ⟨h2a, h2b⟩ := h3 Ψ z w R Q V C d hΨ hCd hd
  refine le_min ?_ (le_min ?_ ?_)
  · unfold D_rw; subst hz; unfold b_rw c_rw at *; linarith
  · unfold B_rw; subst hz; unfold b_rw c_rw at *; linarith
  · unfold H_rw; subst hz; unfold b_rw c_rw at *; linarith

/-! ## Section 3: Arbitrary Product Phases -/

/-- **Section 3 (Arbitrary product phases — three and four active sites)**:
1. Three active sites: complementary-pair rounding cost `16b - 16 + (4 - 12b + 4c) o < 32b`
   for all `o ∈ [0, 1]`.
2. Four active sites (scalar variance elimination): from `A₁ + 8 E₂ ≤ 36`, `A₄ ≥ 1 - 4 E₃`,
   and the diagonal-rounded variance bound
   `Ψ ≤ 36 - 4b - c + 8(b - 1) E₂ + (4b + 4c - 12 - 32b) E₃`, adding `(b - 1)` times
   `Ψ ≤ A₁ - c + 4c E₃` gives `Ψ ≤ 32 - c < M_rw`.
3. Matrix-level four-active-site corollary using `SingleBitCoherence.thm1_single_bit_coherence_bound`:
   for any rank-five orthogonal projection `P` with `E₁(P) = 0`, `A₁(P) + 8 E₂(P) ≤ 36` and
   `A₄(P) ≥ 1 - 4 E₃(P)` hold unconditionally. -/
theorem sec3_arbitrary_phases_three_and_four_active :
    (∀ o : ℝ, 0 ≤ o → o ≤ 1 →
      16 * b_rw - 16 + (4 - 12 * b_rw + 4 * c_rw) * o < 32 * b_rw) ∧
    (∀ (Ψ A1 A3 A4 E2 E3 : ℝ),
      0 ≤ A3 → 0 ≤ E3 →
      Ψ = A1 - b_rw * A3 - c_rw * A4 →
      A1 + 8 * E2 ≤ 36 →
      1 - 4 * E3 ≤ A4 →
      Ψ ≤ 36 - 4 * b_rw - c_rw + 8 * (b_rw - 1) * E2 + (4 * b_rw + 4 * c_rw - 12 - 32 * b_rw) * E3 →
      Ψ ≤ 32 - c_rw ∧ 32 - c_rw < M_rw) ∧
    (∀ (P : M4), Pᴴ = P → P * P = P → P.trace = 5 →
      E_dist 1 P = 0 →
      A_sec 1 P + 8 * E_dist 2 P ≤ 36 ∧ 1 - 4 * E_dist 3 P ≤ A_sec 4 P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho0 ho1; unfold b_rw c_rw; nlinarith
  · intro Ψ A1 A3 A4 E2 E3 hA3 hE3 hΨ hA1E2 hA4 hdiag
    have hPsi_ub : Ψ ≤ A1 - c_rw + 4 * c_rw * E3 := by
      unfold b_rw c_rw at *; linarith
    have hstep : Ψ ≤ 36 - 4 * b_rw - c_rw + 36 * (b_rw - 1) - (b_rw - 1) * A1 +
        (4 * c_rw - 28 * b_rw - 12) * E3 := by
      unfold b_rw c_rw at *; linarith
    have hcomb : b_rw * Ψ ≤ b_rw * (32 - c_rw) := by
      unfold b_rw c_rw at *; nlinarith
    constructor
    · unfold b_rw at hcomb; linarith
    · unfold M_rw K_rw p_rw b_rw c_rw; norm_num
  · intro P hPH hP2 hP5 hE1
    have h := thm1_single_bit_coherence_bound P hPH hP2 hP5
    rw [hE1] at h
    constructor <;> linarith [h.1, h.2.1]

end IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

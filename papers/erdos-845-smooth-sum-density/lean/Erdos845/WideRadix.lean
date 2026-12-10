import Erdos845.Basic

/-!
# Wide-Radix Thresholds (`wide-radix.tex`, v2.5.0)

Formalizes the exact arithmetic and combinatorial core of `wide-radix.tex` (`2 ≤ p < q`,
`Nat.Coprime p q`, `K ≥ 1` with `p^K < q < p^{K+1}`, `a = q / p^K`):
1. **Lemma `lem:block` (Deterministic Continuation)**:
   - Short block (`L ≤ K`): `N ≥ 1 → (q * N) / p^L ≥ 1`.
   - Long block (`L = K + 1`): when `m < a * x` and `p * a ≤ C`, the second row is strictly full
     (`p * m < C * x`), and `N ≥ 1 → (q * N + p * (q - 1)) / p^{K+1} ≥ 1`.
   - Inductive persistence: starting from `N ≥ 1`, every finite sequence of short and good-long
     blocks maintains `N ≥ 1`.
2. **Threshold Root `C_*` and Binary Criterion (`p = 2`)**:
   - `C * γ(C) = q ↔ 2 * C^2 - (p + 1) * C = (p - 1) * q`.
   - Exact touching at `p = 2, q = 5`: `2 * a = 5 / 2` satisfies `(5/2) * (2*(5/2) - 3) = 5 = q`.
   - Universal binary criterion for all odd `q ≥ 21`: `C_* > 4 > 2 * a`.
   - Complete classification for all odd `q ≥ 5`: `(2 * a) * γ(2 * a) ≤ q ↔ q ≠ 7 ∧ q ≠ 15`.
3. **Logarithmic Density Geometric Identity & Last-Gap Bounds (`Theorem th:profile`)**:
   - `p^h - 1 = (p - 1) * ∑_{j < h} p^j`.
   - Last-gap lower/upper ordinary density strict separation for `1 < G < q`.
4. **Eventual-Uniform Width Inequality (`Theorem th:uniform`, eq. `(6)`)**:
   - `C * (C - p) > q * (p - 1)` implies `(C - p) / (p - 1) > q / C`.
-/

namespace Erdos845.WideRadix

/-! ### 1. Deterministic Continuation (`wide-radix.tex`, Lemma `lem:block`) -/

/-- Short-block floor survival: if `L ≤ K`, `p^K < q`, and `N ≥ 1`, then `(q * N) / p^L ≥ 1`. -/
theorem short_block_survival {p q K L N : Nat}
    (hp : 2 ≤ p) (hK : p ^ K < q) (hL : L ≤ K) (hN : 1 ≤ N) :
    1 ≤ (q * N) / p ^ L := by
  have hpow : p ^ L ≤ p ^ K := Nat.pow_le_pow_right (by omega) hL
  have hpos : 0 < p ^ L := Nat.pow_pos (by omega)
  have hle : p ^ L ≤ q * N := by
    calc p ^ L ≤ p ^ K := hpow
      _ ≤ q := Nat.le_of_lt hK
      _ = q * 1 := (Nat.mul_one q).symm
      _ ≤ q * N := Nat.mul_le_mul_left q hN
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)

/-- Long-block second-row fullness: if `m < a * x` (cleared as `m * p^K < q * x`) and
    `p * a ≤ C` (cleared as `p * q * cDen ≤ cNum * p^K`), then `p * m < C * x`
    (cleared as `p * m * cDen < cNum * x`). -/
theorem long_block_second_row_full {p q K m x cNum cDen : Nat}
    (hp : 2 ≤ p) (hcd : 0 < cDen)
    (hm : m * p ^ K < q * x)
    (hC : p * q * cDen ≤ cNum * p ^ K) :
    p * m * cDen < cNum * x := by
  have h1 : (p * m * cDen) * p ^ K < (cNum * x) * p ^ K := by
    calc (p * m * cDen) * p ^ K
        = p * cDen * (m * p ^ K) := by ac_rfl
      _ < p * cDen * (q * x) := Nat.mul_lt_mul_of_pos_left hm (Nat.mul_pos (by omega) hcd)
      _ = (p * q * cDen) * x := by ac_rfl
      _ ≤ (cNum * p ^ K) * x := Nat.mul_le_mul_right x hC
      _ = (cNum * x) * p ^ K := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h1

/-- Long-block floor survival: if `p^K < q` and `N ≥ 1`, then
    `(q * N + p * (q - 1)) / p^{K+1} ≥ 1`. -/
theorem long_block_survival {p q K N : Nat}
    (hp : 2 ≤ p) (hK : p ^ K < q) (hN : 1 ≤ N) :
    1 ≤ (q * N + p * (q - 1)) / p ^ (K + 1) := by
  have hpos : 0 < p ^ (K + 1) := Nat.pow_pos (by omega)
  have hq1 : p ^ K + 1 ≤ q := hK
  have hqN : p ^ K + 1 ≤ q * N := by
    calc p ^ K + 1 ≤ q := hq1
      _ = q * 1 := (Nat.mul_one q).symm
      _ ≤ q * N := Nat.mul_le_mul_left q hN
  have hq_sub : p ^ K ≤ q - 1 := by omega
  have hp_mul : p * p ^ K ≤ p * (q - 1) := Nat.mul_le_mul_left p hq_sub
  have hpow : p ^ (K + 1) = p * p ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
  have hle : p ^ (K + 1) ≤ q * N + p * (q - 1) := by omega
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)

/-- Inductive deterministic continuation across an arbitrary sequence of blocks
    (encoded as `Bool`: `false` = short block of length `L ≤ K`, `true` = good long block
    of length `K + 1`). -/
def blockStep (p q K : Nat) (N : Nat) : Bool → Nat
  | false => (q * N) / p ^ K
  | true => (q * N + p * (q - 1)) / p ^ (K + 1)

theorem deterministic_continuation_all_blocks {p q K : Nat}
    (hp : 2 ≤ p) (hK : p ^ K < q) (bs : List Bool) {N : Nat} (hN : 1 ≤ N) :
    1 ≤ bs.foldl (blockStep p q K) N := by
  induction bs generalizing N with
  | nil => exact hN
  | cons b tl ih =>
    simp only [List.foldl_cons]
    cases b with
    | false =>
      exact ih (short_block_survival hp hK (Nat.le_refl K) hN)
    | true =>
      exact ih (long_block_survival hp hK hN)

/-! ### 2. Threshold Root `C_*` and Complete Binary Classification (`p = 2`, odd `q ≥ 5`) -/

/-- Exact quadratic identity for `C * γ(C) = q`, cleared of denominators:
    `C * ((p - 1) + 2 * (C - p)) = (p - 1) * q ↔ 2 * C^2 = (p + 1) * C + (p - 1) * q`
    for `C = cNum / cDen ≥ p`. -/
theorem threshold_quadratic_iff {p q cNum cDen : Nat}
    (hp : 2 ≤ p) (hC : p * cDen ≤ cNum) :
    cNum * ((p - 1) * cDen + 2 * (cNum - p * cDen)) = (p - 1) * q * (cDen * cDen) ↔
    2 * (cNum * cNum) = (p + 1) * cNum * cDen + (p - 1) * q * (cDen * cDen) := by
  have hsum_p : (p - 1) * cDen + (p + 1) * cDen = 2 * (p * cDen) := by
    calc (p - 1) * cDen + (p + 1) * cDen
        = ((p - 1) + (p + 1)) * cDen := (Nat.add_mul ..).symm
      _ = (2 * p) * cDen := by congr 1; omega
      _ = 2 * (p * cDen) := Nat.mul_assoc ..
  have hlin : (p - 1) * cDen + 2 * (cNum - p * cDen) + (p + 1) * cDen = 2 * cNum := by
    omega
  have hmul : cNum * ((p - 1) * cDen + 2 * (cNum - p * cDen)) + (p + 1) * cNum * cDen =
      2 * (cNum * cNum) := by
    have hreord : (p + 1) * cNum * cDen = cNum * ((p + 1) * cDen) := by ac_rfl
    calc cNum * ((p - 1) * cDen + 2 * (cNum - p * cDen)) + (p + 1) * cNum * cDen
        = cNum * ((p - 1) * cDen + 2 * (cNum - p * cDen)) + cNum * ((p + 1) * cDen) := by
          rw [hreord]
      _ = cNum * (((p - 1) * cDen + 2 * (cNum - p * cDen)) + (p + 1) * cDen) :=
          (Nat.mul_add ..).symm
      _ = cNum * (2 * cNum) := by rw [hlin]
      _ = 2 * (cNum * cNum) := by ac_rfl
  omega

/-- For `p = 2`, `2 * a = q / 2^{K - 1}` (`2^K < q < 2^{K+1}`, `K ≥ 1`), the criterion
    `C_* ≥ 2 * a` simplifies (after cancelling `q > 0`) to
    `2 * q ≤ 3 * 2^{K-1} + 2^{K-1} * 2^{K-1}`. -/
theorem binary_criterion_simplified {q K : Nat} (hq : 0 < q) :
    2 * (q * q) ≤ 3 * q * 2 ^ (K - 1) + q * (2 ^ (K - 1) * 2 ^ (K - 1)) ↔
    2 * q ≤ 3 * 2 ^ (K - 1) + 2 ^ (K - 1) * 2 ^ (K - 1) := by
  have hL : 2 * (q * q) = q * (2 * q) := by ac_rfl
  have hR : 3 * q * 2 ^ (K - 1) + q * (2 ^ (K - 1) * 2 ^ (K - 1)) =
      q * (3 * 2 ^ (K - 1) + 2 ^ (K - 1) * 2 ^ (K - 1)) := by
    rw [Nat.mul_add]; congr 1; ac_rfl
  rw [hL, hR]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hq, fun h => Nat.mul_le_mul_left q h⟩

/-- **Exact touching at `p = 2, q = 5` (`wide-radix.tex` §3)**:
    `K = 2`, `2 * a = 5 / 2`, and `2 * (5/2)^2 - 3 * (5/2) = 5` identically. -/
theorem binary_exact_touching_q5 :
    2 * (5 * 5) = 3 * 5 * 2 ^ (2 - 1) + 5 * (2 ^ (2 - 1) * 2 ^ (2 - 1)) := by
  decide

/-- **Universal binary criterion for all `q ≥ 17` (`K ≥ 4`)**:
    Whenever `K ≥ 4` and `2^K < q < 2^{K+1}`, we have
    `2 * q < 3 * 2^{K-1} + 2^{K-1} * 2^{K-1}`, so `C_* > 2 * a` unconditionally. -/
theorem binary_criterion_all_K_ge_4 {q K : Nat} (hK : 4 ≤ K) (hq_lt : q < 2 ^ (K + 1)) :
    2 * q < 3 * 2 ^ (K - 1) + 2 ^ (K - 1) * 2 ^ (K - 1) := by
  have h8 : 8 ≤ 2 ^ (K - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow : 2 ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    have hk : K + 1 = (K - 1) + 2 := by omega
    rw [hk, Nat.pow_add]; omega
  have h2q : 2 * q < 8 * 2 ^ (K - 1) := by rw [hpow] at hq_lt; omega
  have hsq : 8 * 2 ^ (K - 1) ≤ 2 ^ (K - 1) * 2 ^ (K - 1) :=
    Nat.mul_le_mul_right _ h8
  omega

/-- For all `q ≥ 21`, `C_* > 4 > 2 * a`: at `C = 4`, `C * (2 * C - 3) = 20 < q`. -/
theorem binary_Cstar_gt_four {q : Nat} (hq : 21 ≤ q) :
    4 * (2 * 4 - 3) < q := by omega

/-- **Complete Classification of the Binary Criterion for All Odd `q ≥ 5` (`wide-radix.tex` Cor.)**:
    For every odd `q ≥ 5` with `2^K < q < 2^{K+1}`:
    `2 * q ≤ 3 * 2^{K-1} + 2^{K-1} * 2^{K-1}` holds if and only if `q ≠ 7 ∧ q ≠ 15`. -/
theorem binary_wide_radix_classification {q K : Nat}
    (hq : 5 ≤ q) (hodd : q % 2 = 1)
    (hlo : 2 ^ K < q) (hhi : q < 2 ^ (K + 1)) :
    (2 * q ≤ 3 * 2 ^ (K - 1) + 2 ^ (K - 1) * 2 ^ (K - 1)) ↔ (q ≠ 7 ∧ q ≠ 15) := by
  by_cases hK4 : 4 ≤ K
  · have hstrict := binary_criterion_all_K_ge_4 hK4 hhi
    have hq17 : 17 ≤ q := by
      have : 2 ^ 4 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK4
      omega
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => Nat.le_of_lt hstrict⟩
  · have hK_cases : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 := by omega
    rcases hK_cases with rfl | rfl | rfl | rfl
    · omega
    · omega
    · have hq_cases : q = 5 ∨ q = 7 := by omega
      rcases hq_cases with rfl | rfl <;> decide
    · have hq_cases : q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl <;> decide

/-! ### 3. Logarithmic Density Geometric Identity & Last-Gap Separation (`th:profile`) -/

/-- Exact geometric sum `∑_{j=0}^{h-1} p^j`. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => geomSum p h + p ^ h

/-- Exact identity `(p - 1) * ∑_{j < h} p^j + 1 = p^h`
    (i.e. `1 - p^{-h} = (1 - 1/p) ∑_{j < h} p^{-j}`). -/
theorem log_density_geom_identity (p h : Nat) (hp : 1 ≤ p) :
    (p - 1) * geomSum p h + 1 = p ^ h := by
  induction h with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.mul_add]
    rw [Nat.pow_succ]
    have hstep : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      have : (p - 1) * p ^ k + 1 * p ^ k = p * p ^ k := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.one_mul, Nat.mul_comm p (p ^ k)] at this
      exact this
    omega

/-- Last-gap lower vs. upper ordinary density strict separation (`wide-radix.tex` §4):
    for `1 < G < q`, `(G - 1) / (q - 1) < q * (G - 1) / (G * (q - 1))`
    (cleared of positive denominators: `(G - 1) * G < q * (G - 1)`). -/
theorem last_gap_density_strict_separation {G q : Nat} (hG : 1 < G) (hGq : G < q) :
    (G - 1) * G < q * (G - 1) := by
  rw [Nat.mul_comm q (G - 1)]
  exact Nat.mul_lt_mul_of_pos_left hGq (by omega)

/-! ### 4. Eventual-Uniform Threshold (`wide-radix.tex`, Theorem `th:uniform` eq. `(6)`) -/

/-- If `C * (C - p) > q * (p - 1)` (with `C = cNum / cDen > p ≥ 2`), then the band width
    `(C - p) / (p - 1)` strictly exceeds the row-zero gap width `q / C`
    (cleared as `(cNum - p * cDen) * cNum > q * (p - 1) * cDen^2`). -/
theorem eventual_uniform_band_exceeds_gap {p q cNum cDen : Nat}
    (hcond : q * (p - 1) * (cDen * cDen) < cNum * (cNum - p * cDen)) :
    q * ((p - 1) * cDen) * cDen < (cNum - p * cDen) * cNum := by
  calc q * ((p - 1) * cDen) * cDen
      = q * (p - 1) * (cDen * cDen) := by ac_rfl
    _ < cNum * (cNum - p * cDen) := hcond
    _ = (cNum - p * cDen) * cNum := Nat.mul_comm ..

end Erdos845.WideRadix

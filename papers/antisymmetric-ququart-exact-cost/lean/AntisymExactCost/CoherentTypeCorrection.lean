import AntisymExactCost.RatBasic
import AntisymExactCost.MinimumCostLocus

/-!
# Coherent Type Correction for the Entanglement Cost of Werner and Isotropic States (v1.6.0)

This module formalizes the core algebraic, variational, count-law, unimodal total-variation,
Werner endpoint slope, tangent nonadditivity, and isotropic log-Sobolev theorems of
*Coherent type correction for the entanglement cost of Werner and isotropic states*
(`papers/antisymmetric-ququart-exact-cost/coherent-type-correction/coherent-type-correction.tex`,
v1.6.0):

1. **Pure-block variational principle & convex-hull closure (Theorem 1 / §2)**:
   - Tile-and-correct convex combination rate `(1 - δ) y + δ C_max` and error excess `δ (C_max - y)`.
   - Subadditive unnormalized entropy `F(n₁ + n₂) ≤ F(n₁) + F(n₂)` implies `F(k n) ≤ k F(n)`
     and Fekete-type rate monotonicity `F(k n) / (k n) ≤ F(n) / n`.
   - Convex-hull preservation of affine lower bounds `y_i ≥ a x_i + b`.
   - Orthogonal twirl probability conservation.
2. **Count-law algebra, unimodal total-variation identity & shift telescoping (Lemma 1 / §3)**:
   - Zero-sum shift conservation `∑ (B + (Y - Ŷ)) = ∑ B`.
   - Exact unimodal one-step total-variation identity: for any nonnegative unimodal sequence
     `b(0), ..., b(n)` with mode `m ≤ n` and `b(n + 1) = 0`,
     `(1/2) (b(0) + ∑_{k=0}^{n} |b(k+1) - b(k)|) = b(m)`.
   - Exact shift telescoping on `ℤ³`: `d(0, (3, -2, -1)) ≤ 2 d(0, (1, -1, 0)) + d(0, (1, 0, -1))`.
   - Correlated 4-site seed moments (`E[Y] = 2 r`, `Var(Y) = 4 r = 2 E[Y]`).
   - Type-corrected abort mixture total-variation bound.
3. **Unrestricted Werner endpoint slope & tangent nonadditivity criterion (Corollary 1 / §4)**:
   - Chord upper bound `f(ε) ≤ 1 - ε (1 - y) / x` for `0 < ε ≤ x`.
   - Two-sided endpoint slope sandwich `(1 - y) / x ≤ (1 - f(ε)) / ε ≤ Γ`.
   - Tangent nonadditivity criterion: `y < g(ε₀) + g'(ε₀) (x - ε₀)` strictly lowers the chord at `ε₀`.
4. **Isotropic slope & exact qudit log-Sobolev tensorization (Section 5 & Corollary 2)**:
   - Polar-block AM–GM contraction `‖E_i(C)‖₂² ≤ ‖E_i(|C*|)‖₂ ‖E_i(|C|)‖₂` implies
     `Q(C) ≥ (Q(|C|) + Q(|C*|)) / 2`.
   - Exact one-site isotropic seed (`d ≥ 2`): weights `(d - 1)/d` (mult. 1) and `1/(d(d - 1))`
     (mult. `d - 1`) sum to `1`, achieve exact Bell fidelity `F = 4(d - 1)/d²` with
     `1 - F = (d - 2)²/d²`.
   - Strict slope gap `α_inf < α₁ → 1 / (ln 2 · α_inf) > 1 / (ln 2 · α₁)`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingCoherentTypeCorrection {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section CoherentTypeCorrectionCore

variable {K : Type} [OrderedField K]

/-! ### 0. Local Ordered-Field Helpers (`absVal`, `ofNat` small numerals & `natSum`) -/

private theorem ofNat_two_eq : ofNat K 2 = (1 : K) + (1 : K) := by
  have : ofNat K (1 + 1) = ofNat K 1 + ofNat K 1 := ofNat_add 1 1
  rw [ofNat_one] at this; exact this

private theorem ofNat_four_eq : ofNat K 4 = (1 : K) + (1 : K) + (1 : K) + (1 : K) := by
  have : ofNat K (2 + 2) = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
  rw [ofNat_two_eq] at this; grind

/-- Absolute value in an arbitrary `OrderedField K`. -/
noncomputable def absVal (x : K) : K :=
  @ite K ((0 : K) ≤ x) (Classical.propDecidable _) x (-x)

theorem absVal_of_nonneg {x : K} (hx : (0 : K) ≤ x) : absVal x = x := by
  unfold absVal; exact if_pos hx

theorem absVal_of_nonpos {x : K} (hx : x ≤ (0 : K)) : absVal x = -x := by
  unfold absVal
  by_cases h0 : (0 : K) ≤ x
  · have hxeq : x = (0 : K) := le_antisymm hx h0
    rw [if_pos h0, hxeq]; grind
  · exact if_neg h0

theorem absVal_nonneg (x : K) : (0 : K) ≤ absVal x := by
  unfold absVal
  by_cases h0 : (0 : K) ≤ x
  · rw [if_pos h0]; exact h0
  · rw [if_neg h0]
    cases le_total (0 : K) x with
    | inl h => exact absurd h h0
    | inr h =>
      have := add_le_add_right (-x) h
      have h1 : x + -x = (0 : K) := by grind
      have h2 : (0 : K) + -x = -x := by grind
      rw [h1, h2] at this; exact this

/-- Recursive finite sum over `0, 1, ..., m - 1` for natural-number indexed sequences. -/
def natSum (f : Nat → K) : Nat → K
  | 0 => (0 : K)
  | m + 1 => natSum f m + f m

theorem natSum_add_split (f : Nat → K) (a b : Nat) :
    natSum f (a + b) = natSum f a + natSum (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [natSum]; grind
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [natSum, ih]
    grind

theorem natSum_telescope_pos (b : Nat → K) (a m : Nat) :
    natSum (fun k => b (a + k + 1) - b (a + k)) m = b (a + m) - b a := by
  induction m with
  | zero => simp [natSum]; grind
  | succ k ih =>
    simp only [natSum, ih]
    have h1 : a + (k + 1) = a + k + 1 := by omega
    rw [h1]; grind

theorem natSum_telescope_neg (b : Nat → K) (a m : Nat) :
    natSum (fun k => b (a + k) - b (a + k + 1)) m = b a - b (a + m) := by
  induction m with
  | zero => simp [natSum]; grind
  | succ k ih =>
    simp only [natSum, ih]
    have h1 : a + (k + 1) = a + k + 1 := by omega
    rw [h1]; grind

theorem natSum_congr {f g : Nat → K} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    natSum f m = natSum g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-! ### 1. Pure-Block Variational Principle & Convex-Hull Closure (Theorem 1 / §2) -/

/-- Tile-and-correct convex combination rate (Theorem 1, §2):
Mixing a pure seed of rate `y` with a fallback protocol of cost `C_max` at abort fraction
`δ ∈ [0, 1]` yields rate `(1 - δ) y + δ C_max`, satisfying:
1. `(1 - δ) y + δ C_max - y = δ (C_max - y)`,
2. `y ≤ (1 - δ) y + δ C_max ≤ C_max` whenever `y ≤ C_max`. -/
theorem tile_and_correct_rate_bound {y Cmax δ : K}
    (hδ0 : (0 : K) ≤ δ) (hδ1 : δ ≤ (1 : K)) (hyC : y ≤ Cmax) :
    ((1 : K) - δ) * y + δ * Cmax - y = δ * (Cmax - y) ∧
    y ≤ ((1 : K) - δ) * y + δ * Cmax ∧
    ((1 : K) - δ) * y + δ * Cmax ≤ Cmax := by
  have hdiff : ((1 : K) - δ) * y + δ * Cmax - y = δ * (Cmax - y) := by grind
  have hCy_nn : (0 : K) ≤ Cmax - y := by
    have := of_sub_le_sub_right y hyC
    have h0 : y - y = (0 : K) := by grind
    rw [h0] at this; exact this
  have h1mδ_nn : (0 : K) ≤ (1 : K) - δ := by
    have := of_sub_le_sub_right δ hδ1
    have h0 : δ - δ = (0 : K) := by grind
    rw [h0] at this; exact this
  have hlow : y ≤ ((1 : K) - δ) * y + δ * Cmax := by
    have hmul := of_mul_nonneg hδ0 hCy_nn
    have := add_le_add_left y hmul
    have hl : y + (0 : K) = y := by grind
    have hr : y + δ * (Cmax - y) = ((1 : K) - δ) * y + δ * Cmax := by grind
    rw [hl, hr] at this; exact this
  have hhigh : ((1 : K) - δ) * y + δ * Cmax ≤ Cmax := by
    have hmul := of_mul_nonneg h1mδ_nn hCy_nn
    have := add_le_add_left (((1 : K) - δ) * y + δ * Cmax) hmul
    have hl : ((1 : K) - δ) * y + δ * Cmax + (0 : K) = ((1 : K) - δ) * y + δ * Cmax := by grind
    have hr : ((1 : K) - δ) * y + δ * Cmax + ((1 : K) - δ) * (Cmax - y) = Cmax := by grind
    rw [hl, hr] at this; exact this
  exact ⟨hdiff, hlow, hhigh⟩

/-- Subadditive unnormalized minimum entropy (Theorem 1, §2):
If `F : Nat → K` satisfies `F(n₁ + n₂) ≤ F(n₁) + F(n₂)` (by tensoring pure seeds),
then `F(k * n) ≤ k * F(n)` for all `k ≥ 1`, and hence the normalized rate satisfies
`F(k * n) / (k * n) ≤ F(n) / n` for all `k, n ≥ 1`. -/
theorem subadditive_unnormalized_entropy (F : Nat → K)
    (hsub : ∀ a b, 0 < a → 0 < b → F (a + b) ≤ F a + F b) :
    ∀ k n : Nat, 0 < k → 0 < n →
      F (k * n) ≤ ofNat K k * F n ∧
      F (k * n) / ofNat K (k * n) ≤ F n / ofNat K n := by
  intro k n hk hn
  have hmul : ∀ m : Nat, 0 < m → F (m * n) ≤ ofNat K m * F n := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        rw [Nat.one_mul, ofNat_one]
        have : (1 : K) * F n = F n := by grind
        rw [this]; exact le_refl _
      | succ r' =>
        have hstep : (r' + 2) * n = (r' + 1) * n + n := by
          have : (r' + 2) * n = (r' + 1 + 1) * n := rfl
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [hstep]
        have h1 := hsub ((r' + 1) * n) n (Nat.mul_pos (by omega) hn) hn
        have h2 := ih (by omega)
        have h3 := add_le_add_right (F n) h2
        have h4 : ofNat K (r' + 1) * F n + F n = ofNat K (r' + 2) * F n := by
          have hadd : ofNat K (r' + 1 + 1) = ofNat K (r' + 1) + ofNat K 1 := ofNat_add (r' + 1) 1
          rw [ofNat_one] at hadd
          have : r' + 2 = r' + 1 + 1 := rfl
          rw [this, hadd]; grind
        rw [h4] at h3
        exact le_trans h1 h3
  have hle := hmul k hk
  refine ⟨hle, ?_⟩
  have hkn_pos : (0 : K) < ofNat K (k * n) := ofNat_pos (Nat.mul_pos hk hn)
  have hk_pos : (0 : K) < ofNat K k := ofNat_pos hk
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have hdiv_eq : ofNat K k * F n / ofNat K (k * n) = F n / ofNat K n := by
    rw [ofNat_mul]
    rw [of_div_eq_iff (ne_of_gt (mul_pos hk_pos hn_pos))]
    have hcancel : F n / ofNat K n * ofNat K n = F n := div_mul_cancel (ne_of_gt hn_pos)
    have hr : F n / ofNat K n * (ofNat K k * ofNat K n) =
        ofNat K k * (F n / ofNat K n * ofNat K n) := by grind
    rw [hr, hcancel]
  rw [← hdiv_eq]
  exact div_le_div_of_nonneg_right hle hkn_pos

/-- Convex-hull preservation of affine lower bounds (Theorem 1, §2):
If every pure seed `(x_i, y_i)` satisfies `y_i ≥ a * x_i + b`, then any convex
combination with weights `w_i ≥ 0`, `∑ w_i = 1` satisfies
`∑ w_i y_i ≥ a * (∑ w_i x_i) + b`. -/
theorem convex_combination_lower_boundary {n : Nat} {w x y : Fin n → K} {a b : K}
    (hw_nn : ∀ i, (0 : K) ≤ w i) (hw_sum : fsum n w = (1 : K))
    (hbound : ∀ i, a * x i + b ≤ y i) :
    a * fsum n (fun i => w i * x i) + b ≤ fsum n (fun i => w i * y i) := by
  have hterm : ∀ i, w i * (a * x i + b) ≤ w i * y i :=
    fun i => mul_le_mul_of_nonneg_left (hbound i) (hw_nn i)
  have hsum := fsum_le_fsum hterm
  have hsplit : fsum n (fun i => w i * (a * x i + b)) =
      a * fsum n (fun i => w i * x i) + b * fsum n w := by
    have h1 : (fun i => w i * (a * x i + b)) =
        (fun i => a * (w i * x i) + b * w i) := by funext i; grind
    rw [h1, fsum_add, fsum_mul_left, fsum_mul_left]
  rw [hsplit, hw_sum] at hsum
  have hb : a * fsum n (fun i => w i * x i) + b * (1 : K) =
      a * fsum n (fun i => w i * x i) + b := by grind
  rw [hb] at hsum
  exact hsum

/-- Orthogonal local twirl probability conservation (§2):
If block weights `p_j` sum to `1` and each block's conditional weights `q_{j,k}` sum to `1`,
then the total probability `∑_j p_j (∑_k q_{j,k})` equals `1`. -/
theorem twirl_probability_conservation {r s : Nat} {p : Fin r → K} {q : Fin r → Fin s → K}
    (hp : fsum r p = (1 : K)) (hq : ∀ j, fsum s (q j) = (1 : K)) :
    fsum r (fun j => p j * fsum s (q j)) = (1 : K) := by
  have hfun : (fun j => p j * fsum s (q j)) = p := by
    funext j; rw [hq j]; grind
  rw [hfun, hp]

/-! ### 2. Count-Law Algebra, Unimodal Total-Variation Identity & Shift Telescoping (Lemma 1 / §3) -/

/-- Zero-sum shift conservation (Lemma 1, §3):
When the count-shift `u = Y - Ŷ` has zero total sum (`∑ Y = ∑ Ŷ`), the resulting count
vector `B + (Y - Ŷ)` preserves total count `∑ (B + (Y - Ŷ)) = ∑ B`. -/
theorem zero_sum_shift_conservation {r : Nat} (B Y Yhat : Fin r → K)
    (hsum : fsum r Y = fsum r Yhat) :
    fsum r (fun j => B j + (Y j - Yhat j)) = fsum r B := by
  rw [fsum_add, fsum_sub, hsum]
  grind

/-- Exact unimodal one-step total-variation identity (Lemma 1, §3):
For any nonnegative sequence `b : Nat → K` on `0, ..., n` with `b (n + 1) = 0` that is
unimodal with mode `m ≤ n` (`b k ≤ b (k + 1)` for `k < m` and `b (k + 1) ≤ b k` for `m ≤ k ≤ n`),
the one-step total-variation distance between `b` and its unit shift `k ↦ b (k - 1)`
(with `b (-1) = 0`) equals the peak value `b m` identically:
`(b 0 + ∑_{k=0}^{n} |b (k + 1) - b k|) / 2 = b m`. -/
theorem unimodal_one_step_tv (b : Nat → K) (n m : Nat) (hmn : m ≤ n)
    (hb0 : (0 : K) ≤ b 0) (hbn : b (n + 1) = (0 : K))
    (hinc : ∀ k, k < m → b k ≤ b (k + 1))
    (hdec : ∀ k, m ≤ k → k ≤ n → b (k + 1) ≤ b k) :
    (b 0 + natSum (fun k => absVal (b (k + 1) - b k)) (n + 1)) / ofNat K 2 = b m := by
  have hsplit_idx : n + 1 = m + (n + 1 - m) := by omega
  rw [hsplit_idx, natSum_add_split]
  have hleft : natSum (fun k => absVal (b (k + 1) - b k)) m = b m - b 0 := by
    have hcongr := natSum_congr (f := fun k => absVal (b (k + 1) - b k))
      (g := fun k => b (0 + k + 1) - b (0 + k)) (m := m) (fun k hk => by
        have hnn : (0 : K) ≤ b (k + 1) - b k := by
          have := of_sub_le_sub_right (b k) (hinc k hk)
          have h0 : b k - b k = (0 : K) := by grind
          rw [h0] at this; exact this
        rw [absVal_of_nonneg hnn]
        simp only [Nat.zero_add])
    rw [hcongr, natSum_telescope_pos b 0 m, Nat.zero_add]
  have hright : natSum (fun k => absVal (b (m + k + 1) - b (m + k))) (n + 1 - m) = b m := by
    have hcongr := natSum_congr (f := fun k => absVal (b (m + k + 1) - b (m + k)))
      (g := fun k => b (m + k) - b (m + k + 1)) (m := n + 1 - m) (fun k hk => by
        have hnp : b (m + k + 1) - b (m + k) ≤ (0 : K) := by
          have := of_sub_le_sub_right (b (m + k)) (hdec (m + k) (by omega) (by omega))
          have h0 : b (m + k) - b (m + k) = (0 : K) := by grind
          rw [h0] at this; exact this
        rw [absVal_of_nonpos hnp]; grind)
    rw [hcongr, natSum_telescope_neg b m (n + 1 - m)]
    have hend : m + (n + 1 - m) = n + 1 := by omega
    rw [hend, hbn]; grind
  have _ := hb0
  rw [hleft, hright]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  rw [of_div_eq_iff (ne_of_gt h2pos)]
  rw [ofNat_two_eq]; grind

/-- Shift telescoping on `ℤ³` (`verify_type_correction.py`, §3):
For any translation-invariant pseudometric `d` on `ℤ × ℤ × ℤ`,
`d((0,0,0), (3,-2,-1)) ≤ 2 d((0,0,0), (1,-1,0)) + d((0,0,0), (1,0,-1))`. -/
theorem shift_telescoping_3_2_1 (d : (Int × Int × Int) → (Int × Int × Int) → K)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hinv : ∀ x y s : Int × Int × Int,
      d (x.1 + s.1, x.2.1 + s.2.1, x.2.2 + s.2.2)
        (y.1 + s.1, y.2.1 + s.2.1, y.2.2 + s.2.2) = d x y) :
    d (0, 0, 0) (3, -2, -1) ≤
      ofNat K 2 * d (0, 0, 0) (1, -1, 0) + d (0, 0, 0) (1, 0, -1) := by
  have h1 := htri (0, 0, 0) (1, -1, 0) (3, -2, -1)
  have h2 := htri (1, -1, 0) (2, -2, 0) (3, -2, -1)
  have hs1 : d (1, -1, 0) (2, -2, 0) = d (0, 0, 0) (1, -1, 0) := by
    have := hinv (0, 0, 0) (1, -1, 0) (1, -1, 0)
    simpa using this
  have hs2 : d (2, -2, 0) (3, -2, -1) = d (0, 0, 0) (1, 0, -1) := by
    have := hinv (0, 0, 0) (1, 0, -1) (2, -2, 0)
    simpa using this
  rw [hs1, hs2] at h2
  have hcomb := le_trans h1 (add_le_add_left (d (0, 0, 0) (1, -1, 0)) h2)
  have h2eq : d (0, 0, 0) (1, -1, 0) + (d (0, 0, 0) (1, -1, 0) + d (0, 0, 0) (1, 0, -1)) =
      ofNat K 2 * d (0, 0, 0) (1, -1, 0) + d (0, 0, 0) (1, 0, -1) := by
    rw [ofNat_two_eq]; grind
  rw [h2eq] at hcomb
  exact hcomb

/-- Correlated 4-site seed exact mean and excess variance (§3 / `verify_type_correction.py`):
For `Y = 4 · Bin(r, 1/2)`, `E[Y] = 2 r` and `Var(Y) = 4 r = 2 E[Y]`. -/
theorem correlated_four_site_seed_moments (r : K) :
    ofNat K 4 * (r / ofNat K 2) = ofNat K 2 * r ∧
    ofNat K 16 * (r / ofNat K 4) = ofNat K 4 * r ∧
    ofNat K 16 * (r / ofNat K 4) = ofNat K 2 * (ofNat K 4 * (r / ofNat K 2)) := by
  have h2 : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have h4 : ofNat K 4 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 4))
  have hm : ofNat K 4 * (r / ofNat K 2) = ofNat K 2 * r := by
    have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
    rw [h42]
    have hassoc : ofNat K 2 * ofNat K 2 * (r / ofNat K 2) =
        ofNat K 2 * (r / ofNat K 2 * ofNat K 2) := by grind
    rw [hassoc, div_mul_cancel h2]
  have hv : ofNat K 16 * (r / ofNat K 4) = ofNat K 4 * r := by
    have h164 : ofNat K 16 = ofNat K 4 * ofNat K 4 := by rw [← ofNat_mul]
    rw [h164]
    have hassoc : ofNat K 4 * ofNat K 4 * (r / ofNat K 4) =
        ofNat K 4 * (r / ofNat K 4 * ofNat K 4) := by grind
    rw [hassoc, div_mul_cancel h4]
  refine ⟨hm, hv, ?_⟩
  rw [hm, hv]
  have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
  rw [← h22]; grind

/-- Type-corrected abort mixture total-variation bound (§3):
If the output distribution is `(1 - α) p_target + α p_abort` with `0 ≤ α` and
`∑ |p_target - p_abort| / 2 ≤ 1`, then the total-variation distance to `p_target` is at most `α`. -/
theorem type_corrected_abort_tv_bound {n : Nat} {p q : Fin n → K} {α : K}
    (hα0 : (0 : K) ≤ α)
    (htv : fsum n (fun i => absVal (p i - q i)) / ofNat K 2 ≤ (1 : K)) :
    fsum n (fun i => absVal (p i - (((1 : K) - α) * p i + α * q i))) / ofNat K 2 ≤ α := by
  have hterm : ∀ i, absVal (p i - (((1 : K) - α) * p i + α * q i)) =
      α * absVal (p i - q i) := by
    intro i
    have hdiff : p i - (((1 : K) - α) * p i + α * q i) = α * (p i - q i) := by grind
    rw [hdiff]
    by_cases h0 : (0 : K) ≤ p i - q i
    · rw [absVal_of_nonneg h0, absVal_of_nonneg (of_mul_nonneg hα0 h0)]
    · have hle : p i - q i ≤ (0 : K) := by
        cases le_total (0 : K) (p i - q i) with
        | inl h => exact absurd h h0
        | inr h => exact h
      have hmul_np : α * (p i - q i) ≤ (0 : K) := by
        have := mul_le_mul_of_nonneg_left hle hα0
        have hz : α * (0 : K) = (0 : K) := by grind
        rw [hz] at this; exact this
      rw [absVal_of_nonpos hle, absVal_of_nonpos hmul_np]; grind
  have hfun : (fun i => absVal (p i - (((1 : K) - α) * p i + α * q i))) =
      (fun i => α * absVal (p i - q i)) := funext hterm
  rw [hfun, fsum_mul_left]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hdiv : α * fsum n (fun i => absVal (p i - q i)) / ofNat K 2 =
      α * (fsum n (fun i => absVal (p i - q i)) / ofNat K 2) := by
    rw [of_div_eq_iff (ne_of_gt h2pos)]
    have hc : fsum n (fun i => absVal (p i - q i)) / ofNat K 2 * ofNat K 2 =
        fsum n (fun i => absVal (p i - q i)) := div_mul_cancel (ne_of_gt h2pos)
    have hr : α * (fsum n (fun i => absVal (p i - q i)) / ofNat K 2) * ofNat K 2 =
        α * (fsum n (fun i => absVal (p i - q i)) / ofNat K 2 * ofNat K 2) := by grind
    rw [hr, hc]
  rw [hdiv]
  have hmul := mul_le_mul_of_nonneg_left htv hα0
  have h1 : α * (1 : K) = α := by grind
  rw [h1] at hmul; exact hmul

/-! ### 3. Unrestricted Werner Endpoint Slope & Tangent Criterion (Corollary 1 / §4) -/

/-- Chord construction for the Werner endpoint (Corollary 1, §4):
Mixing `(1 - ε / x)` of the antisymmetric point `(0, 1)` with `ε / x` of a pure seed
`(x, y)` (`0 < x`) yields exact symmetric weight `ε` and cost `1 - ε (1 - y) / x`. -/
theorem werner_chord_construction {x y ε : K} (hx : (0 : K) < x) :
    ((1 : K) - ε / x) * (0 : K) + (ε / x) * x = ε ∧
    ((1 : K) - ε / x) * (1 : K) + (ε / x) * y = (1 : K) - ε * ((1 : K) - y) / x := by
  have hxne : x ≠ (0 : K) := ne_of_gt hx
  have h1 : ((1 : K) - ε / x) * (0 : K) + (ε / x) * x = ε := by
    have h0 : ((1 : K) - ε / x) * (0 : K) = (0 : K) := by grind
    rw [h0, zero_add', div_mul_cancel hxne]
  have h2 : ((1 : K) - ε / x) * (1 : K) + (ε / x) * y = (1 : K) - ε * ((1 : K) - y) / x := by
    have hmul : (ε * ((1 : K) - y) / x) = (ε / x) * ((1 : K) - y) := by
      rw [of_div_eq_iff hxne]
      have hassoc : ε / x * ((1 : K) - y) * x = (ε / x * x) * ((1 : K) - y) := by grind
      rw [hassoc, div_mul_cancel hxne]
    rw [hmul]; grind
  exact ⟨h1, h2⟩

/-- Two-sided Werner endpoint slope sandwich (Corollary 1, §4):
If `f(ε) ≥ 1 - Γ ε` (global affine lower bound) and `f(ε) ≤ 1 - ε (1 - y) / x`
(chord upper bound from a pure seed `(x, y)` with `0 < ε ≤ x`), then the difference
quotient `(1 - f(ε)) / ε` is sandwiched between `(1 - y) / x` and `Γ`. -/
theorem werner_endpoint_slope_sandwich {fε Γ x y ε : K}
    (hε : (0 : K) < ε) (hx : (0 : K) < x)
    (hlow : (1 : K) - Γ * ε ≤ fε)
    (hhigh : fε ≤ (1 : K) - ε * ((1 : K) - y) / x) :
    ((1 : K) - y) / x ≤ ((1 : K) - fε) / ε ∧ ((1 : K) - fε) / ε ≤ Γ := by
  have hxne : x ≠ (0 : K) := ne_of_gt hx
  have hupper : ((1 : K) - fε) / ε ≤ Γ := by
    rw [div_le_iff hε]
    have hsub := of_sub_le_sub_left (1 : K) hlow
    have hl : (1 : K) - ((1 : K) - Γ * ε) = Γ * ε := by grind
    rw [hl] at hsub; exact hsub
  have hlower : ((1 : K) - y) / x ≤ ((1 : K) - fε) / ε := by
    rw [le_div_iff hε]
    have hsub := of_sub_le_sub_left (1 : K) hhigh
    have hr : (1 : K) - ((1 : K) - ε * ((1 : K) - y) / x) = ε * ((1 : K) - y) / x := by grind
    rw [hr] at hsub
    have heq : ((1 : K) - y) / x * ε = ε * ((1 : K) - y) / x := by
      symm
      rw [of_div_eq_iff hxne]
      have hassoc : ((1 : K) - y) / x * ε * x = (((1 : K) - y) / x * x) * ε := by grind
      rw [hassoc, div_mul_cancel hxne]; grind
    rw [heq]; exact hsub
  exact ⟨hlower, hupper⟩

/-- Tangent nonadditivity criterion (Corollary 1, §4):
For a tangent line `L(u) = g₀ + s * (u - ε₀)` with `g(0) = g₀ - s * ε₀`, if a pure seed
`(x, y)` with `0 < ε₀, 0 < x` lies strictly below the tangent (`y < g₀ + s * (x - ε₀)`),
then the chord from `(0, g(0))` to `(x, y)` evaluates strictly below `g₀` at `ε₀`. -/
theorem werner_tangent_nonadditivity {g0 s ε0 x y : K}
    (hε0 : (0 : K) < ε0) (hx : (0 : K) < x)
    (htangent : y < g0 + s * (x - ε0)) :
    (g0 - s * ε0) + (ε0 / x) * (y - (g0 - s * ε0)) < g0 := by
  have hxne : x ≠ (0 : K) := ne_of_gt hx
  have hdiff : y - (g0 - s * ε0) < s * x := by
    have := add_lt_add_right (-(g0 - s * ε0)) htangent
    have hl : y + -(g0 - s * ε0) = y - (g0 - s * ε0) := by grind
    have hr : g0 + s * (x - ε0) + -(g0 - s * ε0) = s * x := by grind
    rw [hl, hr] at this; exact this
  have hratio_pos : (0 : K) < ε0 / x := div_pos hε0 hx
  have hmul := mul_lt_mul_of_pos_left hdiff hratio_pos
  have hcancel : (ε0 / x) * (s * x) = s * ε0 := by
    have : ε0 / x * (s * x) = s * (ε0 / x * x) := by grind
    rw [this, div_mul_cancel hxne]
  rw [hcancel] at hmul
  have := add_lt_add_left (g0 - s * ε0) hmul
  have hr : g0 - s * ε0 + s * ε0 = g0 := by grind
  rw [hr] at this; exact this

/-! ### 4. Isotropic Slope & Exact Qudit Log-Sobolev Tensorization (Section 5 & Corollary 2) -/

/-- Polar-block AM–GM contraction step (Section 5):
From `c² ≤ u * v` (`c, u, v ≥ 0`, arising from Cauchy–Schwarz
`‖E_i(C)‖₂² ≤ ‖E_i(|C*|)‖₂ ‖E_i(|C|)‖₂`), we have `2 c ≤ u + v`. -/
theorem polar_block_amgm_single {c u v : K}
    (hc : (0 : K) ≤ c) (hu : (0 : K) ≤ u) (hv : (0 : K) ≤ v)
    (hcs : c * c ≤ u * v) :
    ofNat K 2 * c ≤ u + v := by
  have _ := hc
  have h4uv : ofNat K 4 * (u * v) ≤ (u + v) * (u + v) := by
    have hsq : (0 : K) ≤ (u - v) * (u - v) := sq_nonneg (u - v)
    have := add_le_add_left (ofNat K 4 * (u * v)) hsq
    have hl : ofNat K 4 * (u * v) + (0 : K) = ofNat K 4 * (u * v) := by grind
    have hr : ofNat K 4 * (u * v) + (u - v) * (u - v) = (u + v) * (u + v) := by
      rw [ofNat_four_eq]; grind
    rw [hl, hr] at this; exact this
  have h4c2 : (ofNat K 2 * c) * (ofNat K 2 * c) ≤ (u + v) * (u + v) := by
    have h4 : (ofNat K 2 * c) * (ofNat K 2 * c) = ofNat K 4 * (c * c) := by
      have : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      rw [← this]; grind
    rw [h4]
    exact le_trans (mul_le_mul_of_nonneg_left hcs (ofNat_nonneg 4)) h4uv
  exact Classical.byContradiction fun hnot => by
    have hlt : u + v < ofNat K 2 * c := by
      cases le_total (ofNat K 2 * c) (u + v) with
      | inl h => exact absurd h hnot
      | inr h => exact (lt_iff_le_not_le _ _).mpr ⟨h, hnot⟩
    have huv_nn : (0 : K) ≤ u + v := of_add_nonneg hu hv
    have h2c_pos : (0 : K) < ofNat K 2 * c := lt_of_le_of_lt huv_nn hlt
    have h1 := mul_lt_mul_of_pos_left hlt h2c_pos
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hlt) huv_nn
    have hsq_lt : (u + v) * (u + v) < (ofNat K 2 * c) * (ofNat K 2 * c) :=
      lt_of_le_of_lt h2 h1
    exact not_le_of_lt hsq_lt h4c2

/-- `n`-site polar-block contraction for the log-Sobolev Dirichlet form `Q(X) = n - ∑_i x_i`:
If `c_i² ≤ u_i v_i` with `c_i, u_i, v_i ≥ 0` for all `i : Fin n`, then
`Q(C) ≥ (Q(|C|) + Q(|C*|)) / 2`. -/
theorem polar_block_amgm_contraction {n : Nat} {c u v : Fin n → K}
    (hc : ∀ i, (0 : K) ≤ c i) (hu : ∀ i, (0 : K) ≤ u i) (hv : ∀ i, (0 : K) ≤ v i)
    (hcs : ∀ i, c i * c i ≤ u i * v i) :
    ((ofNat K n - fsum n u) + (ofNat K n - fsum n v)) / ofNat K 2 ≤ ofNat K n - fsum n c := by
  have hsum : fsum n (fun i => ofNat K 2 * c i) ≤ fsum n (fun i => u i + v i) :=
    fsum_le_fsum (fun i => polar_block_amgm_single (hc i) (hu i) (hv i) (hcs i))
  rw [fsum_mul_left, fsum_add] at hsum
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  rw [div_le_iff h2pos]
  have hsub := of_sub_le_sub_left (ofNat K 2 * ofNat K n) hsum
  have hl : ofNat K 2 * ofNat K n - (fsum n u + fsum n v) =
      (ofNat K n - fsum n u) + (ofNat K n - fsum n v) := by rw [ofNat_two_eq]; grind
  have hr : ofNat K 2 * ofNat K n - ofNat K 2 * fsum n c =
      (ofNat K n - fsum n c) * ofNat K 2 := by grind
  rw [hl, hr] at hsub
  exact hsub

/-- Exact one-site isotropic seed weights and Bell fidelity (Section 5 / Corollary 2):
For any dimension `d ≥ 2`, the one-site isotropic seed with Schmidt weights
`p₀ = (d - 1) / d` (multiplicity `1`) and `p₁ = 1 / (d (d - 1))` (multiplicity `d - 1`)
satisfies:
1. `p₀ + (d - 1) p₁ = 1`,
2. For `s₀, s₁ > 0` with `s₀² = p₀` and `s₁² = p₁`, the Bell fidelity
   `F = (s₀ + (d - 1) s₁)² / d` equals `4 (d - 1) / d²` identically,
3. `1 - F = (d - 2)² / d²` (strictly positive for all `d ≥ 3`). -/
theorem isotropic_one_site_seed_exact (d : Nat) (hd : 2 ≤ d)
    {s0 s1 : K} (hs0_pos : (0 : K) < s0) (hs1_pos : (0 : K) < s1)
    (hs0_sq : s0 * s0 = ofNat K (d - 1) / ofNat K d)
    (hs1_sq : s1 * s1 = (1 : K) / (ofNat K d * ofNat K (d - 1))) :
    ofNat K (d - 1) / ofNat K d +
      ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))) = (1 : K) ∧
    (s0 + ofNat K (d - 1) * s1) * (s0 + ofNat K (d - 1) * s1) / ofNat K d =
      ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) ∧
    (1 : K) - ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) =
      (ofNat K d - ofNat K 2) * (ofNat K d - ofNat K 2) / (ofNat K d * ofNat K d) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hd_ne : ofNat K d ≠ (0 : K) := ne_of_gt hd_pos
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt hdm1_pos
  have hprod_pos : (0 : K) < ofNat K d * ofNat K (d - 1) := mul_pos hd_pos hdm1_pos
  have hprod_ne : ofNat K d * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt hprod_pos
  have hdd_pos : (0 : K) < ofNat K d * ofNat K d := mul_pos hd_pos hd_pos
  have hdd_ne : ofNat K d * ofNat K d ≠ (0 : K) := ne_of_gt hdd_pos
  have hdm1_eq : ofNat K (d - 1) + (1 : K) = ofNat K d := by
    have hnat : (d - 1) + 1 = d := by omega
    rw [← ofNat_one, ← ofNat_add, hnat]
  have hnorm : ofNat K (d - 1) / ofNat K d +
      ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))) = (1 : K) := by
    have hsecond : ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))) =
        (1 : K) / ofNat K d := by
      apply of_mul_left_cancel hprod_ne
      have hl : (ofNat K d * ofNat K (d - 1)) * (ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1)))) =
          ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1)) * (ofNat K d * ofNat K (d - 1))) := by grind
      have hr : (ofNat K d * ofNat K (d - 1)) * ((1 : K) / ofNat K d) =
          ofNat K (d - 1) * ((1 : K) / ofNat K d * ofNat K d) := by grind
      rw [hl, div_mul_cancel hprod_ne, hr, div_mul_cancel hd_ne]
    rw [hsecond]
    apply of_mul_left_cancel hd_ne
    have hl : ofNat K d * (ofNat K (d - 1) / ofNat K d + (1 : K) / ofNat K d) =
        ofNat K (d - 1) / ofNat K d * ofNat K d + (1 : K) / ofNat K d * ofNat K d := by grind
    rw [hl, div_mul_cancel hd_ne, div_mul_cancel hd_ne, hdm1_eq]; grind
  have hs01 : s0 * s1 = (1 : K) / ofNat K d := by
    have hsq : (s0 * s1) * (s0 * s1) = ((1 : K) / ofNat K d) * ((1 : K) / ofNat K d) := by
      have hl : (s0 * s1) * (s0 * s1) = (s0 * s0) * (s1 * s1) := by grind
      rw [hl, hs0_sq, hs1_sq]
      apply of_mul_left_cancel hdd_ne
      apply of_mul_left_cancel hdm1_ne
      have hL : ofNat K (d - 1) * ((ofNat K d * ofNat K d) *
          (ofNat K (d - 1) / ofNat K d * ((1 : K) / (ofNat K d * ofNat K (d - 1))))) =
          (ofNat K (d - 1) / ofNat K d * ofNat K d) *
          ((1 : K) / (ofNat K d * ofNat K (d - 1)) * (ofNat K d * ofNat K (d - 1))) := by grind
      have hR : ofNat K (d - 1) * ((ofNat K d * ofNat K d) *
          ((1 : K) / ofNat K d * ((1 : K) / ofNat K d))) =
          ofNat K (d - 1) * (((1 : K) / ofNat K d * ofNat K d) * ((1 : K) / ofNat K d * ofNat K d)) := by grind
      rw [hL, div_mul_cancel hd_ne, div_mul_cancel hprod_ne, hR, div_mul_cancel hd_ne]
      grind
    have hpos1 : (0 : K) < s0 * s1 := mul_pos hs0_pos hs1_pos
    have hpos2 : (0 : K) < (1 : K) / ofNat K d := div_pos zero_lt_one hd_pos
    have hfactor : (s0 * s1 - (1 : K) / ofNat K d) * (s0 * s1 + (1 : K) / ofNat K d) = (0 : K) := by
      have : (s0 * s1 - (1 : K) / ofNat K d) * (s0 * s1 + (1 : K) / ofNat K d) =
          (s0 * s1) * (s0 * s1) - ((1 : K) / ofNat K d) * ((1 : K) / ofNat K d) := by grind
      rw [this, hsq]; grind
    have hsum_ne : s0 * s1 + (1 : K) / ofNat K d ≠ (0 : K) :=
      ne_of_gt (of_add_pos hpos1 hpos2)
    have hsub0 : s0 * s1 - (1 : K) / ofNat K d = (0 : K) := by
      apply of_mul_left_cancel hsum_ne
      have hc : (s0 * s1 + (1 : K) / ofNat K d) * (s0 * s1 - (1 : K) / ofNat K d) = (0 : K) := by
        have : (s0 * s1 + (1 : K) / ofNat K d) * (s0 * s1 - (1 : K) / ofNat K d) =
            (s0 * s1 - (1 : K) / ofNat K d) * (s0 * s1 + (1 : K) / ofNat K d) := by grind
        rw [this, hfactor]
      rw [hc]; grind
    have : s0 * s1 = s0 * s1 - (1 : K) / ofNat K d + (1 : K) / ofNat K d := by grind
    rw [this, hsub0]; grind
  have hfid : (s0 + ofNat K (d - 1) * s1) * (s0 + ofNat K (d - 1) * s1) / ofNat K d =
      ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) := by
    have hnum : (s0 + ofNat K (d - 1) * s1) * (s0 + ofNat K (d - 1) * s1) =
        ofNat K 4 * ofNat K (d - 1) / ofNat K d := by
      have hexp : (s0 + ofNat K (d - 1) * s1) * (s0 + ofNat K (d - 1) * s1) =
          s0 * s0 + ofNat K 2 * ofNat K (d - 1) * (s0 * s1) +
          (ofNat K (d - 1) * ofNat K (d - 1)) * (s1 * s1) := by
        rw [ofNat_two_eq]; grind
      rw [hexp, hs0_sq, hs01, hs1_sq]
      apply of_mul_left_cancel hd_ne
      apply of_mul_left_cancel hdm1_ne
      have hL : ofNat K (d - 1) * (ofNat K d *
          (ofNat K (d - 1) / ofNat K d +
           ofNat K 2 * ofNat K (d - 1) * ((1 : K) / ofNat K d) +
           ofNat K (d - 1) * ofNat K (d - 1) * ((1 : K) / (ofNat K d * ofNat K (d - 1))))) =
          ofNat K (d - 1) * (ofNat K (d - 1) / ofNat K d * ofNat K d) +
          ofNat K 2 * ofNat K (d - 1) * ofNat K (d - 1) * ((1 : K) / ofNat K d * ofNat K d) +
          ofNat K (d - 1) * ofNat K (d - 1) *
            ((1 : K) / (ofNat K d * ofNat K (d - 1)) * (ofNat K d * ofNat K (d - 1))) := by grind
      have hR : ofNat K (d - 1) * (ofNat K d * (ofNat K 4 * ofNat K (d - 1) / ofNat K d)) =
          ofNat K (d - 1) * (ofNat K 4 * ofNat K (d - 1) / ofNat K d * ofNat K d) := by grind
      rw [hL, div_mul_cancel hd_ne, div_mul_cancel hd_ne, div_mul_cancel hprod_ne, hR, div_mul_cancel hd_ne]
      rw [ofNat_two_eq, ofNat_four_eq]; grind
    rw [hnum]
    rw [of_div_eq_iff hd_ne]
    apply of_mul_left_cancel hd_ne
    have hL : ofNat K d * (ofNat K 4 * ofNat K (d - 1) / ofNat K d) =
        ofNat K 4 * ofNat K (d - 1) / ofNat K d * ofNat K d := by grind
    have hR : ofNat K d * (ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) * ofNat K d) =
        ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) * (ofNat K d * ofNat K d) := by grind
    rw [hL, div_mul_cancel hd_ne, hR, div_mul_cancel hdd_ne]
  have h1mF : (1 : K) - ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) =
      (ofNat K d - ofNat K 2) * (ofNat K d - ofNat K 2) / (ofNat K d * ofNat K d) := by
    apply of_mul_left_cancel hdd_ne
    have hL : (ofNat K d * ofNat K d) *
        ((1 : K) - ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d)) =
        ofNat K d * ofNat K d -
        ofNat K 4 * ofNat K (d - 1) / (ofNat K d * ofNat K d) * (ofNat K d * ofNat K d) := by grind
    have hR : (ofNat K d * ofNat K d) *
        ((ofNat K d - ofNat K 2) * (ofNat K d - ofNat K 2) / (ofNat K d * ofNat K d)) =
        (ofNat K d - ofNat K 2) * (ofNat K d - ofNat K 2) / (ofNat K d * ofNat K d) *
          (ofNat K d * ofNat K d) := by grind
    rw [hL, div_mul_cancel hdd_ne, hR, div_mul_cancel hdd_ne]
    rw [← hdm1_eq, ofNat_two_eq, ofNat_four_eq]; grind
  exact ⟨hnorm, hfid, h1mF⟩

/-- Strict isotropic endpoint slope gap (Corollary 2):
Whenever `0 < α_inf < α₁` and `ln2 > 0`, the regularized entanglement-cost slope
`1 / (ln2 * α_inf)` strictly exceeds the one-site formation slope `1 / (ln2 * α₁)`. -/
theorem isotropic_slope_strict_gap {ln2 αinf α1 : K}
    (hln2 : (0 : K) < ln2) (hαinf : (0 : K) < αinf) (hlt : αinf < α1) :
    (1 : K) / (ln2 * α1) < (1 : K) / (ln2 * αinf) := by
  have hα1 : (0 : K) < α1 := lt_trans hαinf hlt
  have hd1 : (0 : K) < ln2 * α1 := mul_pos hln2 hα1
  have hd2 : (0 : K) < ln2 * αinf := mul_pos hln2 hαinf
  rw [of_div_lt_div_iff hd1 hd2]
  have hl : (1 : K) * (ln2 * αinf) = ln2 * αinf := by grind
  have hr : (1 : K) * (ln2 * α1) = ln2 * α1 := by grind
  rw [hl, hr]
  exact mul_lt_mul_of_pos_left hlt hln2

end CoherentTypeCorrectionCore

end AntisymExactCost

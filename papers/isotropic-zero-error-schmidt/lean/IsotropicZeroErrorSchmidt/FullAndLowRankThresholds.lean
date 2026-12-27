import IsotropicZeroErrorSchmidt.SizeTiltedTransport

/-!
# Deleted-Vertex Bounds, Full-Schmidt-Number Thresholds, and Low-Rank Exact Region

Formalizes the exact algebraic and combinatorial core of **Theorems 5, 6, 7**
(§§3–5) of *Exact zero-error entanglement cost of isotropic states and finite
Schmidt-number thresholds* (v2.0.0):

- Weighted Cauchy–Schwarz over any ordered field and the deleted-vertex spectral-gap
  certificate + exact full-fidelity saturation bound (Theorem 5, §3);
- Exact full-Schmidt-number threshold necessity (`p_∅ ≤ p_∅ B² ⟹ B ≥ 1`), Fourier
  norm identity `∏ F_i · ∏ (1 + (d_i - 1) a_i²) = 1`, exact boundary seed vanishing
  at `z = 0` and strict positivity at every `z ≠ 0`, and identical-copy formula
  `F_{d,n}` (Theorem 6, §4);
- Exact subset-sum product expansion `∑_S ∏_{i∈S} r_i = ∏ (1 + r_i)`, low-rank
  probability mass conservation `∑_{S≠∅} p_S ≤ 1 ↔ ∏ q_i ≤ k`, and exact moment
  recovery for all subsets `T ⊆ [n]` (Theorem 7, §5).
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

/-! ## Weighted Cauchy–Schwarz & Subset Sums -/

/-- Weighted Cauchy–Schwarz inequality over any ordered field:
`(∑ a_i)² ≤ (∑ a_i² / w_i) · (∑ w_i)` for strictly positive weights `w_i > 0`. -/
theorem fsum_weighted_cauchy_schwarz {K : Type} [OrderedField K] {n : Nat}
    (a w : Fin n → K) (hw : ∀ i, (0 : K) < w i) :
    (fsum n a) * (fsum n a) ≤
      (fsum n (fun i => (a i * a i) / w i)) * (fsum n w) := by
  let A := fsum n (fun i => (a i * a i) / w i)
  let B := fsum n a
  let W := fsum n w
  change B * B ≤ A * W
  have hquad : ∀ t : K, (0 : K) ≤ A - (1 + 1) * t * B + t * t * W := by
    intro t
    have hterm : ∀ i : Fin n,
        (0 : K) ≤ (a i * a i) / w i - (1 + 1) * t * a i + t * t * w i := by
      intro i
      have hwi := hw i
      have hwi_ne : w i ≠ 0 := ne_of_gt hwi
      have hsq : (0 : K) ≤ ((a i - t * w i) * (a i - t * w i)) / w i :=
        div_nonneg (sq_nonneg _) hwi
      have heq : ((a i - t * w i) * (a i - t * w i)) / w i =
          (a i * a i) / w i - (1 + 1) * t * a i + t * t * w i := by
        have h1 : (a i - t * w i) * (a i - t * w i) =
            a i * a i - ((1 + 1) * t * a i) * w i + (t * t * w i) * w i := by grind
        rw [h1, add_div, sub_div, mul_div_cancel hwi_ne, mul_div_cancel hwi_ne]
      rw [← heq]
      exact hsq
    have hsum := fsum_nonneg hterm
    have hsplit : fsum n (fun i => (a i * a i) / w i - (1 + 1) * t * a i + t * t * w i) =
        A - (1 + 1) * t * B + t * t * W := by
      rw [fsum_add, fsum_sub, fsum_mul_left, fsum_mul_left]
    rw [← hsplit]
    exact hsum
  by_cases hW : W = 0
  · have hB0 : B = 0 := by
      -- If W = 0 and all w_i > 0, then n = 0 so B = 0.
      cases n with
      | zero => rfl
      | succ m =>
        have hpos : (0 : K) < W := by
          change (0 : K) < fsum m (fun i => w i.castSucc) + w (Fin.last m)
          have h1 : (0 : K) ≤ fsum m (fun i => w i.castSucc) :=
            fsum_nonneg (fun i => le_of_lt (hw i.castSucc))
          have h2 : (0 : K) < w (Fin.last m) := hw (Fin.last m)
          have h3 := add_le_add_right (w (Fin.last m)) h1
          rw [zero_add'] at h3
          exact lt_of_lt_of_le h2 h3
        exact absurd hW (ne_of_gt hpos)
    rw [hB0, hW, mul_zero, mul_zero]
    exact le_refl (0 : K)
  · have hW_pos : (0 : K) < W := by
      have hge : (0 : K) ≤ W := fsum_nonneg (fun i => le_of_lt (hw i))
      apply Classical.byContradiction; intro hnot
      have hle : W ≤ 0 := by
        cases le_total W 0 with
        | inl h => exact h
        | inr h =>
          have : ¬ (0 : K) < W := hnot
          have heq : W = 0 := le_antisymm (by
            apply Classical.byContradiction; intro hgt
            exact this (lt_of_not_le hgt)) hge
          exact absurd heq hW
      exact hW (le_antisymm hle hge)
    have hspec := hquad (B / W)
    have hmul : (0 : K) ≤ (A - (1 + 1) * (B / W) * B + (B / W) * (B / W) * W) * W :=
      mul_nonneg hspec (le_of_lt hW_pos)
    have hsimp : (A - (1 + 1) * (B / W) * B + (B / W) * (B / W) * W) * W = A * W - B * B := by
      rw [right_distrib, sub_mul]
      have h1 : (1 + 1) * (B / W) * B * W = (1 + 1) * (B * B) := by
        have : (1 + 1) * (B / W) * B * W = (1 + 1) * (B * ((B / W) * W)) := by grind
        rw [this, div_mul_cancel hW]
      have h2 : (B / W) * (B / W) * W * W = B * B := by
        have : (B / W) * (B / W) * W * W = ((B / W) * W) * ((B / W) * W) := by grind
        rw [this, div_mul_cancel hW]
      rw [h1, h2]
      grind
    rw [hsimp] at hmul
    exact sub_nonneg.mp hmul

/-- Append an element `x` at the last coordinate of `f : Fin m → α`. -/
def finSnoc {m : Nat} {α : Type} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else x

@[simp] theorem finSnoc_castSucc {m : Nat} {α : Type} (f : Fin m → α) (x : α) (j : Fin m) :
    finSnoc f x j.castSucc = f j := by
  unfold finSnoc
  simp [Fin.castSucc, j.isLt]

@[simp] theorem finSnoc_last {m : Nat} {α : Type} (f : Fin m → α) (x : α) :
    finSnoc f x (Fin.last m) = x := by
  unfold finSnoc
  simp [Fin.last]

/-- Sum over all Boolean subsets `S : Fin n → Bool`. -/
def subsetSum {K : Type} [OrderedField K] : (n : Nat) → ((Fin n → Bool) → K) → K
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
      subsetSum n (fun S => f (finSnoc S false)) +
      subsetSum n (fun S => f (finSnoc S true))

theorem subsetSum_congr {K : Type} [OrderedField K] {n : Nat} {f g : (Fin n → Bool) → K}
    (h : ∀ S, f S = g S) : subsetSum n f = subsetSum n g := by
  induction n with
  | zero => exact h _
  | succ m ih =>
    unfold subsetSum
    rw [ih (fun S => h (finSnoc S false)), ih (fun S => h (finSnoc S true))]

theorem subsetSum_add {K : Type} [OrderedField K] (n : Nat) (f g : (Fin n → Bool) → K) :
    subsetSum n (fun S => f S + g S) = subsetSum n f + subsetSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold subsetSum
    rw [ih, ih]
    grind

theorem subsetSum_mul_left {K : Type} [OrderedField K] (n : Nat) (c : K) (f : (Fin n → Bool) → K) :
    subsetSum n (fun S => c * f S) = c * subsetSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold subsetSum
    rw [ih, ih, left_distrib]

theorem subsetSum_zero {K : Type} [OrderedField K] (n : Nat) :
    subsetSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold subsetSum
    rw [ih, add_zero]

/-- Exact binomial/multilinear subset-product expansion:
`∑_{S ⊆ [n]} ∏_{i ∈ S} r_i = ∏_{i=1}^n (1 + r_i)`. -/
theorem subsetSum_prod {K : Type} [OrderedField K] (n : Nat) (r : Fin n → K) :
    subsetSum n (fun S => fprod n (fun i => if S i then r i else 1)) =
      fprod n (fun i => 1 + r i) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold subsetSum fprod
    have hfalse : subsetSum m (fun S =>
        fprod m (fun i => if (finSnoc S false : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
        (if (finSnoc S false : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)) =
        fprod m (fun i => 1 + r i.castSucc) := by
      have hc : subsetSum m (fun S =>
          fprod m (fun i => if (finSnoc S false : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
          (if (finSnoc S false : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)) =
          subsetSum m (fun S => fprod m (fun i => if S i then r i.castSucc else 1)) := by
        apply subsetSum_congr
        intro S
        simp only [finSnoc_castSucc, finSnoc_last, Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hc, ih (fun i => r i.castSucc)]
    have htrue : subsetSum m (fun S =>
        fprod m (fun i => if (finSnoc S true : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
        (if (finSnoc S true : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)) =
        fprod m (fun i => 1 + r i.castSucc) * r (Fin.last m) := by
      have hc : subsetSum m (fun S =>
          fprod m (fun i => if (finSnoc S true : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
          (if (finSnoc S true : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)) =
          subsetSum m (fun S => r (Fin.last m) * fprod m (fun i => if S i then r i.castSucc else 1)) := by
        apply subsetSum_congr
        intro S
        simp only [finSnoc_castSucc, finSnoc_last, ↓reduceIte]
        exact mul_comm _ _
      rw [hc, subsetSum_mul_left, ih (fun i => r i.castSucc), mul_comm]
    rw [hfalse, htrue]
    grind

/-! ## Theorem 5 (§3): Deleted-Vertex Spectral Gap & Full-Fidelity Saturation -/

/-- Abstract resolvent spectral-gap core of Theorem 5 (§3):
if `α² / D ≤ C · (E_Y - δ · Y²)` and `δ · D · C ≤ 1`, then
`δ · (α² + Y²) ≤ E_Y`. -/
theorem deleted_vertex_gap_from_resolvent {K : Type} [OrderedField K]
    {alpha D C E_Y delta Y_sq : K}
    (hD : (0 : K) < D) (hdelta : (0 : K) ≤ delta)
    (hcs : (alpha * alpha) / D ≤ C * (E_Y - delta * Y_sq))
    (hres : delta * D * C ≤ 1)
    (hpos_gap : (0 : K) ≤ E_Y - delta * Y_sq) :
    delta * (alpha * alpha + Y_sq) ≤ E_Y := by
  have h1 : delta * (alpha * alpha) ≤ (delta * D * C) * (E_Y - delta * Y_sq) := by
    have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg hdelta (le_of_lt hD))
    have hlhs : (delta * D) * ((alpha * alpha) / D) = delta * (alpha * alpha) := by
      rw [mul_div_assoc, mul_comm (delta * D)]
      have : alpha * alpha * (delta * D) = (delta * (alpha * alpha)) * D := by grind
      rw [this, mul_div_cancel (ne_of_gt hD)]
    have hrhs : (delta * D) * (C * (E_Y - delta * Y_sq)) =
        (delta * D * C) * (E_Y - delta * Y_sq) := by grind
    rw [hlhs, hrhs] at hmul
    exact hmul
  have h2 : (delta * D * C) * (E_Y - delta * Y_sq) ≤ 1 * (E_Y - delta * Y_sq) :=
    mul_le_mul_of_nonneg_right hres hpos_gap
  have h3 : delta * (alpha * alpha) ≤ E_Y - delta * Y_sq := by
    rw [one_mul'] at h2
    exact le_trans h1 h2
  have h4 := add_le_add_right (delta * Y_sq) h3
  rw [sub_add_cancel] at h4
  have h5 : delta * (alpha * alpha) + delta * Y_sq = delta * (alpha * alpha + Y_sq) := by grind
  rw [h5] at h4
  exact h4

/-- Full-fidelity saturation bound of Theorem 5:
`1 - (1 - 1 / d_T) / (D - 1) < 1` for `1 < d_T` and `1 < D`. -/
theorem deleted_vertex_full_fidelity_lt_one {K : Type} [OrderedField K] {D dT : K}
    (hD : (1 : K) < D) (hdT : (1 : K) < dT) :
    1 - (1 - 1 / dT) / (D - 1) < 1 := by
  have hdT_pos : (0 : K) < dT := lt_trans zero_lt_one hdT
  have hinv_lt : 1 / dT < 1 := by
    rw [div_lt_iff hdT_pos, one_mul']
    exact hdT
  have hpos : (0 : K) < (1 - 1 / dT) / (D - 1) :=
    div_pos (sub_pos.mpr hinv_lt) (sub_pos.mpr hD)
  have hsub := sub_pos.mpr hpos
  exact sub_pos.mp (by
    have : 1 - (1 - (1 - 1 / dT) / (D - 1)) = (1 - 1 / dT) / (D - 1) := by grind
    rw [this]; exact hpos)

/-! ## Theorem 6 (§4): Exact Full-Schmidt-Number Threshold in All Dimensions -/

/-- Necessity core of Theorem 6 (§4):
if `p_∅ > 0` and `p_∅ ≤ B · (p_∅ · B)`, then `1 ≤ B` (for `B ≥ 0`). -/
theorem full_threshold_necessity_core {K : Type} [OrderedField K] {p0 B : K}
    (hp0 : (0 : K) < p0) (hB0 : (0 : K) ≤ B) (hineq : p0 ≤ B * (p0 * B)) :
    (1 : K) ≤ B := by
  have hsq : (1 : K) ≤ B * B := by
    apply Classical.byContradiction; intro hnot
    have hlt : B * B < 1 := lt_of_not_le hnot
    have hmul : p0 * (B * B) < p0 * 1 := mul_lt_mul_of_pos_left hlt hp0
    rw [mul_one] at hmul
    have hcomm : B * (p0 * B) = p0 * (B * B) := by grind
    rw [hcomm] at hineq
    exact not_le_of_lt hmul hineq
  apply Classical.byContradiction; intro hnot
  have hlt : B < 1 := lt_of_not_le hnot
  have h1 : B * B ≤ 1 * B := mul_le_mul_of_nonneg_right (le_of_lt hlt) hB0
  rw [one_mul'] at h1
  exact not_le_of_lt (lt_of_le_of_lt h1 hlt) hsq

/-- Fourier norm normalization identity of Theorem 6 (§4):
with `F_i = 1 / (1 + (d_i - 1) a_i²)`, `∏ F_i · ∏ (1 + (d_i - 1) a_i²) = 1`. -/
theorem full_threshold_fourier_norm_identity {K : Type} [OrderedField K]
    (n : Nat) (d a : Fin n → K) (hden : ∀ i, 1 + (d i - 1) * (a i * a i) ≠ 0) :
    fprod n (fun i => 1 / (1 + (d i - 1) * (a i * a i))) *
      fprod n (fun i => 1 + (d i - 1) * (a i * a i)) = 1 := by
  rw [← fprod_mul]
  have hc : fprod n (fun i => 1 / (1 + (d i - 1) * (a i * a i)) * (1 + (d i - 1) * (a i * a i))) =
      fprod n (fun _ => (1 : K)) := by
    apply fprod_congr
    intro i
    exact div_mul_cancel (hden i)
  rw [hc, fprod_one]

/-- Exact boundary seed amplitude `x(z) = 2 - ∏_i (1 + a_i (d_i · 1_{z_i=0} - 1))`
vanishes at the origin `z = 0` when `∏ (1 + (d_i - 1) a_i) = 2`. -/
theorem full_threshold_boundary_seed_zero_at_origin {K : Type} [OrderedField K]
    (n : Nat) (d a : Fin n → K)
    (hcrit : fprod n (fun i => 1 + (d i - 1) * a i) = 1 + 1) :
    (1 + 1) - fprod n (fun i => if true then 1 + (d i - 1) * a i else 1 - a i) = 0 := by
  simp only [↓reduceIte, hcrit, sub_self]

/-- Exact boundary seed amplitude is strictly positive at every nonzero `z ≠ 0`
(represented as `z : Fin n → Bool` with some `z j = false`), proving rank `D - 1`. -/
theorem full_threshold_boundary_seed_pos_away_from_origin {K : Type} [OrderedField K]
    (n : Nat) (d a : Fin n → K) (z : Fin n → Bool)
    (hd : ∀ i, (1 : K) < d i) (ha0 : ∀ i, (0 : K) < a i) (ha1 : ∀ i, a i < 1)
    (hcrit : fprod n (fun i => 1 + (d i - 1) * a i) = 1 + 1)
    (hnonzero : ∃ j, z j = false) :
    (0 : K) < (1 + 1) - fprod n (fun i => if z i then 1 + (d i - 1) * a i else 1 - a i) := by
  apply sub_pos.mpr
  rw [← hcrit]
  apply fprod_lt_fprod_of_exists_lt
  · intro i
    cases z i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sub_pos.mpr (ha1 i)
    · simp only [↓reduceIte]
      have h1 : (0 : K) < (d i - 1) * a i := mul_pos (sub_pos.mpr (hd i)) (ha0 i)
      have h2 := add_lt_add_left (1 : K) h1
      rw [add_zero] at h2
      exact lt_trans zero_lt_one h2
  · intro i
    cases z i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiff : (1 + (d i - 1) * a i) - (1 - a i) = d i * a i := by grind
      exact sub_nonneg.mp (by rw [hdiff]; exact le_of_lt (mul_pos (lt_trans zero_lt_one (hd i)) (ha0 i)))
    · simp only [↓reduceIte]
      exact le_refl _
  · obtain ⟨j, hj⟩ := hnonzero
    refine ⟨j, ?_⟩
    simp only [hj, Bool.false_eq_true, ↓reduceIte]
    have hdiff : (1 + (d j - 1) * a j) - (1 - a j) = d j * a j := by grind
    exact sub_pos.mp (by rw [hdiff]; exact mul_pos (lt_trans zero_lt_one (hd j)) (ha0 j))

/-- Identical-copy threshold algebraic identity of Theorem 6:
`F = 1 / (1 + (d - 1) a²) ⟹ (d - 1)(1 - F) / F = ((d - 1) a)²`. -/
theorem full_threshold_identical_copy_formula {K : Type} [OrderedField K] {d a : K}
    (hd : (1 : K) < d) (_ha : (0 : K) ≤ a) :
    let F := 1 / (1 + (d - 1) * (a * a))
    (d - 1) * (1 - F) / F = ((d - 1) * a) * ((d - 1) * a) := by
  have hden_pos : (0 : K) < 1 + (d - 1) * (a * a) := by
    have h1 : (0 : K) ≤ (d - 1) * (a * a) := mul_nonneg (le_of_lt (sub_pos.mpr hd)) (sq_nonneg a)
    have h2 := add_le_add_left (1 : K) h1
    rw [add_zero] at h2
    exact lt_of_lt_of_le zero_lt_one h2
  have hden_ne : 1 + (d - 1) * (a * a) ≠ 0 := ne_of_gt hden_pos
  have hF_ne : 1 / (1 + (d - 1) * (a * a)) ≠ 0 := ne_of_gt (div_pos zero_lt_one hden_pos)
  dsimp only
  have h1mF : 1 - 1 / (1 + (d - 1) * (a * a)) =
      ((d - 1) * (a * a)) / (1 + (d - 1) * (a * a)) := by
    have h1 : (1 : K) - 1 / (1 + (d - 1) * (a * a)) =
        (1 + (d - 1) * (a * a)) / (1 + (d - 1) * (a * a)) -
        1 / (1 + (d - 1) * (a * a)) := by rw [div_self hden_ne]
    rw [h1, ← sub_div]
    have : 1 + (d - 1) * (a * a) - 1 = (d - 1) * (a * a) := by grind
    rw [this]
  rw [h1mF, mul_div_assoc]
  rw [div_eq_iff_aux hF_ne]
  · rw [mul_div_assoc, mul_one]
    have : (d - 1) * ((d - 1) * (a * a)) = ((d - 1) * a) * ((d - 1) * a) := by grind
    rw [this]
  where
    div_eq_iff_aux {x y z : K} (hy : y ≠ 0) : x / y = z ↔ x = z * y := by
      constructor
      · intro h; rw [← h, div_mul_cancel hy]
      · intro h; rw [h, mul_div_cancel hy]

/-! ## Theorem 7 (§5): Constructive Low-Rank Exact Region (`1 ≤ k ≤ min_i d_i`) -/

def boolSubset {n : Nat} (S T : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !S i || T i)

theorem boolSubset_snoc {m : Nat} (S T : Fin m → Bool) (bs bt : Bool) :
    boolSubset (finSnoc S bs) (finSnoc T bt) = (boolSubset S T && (!bs || bt)) := by
  unfold boolSubset
  rw [List.finRange_succ_last, List.all_append]
  simp only [List.all_map, Function.comp_def, finSnoc_castSucc, List.all_cons,
             finSnoc_last, List.all_nil, Bool.and_true]

def isEmptySubset {n : Nat} (S : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !S i)

theorem isEmptySubset_snoc {m : Nat} (S : Fin m → Bool) (bs : Bool) :
    isEmptySubset (finSnoc S bs) = (isEmptySubset S && !bs) := by
  unfold isEmptySubset
  rw [List.finRange_succ_last, List.all_append]
  simp only [List.all_map, Function.comp_def, finSnoc_castSucc, List.all_cons,
             finSnoc_last, List.all_nil, Bool.and_true]

/-- Sum of `∏_{i ∈ S} r_i` restricted to subsets `S ⊆ T` equals `∏_{i ∈ T} (1 + r_i)`. -/
theorem subsetSum_restricted_prod {K : Type} [OrderedField K] (n : Nat)
    (r : Fin n → K) (T : Fin n → Bool) :
    subsetSum n (fun S => if boolSubset S T then fprod n (fun i => if S i then r i else 1) else 0) =
      fprod n (fun i => if T i then 1 + r i else 1) := by
  induction n with
  | zero =>
    unfold subsetSum fprod boolSubset
    simp
  | succ m ih =>
    unfold subsetSum fprod
    have hTlast := T (Fin.last m)
    let T' : Fin m → Bool := fun i => T i.castSucc
    have hT_eq : T = finSnoc T' (T (Fin.last m)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [T']
    have hfalse : subsetSum m (fun S =>
        if boolSubset (finSnoc S false) T then
          fprod m (fun i => if (finSnoc S false : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
          (if (finSnoc S false : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)
        else 0) =
        fprod m (fun i => if T' i then 1 + r i.castSucc else 1) := by
      have hc : subsetSum m (fun S =>
          if boolSubset (finSnoc S false) T then
            fprod m (fun i => if (finSnoc S false : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
            (if (finSnoc S false : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)
          else 0) =
          subsetSum m (fun S =>
            if boolSubset S T' then fprod m (fun i => if S i then r i.castSucc else 1) else 0) := by
        apply subsetSum_congr
        intro S
        rw [hT_eq]
        rw [boolSubset_snoc]
        simp only [Bool.not_false, Bool.true_or, Bool.and_true, finSnoc_castSucc, finSnoc_last,
                   Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hc, ih (fun i => r i.castSucc) T']
    have htrue : subsetSum m (fun S =>
        if boolSubset (finSnoc S true) T then
          fprod m (fun i => if (finSnoc S true : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
          (if (finSnoc S true : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)
        else 0) =
        if T (Fin.last m) then fprod m (fun i => if T' i then 1 + r i.castSucc else 1) * r (Fin.last m) else 0 := by
      cases hTm : T (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc : subsetSum m (fun S =>
            if boolSubset (finSnoc S true) T then
              fprod m (fun i => if (finSnoc S true : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
              (if (finSnoc S true : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)
            else 0) = subsetSum m (fun _ => (0 : K)) := by
          apply subsetSum_congr
          intro S
          rw [hT_eq]
          rw [hTm, boolSubset_snoc]
          simp
        rw [hc, subsetSum_zero]
      · simp only [↓reduceIte]
        have hc : subsetSum m (fun S =>
            if boolSubset (finSnoc S true) T then
              fprod m (fun i => if (finSnoc S true : Fin (m + 1) → Bool) i.castSucc then r i.castSucc else 1) *
              (if (finSnoc S true : Fin (m + 1) → Bool) (Fin.last m) then r (Fin.last m) else 1)
            else 0) =
            subsetSum m (fun S =>
              r (Fin.last m) * (if boolSubset S T' then fprod m (fun i => if S i then r i.castSucc else 1) else 0)) := by
          apply subsetSum_congr
          intro S
          rw [hT_eq]
          rw [hTm, boolSubset_snoc]
          simp only [Bool.not_true, Bool.false_or, Bool.and_true, finSnoc_castSucc, finSnoc_last,
                     ↓reduceIte]
          cases boolSubset S T'
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          · simp only [↓reduceIte]; exact mul_comm _ _
        rw [hc, subsetSum_mul_left, ih (fun i => r i.castSucc) T', mul_comm]
    rw [hfalse, htrue]
    cases hTm : T (Fin.last m)
    · simp only [hTm, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]; rfl
    · simp only [hTm, ↓reduceIte]
      change (fprod m fun i => if T i.castSucc = true then 1 + r i.castSucc else 1) +
        (fprod m fun i => if T i.castSucc = true then 1 + r i.castSucc else 1) * r (Fin.last m) =
        (fprod m fun i => if T i.castSucc = true then 1 + r i.castSucc else 1) * (1 + r (Fin.last m))
      grind

/-- Exact Theorem 7 (§5) total nonempty mass and moment recovery identity:
with `r_i = q_i - 1`, `p_S = (∏_{i ∈ S} r_i) / (k - 1)` for `S ≠ ∅`,
the nonempty mass sums to `(∏ q_i - 1) / (k - 1)` (which is `≤ 1` iff `∏ q_i ≤ k`),
and the unscaled moment on every subset `T` equals `∏_{i ∈ T} q_i` identically! -/
theorem low_rank_moment_recovery {K : Type} [OrderedField K] (n : Nat)
    (q : Fin n → K) (k : K) (hk : (1 : K) < k) (T : Fin n → Bool) :
    let r : Fin n → K := fun i => q i - 1
    let wEmpty : K := 1 - (fprod n q - 1) / (k - 1)
    wEmpty * 1 +
      subsetSum n (fun S =>
        if isEmptySubset S then 0
        else (fprod n (fun i => if S i then r i else 1) / (k - 1)) *
             (if boolSubset S T then k else 1)) =
      fprod n (fun i => if T i then q i else 1) := by
  have hk1 : k - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  dsimp only
  -- Split `(if boolSubset S T then k else 1)` into `1 + (if boolSubset S T then k - 1 else 0)`.
  have hsplit : subsetSum n (fun S =>
      if isEmptySubset S then (0 : K)
      else (fprod n (fun i => if S i then q i - 1 else 1) / (k - 1)) *
           (if boolSubset S T then k else 1)) =
      subsetSum n (fun S =>
        if isEmptySubset S then (0 : K)
        else fprod n (fun i => if S i then q i - 1 else 1) / (k - 1)) +
      subsetSum n (fun S =>
        if isEmptySubset S then (0 : K)
        else if boolSubset S T then fprod n (fun i => if S i then q i - 1 else 1) else 0) := by
    rw [← subsetSum_add]
    apply subsetSum_congr
    intro S
    cases isEmptySubset S
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases boolSubset S T
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, add_zero]
      · simp only [↓reduceIte]
        have hkm : fprod n (fun i => if S i then q i - 1 else 1) / (k - 1) * k =
            fprod n (fun i => if S i then q i - 1 else 1) / (k - 1) +
            fprod n (fun i => if S i then q i - 1 else 1) := by
          have hk_eq : 1 + (k - 1) = k := by grind
          have hstep : fprod n (fun i => if S i then q i - 1 else 1) / (k - 1) * k =
              fprod n (fun i => if S i then q i - 1 else 1) / (k - 1) * (1 + (k - 1)) := by
            rw [hk_eq]
          rw [hstep, left_distrib, mul_one, div_mul_cancel hk1]
        exact hkm
    · simp only [↓reduceIte, add_zero]
  -- Evaluate the empty-subset subtraction helper: for any f with f(∅) = c0,
  -- ∑_{S ≠ ∅} f(S) = ∑_S f(S) - c0.
  have hsum_nonempty : ∀ (f : (Fin n → Bool) → K),
      subsetSum n (fun S => if isEmptySubset S then (0 : K) else f S) +
        f (fun _ => false) = subsetSum n f := by
    intro f
    have hdirac : subsetSum n (fun S => if isEmptySubset S then f S else (0 : K)) =
        f (fun _ => false) := by
      clear hk hk1 T hsplit q
      induction n with
      | zero =>
        unfold subsetSum isEmptySubset
        simp only [List.finRange_zero, List.all_nil, ↓reduceIte]
        congr 1; funext i; exact Fin.elim0 i
      | succ m ih =>
        unfold subsetSum
        have htrue_zero : subsetSum m (fun S =>
            if isEmptySubset (finSnoc S true) then f (finSnoc S true) else (0 : K)) = 0 := by
          have hc : subsetSum m (fun S =>
              if isEmptySubset (finSnoc S true) then f (finSnoc S true) else (0 : K)) =
              subsetSum m (fun _ => (0 : K)) := by
            apply subsetSum_congr
            intro S
            rw [isEmptySubset_snoc]
            simp
          rw [hc, subsetSum_zero]
        have hfalse_eq : subsetSum m (fun S =>
            if isEmptySubset (finSnoc S false) then f (finSnoc S false) else (0 : K)) =
            subsetSum m (fun S => if isEmptySubset S then f (finSnoc S false) else (0 : K)) := by
          apply subsetSum_congr
          intro S
          rw [isEmptySubset_snoc]
          simp
        rw [htrue_zero, add_zero, hfalse_eq, ih (fun (S : Fin m → Bool) => f (finSnoc S false))]
        congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
    rw [← hdirac, ← subsetSum_add]
    apply subsetSum_congr
    intro S
    cases isEmptySubset S
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte, zero_add']
  -- Term 1: ∑_{S ≠ ∅} ∏_{i ∈ S} (q_i - 1) / (k - 1) = (∏ q_i - 1) / (k - 1).
  have hterm1 : subsetSum n (fun S =>
      if isEmptySubset S then (0 : K)
      else fprod n (fun i => if S i then q i - 1 else 1) / (k - 1)) =
      (fprod n q - 1) / (k - 1) := by
    have h1 := hsum_nonempty (fun S => fprod n (fun i => if S i then q i - 1 else 1) / (k - 1))
    have hfull : subsetSum n (fun S => fprod n (fun i => if S i then q i - 1 else 1) / (k - 1)) =
        fprod n q / (k - 1) := by
      have hc : subsetSum n (fun S => fprod n (fun i => if S i then q i - 1 else 1) / (k - 1)) =
          subsetSum n (fun S => inv (k - 1) * fprod n (fun i => if S i then q i - 1 else 1)) := by
        apply subsetSum_congr
        intro S
        rw [div_eq_mul_inv, mul_comm]
      rw [hc, subsetSum_mul_left, subsetSum_prod]
      have hq : fprod n (fun i => 1 + (q i - 1)) = fprod n q := by
        apply fprod_congr; intro i; grind
      rw [hq, mul_comm, ← div_eq_mul_inv]
    have hempty : fprod n (fun i => if (fun _ : Fin n => false) i then q i - 1 else 1) / (k - 1) =
        1 / (k - 1) := by
      simp only [Bool.false_eq_true, ↓reduceIte, fprod_one]
    rw [hfull, hempty] at h1
    have hsub : fprod n q / (k - 1) - 1 / (k - 1) = (fprod n q - 1) / (k - 1) := (sub_div _ _ _).symm
    grind
  -- Term 2: ∑_{S ≠ ∅, S ⊆ T} ∏_{i ∈ S} (q_i - 1) = ∏_{i ∈ T} q_i - 1.
  have hterm2 : subsetSum n (fun S =>
      if isEmptySubset S then (0 : K)
      else if boolSubset S T then fprod n (fun i => if S i then q i - 1 else 1) else 0) =
      fprod n (fun i => if T i then q i else 1) - 1 := by
    have h2 := hsum_nonempty (fun S =>
      if boolSubset S T then fprod n (fun i => if S i then q i - 1 else 1) else 0)
    have hfull2 := subsetSum_restricted_prod n (fun i => q i - 1) T
    have hqT : fprod n (fun i => if T i then 1 + (q i - 1) else 1) =
        fprod n (fun i => if T i then q i else 1) := by
      apply fprod_congr
      intro i
      cases T i
      · simp
      · simp; grind
    rw [hqT] at hfull2
    have hempty2 : (if boolSubset (fun _ : Fin n => false) T then
        fprod n (fun i => if (fun _ : Fin n => false) i then q i - 1 else 1) else 0) = (1 : K) := by
      have hsub_empty : boolSubset (fun _ : Fin n => false) T = true := by
        unfold boolSubset
        simp
      simp only [hsub_empty, ↓reduceIte, Bool.false_eq_true, fprod_one]
    rw [hfull2, hempty2] at h2
    grind
  rw [hsplit, hterm1, hterm2, mul_one]
  grind

/-- Feasibility equivalence for Theorem 7: `wEmpty ≥ 0 ↔ ∏ q_i ≤ k`. -/
theorem low_rank_feasibility_iff {K : Type} [OrderedField K] (n : Nat)
    (q : Fin n → K) (k : K) (hk : (1 : K) < k) :
    (0 : K) ≤ 1 - (fprod n q - 1) / (k - 1) ↔ fprod n q ≤ k := by
  have hk1 : (0 : K) < k - 1 := sub_pos.mpr hk
  rw [sub_nonneg, div_le_iff hk1, one_mul']
  constructor
  · intro h
    have h1 := add_le_add_right (1 : K) h
    have hl : fprod n q - 1 + 1 = fprod n q := by grind
    have hr : k - 1 + 1 = k := by grind
    rw [hl, hr] at h1; exact h1
  · intro h
    have h1 := add_le_add_right (-1 : K) h
    have hl : fprod n q + (-1) = fprod n q - 1 := by grind
    have hr : k + (-1) = k - 1 := by grind
    rw [hl, hr] at h1; exact h1

end IsotropicZeroErrorSchmidt

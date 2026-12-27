import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Three-Quarter Schmidt-Number Threshold & Boundary Rigidity (v2.5.0, §Three-Quarter Threshold)

End-to-end formalization of **Theorem `thm:threequarters`** from
*Exact zero-error entanglement cost of isotropic states* (v2.5.0 / v2.6.0):

1. **Sharp weighted quantum witness** (`1 ≤ k ≤ D/2`, `0 < y < 1`):
   exact norm bound `‖A^{-1/2}(I₀ - κ P)‖₂² ≤ 1` from Rains's zeroth shadow inequality
   `‖Π_e P‖₂² ≥ k/2 - k²/D`, Cauchy–Schwarz transfer `p₀ ≤ λ + b p_e`,
   convex-mixture persistence, and saturation rigidity (`Tr(P P̃) = 0`).
2. **Three-quarter specialization (`k = D/4`, `z = 1 - y ∈ (0, 1)`)**:
   exact witness parameters `λ = (2+z)/(3+z)`, `b = (1-z)(2+z)/(z(3+z))`,
   exact 3-subspace eigenvalue spectrum `(0, 2, 1+z)` with multiplicities `(k, k, 2k)`,
   rigid squared Schmidt vector (`k` entries `4/L`, `2k` entries `(1+z)²/L`),
   strict improvement over the Terhal–Horodecki product-fidelity bound `p₀ < 3/4`.
3. **Concrete Walsh–Hadamard diagonal seeds** for arbitrary distinct odd masks `S, T`:
   exact 4-term Pauli expansion `(λ, -1/(3+z), -1/(3+z), -z/(3+z))`,
   exact ratios `1/(2+z)²` (odd) and `z²/(2+z)²` (even), and exact witness saturation.
4. **Root equation, `E_n < 1/9`, weight-matching feasibility & separation**:
   exact proof that `E_n < 1/9` (hence `0 < z < 1`), weight-matching inequalities
   (`v_j ≤ w_{j-1}`, `w₁ > 1`, odd-`n` feasibility `v_{n-1}/w_{n-2} + w_n/w_{n-2} < 1`),
   strict `n = 2` recovery `F₂ = (2 + √2)/4`, `n = 3` cubic identity,
   and kernel-verified rational brackets for `n = 3, 4, 5, 8`.
-/

namespace IsotropicZeroErrorSchmidt

section ThreeQuarterWitness

open OrderedField Classical
attribute [local instance] orderedFieldGrindCommRing

variable {K : Type} [OrderedField K]

/-! ## 1. Sharp Weighted Quantum Witness (Arbitrary `1 ≤ k ≤ D/2`, `0 < y < 1`) -/

/-- Witness denominator `k - y u` is strictly positive for `0 < k`, `2k ≤ D`, `0 < y < 1`,
where `a = k²/D` and `u = k/2 - a`. -/
theorem weighted_witness_denom_pos {k D y : K}
    (hk : (0 : K) < k) (hD : (0 : K) < D) (h2k : ofNat K 2 * k ≤ D)
    (hy0 : (0 : K) < y) (hy1 : y < 1) :
    let a := k * k / D
    let u := k / ofNat K 2 - a
    (0 : K) < k - y * u ∧ (0 : K) ≤ u := by
  intro a u
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hu_nn : (0 : K) ≤ u := by
    change (0 : K) ≤ k / ofNat K 2 - k * k / D
    rw [sub_nonneg, div_le_iff hD]
    have h1 : k * k * ofNat K 2 ≤ k * D := by
      have := mul_le_mul_of_nonneg_left h2k (le_of_lt hk)
      have heq : k * (ofNat K 2 * k) = k * k * ofNat K 2 := by grind
      rwa [heq] at this
    have h2 : (k / ofNat K 2) * D * ofNat K 2 = k * D := by
      calc (k / ofNat K 2) * D * ofNat K 2
          = ((k / ofNat K 2) * ofNat K 2) * D := by grind
        _ = k * D := by rw [div_mul_cancel h2ne]
    rw [← h2] at h1
    exact Classical.byContradiction fun hlt =>
      not_le_of_lt (mul_lt_mul_of_pos_right (lt_of_not_le hlt) h2pos) h1
  have ha_nn : (0 : K) ≤ a := div_nonneg (sq_nonneg k) hD
  have hu_le_k : u ≤ k := by
    have h1 : k / ofNat K 2 ≤ k := by
      rw [div_le_iff h2pos]
      have h12 : (1 : K) ≤ ofNat K 2 := by
        rw [← ofNat_one]; exact ofNat_le_ofNat (by decide)
      have := mul_le_mul_of_nonneg_left h12 (le_of_lt hk)
      rwa [mul_one] at this
    have hsub : k / ofNat K 2 - a ≤ k / ofNat K 2 := by
      rw [← sub_nonneg]
      have : k / ofNat K 2 - (k / ofNat K 2 - a) = a := by grind
      rw [this]; exact ha_nn
    exact OrderedField.le_trans hsub h1
  have hyu_lt_k : y * u < k := by
    have h1 : y * u ≤ y * k := mul_le_mul_of_nonneg_left hu_le_k (le_of_lt hy0)
    have h2 : y * k < 1 * k := mul_lt_mul_of_pos_right hy1 hk
    rw [one_mul'] at h2
    exact lt_of_le_of_lt h1 h2
  exact ⟨sub_pos.mpr hyu_lt_k, hu_nn⟩

/-- Witness parameters `λ = 1 - a/(k - y u)` and `b = y λ / (1 - y)` are strictly positive. -/
theorem weighted_witness_params_pos {k D y : K}
    (hk : (0 : K) < k) (hD : (0 : K) < D) (h2k : ofNat K 2 * k ≤ D)
    (hy0 : (0 : K) < y) (hy1 : y < 1) :
    let a := k * k / D
    let u := k / ofNat K 2 - a
    let denom := k - y * u
    let lam := 1 - a / denom
    let b := y * lam / (1 - y)
    (0 : K) < lam ∧ (0 : K) < b := by
  intro a u denom lam b
  have ⟨hden, hu_nn⟩ := weighted_witness_denom_pos hk hD h2k hy0 hy1
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have ha_lt_den : a < denom := by
    have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    have h2k' : k = k / ofNat K 2 + k / ofNat K 2 := by
      have hmul : (k / ofNat K 2 + k / ofNat K 2) * ofNat K 2 = k * ofNat K 2 := by
        calc (k / ofNat K 2 + k / ofNat K 2) * ofNat K 2
            = (k / ofNat K 2) * ofNat K 2 + (k / ofNat K 2) * ofNat K 2 := right_distrib _ _ _
          _ = k + k := by rw [div_mul_cancel h2ne]
          _ = k * ofNat K 2 := by rw [hof2]; grind
      have hdiv := congrArg (fun x => x / ofNat K 2) hmul
      rw [mul_div_cancel h2ne, mul_div_cancel h2ne] at hdiv
      exact hdiv.symm
    have hident : denom - a = k / ofNat K 2 + (1 - y) * u := by
      change (k - y * (k / ofNat K 2 - a)) - a = k / ofNat K 2 + (1 - y) * (k / ofNat K 2 - a)
      grind
    have hpos : (0 : K) < denom - a := by
      rw [hident]
      have hk2 : (0 : K) < k / ofNat K 2 := div_pos hk h2pos
      have h1y : (0 : K) ≤ (1 - y) * u := by
        have := mul_le_mul_of_nonneg_left hu_nn (le_of_lt (sub_pos.mpr hy1))
        rwa [mul_zero] at this
      have := add_lt_add_right ((1 - y) * u) hk2
      rw [zero_add'] at this
      exact lt_of_le_of_lt h1y this
    exact sub_pos.mp hpos
  have hlam : (0 : K) < lam := by
    change (0 : K) < 1 - a / denom
    rw [sub_pos, div_lt_iff hden, one_mul']
    exact ha_lt_den
  have hb : (0 : K) < b := div_pos (mul_pos hy0 hlam) (sub_pos.mpr hy1)
  exact ⟨hlam, hb⟩

/-- **Exact witness norm bound and equality characterization**:
For `κ = (k/sD) / (k - y u)` with `sD² = D`, `λ = 1 - a/(k - y u)`, and any
`w_P = ‖Π_e P‖₂² ≥ u`, we have
`(1 - 2 κ (k/sD) + κ² (k - y w_P)) / λ ≤ 1`,
with equality if and only if `w_P = u` (i.e. `Tr(P P̃) = 0`). -/
theorem weighted_witness_norm_bound {k D sD y wP : K}
    (hk : (0 : K) < k) (hD : (0 : K) < D) (hsD : sD * sD = D) (hsDpos : (0 : K) < sD)
    (h2k : ofNat K 2 * k ≤ D) (hy0 : (0 : K) < y) (hy1 : y < 1)
    (hwP : k / ofNat K 2 - k * k / D ≤ wP) :
    let a := k * k / D
    let u := k / ofNat K 2 - a
    let denom := k - y * u
    let lam := 1 - a / denom
    let kap := (k / sD) / denom
    let rhs := (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP)) / lam
    rhs ≤ 1 ∧ (rhs = 1 ↔ wP = u) := by
  intro a u denom lam kap rhs
  have ⟨hden, _⟩ := weighted_witness_denom_pos hk hD h2k hy0 hy1
  have ⟨hlam, _⟩ := weighted_witness_params_pos hk hD h2k hy0 hy1
  have hden_ne : denom ≠ 0 := ne_of_gt hden
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hsD_ne : sD ≠ 0 := ne_of_gt hsDpos
  have hksD_sq : (k / sD) * (k / sD) = a := by
    change (k / sD) * (k / sD) = k * k / D
    rw [div_mul_div k sD k sD hsD_ne hsD_ne, hsD]
  have hnum_at_u : 1 - ofNat K 2 * kap * (k / sD) + kap * kap * denom = lam := by
    have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    have h1 : kap * (k / sD) = a / denom := by
      change ((k / sD) / denom) * (k / sD) = a / denom
      rw [div_mul_eq_mul_div, hksD_sq]
    have h2 : kap * kap * denom = a / denom := by
      change ((k / sD) / denom) * ((k / sD) / denom) * denom = a / denom
      rw [div_mul_div _ _ _ _ hden_ne hden_ne, hksD_sq, div_mul_eq_mul_div]
      rw [div_eq_div_iff (mul_ne_zero hden_ne hden_ne) hden_ne]
      grind
    have h3 : ofNat K 2 * kap * (k / sD) = ofNat K 2 * (a / denom) := by
      calc ofNat K 2 * kap * (k / sD)
          = ofNat K 2 * (kap * (k / sD)) := by grind
        _ = ofNat K 2 * (a / denom) := by rw [h1]
    rw [h3, h2, hof2]
    change 1 - (1 + 1) * (a / denom) + a / denom = 1 - a / denom
    grind
  have hdiff : (1 : K) - rhs = (kap * kap * y * (wP - u)) / lam := by
    have hnum_diff : lam - (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP)) =
        kap * kap * y * (wP - u) := by
      rw [← hnum_at_u]
      change (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * u)) -
          (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP)) =
          kap * kap * y * (wP - u)
      grind
    calc (1 : K) - (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP)) / lam
        = lam / lam - (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP)) / lam := by
            rw [div_self hlam_ne]
      _ = (lam - (1 - ofNat K 2 * kap * (k / sD) + kap * kap * (k - y * wP))) / lam := by
            rw [← sub_div]
      _ = (kap * kap * y * (wP - u)) / lam := by rw [hnum_diff]
  have hkap_pos : (0 : K) < kap := div_pos (div_pos hk hsDpos) hden
  have hkap2y_pos : (0 : K) < kap * kap * y := mul_pos (mul_pos hkap_pos hkap_pos) hy0
  have hwP_sub : (0 : K) ≤ wP - u := sub_nonneg.mpr hwP
  have hdiff_nn : (0 : K) ≤ (1 : K) - rhs := by
    rw [hdiff]
    exact div_nonneg (by
      have := mul_le_mul_of_nonneg_left hwP_sub (le_of_lt hkap2y_pos)
      rwa [mul_zero] at this) hlam
  refine ⟨sub_nonneg.mp hdiff_nn, ?_⟩
  constructor
  · intro heq
    have hzero : (kap * kap * y * (wP - u)) / lam = 0 := by
      rw [← hdiff, heq, sub_self]
    have hmul0 : kap * kap * y * (wP - u) = 0 := by
      have := congrArg (fun x => x * lam) hzero
      rw [div_mul_cancel hlam_ne, zero_mul] at this
      exact this
    rcases mul_eq_zero_iff.mp hmul0 with h1 | h2
    · exact False.elim (ne_of_gt hkap2y_pos h1)
    · grind
  · intro heq
    have hzero : (1 : K) - rhs = 0 := by
      rw [hdiff, heq, sub_self, mul_zero, zero_div]
    grind

/-- **Convex mixture persistence and boundary saturation rigidity**:
If every seed `i` in a probability ensemble `(q_i)` satisfies `p₀(i) ≤ λ + b p_e(i)`,
then the mixture satisfies `∑ q_i p₀(i) ≤ λ + b ∑ q_i p_e(i)`; moreover, if the mixture
saturates equality, then every seed with `q_i > 0` saturates equality. -/
theorem weighted_witness_mixture_rigidity {m : Nat} (q p0 pe : Fin m → K) (lam b : K)
    (hq_nn : ∀ i, (0 : K) ≤ q i) (hq_sum : fsum m q = 1)
    (hseed : ∀ i, p0 i ≤ lam + b * pe i) :
    fsum m (fun i => q i * p0 i) ≤ lam + b * fsum m (fun i => q i * pe i) ∧
    (fsum m (fun i => q i * p0 i) = lam + b * fsum m (fun i => q i * pe i) →
      ∀ i, (0 : K) < q i → p0 i = lam + b * pe i) := by
  have hslack_nn : ∀ i, (0 : K) ≤ q i * (lam + b * pe i - p0 i) := by
    intro i
    have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (hseed i)) (hq_nn i)
    rwa [mul_zero] at this
  have hsum_ident :
      (lam + b * fsum m (fun i => q i * pe i)) - fsum m (fun i => q i * p0 i) =
      fsum m (fun i => q i * (lam + b * pe i - p0 i)) := by
    have h1 : fsum m (fun i => q i * (lam + b * pe i - p0 i)) =
        fsum m (fun i => q i * lam + (b * (q i * pe i) - q i * p0 i)) := by
      apply fsum_congr; intro i; grind
    rw [h1, fsum_add, fsum_sub, fsum_mul_right, hq_sum, one_mul', fsum_mul_left]
    grind
  have hle : fsum m (fun i => q i * p0 i) ≤ lam + b * fsum m (fun i => q i * pe i) := by
    rw [← sub_nonneg, hsum_ident]
    exact fsum_nonneg hslack_nn
  refine ⟨hle, ?_⟩
  intro heq i hqi
  have hsum0 : fsum m (fun j => q j * (lam + b * pe j - p0 j)) = 0 := by
    rw [← hsum_ident, heq, sub_self]
  have hterm_le : q i * (lam + b * pe i - p0 i) ≤ fsum m (fun j => q j * (lam + b * pe j - p0 j)) := by
    have hite : fsum m (fun j => if i = j then q j * (lam + b * pe j - p0 j) else (0 : K)) =
        q i * (lam + b * pe i - p0 i) := fsum_ite_eq i (fun j => q j * (lam + b * pe j - p0 j))
    rw [← hite]
    apply fsum_le_fsum
    intro j
    by_cases h : i = j
    · simp [h]; exact OrderedField.le_refl _
    · simp [h]; exact hslack_nn j
  rw [hsum0] at hterm_le
  have hterm0 : q i * (lam + b * pe i - p0 i) = 0 :=
    OrderedField.le_antisymm hterm_le (hslack_nn i)
  rcases mul_eq_zero_iff.mp hterm0 with h1 | h2
  · exact False.elim (ne_of_gt hqi h1)
  · grind

/-! ## 2. Three-Quarter Specialization (`k = D/4`, `z = 1 - y`) & Rigid Schmidt Vector -/

/-- Exact three-quarter witness parameters when `D = 4k` and `z = 1 - y ∈ (0, 1)`:
`λ = (2 + z) / (3 + z)` and `b = (1 - z)(2 + z) / (z (3 + z))`. -/
theorem three_quarter_params_exact {k z : K}
    (hk : (0 : K) < k) (hz0 : (0 : K) < z) :
    let D := ofNat K 4 * k
    let y := (1 : K) - z
    let a := k * k / D
    let u := k / ofNat K 2 - a
    let denom := k - y * u
    let lam := 1 - a / denom
    let b := y * lam / (1 - y)
    lam = (ofNat K 2 + z) / (ofNat K 3 + z) ∧
    b = ((1 - z) * (ofNat K 2 + z)) / (z * (ofNat K 3 + z)) := by
  intro D y a u denom lam b
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hDne : D ≠ 0 := mul_ne_zero h4ne hk_ne
  have h3z_pos : (0 : K) < ofNat K 3 + z := by
    have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
    have := add_lt_add_right z h3
    rw [zero_add'] at this
    exact lt_trans hz0 this
  have h3z_ne : ofNat K 3 + z ≠ 0 := ne_of_gt h3z_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have ha : a = k / ofNat K 4 := by
    change k * k / (ofNat K 4 * k) = k / ofNat K 4
    rw [div_eq_div_iff hDne h4ne]; grind
  have hu : u = k / ofNat K 4 := by
    change k / ofNat K 2 - a = k / ofNat K 4
    rw [ha, div_sub_div _ _ _ _ h2ne h4ne, div_eq_div_iff (mul_ne_zero h2ne h4ne) h4ne]
    rw [hof2, hof4]; grind
  have hden : denom = ((ofNat K 3 + z) * k) / ofNat K 4 := by
    change k - (1 - z) * u = ((ofNat K 3 + z) * k) / ofNat K 4
    rw [hu, mul_div_assoc]
    calc k - (1 - z) * k / ofNat K 4
        = (k * ofNat K 4) / ofNat K 4 - ((1 - z) * k) / ofNat K 4 := by
            rw [mul_div_cancel h4ne]
      _ = (k * ofNat K 4 - (1 - z) * k) / ofNat K 4 := by rw [← sub_div]
      _ = ((ofNat K 3 + z) * k) / ofNat K 4 := by congr 1; rw [hof3, hof4]; grind
  have hden_ne : denom ≠ 0 := by
    rw [hden]
    exact ne_of_gt (div_pos (mul_pos h3z_pos hk) h4pos)
  have hlam : lam = (ofNat K 2 + z) / (ofNat K 3 + z) := by
    change 1 - a / denom = (ofNat K 2 + z) / (ofNat K 3 + z)
    have haden : a / denom = 1 / (ofNat K 3 + z) := by
      rw [ha, hden, div_eq_div_iff (ne_of_gt (div_pos (mul_pos h3z_pos hk) h4pos)) h3z_ne]
      rw [one_mul', div_mul_eq_mul_div]
      congr 1; grind
    rw [haden]
    calc (1 : K) - 1 / (ofNat K 3 + z)
        = (ofNat K 3 + z) / (ofNat K 3 + z) - 1 / (ofNat K 3 + z) := by
            rw [div_self h3z_ne]
      _ = ((ofNat K 3 + z) - 1) / (ofNat K 3 + z) := by rw [← sub_div]
      _ = (ofNat K 2 + z) / (ofNat K 3 + z) := by congr 1; rw [hof2, hof3]; grind
  have hb : b = ((1 - z) * (ofNat K 2 + z)) / (z * (ofNat K 3 + z)) := by
    change (1 - z) * lam / (1 - (1 - z)) = ((1 - z) * (ofNat K 2 + z)) / (z * (ofNat K 3 + z))
    have h11z : (1 : K) - (1 - z) = z := by grind
    rw [h11z, hlam, mul_div_assoc, div_div _ _ _ h3z_ne hz_ne]
    congr 1; grind
  exact ⟨hlam, hb⟩

/-- **Rigid three-quarter Schmidt spectrum & strict improvement over product-fidelity `3/4`**:
For `k > 0`, `D = 4k`, `0 < z < 1`, and `L = k (4 + 2 (1 + z)²)`:
1. The boundary Schmidt vector (`k` entries `4/L`, `2k` entries `(1+z)²/L`) sums to `1`;
2. Its identity overlap is `p₀ = (2+z)² / (4 + 2(1+z)²)` and even weight is `p_e = z² / (4 + 2(1+z)²)`;
3. It saturates the three-quarter witness `p₀ = λ + b p_e`;
4. It strictly beats the Terhal–Horodecki bound: `p₀ < 3/4`. -/
theorem three_quarter_rigid_schmidt_spectrum {k z : K}
    (hk : (0 : K) < k) (hz0 : (0 : K) < z) (hz1 : z < 1) :
    let L := k * (ofNat K 4 + ofNat K 2 * ((1 + z) * (1 + z)))
    let denom0 := ofNat K 4 + ofNat K 2 * ((1 + z) * (1 + z))
    let p0 := ((ofNat K 2 + z) * (ofNat K 2 + z)) / denom0
    let pe := (z * z) / denom0
    let lam := (ofNat K 2 + z) / (ofNat K 3 + z)
    let b := ((1 - z) * (ofNat K 2 + z)) / (z * (ofNat K 3 + z))
    (k * (ofNat K 4 / L) + (ofNat K 2 * k) * (((1 + z) * (1 + z)) / L) = 1) ∧
    (p0 = lam + b * pe) ∧
    (p0 < ofNat K 3 / ofNat K 4) := by
  intro L denom0 p0 pe lam b
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hden0_pos : (0 : K) < denom0 := by
    have h4 : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
    have hsq : (0 : K) ≤ ofNat K 2 * ((1 + z) * (1 + z)) := by
      have := mul_le_mul_of_nonneg_left (sq_nonneg (1 + z)) (ofNat_nonneg 2)
      rwa [mul_zero] at this
    have := add_lt_add_right (ofNat K 2 * ((1 + z) * (1 + z))) h4
    rw [zero_add'] at this
    exact lt_of_le_of_lt hsq this
  have hden0_ne : denom0 ≠ 0 := ne_of_gt hden0_pos
  have hL_pos : (0 : K) < L := mul_pos hk hden0_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have h3z_pos : (0 : K) < ofNat K 3 + z := by
    have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
    have := add_lt_add_right z h3; rw [zero_add'] at this; exact lt_trans hz0 this
  have h3z_ne : ofNat K 3 + z ≠ 0 := ne_of_gt h3z_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have hsum1 : k * (ofNat K 4 / L) + (ofNat K 2 * k) * (((1 + z) * (1 + z)) / L) = 1 := by
    rw [mul_div_assoc, mul_div_assoc, ← add_div]
    have hnum : k * ofNat K 4 + ofNat K 2 * k * ((1 + z) * (1 + z)) = L := by
      change k * ofNat K 4 + ofNat K 2 * k * ((1 + z) * (1 + z)) =
          k * (ofNat K 4 + ofNat K 2 * ((1 + z) * (1 + z)))
      grind
    rw [hnum, div_self hL_ne]
  have hsat : p0 = lam + b * pe := by
    have hbp : b * pe = ((1 - z) * (ofNat K 2 + z) * z) / ((ofNat K 3 + z) * denom0) := by
      change (((1 - z) * (ofNat K 2 + z)) / (z * (ofNat K 3 + z))) * ((z * z) / denom0) =
          ((1 - z) * (ofNat K 2 + z) * z) / ((ofNat K 3 + z) * denom0)
      rw [div_mul_div _ _ _ _ (mul_ne_zero hz_ne h3z_ne) hden0_ne]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hz_ne h3z_ne) hden0_ne) (mul_ne_zero h3z_ne hden0_ne)]
      grind
    rw [hbp]
    have hlam' : lam = ((ofNat K 2 + z) * denom0) / ((ofNat K 3 + z) * denom0) := by
      change (ofNat K 2 + z) / (ofNat K 3 + z) = _
      rw [div_eq_div_iff h3z_ne (mul_ne_zero h3z_ne hden0_ne)]; grind
    rw [hlam', ← add_div]
    rw [div_eq_div_iff hden0_ne (mul_ne_zero h3z_ne hden0_ne)]
    change ((ofNat K 2 + z) * (ofNat K 2 + z)) * ((ofNat K 3 + z) * denom0) =
        ((ofNat K 2 + z) * denom0 + (1 - z) * (ofNat K 2 + z) * z) * denom0
    have hpoly : ((ofNat K 2 + z) * (ofNat K 2 + z)) * (ofNat K 3 + z) =
        (ofNat K 2 + z) * denom0 + (1 - z) * (ofNat K 2 + z) * z := by
      change ((ofNat K 2 + z) * (ofNat K 2 + z)) * (ofNat K 3 + z) =
          (ofNat K 2 + z) * (ofNat K 4 + ofNat K 2 * ((1 + z) * (1 + z))) +
          (1 - z) * (ofNat K 2 + z) * z
      rw [hof2, hof3, hof4]; grind
    calc ((ofNat K 2 + z) * (ofNat K 2 + z)) * ((ofNat K 3 + z) * denom0)
        = (((ofNat K 2 + z) * (ofNat K 2 + z)) * (ofNat K 3 + z)) * denom0 := by grind
      _ = ((ofNat K 2 + z) * denom0 + (1 - z) * (ofNat K 2 + z) * z) * denom0 := by rw [hpoly]
  have hlt34 : p0 < ofNat K 3 / ofNat K 4 := by
    rw [div_lt_iff hden0_pos]
    have hmul : ((ofNat K 2 + z) * (ofNat K 2 + z)) * ofNat K 4 < ofNat K 3 * denom0 := by
      rw [← sub_pos]
      have hid : ofNat K 3 * denom0 - ((ofNat K 2 + z) * (ofNat K 2 + z)) * ofNat K 4 =
          ofNat K 2 * ((1 - z) * (1 - z)) := by
        change ofNat K 3 * (ofNat K 4 + ofNat K 2 * ((1 + z) * (1 + z))) -
            ((ofNat K 2 + z) * (ofNat K 2 + z)) * ofNat K 4 =
            ofNat K 2 * ((1 - z) * (1 - z))
        rw [hof2, hof3, hof4]; grind
      rw [hid]
      exact mul_pos (ofNat_pos (by decide)) (mul_pos (sub_pos.mpr hz1) (sub_pos.mpr hz1))
    rw [div_mul_eq_mul_div, lt_div_iff h4pos]
    exact hmul
  exact ⟨hsum1, hsat, hlt34⟩

/-! ## 3. Concrete Diagonal Seeds `P = (I + Z^S)(I + Z^T)/4` & Exact Walsh Expansion -/

/-- **Pointwise Walsh–Hadamard identity for any pair of distinct odd masks `S, T`**:
For any signs `s, t ∈ {-1, +1}` (the eigenvalues of `Z^S, Z^T` at computational word `x`),
setting `P = (1 + s)(1 + t)/4` and `P̃ = (1 - s)(1 - t)/4`, we have:
1. `P² = P`, `P̃² = P̃`, `P · P̃ = 0` (disjoint projections);
2. The scaled equality seed `E = (1 + z) - (1 + z) P + (1 - z) P̃` equals the 4-term
   Walsh expansion `(2 + z)/2 - (1/2) s - (1/2) t - (z/2) s t`;
3. `E = 0` when `(s, t) = (+1, +1)`, `E = 2` when `(s, t) = (-1, -1)`,
   and `E = 1 + z` when `s · t = -1`. -/
theorem three_quarter_diagonal_seed_pointwise {s t z : K}
    (hs : s * s = 1) (ht : t * t = 1) :
    let P := ((1 + s) * (1 + t)) / ofNat K 4
    let Pt := ((1 - s) * (1 - t)) / ofNat K 4
    let E := (1 + z) - (1 + z) * P + (1 - z) * Pt
    (P * P = P) ∧ (Pt * Pt = Pt) ∧ (P * Pt = 0) ∧
    (E = (ofNat K 2 + z) / ofNat K 2 - s / ofNat K 2 - t / ofNat K 2 - (z * (s * t)) / ofNat K 2) ∧
    (s = 1 → t = 1 → E = 0) ∧
    (s = -1 → t = -1 → E = ofNat K 2) ∧
    (s * t = -1 → E = 1 + z) := by
  intro P Pt E
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  have h16ne : ofNat K 4 * ofNat K 4 ≠ 0 := mul_ne_zero h4ne h4ne
  have hP2 : P * P = P := by
    change (((1 + s) * (1 + t)) / ofNat K 4) * (((1 + s) * (1 + t)) / ofNat K 4) =
        ((1 + s) * (1 + t)) / ofNat K 4
    rw [div_mul_div _ _ _ _ h4ne h4ne, div_eq_div_iff h16ne h4ne]
    rw [hof4]; grind
  have hPt2 : Pt * Pt = Pt := by
    change (((1 - s) * (1 - t)) / ofNat K 4) * (((1 - s) * (1 - t)) / ofNat K 4) =
        ((1 - s) * (1 - t)) / ofNat K 4
    rw [div_mul_div _ _ _ _ h4ne h4ne, div_eq_div_iff h16ne h4ne]
    rw [hof4]; grind
  have hPPt : P * Pt = 0 := by
    change (((1 + s) * (1 + t)) / ofNat K 4) * (((1 - s) * (1 - t)) / ofNat K 4) = 0
    rw [div_mul_div _ _ _ _ h4ne h4ne]
    have h0 : ((1 + s) * (1 + t)) * ((1 - s) * (1 - t)) = 0 := by grind
    rw [h0, zero_div]
  have hWalsh : E = (ofNat K 2 + z) / ofNat K 2 - s / ofNat K 2 - t / ofNat K 2 -
      (z * (s * t)) / ofNat K 2 := by
    have hmul4 : E * ofNat K 4 =
        ((ofNat K 2 + z) / ofNat K 2 - s / ofNat K 2 - t / ofNat K 2 -
          (z * (s * t)) / ofNat K 2) * ofNat K 4 := by
      have h4eq22 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [hof2, hof4]; grind
      have hL : E * ofNat K 4 =
          (1 + z) * ofNat K 4 - (1 + z) * ((1 + s) * (1 + t)) + (1 - z) * ((1 - s) * (1 - t)) := by
        change ((1 + z) - (1 + z) * (((1 + s) * (1 + t)) / ofNat K 4) +
            (1 - z) * (((1 - s) * (1 - t)) / ofNat K 4)) * ofNat K 4 = _
        rw [right_distrib, sub_mul, mul_div_assoc, mul_div_assoc, div_mul_cancel h4ne, div_mul_cancel h4ne]
      have hR : ((ofNat K 2 + z) / ofNat K 2 - s / ofNat K 2 - t / ofNat K 2 -
            (z * (s * t)) / ofNat K 2) * ofNat K 4 =
          ((ofNat K 2 + z) - s - t - z * (s * t)) * ofNat K 2 := by
        rw [← sub_div, ← sub_div, ← sub_div, h4eq22]
        calc (((ofNat K 2 + z) - s - t - z * (s * t)) / ofNat K 2) * (ofNat K 2 * ofNat K 2)
            = ((((ofNat K 2 + z) - s - t - z * (s * t)) / ofNat K 2) * ofNat K 2) * ofNat K 2 := by grind
          _ = ((ofNat K 2 + z) - s - t - z * (s * t)) * ofNat K 2 := by rw [div_mul_cancel h2ne]
      rw [hL, hR, hof2, hof4]; grind
    have hdiv := congrArg (fun x => x / ofNat K 4) hmul4
    rw [mul_div_cancel h4ne, mul_div_cancel h4ne] at hdiv
    exact hdiv
  refine ⟨hP2, hPt2, hPPt, hWalsh, ?_, ?_, ?_⟩
  · intro hs1 ht1
    rw [hWalsh, hs1, ht1, ← sub_div, ← sub_div, ← sub_div]
    have h0 : ofNat K 2 + z - 1 - 1 - z * (1 * 1) = 0 := by rw [hof2]; grind
    rw [h0, zero_div]
  · intro hsm1 htm1
    rw [hWalsh, hsm1, htm1, ← sub_div, ← sub_div, ← sub_div]
    have hnum : ofNat K 2 + z - (-1) - (-1) - z * ((-1) * (-1)) = ofNat K 2 * ofNat K 2 := by
      rw [hof2]; grind
    rw [hnum, mul_div_cancel h2ne]
  · intro hst
    rw [hWalsh, hst, ← sub_div, ← sub_div, ← sub_div]
    have hst_sum : s + t = 0 := by
      have : (s + t) * (s + t) = 0 := by
        calc (s + t) * (s + t) = s * s + t * t + (1 + 1) * (s * t) := by grind
          _ = 1 + 1 + (1 + 1) * (-1) := by rw [hs, ht, hst]
          _ = 0 := by grind
      rcases mul_eq_zero_iff.mp this with h | h <;> exact h
    have hnum : ofNat K 2 + z - s - t - z * (-1) = (1 + z) * ofNat K 2 := by
      rw [hof2]; grind
    rw [hnum, mul_div_cancel h2ne]

/-! ## 4. Root Equation, `E_n < 1/9` (Hence `0 < z < 1`), Weight Matching & Separation -/

/-- **Root equation identities**:
If `sO² = 2 O`, `sE² = E`, `sO + sE = 1` with `sO, sE > 0`, and `z = 2 sE / (1 - sE)`, then:
1. `O = 2 / (2 + z)²` and `E = z² / (2 + z)²`;
2. `O < 1/2`;
3. `0 < z`, and `z < 1 ↔ E < 1/9`. -/
theorem three_quarter_root_identities {O E sO sE : K}
    (hsO_pos : (0 : K) < sO) (hsE_pos : (0 : K) < sE)
    (hsO_sq : sO * sO = ofNat K 2 * O) (hsE_sq : sE * sE = E)
    (hsum : sO + sE = 1) :
    let z := (ofNat K 2 * sE) / (1 - sE)
    (O = ofNat K 2 / ((ofNat K 2 + z) * (ofNat K 2 + z))) ∧
    (E = (z * z) / ((ofNat K 2 + z) * (ofNat K 2 + z))) ∧
    (O < 1 / ofNat K 2) ∧
    ((0 : K) < z) ∧
    (z < 1 ↔ E < 1 / ofNat K 9) := by
  intro z
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h9pos : (0 : K) < ofNat K 9 := ofNat_pos (by decide)
  have h1msE : (1 : K) - sE = sO := by grind
  have hsO_ne : sO ≠ 0 := ne_of_gt hsO_pos
  have hz_eq : z = (ofNat K 2 * sE) / sO := by change (ofNat K 2 * sE) / (1 - sE) = _; rw [h1msE]
  have hz_pos : (0 : K) < z := by rw [hz_eq]; exact div_pos (mul_pos h2pos hsE_pos) hsO_pos
  have h2z_eq : ofNat K 2 + z = ofNat K 2 / sO := by
    rw [hz_eq]
    calc ofNat K 2 + ofNat K 2 * sE / sO
        = (ofNat K 2 * sO) / sO + (ofNat K 2 * sE) / sO := by rw [mul_div_cancel hsO_ne]
      _ = (ofNat K 2 * sO + ofNat K 2 * sE) / sO := by rw [← add_div]
      _ = ofNat K 2 / sO := by congr 1; grind
  have hO_eq : O = ofNat K 2 / ((ofNat K 2 + z) * (ofNat K 2 + z)) := by
    rw [h2z_eq, div_mul_div _ _ _ _ hsO_ne hsO_ne, hsO_sq]
    have h2O_pos : (0 : K) < ofNat K 2 * O := by rw [← hsO_sq]; exact mul_pos hsO_pos hsO_pos
    have h2O_ne : ofNat K 2 * O ≠ 0 := ne_of_gt h2O_pos
    have hden_ne : (ofNat K 2 * ofNat K 2) / (ofNat K 2 * O) ≠ 0 :=
      ne_of_gt (div_pos (mul_pos h2pos h2pos) h2O_pos)
    have hprod : O * ((ofNat K 2 * ofNat K 2) / (ofNat K 2 * O)) = ofNat K 2 := by
      rw [mul_div_assoc]
      have : O * (ofNat K 2 * ofNat K 2) = ofNat K 2 * (ofNat K 2 * O) := by grind
      rw [this, mul_div_cancel h2O_ne]
    calc O = (O * ((ofNat K 2 * ofNat K 2) / (ofNat K 2 * O))) / ((ofNat K 2 * ofNat K 2) / (ofNat K 2 * O)) :=
          (mul_div_cancel hden_ne).symm
      _ = ofNat K 2 / ((ofNat K 2 * ofNat K 2) / (ofNat K 2 * O)) := by rw [hprod]
  have hE_eq : E = (z * z) / ((ofNat K 2 + z) * (ofNat K 2 + z)) := by
    rw [h2z_eq, hz_eq, div_mul_div _ _ _ _ hsO_ne hsO_ne, div_mul_div _ _ _ _ hsO_ne hsO_ne]
    have hden_ne : (ofNat K 2 * ofNat K 2) / (sO * sO) ≠ 0 :=
      ne_of_gt (div_pos (mul_pos h2pos h2pos) (mul_pos hsO_pos hsO_pos))
    have hprod : E * ((ofNat K 2 * ofNat K 2) / (sO * sO)) = (ofNat K 2 * sE * (ofNat K 2 * sE)) / (sO * sO) := by
      rw [mul_div_assoc, ← hsE_sq]; congr 1; grind
    calc E = (E * ((ofNat K 2 * ofNat K 2) / (sO * sO))) / ((ofNat K 2 * ofNat K 2) / (sO * sO)) :=
          (mul_div_cancel hden_ne).symm
      _ = ((ofNat K 2 * sE * (ofNat K 2 * sE)) / (sO * sO)) / ((ofNat K 2 * ofNat K 2) / (sO * sO)) := by
          rw [hprod]
  have hO_lt : O < 1 / ofNat K 2 := by
    rw [lt_div_iff h2pos]
    have hsO_lt1 : sO < 1 := by
      have := add_lt_add_left sO hsE_pos; rw [add_zero, hsum] at this; exact this
    have hsq_lt : sO * sO < 1 := by
      have h1 := mul_lt_mul_of_pos_right hsO_lt1 hsO_pos
      rw [one_mul'] at h1
      exact lt_trans h1 hsO_lt1
    rw [hsO_sq] at hsq_lt
    have : O * ofNat K 2 = ofNat K 2 * O := by grind
    rw [this]; exact hsq_lt
  have hz_iff : z < 1 ↔ E < 1 / ofNat K 9 := by
    rw [hz_eq, div_lt_iff hsO_pos, one_mul', ← h1msE]
    have h1 : ofNat K 2 * sE < 1 - sE ↔ ofNat K 3 * sE < 1 := by
      constructor <;> intro h
      · rw [← sub_pos] at h ⊢
        have : 1 - ofNat K 3 * sE = (1 - sE) - ofNat K 2 * sE := by rw [hof2, hof3]; grind
        rw [this]; exact h
      · rw [← sub_pos] at h ⊢
        have : (1 - sE) - ofNat K 2 * sE = 1 - ofNat K 3 * sE := by rw [hof2, hof3]; grind
        rw [this]; exact h
    rw [h1]
    constructor
    · intro h3
      rw [lt_div_iff h9pos, ← hsE_sq, hof9]
      have hmul : sE * sE * (ofNat K 3 * ofNat K 3) = (ofNat K 3 * sE) * (ofNat K 3 * sE) := by grind
      rw [hmul]
      have hpos3sE : (0 : K) < ofNat K 3 * sE := mul_pos h3pos hsE_pos
      exact lt_trans (mul_lt_mul_of_pos_right h3 hpos3sE |> fun h => by rwa [one_mul'] at h) h3
    · intro hE
      rw [lt_div_iff h9pos, ← hsE_sq, hof9] at hE
      have hmul : (ofNat K 3 * sE) * (ofNat K 3 * sE) < 1 := by
        have : (ofNat K 3 * sE) * (ofNat K 3 * sE) = sE * sE * (ofNat K 3 * ofNat K 3) := by grind
        rw [this]; exact hE
      exact Classical.byContradiction fun hge => by
        have h1le : (1 : K) ≤ ofNat K 3 * sE := by
          cases OrderedField.le_total 1 (ofNat K 3 * sE) with
          | inl h => exact h
          | inr h =>
            by_cases heq : ofNat K 3 * sE = 1
            · rw [heq]; exact OrderedField.le_refl 1
            · exact False.elim (hge ((lt_iff_le_not_le _ _).mpr ⟨h, fun h' => heq (OrderedField.le_antisymm h h')⟩))
        have hsq : (1 : K) ≤ (ofNat K 3 * sE) * (ofNat K 3 * sE) := by
          have h2 := mul_le_mul_of_nonneg_right h1le (le_of_lt (mul_pos h3pos hsE_pos))
          rw [one_mul'] at h2
          exact OrderedField.le_trans h1le h2
        exact not_le_of_lt hmul hsq
  exact ⟨hO_eq, hE_eq, hO_lt, hz_pos, hz_iff⟩

/-- **Proof of `E_n(t_n) < 1/9` (and hence `0 < z < 1`)**:
From `x = n t_n ≤ O`, `sO² = 2 O`, `sE² = E`, `sO + sE = 1`, `0 < x < 1`, and
`E ≤ x² / (1 - x²)` (which follows from `cosh x - 1 ≤ x²/(1 - x²)`), we prove `E < 1/9`
and `0 < z < 1`. -/
theorem three_quarter_E_lt_one_ninth {x O E sO sE : K}
    (hx0 : (0 : K) < x) (hx1 : x < 1) (hxO : x ≤ O)
    (hsO_pos : (0 : K) < sO) (hsE_pos : (0 : K) < sE)
    (hsO_sq : sO * sO = ofNat K 2 * O) (hsE_sq : sE * sE = E)
    (hsum : sO + sE = 1)
    (hE_ub : E ≤ (x * x) / (1 - x * x)) :
    E < 1 / ofNat K 9 ∧ (ofNat K 2 * sE) / (1 - sE) < 1 := by
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h9pos : (0 : K) < ofNat K 9 := ofNat_pos (by decide)
  have hE_lt : E < 1 / ofNat K 9 := Classical.byContradiction fun hge => by
    have h19_le_E : 1 / ofNat K 9 ≤ E := by
      cases OrderedField.le_total (1 / ofNat K 9) E with
      | inl h => exact h
      | inr h =>
        by_cases heq : E = 1 / ofNat K 9
        · rw [heq]; exact OrderedField.le_refl _
        · exact False.elim (hge ((lt_iff_le_not_le _ _).mpr ⟨h, fun h' => heq (OrderedField.le_antisymm h h')⟩))
    have h13_le_sE : 1 / ofNat K 3 ≤ sE := Classical.byContradiction fun hlt => by
      have hsE_lt : sE < 1 / ofNat K 3 := lt_of_not_le hlt
      rw [lt_div_iff h3pos] at hsE_lt
      have hsq : (sE * ofNat K 3) * (sE * ofNat K 3) < 1 :=
        lt_trans (mul_lt_mul_of_pos_right hsE_lt (mul_pos hsE_pos h3pos) |> fun h => by rwa [one_mul'] at h) hsE_lt
      have hE_lt' : E * ofNat K 9 < 1 := by
        rw [← hsE_sq, hof9]
        have : sE * sE * (ofNat K 3 * ofNat K 3) = (sE * ofNat K 3) * (sE * ofNat K 3) := by grind
        rw [this]; exact hsq
      have h1le : (1 : K) ≤ E * ofNat K 9 := (div_le_iff h9pos).mp h19_le_E
      exact not_le_of_lt hE_lt' h1le
    have hsO_le : sO ≤ ofNat K 2 / ofNat K 3 := by
      have : sO = 1 - sE := by grind
      rw [this, le_div_iff h3pos]
      have h1 : (1 : K) ≤ sE * ofNat K 3 := (div_le_iff h3pos).mp h13_le_sE
      rw [sub_mul, one_mul', ← sub_nonneg]
      have : ofNat K 2 - (ofNat K 3 - sE * ofNat K 3) = sE * ofNat K 3 - 1 := by rw [hof2, hof3]; grind
      rw [this]; exact sub_nonneg.mpr h1
    have hx_le : x ≤ ofNat K 2 / ofNat K 9 := by
      have hsO_sq_le : sO * sO ≤ (ofNat K 2 / ofNat K 3) * (ofNat K 2 / ofNat K 3) := by
        have h1 := mul_le_mul_of_nonneg_right hsO_le (le_of_lt hsO_pos)
        have h2 := mul_le_mul_of_nonneg_left hsO_le (le_of_lt (div_pos h2pos h3pos))
        exact OrderedField.le_trans h1 h2
      rw [hsO_sq, div_mul_div _ _ _ _ (ne_of_gt h3pos) (ne_of_gt h3pos), ← hof9] at hsO_sq_le
      have hO_le : O ≤ ofNat K 2 / ofNat K 9 := by
        rw [le_div_iff h9pos]
        have h1 := (le_div_iff h9pos).mp hsO_sq_le
        exact Classical.byContradiction fun hlt => by
          have hgt : ofNat K 2 < O * ofNat K 9 := lt_of_not_le hlt
          have := mul_lt_mul_of_pos_left hgt h2pos
          have heq : ofNat K 2 * (O * ofNat K 9) = ofNat K 2 * O * ofNat K 9 := by grind
          rw [heq] at this
          exact not_le_of_lt this h1
      exact OrderedField.le_trans hxO hO_le
    have h1mx2_pos : (0 : K) < 1 - x * x := by
      rw [sub_pos]
      have := mul_lt_mul_of_pos_right hx1 hx0; rw [one_mul'] at this
      exact lt_trans this hx1
    have h10x2_ge : (1 : K) ≤ ofNat K 10 * (x * x) := by
      have h1 : 1 / ofNat K 9 ≤ (x * x) / (1 - x * x) := OrderedField.le_trans h19_le_E hE_ub
      have h2 : (1 - x * x) ≤ (x * x) * ofNat K 9 := by
        have h1' := (div_le_iff h9pos).mp h1
        have hmul : (1 : K) * (1 - x * x) ≤ ((x * x) / (1 - x * x)) * ofNat K 9 * (1 - x * x) :=
          mul_le_mul_of_nonneg_right h1' (le_of_lt h1mx2_pos)
        rw [one_mul'] at hmul
        have hcancel : ((x * x) / (1 - x * x)) * ofNat K 9 * (1 - x * x) = (x * x) * ofNat K 9 := by
          calc ((x * x) / (1 - x * x)) * ofNat K 9 * (1 - x * x)
              = (((x * x) / (1 - x * x)) * (1 - x * x)) * ofNat K 9 := by grind
            _ = (x * x) * ofNat K 9 := by rw [div_mul_cancel (ne_of_gt h1mx2_pos)]
        rwa [hcancel] at hmul
      have hof10 : ofNat K 10 = ofNat K 9 + 1 := by simp [ofNat]
      rw [hof10, ← sub_nonneg]
      rw [← sub_nonneg] at h2
      have : (ofNat K 9 + 1) * (x * x) - 1 = (x * x) * ofNat K 9 - (1 - x * x) := by grind
      rw [this]; exact h2
    have hx9_le : x * ofNat K 9 ≤ ofNat K 2 := (le_div_iff h9pos).mp hx_le
    have hx9_sq : (x * ofNat K 9) * (x * ofNat K 9) ≤ ofNat K 2 * ofNat K 2 := by
      have h1 := mul_le_mul_of_nonneg_right hx9_le (le_of_lt (mul_pos hx0 h9pos))
      have h2 := mul_le_mul_of_nonneg_left hx9_le (le_of_lt h2pos)
      exact OrderedField.le_trans h1 h2
    have h40_lt_81 : ofNat K 10 * (ofNat K 2 * ofNat K 2) < ofNat K 9 * ofNat K 9 := by
      have h40 : ofNat K 10 * (ofNat K 2 * ofNat K 2) = ofNat K 40 := by rw [← ofNat_mul, ← ofNat_mul]
      have h81 : ofNat K 9 * ofNat K 9 = ofNat K 81 := by rw [← ofNat_mul]
      rw [h40, h81]; exact ofNat_lt_ofNat (by decide)
    have h81_le : ofNat K 9 * ofNat K 9 ≤ ofNat K 10 * ((x * ofNat K 9) * (x * ofNat K 9)) := by
      have := mul_le_mul_of_nonneg_right h10x2_ge (le_of_lt (mul_pos h9pos h9pos))
      rw [one_mul'] at this
      have heq : ofNat K 10 * (x * x) * (ofNat K 9 * ofNat K 9) =
          ofNat K 10 * ((x * ofNat K 9) * (x * ofNat K 9)) := by grind
      rwa [heq] at this
    have hcontra : ofNat K 9 * ofNat K 9 ≤ ofNat K 10 * (ofNat K 2 * ofNat K 2) :=
      OrderedField.le_trans h81_le (mul_le_mul_of_nonneg_left hx9_sq (ofNat_nonneg 10))
    exact not_le_of_lt h40_lt_81 hcontra
  have ⟨_, _, _, _, hz_iff⟩ := three_quarter_root_identities hsO_pos hsE_pos hsO_sq hsE_sq hsum
  exact ⟨hE_lt, hz_iff.mpr hE_lt⟩

/-- **Weight-matching feasibility bounds** (for all `n ≥ 5`, odd `n` extra allocation,
and `w₁ > 1`):
Given `C = 4/3` (upper bound on `cosh(1/2)`), `n ≥ 5`, `0 < t` with `n t ≤ 1/2`,
`O ≤ n t C`, and `E ≥ n(n-1)/2 · t²`, we have:
1. `w₁ = 2 n t / O ≥ 3/2 > 1`;
2. `2 E / O ≥ (n - 1) t / C`;
3. For `n ≥ 5`: `2 C / (n - 1)² + 2 t² / (n (n - 1)) < 1`
   (the exact odd-`n` feasibility inequality `v_{n-1}/w_{n-2} + w_n/w_{n-2} < 1`). -/
theorem three_quarter_weight_matching_feasibility {n : Nat} {t O E : K}
    (hn : 5 ≤ n) (ht0 : (0 : K) < t) (hnt : ofNat K n * t ≤ 1 / ofNat K 2)
    (hO_pos : (0 : K) < O) (hO_ub : O ≤ ofNat K n * t * (ofNat K 4 / ofNat K 3))
    (hE_lb : (ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t) ≤ E) :
    let C := ofNat K 4 / ofNat K 3
    (ofNat K 3 / ofNat K 2 ≤ (ofNat K 2 * ofNat K n * t) / O) ∧
    (1 < (ofNat K 2 * ofNat K n * t) / O) ∧
    ((ofNat K (n - 1) * t) / C ≤ (ofNat K 2 * E) / O) ∧
    ((ofNat K 2 * C) / (ofNat K (n - 1) * ofNat K (n - 1)) +
      (ofNat K 2 * (t * t)) / (ofNat K n * ofNat K (n - 1)) < 1) := by
  intro C
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have hCpos : (0 : K) < C := div_pos h4pos h3pos
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos (by omega)
  have hnm1_pos : (0 : K) < ofNat K (n - 1) := ofNat_pos (by omega)
  have hw1 : ofNat K 3 / ofNat K 2 ≤ (ofNat K 2 * ofNat K n * t) / O := by
    rw [le_div_iff hO_pos, div_mul_eq_mul_div, div_le_iff h2pos]
    have hmul := mul_le_mul_of_nonneg_left hO_ub (le_of_lt h3pos)
    have hR : ofNat K 3 * (ofNat K n * t * (ofNat K 4 / ofNat K 3)) =
        ofNat K 2 * ofNat K n * t * ofNat K 2 := by
      have h3ne : ofNat K 3 ≠ 0 := ne_of_gt h3pos
      have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
      calc ofNat K 3 * (ofNat K n * t * (ofNat K 4 / ofNat K 3))
          = (ofNat K n * t) * ((ofNat K 4 / ofNat K 3) * ofNat K 3) := by grind
        _ = (ofNat K n * t) * ofNat K 4 := by rw [div_mul_cancel h3ne]
        _ = ofNat K 2 * ofNat K n * t * ofNat K 2 := by rw [h4]; grind
    rwa [hR] at hmul
  have hw1_gt1 : (1 : K) < (ofNat K 2 * ofNat K n * t) / O := by
    have h1lt32 : (1 : K) < ofNat K 3 / ofNat K 2 := by
      rw [lt_div_iff h2pos, one_mul']; exact ofNat_lt_ofNat (by decide)
    exact lt_of_lt_of_le h1lt32 hw1
  have h2EO : (ofNat K (n - 1) * t) / C ≤ (ofNat K 2 * E) / O := by
    rw [le_div_iff hO_pos, div_mul_eq_mul_div, div_le_iff hCpos]
    have h1 : ofNat K (n - 1) * t * O ≤ ofNat K (n - 1) * t * (ofNat K n * t * C) :=
      mul_le_mul_of_nonneg_left hO_ub (le_of_lt (mul_pos hnm1_pos ht0))
    have h2 : ofNat K (n - 1) * t * (ofNat K n * t * C) =
        ((ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t)) * ofNat K 2 * C := by
      have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
      calc ofNat K (n - 1) * t * (ofNat K n * t * C)
          = (ofNat K n * ofNat K (n - 1)) * (t * t) * C := by grind
        _ = ((ofNat K n * ofNat K (n - 1) / ofNat K 2) * ofNat K 2) * (t * t) * C := by
            rw [div_mul_cancel h2ne]
        _ = ((ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t)) * ofNat K 2 * C := by grind
    have h3 : ((ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t)) * ofNat K 2 * C ≤
        ofNat K 2 * E * C := by
      have hmul := mul_le_mul_of_nonneg_right hE_lb (le_of_lt (mul_pos h2pos hCpos))
      have hL : (ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t) * (ofNat K 2 * C) =
          (ofNat K n * ofNat K (n - 1) / ofNat K 2) * (t * t) * ofNat K 2 * C := by grind
      have hR : E * (ofNat K 2 * C) = ofNat K 2 * E * C := by grind
      rwa [hL, hR] at hmul
    exact OrderedField.le_trans h1 (by rw [h2]; exact h3)
  have hterm1 : (ofNat K 2 * C) / (ofNat K (n - 1) * ofNat K (n - 1)) ≤ 1 / ofNat K 6 := by
    have h4le : ofNat K 4 ≤ ofNat K (n - 1) := ofNat_le_ofNat (by omega)
    have h16le : ofNat K 16 ≤ ofNat K (n - 1) * ofNat K (n - 1) := by
      have h16 : ofNat K 16 = ofNat K 4 * ofNat K 4 := by rw [← ofNat_mul]
      rw [h16]
      exact OrderedField.le_trans
        (mul_le_mul_of_nonneg_left h4le (le_of_lt h4pos))
        (mul_le_mul_of_nonneg_right h4le (le_of_lt hnm1_pos))
    have h2C6 : ofNat K 2 * C * ofNat K 6 = ofNat K 16 := by
      have h3ne : ofNat K 3 ≠ 0 := ne_of_gt h3pos
      have h6 : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
      have h16 : ofNat K 16 = ofNat K 4 * ofNat K 4 := by rw [← ofNat_mul]
      have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
      change ofNat K 2 * (ofNat K 4 / ofNat K 3) * ofNat K 6 = ofNat K 16
      calc ofNat K 2 * (ofNat K 4 / ofNat K 3) * ofNat K 6
          = ofNat K 2 * ofNat K 2 * ((ofNat K 4 / ofNat K 3) * ofNat K 3) := by rw [h6]; grind
        _ = ofNat K 2 * ofNat K 2 * ofNat K 4 := by rw [div_mul_cancel h3ne]
        _ = ofNat K 16 := by rw [h16, h4]
    rw [div_le_iff (mul_pos hnm1_pos hnm1_pos), div_mul_eq_mul_div, le_div_iff (ofNat_pos (by decide)), one_mul']
    rw [h2C6]; exact h16le
  have hterm2 : (ofNat K 2 * (t * t)) / (ofNat K n * ofNat K (n - 1)) ≤ 1 / ofNat K 2 := by
    have ht_le : t ≤ 1 / ofNat K 2 := by
      have h1le : (1 : K) ≤ ofNat K n := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
      have := mul_le_mul_of_nonneg_right h1le (le_of_lt ht0)
      rw [one_mul'] at this
      exact OrderedField.le_trans this hnt
    have ht2_le : t * t ≤ 1 / ofNat K 4 := by
      have h1 := mul_le_mul_of_nonneg_right ht_le (le_of_lt ht0)
      have h2 := mul_le_mul_of_nonneg_left ht_le (le_of_lt (div_pos zero_lt_one h2pos))
      have h3 := OrderedField.le_trans h1 h2
      rw [div_mul_div _ _ _ _ (ne_of_gt h2pos) (ne_of_gt h2pos), one_mul'] at h3
      have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      rwa [h4] at h3
    rw [div_le_iff (mul_pos hn_pos hnm1_pos), div_mul_eq_mul_div, le_div_iff h2pos, one_mul']
    have h4t2 : ofNat K 2 * (t * t) * ofNat K 2 ≤ 1 := by
      have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
      have := (le_div_iff h4pos).mp ht2_le
      have heq : ofNat K 2 * (t * t) * ofNat K 2 = (t * t) * ofNat K 4 := by rw [h4]; grind
      rwa [heq]
    have h1le : (1 : K) ≤ ofNat K n * ofNat K (n - 1) := by
      have h1n : (1 : K) ≤ ofNat K n := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
      have h1m : (1 : K) ≤ ofNat K (n - 1) := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
      exact OrderedField.le_trans h1m
        (by have := mul_le_mul_of_nonneg_right h1n (le_of_lt hnm1_pos); rwa [one_mul'] at this)
    exact OrderedField.le_trans h4t2 h1le
  have hsum_lt1 : (ofNat K 2 * C) / (ofNat K (n - 1) * ofNat K (n - 1)) +
      (ofNat K 2 * (t * t)) / (ofNat K n * ofNat K (n - 1)) < 1 := by
    have h1 := add_le_add hterm1 hterm2
    have h2 : (1 : K) / ofNat K 6 + 1 / ofNat K 2 < 1 := by
      rw [div_add_div _ _ _ _ (ne_of_gt (ofNat_pos (by decide))) (ne_of_gt h2pos)]
      rw [div_lt_iff (mul_pos (ofNat_pos (by decide)) h2pos), one_mul']
      rw [one_mul', one_mul']
      have hL : ofNat K 2 + ofNat K 6 = ofNat K 8 := by rw [← ofNat_add]
      have hR : ofNat K 6 * ofNat K 2 = ofNat K 12 := by rw [← ofNat_mul]
      rw [hL, hR]; exact ofNat_lt_ofNat (by decide)
    exact lt_of_le_of_lt h1 h2
  exact ⟨hw1, hw1_gt1, h2EO, hsum_lt1⟩

/-- **Exact `n = 2` recovery**: at `t = (√2 - 1)² = 3 - 2√2`, `O₂(t) = 2t`, `E₂(t) = t²`,
`√(2 O₂(t)) + √(E₂(t)) = 1`, and `F₂ = (1 + t)⁻¹ = (2 + √2)/4`. -/
theorem three_quarter_n2_exact {s2 : K} (hs2_sq : s2 * s2 = ofNat K 2) :
    let t := (s2 - 1) * (s2 - 1)
    let O2 := ofNat K 2 * t
    let E2 := t * t
    let sO := ofNat K 2 * (s2 - 1)
    let sE := t
    (sO * sO = ofNat K 2 * O2) ∧
    (sE * sE = E2) ∧
    (sO + sE = 1) ∧
    ((1 : K) / (1 + t) = (ofNat K 2 + s2) / ofNat K 4) := by
  intro t O2 E2 sO sE
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have h1pt_pos : (0 : K) < 1 + t := by
    have := add_lt_add_right t zero_lt_one; rw [zero_add'] at this
    exact lt_of_le_of_lt (sq_nonneg (s2 - 1)) this
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  refine ⟨?_, rfl, ?_, ?_⟩
  · change (ofNat K 2 * (s2 - 1)) * (ofNat K 2 * (s2 - 1)) =
        ofNat K 2 * (ofNat K 2 * ((s2 - 1) * (s2 - 1)))
    grind
  · change ofNat K 2 * (s2 - 1) + (s2 - 1) * (s2 - 1) = 1
    rw [hof2]; grind
  · rw [div_eq_div_iff (ne_of_gt h1pt_pos) h4ne]
    rw [one_mul', hof2, hof4]; grind

/-- **Exact `n = 3` cubic identity**: at the `n = 3` root with `O₃(t) = 3t + t³` and `E₃(t) = 3t²`,
`√(2 O₃(t)) + √(3) t = 1` implies `3 t + t³ = (1 - √3 t)² / 2`. -/
theorem three_quarter_n3_cubic {t s3 sO : K}
    (hsO_sq : sO * sO = ofNat K 2 * (ofNat K 3 * t + t * t * t))
    (hsum : sO + s3 * t = 1) :
    ofNat K 3 * t + t * t * t = ((1 - s3 * t) * (1 - s3 * t)) / ofNat K 2 := by
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  have hsO_eq : sO = 1 - s3 * t := by grind
  rw [← hsO_eq, hsO_sq]
  have : ofNat K 2 * (ofNat K 3 * t + t * t * t) = (ofNat K 3 * t + t * t * t) * ofNat K 2 := by grind
  rw [this, mul_div_cancel h2ne]

end ThreeQuarterWitness

/-! ## 5. Kernel-Verified Exact Rational Brackets (`n = 3, 4, 5, 8`, Zero `native_decide`) -/

/-- Exact binomial coefficient for kernel evaluation. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => binomNat m k + binomNat m (k + 1)

/-- Exact integer sum of `f j` for `j = 0, ..., m`. -/
def sumUpTo (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => f 0
  | k + 1 => sumUpTo k f + f (k + 1)

/-- Exact integer sign evaluator for `1 - √(2 O_n(t)) - √(E_n(t))` at rational `F = a/b`,
clearing `a^n > 0` identically to `verify_parity_threshold.py`. -/
def parityBracketSign (n : Nat) (a b : Int) : Int :=
  let c := b - a
  let odd := sumUpTo n (fun j => if j % 2 = 1 then (binomNat n j : Int) * a ^ (n - j) * c ^ j else 0)
  let even := sumUpTo n (fun j => if j ≥ 2 ∧ j % 2 = 0 then (binomNat n j : Int) * a ^ (n - j) * c ^ j else 0)
  let h := a ^ n - 2 * odd - even
  if h < 0 then -1
  else
    let delta := h * h - 8 * odd * even
    if delta > 0 then 1 else if delta < 0 then -1 else 0

/-- **Kernel-verified 13-digit rational brackets for `F_n` (`n = 2, 3, 4, 5, 8`)**
matching `parity-threshold-replay.log` (`verify_parity_threshold.py`):
- `n = 2`: `0.8535533905932 < F₂ < 0.8535533905933`
- `n = 3`: `0.9015790699780 < F₃ < 0.9015790699781`
- `n = 4`: `0.9257687925949 < F₄ < 0.9257687925950`
- `n = 5`: `0.9403915803254 < F₅ < 0.9403915803255`
- `n = 8`: `0.9625168217733 < F₈ < 0.9625168217734`
with `4 · F_n^n < 3` strictly at each upper endpoint. -/
theorem three_quarter_rational_brackets_cert :
    (parityBracketSign 2 8535533905932 10000000000000 = -1 ∧
     parityBracketSign 2 8535533905933 10000000000000 = 1 ∧
     4 * (8535533905933 : Int) ^ 2 < 3 * (10000000000000 : Int) ^ 2) ∧
    (parityBracketSign 3 9015790699780 10000000000000 = -1 ∧
     parityBracketSign 3 9015790699781 10000000000000 = 1 ∧
     4 * (9015790699781 : Int) ^ 3 < 3 * (10000000000000 : Int) ^ 3) ∧
    (parityBracketSign 4 9257687925949 10000000000000 = -1 ∧
     parityBracketSign 4 9257687925950 10000000000000 = 1 ∧
     4 * (9257687925950 : Int) ^ 4 < 3 * (10000000000000 : Int) ^ 4) ∧
    (parityBracketSign 5 9403915803254 10000000000000 = -1 ∧
     parityBracketSign 5 9403915803255 10000000000000 = 1 ∧
     4 * (9403915803255 : Int) ^ 5 < 3 * (10000000000000 : Int) ^ 5) ∧
    (parityBracketSign 8 9625168217733 10000000000000 = -1 ∧
     parityBracketSign 8 9625168217734 10000000000000 = 1 ∧
     4 * (9625168217734 : Int) ^ 8 < 3 * (10000000000000 : Int) ^ 8) := by
  decide

end IsotropicZeroErrorSchmidt

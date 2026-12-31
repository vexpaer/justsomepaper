import Mathlib
import SingleBitCoherenceCore
import SingleBitCoherenceDPP

/-!
Module 4 (`SingleBitCoherenceThm1`): Eq. (3) Pauli flip-mask Parseval identity,
Theorem 1 (`thm1_single_bit_coherence_bound`), Section 2 exact endpoint bounds
(`endpoint_psi_lower_bound`), Corollary 1 (`cor1_uniform_coherence_necessity`), and
the 4-nonscalar-factor product-unitary commutator test (`product_unitary_commutator_bound`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleBitCoherence

private def flipMask (w : W4) : Q4 := fun k => decide (w k = 1 ∨ w k = 2)

private lemma pauli1_flip_complete (u : Bool) (i i' : Bool) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin 4 => decide (a = 1 ∨ a = 2) = u),
      star (pauli1 a i (xor i u)) * pauli1 a i' (xor i' u)) =
    if i = i' then 2 else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  cases u <;> cases i <;> cases i' <;> simp [pauli1, Complex.I_mul_I] <;> norm_num

private lemma pauli1_support_flip (a : Fin 4) (i j : Bool)
    (h : j ≠ xor i (decide (a = 1 ∨ a = 2))) : pauli1 a i j = 0 := by
  fin_cases a <;> cases i <;> cases j <;> simp_all [pauli1]

private lemma pauli4_flip_mask_parseval (u : Q4) (P : M4) :
    ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u), ‖(pauli4 w * P).trace‖ ^ 2 =
      16 * ∑ x : Q4, ‖P x (fun k => xor (x k) (u k))‖ ^ 2 := by
  have htr : ∀ w : W4, flipMask w = u →
      (pauli4 w * P).trace = ∑ x : Q4, pauli4 w x (fun k => xor (x k) (u k)) *
        P (fun k => xor (x k) (u k)) x := by
    intro w hw
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun k => xor (x k) (u k))]
    · intro y _ hy
      have hex : ∃ k : Fin 4, y k ≠ xor (x k) (u k) := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      rcases hex with ⟨k, hk⟩
      have h0 : pauli4 w x y = 0 := by
        unfold pauli4
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have hwk : decide (w k = 1 ∨ w k = 2) = u k := congr_fun hw k
        exact pauli1_support_flip (w k) (x k) (y k) (hwk ▸ hk)
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC : ((∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
      ‖(pauli4 w * P).trace‖ ^ 2 : ℝ) : ℂ) =
      16 * ((∑ x : Q4, ‖P (fun k => xor (x k) (u k)) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm : ∀ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
        ((‖(pauli4 w * P).trace‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : Q4, ∑ x' : Q4,
          star (P (fun k => xor (x k) (u k)) x) * P (fun k => xor (x' k) (u k)) x' *
          (star (pauli4 w x (fun k => xor (x k) (u k))) *
            pauli4 w x' (fun k => xor (x' k) (u k))) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, htr w hw,
        star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [star_mul]; ring
    rw [Finset.sum_congr rfl hnorm, Finset.sum_comm]
    have hswap : ∀ x : Q4,
        ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
          ∑ x' : Q4, star (P (fun k => xor (x k) (u k)) x) * P (fun k => xor (x' k) (u k)) x' *
            (star (pauli4 w x (fun k => xor (x k) (u k))) *
              pauli4 w x' (fun k => xor (x' k) (u k))) =
        16 * ((‖P (fun k => xor (x k) (u k)) x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_comm]
      have hinner : ∀ x' : Q4,
          ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
            star (P (fun k => xor (x k) (u k)) x) * P (fun k => xor (x' k) (u k)) x' *
              (star (pauli4 w x (fun k => xor (x k) (u k))) *
                pauli4 w x' (fun k => xor (x' k) (u k))) =
          if x = x' then 16 * ((‖P (fun k => xor (x k) (u k)) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro x'
        rw [← Finset.mul_sum]
        have hcomp : ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
            star (pauli4 w x (fun k => xor (x k) (u k))) *
              pauli4 w x' (fun k => xor (x' k) (u k)) =
            if x = x' then (16 : ℂ) else 0 := by
          have hprod : ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u),
              star (pauli4 w x (fun k => xor (x k) (u k))) *
                pauli4 w x' (fun k => xor (x' k) (u k)) =
              ∏ k : Fin 4, ∑ a ∈ Finset.univ.filter (fun a : Fin 4 => decide (a = 1 ∨ a = 2) = u k),
                star (pauli1 a (x k) (xor (x k) (u k))) *
                  pauli1 a (x' k) (xor (x' k) (u k)) := by
            rw [Finset.sum_filter]
            simp_rw [Finset.sum_filter]
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hwu : flipMask w = u
            · simp only [hwu, ↓reduceIte]
              have hwk : ∀ k : Fin 4, decide (w k = 1 ∨ w k = 2) = u k := fun k => congr_fun hwu k
              simp_rw [hwk, ite_true]
              unfold pauli4; rw [star_prod, ← Finset.prod_mul_distrib]
            · simp only [hwu, ↓reduceIte]
              have hex : ∃ k : Fin 4, decide (w k = 1 ∨ w k = 2) ≠ u k := by
                by_contra hall; push Not at hall; exact hwu (funext hall)
              rcases hex with ⟨k, hk⟩
              exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
          rw [hprod]
          simp_rw [pauli1_flip_complete]
          by_cases hxx' : x = x'
          · subst hxx'; simp; norm_num
          · simp only [hxx', ↓reduceIte]
            have hex : ∃ k : Fin 4, x k ≠ x' k := by
              by_contra hall; push Not at hall; exact hxx' (funext hall)
            rcases hex with ⟨k, hk⟩
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        rw [hcomp]
        by_cases hxx' : x = x'
        · subst hxx'
          simp only [↓reduceIte]
          have hnsq : star (P (fun k => xor (x k) (u k)) x) * P (fun k => xor (x k) (u k)) x =
              ((‖P (fun k => xor (x k) (u k)) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          rw [hnsq]; ring
        · simp [hxx']
      simp_rw [hinner]; simp
    simp only [hswap, ← Finset.mul_sum, Complex.ofReal_sum]
  have h1 : ∑ w ∈ Finset.univ.filter (fun w : W4 => flipMask w = u), ‖(pauli4 w * P).trace‖ ^ 2 =
      16 * ∑ x : Q4, ‖P (fun k => xor (x k) (u k)) x‖ ^ 2 := by
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  rw [h1]; congr 1
  let e : Q4 ≃ Q4 :=
    { toFun := fun x k => xor (x k) (u k)
      invFun := fun x k => xor (x k) (u k)
      left_inv := fun x => by funext k; cases hxk : x k <;> cases huk : u k <;> simp [hxk, huk]
      right_inv := fun x => by funext k; cases hxk : x k <;> cases huk : u k <;> simp [hxk, huk] }
  exact Fintype.sum_equiv e _ _ fun x => by
    have hxx : (fun k => xor (xor (x k) (u k)) (u k)) = x := by
      funext k; cases hxk : x k <;> cases huk : u k <;> simp [hxk, huk]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hxx]

/-- **Eq. (3) (Pauli flip-mask Parseval identity)**:
For every `j ∈ {1, 2, 3, 4}` and every matrix `P : M4`,
`∑_{k=j}^4 A_{k,j}(P) = 32 E_j(P)`. -/
theorem pauli4_flip_sector_parseval (j : ℕ) (P : M4) :
    ∑ k ∈ Finset.Icc j 4, A_sec_flip k j P = 32 * E_ham j P := by
  have hL : ∑ k ∈ Finset.Icc j 4, A_sec_flip k j P =
      ∑ w ∈ Finset.univ.filter (fun w : W4 => flipCount w = j), ‖(pauli4 w * P).trace‖ ^ 2 := by
    unfold A_sec_flip
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, hfl⟩; exact hfl
      · intro hfl
        have hle := flipCount_le_pauliWeight w
        have hlt : pauliWeight w ≤ 4 := by
          unfold pauliWeight
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        exact ⟨pauliWeight w, ⟨hfl ▸ hle, hlt⟩, rfl, hfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.1.symm.trans hb.1)
  rw [hL]
  let masks : Finset Q4 := Finset.univ.filter (fun u : Q4 => (Finset.univ.filter (fun k : Fin 4 => u k = true)).card = j)
  have hpart : Finset.univ.filter (fun w : W4 => flipCount w = j) =
      masks.biUnion (fun u => Finset.univ.filter (fun w : W4 => flipMask w = u)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, masks]
    constructor
    · intro hfl
      refine ⟨flipMask w, ?_, rfl⟩
      unfold flipCount at hfl
      convert hfl using 2
      ext k; simp [flipMask]
    · rintro ⟨u, hu, rfl⟩
      unfold flipCount
      convert hu using 2
      ext k; simp [flipMask]
  rw [hpart, Finset.sum_biUnion]
  · simp_rw [pauli4_flip_mask_parseval, ← Finset.mul_sum]
    unfold E_ham
    rw [show (32 : ℝ) * ((1 / 2 : ℝ) * _) = 16 * _ by ring]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_bij (fun u _ => fun k => xor (x k) (u k)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [masks, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      unfold hammingDist
      convert hu using 2
      ext k; cases hxk : x k <;> cases huk : u k <;> simp [hxk, huk]
    · intro u₁ _ u₂ _ heq
      funext k
      have hk := congr_fun heq k
      cases hxk : x k <;> cases hu1 : u₁ k <;> cases hu2 : u₂ k <;> simp_all
    · intro y hy
      refine ⟨fun k => xor (x k) (y k), ?_, ?_⟩
      · simp only [masks, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        unfold hammingDist at hy
        convert hy using 2
        ext k; cases hxk : x k <;> cases hyk : y k <;> simp [hxk, hyk]
      · funext k; cases hxk : x k <;> cases hyk : y k <;> simp [hxk, hyk]
    · intro u _; rfl
  · intro u₁ _ u₂ _ hu
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hu (h1.symm.trans h2)

/-- **Theorem 1 (Single-bit coherence bound)**:
For every complex rank-5 orthogonal projector `P` on four qubits and every product basis:
1. `0 ≤ B(P) ≤ 32 E₁(P)` and `0 ≤ R(P)`.
2. `Ψ(P) ≤ 22 + B(P) + 48 E₁(P) - R(P)`.
3. In particular, `Ψ(P) ≤ 22 + 80 E₁(P) - R(P)`.
4. If the basis diagonalizes the four individual one-qubit marginals (`B(P) = 0`), then
   `Ψ(P) ≤ 22 + 48 E₁(P) - R(P)`. -/
theorem thm1_single_bit_coherence_bound (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    0 ≤ B_trans P ∧ B_trans P ≤ 32 * E_ham 1 P ∧ 0 ≤ Rem_sbc P ∧
    Psi_sbc P ≤ 22 + B_trans P + 48 * E_ham 1 P - Rem_sbc P ∧
    Psi_sbc P ≤ 22 + 80 * E_ham 1 P - Rem_sbc P ∧
    (B_trans P = 0 → Psi_sbc P ≤ 22 + 48 * E_ham 1 P - Rem_sbc P) := by
  have hB0 : 0 ≤ B_trans P := A_sec_flip_nonneg 1 1 P
  have hR0 : 0 ≤ Rem_sbc P := Rem_sbc_nonneg P
  have hP1 := pauli4_flip_sector_parseval 1 P
  have hP3 := pauli4_flip_sector_parseval 3 P
  have hP4 := pauli4_flip_sector_parseval 4 P
  have hIcc1 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc3 : Finset.Icc 3 4 = {3, 4} := by decide
  have hIcc4 : Finset.Icc 4 4 = {4} := by decide
  rw [hIcc1] at hP1; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton] at hP1
  rw [hIcc3] at hP3; simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, Finset.sum_singleton] at hP3
  rw [hIcc4] at hP4; simp only [Finset.sum_singleton] at hP4
  have hB_le : B_trans P ≤ 32 * E_ham 1 P := by
    unfold B_trans
    have h21 := A_sec_flip_nonneg 2 1 P
    have h31 := A_sec_flip_nonneg 3 1 P
    have h41 := A_sec_flip_nonneg 4 1 P
    linarith
  have hA1 : A_sec 1 P = A_sec_flip 1 0 P + B_trans P := by
    rw [A_sec_eq_sum_flip 1 P]; unfold B_trans; simp [Finset.sum_range_succ]
  have hA3 : A_sec 3 P = A_sec_flip 3 0 P + A_sec_flip 3 1 P + A_sec_flip 3 2 P + A_sec_flip 3 3 P := by
    rw [A_sec_eq_sum_flip 3 P]; simp [Finset.sum_range_succ]
  have hA4 : A_sec 4 P = A_sec_flip 4 0 P + A_sec_flip 4 1 P + A_sec_flip 4 2 P +
      A_sec_flip 4 3 P + A_sec_flip 4 4 P := by
    rw [A_sec_eq_sum_flip 4 P]; simp [Finset.sum_range_succ]
  have heq2 := diag_expectation_bound_eq2 P hPH hP2 hP5
  have hmain : Psi_sbc P ≤ 22 + B_trans P + 48 * E_ham 1 P - Rem_sbc P := by
    unfold Psi_sbc Rem_sbc
    rw [hA1, hA3, hA4]
    linarith
  refine ⟨hB0, hB_le, hR0, hmain, by linarith, fun hB => by linarith⟩

/-! ## Section 4: Endpoint Bounds, Corollary 1, and Product-Unitary Commutator Test -/

lemma f_end_pos : 0 < f_end := by
  unfold f_end; positivity

private lemma f_end_pow4 : f_end ^ 4 = 5 / 16 := by
  unfold f_end
  rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

lemma f_end_bounds : (7476743906 : ℝ) / 10 ^ 10 < f_end ∧ f_end < (7476743907 : ℝ) / 10 ^ 10 := by
  have hpos := f_end_pos
  have h4 := f_end_pow4
  constructor
  · by_contra hle; push Not at hle
    have hpow : f_end ^ 4 ≤ ((7476743906 : ℝ) / 10 ^ 10) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt hpos) hle 4
    rw [h4] at hpow; norm_num at hpow
  · by_contra hge; push Not at hge
    have hpow : ((7476743907 : ℝ) / 10 ^ 10) ^ 4 ≤ f_end ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    rw [h4] at hpow; norm_num at hpow

/-- **Section 2 exact endpoint bounds**:
With `f = 5^{1/4}/2` and `x = 1/f - 1`, we have `0.337480 < x < 0.337481`,
`g(f) = 100 x - 100 x³ - 250 x⁴ > L_sbc > 26.66138`,
`(L_sbc - 22) / 80 > 0.05826`, `(L_sbc - 22) / 48 > 0.09711`, and `(L_sbc - 22) / 40 > 0.11653`. -/
theorem endpoint_psi_lower_bound :
    let x := 1 / f_end - 1
    (337480 : ℝ) / 10 ^ 6 < x ∧ x < (337481 : ℝ) / 10 ^ 6 ∧
    g_sbc f_end = 100 * x - 100 * x ^ 3 - 250 * x ^ 4 ∧
    L_sbc < g_sbc f_end ∧
    (2666138 : ℝ) / 10 ^ 5 < L_sbc ∧
    (5826 : ℝ) / 10 ^ 5 < (L_sbc - 22) / 80 ∧
    (9711 : ℝ) / 10 ^ 5 < (L_sbc - 22) / 48 ∧
    (11653 : ℝ) / 10 ^ 5 < (L_sbc - 22) / 40 := by
  intro x
  have ⟨hfl, hfh⟩ := f_end_bounds
  have hpos := f_end_pos
  have h4 := f_end_pow4
  have hx_lo : (337480 : ℝ) / 10 ^ 6 < x := by
    dsimp only [x]
    have : 1 / ((7476743907 : ℝ) / 10 ^ 10) < 1 / f_end := one_div_lt_one_div_of_lt hpos hfh
    linarith [show (337480 : ℝ) / 10 ^ 6 + 1 < 1 / ((7476743907 : ℝ) / 10 ^ 10) by norm_num]
  have hx_hi : x < (337481 : ℝ) / 10 ^ 6 := by
    dsimp only [x]
    have : 1 / f_end < 1 / ((7476743906 : ℝ) / 10 ^ 10) := one_div_lt_one_div_of_lt (by norm_num) hfl
    linarith [show 1 / ((7476743906 : ℝ) / 10 ^ 10) < (337481 : ℝ) / 10 ^ 6 + 1 by norm_num]
  have hgf : g_sbc f_end = 100 * x - 100 * x ^ 3 - 250 * x ^ 4 := by
    unfold g_sbc
    have hfne : f_end ≠ 0 := ne_of_gt hpos
    have h1x : 1 - f_end = f_end * x := by dsimp only [x]; field_simp [hfne]
    rw [h1x]
    have hrew : 80 * (4 * f_end ^ 3 * (f_end * x) - 4 * f_end * (f_end * x) ^ 3 - 10 * (f_end * x) ^ 4) =
        80 * f_end ^ 4 * (4 * x - 4 * x ^ 3 - 10 * x ^ 4) := by ring
    rw [hrew, h4]; ring
  have hL_lt : L_sbc < g_sbc f_end := by
    rw [hgf]
    have hx0 : 0 < x := by linarith
    have hx3 : x ^ 3 < ((337481 : ℝ) / 10 ^ 6) ^ 3 := pow_lt_pow_left₀ hx_hi (le_of_lt hx0) (by norm_num)
    have hx4 : x ^ 4 < ((337481 : ℝ) / 10 ^ 6) ^ 4 := pow_lt_pow_left₀ hx_hi (le_of_lt hx0) (by norm_num)
    unfold L_sbc
    linarith [show (106645540825836065619679 : ℝ) / 4000000000000000000000 =
      100 * ((337480 : ℝ) / 10 ^ 6) - 100 * ((337481 : ℝ) / 10 ^ 6) ^ 3 -
      250 * ((337481 : ℝ) / 10 ^ 6) ^ 4 by norm_num]
  refine ⟨hx_lo, hx_hi, hgf, hL_lt, by unfold L_sbc; norm_num, by unfold L_sbc; norm_num,
    by unfold L_sbc; norm_num, by unfold L_sbc; norm_num⟩

/-- **Corollary 1 (Uniform coherence necessity at the Bell-saturation endpoint)**:
For any finite ensemble of rank-5 projectors `(w_i, P_i)` achieving the endpoint Bell-weight
expectations `∑_i w_i p_k(P_i / √5) = C(4,k) f^{4-k} (1-f)^k` (`k = 1, 3, 4`), we have:
1. `80 ∑_i w_i E₁(P_i) > L_sbc - 22 + ∑_i w_i R(P_i)` and `∑_i w_i E₁(P_i) > 0.05826`.
2. If every `P_i` is in a marginal-aligned basis (`B(P_i) = 0`), then
   `48 ∑_i w_i E₁(P_i) > L_sbc - 22 + ∑_i w_i R(P_i)` and `∑_i w_i E₁(P_i) > 0.09711`. -/
theorem cor1_uniform_coherence_necessity {ι : Type*} [Fintype ι]
    (wt : ι → ℝ) (P : ι → M4)
    (hwt_nn : ∀ i, 0 ≤ wt i) (hwt_sum : ∑ i : ι, wt i = 1)
    (hPH : ∀ i, (P i)ᴴ = P i) (hP2 : ∀ i, P i * P i = P i) (hP5 : ∀ i, (P i).trace = 5)
    (hmean : ∑ i : ι, wt i * Psi_sbc (P i) = g_sbc f_end) :
    L_sbc - 22 + ∑ i : ι, wt i * Rem_sbc (P i) < 80 * ∑ i : ι, wt i * E_ham 1 (P i) ∧
    (5826 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * E_ham 1 (P i) ∧
    ((∀ i, B_trans (P i) = 0) →
      L_sbc - 22 + ∑ i : ι, wt i * Rem_sbc (P i) < 48 * ∑ i : ι, wt i * E_ham 1 (P i) ∧
      (9711 : ℝ) / 10 ^ 5 < ∑ i : ι, wt i * E_ham 1 (P i)) := by
  have hep := endpoint_psi_lower_bound
  have hR_nn : 0 ≤ ∑ i : ι, wt i * Rem_sbc (P i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hwt_nn i) (Rem_sbc_nonneg (P i))
  have h80 : ∑ i : ι, wt i * Psi_sbc (P i) ≤
      22 + 80 * ∑ i : ι, wt i * E_ham 1 (P i) - ∑ i : ι, wt i * Rem_sbc (P i) := by
    calc ∑ i : ι, wt i * Psi_sbc (P i)
        ≤ ∑ i : ι, wt i * (22 + 80 * E_ham 1 (P i) - Rem_sbc (P i)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (thm1_single_bit_coherence_bound (P i) (hPH i) (hP2 i) (hP5 i)).2.2.2.2.1 (hwt_nn i)
      _ = 22 * (∑ i : ι, wt i) + 80 * (∑ i : ι, wt i * E_ham 1 (P i)) - ∑ i : ι, wt i * Rem_sbc (P i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hwt_sum, mul_one]
  refine ⟨by linarith [hep.2.2.2.1], by linarith [hep.2.2.2.1, hep.2.2.2.2.2.1], ?_⟩
  intro hB0
  have h48 : ∑ i : ι, wt i * Psi_sbc (P i) ≤
      22 + 48 * ∑ i : ι, wt i * E_ham 1 (P i) - ∑ i : ι, wt i * Rem_sbc (P i) := by
    calc ∑ i : ι, wt i * Psi_sbc (P i)
        ≤ ∑ i : ι, wt i * (22 + 48 * E_ham 1 (P i) - Rem_sbc (P i)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                ((thm1_single_bit_coherence_bound (P i) (hPH i) (hP2 i) (hP5 i)).2.2.2.2.2 (hB0 i)) (hwt_nn i)
      _ = 22 * (∑ i : ι, wt i) + 48 * (∑ i : ι, wt i * E_ham 1 (P i)) - ∑ i : ι, wt i * Rem_sbc (P i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hwt_sum, mul_one]
  exact ⟨by linarith [hep.2.2.2.1], by linarith [hep.2.2.2.1, hep.2.2.2.2.2.2.1]⟩

/-- **Product-unitary commutator test (Section 2)**:
For a product unitary `U = diag(∏_k u_k(x_k))` in its product eigenbasis with `‖u_k(b)‖ = 1`
and all four local eigengaps `‖u_k(false) - u_k(true)‖ ≥ δ > 0`:
1. `‖[U, P]‖_F² / δ² ≥ 2 E₁(P)`.
2. `Ψ(P) ≤ 22 + 40 (‖[U, P]‖_F² / δ²)`.
3. If `U * P = P * U`, then `E₁(P) = 0`, `B(P) = 0`, and `Ψ(P) ≤ 22`. -/
theorem product_unitary_commutator_bound (u : Fin 4 → Bool → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hu_unit : ∀ k b, ‖u k b‖ = 1)
    (hu_gap : ∀ k, δ ≤ ‖u k false - u k true‖)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    let U : M4 := Matrix.diagonal (fun x : Q4 => ∏ k : Fin 4, u k (x k))
    let rSq : ℝ := hsNormSq (U * P - P * U) / δ ^ 2
    2 * E_ham 1 P ≤ rSq ∧
    Psi_sbc P ≤ 22 + 40 * rSq ∧
    (U * P = P * U → E_ham 1 P = 0 ∧ B_trans P = 0 ∧ Psi_sbc P ≤ 22) := by
  intro U rSq
  have hcomm_entry : ∀ x y : Q4, ‖(U * P - P * U) x y‖ =
      ‖(∏ k : Fin 4, u k (x k)) - (∏ k : Fin 4, u k (y k))‖ * ‖P x y‖ := by
    intro x y
    have h1 : (U * P - P * U) x y =
        ((∏ k : Fin 4, u k (x k)) - (∏ k : Fin 4, u k (y k))) * P x y := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, U, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
      · simp; ring
      · intro z _ hzy; simp [hzy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [h1, norm_mul]
  have hgap_d1 : ∀ x y : Q4, hammingDist x y = 1 →
      δ ≤ ‖(∏ k : Fin 4, u k (x k)) - (∏ k : Fin 4, u k (y k))‖ := by
    intro x y hd1
    have hne : (Finset.univ.filter (fun k : Fin 4 => x k ≠ y k)).Nonempty :=
      Finset.card_pos.mp (by unfold hammingDist at hd1; omega)
    rcases hne with ⟨k₀, hk₀⟩
    have huniq : ∀ k : Fin 4, k ≠ k₀ → x k = y k := by
      intro k hk
      by_contra hxyk
      have h2 : 2 ≤ hammingDist x y :=
        Finset.one_lt_card.mpr ⟨k, by simp [hxyk], k₀, hk₀, hk⟩
      omega
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have hrest_eq : ∏ k ∈ Finset.univ.erase k₀, u k (x k) = ∏ k ∈ Finset.univ.erase k₀, u k (y k) :=
      Finset.prod_congr rfl fun k hk => by rw [huniq k (Finset.ne_of_mem_erase hk)]
    rw [hrest_eq, ← sub_mul, norm_mul, norm_prod]
    have hprod1 : ∏ k ∈ Finset.univ.erase k₀, ‖u k (y k)‖ = 1 :=
      Finset.prod_eq_one fun k _ => hu_unit k (y k)
    rw [hprod1, mul_one]
    have hk0_ne : x k₀ ≠ y k₀ := (Finset.mem_filter.mp hk₀).2
    cases hx0 : x k₀ <;> cases hy0 : y k₀
    · exact absurd (hx0.trans hy0.symm) hk0_ne
    · exact hu_gap k₀
    · rw [norm_sub_rev]; exact hu_gap k₀
    · exact absurd (hx0.trans hy0.symm) hk0_ne
  have hge : δ ^ 2 * (2 * E_ham 1 P) ≤ hsNormSq (U * P - P * U) := by
    unfold hsNormSq E_ham
    have hrew : δ ^ 2 * (2 * ((1 / 2 : ℝ) * ∑ x : Q4, ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), ‖P x y‖ ^ 2)) =
        ∑ x : Q4, ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), δ ^ 2 * ‖P x y‖ ^ 2 := by
      rw [show δ ^ 2 * (2 * ((1 / 2 : ℝ) * ∑ x : Q4, ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), ‖P x y‖ ^ 2)) =
          δ ^ 2 * ∑ x : Q4, ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), ‖P x y‖ ^ 2 by ring]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_le_sum fun x _ => ?_
    calc ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), δ ^ 2 * ‖P x y‖ ^ 2
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = 1), ‖(U * P - P * U) x y‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            rw [hcomm_entry x y, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hδ) (hgap_d1 x y hy) 2) (sq_nonneg _)
      _ ≤ ∑ y : Q4, ‖(U * P - P * U) x y‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hr_ge : 2 * E_ham 1 P ≤ rSq := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)
  have hthm1 := thm1_single_bit_coherence_bound P hPH hP2 hP5
  have hpsi_le : Psi_sbc P ≤ 22 + 40 * rSq := by linarith
  refine ⟨hr_ge, hpsi_le, ?_⟩
  intro hcomm
  have hr0 : rSq = 0 := by simp [rSq, hcomm, hsNormSq]
  have hE0 : E_ham 1 P = 0 := le_antisymm (by linarith) (E_ham_nonneg 1 P)
  have hB0 : B_trans P = 0 := le_antisymm (by linarith [hthm1.2.1]) hthm1.1
  exact ⟨hE0, hB0, by linarith⟩

end IsotropicZeroErrorSchmidt.SingleBitCoherence

import E29MagicPurity.PauliCompression
import E29MagicPurity.SpectralBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Coupled Eigenvalue Pauli-Compression Recursion and Uniform Purity Bounds (OQP E29)

This module formalizes the complete coupled rational certificate (`n = 3..14`),
the analytic infinite tail induction (`n ≥ 15`), and the Hilbert–Schmidt polarity
conversion establishing:
1. `uniform_bound_exact_2q` (Theorem A, from `Q_4 = 2` and `L_4 = (1 + √3)/2`):
   - `L_{2^n} ≤ 1446855291 / 1024000000 < 1.412945 < √2` for all `n ≥ 2`;
   - `Q_8 ≤ 2014999 / 1000000 = 2.014999`;
   - `Q_{2^n} ≤ 2113001723 / 1024000000 < 2.063479` for all `n ≥ 2`,
     yielding `a_* = 1024000000 / 2113001723 > 0.484618`.
2. `uniform_bound_from_q4_only` (Theorem B, from `Q_4 = 2` alone):
   - `Q_8 ≤ 411867 / 200000 = 2.059335`;
   - `Q_{2^n} ≤ 1086080777 / 512000000 < 2.121252` for all `n ≥ 2`,
     yielding `a_*^(0) = 512000000 / 1086080777 > 0.471419`.
3. `purity_threshold_conversion` (Theorem C):
   Exact conversion from `Q_d ≤ U` to the purity threshold `Tr(ρ^2) ≤ 1 / (d - 1 / U)`.
-/

namespace E29MagicPurity.CoupledRecursion

open Finset BigOperators E29MagicPurity.SpectralBounds

/--
A witness of `n` qubits (`d = 2^n`) represented by its real eigenvalue spectrum
`lam : Fin (2^n) → ℝ` satisfying `Tr(A) = 1` and `Tr(A^2) ≤ 2^n`.
-/
structure WitnessSpec (n : ℕ) where
  lam : Fin (2 ^ n) → ℝ
  tr_one : ∑ i : Fin (2 ^ n), lam i = 1
  q_le_dim : ∑ i : Fin (2 ^ n), (lam i) ^ 2 ≤ (2 ^ n : ℝ)

/--
Abstract interface for the family of `n`-qubit stabilizer-positive polytopes `Λ_n`
(`n ≥ 2`), recording the two proved Pauli-compression inequalities
(`PauliCompression.eigenvalue_pauli_compression` and
`PauliCompression.second_moment_pauli_compression`).
-/
structure CoupledSystem where
  mem : ∀ n : ℕ, WitnessSpec n → Prop
  pauli_comp_L : ∀ (n : ℕ), 3 ≤ n → ∀ (W : WitnessSpec n), mem n W →
    ∀ (L_prev : ℝ), (∀ (B : WitnessSpec (n - 1)), mem (n - 1) B → ∀ j, B.lam j ≤ L_prev) →
    ∀ i, ((2 ^ n : ℕ) : ℝ) * (W.lam i - L_prev) ≤
      2 * (W.lam i) ^ 2 - L_prev * (∑ j, (W.lam j) ^ 2) - 1
  pauli_comp_Q : ∀ (n : ℕ), 3 ≤ n → ∀ (W : WitnessSpec n), mem n W →
    ∀ (Q_prev : ℝ), (∀ (B : WitnessSpec (n - 1)), mem (n - 1) B → ∑ j, (B.lam j) ^ 2 ≤ Q_prev) →
    ((2 ^ n : ℕ) : ℝ) * ((∑ j, (W.lam j) ^ 2) - Q_prev) ≤
      2 * (∑ j, (W.lam j) ^ 3) - Q_prev * (∑ j, (W.lam j) ^ 2) - 1

def CoupledSystem.LBound (S : CoupledSystem) (n : ℕ) (L : ℝ) : Prop :=
  ∀ W : WitnessSpec n, S.mem n W → ∀ i, W.lam i ≤ L

def CoupledSystem.QBound (S : CoupledSystem) (n : ℕ) (U : ℝ) : Prop :=
  ∀ W : WitnessSpec n, S.mem n W → ∑ i, (W.lam i) ^ 2 ≤ U

theorem CoupledSystem.LBound_mono (S : CoupledSystem) (n : ℕ) {L1 L2 : ℝ}
    (h : S.LBound n L1) (hle : L1 ≤ L2) : S.LBound n L2 :=
  fun W hW i => le_trans (h W hW i) hle

theorem CoupledSystem.QBound_mono (S : CoupledSystem) (n : ℕ) {U1 U2 : ℝ}
    (h : S.QBound n U1) (hle : U1 ≤ U2) : S.QBound n U2 :=
  fun W hW => le_trans (h W hW) hle

/--
For `n = 2` (`d = 4`), `QBound 2 2` automatically implies `LBound 2 ((1 + √21) / 4)`.
-/
theorem CoupledSystem.LBound2_of_QBound2 (S : CoupledSystem) (hQ2 : S.QBound 2 2) :
    S.LBound 2 ((1 + Real.sqrt 21) / 4) := by
  intro W hW i
  exact max_eigenvalue_from_q4 W.lam W.tr_one (hQ2 W hW) i

/--
Reusable rational step lemma advancing `(LBound (n-1) W_prev, QBound (n-1) U_prev)`
to `(LBound n W, QBound n U)` for any `n ≥ 3`.
-/
theorem step_coupled_rat (S : CoupledSystem) (n : ℕ) (hn : 3 ≤ n)
    (W_prev U_prev W U lam_c s_c : ℝ)
    (hL_prev : S.LBound (n - 1) W_prev)
    (hQ_prev : S.QBound (n - 1) U_prev)
    (hWp_lo : 1 ≤ W_prev) (hW_lo : W_prev ≤ W) (hW_hi : W ≤ 2)
    (hUp_lo : 2 ≤ U_prev) (hU_ge : U_prev ≤ U)
    (hW_lt : W < ((2 ^ n : ℕ) : ℝ) / 4)
    (hlamc0 : 0 ≤ lam_c) (hlamc_lt : lam_c < ((2 ^ n : ℕ) : ℝ) / 4)
    (hlamc_hi : lam_c ^ 2 ≤ U)
    (hs0 : 0 < s_c) (hs2 : U - lam_c ^ 2 ≤ s_c ^ 2)
    (hcert_W : (2 - W_prev) * W ^ 2 - W_prev * (1 - W) ^ 2 / (((2 ^ n : ℕ) : ℝ) - 1) - 1 ≤
      ((2 ^ n : ℕ) : ℝ) * (W - W_prev))
    (hcert_lam : 2 * lam_c ^ 2 - W_prev * U - 1 ≤ ((2 ^ n : ℕ) : ℝ) * (lam_c - W_prev))
    (hcert_Q : 2 * (lam_c ^ 3 + s_c ^ 3) ≤
      ((2 ^ n : ℕ) : ℝ) * (U - U_prev) + U_prev * U + 1)
    (hcert_mono : 18 * lam_c ^ 2 < (((2 ^ n : ℕ) : ℝ) + U_prev) ^ 2)
    (hcert_hi : 0 < (((2 ^ n : ℕ) : ℝ) + U_prev - 2 * lam_c) * (2 * lam_c ^ 2) -
      ((2 ^ n : ℕ) : ℝ) * U_prev + 1) :
    S.LBound n W ∧ S.QBound n U := by
  have hd_nat : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hd : (8 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hd_nat
  have hL_cur : S.LBound n W := by
    intro Wt hWt i
    have hcomp := S.pauli_comp_L n hn Wt hWt W_prev hL_prev i
    have hqlb := second_moment_lower_bound (d := 2 ^ n) (by omega) Wt.lam i
      (∑ j, (Wt.lam j) ^ 2) Wt.tr_one rfl
    have hlam_sq : (Wt.lam i) ^ 2 ≤ ((2 ^ n : ℕ) : ℝ) := by
      have h1 : (Wt.lam i) ^ 2 ≤ ∑ j : Fin (2 ^ n), (Wt.lam j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (Wt.lam j)) (Finset.mem_univ i)
      have h2 := Wt.q_le_dim
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      linarith
    exact step_L_cert ((2 ^ n : ℕ) : ℝ) W_prev W (Wt.lam i) (∑ j, (Wt.lam j) ^ 2)
      hd hWp_lo hW_lo hW_hi hlam_sq hcomp hqlb hcert_W
  have hQ_cur : S.QBound n U := by
    intro Wt hWt
    exact step_Q_cert (n_dim := 2 ^ n) (by omega) ((2 ^ n : ℕ) : ℝ)
      W_prev U_prev W U lam_c s_c (∑ j, (Wt.lam j) ^ 2) Wt.lam
      hd (by linarith) hUp_lo hU_ge hW_lt hlamc0 hlamc_lt hlamc_hi hs0 hs2
      hcert_lam hcert_Q hcert_mono hcert_hi rfl (hL_cur Wt hWt)
      (S.pauli_comp_L n hn Wt hWt W_prev hL_prev)
      (S.pauli_comp_Q n hn Wt hWt U_prev hQ_prev)
  exact ⟨hL_cur, hQ_cur⟩

/--
Analytic infinite-tail induction for all `n ≥ N0` (`N0 ≥ 3`, `D = 2^N0`).
Shows `LBound (N0 + k) (W0 + C_W * (1/D - 1/(D * 2^k)))` and
`QBound (N0 + k) (U0 + C_Q * (1/D - 1/(D * 2^k)))` for every `k : ℕ`,
hence `LBound n (W0 + C_W / D)` and `QBound n (U0 + C_Q / D)` for all `n ≥ N0`.
-/
theorem tail_coupled_induction (S : CoupledSystem) (N0 : ℕ) (hN0 : 3 ≤ N0)
    (W0 U0 C_W C_Q lam_t s_t : ℝ)
    (hL0 : S.LBound N0 W0) (hQ0 : S.QBound N0 U0)
    (hW0_lo : 1 ≤ W0) (hU0_lo : 2 ≤ U0)
    (hCW0 : 0 ≤ C_W) (hCQ0 : 0 ≤ C_Q)
    (hUinf_le : U0 + C_Q / ((2 ^ N0 : ℕ) : ℝ) ≤ 2 * ((2 ^ N0 : ℕ) : ℝ))
    (hcert_Wt : (2 - W0) * (W0 + C_W / ((2 ^ N0 : ℕ) : ℝ)) ^ 2 - 1 ≤ C_W)
    (hlamt_ge : W0 + C_W / ((2 ^ N0 : ℕ) : ℝ) ≤ lam_t)
    (hlamt_lt : lam_t < 2)
    (hlamt_hi : lam_t ^ 2 ≤ U0)
    (hUinf_lt_2lam2 : U0 + C_Q / ((2 ^ N0 : ℕ) : ℝ) ≤ 2 * lam_t ^ 2)
    (hcert_lamt : 2 * lam_t ^ 2 - (W0 + C_W / ((2 ^ N0 : ℕ) : ℝ)) * U0 - 1 ≤
      2 * ((2 ^ N0 : ℕ) : ℝ) * (lam_t - (W0 + C_W / ((2 ^ N0 : ℕ) : ℝ))))
    (hst0 : 0 < s_t)
    (hst2 : (U0 + C_Q / ((2 ^ N0 : ℕ) : ℝ)) - lam_t ^ 2 ≤ s_t ^ 2)
    (hcert_Qt : 2 * (lam_t ^ 3 + s_t ^ 3) ≤ C_Q + U0 * U0 + 1)
    (hcert_monot : 18 * lam_t ^ 2 < (2 * ((2 ^ N0 : ℕ) : ℝ) + U0) ^ 2) :
    ∀ k : ℕ,
      S.LBound (N0 + k) (W0 + C_W * (1 / ((2 ^ N0 : ℕ) : ℝ) - 1 / ((2 ^ (N0 + k) : ℕ) : ℝ))) ∧
      S.QBound (N0 + k) (U0 + C_Q * (1 / ((2 ^ N0 : ℕ) : ℝ) - 1 / ((2 ^ (N0 + k) : ℕ) : ℝ))) := by
  have hD_ge8 : (8 : ℝ) ≤ ((2 ^ N0 : ℕ) : ℝ) := by
    have : 8 ≤ 2 ^ N0 := calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ N0 := Nat.pow_le_pow_right (by omega) hN0
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < ((2 ^ N0 : ℕ) : ℝ) := by linarith
  intro k
  induction k with
  | zero =>
    simp only [sub_self, mul_zero, add_zero]
    exact ⟨hL0, hQ0⟩
  | succ k ih =>
    have hn3 : 3 ≤ N0 + (k + 1) := by omega
    have hpred : N0 + (k + 1) - 1 = N0 + k := by omega
    have hd_rel : ((2 ^ (N0 + (k + 1)) : ℕ) : ℝ) = 2 * ((2 ^ (N0 + k) : ℕ) : ℝ) := by
      have : 2 ^ (N0 + (k + 1)) = 2 * 2 ^ (N0 + k) := by
        rw [← Nat.add_assoc, pow_succ, mul_comm]
      exact_mod_cast this
    have hd_prev_ge : ((2 ^ N0 : ℕ) : ℝ) ≤ ((2 ^ (N0 + k) : ℕ) : ℝ) := by
      have : 2 ^ N0 ≤ 2 ^ (N0 + k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    set D : ℝ := ((2 ^ N0 : ℕ) : ℝ)
    set d_prev : ℝ := ((2 ^ (N0 + k) : ℕ) : ℝ)
    set d_cur : ℝ := ((2 ^ (N0 + (k + 1)) : ℕ) : ℝ)
    have hd_cur_ge : 2 * D ≤ d_cur := by linarith
    have hd_prev_pos : 0 < d_prev := by linarith
    have hd_cur_pos : 0 < d_cur := by linarith
    set W_prev : ℝ := W0 + C_W * (1 / D - 1 / d_prev)
    set U_prev : ℝ := U0 + C_Q * (1 / D - 1 / d_prev)
    set W_cur : ℝ := W0 + C_W * (1 / D - 1 / d_cur)
    set U_cur : ℝ := U0 + C_Q * (1 / D - 1 / d_cur)
    have hW_step : W_cur - W_prev = C_W / d_cur := by
      dsimp only [W_cur, W_prev]
      rw [hd_rel]
      field_simp [ne_of_gt hd_prev_pos]
      ring
    have hU_step : U_cur - U_prev = C_Q / d_cur := by
      dsimp only [U_cur, U_prev]
      rw [hd_rel]
      field_simp [ne_of_gt hd_prev_pos]
      ring
    have hinv_le : 1 / d_prev ≤ 1 / D := one_div_le_one_div_of_le hD_pos hd_prev_ge
    have hW_ge_W0 : W0 ≤ W_prev := by
      dsimp only [W_prev]; linarith [mul_nonneg hCW0 (sub_nonneg.mpr hinv_le)]
    have hU_ge_U0 : U0 ≤ U_prev := by
      dsimp only [U_prev]; linarith [mul_nonneg hCQ0 (sub_nonneg.mpr hinv_le)]
    have hCW_d : 0 ≤ C_W / d_cur := div_nonneg hCW0 (le_of_lt hd_cur_pos)
    have hCQ_d : 0 ≤ C_Q / d_cur := div_nonneg hCQ0 (le_of_lt hd_cur_pos)
    have hW_le_inf : W_cur ≤ W0 + C_W / D := by
      dsimp only [W_cur]
      have h1 : C_W * (1 / D - 1 / d_cur) = C_W / D - C_W / d_cur := by ring
      linarith
    have hW_prev_le_inf : W_prev ≤ W0 + C_W / D := by linarith [hW_step, hW_le_inf, hCW_d]
    have hU_le_inf : U_cur ≤ U0 + C_Q / D := by
      dsimp only [U_cur]
      have h1 : C_Q * (1 / D - 1 / d_cur) = C_Q / D - C_Q / d_cur := by ring
      linarith
    have hU_prev_le_inf : U_prev ≤ U0 + C_Q / D := by linarith [hU_step, hU_le_inf, hCQ_d]
    have hL_p : S.LBound (N0 + (k + 1) - 1) W_prev := by rw [hpred]; exact ih.1
    have hQ_p : S.QBound (N0 + (k + 1) - 1) U_prev := by rw [hpred]; exact ih.2
    apply step_coupled_rat S (N0 + (k + 1)) hn3 W_prev U_prev W_cur U_cur lam_t s_t hL_p hQ_p
    · linarith
    · linarith [hW_step, hCW_d]
    · linarith
    · linarith
    · linarith [hU_step, hCQ_d]
    · linarith
    · linarith
    · linarith
    · linarith [hU_ge_U0, hU_step, hCQ_d]
    · exact hst0
    · linarith [hU_le_inf]
    · have hd_W : d_cur * (W_cur - W_prev) = C_W := by
        rw [hW_step]; exact mul_div_cancel₀ _ (ne_of_gt hd_cur_pos)
      rw [hd_W]
      have hneg : 0 ≤ W_prev * (1 - W_cur) ^ 2 / (d_cur - 1) :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
      have h2m : 0 ≤ 2 - W0 := by linarith
      have hsq_le : W_cur ^ 2 ≤ (W0 + C_W / D) ^ 2 := by
        have hWc0 : 0 ≤ W_cur := by linarith [hW_step, hCW_d]
        nlinarith only [hWc0, hW_le_inf]
      have h1 : (2 - W_prev) * W_cur ^ 2 ≤ (2 - W0) * (W0 + C_W / D) ^ 2 := by
        have ha : (2 - W_prev) * W_cur ^ 2 ≤ (2 - W0) * W_cur ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hb : (2 - W0) * W_cur ^ 2 ≤ (2 - W0) * (W0 + C_W / D) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le h2m
        linarith
      linarith
    · have hWinf_def : 0 ≤ W0 + C_W / D - W_prev := by linarith
      have hdiff_d : 0 ≤ d_cur - U_cur := by linarith
      have h1 : 2 * D * (lam_t - (W0 + C_W / D)) ≤ d_cur * (lam_t - (W0 + C_W / D)) :=
        mul_le_mul_of_nonneg_right hd_cur_ge (by linarith)
      have h2 : (W0 + C_W / D) * U0 ≤ (W0 + C_W / D) * U_cur :=
        mul_le_mul_of_nonneg_left (by linarith [hU_ge_U0, hU_step, hCQ_d]) (by linarith)
      have h3 : 0 ≤ (d_cur - U_cur) * ((W0 + C_W / D) - W_prev) :=
        mul_nonneg hdiff_d hWinf_def
      have hid : d_cur * (lam_t - W_prev) + W_prev * U_cur =
          d_cur * (lam_t - (W0 + C_W / D)) + (d_cur - U_cur) * ((W0 + C_W / D) - W_prev) +
          (W0 + C_W / D) * U_cur := by ring
      linarith only [hcert_lamt, h1, h2, h3, hid]
    · have hd_U : d_cur * (U_cur - U_prev) = C_Q := by
        rw [hU_step]; exact mul_div_cancel₀ _ (ne_of_gt hd_cur_pos)
      rw [hd_U]
      have hUcur_ge : U0 ≤ U_cur := by linarith [hU_ge_U0, hU_step, hCQ_d]
      have hprod : U0 * U0 ≤ U_prev * U_cur :=
        mul_le_mul hU_ge_U0 hUcur_ge (by linarith) (by linarith)
      linarith only [hcert_Qt, hprod]
    · have h1 : 2 * D + U0 ≤ d_cur + U_prev := by linarith
      have h2 : 0 ≤ 2 * D + U0 := by linarith
      have hsq : (2 * D + U0) ^ 2 ≤ (d_cur + U_prev) ^ 2 := by nlinarith only [h1, h2]
      linarith only [hcert_monot, hsq]
    · -- 0 < (d_cur + U_prev - 2*lam_t)*(2*lam_t^2) - d_cur*U_prev + 1
      -- = d_cur*(2*lam_t^2 - U_prev) + (U_prev - 2*lam_t)*(2*lam_t^2) + 1
      -- Since 2*lam_t^2 ≥ U_prev and d_cur ≥ 16 and U_prev ≥ 2 and lam_t < 2:
      -- wait: check (U_prev - 2*lam_t) could be negative (~ -0.8), while d_cur*(2*lam_t^2 - U_prev) ≥ 16*(3.99 - 2.13) > 29!
      -- Let's prove cleanly: d_cur*(2*lam_t^2 - U_prev) ≥ 0, wait: what if 2*lam_t^2 - U_prev is small?
      -- Actually lam_t ≥ W0 ≥ 1 => 2*lam_t^2 ≥ U_prev, and even simpler:
      -- (d_cur + U_prev - 2*lam_t)*(2*lam_t^2) - d_cur*U_prev + 1
      -- = (d_cur - 2*lam_t)*(2*lam_t^2 - U_prev) + U_prev*(2*lam_t^2 - 2*lam_t) + 1 > 0!!
      -- CHECK THAT IDENTITY!!
      -- (d_cur - 2*lam_t)*(2*lam_t^2 - U_prev) ≥ 0 (since d_cur ≥ 16 > 4 > 2*lam_t and 2*lam_t^2 ≥ U_prev!),
      -- AND 2*lam_t^2 - 2*lam_t = 2*lam_t*(lam_t - 1) ≥ 0 (since lam_t ≥ W0 ≥ 1)!!
      -- SO THE ENTIRE EXPRESSION IS ≥ 0 + 0 + 1 = 1 > 0!!
      have hid : (d_cur + U_prev - 2 * lam_t) * (2 * lam_t ^ 2) - d_cur * U_prev + 1 =
          (d_cur - 2 * lam_t) * (2 * lam_t ^ 2 - U_prev) +
          U_prev * (2 * lam_t * (lam_t - 1)) + 1 := by ring
      have ht1 : 0 ≤ (d_cur - 2 * lam_t) * (2 * lam_t ^ 2 - U_prev) :=
        mul_nonneg (by linarith) (by linarith)
      have ht2 : 0 ≤ U_prev * (2 * lam_t * (lam_t - 1)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith only [hid, ht1, ht2]

theorem cert_exact_2q_finite (S : CoupledSystem)
    (hQ2 : S.QBound 2 2) (hL2_exact : S.LBound 2 ((1 + Real.sqrt 3) / 2)) :
    (∀ n, 2 ≤ n → n ≤ 14 → S.LBound n ((706467 : ℝ) / 500000) ∧ S.QBound n ((515863 : ℝ) / 250000)) ∧
    S.QBound 3 ((2014999 : ℝ) / 1000000) ∧ S.LBound 14 ((706467 : ℝ) / 500000) ∧ S.QBound 14 ((515863 : ℝ) / 250000) := by
  have hL2 : S.LBound 2 ((683013 : ℝ) / 500000) := by
    refine S.LBound_mono 2 hL2_exact ?_
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have h3 : S.LBound 3 ((1390537 : ℝ) / 1000000) ∧ S.QBound 3 ((2014999 : ℝ) / 1000000) := by
    exact step_coupled_rat S 3 (by omega) ((683013 : ℝ) / 500000) (2 : ℝ) ((1390537 : ℝ) / 1000000) ((2014999 : ℝ) / 1000000) ((1357999 : ℝ) / 1000000) ((206663 : ℝ) / 500000) hL2 hQ2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : S.LBound 4 ((1401971 : ℝ) / 1000000) ∧ S.QBound 4 ((2037949 : ℝ) / 1000000) := by
    exact step_coupled_rat S 4 (by omega) ((1390537 : ℝ) / 1000000) ((2014999 : ℝ) / 1000000) ((1401971 : ℝ) / 1000000) ((2037949 : ℝ) / 1000000) ((696867 : ℝ) / 500000) ((154479 : ℝ) / 500000) h3.1 h3.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : S.LBound 5 ((140751 : ℝ) / 100000) ∧ S.QBound 5 ((2050513 : ℝ) / 1000000) := by
    exact step_coupled_rat S 5 (by omega) ((1401971 : ℝ) / 1000000) ((2037949 : ℝ) / 1000000) ((140751 : ℝ) / 100000) ((2050513 : ℝ) / 1000000) ((280821 : ℝ) / 200000) ((140537 : ℝ) / 500000) h4.1 h4.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : S.LBound 6 ((705119 : ℝ) / 500000) ∧ S.QBound 6 ((41139 : ℝ) / 20000) := by
    exact step_coupled_rat S 6 (by omega) ((140751 : ℝ) / 100000) ((2050513 : ℝ) / 1000000) ((705119 : ℝ) / 500000) ((41139 : ℝ) / 20000) ((704329 : ℝ) / 500000) ((53901 : ℝ) / 200000) h5.1 h5.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : S.LBound 7 ((176449 : ℝ) / 125000) ∧ S.QBound 7 ((1030099 : ℝ) / 500000) := by
    exact step_coupled_rat S 7 (by omega) ((705119 : ℝ) / 500000) ((41139 : ℝ) / 20000) ((176449 : ℝ) / 125000) ((1030099 : ℝ) / 500000) ((352707 : ℝ) / 250000) ((132063 : ℝ) / 500000) h6.1 h6.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : S.LBound 8 ((1412267 : ℝ) / 1000000) ∧ S.QBound 8 ((2061829 : ℝ) / 1000000) := by
    exact step_coupled_rat S 8 (by omega) ((176449 : ℝ) / 125000) ((1030099 : ℝ) / 500000) ((1412267 : ℝ) / 1000000) ((2061829 : ℝ) / 1000000) ((1411891 : ℝ) / 1000000) ((261521 : ℝ) / 1000000) h7.1 h7.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : S.LBound 9 ((353151 : ℝ) / 250000) ∧ S.QBound 9 ((2062647 : ℝ) / 1000000) := by
    exact step_coupled_rat S 9 (by omega) ((1412267 : ℝ) / 1000000) ((2061829 : ℝ) / 1000000) ((353151 : ℝ) / 250000) ((2062647 : ℝ) / 1000000) ((706209 : ℝ) / 500000) ((65059 : ℝ) / 250000) h8.1 h8.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : S.LBound 10 ((1412773 : ℝ) / 1000000) ∧ S.QBound 10 ((1031529 : ℝ) / 500000) := by
    exact step_coupled_rat S 10 (by omega) ((353151 : ℝ) / 250000) ((2062647 : ℝ) / 1000000) ((1412773 : ℝ) / 1000000) ((1031529 : ℝ) / 500000) ((35317 : ℝ) / 25000) ((259603 : ℝ) / 1000000) h9.1 h9.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : S.LBound 11 ((706429 : ℝ) / 500000) ∧ S.QBound 11 ((412653 : ℝ) / 200000) := by
    exact step_coupled_rat S 11 (by omega) ((1412773 : ℝ) / 1000000) ((1031529 : ℝ) / 500000) ((706429 : ℝ) / 500000) ((412653 : ℝ) / 200000) ((1412811 : ℝ) / 1000000) ((32411 : ℝ) / 125000) h10.1 h10.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : S.LBound 12 ((1412901 : ℝ) / 1000000) ∧ S.QBound 12 ((206337 : ℝ) / 100000) := by
    exact step_coupled_rat S 12 (by omega) ((706429 : ℝ) / 500000) ((412653 : ℝ) / 200000) ((1412901 : ℝ) / 1000000) ((206337 : ℝ) / 100000) ((1412877 : ℝ) / 1000000) ((259131 : ℝ) / 1000000) h11.1 h11.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : S.LBound 13 ((1412923 : ℝ) / 1000000) ∧ S.QBound 13 ((32241 : ℝ) / 15625) := by
    exact step_coupled_rat S 13 (by omega) ((1412901 : ℝ) / 1000000) ((206337 : ℝ) / 100000) ((1412923 : ℝ) / 1000000) ((32241 : ℝ) / 15625) ((1412911 : ℝ) / 1000000) ((5181 : ℝ) / 20000) h12.1 h12.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : S.LBound 14 ((706467 : ℝ) / 500000) ∧ S.QBound 14 ((515863 : ℝ) / 250000) := by
    exact step_coupled_rat S 14 (by omega) ((1412923 : ℝ) / 1000000) ((32241 : ℝ) / 15625) ((706467 : ℝ) / 500000) ((515863 : ℝ) / 250000) ((22077 : ℝ) / 15625) ((259011 : ℝ) / 1000000) h13.1 h13.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h3.2, h14.1, h14.2⟩
  intro n hn2 hn14
  interval_cases n
  · exact ⟨S.LBound_mono 2 hL2 (by norm_num), S.QBound_mono 2 hQ2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 3 h3.1 (by norm_num), S.QBound_mono 3 h3.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 4 h4.1 (by norm_num), S.QBound_mono 4 h4.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 5 h5.1 (by norm_num), S.QBound_mono 5 h5.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 6 h6.1 (by norm_num), S.QBound_mono 6 h6.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 7 h7.1 (by norm_num), S.QBound_mono 7 h7.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 8 h8.1 (by norm_num), S.QBound_mono 8 h8.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 9 h9.1 (by norm_num), S.QBound_mono 9 h9.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 10 h10.1 (by norm_num), S.QBound_mono 10 h10.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 11 h11.1 (by norm_num), S.QBound_mono 11 h11.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 12 h12.1 (by norm_num), S.QBound_mono 12 h12.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 13 h13.1 (by norm_num), S.QBound_mono 13 h13.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 14 h14.1 (by norm_num), S.QBound_mono 14 h14.2 (by norm_num)⟩

theorem cert_from_q4_only_finite (S : CoupledSystem)
    (hQ2 : S.QBound 2 2) (hL2_q4 : S.LBound 2 ((1 + Real.sqrt 21) / 4)) :
    (∀ n, 2 ≤ n → n ≤ 14 → S.LBound n ((1439157 : ℝ) / 1000000) ∧ S.QBound n ((2121221 : ℝ) / 1000000)) ∧
    S.QBound 3 ((411867 : ℝ) / 200000) ∧ S.LBound 14 ((1439157 : ℝ) / 1000000) ∧ S.QBound 14 ((2121221 : ℝ) / 1000000) := by
  have hL2 : S.LBound 2 ((348911 : ℝ) / 250000) := by
    refine S.LBound_mono 2 hL2_q4 ?_
    have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
    nlinarith
  have h3 : S.LBound 3 ((709117 : ℝ) / 500000) ∧ S.QBound 3 ((411867 : ℝ) / 200000) := by
    exact step_coupled_rat S 3 (by omega) ((348911 : ℝ) / 250000) (2 : ℝ) ((709117 : ℝ) / 500000) ((411867 : ℝ) / 200000) ((87789 : ℝ) / 62500) ((146941 : ℝ) / 500000) hL2 hQ2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : S.LBound 4 ((285777 : ℝ) / 200000) ∧ S.QBound 4 ((83623 : ℝ) / 40000) := by
    exact step_coupled_rat S 4 (by omega) ((709117 : ℝ) / 500000) ((411867 : ℝ) / 200000) ((285777 : ℝ) / 200000) ((83623 : ℝ) / 40000) ((1423843 : ℝ) / 1000000) ((7859 : ℝ) / 31250) h3.1 h3.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : S.LBound 5 ((358517 : ℝ) / 250000) ∧ S.QBound 5 ((1052997 : ℝ) / 500000) := by
    exact step_coupled_rat S 5 (by omega) ((285777 : ℝ) / 200000) ((83623 : ℝ) / 40000) ((358517 : ℝ) / 250000) ((1052997 : ℝ) / 500000) ((1431709 : ℝ) / 1000000) ((237073 : ℝ) / 1000000) h4.1 h4.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : S.LBound 6 ((718313 : ℝ) / 500000) ∧ S.QBound 6 ((2113637 : ℝ) / 1000000) := by
    exact step_coupled_rat S 6 (by omega) ((358517 : ℝ) / 250000) ((1052997 : ℝ) / 500000) ((718313 : ℝ) / 500000) ((2113637 : ℝ) / 1000000) ((358869 : ℝ) / 250000) ((230317 : ℝ) / 1000000) h5.1 h5.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : S.LBound 7 ((1437897 : ℝ) / 1000000) ∧ S.QBound 7 ((1058721 : ℝ) / 500000) := by
    exact step_coupled_rat S 7 (by omega) ((718313 : ℝ) / 500000) ((2113637 : ℝ) / 1000000) ((1437897 : ℝ) / 1000000) ((1058721 : ℝ) / 500000) ((1437329 : ℝ) / 1000000) ((226997 : ℝ) / 1000000) h6.1 h6.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : S.LBound 8 ((1438531 : ℝ) / 1000000) ∧ S.QBound 8 ((2119341 : ℝ) / 1000000) := by
    exact step_coupled_rat S 8 (by omega) ((1437897 : ℝ) / 1000000) ((1058721 : ℝ) / 500000) ((1438531 : ℝ) / 1000000) ((2119341 : ℝ) / 1000000) ((179781 : ℝ) / 125000) ((225353 : ℝ) / 1000000) h7.1 h7.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : S.LBound 9 ((22482 : ℝ) / 15625) ∧ S.QBound 9 ((2120291 : ℝ) / 1000000) := by
    exact step_coupled_rat S 9 (by omega) ((1438531 : ℝ) / 1000000) ((2119341 : ℝ) / 1000000) ((22482 : ℝ) / 15625) ((2120291 : ℝ) / 1000000) ((1438707 : ℝ) / 1000000) ((224529 : ℝ) / 1000000) h8.1 h8.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : S.LBound 10 ((1439007 : ℝ) / 1000000) ∧ S.QBound 10 ((2120767 : ℝ) / 1000000) := by
    exact step_coupled_rat S 10 (by omega) ((22482 : ℝ) / 15625) ((2120291 : ℝ) / 1000000) ((1439007 : ℝ) / 1000000) ((2120767 : ℝ) / 1000000) ((179867 : ℝ) / 125000) ((112061 : ℝ) / 500000) h9.1 h9.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : S.LBound 11 ((1439087 : ℝ) / 1000000) ∧ S.QBound 11 ((1060503 : ℝ) / 500000) := by
    exact step_coupled_rat S 11 (by omega) ((1439007 : ℝ) / 1000000) ((2120767 : ℝ) / 1000000) ((1439087 : ℝ) / 1000000) ((1060503 : ℝ) / 500000) ((1439051 : ℝ) / 1000000) ((55979 : ℝ) / 250000) h10.1 h10.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : S.LBound 12 ((1439127 : ℝ) / 1000000) ∧ S.QBound 12 ((2121127 : ℝ) / 1000000) := by
    exact step_coupled_rat S 12 (by omega) ((1439087 : ℝ) / 1000000) ((1060503 : ℝ) / 500000) ((1439127 : ℝ) / 1000000) ((2121127 : ℝ) / 1000000) ((1439109 : ℝ) / 1000000) ((111907 : ℝ) / 500000) h11.1 h11.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : S.LBound 13 ((1439147 : ℝ) / 1000000) ∧ S.QBound 13 ((2121189 : ℝ) / 1000000) := by
    exact step_coupled_rat S 13 (by omega) ((1439127 : ℝ) / 1000000) ((2121127 : ℝ) / 1000000) ((1439147 : ℝ) / 1000000) ((2121189 : ℝ) / 1000000) ((1439139 : ℝ) / 1000000) ((223759 : ℝ) / 1000000) h12.1 h12.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : S.LBound 14 ((1439157 : ℝ) / 1000000) ∧ S.QBound 14 ((2121221 : ℝ) / 1000000) := by
    exact step_coupled_rat S 14 (by omega) ((1439147 : ℝ) / 1000000) ((2121189 : ℝ) / 1000000) ((1439157 : ℝ) / 1000000) ((2121221 : ℝ) / 1000000) ((1439153 : ℝ) / 1000000) ((223741 : ℝ) / 1000000) h13.1 h13.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h3.2, h14.1, h14.2⟩
  intro n hn2 hn14
  interval_cases n
  · exact ⟨S.LBound_mono 2 hL2 (by norm_num), S.QBound_mono 2 hQ2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 3 h3.1 (by norm_num), S.QBound_mono 3 h3.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 4 h4.1 (by norm_num), S.QBound_mono 4 h4.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 5 h5.1 (by norm_num), S.QBound_mono 5 h5.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 6 h6.1 (by norm_num), S.QBound_mono 6 h6.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 7 h7.1 (by norm_num), S.QBound_mono 7 h7.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 8 h8.1 (by norm_num), S.QBound_mono 8 h8.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 9 h9.1 (by norm_num), S.QBound_mono 9 h9.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 10 h10.1 (by norm_num), S.QBound_mono 10 h10.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 11 h11.1 (by norm_num), S.QBound_mono 11 h11.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 12 h12.1 (by norm_num), S.QBound_mono 12 h12.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 13 h13.1 (by norm_num), S.QBound_mono 13 h13.2 (by norm_num)⟩
  · exact ⟨S.LBound_mono 14 h14.1 (by norm_num), S.QBound_mono 14 h14.2 (by norm_num)⟩

/--
**Theorem 3A (Uniform Bound with Exact Two-Qubit Base `Q_4 = 2`, `L_4 = (1 + √3)/2`).**
For every `n ≥ 2` (`d = 2^n`),
- `L_{2^n} ≤ 1446855291 / 1024000000 < 1.412945 < √2`,
- `Q_8 ≤ 2014999 / 1000000 = 2.014999`,
- `Q_{2^n} ≤ 2113001723 / 1024000000 < 2.063479`,
raising the uniform purity threshold constant to `a_* = 1024000000 / 2113001723 > 0.484618`.
-/
theorem uniform_bound_exact_2q (S : CoupledSystem)
    (hQ2 : S.QBound 2 2) (hL2 : S.LBound 2 ((1 + Real.sqrt 3) / 2)) :
    (∀ n, 2 ≤ n → S.LBound n ((1446855291 : ℝ) / 1024000000) ∧ S.QBound n ((2113001723 : ℝ) / 1024000000)) ∧
    S.QBound 3 ((2014999 : ℝ) / 1000000) := by
  have hfin := cert_exact_2q_finite S hQ2 hL2
  have htail := tail_coupled_induction S 14 (by omega)
    ((706467 : ℝ) / 500000) ((515863 : ℝ) / 250000) ((87 : ℝ) / 500) ((43 : ℝ) / 100) ((28261 : ℝ) / 20000) ((323 : ℝ) / 1250)
    hfin.2.2.1 hfin.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hfin.2.1⟩
  intro n hn2
  by_cases hn14 : n ≤ 14
  · have h := hfin.1 n hn2 hn14
    exact ⟨S.LBound_mono n h.1 (by norm_num), S.QBound_mono n h.2 (by norm_num)⟩
  · push Not at hn14
    obtain ⟨k, rfl⟩ : ∃ k, n = 14 + k := ⟨n - 14, by omega⟩
    have hk := htail k
    have hpos : (0 : ℝ) < ((2 ^ (14 + k) : ℕ) : ℝ) := by positivity
    refine ⟨S.LBound_mono (14 + k) hk.1 ?_, S.QBound_mono (14 + k) hk.2 ?_⟩
    · have h1 : (0 : ℝ) ≤ ((87 : ℝ) / 500) / ((2 ^ (14 + k) : ℕ) : ℝ) :=
        div_nonneg (by norm_num) (le_of_lt hpos)
      have h2 : ((706467 : ℝ) / 500000) + ((87 : ℝ) / 500) * (1 / ((2 ^ 14 : ℕ) : ℝ) - 1 / ((2 ^ (14 + k) : ℕ) : ℝ)) =
          ((1446855291 : ℝ) / 1024000000) - ((87 : ℝ) / 500) / ((2 ^ (14 + k) : ℕ) : ℝ) := by norm_num; ring
      linarith
    · have h1 : (0 : ℝ) ≤ ((43 : ℝ) / 100) / ((2 ^ (14 + k) : ℕ) : ℝ) :=
        div_nonneg (by norm_num) (le_of_lt hpos)
      have h2 : ((515863 : ℝ) / 250000) + ((43 : ℝ) / 100) * (1 / ((2 ^ 14 : ℕ) : ℝ) - 1 / ((2 ^ (14 + k) : ℕ) : ℝ)) =
          ((2113001723 : ℝ) / 1024000000) - ((43 : ℝ) / 100) / ((2 ^ (14 + k) : ℕ) : ℝ) := by norm_num; ring
      linarith

/--
**Theorem 3B (Uniform Bound from `Q_4 = 2` Alone).**
Using only `Q_4 = 2` (deducing `L_4 ≤ (1 + √21)/4` via `LBound2_of_QBound2`),
for every `n ≥ 2` (`d = 2^n`),
- `Q_8 ≤ 411867 / 200000 = 2.059335`,
- `Q_{2^n} ≤ 1086080777 / 512000000 < 2.121252`,
raising the uniform purity threshold constant to `a_*^(0) = 512000000 / 1086080777 > 0.471419`.
-/
theorem uniform_bound_from_q4_only (S : CoupledSystem) (hQ2 : S.QBound 2 2) :
    (∀ n, 2 ≤ n → S.LBound n ((2947413911 : ℝ) / 2048000000) ∧ S.QBound n ((1086080777 : ℝ) / 512000000)) ∧
    S.QBound 3 ((411867 : ℝ) / 200000) := by
  have hL2 := S.LBound2_of_QBound2 hQ2
  have hfin := cert_from_q4_only_finite S hQ2 hL2
  have htail := tail_coupled_induction S 14 (by omega)
    ((1439157 : ℝ) / 1000000) ((2121221 : ℝ) / 1000000) ((163 : ℝ) / 1000) ((1 : ℝ) / 2) ((143927 : ℝ) / 100000) ((11153 : ℝ) / 50000)
    hfin.2.2.1 hfin.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hfin.2.1⟩
  intro n hn2
  by_cases hn14 : n ≤ 14
  · have h := hfin.1 n hn2 hn14
    exact ⟨S.LBound_mono n h.1 (by norm_num), S.QBound_mono n h.2 (by norm_num)⟩
  · push Not at hn14
    obtain ⟨k, rfl⟩ : ∃ k, n = 14 + k := ⟨n - 14, by omega⟩
    have hk := htail k
    have hpos : (0 : ℝ) < ((2 ^ (14 + k) : ℕ) : ℝ) := by positivity
    refine ⟨S.LBound_mono (14 + k) hk.1 ?_, S.QBound_mono (14 + k) hk.2 ?_⟩
    · have h1 : (0 : ℝ) ≤ ((163 : ℝ) / 1000) / ((2 ^ (14 + k) : ℕ) : ℝ) :=
        div_nonneg (by norm_num) (le_of_lt hpos)
      have h2 : ((1439157 : ℝ) / 1000000) + ((163 : ℝ) / 1000) * (1 / ((2 ^ 14 : ℕ) : ℝ) - 1 / ((2 ^ (14 + k) : ℕ) : ℝ)) =
          ((2947413911 : ℝ) / 2048000000) - ((163 : ℝ) / 1000) / ((2 ^ (14 + k) : ℕ) : ℝ) := by norm_num; ring
      linarith
    · have h1 : (0 : ℝ) ≤ ((1 : ℝ) / 2) / ((2 ^ (14 + k) : ℕ) : ℝ) :=
        div_nonneg (by norm_num) (le_of_lt hpos)
      have h2 : ((2121221 : ℝ) / 1000000) + ((1 : ℝ) / 2) * (1 / ((2 ^ 14 : ℕ) : ℝ) - 1 / ((2 ^ (14 + k) : ℕ) : ℝ)) =
          ((1086080777 : ℝ) / 512000000) - ((1 : ℝ) / 2) / ((2 ^ (14 + k) : ℕ) : ℝ) := by norm_num; ring
      linarith

/--
**Theorem 4 (Purity Threshold Polarity Conversion).**
If every witness `A ∈ Λ_n` satisfies `Tr(A^2) ≤ U` (with `U > 0`, `d ≥ 2`, `d > 1 / U`),
and a trace-one operator `ρ` satisfies `Tr(ρ^2) ≤ 1 / (d - 1 / U)`, then
`Tr(A ρ) ≥ 0` (by Cauchy–Schwarz on `A - I/d` and `ρ - I/d`).
-/
theorem purity_threshold_conversion
    (d U trA2 trRho2 ip_centered : ℝ)
    (hd : 2 ≤ d) (hU : 1 ≤ U)
    (hA2 : trA2 ≤ U)
    (hA2_lo : 1 / d ≤ trA2)
    (hRho2_lo : 1 / d ≤ trRho2)
    (hRho2_hi : trRho2 ≤ 1 / (d - 1 / U))
    (hcs : ip_centered ^ 2 ≤ (trA2 - 1 / d) * (trRho2 - 1 / d)) :
    0 ≤ 1 / d + ip_centered := by
  have hd_pos : 0 < d := by linarith
  have hU_pos : 0 < U := by linarith
  have hdenom_pos : 0 < d - 1 / U := by
    have : 1 / U ≤ 1 := div_le_one_of_le₀ hU (le_of_lt hU_pos)
    linarith
  have hprod : (trA2 - 1 / d) * (trRho2 - 1 / d) ≤ (1 / d) ^ 2 := by
    have h1 : trA2 - 1 / d ≤ U - 1 / d := by linarith
    have h2 : trRho2 - 1 / d ≤ 1 / (d - 1 / U) - 1 / d := by linarith
    have h3 : (trA2 - 1 / d) * (trRho2 - 1 / d) ≤ (U - 1 / d) * (1 / (d - 1 / U) - 1 / d) :=
      mul_le_mul h1 h2 (by linarith) (by
        have : 1 / d ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hd_pos)
        linarith)
    have hUd1 : 0 < U * d - 1 := by nlinarith
    have hid : (U - 1 / d) * (1 / (d - 1 / U) - 1 / d) = (1 / d) ^ 2 := by
      have hd1 : d - 1 / U = (U * d - 1) / U := by field_simp [ne_of_gt hU_pos]
      rw [hd1]
      field_simp [ne_of_gt hd_pos, ne_of_gt hU_pos, ne_of_gt hUd1]
      ring
    linarith
  have hip2 : ip_centered ^ 2 ≤ (1 / d) ^ 2 := le_trans hcs hprod
  nlinarith [div_pos zero_lt_one hd_pos]

end E29MagicPurity.CoupledRecursion

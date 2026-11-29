import E27NonlocalMagic.Subadditivity
import E27NonlocalMagic.ComputationalBasis
import E27NonlocalMagic.ShellChannelBound
import E27NonlocalMagic.PauliFunctional
import E27NonlocalMagic.FlatSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Main Concrete Theorem for Open Quantum Problem E27 (Theorem 3)

This module proves **Theorem 3 (`universal_constant_strict_reduction`)** concretely on
`F_star n μ` and `F_CB n μ` for EVERY `n ≥ 1` and EVERY nonzero sorted nonnegative Schmidt
spectrum `μ : Fin (2 ^ n) → ℝ`, establishing:
  `F_star n μ ≤ (16 - 2^(-48)) * F_CB n μ`
and hence `c_1(μ) = log_2(F_star n μ / F_CB n μ) ≤ log_2(16 - 2^(-48)) < 4`.

Key v2.0 upgrades over v1:
- **Zero uninstantiated model**: proved directly on the concrete `F_star` and `F_CB` from
  `PauliFunctional.lean` and `ComputationalBasis.lean`.
- **Same-dimension `N`-qubit `beta_hat_stair` & explicit permutation `π`**: constructs
  `beta_hat_stair := zeroPad (n + 1) 5 beta_stair : Fin (2 ^ (n + 6)) → ℝ` on the EXACT same
  `N = n + 6` qubit space together with an explicit bijection `π : Fin (2 ^ (n + 6)) ≃ Fin (2 ^ (n + 6))`
  satisfying `∀ x, beta (perm x) ≤ beta_hat_stair x`, using `F_CB_zeroPad_eq` and `F_star_perm_eq`.
- **Minimal, explicit external hypotheses**: takes ONLY Sierant's three prior results
  (`SierantStaircaseOptimality`, `SierantMonotonicity`, `SierantShellChannelIdentity`).
-/

namespace E27NonlocalMagic

open Finset Real

/-- Sierant (arXiv:2609.13106v2, Prop. 12 / Eqs. (E1)–(E3)): three-channel identity for
nonnegative shell-constant vectors. -/
def SierantShellChannelIdentity : Prop :=
  ∀ (n : ℕ) (ν : Fin (2 ^ n) → ℝ) (w : ℕ → ℝ),
    (∀ x, 0 ≤ ν x) →
    (∀ k, 0 ≤ w k) →
    (∀ x : Fin (2 ^ n),
      (x.1 = 0 → (ν x) ^ 2 = w 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → 2 ^ (j - 1) ≤ x.1 → x.1 < 2 ^ j →
        shellSize j * (ν x) ^ 2 = w j)) →
    F_CB n ν = F_CB_channel_sum n w

/-- **Exact Rational Certificate 2 (Theorem 3, Universal Constant)**:
At `k = 5`, `C_sh = 705`, `δ₀ = 2^(-52)`:
1. `2 * 705 * 2^20 * 2^(-52) < (5 / 32)^8`
2. `(5 / 4 + 5 / 32)^8 < 16 - 2^(-48)`. -/
theorem universal_rational_cert :
    (2 * 705 * (2 : ℝ) ^ 20) * ((2 : ℝ) ^ 52)⁻¹ < (5 / 32 : ℝ) ^ 8 ∧
    ((5 / 4 : ℝ) + 5 / 32) ^ 8 < 16 - ((2 : ℝ) ^ 48)⁻¹ := by
  constructor <;> norm_num

/-- **Core Trade-Off Lemma (Theorem 3)**:
For any nonnegative reals `Fstar, Fcb, Fup, Fdel, Fgme, Fbet` with `Fcb > 0` satisfying
the five inequalities of the two-branch trade-off, `Fstar ≤ (16 - 2^(-48)) * Fcb`. -/
theorem universal_tradeoff_core
    {Fstar Fcb Fup Fdel Fgme Fbet : ℝ}
    (hFstar : 0 ≤ Fstar) (hFcb : 0 < Fcb) (_hFdel : 0 ≤ Fdel) (hFgme : 0 ≤ Fgme) (hFbet : 0 ≤ Fbet)
    (h1 : Fstar ≤ Fup)
    (h2 : Fup / 16 + Fdel ≤ Fcb)
    (h3 : Fstar ^ ((1 : ℝ) / 8) ≤ Fcb ^ ((1 : ℝ) / 8) + Fgme ^ ((1 : ℝ) / 8) + Fbet ^ ((1 : ℝ) / 8))
    (h4 : Fbet ≤ ((2 : ℝ) ^ 16)⁻¹ * Fcb)
    (h5 : Fgme ≤ 2 * 705 * (2 : ℝ) ^ 20 * Fdel) :
    Fstar ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * Fcb := by
  set δ₀ : ℝ := ((2 : ℝ) ^ 52)⁻¹
  by_cases hcase : δ₀ * Fcb ≤ Fdel
  · have hup : Fup ≤ 16 * (Fcb - Fdel) := by linarith
    have hbound : 16 * (Fcb - Fdel) ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * Fcb := by
      have h16 : 16 * δ₀ = ((2 : ℝ) ^ 48)⁻¹ := by norm_num [δ₀]
      rw [← h16]; linarith
    linarith
  · push Not at hcase
    have hcert := universal_rational_cert
    have hFbet_rpow : Fbet ^ ((1 : ℝ) / 8) ≤ (1 / 4 : ℝ) * Fcb ^ ((1 : ℝ) / 8) := by
      calc Fbet ^ ((1 : ℝ) / 8)
          ≤ (((2 : ℝ) ^ 16)⁻¹ * Fcb) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow hFbet h4 (by norm_num)
        _ = (((2 : ℝ) ^ 16)⁻¹) ^ ((1 : ℝ) / 8) * Fcb ^ ((1 : ℝ) / 8) :=
            Real.mul_rpow (by positivity) (le_of_lt hFcb)
        _ = (1 / 4 : ℝ) * Fcb ^ ((1 : ℝ) / 8) := by
            congr 1
            have h16 : (((2 : ℝ) ^ 16)⁻¹) = (1 / 4 : ℝ) ^ (8 : ℕ) := by norm_num
            rw [h16, ← Real.rpow_natCast (1 / 4 : ℝ) 8, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hFgme_le : Fgme ≤ (5 / 32 : ℝ) ^ 8 * Fcb := by
      calc Fgme
          ≤ 2 * 705 * (2 : ℝ) ^ 20 * Fdel := h5
        _ ≤ 2 * 705 * (2 : ℝ) ^ 20 * (δ₀ * Fcb) :=
            mul_le_mul_of_nonneg_left (le_of_lt hcase) (by positivity)
        _ = (2 * 705 * (2 : ℝ) ^ 20 * δ₀) * Fcb := by ring
        _ ≤ (5 / 32 : ℝ) ^ 8 * Fcb :=
            mul_le_mul_of_nonneg_right (le_of_lt hcert.1) (le_of_lt hFcb)
    have hFgme_rpow : Fgme ^ ((1 : ℝ) / 8) ≤ (5 / 32 : ℝ) * Fcb ^ ((1 : ℝ) / 8) := by
      calc Fgme ^ ((1 : ℝ) / 8)
          ≤ ((5 / 32 : ℝ) ^ 8 * Fcb) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow hFgme hFgme_le (by norm_num)
        _ = ((5 / 32 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) * Fcb ^ ((1 : ℝ) / 8) :=
            Real.mul_rpow (by positivity) (le_of_lt hFcb)
        _ = (5 / 32 : ℝ) * Fcb ^ ((1 : ℝ) / 8) := by
            congr 1
            rw [← Real.rpow_natCast (5 / 32 : ℝ) 8, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hrpow : Fstar ^ ((1 : ℝ) / 8) ≤ ((5 / 4 : ℝ) + 5 / 32) * Fcb ^ ((1 : ℝ) / 8) := by
      linarith
    have hpow8 : (Fstar ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) ≤
        (((5 / 4 : ℝ) + 5 / 32) * Fcb ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hFstar _) hrpow 8
    have hlhs : (Fstar ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = Fstar := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hFstar]; norm_num
    have hrhs : (((5 / 4 : ℝ) + 5 / 32) * Fcb ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) =
        ((5 / 4 : ℝ) + 5 / 32) ^ 8 * Fcb := by
      rw [mul_pow, ← Real.rpow_natCast (Fcb ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (le_of_lt hFcb)]
      norm_num
    rw [hlhs, hrhs] at hpow8
    have hfinal : ((5 / 4 : ℝ) + 5 / 32) ^ 8 * Fcb ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * Fcb :=
      mul_le_mul_of_nonneg_right (le_of_lt hcert.2) (le_of_lt hFcb)
    linarith

/-- Concrete eighth-root subadditivity of `F_CB` (immediate corollary of `G_mat_eighth_root_subadd`
at `V = I`). -/
theorem F_CB_eighth_root_subadd (n : ℕ) (α β : Fin (2 ^ n) → ℝ) :
    (F_CB n (fun x => α x + β x)) ^ ((1 : ℝ) / 8) ≤
      (F_CB n α) ^ ((1 : ℝ) / 8) + (F_CB n β) ^ ((1 : ℝ) / 8) := by
  rw [← G_mat_diag_eq_F_CB, ← G_mat_diag_eq_F_CB, ← G_mat_diag_eq_F_CB, diagReal_add]
  exact G_mat_eighth_root_subadd n (diagReal n α) (diagReal n β)
    (diagReal_isHermitian n α) (diagReal_isHermitian n β)

/-- Dyadic shell index: `0` for `x = 0`, and `Nat.log 2 x + 1` for `x ≥ 1`
(so `x ∈ [2^(j-1), 2^j)` iff `shellIdx x = j`). -/
def shellIdx (x : ℕ) : ℕ :=
  if x = 0 then 0 else Nat.log 2 x + 1

lemma shellIdx_eq_of_mem {x j : ℕ} (hj : 1 ≤ j) (h1 : 2 ^ (j - 1) ≤ x) (h2 : x < 2 ^ j) :
    shellIdx x = j := by
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ (j - 1) := by positivity
    omega
  unfold shellIdx
  rw [if_neg hx0]
  have hlog : Nat.log 2 x = j - 1 := by
    apply le_antisymm
    · have h2' : x < 2 ^ (j - 1 + 1) := by rwa [show j - 1 + 1 = j by omega]
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hx0 h2')
    · exact Nat.le_log_of_pow_le (by norm_num) h1
  omega

lemma shellIdx_mono {x y : ℕ} (hxy : x ≤ y) : shellIdx x ≤ shellIdx y := by
  unfold shellIdx
  by_cases hx : x = 0
  · subst hx; simp
  · have hy : y ≠ 0 := by omega
    rw [if_neg hx, if_neg hy]
    exact Nat.add_le_add_right (Nat.log_mono_right hxy) 1

lemma shellIdx_le_of_lt_pow {x N : ℕ} (hx : x < 2 ^ N) : shellIdx x ≤ N := by
  unfold shellIdx
  split_ifs with h
  · exact Nat.zero_le N
  · have := Nat.log_lt_of_lt_pow h hx
    omega

lemma pow_pred_shellIdx_le {x : ℕ} (hx : x ≠ 0) : 2 ^ (shellIdx x - 1) ≤ x := by
  unfold shellIdx
  rw [if_neg hx]
  simpa using Nat.pow_log_le_self 2 hx

lemma lt_pow_shellIdx {x : ℕ} (hx : x ≠ 0) : x < 2 ^ (shellIdx x) := by
  unfold shellIdx
  rw [if_neg hx]
  exact Nat.lt_pow_succ_log_self (by norm_num) x

/-- Helper: extending a bijection between two decidable subsets `A, B ⊆ Fin M` to a
full bijection `Fin M ≃ Fin M`. -/
noncomputable def extendSubsetEquiv {M : ℕ} {p q : Fin M → Prop}
    [DecidablePred p] [DecidablePred q]
    (e : { x : Fin M // p x } ≃ { y : Fin M // q y }) : Fin M ≃ Fin M := by
  have hcard : Fintype.card { x : Fin M // ¬ p x } = Fintype.card { y : Fin M // ¬ q y } := by
    have h1 := Fintype.card_subtype_compl p
    have h2 := Fintype.card_subtype_compl q
    have h3 : Fintype.card { x : Fin M // p x } = Fintype.card { y : Fin M // q y } :=
      Fintype.card_congr e
    omega
  let eCompl : { x : Fin M // ¬ p x } ≃ { y : Fin M // ¬ q y } :=
    Fintype.equivOfCardEq hcard
  exact (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e eCompl).trans (Equiv.sumCompl q))

lemma extendSubsetEquiv_apply_pos {M : ℕ} {p q : Fin M → Prop}
    [DecidablePred p] [DecidablePred q]
    (e : { x : Fin M // p x } ≃ { y : Fin M // q y })
    (x : Fin M) (hx : p x) :
    extendSubsetEquiv e x = (e ⟨x, hx⟩).1 := by
  unfold extendSubsetEquiv
  simp [Equiv.sumCompl_symm_apply_of_pos hx]

lemma extendSubsetEquiv_apply_neg_not_q {M : ℕ} {p q : Fin M → Prop}
    [DecidablePred p] [DecidablePred q]
    (e : { x : Fin M // p x } ≃ { y : Fin M // q y })
    (x : Fin M) (hx : ¬ p x) :
    ¬ q (extendSubsetEquiv e x) := by
  unfold extendSubsetEquiv
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact Subtype.prop (p := fun y => ¬ q y) _

lemma F_CB_pos_of_pos_zero {n : ℕ} {μ : Fin (2 ^ n) → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) (h0 : 0 < μ ⟨0, by positivity⟩) : 0 < F_CB n μ := by
  let z0 : Fin (2 ^ n) := ⟨0, by positivity⟩
  have hfx : fxor z0 z0 = z0 := by ext; simp [fxor, z0]
  have hS0 : 0 < S_cb n μ z0 z0 := by
    unfold S_cb
    have hz0 : 0 < μ z0 := h0
    have hterm : 0 < μ z0 * μ (fxor z0 z0) * μ (fxor z0 z0) * μ (fxor (fxor z0 z0) z0) := by
      rw [hfx, hfx]; exact mul_pos (mul_pos (mul_pos hz0 hz0) hz0) hz0
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun x : Fin (2 ^ n) =>
        μ x * μ (fxor x z0) * μ (fxor x z0) * μ (fxor (fxor x z0) z0))
        (fun x _ => mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _))
        (Finset.mem_univ z0))
  unfold F_CB
  have h00 : 0 < S_cb n μ z0 z0 ^ 2 := sq_pos_of_pos hS0
  have hinner : 0 < ∑ v : Fin (2 ^ n), S_cb n μ z0 v ^ 2 :=
    lt_of_lt_of_le h00 (Finset.single_le_sum (fun v _ => sq_nonneg _) (Finset.mem_univ z0))
  exact lt_of_lt_of_le hinner
    (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _) (Finset.mem_univ z0))

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (Concrete Unconditional Strict Reduction of Sierant's Universal Constant `4`)**:
For EVERY `n ≥ 1` and EVERY nonnegative, nonincreasing, nonzero Schmidt spectrum
`μ : Fin (2 ^ n) → ℝ`,
  `F_star n μ ≤ (16 - 2^(-48)) * F_CB n μ`.
Parameterized ONLY by Sierant's three prior results (`SierantStaircaseOptimality`,
`SierantMonotonicity`, `SierantShellChannelIdentity`). -/
theorem universal_constant_strict_reduction
    (hStair : SierantStaircaseOptimality)
    (hMono : SierantMonotonicity)
    (hChan : SierantShellChannelIdentity)
    (n : ℕ) (hn : 1 ≤ n) (μ : Fin (2 ^ n) → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x)
    (hμ_anti : ∀ x y : Fin (2 ^ n), x.1 ≤ y.1 → μ y ≤ μ x)
    (hμ_nz : ∃ x, 0 < μ x) :
    F_star n μ ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * F_CB n μ := by
  -- Step 0: Bell-pair inflation by 6 qubits to `N = n + 6 ≥ 7`
  set N := n + 6 with hN
  let tmu : Fin (2 ^ N) → ℝ := inflate n 6 μ
  have htmu_nn : ∀ x, 0 ≤ tmu x := fun x => hμ_nn _
  have htmu_anti : ∀ x y : Fin (2 ^ N), x.1 ≤ y.1 → tmu y ≤ tmu x := fun x y hxy =>
    hμ_anti _ _ (Nat.div_le_div_right hxy)
  have htmu_0 : ∀ x : Fin (2 ^ N), x.1 < 64 → tmu x = μ ⟨0, by positivity⟩ := by
    intro x hx
    unfold tmu inflate
    congr 1; ext; dsimp only
    exact Nat.div_eq_of_lt (by simpa using hx)
  have hμ0_pos : 0 < μ ⟨0, by positivity⟩ := by
    rcases hμ_nz with ⟨x, hx⟩
    exact lt_of_lt_of_le hx (hμ_anti ⟨0, by positivity⟩ x (Nat.zero_le _))
  -- It suffices to prove the bound on `tmu` on `N = n + 6` qubits!
  suffices hmain : F_star N tmu ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * F_CB N tmu by
    have hinf_star := F_star_inflate_ge n 6 μ
    have hinf_cb := F_CB_tensor_ones n 6 μ
    have h64_pos : (0 : ℝ) < ((2 ^ 6 : ℕ) : ℝ) ^ 4 := by positivity
    have hprod : ((2 ^ 6 : ℕ) : ℝ) ^ 4 * F_star n μ ≤
        ((2 ^ 6 : ℕ) : ℝ) ^ 4 * ((16 - ((2 : ℝ) ^ 48)⁻¹) * F_CB n μ) := by
      calc ((2 ^ 6 : ℕ) : ℝ) ^ 4 * F_star n μ
          ≤ F_star N tmu := hinf_star
        _ ≤ (16 - ((2 : ℝ) ^ 48)⁻¹) * F_CB N tmu := hmain
        _ = (16 - ((2 : ℝ) ^ 48)⁻¹) * (((2 ^ 6 : ℕ) : ℝ) ^ 4 * F_CB n μ) := by rw [hinf_cb]
        _ = ((2 ^ 6 : ℕ) : ℝ) ^ 4 * ((16 - ((2 : ℝ) ^ 48)⁻¹) * F_CB n μ) := by ring
    exact le_of_mul_le_mul_left hprod h64_pos
  have hFCB_tmu_pos : 0 < F_CB N tmu :=
    F_CB_pos_of_pos_zero htmu_nn (by rw [htmu_0 _ (by norm_num)]; exact hμ0_pos)
  -- Step 1: Define shell endpoint values `a j`, `b j`, `m j` and staircases `nu_up`, `eta`, `gamma`, `beta`
  let a : ℕ → ℝ := fun j =>
    if h : 2 ^ (j - 1) < 2 ^ N then tmu ⟨2 ^ (j - 1), h⟩ else 0
  let b : ℕ → ℝ := fun j =>
    if h : 2 ^ j - 1 < 2 ^ N ∧ j < N then tmu ⟨2 ^ j - 1, h.1⟩ else 0
  let m : ℕ → ℝ := fun j =>
    if h : 2 ^ (j - 1) + 2 ^ (j - 6) - 1 < 2 ^ N then tmu ⟨2 ^ (j - 1) + 2 ^ (j - 6) - 1, h⟩ else 0
  let nu_up : Fin (2 ^ N) → ℝ := fun x =>
    if x.1 = 0 then tmu ⟨0, by positivity⟩ else a (shellIdx x.1)
  let eta : Fin (2 ^ N) → ℝ := fun x =>
    if x.1 = 0 then tmu ⟨0, by positivity⟩ else b (shellIdx x.1)
  let Delta : Fin (2 ^ N) → ℝ := fun x => tmu x - eta x
  let gamma : Fin (2 ^ N) → ℝ := fun x =>
    if x.1 < 64 then tmu ⟨0, by positivity⟩ else m (shellIdx x.1)
  let beta : Fin (2 ^ N) → ℝ := fun x =>
    if 7 ≤ shellIdx x.1 ∧ x.1 < 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 6) then a (shellIdx x.1) else 0
  -- Basic nonnegativity & ordering facts
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; split_ifs <;> first | exact htmu_nn _ | norm_num
  have hb_nn : ∀ j, 0 ≤ b j := fun j => by dsimp [b]; split_ifs <;> first | exact htmu_nn _ | norm_num
  have hm_nn : ∀ j, 0 ≤ m j := fun j => by dsimp [m]; split_ifs <;> first | exact htmu_nn _ | norm_num
  have ha_anti : ∀ j1 j2, 1 ≤ j1 → j1 ≤ j2 → j2 ≤ N → a j2 ≤ a j1 := by
    intro j1 j2 h1 h12 h2N
    dsimp [a]
    have hlt1 : 2 ^ (j1 - 1) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt2 : 2 ^ (j2 - 1) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [dif_pos hlt1, dif_pos hlt2]
    exact htmu_anti _ _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb_anti : ∀ j1 j2, 1 ≤ j1 → j1 ≤ j2 → j2 ≤ N → b j2 ≤ b j1 := by
    intro j1 j2 h1 h12 h2N
    dsimp [b]
    by_cases h2 : j2 < N
    · have h1' : j1 < N := by omega
      have hlt1 : 2 ^ j1 - 1 < 2 ^ N := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlt2 : 2 ^ j2 - 1 < 2 ^ N := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [dif_pos (show 2 ^ j2 - 1 < 2 ^ N ∧ j2 < N from ⟨hlt2, h2⟩), dif_pos (show 2 ^ j1 - 1 < 2 ^ N ∧ j1 < N from ⟨hlt1, h1'⟩)]
      exact htmu_anti _ _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h12) 1)
    · rw [dif_neg (by omega)]; split_ifs <;> first | exact htmu_nn _ | norm_num
  have hm_anti : ∀ j1 j2, 7 ≤ j1 → j1 ≤ j2 → j2 ≤ N → m j2 ≤ m j1 := by
    intro j1 j2 h1 h12 h2N
    dsimp [m]
    have hlt1 : 2 ^ (j1 - 1) + 2 ^ (j1 - 6) - 1 < 2 ^ N := by
      have : 2 ^ (j1 - 6) ≤ 2 ^ (j1 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (j1 - 1) + 2 ^ (j1 - 1) = 2 ^ j1 := by
        rw [← two_mul, ← pow_succ']; congr 1; omega
      have : 2 ^ j1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ (j1 - 6) := by positivity
      omega
    have hlt2 : 2 ^ (j2 - 1) + 2 ^ (j2 - 6) - 1 < 2 ^ N := by
      have : 2 ^ (j2 - 6) ≤ 2 ^ (j2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (j2 - 1) + 2 ^ (j2 - 1) = 2 ^ j2 := by
        rw [← two_mul, ← pow_succ']; congr 1; omega
      have : 2 ^ j2 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) h2N
      have : 0 < 2 ^ (j2 - 6) := by positivity
      omega
    rw [dif_pos hlt1, dif_pos hlt2]
    have hle1 : 2 ^ (j1 - 1) ≤ 2 ^ (j2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle2 : 2 ^ (j1 - 6) ≤ 2 ^ (j2 - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos1 : 0 < 2 ^ (j1 - 6) := by positivity
    have hpos2 : 0 < 2 ^ (j2 - 6) := by positivity
    exact htmu_anti _ _ (by dsimp only; omega)
  -- Pointwise inequalities: `0 ≤ eta ≤ tmu ≤ nu_up`, `eta ≤ gamma`, `tmu ≤ gamma + beta`
  have heta_nn : ∀ x, 0 ≤ eta x := fun x => by dsimp [eta]; split_ifs <;> first | exact htmu_nn _ | exact hb_nn _
  have heta_le_tmu : ∀ x, eta x ≤ tmu x := by
    intro x
    dsimp [eta]
    by_cases hx0 : x.1 = 0
    · rw [if_pos hx0]; have : x = ⟨0, by positivity⟩ := Fin.ext hx0; rw [this]; exact le_refl _
    · rw [if_neg hx0]
      dsimp [b]
      split_ifs with h
      · have hlt := lt_pow_shellIdx hx0
        exact htmu_anti x _ (by dsimp only; omega)
      · exact htmu_nn x
  have htmu_le_nu : ∀ x, tmu x ≤ nu_up x := by
    intro x
    dsimp [nu_up]
    by_cases hx0 : x.1 = 0
    · rw [if_pos hx0]; have : x = ⟨0, by positivity⟩ := Fin.ext hx0; rw [this]; exact le_refl _
    · rw [if_neg hx0]
      have hle := pow_pred_shellIdx_le hx0
      have hlt : 2 ^ (shellIdx x.1 - 1) < 2 ^ N := lt_of_le_of_lt hle x.2
      dsimp [a]; rw [dif_pos hlt]
      exact htmu_anti _ x hle
  have hDelta_nn : ∀ x, 0 ≤ Delta x := fun x => sub_nonneg.mpr (heta_le_tmu x)
  have heta_le_gamma : ∀ x, eta x ≤ gamma x := by
    intro x
    dsimp [eta, gamma]
    by_cases hx64 : x.1 < 64
    · rw [if_pos hx64]
      by_cases hx0 : x.1 = 0
      · rw [if_pos hx0]
      · rw [if_neg hx0]
        dsimp [b]; split_ifs
        · exact htmu_anti ⟨0, by positivity⟩ _ (Nat.zero_le _)
        · exact htmu_nn _
    · rw [if_neg hx64]
      have hx0 : x.1 ≠ 0 := by omega
      rw [if_neg hx0]
      have hj7 : 7 ≤ shellIdx x.1 := by
        have := lt_pow_shellIdx hx0
        by_contra hlt; push Not at hlt
        have : 2 ^ (shellIdx x.1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      have hjN : shellIdx x.1 ≤ N := shellIdx_le_of_lt_pow x.2
      dsimp [b, m]
      have hlt_m : 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 6) - 1 < 2 ^ N := by
        have h1 : 2 ^ (shellIdx x.1 - 6) ≤ 2 ^ (shellIdx x.1 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 1) = 2 ^ (shellIdx x.1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        have h3 : 2 ^ (shellIdx x.1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hjN
        have h4 : 0 < 2 ^ (shellIdx x.1 - 6) := by positivity
        omega
      rw [dif_pos hlt_m]
      split_ifs with hb
      · have h1 : 2 ^ (shellIdx x.1 - 6) ≤ 2 ^ (shellIdx x.1 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 1) = 2 ^ (shellIdx x.1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        have hpos : 0 < 2 ^ (shellIdx x.1 - 6) := by positivity
        exact htmu_anti _ _ (by dsimp only; omega)
      · exact htmu_nn _
  have htmu_le_gb : ∀ x, tmu x ≤ gamma x + beta x := by
    intro x
    dsimp [gamma, beta]
    by_cases hx64 : x.1 < 64
    · rw [if_pos hx64, htmu_0 x hx64, htmu_0 0 (by norm_num)]
      have : 0 ≤ (if 7 ≤ shellIdx x.1 ∧ x.1 < 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 6) then a (shellIdx x.1) else 0) := by
        split_ifs
        · exact ha_nn _
        · norm_num
      linarith
    · rw [if_neg hx64]
      have hx0 : x.1 ≠ 0 := by omega
      have hj7 : 7 ≤ shellIdx x.1 := by
        have := lt_pow_shellIdx hx0
        by_contra hlt; push Not at hlt
        have : 2 ^ (shellIdx x.1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      have hjN : shellIdx x.1 ≤ N := shellIdx_le_of_lt_pow x.2
      by_cases hhead : x.1 < 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 6)
      · rw [if_pos ⟨hj7, hhead⟩]
        have hle := pow_pred_shellIdx_le hx0
        have hlt_a : 2 ^ (shellIdx x.1 - 1) < 2 ^ N := lt_of_le_of_lt hle x.2
        have hta : tmu x ≤ a (shellIdx x.1) := by dsimp [a]; rw [dif_pos hlt_a]; exact htmu_anti _ x hle
        linarith [hm_nn (shellIdx x.1)]
      · rw [if_neg (by omega), add_zero]
        have hlt_m : 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 6) - 1 < 2 ^ N := by
          have : 0 < 2 ^ (shellIdx x.1 - 6) := by positivity
          exact lt_of_le_of_lt (by omega) x.2
        dsimp [m]; rw [dif_pos hlt_m]
        have hpos : 0 < 2 ^ (shellIdx x.1 - 6) := by positivity
        exact htmu_anti _ x (by dsimp only; omega)
  -- Dyadic staircase proofs for `nu_up` and `gamma`
  have hnu_stair : IsDyadicStaircase N nu_up := by
    refine ⟨fun x => le_trans (htmu_nn x) (htmu_le_nu x), ?_, ?_⟩
    · intro j hj1 _ x y hx1 hx2 hy1 hy2
      have hx0 : x.1 ≠ 0 := by have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _; omega
      have hy0 : y.1 ≠ 0 := by have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _; omega
      dsimp [nu_up]
      rw [if_neg hx0, if_neg hy0, shellIdx_eq_of_mem hj1 hx1 hx2, shellIdx_eq_of_mem hj1 hy1 hy2]
    · intro x y hxy
      dsimp [nu_up]
      by_cases hx0 : x.1 = 0
      · rw [if_pos hx0]
        split_ifs
        · exact le_refl _
        · dsimp [a]; split_ifs
          · exact htmu_anti ⟨0, by positivity⟩ _ (Nat.zero_le _)
          · exact htmu_nn _
      · have hy0 : y.1 ≠ 0 := by omega
        rw [if_neg hx0, if_neg hy0]
        exact ha_anti (shellIdx x.1) (shellIdx y.1)
          (by unfold shellIdx; rw [if_neg hx0]; omega)
          (shellIdx_mono hxy) (shellIdx_le_of_lt_pow y.2)
  have hgamma_stair : IsDyadicStaircase N gamma := by
    refine ⟨fun x => by dsimp [gamma]; split_ifs <;> first | exact htmu_nn _ | exact hm_nn _, ?_, ?_⟩
    · intro j hj1 _ x y hx1 hx2 hy1 hy2
      dsimp [gamma]
      by_cases hj6 : j ≤ 6
      · have hpow : 2 ^ j ≤ 64 := by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj6; norm_num at this; exact this
        rw [if_pos (by omega), if_pos (by omega)]
      · have hpow : 64 ≤ 2 ^ (j - 1) := by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 6 ≤ j - 1 by omega)
          norm_num at this; exact this
        rw [if_neg (by omega), if_neg (by omega),
            shellIdx_eq_of_mem hj1 hx1 hx2, shellIdx_eq_of_mem hj1 hy1 hy2]
    · intro x y hxy
      dsimp [gamma]
      by_cases hx64 : x.1 < 64
      · rw [if_pos hx64]
        split_ifs
        · exact le_refl _
        · dsimp [m]; split_ifs
          · exact htmu_anti ⟨0, by positivity⟩ _ (Nat.zero_le _)
          · exact htmu_nn _
      · rw [if_neg hx64, if_neg (by omega)]
        have hx0 : x.1 ≠ 0 := by omega
        have hj7 : 7 ≤ shellIdx x.1 := by
          have := lt_pow_shellIdx hx0
          by_contra hlt; push Not at hlt
          have : 2 ^ (shellIdx x.1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this; omega
        exact hm_anti (shellIdx x.1) (shellIdx y.1) hj7 (shellIdx_mono hxy) (shellIdx_le_of_lt_pow y.2)
  -- Step 2: Prove `F_CB N nu_up ≤ 16 * F_CB N eta` concretely via `F_CB_tensor_ones` + `F_CB_zeroPad_eq`!
  have hnu_le_16eta : F_CB N nu_up ≤ 16 * F_CB N eta := by
    let eta_half : Fin (2 ^ (n + 5)) → ℝ := fun y =>
      eta ⟨y.1, lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hzp_eta : zeroPad (n + 5) 1 eta_half = eta := by
      ext x
      dsimp [zeroPad, eta_half, eta]
      by_cases hx : x.1 < 2 ^ (n + 5)
      · rw [dif_pos hx]
      · rw [dif_neg hx]
        have hx0 : x.1 ≠ 0 := by have : 0 < 2 ^ (n + 5) := Nat.two_pow_pos _; omega
        rw [if_neg hx0]
        have hsh : shellIdx x.1 = N := shellIdx_eq_of_mem (by omega) (by simpa [N] using (by omega : 2 ^ (n + 5) ≤ x.1)) x.2
        dsimp [b]; rw [hsh, dif_neg (by omega)]
    have hnu_le_inf : ∀ x : Fin (2 ^ N), nu_up x ≤ inflate (n + 5) 1 eta_half x := by
      intro x
      dsimp [nu_up, inflate, eta_half, eta]
      by_cases hx0 : x.1 = 0
      · rw [if_pos hx0]; simp [hx0]
      · rw [if_neg hx0]
        by_cases hx1 : x.1 = 1
        · have hsh1 : shellIdx x.1 = 1 := by rw [hx1]; unfold shellIdx; simp
          have hdiv0 : x.1 / 2 = 0 := by omega
          rw [hsh1, if_pos hdiv0]
          dsimp [a]; rw [dif_pos (show 1 < 2 ^ N from Nat.one_lt_two_pow (by omega : N ≠ 0))]
          exact htmu_anti ⟨0, by positivity⟩ _ (Nat.zero_le _)
        · have hdiv_ne : x.1 / 2 ≠ 0 := by omega
          rw [if_neg hdiv_ne]
          have hsh_div : shellIdx (x.1 / 2) = shellIdx x.1 - 1 := by
            have h1 := pow_pred_shellIdx_le hx0
            have h2 := lt_pow_shellIdx hx0
            have hj2 : 2 ≤ shellIdx x.1 := by
              by_contra hlt; push Not at hlt
              have : 2 ^ (shellIdx x.1) ≤ 2 := by
                have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 1)
                simpa using this
              omega
            apply shellIdx_eq_of_mem (by omega)
            · rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ,
                  show shellIdx x.1 - 1 - 1 + 1 = shellIdx x.1 - 1 by omega]
              exact h1
            · rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ,
                  show shellIdx x.1 - 1 + 1 = shellIdx x.1 by omega]
              exact h2
          rw [hsh_div]
          have hjN : shellIdx x.1 ≤ N := shellIdx_le_of_lt_pow x.2
          have hj2 : 2 ≤ shellIdx x.1 := by
            have := lt_pow_shellIdx hx0
            by_contra hlt; push Not at hlt
            have : 2 ^ (shellIdx x.1) ≤ 2 := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 1)
              simpa using this
            omega
          have hlt_a : 2 ^ (shellIdx x.1 - 1) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hlt_b : 2 ^ (shellIdx x.1 - 1) - 1 < 2 ^ N := lt_of_le_of_lt (Nat.sub_le _ _) hlt_a
          dsimp [a, b]
          rw [dif_pos hlt_a, dif_pos ⟨hlt_b, by omega⟩]
          exact htmu_anti _ _ (Nat.sub_le _ _)
    calc F_CB N nu_up
        ≤ F_CB N (inflate (n + 5) 1 eta_half) :=
          F_CB_mono hnu_stair.1 hnu_le_inf
      _ = ((2 ^ 1 : ℕ) : ℝ) ^ 4 * F_CB (n + 5) eta_half := F_CB_tensor_ones (n + 5) 1 eta_half
      _ = 16 * F_CB N (zeroPad (n + 5) 1 eta_half) := by
          have hzp_eq : F_CB (n + 5) eta_half = F_CB N (zeroPad (n + 5) 1 eta_half) := (F_CB_zeroPad_eq (n + 5) 1 eta_half).symm
          rw [hzp_eq]; norm_num
      _ = 16 * F_CB N eta := by rw [hzp_eta]
  -- Step 3: Superadditivity `F_CB N nu_up / 16 + F_CB N Delta ≤ F_CB N tmu`
  have hsuper : F_CB N nu_up / 16 + F_CB N Delta ≤ F_CB N tmu := by
    have hadd : tmu = fun x => eta x + Delta x := by ext x; dsimp [Delta]; ring
    have hsup := F_CB_superadd heta_nn hDelta_nn
    rw [← hadd] at hsup
    linarith
  -- Step 4: Eighth-root subadditivity chain on `tmu ≤ gamma + beta` and `gamma = eta + (gamma - eta)`
  have hFstar_le_Fup : F_star N tmu ≤ F_CB N nu_up := by
    calc F_star N tmu
        ≤ F_star N nu_up := hMono N tmu nu_up htmu_nn htmu_le_nu
      _ = F_CB N nu_up := hStair N nu_up hnu_stair
  have hmink : (F_star N tmu) ^ ((1 : ℝ) / 8) ≤
      (F_CB N tmu) ^ ((1 : ℝ) / 8) +
      (F_CB N (fun x => gamma x - eta x)) ^ ((1 : ℝ) / 8) +
      (F_star N beta) ^ ((1 : ℝ) / 8) := by
    have h1 : (F_star N tmu) ^ ((1 : ℝ) / 8) ≤ (F_star N (fun x => gamma x + beta x)) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (F_star_nonneg N tmu) (hMono N _ _ htmu_nn htmu_le_gb) (by norm_num)
    have h2 := F_star_eighth_root_subadd N gamma beta
    have h3 : F_star N gamma = F_CB N gamma := hStair N gamma hgamma_stair
    have h4 := F_CB_eighth_root_subadd N eta (fun x => gamma x - eta x)
    have h5 : (fun x => eta x + (gamma x - eta x)) = gamma := by ext x; ring
    rw [h5] at h4
    have h6 : (F_CB N eta) ^ ((1 : ℝ) / 8) ≤ (F_CB N tmu) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (F_CB_nonneg N eta) (F_CB_mono heta_nn heta_le_tmu) (by norm_num)
    rw [h3] at h2
    linarith
  -- Step 5: Tail shrinkage via same-dimension `N`-qubit `beta_hat_stair` & explicit bijection `π`!
  have hFbet_le : F_star N beta ≤ ((2 : ℝ) ^ 16)⁻¹ * F_CB N tmu := by
    -- Define `beta_stair` on `N - 5 = n + 1` qubits: `a 7` on `< 4`, `a (shellIdx y.1 + 5)` on `≥ 4`
    let beta_stair : Fin (2 ^ (n + 1)) → ℝ := fun y =>
      if y.1 < 4 then a 7 else a (shellIdx y.1 + 5)
    let beta_hat_stair : Fin (2 ^ N) → ℝ := zeroPad (n + 1) 5 beta_stair
    -- `beta_hat_stair` is a nonnegative dyadic staircase on `N = n + 6` qubits!
    have hbh_stair : IsDyadicStaircase N beta_hat_stair := by
      refine ⟨fun x => by
        dsimp [beta_hat_stair, zeroPad, beta_stair]
        split_ifs <;> first | exact ha_nn _ | norm_num, ?_, ?_⟩
      · intro j hj1 _ x y hx1 hx2 hy1 hy2
        dsimp [beta_hat_stair, zeroPad]
        by_cases hjn : j ≤ n + 1
        · have hpow : 2 ^ j ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hjn
          rw [dif_pos (lt_of_lt_of_le hx2 hpow), dif_pos (lt_of_lt_of_le hy2 hpow)]
          dsimp [beta_stair]
          by_cases hj2 : j ≤ 2
          · have h4 : 2 ^ j ≤ 4 := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj2; norm_num at this; exact this
            rw [if_pos (by omega), if_pos (by omega)]
          · have h4 : 4 ≤ 2 ^ (j - 1) := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ j - 1 by omega)
              norm_num at this; exact this
            rw [if_neg (by omega), if_neg (by omega),
                shellIdx_eq_of_mem hj1 hx1 hx2, shellIdx_eq_of_mem hj1 hy1 hy2]
        · have hpow : 2 ^ (n + 1) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [dif_neg (by omega), dif_neg (by omega)]
      · intro x y hxy
        dsimp [beta_hat_stair, zeroPad]
        by_cases hy : y.1 < 2 ^ (n + 1)
        · have hx : x.1 < 2 ^ (n + 1) := lt_of_le_of_lt hxy hy
          rw [dif_pos hx, dif_pos hy]
          dsimp [beta_stair]
          by_cases hx4 : x.1 < 4
          · rw [if_pos hx4]
            split_ifs with hy4
            · exact le_refl _
            · have hy_sh : 3 ≤ shellIdx y.1 := by
                have hy0 : y.1 ≠ 0 := by omega
                have := lt_pow_shellIdx hy0
                by_contra hlt; push Not at hlt
                have : 2 ^ (shellIdx y.1) ≤ 4 := by
                  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx y.1 ≤ 2)
                  norm_num at this; exact this
                omega
              have hy_le : shellIdx y.1 ≤ n + 1 := shellIdx_le_of_lt_pow hy
              exact ha_anti 7 (shellIdx y.1 + 5) (by norm_num) (by omega) (by omega)
          · rw [if_neg hx4, if_neg (by omega)]
            have hx_sh : 3 ≤ shellIdx x.1 := by
              have hx0 : x.1 ≠ 0 := by omega
              have := lt_pow_shellIdx hx0
              by_contra hlt; push Not at hlt
              have : 2 ^ (shellIdx x.1) ≤ 4 := by
                have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 2)
                norm_num at this; exact this
              omega
            have hy_le : shellIdx y.1 ≤ n + 1 := shellIdx_le_of_lt_pow hy
            exact ha_anti (shellIdx x.1 + 5) (shellIdx y.1 + 5) (by omega)
              (Nat.add_le_add_right (shellIdx_mono hxy) 5) (by omega)
        · rw [dif_neg hy]
          split_ifs
          · dsimp [beta_stair]; split_ifs <;> exact ha_nn _
          · norm_num
    -- Explicit bijection `π : Fin (2 ^ N) ≃ Fin (2 ^ N)` mapping `T = [2, 2^(n+1))` onto `H = ⋃_{j=7}^N H_j`!
    let pT : Fin (2 ^ N) → Prop := fun x => 2 ≤ x.1 ∧ x.1 < 2 ^ (n + 1)
    let pH : Fin (2 ^ N) → Prop := fun y =>
      7 ≤ shellIdx y.1 ∧ y.1 < 2 ^ (shellIdx y.1 - 1) + 2 ^ (shellIdx y.1 - 6)
    have hT_to_H : ∀ x : { x : Fin (2 ^ N) // pT x },
        ∃ y : { y : Fin (2 ^ N) // pH y },
          y.1.1 = 2 ^ (shellIdx x.1.1 + 4) + (x.1.1 - 2 ^ (shellIdx x.1.1 - 1)) ∧
          shellIdx y.1.1 = shellIdx x.1.1 + 5 := by
      intro ⟨x, hx2, hxlt⟩
      have hx0 : x.1 ≠ 0 := by omega
      have hsh_ge : 2 ≤ shellIdx x.1 := by
        have := lt_pow_shellIdx hx0
        by_contra hlt; push Not at hlt
        have : 2 ^ (shellIdx x.1) ≤ 2 := by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 1)
          simpa using this
        omega
      have hsh_le : shellIdx x.1 ≤ n + 1 := shellIdx_le_of_lt_pow hxlt
      have h1 := pow_pred_shellIdx_le hx0
      have h2 := lt_pow_shellIdx hx0
      have hdiff_lt : x.1 - 2 ^ (shellIdx x.1 - 1) < 2 ^ (shellIdx x.1 - 1) := by
        have : 2 ^ (shellIdx x.1 - 1) + 2 ^ (shellIdx x.1 - 1) = 2 ^ (shellIdx x.1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        omega
      have hpow_le : 2 ^ (shellIdx x.1 - 1) ≤ 2 ^ (shellIdx x.1 + 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hy_val_lt_pow : 2 ^ (shellIdx x.1 + 4) + (x.1 - 2 ^ (shellIdx x.1 - 1)) < 2 ^ (shellIdx x.1 + 5) := by
        have : 2 ^ (shellIdx x.1 + 4) + 2 ^ (shellIdx x.1 + 4) = 2 ^ (shellIdx x.1 + 5) := by
          rw [← two_mul, ← pow_succ']
        omega
      have hy_ltN : 2 ^ (shellIdx x.1 + 4) + (x.1 - 2 ^ (shellIdx x.1 - 1)) < 2 ^ N :=
        lt_of_lt_of_le hy_val_lt_pow (Nat.pow_le_pow_right (by norm_num) (by omega))
      let y : Fin (2 ^ N) := ⟨2 ^ (shellIdx x.1 + 4) + (x.1 - 2 ^ (shellIdx x.1 - 1)), hy_ltN⟩
      have hshy : shellIdx y.1 = shellIdx x.1 + 5 :=
        shellIdx_eq_of_mem (by omega) (by dsimp [y]; omega) hy_val_lt_pow
      refine ⟨⟨y, by
        refine ⟨by omega, ?_⟩
        rw [hshy, show shellIdx x.1 + 5 - 1 = shellIdx x.1 + 4 by omega,
            show shellIdx x.1 + 5 - 6 = shellIdx x.1 - 1 by omega]
        dsimp [y]; omega⟩, rfl, hshy⟩
    let fTH : { x : Fin (2 ^ N) // pT x } → { y : Fin (2 ^ N) // pH y } :=
      fun x => (hT_to_H x).choose
    have hfTH_spec : ∀ x, (fTH x).1.1 = 2 ^ (shellIdx x.1.1 + 4) + (x.1.1 - 2 ^ (shellIdx x.1.1 - 1)) ∧
        shellIdx (fTH x).1.1 = shellIdx x.1.1 + 5 := fun x => (hT_to_H x).choose_spec
    have hH_to_T : ∀ y : { y : Fin (2 ^ N) // pH y },
        ∃ x : { x : Fin (2 ^ N) // pT x },
          x.1.1 = 2 ^ (shellIdx y.1.1 - 6) + (y.1.1 - 2 ^ (shellIdx y.1.1 - 1)) ∧
          shellIdx x.1.1 = shellIdx y.1.1 - 5 := by
      intro ⟨y, hy7, hylt⟩
      have hy0 : y.1 ≠ 0 := by
        intro h0; unfold shellIdx at hy7; rw [if_pos h0] at hy7; omega
      have hsh_le : shellIdx y.1 ≤ N := shellIdx_le_of_lt_pow y.2
      have h1 := pow_pred_shellIdx_le hy0
      have hdiff_lt : y.1 - 2 ^ (shellIdx y.1 - 1) < 2 ^ (shellIdx y.1 - 6) := by omega
      have hx_lt_pow : 2 ^ (shellIdx y.1 - 6) + (y.1 - 2 ^ (shellIdx y.1 - 1)) < 2 ^ (shellIdx y.1 - 5) := by
        have : 2 ^ (shellIdx y.1 - 6) + 2 ^ (shellIdx y.1 - 6) = 2 ^ (shellIdx y.1 - 5) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        omega
      have hx_lt_n1 : 2 ^ (shellIdx y.1 - 6) + (y.1 - 2 ^ (shellIdx y.1 - 1)) < 2 ^ (n + 1) :=
        lt_of_lt_of_le hx_lt_pow (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hx_ltN : 2 ^ (shellIdx y.1 - 6) + (y.1 - 2 ^ (shellIdx y.1 - 1)) < 2 ^ N :=
        lt_of_lt_of_le hx_lt_n1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hx_ge2 : 2 ≤ 2 ^ (shellIdx y.1 - 6) + (y.1 - 2 ^ (shellIdx y.1 - 1)) := by
        have : 2 ≤ 2 ^ (shellIdx y.1 - 6) := by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ shellIdx y.1 - 6)
          simpa using this
        omega
      let x : Fin (2 ^ N) := ⟨2 ^ (shellIdx y.1 - 6) + (y.1 - 2 ^ (shellIdx y.1 - 1)), hx_ltN⟩
      have hshx : shellIdx x.1 = shellIdx y.1 - 5 :=
        shellIdx_eq_of_mem (by omega) (by dsimp [x]; rw [show shellIdx y.1 - 5 - 1 = shellIdx y.1 - 6 by omega]; omega) hx_lt_pow
      exact ⟨⟨x, hx_ge2, hx_lt_n1⟩, rfl, hshx⟩
    let gHT : { y : Fin (2 ^ N) // pH y } → { x : Fin (2 ^ N) // pT x } :=
      fun y => (hH_to_T y).choose
    have hgHT_spec : ∀ y, (gHT y).1.1 = 2 ^ (shellIdx y.1.1 - 6) + (y.1.1 - 2 ^ (shellIdx y.1.1 - 1)) ∧
        shellIdx (gHT y).1.1 = shellIdx y.1.1 - 5 := fun y => (hH_to_T y).choose_spec
    let eTH : { x : Fin (2 ^ N) // pT x } ≃ { y : Fin (2 ^ N) // pH y } :=
      { toFun := fTH
        invFun := gHT
        left_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have hf := hfTH_spec x
          have hg := hgHT_spec (fTH x)
          have hx0 : x.1.1 ≠ 0 := by have := x.2.1; omega
          have h1 := pow_pred_shellIdx_le hx0
          have hsh_ge : 2 ≤ shellIdx x.1.1 := by
            have := lt_pow_shellIdx hx0
            have hx2 := x.2.1
            by_contra hlt; push Not at hlt
            have : 2 ^ (shellIdx x.1.1) ≤ 2 := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1.1 ≤ 1)
              simpa using this
            omega
          rw [hg.1, hf.2, hf.1, show shellIdx x.1.1 + 5 - 6 = shellIdx x.1.1 - 1 by omega,
              show shellIdx x.1.1 + 5 - 1 = shellIdx x.1.1 + 4 by omega]
          omega
        right_inv := fun y => by
          apply Subtype.ext; apply Fin.ext
          have hg := hgHT_spec y
          have hf := hfTH_spec (gHT y)
          have hy7 := y.2.1
          have hy0 : y.1.1 ≠ 0 := by
            intro h0; unfold shellIdx at hy7; rw [if_pos h0] at hy7; omega
          have h1 := pow_pred_shellIdx_le hy0
          rw [hf.1, hg.2, hg.1, show shellIdx y.1.1 - 5 + 4 = shellIdx y.1.1 - 1 by omega,
              show shellIdx y.1.1 - 5 - 1 = shellIdx y.1.1 - 6 by omega]
          omega }
    let perm : Fin (2 ^ N) ≃ Fin (2 ^ N) := extendSubsetEquiv eTH
    -- Verify `∀ x : Fin (2 ^ N), beta (perm x) ≤ beta_hat_stair x`!
    have hbeta_perm_le : ∀ x : Fin (2 ^ N), (beta ∘ perm) x ≤ beta_hat_stair x := by
      intro x
      dsimp only [Function.comp_apply]
      by_cases hxT : pT x
      · have hπx : perm x = (eTH ⟨x, hxT⟩).1 := extendSubsetEquiv_apply_pos eTH x hxT
        have hf := hfTH_spec ⟨x, hxT⟩
        have hshy : shellIdx (perm x).1 = shellIdx x.1 + 5 := by rw [hπx]; exact hf.2
        have hβval : beta (perm x) = a (shellIdx x.1 + 5) := by
          dsimp [beta]
          have hpH : pH (perm x) := by rw [hπx]; exact (eTH ⟨x, hxT⟩).2
          rw [if_pos hpH, hshy]
        rw [hβval]
        dsimp [beta_hat_stair, zeroPad]
        rw [dif_pos hxT.2]
        dsimp [beta_stair]
        by_cases hx4 : x.1 < 4
        · rw [if_pos hx4]
          have hsh2 : shellIdx x.1 = 2 := shellIdx_eq_of_mem (by norm_num) (by simpa using hxT.1) (by simpa using hx4)
          rw [hsh2]
        · rw [if_neg hx4]
      · have hnotH : ¬ pH (perm x) := extendSubsetEquiv_apply_neg_not_q eTH x hxT
        have hβ0 : beta (perm x) = 0 := by dsimp [beta]; rw [if_neg hnotH]
        rw [hβ0]
        exact hbh_stair.1 x
    -- Verify `zeroPad (n + 5) 1 (inflate (n + 1) 4 beta_stair) ≤ eta`!
    have hinf_le_eta : ∀ x : Fin (2 ^ N),
        zeroPad (n + 5) 1 (inflate (n + 1) 4 beta_stair) x ≤ eta x := by
      intro x
      dsimp [zeroPad]
      by_cases hx : x.1 < 2 ^ (n + 5)
      · rw [dif_pos hx]
        dsimp [inflate, beta_stair, eta]
        by_cases hx0 : x.1 = 0
        · rw [if_pos hx0]
          have hdiv0 : x.1 / 16 < 4 := by omega
          rw [if_pos hdiv0]
          dsimp [a]; rw [dif_pos (show 64 < 2 ^ N from by have h64 : 2 ^ 6 < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega); norm_num at h64; exact h64)]
          exact htmu_anti ⟨0, by positivity⟩ _ (Nat.zero_le _)
        · rw [if_neg hx0]
          have hsh_ltN : shellIdx x.1 < N := by
            have := shellIdx_le_of_lt_pow hx; omega
          have hlt_b : 2 ^ (shellIdx x.1) - 1 < 2 ^ N :=
            lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          by_cases hx64 : x.1 / 16 < 4
          · rw [if_pos hx64]
            dsimp [a, b]
            rw [dif_pos (show 64 < 2 ^ N from by have h64 : 2 ^ 6 < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega); norm_num at h64; exact h64),
                dif_pos ⟨hlt_b, hsh_ltN⟩]
            have hxlt64 : x.1 < 64 := by omega
            have hsh6 : shellIdx x.1 ≤ 6 := shellIdx_le_of_lt_pow (by simpa using hxlt64)
            have h2sh : 2 ^ (shellIdx x.1) ≤ 64 := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hsh6; norm_num at this; exact this
            exact htmu_anti _ _ (by dsimp only; omega)
          · rw [if_neg hx64]
            have hxge64 : 64 ≤ x.1 := by omega
            have hdiv_ne : x.1 / 16 ≠ 0 := by omega
            have hsh_div : shellIdx (x.1 / 16) = shellIdx x.1 - 4 := by
              have h1 := pow_pred_shellIdx_le hx0
              have h2 := lt_pow_shellIdx hx0
              have hsh7 : 7 ≤ shellIdx x.1 := by
                by_contra hlt; push Not at hlt
                have : 2 ^ (shellIdx x.1) ≤ 64 := by
                  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 6)
                  norm_num at this; exact this
                omega
              apply shellIdx_eq_of_mem (by omega)
              · rw [Nat.le_div_iff_mul_le (by norm_num), show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add,
                    show shellIdx x.1 - 4 - 1 + 4 = shellIdx x.1 - 1 by omega]
                exact h1
              · rw [Nat.div_lt_iff_lt_mul (by norm_num), show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add,
                    show shellIdx x.1 - 4 + 4 = shellIdx x.1 by omega]
                exact h2
            rw [hsh_div, show shellIdx x.1 - 4 + 5 = shellIdx x.1 + 1 by
              have := lt_pow_shellIdx hx0
              have hsh7 : 7 ≤ shellIdx x.1 := by
                by_contra hlt; push Not at hlt
                have : 2 ^ (shellIdx x.1) ≤ 64 := by
                  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : shellIdx x.1 ≤ 6)
                  norm_num at this; exact this
                omega
              omega]
            have hlt_a : 2 ^ (shellIdx x.1) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
            dsimp [a, b]
            rw [dif_pos hlt_a, dif_pos ⟨hlt_b, hsh_ltN⟩]
            exact htmu_anti _ _ (by dsimp only; exact Nat.sub_le _ _)
      · rw [dif_neg hx]; exact heta_nn x
    -- Combine all 8 concrete steps!
    have hinf_nn : ∀ x : Fin (2 ^ N), 0 ≤ zeroPad (n + 5) 1 (inflate (n + 1) 4 beta_stair) x := fun x => by
      dsimp [zeroPad, inflate, beta_stair]
      split_ifs <;> first | exact ha_nn _ | norm_num
    have hFCB_bet : F_CB (n + 1) beta_stair ≤ ((2 : ℝ) ^ 16)⁻¹ * F_CB N tmu := by
      have h16 : (0 : ℝ) < ((2 ^ 4 : ℕ) : ℝ) ^ 4 := by positivity
      have hmul : ((2 ^ 4 : ℕ) : ℝ) ^ 4 * F_CB (n + 1) beta_stair ≤ F_CB N tmu := by
        calc ((2 ^ 4 : ℕ) : ℝ) ^ 4 * F_CB (n + 1) beta_stair
            = F_CB (n + 5) (inflate (n + 1) 4 beta_stair) :=
              (F_CB_tensor_ones (n + 1) 4 beta_stair).symm
          _ = F_CB N (zeroPad (n + 5) 1 (inflate (n + 1) 4 beta_stair)) :=
              (F_CB_zeroPad_eq (n + 5) 1 (inflate (n + 1) 4 beta_stair)).symm
          _ ≤ F_CB N eta := F_CB_mono hinf_nn hinf_le_eta
          _ ≤ F_CB N tmu := F_CB_mono heta_nn heta_le_tmu
      have hpow : ((2 ^ 4 : ℕ) : ℝ) ^ 4 = (2 : ℝ) ^ 16 := by norm_num
      rw [hpow] at hmul
      calc F_CB (n + 1) beta_stair
          = ((2 : ℝ) ^ 16)⁻¹ * ((2 : ℝ) ^ 16 * F_CB (n + 1) beta_stair) := by ring
        _ ≤ ((2 : ℝ) ^ 16)⁻¹ * F_CB N tmu :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    calc F_star N beta
        = F_star N (beta ∘ perm) := (F_star_perm_eq N beta perm).symm
      _ ≤ F_star N beta_hat_stair :=
          hMono N _ _ (fun x => by dsimp [beta]; split_ifs <;> first | exact ha_nn _ | norm_num) hbeta_perm_le
      _ = F_CB N beta_hat_stair := hStair N beta_hat_stair hbh_stair
      _ = F_CB (n + 1) beta_stair := F_CB_zeroPad_eq (n + 1) 5 beta_stair
      _ ≤ ((2 : ℝ) ^ 16)⁻¹ * F_CB N tmu := hFCB_bet
  -- Step 6: Shell upper bound (`705 σ`) vs disjoint-band head lower bound (`F_CB_head_lower_bound`)!
  have hFgme_le : F_CB N (fun x => gamma x - eta x) ≤ 2 * 705 * (2 : ℝ) ^ 20 * F_CB N Delta := by
    let d : ℕ → ℝ := fun j => if 7 ≤ j ∧ j ≤ N then m j - b j else 0
    let w : ℕ → ℝ := fun j => if 7 ≤ j ∧ j ≤ N then shellSize j * (d j) ^ 2 else 0
    have hd_nn : ∀ j ∈ Finset.Icc 7 N, 0 ≤ d j := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      dsimp [d]; rw [if_pos hj]
      have hx_lt : 2 ^ (j - 1) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hge := heta_le_gamma ⟨2 ^ (j - 1), hx_lt⟩
      have hx0 : 2 ^ (j - 1) ≠ 0 := by positivity
      have hx64 : ¬ (2 ^ (j - 1) < 64) := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 6 ≤ j - 1 by omega)
        norm_num at this; omega
      have hsh : shellIdx (2 ^ (j - 1)) = j := shellIdx_eq_of_mem (by omega) (le_refl _)
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
      dsimp [eta, gamma] at hge
      rw [if_neg hx0, if_neg hx64, hsh] at hge
      linarith
    have hw_nn : ∀ j, 0 ≤ w j := fun j => by
      dsimp [w]; split_ifs
      · exact mul_nonneg (le_of_lt (shellSize_pos j)) (sq_nonneg _)
      · norm_num
    have hshell : ∀ x : Fin (2 ^ N),
        (x.1 = 0 → (gamma x - eta x) ^ 2 = w 0) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ N → 2 ^ (j - 1) ≤ x.1 → x.1 < 2 ^ j →
          shellSize j * (gamma x - eta x) ^ 2 = w j) := by
      intro x
      constructor
      · intro hx0
        dsimp [gamma, eta, w]
        rw [if_pos (by omega), if_pos hx0, sub_self, sq, mul_zero]
      · intro j hj1 hjN hx1 hx2
        by_cases hj7 : 7 ≤ j
        · have hx0 : x.1 ≠ 0 := by have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _; omega
          have hx64 : ¬ (x.1 < 64) := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 6 ≤ j - 1 by omega)
            norm_num at this; omega
          have hsh : shellIdx x.1 = j := shellIdx_eq_of_mem hj1 hx1 hx2
          dsimp [gamma, eta, w, d]
          rw [if_neg hx64, if_neg hx0, hsh, if_pos ⟨hj7, hjN⟩, if_pos ⟨hj7, hjN⟩]
        · have hpow : 2 ^ j ≤ 64 := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j ≤ 6 by omega)
            norm_num at this; exact this
          have hx0 : x.1 ≠ 0 := by have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _; omega
          have hsh : shellIdx x.1 = j := shellIdx_eq_of_mem hj1 hx1 hx2
          have hbj : b j = tmu 0 := by
            dsimp [b]
            have hlt : 2 ^ j - 1 < 2 ^ N := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
              (Nat.pow_le_pow_right (by norm_num) hjN)
            have h2j_pos : 0 < 2 ^ j := by positivity
            rw [dif_pos ⟨hlt, by omega⟩, htmu_0 _ (by dsimp only; omega), htmu_0 0 (by norm_num)]
          dsimp [gamma, eta, w]
          rw [if_pos (by omega), if_neg hx0, hsh, hbj, sub_self, sq, mul_zero, mul_zero, if_neg (by omega : ¬ (7 ≤ j ∧ j ≤ N))]
    have hchan_le : F_CB N (fun x => gamma x - eta x) ≤ 705 * ∑ j ∈ Finset.range (N + 1), (w j) ^ 4 := by
      rw [hChan N (fun x => gamma x - eta x) w (fun x => sub_nonneg.mpr (heta_le_gamma x)) hw_nn hshell]
      exact F_CB_channel_sum_le N w hw_nn
    have hsum_eq' : ∑ j ∈ Finset.range (N + 1), (w j) ^ 4 =
        ∑ j ∈ Finset.Icc 7 N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4 := by
      calc ∑ j ∈ Finset.range (N + 1), (w j) ^ 4
          = ∑ j ∈ Finset.Icc 7 N, (w j) ^ 4 := by
            symm
            refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega) ?_
            intro j hj hnot
            simp only [Finset.mem_range, Finset.mem_Icc] at hj hnot
            dsimp [w]; rw [if_neg (by omega)]; norm_num
        _ = ∑ j ∈ Finset.Icc 7 N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_Icc] at hj
            dsimp [w]; rw [if_pos hj]
            have hss : shellSize j = (2 : ℝ) ^ (j - 1) := by
              obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
              simpa using shellSize_succ k
            rw [hss]
    have hhead : ∀ j ∈ Finset.Icc 7 N, ∀ x : Fin (2 ^ N),
        2 ^ (j - 1) ≤ x.1 → x.1 < 2 ^ (j - 1) + 2 ^ (j - 1 - 5) → d j ≤ Delta x := by
      intro j hj x hx1 hx2
      simp only [Finset.mem_Icc] at hj
      have hx0 : x.1 ≠ 0 := by have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _; omega
      have hx_lt2j : x.1 < 2 ^ j := by
        have h1 : 2 ^ (j - 1 - 5) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        omega
      have hsh : shellIdx x.1 = j := shellIdx_eq_of_mem (by omega) hx1 hx_lt2j
      have hlt_m : 2 ^ (j - 1) + 2 ^ (j - 6) - 1 < 2 ^ N := by
        have h1 : 2 ^ (j - 6) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        have h3 : 2 ^ j ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hj.2
        have h4 : 0 < 2 ^ (j - 6) := by positivity
        omega
      dsimp [d, Delta, eta, m]
      rw [if_pos hj, dif_pos hlt_m, if_neg hx0, hsh]
      have htm : tmu ⟨2 ^ (j - 1) + 2 ^ (j - 6) - 1, hlt_m⟩ ≤ tmu x :=
        htmu_anti x _ (by have h6 : j - 1 - 5 = j - 6 := by omega
                          have hpos : 0 < 2 ^ (j - 6) := by positivity
                          rw [h6] at hx2; dsimp only; omega)
      linarith
    have hlb := F_CB_head_lower_bound N 5 Delta d hDelta_nn hd_nn hhead
    rw [hsum_eq'] at hchan_le
    have hlb' : ∑ j ∈ Finset.Icc 7 N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4 ≤
        2 * (2 : ℝ) ^ 20 * F_CB N Delta := by
      have h20 : (1 / 2 : ℝ) * (((2 : ℝ) ^ (4 * 5))⁻¹) * (2 * (2 : ℝ) ^ 20) = 1 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 20 by positivity)
      linarith [show 2 * (2 : ℝ) ^ 20 * ((1 / 2 : ℝ) * (((2 : ℝ) ^ (4 * 5))⁻¹) *
        ∑ j ∈ Finset.Icc 7 N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4) =
        ∑ j ∈ Finset.Icc 7 N, ((2 : ℝ) ^ (j - 1) * (d j) ^ 2) ^ 4 by ring_nf]
    nlinarith
  -- Step 7: Apply `universal_tradeoff_core`!
  exact universal_tradeoff_core (F_star_nonneg N tmu) hFCB_tmu_pos (F_CB_nonneg N Delta)
    (F_CB_nonneg N _) (F_star_nonneg N beta)
    hFstar_le_Fup hsuper hmink hFbet_le hFgme_le

/-- **Logarithmic Corollary (Strict Reduction of `c_1 < 4`)**:
For EVERY `n ≥ 1` and EVERY nonnegative, nonincreasing, nonzero Schmidt spectrum
`μ : Fin (2 ^ n) → ℝ`,
  `log_2(F_star n μ / F_CB n μ) ≤ log_2(16 - 2^(-48)) < 4`. -/
theorem universal_c1_strictly_lt_four
    (hStair : SierantStaircaseOptimality)
    (hMono : SierantMonotonicity)
    (hChan : SierantShellChannelIdentity)
    (n : ℕ) (hn : 1 ≤ n) (μ : Fin (2 ^ n) → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x)
    (hμ_anti : ∀ x y : Fin (2 ^ n), x.1 ≤ y.1 → μ y ≤ μ x)
    (hμ_nz : ∃ x, 0 < μ x) :
    Real.logb 2 (F_star n μ / F_CB n μ) ≤ Real.logb 2 (16 - ((2 : ℝ) ^ 48)⁻¹) ∧
    Real.logb 2 (16 - ((2 : ℝ) ^ 48)⁻¹) < 4 := by
  have hμ0_pos : 0 < μ ⟨0, by positivity⟩ := by
    rcases hμ_nz with ⟨x, hx⟩
    exact lt_of_lt_of_le hx (hμ_anti ⟨0, by positivity⟩ x (Nat.zero_le _))
  have hFcb : 0 < F_CB n μ := F_CB_pos_of_pos_zero hμ_nn hμ0_pos
  have hFstar_pos : 0 < F_star n μ := lt_of_lt_of_le hFcb (F_star_ge_F_CB n μ)
  have hle := universal_constant_strict_reduction hStair hMono hChan n hn μ hμ_nn hμ_anti hμ_nz
  have h16 : (0 : ℝ) < 16 - ((2 : ℝ) ^ 48)⁻¹ := by norm_num
  have hlt16 : (16 : ℝ) - ((2 : ℝ) ^ 48)⁻¹ < 16 := by norm_num
  have hdiv : F_star n μ / F_CB n μ ≤ 16 - ((2 : ℝ) ^ 48)⁻¹ := (div_le_iff₀ hFcb).mpr hle
  constructor
  · exact Real.logb_le_logb_of_le (by norm_num) (div_pos hFstar_pos hFcb) hdiv
  · have hlog16 : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← hlog16]
    exact Real.logb_lt_logb (by norm_num) h16 hlt16

end E27NonlocalMagic

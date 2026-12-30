import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN

/-!
Spin-Flip Rank Clipping (Part 3/7): Theorem 1 — General `n`-Qubit Odd-Sector Spectral Rank Clipping.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-- **Theorem 1 (Paper Theorem 1, Eq. (1) — General `n`-qubit odd-sector spectral rank clipping)**:
For every `n ≥ 1` (`D = 2^n`, `h = 2^(n-1) = D/2`), every orthogonal projector `P` on `n` qubits
with rank `r` (`P.trace = r`) locally aligned on the `Z` axes, and paired nonnegative magnitudes
`lam : Fin h → ℝ` (sorted in descending order of `|∑_k m_k (-1)^{x_k}|` over one representative
per computational complement pair), setting `r' = min r (2^n - r)`:
`O(P) - A₁(P) ≥ (2 / 2^n) * (∑_{i ≥ r'} lam i² + ∑_{i < r'} (max 0 (lam i - 2^(n-1)))²)`. -/
theorem thm1_general_odd_sector_rank_clipping {n : ℕ} (hn : 0 < n) (r : ℕ) (P : MN n)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = (r : ℂ))
    (halign : ∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧ (P * pauliSiteN n k 2).trace = 0) :
    let h := 2 ^ (n - 1)
    let D : ℝ := (2 : ℝ) ^ n
    let r' := min r (2 ^ n - r)
    let m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
    ∃ (e_lam : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false }),
      let lam : Fin h → ℝ := fun i =>
        |∑ k : Fin n, m k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
      Antitone lam ∧
      (2 / D) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2)) ≤
      O_secN n P - A_secN n 1 P := by
  dsimp only
  set h : ℕ := 2 ^ (n - 1)
  set D : ℝ := (2 : ℝ) ^ n
  set r' : ℕ := min r (2 ^ n - r)
  set m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
  have h2h : 2 * h = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hh_pos : 0 < h := pow_pos (by norm_num) _
  have hD_eq : D = 2 * (h : ℝ) := by
    have : (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by norm_cast
    rw [show D = (2 : ℝ) ^ n from rfl, this, ← h2h]; push_cast; ring
  have hDpos : 0 < D := by positivity
  have hcardQN : Fintype.card (QN n) = 2 ^ n := by simp [QN]
  have hcardHalf : Fintype.card { x : QN n // x ⟨0, hn⟩ = false } = h := by
    let eH : (Fin (n - 1) → Bool) ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
      { toFun := fun f => ⟨fun k => if hk : k.1 = 0 then false else f ⟨k.1 - 1, by omega⟩, by simp⟩
        invFun := fun x => fun j => x.1 ⟨j.1 + 1, by omega⟩
        left_inv := fun f => by ext j; simp
        right_inv := fun ⟨x, hx⟩ => by
          ext k
          by_cases hk : k.1 = 0
          · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
            subst hk0; simp [hx]
          · simp [hk, show k.1 - 1 + 1 = k.1 by omega] }
    rw [← Fintype.card_congr eH]
    simp [h]
  -- Sort the half-magnitudes in descending order
  let e₀ : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
    (Fintype.equivOfCardEq (by simp [hcardHalf]))
  let rawMag : Fin h → ℝ := fun i =>
    |∑ k : Fin n, m k * (if (e₀ i).1 k then (-1 : ℝ) else 1)|
  let e_lam : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
    (Fin.revPerm.trans (Tuple.sort rawMag)).trans e₀
  let lam : Fin h → ℝ := fun i =>
    |∑ k : Fin n, m k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
  have hlam_anti : Antitone lam := by
    intro a b hab
    exact Tuple.monotone_sort rawMag (Fin.rev_le_rev.mpr hab)
  have hlam_nn : ∀ i, 0 ≤ lam i := fun _ => abs_nonneg _
  refine ⟨e_lam, hlam_anti, ?_⟩
  -- Apply spinflip_odd_pauli_expansion + Hoffman–Wielandt
  have hexp := spinflip_odd_pauli_expansion P hPH hP2
  set Ptilde : MN n := spinFlipN n P
  set X : MN n := P - Ptilde
  set diagL : QN n → ℝ := fun x =>
    (2 / D) * ∑ k : Fin n, m k * (if x k then (-1 : ℝ) else 1)
  have hX_herm : X.IsHermitian := hexp.2.1.1
  have hnorm_eq : hsNormSqN n (X - Matrix.diagonal (fun x => (diagL x : ℂ))) =
      (4 / D) * (O_secN n P - A_secN n 1 P) := hexp.2.2.2 halign
  have hcard_pos : 0 < Fintype.card (QN n) := by rw [hcardQN]; positivity
  obtain ⟨eX, eL, hAntiX, hAntiL, hHW⟩ :=
    hermitian_trace_rearrangement_and_hw hcard_pos X hX_herm diagL
  -- Identify the sorted eigenvalues of L as +(2/D)*lam_0 ≥ ... ≥ +(2/D)*lam_{h-1} ≥ -(2/D)*lam_{h-1} ≥ ... ≥ -(2/D)*lam_0
  let targetL : Fin (2 ^ n) → ℝ := fun k =>
    if hk : k.1 < h then (2 / D) * lam ⟨k.1, hk⟩
    else -((2 / D) * lam ⟨2 ^ n - 1 - k.1, by omega⟩)
  have htargetL_anti : Antitone targetL := by
    intro a b hab
    simp only [targetL]
    split_ifs with ha hb hb
    · exact mul_le_mul_of_nonneg_left (hlam_anti (Fin.mk_le_mk.mpr hab)) (by positivity)
    · have h1 : 0 ≤ (2 / D) * lam ⟨a.1, ha⟩ := mul_nonneg (by positivity) (hlam_nn _)
      have h2 : 0 ≤ (2 / D) * lam ⟨2 ^ n - 1 - b.1, by omega⟩ := mul_nonneg (by positivity) (hlam_nn _)
      linarith
    · omega
    · exact neg_le_neg (mul_le_mul_of_nonneg_left
        (hlam_anti (Fin.mk_le_mk.mpr (by omega))) (by positivity))
  -- Build a bijection between Fin (2^n) and QN n realizing targetL as diagL ∘ eL'
  let complQN : QN n → QN n := fun x k => !(x k)
  have hdiag_compl : ∀ x : QN n, diagL (complQN x) = - diagL x := by
    intro x
    simp only [diagL, complQN]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases x k <;> simp
  let pickPos : { x : QN n // x ⟨0, hn⟩ = false } → QN n := fun u =>
    if 0 ≤ diagL u.1 then u.1 else complQN u.1
  have hpick_val : ∀ u, diagL (pickPos u) =
      (2 / D) * |∑ k : Fin n, m k * (if u.1 k then (-1 : ℝ) else 1)| := by
    intro u
    simp only [pickPos]
    split_ifs with hpos
    · have hsum_nn : 0 ≤ ∑ k : Fin n, m k * (if u.1 k then (-1 : ℝ) else 1) := by
        have : 0 ≤ (2 / D) * ∑ k : Fin n, m k * (if u.1 k then (-1 : ℝ) else 1) := hpos
        exact nonneg_of_mul_nonneg_right this (by positivity)
      rw [abs_of_nonneg hsum_nn]
    · rw [hdiag_compl]
      have hsum_neg : ∑ k : Fin n, m k * (if u.1 k then (-1 : ℝ) else 1) ≤ 0 := by
        have hlt : (2 / D) * ∑ k : Fin n, m k * (if u.1 k then (-1 : ℝ) else 1) < 0 :=
          lt_of_not_ge hpos
        nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hDpos]
      rw [abs_of_nonpos hsum_neg]; simp only [diagL]; ring
  let eL_explicit : Fin (2 ^ n) ≃ QN n :=
    Equiv.ofBijective
      (fun k => if hk : k.1 < h then pickPos (e_lam ⟨k.1, hk⟩)
                else complQN (pickPos (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩)))
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp [hcardQN]⟩
        intro a b hab
        have hpair : ∀ u : { x : QN n // x ⟨0, hn⟩ = false },
            (pickPos u) ⟨0, hn⟩ = false ↔ 0 ≤ diagL u.1 := by
          intro u
          simp only [pickPos]
          split_ifs with hpos
          · simp [u.2, hpos]
          · simp [complQN, u.2, hpos]
        have hbase : ∀ x : QN n, (if x ⟨0, hn⟩ = false then x else complQN x) =
            (if x ⟨0, hn⟩ = false then x else complQN x) := fun _ => rfl
        have hnorm_x : ∀ u : { x : QN n // x ⟨0, hn⟩ = false },
            (if (pickPos u) ⟨0, hn⟩ = false then pickPos u else complQN (pickPos u)) = u.1 ∧
            (if (complQN (pickPos u)) ⟨0, hn⟩ = false then complQN (pickPos u) else complQN (complQN (pickPos u))) = u.1 := by
          intro u
          have hcc : ∀ z : QN n, complQN (complQN z) = z := fun z => by ext k; simp [complQN]
          simp only [pickPos]
          split_ifs with hpos
          · simp [complQN]
          · simp [complQN, hcc]
        -- Recover the underlying representative u from both sides
        have hu_eq : ∀ k : Fin (2 ^ n),
            (let z := if hk : k.1 < h then pickPos (e_lam ⟨k.1, hk⟩)
                      else complQN (pickPos (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩))
             if z ⟨0, hn⟩ = false then z else complQN z) =
            (if hk : k.1 < h then (e_lam ⟨k.1, hk⟩).1
             else (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩).1) := by
          intro k
          split_ifs with hk
          · exact (hnorm_x (e_lam ⟨k.1, hk⟩)).1
          · exact (hnorm_x (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩)).2
        have h1 := congrArg (fun z : QN n => if z ⟨0, hn⟩ = false then z else complQN z) hab
        rw [hu_eq a, hu_eq b] at h1
        split_ifs at hab h1 with ha hb hb
        · have heq := e_lam.injective (Subtype.ext h1)
          exact Fin.ext (congrArg Fin.val heq)
        · have heq : (⟨a.1, ha⟩ : Fin h) = ⟨2 ^ n - 1 - b.1, by omega⟩ :=
            e_lam.injective (Subtype.ext h1)
          rw [heq] at hab
          have hne : pickPos (e_lam ⟨2 ^ n - 1 - b.1, by omega⟩) ≠
              complQN (pickPos (e_lam ⟨2 ^ n - 1 - b.1, by omega⟩)) := by
            intro hcontra
            have := congr_fun hcontra ⟨0, hn⟩
            simp [complQN] at this
          exact absurd hab hne
        · have heq : (⟨2 ^ n - 1 - a.1, by omega⟩ : Fin h) = ⟨b.1, hb⟩ :=
            e_lam.injective (Subtype.ext h1)
          rw [heq] at hab
          have hne : complQN (pickPos (e_lam ⟨b.1, hb⟩)) ≠ pickPos (e_lam ⟨b.1, hb⟩) := by
            intro hcontra
            have := congr_fun hcontra ⟨0, hn⟩
            simp [complQN] at this
          exact absurd hab hne
        · have heq := e_lam.injective (Subtype.ext h1)
          have hval := congrArg Fin.val heq
          exact Fin.ext (by omega))
  have hdiag_eL : ∀ k : Fin (2 ^ n), diagL (eL_explicit k) = targetL k := by
    intro k
    simp only [eL_explicit, Equiv.ofBijective_apply, targetL]
    split_ifs with hk
    · exact hpick_val (e_lam ⟨k.1, hk⟩)
    · rw [hdiag_compl, hpick_val]
  -- Two antitone reorderings of the same finite function are equal!
  have hanti_eq : ∀ {M : ℕ} (f : QN n → ℝ) (e₁ e₂ : Fin M ≃ QN n),
      Antitone (f ∘ e₁) → Antitone (f ∘ e₂) → ∀ k : Fin M, f (e₁ k) = f (e₂ k) := by
    intro M f e₁ e₂ h1 h2
    have hsort : ∀ (e : Fin M ≃ QN n), Antitone (f ∘ e) →
        ∀ μ : ℝ, (Finset.univ.filter (fun k : Fin M => f (e k) = μ)).card =
          (Finset.univ.filter (fun x : QN n => f x = μ)).card := by
      intro e _ μ
      refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro a _ b _ h; exact e.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨e.symm x, by simp [hx], e.apply_symm_apply x⟩
    have hgt : ∀ μ : ℝ, (Finset.univ.filter (fun k : Fin M => μ < f (e₁ k))).card =
        (Finset.univ.filter (fun k : Fin M => μ < f (e₂ k))).card := by
      intro μ
      refine Finset.card_bij (fun k _ => e₂.symm (e₁ k)) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; simpa using hk
      · intro a _ b _ h; exact e₁.injective (e₂.symm.injective h)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨e₁.symm (e₂ k), by simp [hk], by simp⟩
    intro k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hsub1 : Finset.univ.filter (fun j : Fin M => f (e₁ k) < f (e₁ j)) ⊆
          Finset.univ.filter (fun j : Fin M => j.1 < k.1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hle : k ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
        linarith [h1 hle]
      have hsub2 : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun j : Fin M => f (e₁ k) < f (e₂ j)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hlt (h2 (Fin.mk_le_mk.mpr hj))
      have hc1 : (Finset.univ.filter (fun j : Fin M => j.1 < k.1)).card = k.1 := by
        have : Finset.univ.filter (fun j : Fin M => j.1 < k.1) =
            (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro p q h; exact Subtype.ext (congrArg Fin.val h)
      have hc2 : (Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1)).card = k.1 + 1 := by
        have : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
            fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro p q h; exact Subtype.ext (congrArg Fin.val h)
      have hcard_le1 := Finset.card_le_card hsub1
      have hcard_le2 := Finset.card_le_card hsub2
      rw [hgt (f (e₁ k))] at hcard_le1
      omega
    · have hsub1 : Finset.univ.filter (fun j : Fin M => f (e₂ k) < f (e₂ j)) ⊆
          Finset.univ.filter (fun j : Fin M => j.1 < k.1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hle : k ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
        have h2le := h2 hle
        dsimp only [Function.comp_apply] at h2le
        linarith
      have hsub2 : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun j : Fin M => f (e₂ k) < f (e₁ j)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hgt' (h1 (Fin.mk_le_mk.mpr hj))
      have hc1 : (Finset.univ.filter (fun j : Fin M => j.1 < k.1)).card = k.1 := by
        have : Finset.univ.filter (fun j : Fin M => j.1 < k.1) =
            (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro p q h; exact Subtype.ext (congrArg Fin.val h)
      have hc2 : (Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1)).card = k.1 + 1 := by
        have : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
            fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro p q h; exact Subtype.ext (congrArg Fin.val h)
      have hcard_le1 := Finset.card_le_card hsub1
      have hcard_le2 := Finset.card_le_card hsub2
      rw [← hgt (f (e₂ k))] at hcard_le1
      omega
  -- Reindex Fin (Fintype.card (QN n)) to Fin (2^n)
  let eFin : Fin (2 ^ n) ≃ Fin (Fintype.card (QN n)) := finCongr hcardQN.symm
  let x_sort : Fin (2 ^ n) → ℝ := fun k => hX_herm.eigenvalues (eX (eFin k))
  have hx_anti : Antitone x_sort := fun a b hab => hAntiX (by simpa [eFin] using hab)
  have hL_match : ∀ k : Fin (2 ^ n), diagL (eL (eFin k)) = targetL k := by
    have h1 := hanti_eq diagL (eFin.trans eL) eL_explicit
      (fun a b hab => hAntiL (by simpa [eFin] using hab))
      (fun a b hab => by simpa [Function.comp, hdiag_eL] using htargetL_anti hab)
    intro k
    exact (h1 k).trans (hdiag_eL k)
  -- Spectrum symmetry of X: x_sort (Fin.rev k) = - x_sort k
  have hX_symm : ∀ k : Fin (2 ^ n), x_sort (Fin.rev k) = - x_sort k := by
    -- Show count(eig = μ) = count(eig = -μ) via antiunitary J v = Y_all n * star v
    have hcount_symm : ∀ μ : ℝ,
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = μ)).card =
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -μ)).card := by
      have hle : ∀ μ : ℝ,
          (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = μ)).card ≤
          (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -μ)).card := by
        intro μ
        rw [hermitian_eig_count_eq_finrank_ker X hX_herm μ,
            hermitian_eig_count_eq_finrank_ker X hX_herm (-μ)]
        -- Semilinear map J : ker(X - μ) → ker(X + μ)
        let J : (QN n → ℂ) → (QN n → ℂ) := fun v => (Y_all n).mulVec (fun x => star (v x))
        have hJ_ker : ∀ v, (X - (μ : ℂ) • 1).mulVec v = 0 →
            (X - ((-μ : ℝ) : ℂ) • 1).mulVec (J v) = 0 := by
          intro v hv
          have hXv : X.mulVec v = (μ : ℂ) • v := by
            have := congr_fun hv
            ext x
            have hx := this x
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
            exact hx
          have hXbar : Xᵀ.mulVec (fun x => star (v x)) = (μ : ℂ) • (fun x => star (v x)) := by
            ext x
            have h1 := congrArg star (congr_fun hXv x)
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply,
              smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h1 ⊢
            rw [← h1]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hxy : Xᵀ x y = star (X x y) := by
              have h := congr_fun (congr_fun hexp.2.1.1 y) x
              simpa [X, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h.symm
            rw [hxy, Complex.star_def]
          have hXJv : X.mulVec (J v) = ((-μ : ℝ) : ℂ) • J v := by
            have hneg : X = -(Y_all n * Xᵀ * Y_all n) := by
              have := hexp.2.1.2
              unfold spinFlipN at this
              calc X = -(-X) := (neg_neg X).symm
                _ = -(Y_all n * Xᵀ * Y_all n) := by rw [← this]
            calc X.mulVec (J v)
                = (-(Y_all n * Xᵀ * Y_all n)).mulVec ((Y_all n).mulVec (fun x => star (v x))) := by
                  conv_lhs => rw [hneg]
              _ = -((Y_all n * Xᵀ * (Y_all n * Y_all n)).mulVec (fun x => star (v x))) := by
                  simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = -((Y_all n).mulVec (Xᵀ.mulVec (fun x => star (v x)))) := by
                  rw [Y_all_sq, Matrix.mul_one, Matrix.mulVec_mulVec]
              _ = -((Y_all n).mulVec ((μ : ℂ) • (fun x => star (v x)))) := by rw [hXbar]
              _ = ((-μ : ℝ) : ℂ) • J v := by
                  rw [Matrix.mulVec_smul]; ext x; simp [J]
          ext x
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.sub_apply, Pi.zero_apply, hXJv, sub_self]
        -- Map a basis of ker(X - μ) through J; check ℂ-linear independence in ker(X + μ)
        let K1 := LinearMap.ker (Matrix.toLin' (X - (μ : ℂ) • (1 : MN n)))
        let K2 := LinearMap.ker (Matrix.toLin' (X - ((-μ : ℝ) : ℂ) • (1 : MN n)))
        let b1 := Module.finBasis ℂ K1
        let f : Fin (Module.finrank ℂ K1) → K2 :=
          fun j => ⟨J (b1 j).1, hJ_ker (b1 j).1 (LinearMap.mem_ker.mp (b1 j).2)⟩
        have hli : LinearIndependent ℂ f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum0 : ∑ j, c j • J (b1 j).1 = 0 := by
            have := congrArg Subtype.val hc
            simpa [f] using this
          have hconj_sum : ∑ j, (star (c j)) • (b1 j).1 = 0 := by
            have h1 : (Y_all n).mulVec (∑ j, c j • J (b1 j).1) = 0 := by
              rw [hsum0, Matrix.mulVec_zero]
            have h2 : (Y_all n).mulVec (∑ j, c j • J (b1 j).1) =
                ∑ j, c j • (fun x => star ((b1 j).1 x)) := by
              rw [Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mulVec_smul]
              simp only [J, Matrix.mulVec_mulVec, Y_all_sq, Matrix.one_mulVec]
            rw [h2] at h1
            ext x
            have hx := congrArg star (congr_fun h1 x)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              star_sum, star_mul', star_star] at hx ⊢
            exact hx
          have hsub0 : ∑ j, (star (c j)) • b1 j = 0 := Subtype.ext (by simpa using hconj_sum)
          have hzero := (Fintype.linearIndependent_iff.mp b1.linearIndependent) (fun j => star (c j)) hsub0
          intro j
          exact star_eq_zero.mp (hzero j)
        have hle' := hli.fintype_card_le_finrank
        simpa [Fintype.card_fin, K1, K2] using hle'
      intro μ
      exact le_antisymm (hle μ) (by simpa using hle (-μ))
    -- Now negate x_sort and reverse to get another antitone list with the same eigenvalue counts!
    let eNeg : Fin (2 ^ n) ≃ QN n := Fin.revPerm.trans (eFin.trans eX)
    have hgt_neg : ∀ μ : ℝ,
        (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < - x_sort (Fin.rev k))).card =
        (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < x_sort k)).card := by
      intro μ
      have h1 : (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < - x_sort (Fin.rev k))).card =
          (Finset.univ.filter (fun i : QN n => μ < - hX_herm.eigenvalues i)).card := by
        refine Finset.card_bij (fun k _ => eNeg k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ h; exact eNeg.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨eNeg.symm i, by simp [hi, x_sort, eNeg], eNeg.apply_symm_apply i⟩
      have h2 : (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < x_sort k)).card =
          (Finset.univ.filter (fun i : QN n => μ < hX_herm.eigenvalues i)).card := by
        refine Finset.card_bij (fun k _ => eX (eFin k)) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ h; exact eFin.injective (eX.injective h)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨eFin.symm (eX.symm i), by simp [hi, x_sort], by simp⟩
      rw [h1, h2]
      -- Sum counts over the finite set of values > μ
      let V : Finset ℝ := (Finset.univ.image hX_herm.eigenvalues ∪
          Finset.univ.image (fun i => - hX_herm.eigenvalues i)).filter (fun v => μ < v)
      have hpart1 : (Finset.univ.filter (fun i : QN n => μ < - hX_herm.eigenvalues i)).card =
          ∑ v ∈ V, (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, V,
            Finset.mem_union, Finset.mem_image]
          constructor
          · intro hi
            refine ⟨-hX_herm.eigenvalues i, ⟨Or.inr ⟨i, rfl⟩, hi⟩, by simp⟩
          · rintro ⟨v, ⟨_, hv⟩, heq⟩; linarith
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (by linarith)
      have hpart2 : (Finset.univ.filter (fun i : QN n => μ < hX_herm.eigenvalues i)).card =
          ∑ v ∈ V, (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, V,
            Finset.mem_union, Finset.mem_image]
          constructor
          · intro hi
            refine ⟨hX_herm.eigenvalues i, ⟨Or.inl ⟨i, rfl⟩, hi⟩, rfl⟩
          · rintro ⟨v, ⟨_, hv⟩, heq⟩; linarith
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hpart1, hpart2]
      refine Finset.sum_congr rfl fun v _ => (hcount_symm v).symm
    have hanti_neg : Antitone (fun k : Fin (2 ^ n) => - x_sort (Fin.rev k)) := fun a b hab =>
      neg_le_neg (hx_anti (Fin.rev_le_rev.mpr hab))
    intro k
    have hkeq : - x_sort (Fin.rev k) = x_sort k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hsub1 : Finset.univ.filter (fun j : Fin (2 ^ n) => - x_sort (Fin.rev k) < - x_sort (Fin.rev j)) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; linarith [hanti_neg (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge))]
        have hsub2 : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => - x_sort (Fin.rev k) < x_sort j) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_lt_of_le hlt (hx_anti (Fin.mk_le_mk.mpr hj))
        have hc1 : (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1)).card = k.1 := by
          have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) =
              (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro p q h; exact Subtype.ext (congrArg Fin.val h)
        have hc2 : (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1)).card = k.1 + 1 := by
          have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) =
              (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
              fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro p q h; exact Subtype.ext (congrArg Fin.val h)
        have hcard_le1 := Finset.card_le_card hsub1
        have hcard_le2 := Finset.card_le_card hsub2
        rw [hgt_neg (- x_sort (Fin.rev k))] at hcard_le1
        omega
      · have hsub1 : Finset.univ.filter (fun j : Fin (2 ^ n) => x_sort k < x_sort j) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; linarith [hx_anti (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge))]
        have hsub2 : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => x_sort k < - x_sort (Fin.rev j)) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_lt_of_le hgt' (hanti_neg (Fin.mk_le_mk.mpr hj))
        have hc1 : (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1)).card = k.1 := by
          have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) =
              (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro p q h; exact Subtype.ext (congrArg Fin.val h)
        have hc2 : (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1)).card = k.1 + 1 := by
          have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) =
              (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
              fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro p q h; exact Subtype.ext (congrArg Fin.val h)
        have hcard_le1 := Finset.card_le_card hsub1
        have hcard_le2 := Finset.card_le_card hsub2
        rw [← hgt_neg (x_sort k)] at hcard_le1
        omega
    linarith
  -- Rank bound: count(eig X ≠ 0) ≤ 2 * r'
  have hker_proj : ∀ Q : MN n, Qᴴ = Q → Q * Q = Q → ∀ s : ℕ, Q.trace = (s : ℂ) →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Q)) = 2 ^ n - s := by
    intro Q hQH hQ2 s hQtr
    have hQh : Q.IsHermitian := hQH
    have h01 : ∀ i : QN n, hQh.eigenvalues i = 0 ∨ hQh.eigenvalues i = 1 := by
      intro i
      have hU := hQh.spectral_theorem
      have hU_left : (hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hQh.eigenvectorUnitary.2
      have hU_right : (hQh.eigenvectorUnitary : MN n) * (hQh.eigenvectorUnitary : MN n)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hQh.eigenvectorUnitary.2
      let Dq := Matrix.diagonal (fun j : QN n => (hQh.eigenvalues j : ℂ))
      have hDq2 : Dq * Dq = Dq := by
        have h1 : (hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ =
            (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := by
          have hspec' : Q = (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := by
            simpa [Dq, Matrix.star_eq_conjTranspose, Function.comp_def] using hU
          calc (hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ
              = ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) *
                ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (hQh.eigenvectorUnitary : MN n)ᴴ, hU_left, Matrix.one_mul]
            _ = Q * Q := by rw [← hspec']
            _ = Q := hQ2
            _ = (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := hspec'
        calc Dq * Dq
            = ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) * (Dq * Dq) *
              ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) := by
              rw [hU_left, Matrix.one_mul, Matrix.mul_one]
          _ = (hQh.eigenvectorUnitary : MN n)ᴴ *
              ((hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ) *
              (hQh.eigenvectorUnitary : MN n) := by simp only [Matrix.mul_assoc]
          _ = (hQh.eigenvectorUnitary : MN n)ᴴ *
              ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) *
              (hQh.eigenvectorUnitary : MN n) := by rw [h1]
          _ = ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) * Dq *
              ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) := by
              simp only [Matrix.mul_assoc]
          _ = Dq := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      have hi := congr_fun (congr_fun hDq2 i) i
      simp only [Dq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
      have hre := congrArg Complex.re hi
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      have : hQh.eigenvalues i * (hQh.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have htr_sum : ∑ i : QN n, hQh.eigenvalues i = (s : ℝ) := by
      have htrC : Q.trace = ∑ i : QN n, (hQh.eigenvalues i : ℂ) := by
        have hspec' : Q = (hQh.eigenvectorUnitary : MN n) *
            Matrix.diagonal (fun j : QN n => (hQh.eigenvalues j : ℂ)) *
            (hQh.eigenvectorUnitary : MN n)ᴴ := by
          simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hQh.spectral_theorem
        have hU_left : (hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hQh.eigenvectorUnitary.2
        conv_lhs => rw [hspec']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul,
          Matrix.trace_diagonal]
      rw [hQtr] at htrC
      have hre := congrArg Complex.re htrC
      simp only [Complex.natCast_re, Complex.re_sum, Complex.ofReal_re] at hre
      exact hre.symm
    have hc1 : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1)).card = s := by
      have hsum_eq : ∑ i : QN n, hQh.eigenvalues i =
          ((Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases h01 i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_eq] at htr_sum
      exact_mod_cast htr_sum
    have hc0 : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 0)).card = 2 ^ n - s := by
      have htot : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 0)).card +
          (Finset.univ.filter (fun i : QN n => ¬ hQh.eigenvalues i = 0)).card = 2 ^ n := by
        have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : QN n => hQh.eigenvalues i = 0) (fun _ => (1 : ℕ))
        simpa [hcardQN] using hs
      have hneg : Finset.univ.filter (fun i : QN n => ¬ hQh.eigenvalues i = 0) =
          Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h01 i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hneg, hc1] at htot
      omega
    have hker0 := hermitian_eig_count_eq_finrank_ker Q hQh 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at hker0
    rw [← hker0, hc0]
  have hker_diff : ∀ Q₁ Q₂ : MN n, Q₁ᴴ = Q₁ → Q₁ * Q₁ = Q₁ → Q₂ᴴ = Q₂ → Q₂ * Q₂ = Q₂ →
      ∀ s : ℕ, Q₁.trace = (s : ℂ) → Q₂.trace = (s : ℂ) → Q₁ - Q₂ = X →
      2 ^ n - 2 * s ≤ (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
    intro Q₁ Q₂ h1H h12 h2H h22 s h1tr h2tr hdiff
    have hkerX := hermitian_eig_count_eq_finrank_ker X hX_herm 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at hkerX
    rw [hkerX]
    have hsub : LinearMap.ker (Matrix.toLin' Q₁) ⊓ LinearMap.ker (Matrix.toLin' Q₂) ≤
        LinearMap.ker (Matrix.toLin' X) := by
      intro v hv
      have hv1 : Q₁.mulVec v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv.1
      have hv2 : Q₂.mulVec v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← hdiff, Matrix.sub_mulVec, hv1, hv2, sub_zero]
    have hfr_sub := Submodule.finrank_mono hsub
    have hfr_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (Matrix.toLin' Q₁)) (LinearMap.ker (Matrix.toLin' Q₂))
    have hfr_le : Module.finrank ℂ ↥(LinearMap.ker (Matrix.toLin' Q₁) ⊔ LinearMap.ker (Matrix.toLin' Q₂)) ≤ 2 ^ n := by
      calc Module.finrank ℂ ↥(LinearMap.ker (Matrix.toLin' Q₁) ⊔ LinearMap.ker (Matrix.toLin' Q₂))
          ≤ Module.finrank ℂ (QN n → ℂ) := Submodule.finrank_le _
        _ = 2 ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcardQN]
    have hk1 := hker_proj Q₁ h1H h12 s h1tr
    have hk2 := hker_proj Q₂ h2H h22 s h2tr
    omega
  have hr_le : r ≤ 2 ^ n := by
    have h1 := hker_proj P hPH hP2 r hPtr
    have h2 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P)) ≤ 2 ^ n := by
      calc Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P))
          ≤ Module.finrank ℂ (QN n → ℂ) := Submodule.finrank_le _
        _ = 2 ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcardQN]
    -- Also Tr(P) = #{eig=1} ≤ 2^n
    have hPh : P.IsHermitian := hPH
    have htrC : P.trace = ∑ i : QN n, (hPh.eigenvalues i : ℂ) := by
      have hspec' : P = (hPh.eigenvectorUnitary : MN n) *
          Matrix.diagonal (fun j : QN n => (hPh.eigenvalues j : ℂ)) *
          (hPh.eigenvectorUnitary : MN n)ᴴ := by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hPh.spectral_theorem
      have hU_left : (hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hPh.eigenvectorUnitary.2
      conv_lhs => rw [hspec']
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul,
        Matrix.trace_diagonal]
    have hle1 : ∀ i : QN n, hPh.eigenvalues i ≤ 1 := by
      intro i
      -- Using P = Pᴴ * P and 1 - P = (1 - P)ᴴ * (1 - P), eig ≤ 1
      have hU := hPh.spectral_theorem
      have hU_left : (hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hPh.eigenvectorUnitary.2
      let Dp := Matrix.diagonal (fun j : QN n => (hPh.eigenvalues j : ℂ))
      have hDp2 : Dp * Dp = Dp := by
        have hspec' : P = (hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ := by
          simpa [Dp, Matrix.star_eq_conjTranspose, Function.comp_def] using hU
        have h1 : (hPh.eigenvectorUnitary : MN n) * (Dp * Dp) * (hPh.eigenvectorUnitary : MN n)ᴴ =
            (hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ := by
          calc (hPh.eigenvectorUnitary : MN n) * (Dp * Dp) * (hPh.eigenvectorUnitary : MN n)ᴴ
              = ((hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ) *
                ((hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (hPh.eigenvectorUnitary : MN n)ᴴ, hU_left, Matrix.one_mul]
            _ = P * P := by rw [← hspec']
            _ = P := hP2
            _ = (hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ := hspec'
        calc Dp * Dp
            = ((hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n)) * (Dp * Dp) *
              ((hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n)) := by
              rw [hU_left, Matrix.one_mul, Matrix.mul_one]
          _ = (hPh.eigenvectorUnitary : MN n)ᴴ *
              ((hPh.eigenvectorUnitary : MN n) * (Dp * Dp) * (hPh.eigenvectorUnitary : MN n)ᴴ) *
              (hPh.eigenvectorUnitary : MN n) := by simp only [Matrix.mul_assoc]
          _ = (hPh.eigenvectorUnitary : MN n)ᴴ *
              ((hPh.eigenvectorUnitary : MN n) * Dp * (hPh.eigenvectorUnitary : MN n)ᴴ) *
              (hPh.eigenvectorUnitary : MN n) := by rw [h1]
          _ = ((hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n)) * Dp *
              ((hPh.eigenvectorUnitary : MN n)ᴴ * (hPh.eigenvectorUnitary : MN n)) := by
              simp only [Matrix.mul_assoc]
          _ = Dp := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      have hi := congr_fun (congr_fun hDp2 i) i
      simp only [Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
      have hre := congrArg Complex.re hi
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      nlinarith
    have hsum_le : (r : ℝ) ≤ (2 ^ n : ℕ) := by
      rw [hPtr] at htrC
      have hre := congrArg Complex.re htrC
      simp only [Complex.natCast_re, Complex.re_sum, Complex.ofReal_re] at hre
      calc (r : ℝ) = ∑ i : QN n, hPh.eigenvalues i := hre
        _ ≤ ∑ _i : QN n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle1 i
        _ = (2 ^ n : ℕ) := by simp [hcardQN]
    exact_mod_cast hsum_le
  have hker_r1 := hker_diff P Ptilde hPH hP2 hexp.1.1 hexp.1.2.1 r hPtr
    (hexp.1.2.2.trans hPtr) rfl
  have hker_r2 : 2 ^ n - 2 * (2 ^ n - r) ≤
      (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
    have h1tr : (1 - Ptilde).trace = ((2 ^ n - r : ℕ) : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, hcardQN, hexp.1.2.2, hPtr, Nat.cast_sub hr_le]
    have h2tr : (1 - P).trace = ((2 ^ n - r : ℕ) : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, hcardQN, hPtr, Nat.cast_sub hr_le]
    exact hker_diff (1 - Ptilde) (1 - P)
      (by simp [hexp.1.1])
      (by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hexp.1.2.1]; abel)
      (by simp [hPH])
      (by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel)
      (2 ^ n - r) h1tr h2tr (by change (1 - Ptilde) - (1 - P) = P - Ptilde; abel)
  have hzero_count : 2 ^ n - 2 * r' ≤
      (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card := by
    have hbij : (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card =
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
      refine Finset.card_bij (fun k _ => eX (eFin k)) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro a _ b _ h; exact eFin.injective (eX.injective h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨eFin.symm (eX.symm i), by simp [hi, x_sort], by simp⟩
    rw [hbij]
    unfold r'
    rcases le_total r (2 ^ n - r) with hle | hle
    · rw [min_eq_left hle]; exact hker_r1
    · rw [min_eq_right hle]; exact hker_r2
  -- Define s : Fin h → ℝ as the top h sorted eigenvalues of X
  let s : Fin h → ℝ := fun i => x_sort ⟨i.1, by omega⟩
  have hs_nn : ∀ i : Fin h, 0 ≤ s i := by
    intro i
    have hle : (⟨i.1, by omega⟩ : Fin (2 ^ n)) ≤ Fin.rev ⟨i.1, by omega⟩ := by
      simp only [Fin.le_def, Fin.val_rev]; omega
    have hge := hx_anti hle
    have hsym := hX_symm ⟨i.1, by omega⟩
    linarith
  have hs_le1 : ∀ i : Fin h, s i ≤ 1 := fun i =>
    (abs_le.mp (hexp.2.2.1 hX_herm (eX (eFin ⟨i.1, by omega⟩)))).2
  have hs_zero : ∀ i : Fin h, r' ≤ i.1 → s i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < s i := lt_of_le_of_ne (hs_nn i) (Ne.symm hne)
    -- Then all j ≤ i have x_sort j > 0, and all rev j have x_sort (rev j) < 0,
    -- giving at least 2*(i+1) ≥ 2*(r'+1) nonzero entries, contradicting hzero_count!
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1))
        (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      omega
    have hsub_nz :
        (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)) ∪
        (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)) ⊆
        Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0) := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with hk1 | hk2
      · have hge := hx_anti (show k ≤ ⟨i.1, by omega⟩ from Fin.mk_le_mk.mpr hk1)
        linarith
      · have hle := hx_anti (show Fin.rev ⟨i.1, by omega⟩ ≤ k by
          simp only [Fin.le_def, Fin.val_rev]; omega)
        have hsym := hX_symm ⟨i.1, by omega⟩
        linarith
    have hc1 : (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)).card = i.1 + 1 := by
      have : Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨k.1, by omega, Fin.ext rfl⟩,
          fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro p q h; exact Subtype.ext (congrArg Fin.val h)
    have hc2 : (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)).card = i.1 + 1 := by
      have : Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1) =
          (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)).image Fin.rev := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk; refine ⟨Fin.rev k, ?_, Fin.rev_rev k⟩
          simp only [Fin.val_rev]; omega
        · rintro ⟨j, hj, rfl⟩; simp only [Fin.val_rev]; omega
      rw [this, Finset.card_image_of_injective _ Fin.rev_injective, hc1]
    have hcard_nz : 2 * (i.1 + 1) ≤ (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0)).card := by
      calc 2 * (i.1 + 1) = (i.1 + 1) + (i.1 + 1) := by ring
        _ = (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1) ∪
             Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)).card := by
            rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
        _ ≤ _ := Finset.card_le_card hsub_nz
    have htot : (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card +
        (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0)).card = 2 ^ n := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (2 ^ n) => x_sort k = 0) (fun _ => (1 : ℕ))
      simpa only [ne_eq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fin] using hs
    omega
  -- Pair the 2^n terms of Hoffman–Wielandt into 2 * ∑_{i < h} (s i - (2/D) lam i)^2
  have hHW_pair : ∑ k : Fin (Fintype.card (QN n)), (hX_herm.eigenvalues (eX k) - diagL (eL k)) ^ 2 =
      2 * ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
    rw [← Equiv.sum_comp eFin]
    have hrew : ∑ k : Fin (2 ^ n), (hX_herm.eigenvalues (eX (eFin k)) - diagL (eL (eFin k))) ^ 2 =
        ∑ k : Fin (2 ^ n), (x_sort k - targetL k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [hL_match k]
    rw [hrew]
    have hsplit : ∑ k : Fin (2 ^ n), (x_sort k - targetL k) ^ 2 =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 < h), (x_sort k - targetL k) ^ 2) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => ¬ k.1 < h), (x_sort k - targetL k) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have htop : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 < h),
        (x_sort k - targetL k) ^ 2 = ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro i _; exact ⟨⟨i.1, by omega⟩, by simp [i.2], Fin.ext rfl⟩
      · intro k hk
        have hlt : k.1 < h := (Finset.mem_filter.mp hk).2
        simp [s, targetL, hlt]
    have hbot : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => ¬ k.1 < h),
        (x_sort k - targetL k) ^ 2 = ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
      refine Finset.sum_bij (fun k hk => ⟨2 ^ n - 1 - k.1, by
        have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hval : 2 ^ n - 1 - a.1 = 2 ^ n - 1 - b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨2 ^ n - 1 - i.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro k hk
        have hge : ¬ k.1 < h := (Finset.mem_filter.mp hk).2
        have hsym : x_sort k = -s ⟨2 ^ n - 1 - k.1, by omega⟩ := by
          have hk' : k = Fin.rev ⟨2 ^ n - 1 - k.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_rev]; omega)
          conv_lhs => rw [hk']
          rw [hX_symm]
          rfl
        have htl : targetL k = -(2 / D * lam ⟨2 ^ n - 1 - k.1, by omega⟩) := by
          simp only [targetL, hge, ↓reduceDIte]
        rw [hsym, htl]; ring
    rw [htop, hbot]; ring
  have hclip := (paired_spectrum_rank_clipping_min hh_pos r' lam hlam_nn).1 s hs_nn hs_le1 hs_zero
  rw [← hD_eq] at hclip
  have hcomb : (8 / D ^ 2) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
       (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2)) ≤
      (4 / D) * (O_secN n P - A_secN n 1 P) := by
    calc _ ≤ 2 * ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := hclip
      _ = ∑ k : Fin (Fintype.card (QN n)), (hX_herm.eigenvalues (eX k) - diagL (eL k)) ^ 2 := hHW_pair.symm
      _ ≤ hsNormSqN n (X - Matrix.diagonal (fun x => (diagL x : ℂ))) := hHW
      _ = (4 / D) * (O_secN n P - A_secN n 1 P) := hnorm_eq
  have h4Dpos : 0 < 4 / D := by positivity
  have hmul_eq : (4 / D) * ((2 / D) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
       (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2))) =
      (8 / D ^ 2) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
       (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2)) := by
    field_simp [ne_of_gt hDpos]; ring
  rw [← hmul_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb h4Dpos


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping

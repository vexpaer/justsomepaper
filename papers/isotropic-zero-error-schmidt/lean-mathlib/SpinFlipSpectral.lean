import Mathlib
import TwoSidedResolventWitness

/-!
Spin-Flip Rank Clipping (Part 1/7): Hermitian Trace Rearrangement & Rank-Clipping Minimum.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-! ## Section 1: Hermitian Trace Rearrangement & General `n`-Qubit Odd-Sector Rank Clipping -/

/-- Exact double-Abel rearrangement inequality for any doubly stochastic matrix `W` on `Fin N`
and any two antitone real vectors `x, l : Fin N → ℝ`:
`∑ i, ∑ j, W i j * x i * l j ≤ ∑ k, x k * l k`. -/
private lemma doubly_stochastic_rearrangement {N : ℕ} (hN : 0 < N)
    (W : Fin N → Fin N → ℝ) (x l : Fin N → ℝ)
    (hW_nn : ∀ i j, 0 ≤ W i j)
    (hW_row : ∀ i, ∑ j : Fin N, W i j = 1)
    (hW_col : ∀ j, ∑ i : Fin N, W i j = 1)
    (hx : Antitone x) (hl : Antitone l) :
    ∑ i : Fin N, ∑ j : Fin N, W i j * x i * l j ≤ ∑ k : Fin N, x k * l k := by
  let last : Fin N := ⟨N - 1, by omega⟩
  let dx : Fin (N - 1) → ℝ := fun a => x ⟨a.1, by omega⟩ - x ⟨a.1 + 1, by omega⟩
  let dl : Fin (N - 1) → ℝ := fun b => l ⟨b.1, by omega⟩ - l ⟨b.1 + 1, by omega⟩
  have hdx_nn : ∀ a : Fin (N - 1), 0 ≤ dx a := fun a =>
    sub_nonneg.mpr (hx (show (⟨a.1, by omega⟩ : Fin N) ≤ ⟨a.1 + 1, by omega⟩ by
      exact Fin.mk_le_mk.mpr (Nat.le_succ _)))
  have hdl_nn : ∀ b : Fin (N - 1), 0 ≤ dl b := fun b =>
    sub_nonneg.mpr (hl (show (⟨b.1, by omega⟩ : Fin N) ≤ ⟨b.1 + 1, by omega⟩ by
      exact Fin.mk_le_mk.mpr (Nat.le_succ _)))
  have htelescope : ∀ (f : Fin N → ℝ) (i : Fin N),
      f i = f last + ∑ a : Fin (N - 1),
        if i.1 ≤ a.1 then f ⟨a.1, by omega⟩ - f ⟨a.1 + 1, by omega⟩ else 0 := by
    intro f i
    have haux : ∀ m (hm : m < N),
        f ⟨m, hm⟩ = f last + ∑ a : Fin (N - 1),
          if m ≤ a.1 then f ⟨a.1, by omega⟩ - f ⟨a.1 + 1, by omega⟩ else 0 := by
      intro m
      induction d : N - 1 - m generalizing m with
      | zero =>
        intro hm
        have hmeq : m = N - 1 := by omega
        subst hmeq
        have hzero : ∑ a : Fin (N - 1),
            (if N - 1 ≤ a.1 then f ⟨a.1, by omega⟩ - f ⟨a.1 + 1, by omega⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hlt : ¬ (N - 1 ≤ a.1) := by omega
          simp [hlt]
        rw [hzero, add_zero]
      | succ k ih =>
        intro hm
        have hm1 : m + 1 < N := by omega
        have hrec := ih (m + 1) (by omega) hm1
        let a₀ : Fin (N - 1) := ⟨m, by omega⟩
        have hdiff :
            (∑ a : Fin (N - 1), if m ≤ a.1 then f ⟨a.1, by omega⟩ - f ⟨a.1 + 1, by omega⟩ else 0) -
            (∑ a : Fin (N - 1), if m + 1 ≤ a.1 then f ⟨a.1, by omega⟩ - f ⟨a.1 + 1, by omega⟩ else 0) =
            f ⟨m, hm⟩ - f ⟨m + 1, hm1⟩ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a₀]
          · simp [a₀]
          · intro a _ hne
            have hne' : a.1 ≠ m := fun h => hne (Fin.ext h)
            by_cases hle : m ≤ a.1
            · have hle1 : m + 1 ≤ a.1 := by omega
              simp [hle, hle1]
            · have hle1 : ¬ (m + 1 ≤ a.1) := by omega
              simp [hle, hle1]
          · intro h; exact absurd (Finset.mem_univ a₀) h
        linarith
    exact haux i.1 i.2
  have hexpand : ∀ (M : Fin N → Fin N → ℝ),
      (∀ i, ∑ j : Fin N, M i j = 1) → (∀ j, ∑ i : Fin N, M i j = 1) →
      ∑ i : Fin N, ∑ j : Fin N, M i j * x i * l j =
        (N : ℝ) * x last * l last +
        l last * ∑ a : Fin (N - 1), dx a * ((a.1 + 1 : ℕ) : ℝ) +
        x last * ∑ b : Fin (N - 1), dl b * ((b.1 + 1 : ℕ) : ℝ) +
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), dx a * dl b *
          (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then M i j else 0) := by
    intro M hMr hMc
    have hcard_le : ∀ (c : Fin (N - 1)),
        (∑ i : Fin N, if i.1 ≤ c.1 then (1 : ℝ) else 0) = ((c.1 + 1 : ℕ) : ℝ) := by
      intro c
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hsub : Finset.univ.filter (fun i : Fin N => i.1 ≤ c.1) =
          (Finset.range (c.1 + 1)).attach.image (fun p => ⟨p.1, by
            have hp := Finset.mem_range.mp p.2; omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.1, by omega, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; dsimp; omega
      rw [hsub, Finset.card_image_of_injective]
      · simp
      · intro p q hpq
        exact Subtype.ext (congrArg Fin.val hpq)
    have hsum_all : ∑ i : Fin N, ∑ j : Fin N, M i j = (N : ℝ) := by
      simp [hMr]
    have hsum_row_le : ∀ a : Fin (N - 1),
        (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 then M i j else 0) = ((a.1 + 1 : ℕ) : ℝ) := by
      intro a
      calc ∑ i : Fin N, ∑ j : Fin N, (if i.1 ≤ a.1 then M i j else 0)
          = ∑ i : Fin N, (if i.1 ≤ a.1 then ∑ j : Fin N, M i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        _ = ∑ i : Fin N, (if i.1 ≤ a.1 then (1 : ℝ) else 0) := by simp [hMr]
        _ = ((a.1 + 1 : ℕ) : ℝ) := hcard_le a
    have hsum_col_le : ∀ b : Fin (N - 1),
        (∑ i : Fin N, ∑ j : Fin N, if j.1 ≤ b.1 then M i j else 0) = ((b.1 + 1 : ℕ) : ℝ) := by
      intro b
      rw [Finset.sum_comm]
      calc ∑ j : Fin N, ∑ i : Fin N, (if j.1 ≤ b.1 then M i j else 0)
          = ∑ j : Fin N, (if j.1 ≤ b.1 then ∑ i : Fin N, M i j else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        _ = ∑ j : Fin N, (if j.1 ≤ b.1 then (1 : ℝ) else 0) := by simp [hMc]
        _ = ((b.1 + 1 : ℕ) : ℝ) := hcard_le b
    have hstep1 : ∑ i : Fin N, ∑ j : Fin N, M i j * x i * l j =
        ∑ i : Fin N, ∑ j : Fin N,
          (M i j * x last * l last +
           M i j * l last * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0) +
           M i j * x last * (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0) +
           M i j * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0) *
                   (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [htelescope x i, htelescope l j]
      simp only [dx, dl]
      ring
    rw [hstep1]
    simp only [Finset.sum_add_distrib]
    have t1 : ∑ i : Fin N, ∑ j : Fin N, M i j * x last * l last = (N : ℝ) * x last * l last := by
      calc ∑ i : Fin N, ∑ j : Fin N, M i j * x last * l last
          = (∑ i : Fin N, ∑ j : Fin N, M i j) * x last * l last := by
            simp only [Finset.sum_mul]
        _ = (N : ℝ) * x last * l last := by rw [hsum_all]
    have t2 : ∑ i : Fin N, ∑ j : Fin N,
        M i j * l last * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0) =
        l last * ∑ a : Fin (N - 1), dx a * ((a.1 + 1 : ℕ) : ℝ) := by
      calc ∑ i : Fin N, ∑ j : Fin N,
            M i j * l last * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin (N - 1),
              l last * dx a * (if i.1 ≤ a.1 then M i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
        _ = ∑ a : Fin (N - 1), l last * dx a *
              (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 then M i j else 0) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = l last * ∑ a : Fin (N - 1), dx a * ((a.1 + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hsum_row_le a]; ring
    have t3 : ∑ i : Fin N, ∑ j : Fin N,
        M i j * x last * (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0) =
        x last * ∑ b : Fin (N - 1), dl b * ((b.1 + 1 : ℕ) : ℝ) := by
      calc ∑ i : Fin N, ∑ j : Fin N,
            M i j * x last * (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin (N - 1),
              x last * dl b * (if j.1 ≤ b.1 then M i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
        _ = ∑ b : Fin (N - 1), x last * dl b *
              (∑ i : Fin N, ∑ j : Fin N, if j.1 ≤ b.1 then M i j else 0) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = x last * ∑ b : Fin (N - 1), dl b * ((b.1 + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hsum_col_le b]; ring
    have t4 : ∑ i : Fin N, ∑ j : Fin N,
        M i j * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0) *
                (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), dx a * dl b *
          (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then M i j else 0) := by
      have hinner : ∀ i j : Fin N,
          M i j * (∑ a : Fin (N - 1), if i.1 ≤ a.1 then dx a else 0) *
                  (∑ b : Fin (N - 1), if j.1 ≤ b.1 then dl b else 0) =
          ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
            dx a * dl b * (if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then M i j else 0) := by
        intro i j
        rw [Finset.mul_sum (a := M i j), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : i.1 ≤ a.1 <;> by_cases hb : j.1 ≤ b.1 <;> simp [ha, hb] <;> ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [t1, t2, t3, t4]
  let I : Fin N → Fin N → ℝ := fun i j => if i = j then 1 else 0
  have hIr : ∀ i, ∑ j : Fin N, I i j = 1 := fun i => by simp [I]
  have hIc : ∀ j, ∑ i : Fin N, I i j = 1 := fun j => by simp [I]
  have hIeq : ∑ i : Fin N, ∑ j : Fin N, I i j * x i * l j = ∑ k : Fin N, x k * l k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [I]
    · intro j _ hji; simp [I, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hexpand W hW_row hW_col, ← hIeq, hexpand I hIr hIc]
  have hmain :
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), dx a * dl b *
        (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then W i j else 0) ≤
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), dx a * dl b *
        (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then I i j else 0) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hdx_nn a) (hdl_nn b))
    have hIab : (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then I i j else 0) =
        min ((a.1 + 1 : ℕ) : ℝ) ((b.1 + 1 : ℕ) : ℝ) := by
      have h1 : (∑ i : Fin N, ∑ j : Fin N, if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then I i j else 0) =
          ∑ i : Fin N, if i.1 ≤ min a.1 b.1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · by_cases hi : i.1 ≤ min a.1 b.1
          · have ha : i.1 ≤ a.1 := le_trans hi (min_le_left _ _)
            have hb : i.1 ≤ b.1 := le_trans hi (min_le_right _ _)
            simp [I, hi, ha, hb]
          · have hnot : ¬ (i.1 ≤ a.1 ∧ i.1 ≤ b.1) := fun h => hi (le_min h.1 h.2)
            simp [I, hi, hnot]
        · intro j _ hji
          split_ifs <;> simp [I, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1]
      have hcard_min : (∑ i : Fin N, if i.1 ≤ min a.1 b.1 then (1 : ℝ) else 0) =
          ((min a.1 b.1 + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hsub : Finset.univ.filter (fun i : Fin N => i.1 ≤ min a.1 b.1) =
            (Finset.range (min a.1 b.1 + 1)).attach.image (fun p => ⟨p.1, by
              have hp := Finset.mem_range.mp p.2; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.1, by omega, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩; dsimp; omega
        rw [hsub, Finset.card_image_of_injective]
        · simp
        · intro p q hpq; exact Subtype.ext (congrArg Fin.val hpq)
      rw [hcard_min]
      by_cases hab : a.1 ≤ b.1
      · rw [min_eq_left hab, min_eq_left (show ((a.1 + 1 : ℕ) : ℝ) ≤ ((b.1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.add_le_add_right hab 1)]
      · have hba : b.1 ≤ a.1 := le_of_not_ge hab
        rw [min_eq_right hba, min_eq_right (show ((b.1 + 1 : ℕ) : ℝ) ≤ ((a.1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.add_le_add_right hba 1)]
    rw [hIab]
    apply le_min
    · calc ∑ i : Fin N, ∑ j : Fin N, (if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then W i j else 0)
          ≤ ∑ i : Fin N, ∑ j : Fin N, (if i.1 ≤ a.1 then W i j else 0) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact hW_nn i j
            · exact le_rfl
        _ = ∑ i : Fin N, (if i.1 ≤ a.1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [hW_row i]
        _ = ((a.1 + 1 : ℕ) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have hsub : Finset.univ.filter (fun i : Fin N => i.1 ≤ a.1) =
                (Finset.range (a.1 + 1)).attach.image (fun p => ⟨p.1, by
                  have hp := Finset.mem_range.mp p.2; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i.1, by omega, Fin.ext rfl⟩
              · rintro ⟨m, hm, rfl⟩; dsimp; omega
            rw [hsub, Finset.card_image_of_injective]
            · simp
            · intro p q hpq; exact Subtype.ext (congrArg Fin.val hpq)
    · rw [Finset.sum_comm]
      calc ∑ j : Fin N, ∑ i : Fin N, (if i.1 ≤ a.1 ∧ j.1 ≤ b.1 then W i j else 0)
          ≤ ∑ j : Fin N, ∑ i : Fin N, (if j.1 ≤ b.1 then W i j else 0) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.2 h2
            · exact hW_nn i j
            · exact le_rfl
        _ = ∑ j : Fin N, (if j.1 ≤ b.1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [hW_col j]
        _ = ((b.1 + 1 : ℕ) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have hsub : Finset.univ.filter (fun j : Fin N => j.1 ≤ b.1) =
                (Finset.range (b.1 + 1)).attach.image (fun p => ⟨p.1, by
                  have hp := Finset.mem_range.mp p.2; omega⟩) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hj; exact ⟨j.1, by omega, Fin.ext rfl⟩
              · rintro ⟨m, hm, rfl⟩; dsimp; omega
            rw [hsub, Finset.card_image_of_injective]
            · simp
            · intro p q hpq; exact Subtype.ext (congrArg Fin.val hpq)
  linarith

/-- **Theorem 1a (Hoffman–Wielandt / Hermitian trace rearrangement inequality)**:
For any finite nonempty index type `ι` (`N = Fintype.card ι`), any Hermitian matrix
`X : Matrix ι ι ℂ`, and any real diagonal matrix `L = diagonal (fun y => (l y : ℂ))`,
sorting `X`'s eigenvalues and `l` in descending order `x_sort, l_sort : Fin N → ℝ` gives
`∑ y, ∑ z, ‖(X - L) y z‖² ≥ ∑ k, (x_sort k - l_sort k)²`. -/
theorem hermitian_trace_rearrangement_and_hw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (l : ι → ℝ) :
    ∃ (eX eL : Fin (Fintype.card ι) ≃ ι),
      Antitone (fun k => hX.eigenvalues (eX k)) ∧
      Antitone (fun k => l (eL k)) ∧
      ∑ k : Fin (Fintype.card ι), (hX.eigenvalues (eX k) - l (eL k)) ^ 2 ≤
        ∑ y : ι, ∑ z : ι, ‖(X - Matrix.diagonal (fun u => (l u : ℂ))) y z‖ ^ 2 := by
  let N := Fintype.card ι
  let e₀ : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let fX : Fin N → ℝ := fun k => hX.eigenvalues (e₀ k)
  let fL : Fin N → ℝ := fun k => l (e₀ k)
  let σX : Equiv.Perm (Fin N) := Tuple.sort fX
  let σL : Equiv.Perm (Fin N) := Tuple.sort fL
  let eX : Fin N ≃ ι := (Fin.revPerm.trans σX).trans e₀
  let eL : Fin N ≃ ι := (Fin.revPerm.trans σL).trans e₀
  have hAntiX : Antitone (fun k => hX.eigenvalues (eX k)) := by
    intro a b hab
    have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
    exact Tuple.monotone_sort fX hrev
  have hAntiL : Antitone (fun k => l (eL k)) := by
    intro a b hab
    have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
    exact Tuple.monotone_sort fL hrev
  refine ⟨eX, eL, hAntiX, hAntiL, ?_⟩
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
  have hspec : X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hX.spectral_theorem
  let D_X : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))
  let D_L : Matrix ι ι ℂ := Matrix.diagonal (fun u => (l u : ℂ))
  let W : Fin N → Fin N → ℝ := fun i j => ‖U (eL j) (eX i)‖ ^ 2
  have hW_nn : ∀ i j, 0 ≤ W i j := fun _ _ => sq_nonneg _
  have hW_row : ∀ i, ∑ j : Fin N, W i j = 1 := by
    intro i
    have h1 : ∑ u : ι, ‖U u (eX i)‖ ^ 2 = 1 := by
      have hentry := congr_fun (congr_fun hU_left (eX i)) (eX i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hentry
      have hre := congrArg Complex.re hentry
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsq : star (U u (eX i)) * U u (eX i) = ((‖U u (eX i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
    simpa [W] using (Equiv.sum_comp eL (fun u => ‖U u (eX i)‖ ^ 2)).trans h1
  have hW_col : ∀ j, ∑ i : Fin N, W i j = 1 := by
    intro j
    have h1 : ∑ u : ι, ‖U (eL j) u‖ ^ 2 = 1 := by
      have hentry := congr_fun (congr_fun hU_right (eL j)) (eL j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hentry
      have hre := congrArg Complex.re hentry
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsq : U (eL j) u * star (U (eL j) u) = ((‖U (eL j) u‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
    simpa [W] using (Equiv.sum_comp eX (fun u => ‖U (eL j) u‖ ^ 2)).trans h1
  -- Express ‖X - D_L‖_F^2 = ∑ i j, W i j * (eigX i - l j)^2 via unitary invariance of Frobenius norm
  have hFrob_eq : ∑ y : ι, ∑ z : ι, ‖(X - D_L) y z‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, W i j * (hX.eigenvalues (eX i) - l (eL j)) ^ 2 := by
    have hM : (X - D_L) * U = U * D_X - D_L * U := by
      rw [sub_mul, hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one]
    have htr1 : ∑ y : ι, ∑ z : ι, ‖(X - D_L) y z‖ ^ 2 =
        ∑ y : ι, ∑ i : ι, ‖((X - D_L) * U) y i‖ ^ 2 := by
      have h1 : (((X - D_L)ᴴ * (X - D_L)).trace).re =
          (((Uᴴ * (X - D_L)ᴴ) * ((X - D_L) * U)).trace).re := by
        congr 1
        calc ((X - D_L)ᴴ * (X - D_L)).trace
            = (1 * ((X - D_L)ᴴ * (X - D_L))).trace := by rw [Matrix.one_mul]
          _ = ((U * Uᴴ) * ((X - D_L)ᴴ * (X - D_L))).trace := by rw [hU_right]
          _ = (U * (Uᴴ * (X - D_L)ᴴ * (X - D_L))).trace := by simp [Matrix.mul_assoc]
          _ = ((Uᴴ * (X - D_L)ᴴ * (X - D_L)) * U).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * (X - D_L)ᴴ) * ((X - D_L) * U)).trace := by simp [Matrix.mul_assoc]
      have hnorm_tr : ∀ A : Matrix ι ι ℂ,
          ∑ y : ι, ∑ z : ι, ‖A y z‖ ^ 2 = ((Aᴴ * A).trace).re := by
        intro A
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        have hsq : star (A z y) * A z y = ((‖A z y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hsq, Complex.ofReal_re]
      rw [hnorm_tr (X - D_L), hnorm_tr ((X - D_L) * U)]
      simpa [Matrix.conjTranspose_mul] using h1
    rw [htr1, hM]
    have hentry : ∀ y i : ι, (U * D_X - D_L * U) y i =
        ((hX.eigenvalues i - l y : ℝ) : ℂ) * U y i := by
      intro y i
      simp only [Matrix.sub_apply, D_X, D_L, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Complex.ofReal_sub]
      ring
    have hsum_raw : ∑ y : ι, ∑ i : ι, ‖(U * D_X - D_L * U) y i‖ ^ 2 =
        ∑ i : ι, ∑ y : ι, ‖U y i‖ ^ 2 * (hX.eigenvalues i - l y) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hentry y i, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    rw [hsum_raw]
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eL]
  rw [hFrob_eq]
  have hrearr := doubly_stochastic_rearrangement hcard W
    (fun k => hX.eigenvalues (eX k)) (fun k => l (eL k)) hW_nn hW_row hW_col hAntiX hAntiL
  have hsum_x2 : ∑ i : Fin N, ∑ j : Fin N, W i j * (hX.eigenvalues (eX i)) ^ 2 =
      ∑ k : Fin N, (hX.eigenvalues (eX k)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hW_row i, one_mul]
  have hsum_l2 : ∑ i : Fin N, ∑ j : Fin N, W i j * (l (eL j)) ^ 2 =
      ∑ k : Fin N, (l (eL k)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hW_col j, one_mul]
  have hexp_lhs : ∑ i : Fin N, ∑ j : Fin N, W i j * (hX.eigenvalues (eX i) - l (eL j)) ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, W i j * (hX.eigenvalues (eX i)) ^ 2) +
      (∑ i : Fin N, ∑ j : Fin N, W i j * (l (eL j)) ^ 2) -
      2 * (∑ i : Fin N, ∑ j : Fin N, W i j * hX.eigenvalues (eX i) * l (eL j)) := by
    have hpt : ∀ i j : Fin N, W i j * (hX.eigenvalues (eX i) - l (eL j)) ^ 2 =
        W i j * (hX.eigenvalues (eX i)) ^ 2 + W i j * (l (eL j)) ^ 2 -
        2 * (W i j * hX.eigenvalues (eX i) * l (eL j)) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp_rhs : ∑ k : Fin N, (hX.eigenvalues (eX k) - l (eL k)) ^ 2 =
      (∑ k : Fin N, (hX.eigenvalues (eX k)) ^ 2) +
      (∑ k : Fin N, (l (eL k)) ^ 2) -
      2 * (∑ k : Fin N, hX.eigenvalues (eX k) * l (eL k)) := by
    have hpt : ∀ k : Fin N, (hX.eigenvalues (eX k) - l (eL k)) ^ 2 =
        (hX.eigenvalues (eX k)) ^ 2 + (l (eL k)) ^ 2 -
        2 * (hX.eigenvalues (eX k) * l (eL k)) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Theorem 1b (Paired-spectrum rank-clipping optimization)**:
For `D = 2 * h > 0`, paired magnitudes `lam : Fin h → ℝ` (`0 ≤ lam i`), and any clipped
nonnegative list `s : Fin h → ℝ` with `0 ≤ s i ≤ 1` and `s i = 0` for `i.1 ≥ r'`,
`2 * ∑ i, (s i - (2 / D) * lam i)² ≥ (8 / D²) * (∑_{i ≥ r'} lam i² + ∑_{i < r'} (max 0 (lam i - D / 2))²)`,
with exact attainment at `s_opt i = if i.1 < r' then min 1 ((2 / D) * lam i) else 0`. -/
theorem paired_spectrum_rank_clipping_min {h : ℕ} (hh : 0 < h) (r' : ℕ)
    (lam : Fin h → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) :
    let D : ℝ := 2 * (h : ℝ)
    (∀ s : Fin h → ℝ, (∀ i, 0 ≤ s i) → (∀ i, s i ≤ 1) → (∀ i : Fin h, r' ≤ i.1 → s i = 0) →
      (8 / D ^ 2) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2)) ≤
      2 * ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2) ∧
    (let s_opt : Fin h → ℝ := fun i => if i.1 < r' then min 1 ((2 / D) * lam i) else 0
     (∀ i, 0 ≤ s_opt i) ∧ (∀ i, s_opt i ≤ 1) ∧ (∀ i : Fin h, r' ≤ i.1 → s_opt i = 0) ∧
     2 * ∑ i : Fin h, (s_opt i - (2 / D) * lam i) ^ 2 =
      (8 / D ^ 2) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2))) := by
  dsimp only
  set D : ℝ := 2 * (h : ℝ)
  have hDpos : 0 < D := by positivity
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hterm_ge : ∀ (s : Fin h → ℝ) (i : Fin h),
      0 ≤ s i → s i ≤ 1 → (r' ≤ i.1 → s i = 0) →
      (8 / D ^ 2) * (if i.1 < r' then (max 0 (lam i - D / 2)) ^ 2 else lam i ^ 2) ≤
        2 * (s i - (2 / D) * lam i) ^ 2 := by
    intro s i _ hs1 hs0
    by_cases hir : i.1 < r'
    · simp only [hir, ↓reduceIte]
      by_cases hcap : lam i ≤ D / 2
      · have hmax : max 0 (lam i - D / 2) = 0 := max_eq_left (by linarith)
        rw [hmax, zero_pow (by norm_num), mul_zero]; positivity
      · have hcap' : D / 2 < lam i := lt_of_not_ge hcap
        have hmax : max 0 (lam i - D / 2) = lam i - D / 2 := max_eq_right (by linarith)
        rw [hmax]
        have hdiff : 0 ≤ (2 / D) * lam i - 1 := by
          have : 1 = (2 / D) * (D / 2) := by field_simp [hDne]
          rw [this]
          have : (2 / D) * lam i - (2 / D) * (D / 2) = (2 / D) * (lam i - D / 2) := by ring
          rw [this]; positivity
        have hle : (2 / D) * lam i - 1 ≤ (2 / D) * lam i - s i := by linarith
        have hsq : ((2 / D) * lam i - 1) ^ 2 ≤ ((2 / D) * lam i - s i) ^ 2 :=
          pow_le_pow_left₀ hdiff hle 2
        have heq1 : (8 / D ^ 2) * (lam i - D / 2) ^ 2 = 2 * ((2 / D) * lam i - 1) ^ 2 := by
          field_simp [hDne]; ring
        have heq2 : ((2 / D) * lam i - s i) ^ 2 = (s i - (2 / D) * lam i) ^ 2 := by ring
        linarith
    · simp only [hir, ↓reduceIte]
      rw [hs0 (Nat.le_of_not_lt hir), zero_sub, neg_sq]
      have : (8 / D ^ 2) * lam i ^ 2 = 2 * ((2 / D) * lam i) ^ 2 := by field_simp [hDne]; ring
      linarith
  have hsplit : ∀ (f : Fin h → ℝ) (g : Fin h → ℝ),
      (∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), f i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), g i) =
      ∑ i : Fin h, if i.1 < r' then g i else f i := by
    intro f g
    rw [add_comm]
    have hcomp : Finset.univ.filter (fun i : Fin h => r' ≤ i.1) =
        Finset.univ.filter (fun i : Fin h => ¬ (i.1 < r')) := by
      ext i; simp
    rw [hcomp, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs0 hs1 hsr
    rw [hsplit, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm_ge s i (hs0 i) (hs1 i) (hsr i)
  · intro i
    split_ifs
    · exact le_min zero_le_one (mul_nonneg (by positivity) (hlam_nn i))
    · exact le_rfl
  · intro i
    split_ifs
    · exact min_le_left _ _
    · exact zero_le_one
  · intro i hi
    have : ¬ (i.1 < r') := Nat.not_lt.mpr hi
    simp [this]
  · rw [hsplit, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hir : i.1 < r'
    · simp only [hir, ↓reduceIte]
      by_cases hcap : lam i ≤ D / 2
      · have hle1 : (2 / D) * lam i ≤ 1 := by
          have : (2 / D) * (D / 2) = 1 := by field_simp [hDne]
          calc (2 / D) * lam i ≤ (2 / D) * (D / 2) := mul_le_mul_of_nonneg_left hcap (by positivity)
            _ = 1 := this
        rw [min_eq_right hle1, sub_self, max_eq_left (by linarith)]
        ring
      · have hcap' : D / 2 < lam i := lt_of_not_ge hcap
        have hgt1 : 1 ≤ (2 / D) * lam i := by
          have : (2 / D) * (D / 2) = 1 := by field_simp [hDne]
          calc 1 = (2 / D) * (D / 2) := this.symm
            _ ≤ (2 / D) * lam i := mul_le_mul_of_nonneg_left (le_of_lt hcap') (by positivity)
        rw [min_eq_left hgt1, max_eq_right (by linarith)]
        field_simp [hDne]; ring
    · simp only [hir, ↓reduceIte, zero_sub, neg_sq]
      field_simp [hDne]; ring


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping

import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1

/-!
Spin-Flip Rank Clipping (Part 4/7): 4-Qubit Rank-5 Specialization `G(m)` & Hypercube Combinatorial Bounds.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-- Exact closed-form 4-qubit rank-five odd-sector lower bound `G(m)` in orthogonal
sum/difference coordinates `s = m₀ + m₁`, `d = m₀ - m₁`, `p = m₂ + m₃`, `r = m₂ - m₃`. -/
def G_rank5_closed (m0 m1 m2 m3 : ℝ) : ℝ :=
  let s := m0 + m1
  let d := m0 - m1
  let p := m2 + m3
  let r := m2 - m3
  (3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p +
    (max 0 (s + p - 8)) ^ 2 + (max 0 (s + r - 8)) ^ 2) / 8

set_option maxHeartbeats 800000 in
/-- **Theorem 1d (Specialization of Theorem 1 to `(n, r) = (4, 5)` and closed-form `G(m)`)**:
For any four-qubit rank-five orthogonal projector `P` locally aligned on the `Z` axes with
ordered biases `m₀ ≥ m₁ ≥ m₂ ≥ m₃ ≥ 0` (up to site permutation and sign flips):
1. `O_secN 4 P - A_secN 4 1 P = A_secN 4 3 P = A_sec 3 P`.
2. If `m₀ ≥ m₂ + m₃`, then the 3 smallest paired magnitudes are `{d + r, |d - r|, |d - p|}`,
   the 2 largest are `s + p ≥ s + r`, and hence `A_sec 3 P ≥ G_rank5_closed m0 m1 m2 m3`. -/
theorem cor_four_qubit_rank5_G_lower (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (m0 m1 m2 m3 : ℝ) (hm0 : m0 ≥ m1) (hm1 : m1 ≥ m2) (hm2 : m2 ≥ m3) (hm3 : m3 ≥ 0)
    (hperm : ∃ (π : Equiv.Perm (Fin 4)) (sgn : Fin 4 → ℝ),
      (∀ k, sgn k = 1 ∨ sgn k = -1) ∧
      m0 = sgn 0 * ((P * pauliSiteN 4 (π 0) 3).trace).re ∧
      m1 = sgn 1 * ((P * pauliSiteN 4 (π 1) 3).trace).re ∧
      m2 = sgn 2 * ((P * pauliSiteN 4 (π 2) 3).trace).re ∧
      m3 = sgn 3 * ((P * pauliSiteN 4 (π 3) 3).trace).re)
    (hm0_ge : m2 + m3 ≤ m0) :
    G_rank5_closed m0 m1 m2 m3 ≤ A_sec 3 P := by
  have hthm1 := thm1_general_odd_sector_rank_clipping (n := 4) (by norm_num) 5 P hPH hP2
    (by simpa using hPtr) halign
  rcases hthm1 with ⟨e_lam, hlam_anti, hbound⟩
  -- First show O_secN 4 P - A_secN 4 1 P = A_sec 3 P
  have hA3_eq : O_secN 4 P - A_secN 4 1 P = A_sec 3 P := by
    have hO4 : O_secN 4 P = A_secN 4 1 P + A_secN 4 3 P := by
      unfold O_secN
      have hfilt : (Finset.range 5).filter Odd = {1, 3} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
    have hA3N : A_secN 4 3 P = A_sec 3 P := by
      unfold A_secN A_sec
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    linarith
  rw [hA3_eq] at hbound
  -- Evaluate the 8 paired magnitudes from m0, m1, m2, m3 via permutation/sign invariance
  rcases hperm with ⟨π, sgn, hsgn, hm0_eq, hm1_eq, hm2_eq, hm3_eq⟩
  let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  let lam : Fin 8 → ℝ := fun i =>
    |∑ k : Fin 4, m k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
  -- Map each Fin 8 representative to its 8 signed sums of (m0, m1, m2, m3)
  let s := m0 + m1
  let d := m0 - m1
  let p := m2 + m3
  let r := m2 - m3
  let u8 : Fin 8 → ℝ := ![s + p, s + r, s - r, s - p, d + p, d + r, |d - r|, |d - p|]
  -- Every u8 j appears as lam (φ j) for a bijection φ : Fin 8 ≃ Fin 8!
  let bitOf : ℝ → Bool := fun c => if c = 1 then false else true
  have hbit : ∀ k, (if bitOf (sgn k) then (-1 : ℝ) else 1) = sgn k := by
    intro k
    rcases hsgn k with h | h
    · simp [bitOf, h]
    · simp [bitOf, h]; norm_num
  let signs8 : Fin 8 → (Fin 4 → Bool) :=
    ![![false, false, false, false],
      ![false, false, false, true],
      ![false, false, true, false],
      ![false, false, true, true],
      ![false, true, false, false],
      ![false, true, false, true],
      ![false, true, true, false],
      ![false, true, true, true]]
  let toQN : Fin 8 → QN 4 := fun j k => xor (signs8 j (π.symm k)) (bitOf (sgn (π.symm k)))
  let toRep : Fin 8 → { x : QN 4 // x ⟨0, by norm_num⟩ = false } := fun j =>
    let x := toQN j
    if hx : x ⟨0, by norm_num⟩ = false then ⟨x, hx⟩
    else ⟨fun k => !(x k), by cases h0 : x ⟨0, by norm_num⟩ <;> simp_all⟩
  have htoRep_inj : Function.Injective toRep := by
    intro j₁ j₂ h
    have hx_eq : toQN j₁ = toQN j₂ ∨ toQN j₁ = fun k => !(toQN j₂ k) := by
      simp only [toRep] at h
      split_ifs at h with h1 h2 h2
      · left; exact congrArg Subtype.val h
      · right; exact congrArg Subtype.val h
      · right; ext k; have hk := congr_fun (congrArg Subtype.val h) k; dsimp only at hk
        have hnot_eq : ∀ x y : Bool, (!x) = y → x = !y := by decide
        exact hnot_eq _ _ hk
      · left; ext k; have hk := congr_fun (congrArg Subtype.val h) k; dsimp only at hk
        have hnot_inj : ∀ x y : Bool, (!x) = (!y) → x = y := by decide
        exact hnot_inj _ _ hk
    rcases hx_eq with heq | heq
    · have hs : signs8 j₁ = signs8 j₂ := by
        ext a
        have hk := congr_fun heq (π a)
        simp only [toQN, Equiv.symm_apply_apply] at hk
        have hxor_cancel : ∀ x y z : Bool, xor x z = xor y z → x = y := by decide
        exact hxor_cancel _ _ _ hk
      have hsigns_inj : ∀ a b : Fin 8, signs8 a = signs8 b → a = b := by decide
      exact hsigns_inj j₁ j₂ hs
    · have hs : signs8 j₁ 0 = !(signs8 j₂ 0) := by
        have hk := congr_fun heq (π 0)
        simp only [toQN, Equiv.symm_apply_apply] at hk
        have hxor_not : ∀ x y z : Bool, xor x z = !(xor y z) → x = !y := by decide
        exact hxor_not _ _ _ hk
      have hsigns_0 : ∀ a : Fin 8, signs8 a 0 = false := by decide
      have h01 := hsigns_0 j₁; have h02 := hsigns_0 j₂
      simp [h01, h02] at hs
  let φ : Fin 8 ≃ Fin 8 :=
    (Equiv.ofBijective toRep (by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨htoRep_inj, by decide⟩)).trans e_lam.symm
  have hlam_φ : ∀ j : Fin 8, lam (φ j) = u8 j := by
    intro j
    have h1 : lam (φ j) = |∑ k : Fin 4, m k * (if (toRep j).1 k then (-1 : ℝ) else 1)| := by
      dsimp only [lam, φ, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    have h2 : |∑ k : Fin 4, m k * (if (toRep j).1 k then (-1 : ℝ) else 1)| =
        |∑ k : Fin 4, m k * (if toQN j k then (-1 : ℝ) else 1)| := by
      simp only [toRep]
      split_ifs with hx
      · rfl
      · rw [← abs_neg, ← Finset.sum_neg_distrib]
        refine congrArg abs (Finset.sum_congr rfl fun k _ => ?_)
        dsimp only
        have hsign : ∀ b : Bool, -(if !b then (-1 : ℝ) else 1) = (if b then (-1 : ℝ) else 1) := by
          intro b; cases b <;> norm_num
        rw [← mul_neg, hsign]
    rw [h1, h2, ← Equiv.sum_comp π]
    have hterm : ∀ a : Fin 4,
        m (π a) * (if toQN j (π a) then (-1 : ℝ) else 1) =
        (sgn a * m (π a)) * (if signs8 j a then (-1 : ℝ) else 1) := by
      intro a
      simp only [toQN, Equiv.symm_apply_apply]
      have hmul : ∀ b c : Bool,
          (if xor b c then (-1 : ℝ) else 1) =
          (if c then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) := by
        intro b c; cases b <;> cases c <;> norm_num
      rw [hmul, hbit a]; ring
    simp_rw [hterm, Fin.sum_univ_four]
    dsimp only [m]
    rw [← hm0_eq, ← hm1_eq, ← hm2_eq, ← hm3_eq]
    have hsg0 : signs8 0 0 = false ∧ signs8 0 1 = false ∧ signs8 0 2 = false ∧ signs8 0 3 = false := by decide
    have hsg1 : signs8 1 0 = false ∧ signs8 1 1 = false ∧ signs8 1 2 = false ∧ signs8 1 3 = true := by decide
    have hsg2 : signs8 2 0 = false ∧ signs8 2 1 = false ∧ signs8 2 2 = true ∧ signs8 2 3 = false := by decide
    have hsg3 : signs8 3 0 = false ∧ signs8 3 1 = false ∧ signs8 3 2 = true ∧ signs8 3 3 = true := by decide
    have hsg4 : signs8 4 0 = false ∧ signs8 4 1 = true ∧ signs8 4 2 = false ∧ signs8 4 3 = false := by decide
    have hsg5 : signs8 5 0 = false ∧ signs8 5 1 = true ∧ signs8 5 2 = false ∧ signs8 5 3 = true := by decide
    have hsg6 : signs8 6 0 = false ∧ signs8 6 1 = true ∧ signs8 6 2 = true ∧ signs8 6 3 = false := by decide
    have hsg7 : signs8 7 0 = false ∧ signs8 7 1 = true ∧ signs8 7 2 = true ∧ signs8 7 3 = true := by decide
    have hif_f : (if (false : Bool) then (-1 : ℝ) else 1) = 1 := by simp
    have hif_t : (if (true : Bool) then (-1 : ℝ) else 1) = -1 := by simp
    have hu0 : u8 0 = s + p := by simp only [u8, Matrix.cons_val]
    have hu1 : u8 1 = s + r := by simp only [u8, Matrix.cons_val]
    have hu2 : u8 2 = s - r := by simp only [u8, Matrix.cons_val]
    have hu3 : u8 3 = s - p := by simp only [u8, Matrix.cons_val]
    have hu4 : u8 4 = d + p := by simp only [u8, Matrix.cons_val]
    have hu5 : u8 5 = d + r := by simp only [u8, Matrix.cons_val]
    have hu6 : u8 6 = |d - r| := by simp only [u8, Matrix.cons_val]
    have hu7 : u8 7 = |d - p| := by simp only [u8, Matrix.cons_val]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hsg0.1, hsg0.2.1, hsg0.2.2.1, hsg0.2.2.2, hif_f, hu0]; dsimp only [s, p]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg1.1, hsg1.2.1, hsg1.2.2.1, hsg1.2.2.2, hif_f, hif_t, hu1]; dsimp only [s, r]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg2.1, hsg2.2.1, hsg2.2.2.1, hsg2.2.2.2, hif_f, hif_t, hu2]; dsimp only [s, r]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg3.1, hsg3.2.1, hsg3.2.2.1, hsg3.2.2.2, hif_f, hif_t, hu3]; dsimp only [s, p]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg4.1, hsg4.2.1, hsg4.2.2.1, hsg4.2.2.2, hif_f, hif_t, hu4]; dsimp only [d, p]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg5.1, hsg5.2.1, hsg5.2.2.1, hsg5.2.2.2, hif_f, hif_t, hu5]; dsimp only [d, r]; rw [abs_of_nonneg (by linarith)]; ring
    · rw [hsg6.1, hsg6.2.1, hsg6.2.2.1, hsg6.2.2.2, hif_f, hif_t, hu6]; dsimp only [d, r]; exact congrArg abs (by ring)
    · rw [hsg7.1, hsg7.2.1, hsg7.2.2.1, hsg7.2.2.2, hif_f, hif_t, hu7]; dsimp only [d, p]; exact congrArg abs (by ring)
  -- Check that u8 0 ≥ u8 1 ≥ u8 2 ≥ max (u8 3) (u8 4) ≥ max (u8 5) (max (u8 6) (u8 7))!
  -- Specifically, EVERY one of u8 0, u8 1, u8 2, u8 3, u8 4 is ≥ ALL of u8 5, u8 6, u8 7!
  have htop5_ge_bot3 : ∀ a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
      ∀ b ∈ ({5, 6, 7} : Finset (Fin 8)), u8 b ≤ u8 a := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      simp only [u8, Matrix.cons_val, s, d, p, r] <;>
      first
      | linarith
      | (rw [abs_le]; constructor <;> linarith)
  -- Consequently:
  -- (i) The 3 smallest sorted values lam 5, lam 6, lam 7 satisfy
  --     lam 5^2 + lam 6^2 + lam 7^2 ≥ u8 5^2 + u8 6^2 + u8 7^2 (in fact equality!)
  --     Proof: by majorization/sorting, for any 3-subset B, if ∀ a ∉ B, ∀ b ∈ B, f b ≤ f a,
  --     then the 3 smallest sorted values are a permutation of {f b | b ∈ B}!
  -- (ii) Similarly, u8 0 ≥ u8 1 ≥ all others, so lam 0 = u8 0 and lam 1 = u8 1!
  have hlam0_ge : u8 0 ≤ lam 0 := by
    rw [← hlam_φ 0]; exact hlam_anti (Fin.zero_le _)
  have hlam1_ge : u8 1 ≤ lam 1 := by
    -- Both φ 0 and φ 1 have lam ≥ u8 1; since φ 0 ≠ φ 1, at least one has index ≥ 1!
    have hne : φ 0 ≠ φ 1 := fun h => absurd (φ.injective h) (by decide)
    have h0 : u8 1 ≤ lam (φ 0) := by
      rw [hlam_φ 0]; simp [u8, s, p, r]; linarith
    have h1 : u8 1 ≤ lam (φ 1) := by rw [hlam_φ 1]
    by_cases h01 : (1 : Fin 8) ≤ φ 0
    · exact le_trans h0 (hlam_anti h01)
    · have h0z : φ 0 = 0 := Fin.ext (by omega)
      have h1ge : (1 : Fin 8) ≤ φ 1 := by
        rw [Fin.le_def]; by_contra hlt; exact hne (h0z.trans (Fin.ext (by omega)).symm)
      exact le_trans h1 (hlam_anti h1ge)
  have hbot3_sum : u8 5 ^ 2 + u8 6 ^ 2 + u8 7 ^ 2 ≤ lam 5 ^ 2 + lam 6 ^ 2 + lam 7 ^ 2 := by
    have hsum_all : ∑ i : Fin 8, lam i ^ 2 = ∑ j : Fin 8, u8 j ^ 2 := by
      rw [← Equiv.sum_comp φ]
      exact Finset.sum_congr rfl fun j _ => by rw [hlam_φ j]
    let Top5 : Finset (Fin 8) := {0, 1, 2, 3, 4}
    let Bot3 : Finset (Fin 8) := {5, 6, 7}
    let A_in := Top5.filter (fun a => φ a ∈ Top5)
    let A_out := Top5.filter (fun a => φ a ∉ Top5)
    let B_in := Bot3.filter (fun b => φ b ∈ Top5)
    have hdisj_TB : Disjoint Top5 Bot3 := by decide
    have hunion_TB : Top5 ∪ Bot3 = Finset.univ := by decide
    have hcard_eq : A_out.card = B_in.card := by
      have h1 : A_in.card + A_out.card = Top5.card :=
        Finset.card_filter_add_card_filter_not _
      have h2 : (A_in ∪ B_in).card = Top5.card := by
        have hbij : A_in ∪ B_in = Finset.univ.filter (fun j => φ j ∈ Top5) := by
          ext j
          simp only [A_in, B_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            rcases Finset.mem_union.mp (by rw [hunion_TB]; exact Finset.mem_univ j) with hT | hB
            · exact Or.inl ⟨hT, h⟩
            · exact Or.inr ⟨hB, h⟩
        rw [hbij]
        refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
        · intro j hj; exact (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact φ.injective h
        · intro i hi; exact ⟨φ.symm i, by simp [hi], φ.apply_symm_apply i⟩
      have hdisj_AB : Disjoint A_in B_in :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_TB
      rw [Finset.card_union_of_disjoint hdisj_AB] at h2
      omega
    have hsum_top5_le : ∑ i ∈ Top5, lam i ^ 2 ≤ ∑ a ∈ Top5, u8 a ^ 2 := by
      have hlhs : ∑ i ∈ Top5, lam i ^ 2 = (∑ a ∈ A_in, u8 a ^ 2) + (∑ b ∈ B_in, u8 b ^ 2) := by
        have hbij : ∑ i ∈ Top5, lam i ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j => φ j ∈ Top5), u8 j ^ 2 := by
          refine Finset.sum_bij (fun i _ => φ.symm i) ?_ ?_ ?_ ?_
          · intro i hi; simp [hi]
          · intro a _ b _ h; exact φ.symm.injective h
          · intro j hj; exact ⟨φ j, (Finset.mem_filter.mp hj).2, φ.symm_apply_apply j⟩
          · intro i _; rw [← hlam_φ (φ.symm i), φ.apply_symm_apply]
        rw [hbij]
        have heq_set : Finset.univ.filter (fun j => φ j ∈ Top5) = A_in ∪ B_in := by
          ext j
          simp only [A_in, B_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            rcases Finset.mem_union.mp (by rw [hunion_TB]; exact Finset.mem_univ j) with hT | hB
            · exact Or.inl ⟨hT, h⟩
            · exact Or.inr ⟨hB, h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        rw [heq_set, Finset.sum_union (Disjoint.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_TB)]
      have hrhs : ∑ a ∈ Top5, u8 a ^ 2 = (∑ a ∈ A_in, u8 a ^ 2) + (∑ a ∈ A_out, u8 a ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hlhs, hrhs]
      have hB_le_A : ∑ b ∈ B_in, u8 b ^ 2 ≤ ∑ a ∈ A_out, u8 a ^ 2 := by
        by_cases hemp : B_in = ∅
        · rw [hemp, Finset.sum_empty]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · have hneB : B_in.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          have hneA : A_out.Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact hneB.card_pos)
          -- Pick max on B_in and min on A_out
          obtain ⟨b₀, hb₀, hb₀_max⟩ := B_in.exists_max_image (fun b => u8 b ^ 2) hneB
          obtain ⟨a₀, ha₀, ha₀_min⟩ := A_out.exists_min_image (fun a => u8 a ^ 2) hneA
          have hle_ba : u8 b₀ ^ 2 ≤ u8 a₀ ^ 2 := by
            have hb_nn : 0 ≤ u8 b₀ := by rw [← hlam_φ b₀]; exact abs_nonneg _
            have hle1 := htop5_ge_bot3 a₀ (Finset.mem_of_mem_filter a₀ ha₀)
              b₀ (Finset.mem_of_mem_filter b₀ hb₀)
            exact pow_le_pow_left₀ hb_nn hle1 2
          calc ∑ b ∈ B_in, u8 b ^ 2 ≤ ∑ _b ∈ B_in, u8 b₀ ^ 2 := Finset.sum_le_sum hb₀_max
            _ = (B_in.card : ℝ) * u8 b₀ ^ 2 := by simp
            _ = (A_out.card : ℝ) * u8 b₀ ^ 2 := by rw [hcard_eq]
            _ ≤ (A_out.card : ℝ) * u8 a₀ ^ 2 := mul_le_mul_of_nonneg_left hle_ba (Nat.cast_nonneg _)
            _ = ∑ _a ∈ A_out, u8 a₀ ^ 2 := by simp
            _ ≤ ∑ a ∈ A_out, u8 a ^ 2 := Finset.sum_le_sum ha₀_min
      linarith
    have hsplit_lam : ∑ i : Fin 8, lam i ^ 2 = (∑ i ∈ Top5, lam i ^ 2) + (∑ i ∈ Bot3, lam i ^ 2) := by
      rw [← Finset.sum_union hdisj_TB, hunion_TB]
    have hsplit_u8 : ∑ j : Fin 8, u8 j ^ 2 = (∑ a ∈ Top5, u8 a ^ 2) + (∑ b ∈ Bot3, u8 b ^ 2) := by
      rw [← Finset.sum_union hdisj_TB, hunion_TB]
    have hBot_lam : ∑ i ∈ Bot3, lam i ^ 2 = lam 5 ^ 2 + lam 6 ^ 2 + lam 7 ^ 2 := by
      simp [Bot3, add_assoc]
    have hBot_u8 : ∑ b ∈ Bot3, u8 b ^ 2 = u8 5 ^ 2 + u8 6 ^ 2 + u8 7 ^ 2 := by
      simp [Bot3, add_assoc]
    linarith
  -- Combine with Theorem 1's bound at D = 16, r' = 5!
  have hbound' : (1 / 8 : ℝ) *
      ((lam 5 ^ 2 + lam 6 ^ 2 + lam 7 ^ 2) +
       ((max 0 (lam 0 - 8)) ^ 2 + (max 0 (lam 1 - 8)) ^ 2)) ≤ A_sec 3 P := by
    have hfilt1 : Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1) = {5, 6, 7} := by
      decide
    have hfilt2 : Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)) = {0, 1, 2, 3, 4} := by
      decide
    have hsub01 : ({0, 1} : Finset (Fin 8)) ⊆ {0, 1, 2, 3, 4} := by decide
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1), lam i ^ 2 =
        lam 5 ^ 2 + lam 6 ^ 2 + lam 7 ^ 2 := by
      rw [hfilt1]; simp [add_assoc]
    have hsum2 : (max 0 (lam 0 - 8)) ^ 2 + (max 0 (lam 1 - 8)) ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)),
          (max 0 (lam i - (2 : ℝ) ^ 4 / 2)) ^ 2 := by
      rw [hfilt2]
      have h1 : (max 0 (lam 0 - 8)) ^ 2 + (max 0 (lam 1 - 8)) ^ 2 =
          ∑ i ∈ ({0, 1} : Finset (Fin 8)), (max 0 (lam i - (2 : ℝ) ^ 4 / 2)) ^ 2 := by
        rw [Finset.sum_pair (by decide)]; norm_num
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub01 fun _ _ _ => sq_nonneg _
    have hcoeff : (2 : ℝ) / (2 : ℝ) ^ 4 = 1 / 8 := by norm_num
    have hbound_lam : (2 : ℝ) / (2 : ℝ) ^ 4 *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)),
            (max 0 (lam i - (2 : ℝ) ^ 4 / 2)) ^ 2)) ≤ A_sec 3 P := hbound
    rw [hcoeff, hsum1] at hbound_lam
    linarith
  have hmax0 : (max 0 (s + p - 8)) ^ 2 ≤ (max 0 (lam 0 - 8)) ^ 2 := by
    have h1 : max 0 (s + p - 8) ≤ max 0 (lam 0 - 8) :=
      max_le_max_left 0 (by simpa [u8] using sub_le_sub_right hlam0_ge 8)
    exact pow_le_pow_left₀ (le_max_left _ _) h1 2
  have hmax1 : (max 0 (s + r - 8)) ^ 2 ≤ (max 0 (lam 1 - 8)) ^ 2 := by
    have h1 : max 0 (s + r - 8) ≤ max 0 (lam 1 - 8) :=
      max_le_max_left 0 (by simpa [u8] using sub_le_sub_right hlam1_ge 8)
    exact pow_le_pow_left₀ (le_max_left _ _) h1 2
  have hbot_alg : u8 5 ^ 2 + u8 6 ^ 2 + u8 7 ^ 2 = 3 * d ^ 2 + 2 * r ^ 2 + p ^ 2 - 2 * d * p := by
    simp only [u8, Matrix.cons_val, sq_abs]
    ring
  unfold G_rank5_closed
  dsimp only
  linarith

/-! ## Section 2: Four-Qubit Trace-Five Diagonal Odd-Sector Envelope (`A₁ - A₃ ≤ 34`) -/

/-- Sign vector `z_v ∈ {±1}^4` of a 4-cube vertex `v : Q4`. -/
def zVec (v : Q4) : Fin 4 → ℝ := fun j => if v j then (-1 : ℝ) else 1

set_option maxHeartbeats 1000000 in
/-- **Theorem 2a (Exact combinatorial and parallelogram hypercube bounds)**:
1. For any `S : Finset Q4` with `S.card ≤ 5`:
   - `2 * ∑ j, (∑ v ∈ S, zVec v j)² - 8 * S.card ≤ 32`;
   - if `S.card = 5`, then `∑ j, (∑ v ∈ S, zVec v j)² ≤ 36`.
2. For any `S : Finset Q4` with `S.card = 4`, any two adjacent vertices `x, y ∉ S`
   (differing in exactly one coordinate `k : Fin 4`), and any `t ∈ [0, 1]`:
   `2 * ∑ j, ((∑ v ∈ S, zVec v j) + t * zVec x j + (1 - t) * zVec y j)² - 8 * (4 + t² + (1 - t)²) ≤ 34`,
   with exact attainment `34` at `S = {0000, 0001, 0010, 0011}`, `x = 0100`, `y = 0101`, `t = 1/2`. -/
theorem hypercube_sum_sq_bounds :
    (∀ S : Finset Q4, S.card ≤ 5 →
      2 * (∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2) - 8 * (S.card : ℝ) ≤ 32) ∧
    (∀ S : Finset Q4, S.card = 5 →
      ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 36) ∧
    (∀ (S : Finset Q4) (x y : Q4) (k : Fin 4) (t : ℝ),
      S.card = 4 → x ∉ S → y ∉ S → x k ≠ y k → (∀ j : Fin 4, j ≠ k → x j = y j) →
      0 ≤ t → t ≤ 1 →
      2 * (∑ j : Fin 4, ((∑ v ∈ S, zVec v j) + t * zVec x j + (1 - t) * zVec y j) ^ 2) -
        8 * (4 + t ^ 2 + (1 - t) ^ 2) ≤ 34) ∧
    (∃ (S : Finset Q4) (x y : Q4),
      S.card = 4 ∧ x ∉ S ∧ y ∉ S ∧
      2 * (∑ j : Fin 4, ((∑ v ∈ S, zVec v j) + (1 / 2 : ℝ) * zVec x j + (1 / 2 : ℝ) * zVec y j) ^ 2) -
        8 * (4 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 34) := by
  -- Helper: integer sum per coordinate has same parity as S.card and |sum| ≤ S.card
  have hint : ∀ (S : Finset Q4) (j : Fin 4),
      ∃ n : ℤ, (∑ v ∈ S, zVec v j) = (n : ℝ) ∧ |n| ≤ (S.card : ℤ) ∧
        (n + (S.card : ℤ)) % 2 = 0 := by
    intro S j
    refine ⟨∑ v ∈ S, if v j then (-1 : ℤ) else 1, ?_, ?_, ?_⟩
    · push_cast; refine Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp [hv, zVec]
    · calc |∑ v ∈ S, if v j then (-1 : ℤ) else 1|
          ≤ ∑ v ∈ S, |if v j then (-1 : ℤ) else 1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _v ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp
        _ = (S.card : ℤ) := by simp
    · have hadd : (∑ v ∈ S, if v j then (-1 : ℤ) else 1) + (S.card : ℤ) =
          2 * ((S.filter (fun v => v j = false)).card : ℤ) := by
        have h1 : (S.card : ℤ) = ∑ _v ∈ S, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_add_distrib, Finset.card_filter]
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp
      rw [hadd]; omega
  -- Helper: fixing k distinct coordinates leaves at most 2^(4-k) vertices in Q4
  have hfix2 : ∀ (a b : Fin 4) (sa sb : Bool), a ≠ b →
      (Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb)).card = 4 := by
    intro a b sa sb hab
    fin_cases a <;> fin_cases b <;> cases sa <;> cases sb <;> first | exact absurd rfl hab | decide
  have hfix3 : ∀ (a b c : Fin 4) (sa sb sc : Bool), a ≠ b → a ≠ c → b ≠ c →
      (Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb ∧ v c = sc)).card = 2 := by
    intro a b c sa sb sc hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> cases sa <;> cases sb <;> cases sc <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
  -- Count of vertices with a given sign in coordinate j from the sum
  have hcount_sign : ∀ (S : Finset Q4) (j : Fin 4) (s : Bool) (n : ℤ),
      (∑ v ∈ S, zVec v j) = (n : ℝ) →
      (2 * ((S.filter (fun v => v j = s)).card : ℤ)) =
        (S.card : ℤ) + (if s then -n else n) := by
    intro S j s n hn
    have hnZ : (∑ v ∈ S, if v j then (-1 : ℤ) else 1) = n := by
      have h1 : (∑ v ∈ S, zVec v j) = ((∑ v ∈ S, if v j then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp [hv, zVec]
      rw [h1] at hn; exact_mod_cast hn
    have hcard : (S.card : ℤ) = ∑ _v ∈ S, (1 : ℤ) := by simp
    rw [Finset.card_filter, ← hnZ, hcard]
    push_cast
    rw [Finset.mul_sum]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp
    · simp only [↓reduceIte]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by cases hv : v j <;> simp
  have hcard_of_abs : ∀ (S : Finset Q4) (j : Fin 4) (n k : ℤ),
      (∑ v ∈ S, zVec v j) = (n : ℝ) → 0 < k → |n| = k →
      (2 * ((S.filter (fun v => v j = decide (n < 0))).card : ℤ)) = (S.card : ℤ) + k := by
    intro S j n k hn hk habs
    have hc := hcount_sign S j (decide (n < 0)) n hn
    rcases (abs_eq (le_of_lt hk)).mp habs with h | h
    · have hs : decide (n < 0) = false := by rw [h]; simp [not_lt.mpr (le_of_lt hk)]
      have hcond : (if decide (n < 0) = true then -n else n) = k := by rw [hs, h]; simp
      rw [hcond] at hc; exact hc
    · have hs : decide (n < 0) = true := by rw [h]; simp [hk]
      have hcond : (if decide (n < 0) = true then -n else n) = k := by rw [hs, h]; simp
      rw [hcond] at hc; exact hc
  -- Part 1b: For S.card = 5, ∑ j, (∑ v ∈ S, zVec v j)^2 ≤ 36
  have hcard5 : ∀ S : Finset Q4, S.card = 5 → ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 36 := by
    intro S hS5
    choose n hn hle hpar using fun j => hint S j
    have hodd : ∀ j : Fin 4, |n j| = 1 ∨ |n j| = 3 ∨ |n j| = 5 := by
      intro j; have := hle j; have := hpar j; rw [hS5] at *
      rcases abs_cases (n j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- At most one coordinate has |n j| = 5, and if one has 5, at most one other has |n j| ≥ 3!
    by_cases h5 : ∃ a : Fin 4, |n a| = 5
    · rcases h5 with ⟨a, ha5⟩
      -- Every other coordinate b ≠ a has |n b| ≤ 3
      have hno2_five : ∀ b : Fin 4, b ≠ a → |n b| ≠ 5 := by
        intro b hba hb5
        let sa : Bool := decide (n a < 0)
        let sb : Bool := decide (n b < 0)
        have hca : (S.filter (fun v => v a = sa)).card = 5 := by
          have hc := hcard_of_abs S a (n a) 5 (hn a) (by norm_num) ha5
          rw [hS5] at hc; dsimp only [sa]; omega
        have hcb : (S.filter (fun v => v b = sb)).card = 5 := by
          have hc := hcard_of_abs S b (n b) 5 (hn b) (by norm_num) hb5
          rw [hS5] at hc; dsimp only [sb]; omega
        have hall_a : ∀ v ∈ S, v a = sa := fun v hv => by
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hS5, hca])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        have hall_b : ∀ v ∈ S, v b = sb := fun v hv => by
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hS5, hcb])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        have hsub : S ⊆ Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb) :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_a v hv, hall_b v hv⟩
        have hc := Finset.card_le_card hsub
        rw [hS5, hfix2 a b sa sb hba.symm] at hc; omega
      -- And no TWO distinct coordinates b ≠ c (both ≠ a) can have |n b| = 3 and |n c| = 3!
      have hno2_three : ∀ b c : Fin 4, b ≠ a → c ≠ a → b ≠ c → ¬ (|n b| = 3 ∧ |n c| = 3) := by
        intro b c hba hca hbc ⟨hb3, hc3⟩
        let sa : Bool := decide (n a < 0)
        let sb : Bool := decide (n b < 0)
        let sc : Bool := decide (n c < 0)
        have hca' : (S.filter (fun v => v a = sa)).card = 5 := by
          have hc := hcard_of_abs S a (n a) 5 (hn a) (by norm_num) ha5
          rw [hS5] at hc; dsimp only [sa]; omega
        have hcb' : (S.filter (fun v => v b = sb)).card = 4 := by
          have hc := hcard_of_abs S b (n b) 3 (hn b) (by norm_num) hb3
          rw [hS5] at hc; dsimp only [sb]; omega
        have hcc' : (S.filter (fun v => v c = sc)).card = 4 := by
          have hc := hcard_of_abs S c (n c) 3 (hn c) (by norm_num) hc3
          rw [hS5] at hc; dsimp only [sc]; omega
        have hall_a : ∀ v ∈ S, v a = sa := fun v hv => by
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hS5, hca'])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        let Sb := S.filter (fun v => v b = sb)
        let Sc := S.filter (fun v => v c = sc)
        have hinter_card : 3 ≤ (Sb ∩ Sc).card := by
          have hu := Finset.card_union_add_card_inter Sb Sc
          have hsub : Sb ∪ Sc ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hule := Finset.card_le_card hsub
          have hSb : Sb.card = 4 := hcb'
          have hSc : Sc.card = 4 := hcc'
          rw [hS5] at hule; omega
        have hsub3 : Sb ∩ Sc ⊆ Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb ∧ v c = sc) := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
          have hvS := Finset.mem_of_mem_filter v hvb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_a v hvS,
            (Finset.mem_filter.mp hvb).2, (Finset.mem_filter.mp hvc).2⟩
        have hc3' := Finset.card_le_card hsub3
        rw [hfix3 a b c sa sb sc hba.symm hca.symm hbc] at hc3'
        omega
      -- Now sum over Fin 4: |n a| = 5, at most one other is 3, rest are 1 => sum ≤ 25+9+1+1 = 36
      have hsq : ∀ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 = (((|n j| : ℤ) : ℝ) ^ 2) := by
        intro j; rw [hn j, ← sq_abs, ← Int.cast_abs]
      simp_rw [hsq, Fin.sum_univ_four]
      have hdrop5 : ∀ j : Fin 4, j ≠ a → |n j| = 1 ∨ |n j| = 3 := fun j hj => by
        rcases hodd j with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hno2_five j hj)
      have hbound4 : ∀ x y z : ℤ, (x = 1 ∨ x = 3) → (y = 1 ∨ y = 3) → (z = 1 ∨ z = 3) →
          ¬ (x = 3 ∧ y = 3) → ¬ (x = 3 ∧ z = 3) → ¬ (y = 3 ∧ z = 3) →
          (5 : ℝ) ^ 2 + ((x : ℝ) ^ 2) + ((y : ℝ) ^ 2) + ((z : ℝ) ^ 2) ≤ 36 := by
        intro x y z hx hy hz hxy hxz hyz
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          norm_num at *
      fin_cases a
      · have hb := hbound4 |n 1| |n 2| |n 3|
          (hdrop5 1 (by decide)) (hdrop5 2 (by decide)) (hdrop5 3 (by decide))
          (hno2_three 1 2 (by decide) (by decide) (by decide))
          (hno2_three 1 3 (by decide) (by decide) (by decide))
          (hno2_three 2 3 (by decide) (by decide) (by decide))
        have ha5R : ((|n 0| : ℤ) : ℝ) = 5 := by exact_mod_cast ha5
        rw [ha5R]; linarith
      · have hb := hbound4 |n 0| |n 2| |n 3|
          (hdrop5 0 (by decide)) (hdrop5 2 (by decide)) (hdrop5 3 (by decide))
          (hno2_three 0 2 (by decide) (by decide) (by decide))
          (hno2_three 0 3 (by decide) (by decide) (by decide))
          (hno2_three 2 3 (by decide) (by decide) (by decide))
        have ha5R : ((|n 1| : ℤ) : ℝ) = 5 := by exact_mod_cast ha5
        rw [ha5R]; linarith
      · have hb := hbound4 |n 0| |n 1| |n 3|
          (hdrop5 0 (by decide)) (hdrop5 1 (by decide)) (hdrop5 3 (by decide))
          (hno2_three 0 1 (by decide) (by decide) (by decide))
          (hno2_three 0 3 (by decide) (by decide) (by decide))
          (hno2_three 1 3 (by decide) (by decide) (by decide))
        have ha5R : ((|n 2| : ℤ) : ℝ) = 5 := by exact_mod_cast ha5
        rw [ha5R]; linarith
      · have hb := hbound4 |n 0| |n 1| |n 2|
          (hdrop5 0 (by decide)) (hdrop5 1 (by decide)) (hdrop5 2 (by decide))
          (hno2_three 0 1 (by decide) (by decide) (by decide))
          (hno2_three 0 2 (by decide) (by decide) (by decide))
          (hno2_three 1 2 (by decide) (by decide) (by decide))
        have ha5R : ((|n 3| : ℤ) : ℝ) = 5 := by exact_mod_cast ha5
        rw [ha5R]; linarith
    · push Not at h5
      have hle3 : ∀ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 9 := by
        intro j
        rw [hn j, ← sq_abs]
        have hj : |n j| ≤ 3 := by rcases hodd j with h | h | h <;> [omega; omega; exact absurd h (h5 j)]
        have hjR : (|n j| : ℝ) ≤ 3 := by exact_mod_cast hj
        have hnn : (0 : ℝ) ≤ (|n j| : ℝ) := by exact_mod_cast abs_nonneg (n j)
        have : ((n j : ℝ) ^ 2) = (|n j| : ℝ) ^ 2 := by rw [← sq_abs]
        nlinarith
      calc ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ ∑ _j : Fin 4, (9 : ℝ) :=
            Finset.sum_le_sum fun j _ => hle3 j
        _ = 36 := by norm_num
  -- Part 1a: For S.card ≤ 5, 2 * ∑ j, (∑ v ∈ S, zVec v j)^2 - 8 * S.card ≤ 32
  have hle5 : ∀ S : Finset Q4, S.card ≤ 5 →
      2 * (∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2) - 8 * (S.card : ℝ) ≤ 32 := by
    intro S hS
    have hcases : S.card ≤ 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases hcases with hc2 | hc3 | hc4 | hc5
    · have hterm : ∀ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
        intro j
        obtain ⟨n, hn, hle, _⟩ := hint S j
        rw [hn]
        have h1 : (|n| : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle
        have h2 : (n : ℝ) ^ 2 = (|n| : ℝ) ^ 2 := by rw [← sq_abs]
        have h3 : (0 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast abs_nonneg n
        nlinarith
      have hsum : ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 4 * (S.card : ℝ) ^ 2 := by
        calc ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ ∑ _j : Fin 4, (S.card : ℝ) ^ 2 :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = 4 * (S.card : ℝ) ^ 2 := by norm_num
      have hSc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc2
      have hSc0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · choose n hn hle hpar using fun j => hint S j
      have hodd : ∀ j : Fin 4, |n j| = 1 ∨ |n j| = 3 := by
        intro j; have := hle j; have := hpar j; rw [hc3] at *
        rcases abs_cases (n j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hnotall3 : ¬ (∀ j : Fin 4, |n j| = 3) := by
        intro hall
        let s : Q4 := fun j => decide (n j < 0)
        have hall_eq : ∀ v ∈ S, v = s := by
          intro v hv
          ext j
          have h3 : (S.filter (fun u => u j = s j)).card = 3 := by
            have hcj := hcard_of_abs S j (n j) 3 (hn j) (by norm_num) (hall j)
            rw [hc3] at hcj; dsimp only [s]; omega
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hc3, h3])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        have hsub : S ⊆ {s} := fun v hv => Finset.mem_singleton.mpr (hall_eq v hv)
        have hc := Finset.card_le_card hsub
        rw [hc3, Finset.card_singleton] at hc; omega
      have hsum_le : ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 28 := by
        have hsq : ∀ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 = (((|n j| : ℤ) : ℝ) ^ 2) := by
          intro j; rw [hn j, ← sq_abs, ← Int.cast_abs]
        simp_rw [hsq, Fin.sum_univ_four]
        have hle28 : ∀ a b c d : ℤ,
            (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) → (c = 1 ∨ c = 3) → (d = 1 ∨ d = 3) →
            ¬ (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3) →
            (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤ 28 := by
          intro a b c d ha hb hc hd hnot
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
            first | (exfalso; exact hnot ⟨rfl, rfl, rfl, rfl⟩) | norm_num
        exact hle28 |n 0| |n 1| |n 2| |n 3| (hodd 0) (hodd 1) (hodd 2) (hodd 3) (fun ⟨h0, h1, h2, h3⟩ =>
          hnotall3 fun j => by fin_cases j <;> [exact h0; exact h1; exact h2; exact h3])
      rw [hc3]; push_cast; linarith
    · choose n hn hle hpar using fun j => hint S j
      have heven : ∀ j : Fin 4, |n j| = 0 ∨ |n j| = 2 ∨ |n j| = 4 := by
        intro j; have := hle j; have := hpar j; rw [hc4] at *
        rcases abs_cases (n j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      -- If two coordinates a ≠ b have |n a| = |n b| = 4, then S is ALL 4 vertices with those two signs,
      -- so the remaining two coordinates sum to 0!
      have htwo4 : ∀ a b : Fin 4, a ≠ b → |n a| = 4 → |n b| = 4 →
          ∀ c : Fin 4, c ≠ a → c ≠ b → n c = 0 := by
        intro a b hab ha4 hb4 c hca hcb
        let sa : Bool := decide (n a < 0)
        let sb : Bool := decide (n b < 0)
        have hca' : (S.filter (fun v => v a = sa)).card = 4 := by
          have hc := hcard_of_abs S a (n a) 4 (hn a) (by norm_num) ha4
          rw [hc4] at hc; dsimp only [sa]; omega
        have hcb' : (S.filter (fun v => v b = sb)).card = 4 := by
          have hc := hcard_of_abs S b (n b) 4 (hn b) (by norm_num) hb4
          rw [hc4] at hc; dsimp only [sb]; omega
        have hall_a : ∀ v ∈ S, v a = sa := fun v hv => by
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hc4, hca'])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        have hall_b : ∀ v ∈ S, v b = sb := fun v hv => by
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hc4, hcb'])
          rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
        have hS_eq : S = Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb) :=
          Finset.eq_of_subset_of_card_le
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_a v hv, hall_b v hv⟩)
            (by rw [hc4, hfix2 a b sa sb hab])
        have hsum0 : (∑ v ∈ Finset.univ.filter (fun v : Q4 => v a = sa ∧ v b = sb),
            if v c then (-1 : ℤ) else 1) = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> cases sa <;> cases sb <;>
            first | exact absurd rfl hab | exact absurd rfl hca | exact absurd rfl hcb | decide
        have hnZ : (∑ v ∈ S, if v c then (-1 : ℤ) else 1) = n c := by
          have h1 : (∑ v ∈ S, zVec v c) = ((∑ v ∈ S, if v c then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
            push_cast; refine Finset.sum_congr rfl fun v _ => by cases hv : v c <;> simp [hv, zVec]
          have hnc := hn c
          rw [h1] at hnc; exact_mod_cast hnc
        rw [← hnZ, hS_eq, hsum0]
      have hsum_le : ∑ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 ≤ 32 := by
        have hsq : ∀ j : Fin 4, (∑ v ∈ S, zVec v j) ^ 2 = (((|n j| : ℤ) : ℝ) ^ 2) := by
          intro j; rw [hn j, ← sq_abs, ← Int.cast_abs]
        simp_rw [hsq]
        by_cases h2 : ∃ a b : Fin 4, a ≠ b ∧ |n a| = 4 ∧ |n b| = 4
        · rcases h2 with ⟨a, b, hab, ha4, hb4⟩
          have hterm : ∀ j : Fin 4, (((|n j| : ℤ) : ℝ) ^ 2) = if j = a ∨ j = b then 16 else 0 := by
            intro j
            by_cases hja : j = a
            · subst hja; simp only [true_or, ↓reduceIte, ha4]; norm_num
            · by_cases hjb : j = b
              · subst hjb; simp only [or_true, ↓reduceIte, hb4]; norm_num
              · have h0 : n j = 0 := htwo4 a b hab ha4 hb4 j hja hjb
                simp [hja, hjb, h0]
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          have hcard2 : (Finset.univ.filter (fun j : Fin 4 => j = a ∨ j = b)).card = 2 := by
            have heq : Finset.univ.filter (fun j : Fin 4 => j = a ∨ j = b) = {a, b} := by
              ext j; simp
            rw [heq, Finset.card_pair hab]
          rw [hcard2]; norm_num
        · push Not at h2
          by_cases h1 : ∃ a : Fin 4, |n a| = 4
          · rcases h1 with ⟨a, ha4⟩
            have hterm : ∀ j : Fin 4, (((|n j| : ℤ) : ℝ) ^ 2) ≤ if j = a then 16 else 4 := by
              intro j
              by_cases hja : j = a
              · subst hja; simp only [↓reduceIte, ha4]; norm_num
              · have hne4 : |n j| ≠ 4 := fun hj4 => h2 a j (Ne.symm hja) ha4 hj4
                have hle2 : |n j| = 0 ∨ |n j| = 2 := by
                  rcases heven j with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact absurd h hne4
                simp only [hja, ↓reduceIte]
                rcases hle2 with h | h <;> rw [h] <;> norm_num
            calc ∑ j : Fin 4, (((|n j| : ℤ) : ℝ) ^ 2)
                ≤ ∑ j : Fin 4, (if j = a then (16 : ℝ) else 4) := Finset.sum_le_sum fun j _ => hterm j
              _ = 16 + ∑ j ∈ Finset.univ.erase a, (4 : ℝ) := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
                    simp only [↓reduceIte]
                    congr 1
                    exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
              _ = 28 := by simp; norm_num
              _ ≤ 32 := by norm_num
          · push Not at h1
            have hterm : ∀ j : Fin 4, (((|n j| : ℤ) : ℝ) ^ 2) ≤ 4 := by
              intro j
              have hle2 : |n j| = 0 ∨ |n j| = 2 := by
                rcases heven j with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd h (h1 j)
              rcases hle2 with h | h <;> rw [h] <;> norm_num
            calc ∑ j : Fin 4, (((|n j| : ℤ) : ℝ) ^ 2)
                ≤ ∑ _j : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
              _ = 16 := by simp; norm_num
              _ ≤ 32 := by norm_num
      rw [hc4]; push_cast; linarith
    · have h5 := hcard5 S hc5
      rw [hc5]; push_cast; linarith
  -- Part 2: Adjacent fractional pair (parallelogram identity!)
  have hadj : ∀ (S : Finset Q4) (x y : Q4) (k : Fin 4) (t : ℝ),
      S.card = 4 → x ∉ S → y ∉ S → x k ≠ y k → (∀ j : Fin 4, j ≠ k → x j = y j) →
      0 ≤ t → t ≤ 1 →
      2 * (∑ j : Fin 4, ((∑ v ∈ S, zVec v j) + t * zVec x j + (1 - t) * zVec y j) ^ 2) -
        8 * (4 + t ^ 2 + (1 - t) ^ 2) ≤ 34 := by
    intro S x y k t hS4 hxS hyS hxk hxy ht0 ht1
    let M : Fin 4 → ℝ := fun j => ∑ v ∈ S, zVec v j
    let u : ℝ := 2 * t - 1
    have hu_abs : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hz_eq : ∀ j : Fin 4, j ≠ k → zVec x j = zVec y j := fun j hj => by
      simp [zVec, hxy j hj]
    have hz_opp : zVec y k = - zVec x k := by
      cases hx : x k <;> cases hy : y k <;> simp_all [zVec]
    have hz_sq : zVec x k ^ 2 = 1 := by cases hx : x k <;> simp [hx, zVec]
    -- Compute the exact quadratic in u = 2t - 1!
    have hquad_u :
        2 * (∑ j : Fin 4, (M j + t * zVec x j + (1 - t) * zVec y j) ^ 2) -
          8 * (4 + t ^ 2 + (1 - t) ^ 2) =
        2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) + 2 * (M k) ^ 2 - 36 +
          4 * u * (M k * zVec x k) - 2 * u ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hother : ∑ j ∈ Finset.univ.erase k, (M j + t * zVec x j + (1 - t) * zVec y j) ^ 2 =
          ∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hz_eq j (Finset.ne_of_mem_erase hj)]; ring
      rw [hother, hz_opp]
      have hterm_k : (M k + t * zVec x k + (1 - t) * (-zVec x k)) ^ 2 =
          (M k) ^ 2 + 2 * u * (M k * zVec x k) + u ^ 2 := by
        have : M k + t * zVec x k + (1 - t) * (-zVec x k) = M k + u * zVec x k := by
          simp only [u]; ring
        rw [this]
        linear_combination u ^ 2 * hz_sq
      rw [hterm_k]
      simp only [u]; ring
    rw [hquad_u]
    -- Bound 2 * (∑_{j ≠ k} (M j + zVec x j)^2 + M k^2) via parallelogram on S ∪ {x} and S ∪ {y}!
    have hSx : ∑ j : Fin 4, (M j + zVec x j) ^ 2 ≤ 36 := by
      have hc5 : (insert x S).card = 5 := by rw [Finset.card_insert_of_notMem hxS, hS4]
      have h5 := hcard5 (insert x S) hc5
      simpa [M, Finset.sum_insert hxS, add_comm] using h5
    have hSy : ∑ j : Fin 4, (M j + zVec y j) ^ 2 ≤ 36 := by
      have hc5 : (insert y S).card = 5 := by rw [Finset.card_insert_of_notMem hyS, hS4]
      have h5 := hcard5 (insert y S) hc5
      simpa [M, Finset.sum_insert hyS, add_comm] using h5
    have hpara : 2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) + 2 * (M k) ^ 2 =
        (∑ j : Fin 4, (M j + zVec x j) ^ 2) + (∑ j : Fin 4, (M j + zVec y j) ^ 2) - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsame : ∑ j ∈ Finset.univ.erase k, (M j + zVec y j) ^ 2 =
          ∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hz_eq j (Finset.ne_of_mem_erase hj)]
      rw [hsame, hz_opp]
      linear_combination -2 * hz_sq
    obtain ⟨nk, hnk, hnk_le, hnk_par⟩ := hint S k
    have hMk_even : |nk| = 0 ∨ |nk| = 2 ∨ |nk| = 4 := by
      rw [hS4] at hnk_le hnk_par
      rcases abs_cases nk with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] at hnk_le ⊢ <;> omega
    rcases hMk_even with h0 | h2 | h4
    · have hMk0 : M k = 0 := by
        have hnk0 : nk = 0 := abs_eq_zero.mp h0
        simp [M, hnk, hnk0]
      rw [hMk0]
      nlinarith [sq_nonneg u]
    · -- |M k| = 2: endpoint u = ±1 achieves ≥ u, and at endpoint value is 2*‖M+v_x‖^2 - 40 ≤ 32 ≤ 34!
      have hMk_abs : |M k * zVec x k| = 2 := by
        have hMk : M k = ↑nk := hnk
        rw [abs_mul, hMk]
        have hz1 : |zVec x k| = 1 := by simp [zVec]; split_ifs <;> norm_num
        rw [hz1, mul_one]
        exact_mod_cast h2
      have hquad_end : 4 * u * (M k * zVec x k) - 2 * u ^ 2 ≤ 4 * |M k * zVec x k| - 2 := by
        have h1 : |u| ≤ 1 := hu_abs
        have h2' : u * (M k * zVec x k) ≤ |u| * |M k * zVec x k| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : (1 - |u|) * (2 * |M k * zVec x k| - 1 - |u|) ≥ 0 := by
          nlinarith [abs_nonneg u, hMk_abs]
        have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith
      -- Check value at endpoint: 2*∑_{j≠k} + 2*Mk^2 + 4|Mk| + 2 = 2*max(∑(M+vx)^2, ∑(M+vy)^2) ≤ 72!
      have hmax_end : 2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
          2 * (M k) ^ 2 + 4 * |M k * zVec x k| + 2 ≤ 72 := by
        have hdiff_x : 2 * (∑ j : Fin 4, (M j + zVec x j) ^ 2) =
            2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
            2 * (M k) ^ 2 + 4 * (M k * zVec x k) + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          linear_combination 2 * hz_sq
        have hdiff_y : 2 * (∑ j : Fin 4, (M j + zVec y j) ^ 2) =
            2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
            2 * (M k) ^ 2 - 4 * (M k * zVec x k) + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hsame : ∑ j ∈ Finset.univ.erase k, (M j + zVec y j) ^ 2 =
              ∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2 :=
            Finset.sum_congr rfl fun j hj => by rw [hz_eq j (Finset.ne_of_mem_erase hj)]
          rw [hsame, hz_opp]
          linear_combination 2 * hz_sq
        rcases le_or_gt 0 (M k * zVec x k) with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith
        · rw [abs_of_neg hneg]; linarith
      linarith
    · have hMk_abs : |M k * zVec x k| = 4 := by
        have hMk : M k = ↑nk := hnk
        rw [abs_mul, hMk]
        have hz1 : |zVec x k| = 1 := by simp [zVec]; split_ifs <;> norm_num
        rw [hz1, mul_one]
        exact_mod_cast h4
      have hquad_end : 4 * u * (M k * zVec x k) - 2 * u ^ 2 ≤ 4 * |M k * zVec x k| - 2 := by
        have h1 : |u| ≤ 1 := hu_abs
        have h2' : u * (M k * zVec x k) ≤ |u| * |M k * zVec x k| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : (1 - |u|) * (2 * |M k * zVec x k| - 1 - |u|) ≥ 0 := by
          nlinarith [abs_nonneg u, hMk_abs]
        have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith
      have hmax_end : 2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
          2 * (M k) ^ 2 + 4 * |M k * zVec x k| + 2 ≤ 72 := by
        have hdiff_x : 2 * (∑ j : Fin 4, (M j + zVec x j) ^ 2) =
            2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
            2 * (M k) ^ 2 + 4 * (M k * zVec x k) + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          linear_combination 2 * hz_sq
        have hdiff_y : 2 * (∑ j : Fin 4, (M j + zVec y j) ^ 2) =
            2 * (∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2) +
            2 * (M k) ^ 2 - 4 * (M k * zVec x k) + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hsame : ∑ j ∈ Finset.univ.erase k, (M j + zVec y j) ^ 2 =
              ∑ j ∈ Finset.univ.erase k, (M j + zVec x j) ^ 2 :=
            Finset.sum_congr rfl fun j hj => by rw [hz_eq j (Finset.ne_of_mem_erase hj)]
          rw [hsame, hz_opp]
          linear_combination 2 * hz_sq
        rcases le_or_gt 0 (M k * zVec x k) with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith
        · rw [abs_of_neg hneg]; linarith
      linarith
  -- Part 3: Sharp attainment witness = 34
  have hsharp : ∃ (S : Finset Q4) (x y : Q4),
      S.card = 4 ∧ x ∉ S ∧ y ∉ S ∧
      2 * (∑ j : Fin 4, ((∑ v ∈ S, zVec v j) + (1 / 2 : ℝ) * zVec x j + (1 / 2 : ℝ) * zVec y j) ^ 2) -
        8 * (4 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 34 := by
    let v0 : Q4 := ![false, false, false, false]
    let v1 : Q4 := ![false, false, false, true]
    let v2 : Q4 := ![false, false, true, false]
    let v3 : Q4 := ![false, false, true, true]
    let vx : Q4 := ![false, true, false, false]
    let vy : Q4 := ![false, true, false, true]
    refine ⟨{v0, v1, v2, v3}, vx, vy, by decide, by decide, by decide, ?_⟩
    simp only [Fin.sum_univ_four, zVec, v0, v1, v2, v3, vx, vy]
    norm_num
  exact ⟨hle5, hcard5, hadj, hsharp⟩


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping

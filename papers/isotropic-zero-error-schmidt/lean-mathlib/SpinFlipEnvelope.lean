import Mathlib
import TwoSidedResolventWitness
import SpinFlipPauliN
import SpinFlipHypercube
import SpinFlipFaceReduction

/-!
Spin-Flip Rank Clipping (Part 6/7): Lemma 2 (`A₁ - A₃ ≤ 34`) & Ordered Prefix/Parity Bounds.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-- **Theorem 2 (Paper Lemma 2 — Four-qubit trace-five diagonal odd-sector envelope `A₁ - A₃ ≤ 34`)**:
Every four-qubit positive contraction `P ∈ M₁₆(ℂ)` (`Pᴴ = P`, diagonal entries `0 ≤ (P x x).re ≤ 1`,
trace `∑ x, (P x x).re ≤ 5`) locally aligned on the `Z` axes (`(P * pauliSiteN 4 k 1).trace = 0`,
`(P * pauliSiteN 4 k 2).trace = 0` for all `k : Fin 4`) satisfies `A_sec 1 P - A_sec 3 P ≤ 34`. -/
theorem lemma2_trace5_diagonal_envelope (P : M4)
    (hPH : Pᴴ = P)
    (hd0 : ∀ x : Q4, 0 ≤ (P x x).re)
    (hd1 : ∀ x : Q4, (P x x).re ≤ 1)
    (htr5 : ∑ x : Q4, (P x x).re ≤ 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P - A_sec 3 P ≤ 34 := by
  -- 8 computational complement pairs indexed by Fin 8 (x₀ = false)
  let base8 : Fin 8 → Q4 :=
    ![![false, false, false, false],
      ![false, false, false, true],
      ![false, false, true, false],
      ![false, false, true, true],
      ![false, true, false, false],
      ![false, true, false, true],
      ![false, true, true, false],
      ![false, true, true, true]]
  let compl4 : Q4 → Q4 := fun x k => !(x k)
  let idx8 : Q4 → Fin 8 := fun x =>
    ⟨(if x 1 then 4 else 0) + (if x 2 then 2 else 0) + (if x 3 then 1 else 0), by
      cases x 1 <;> cases x 2 <;> cases x 3 <;> decide⟩
  have hidx_base8 : ∀ i : Fin 8, idx8 (base8 i) = i := by
    intro i; fin_cases i <;> decide
  have hbase8_inj : Function.Injective base8 := fun a b h => by
    have := congrArg idx8 h
    rwa [hidx_base8, hidx_base8] at this
  have hcompl4_inj : Function.Injective compl4 := fun x y h => by
    ext k
    have hk := congr_fun h k
    simp only [compl4] at hk
    cases hx : x k <;> cases hy : y k <;> simp_all
  let rep : Fin 8 → Q4 := fun i =>
    if (P (compl4 (base8 i)) (compl4 (base8 i))).re ≤ (P (base8 i) (base8 i)).re
    then base8 i else compl4 (base8 i)
  let d : Fin 8 → ℝ := fun i =>
    |(P (base8 i) (base8 i)).re - (P (compl4 (base8 i)) (compl4 (base8 i))).re|
  have hd_nn : ∀ i, 0 ≤ d i := fun _ => abs_nonneg _
  have hd_le1 : ∀ i, d i ≤ 1 := fun i => by
    unfold d; rw [abs_le]; constructor <;> linarith [hd0 (base8 i), hd1 (base8 i),
      hd0 (compl4 (base8 i)), hd1 (compl4 (base8 i))]
  have hd_sum5 : ∑ i : Fin 8, d i ≤ 5 := by
    have hpt : ∀ i : Fin 8, d i ≤ (P (base8 i) (base8 i)).re + (P (compl4 (base8 i)) (compl4 (base8 i))).re := by
      intro i; unfold d; rw [abs_le]; constructor <;> linarith [hd0 (base8 i), hd0 (compl4 (base8 i))]
    have hpair_sum : ∑ i : Fin 8, ((P (base8 i) (base8 i)).re + (P (compl4 (base8 i)) (compl4 (base8 i))).re) =
        ∑ x : Q4, (P x x).re := by
      -- Partition Q4 by x 0 = false vs x 0 = true
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Q4 => x 0 = false)
        (fun x => (P x x).re)).symm
      rw [hpart, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun i _ => base8 i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i _; fin_cases i <;> decide
        · intro a _ b _ h; exact hbase8_inj h
        · intro x hx
          have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
          have hex : ∃ i : Fin 8, base8 i = x := by
            have : ∀ b1 b2 b3 : Bool, ∃ i : Fin 8, base8 i = ![false, b1, b2, b3] := by
              intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3
              · exact ⟨0, by decide⟩
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
              · exact ⟨3, by decide⟩
              · exact ⟨4, by decide⟩
              · exact ⟨5, by decide⟩
              · exact ⟨6, by decide⟩
              · exact ⟨7, by decide⟩
            obtain ⟨i, hi⟩ := this (x 1) (x 2) (x 3)
            refine ⟨i, ?_⟩
            rw [hi]; ext k; fin_cases k <;> simp [hx0]
          rcases hex with ⟨i, hi⟩
          exact ⟨i, Finset.mem_univ i, hi⟩
      · refine Finset.sum_bij (fun i _ => compl4 (base8 i)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i _; fin_cases i <;> decide
        · intro a _ b _ h; exact hbase8_inj (hcompl4_inj h)
        · intro x hx
          have hx0 : x 0 = true := by
            have := (Finset.mem_filter.mp hx).2
            cases h0 : x 0 <;> simp_all
          have hex : ∃ i : Fin 8, compl4 (base8 i) = x := by
            have : ∀ b1 b2 b3 : Bool, ∃ i : Fin 8, compl4 (base8 i) = ![true, b1, b2, b3] := by
              intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3
              · exact ⟨7, by decide⟩
              · exact ⟨6, by decide⟩
              · exact ⟨5, by decide⟩
              · exact ⟨4, by decide⟩
              · exact ⟨3, by decide⟩
              · exact ⟨2, by decide⟩
              · exact ⟨1, by decide⟩
              · exact ⟨0, by decide⟩
            obtain ⟨i, hi⟩ := this (x 1) (x 2) (x 3)
            refine ⟨i, ?_⟩
            rw [hi]; ext k; fin_cases k <;> simp [hx0]
          rcases hex with ⟨i, hi⟩
          exact ⟨i, Finset.mem_univ i, hi⟩
    calc ∑ i : Fin 8, d i
        ≤ ∑ i : Fin 8, ((P (base8 i) (base8 i)).re + (P (compl4 (base8 i)) (compl4 (base8 i))).re) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ x : Q4, (P x x).re := hpair_sum
      _ ≤ 5 := htr5
  -- Check rep is injective and has no complementary pairs
  have hrep_inj : Function.Injective rep := by
    intro i j h
    have hbase_eq : base8 i = base8 j := by
      simp only [rep] at h
      split_ifs at h
      · exact h
      · exfalso
        have h0 := congr_fun h 0
        have hi0 : base8 i 0 = false := by fin_cases i <;> decide
        have hj0 : compl4 (base8 j) 0 = true := by fin_cases j <;> decide
        rw [hi0, hj0] at h0; exact Bool.false_ne_true h0
      · exfalso
        have h0 := congr_fun h 0
        have hi0 : compl4 (base8 i) 0 = true := by fin_cases i <;> decide
        have hj0 : base8 j 0 = false := by fin_cases j <;> decide
        rw [hi0, hj0] at h0; exact Bool.false_ne_true h0.symm
      · exact hcompl4_inj h
    exact hbase8_inj hbase_eq
  have hrep_nocompl : ∀ i j : Fin 8, rep i ≠ fun k => !(rep j k) := by
    intro i j h
    have hbase_eq : base8 i = base8 j := by
      have hcc : ∀ x : Q4, (fun k => !(compl4 x k)) = x := fun x => by ext k; simp [compl4]
      simp only [rep] at h
      split_ifs at h
      · exfalso
        have h0 := congr_fun h 0
        have hi0 : base8 i 0 = false := by fin_cases i <;> decide
        have hj0 : base8 j 0 = false := by fin_cases j <;> decide
        simp [hi0, hj0] at h0
      · simpa [hcc] using h
      · exact hcompl4_inj h
      · exfalso
        have h0 := congr_fun h 0
        have hi0 : compl4 (base8 i) 0 = true := by fin_cases i <;> decide
        have hj0 : compl4 (base8 j) 0 = true := by fin_cases j <;> decide
        simp [hi0, hj0] at h0
    have hij : i = j := hbase8_inj hbase_eq
    subst hij
    have h0 := congr_fun h 0
    cases rep i 0 <;> simp at h0
  -- Exact signed difference: (P (base8 i) (base8 i)).re - (P (compl4 (base8 i)) ...).re
  -- satisfies ∑ x : Q4, (if x k then -1 else 1) * (P x x).re = ∑ i : Fin 8, d i * zVec (rep i) k
  -- AND for the 4 diagonal weight-3 words w3_k (Z on all sites ≠ k):
  -- Tr(P * W3_k) = ∑ i : Fin 8, d i * ∏_{j ≠ k} zVec (rep i) j!
  let sgnDiff : Fin 8 → ℝ := fun i =>
    (P (base8 i) (base8 i)).re - (P (compl4 (base8 i)) (compl4 (base8 i))).re
  have hd_zvec : ∀ (i : Fin 8) (j : Fin 4),
      d i * zVec (rep i) j = sgnDiff i * zVec (base8 i) j := by
    intro i j
    simp only [d, rep, sgnDiff]
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (by linarith)]
      have hzc : zVec (compl4 (base8 i)) j = - zVec (base8 i) j := by
        cases hb : base8 i j <;> simp [zVec, compl4, hb]
      rw [hzc]; ring
  have hdiag_odd_tr : ∀ (S_sites : Finset (Fin 4)), Odd S_sites.card →
      let w : W4 := fun k => if k ∈ S_sites then 3 else 0
      ((P * pauli4 w).trace).re = ∑ i : Fin 8, sgnDiff i * ∏ k ∈ S_sites, zVec (base8 i) k := by
    intro S_sites hodd w
    have hdiag_w : ∀ x y : Q4, pauli4 w x y =
        if x = y then ((∏ k ∈ S_sites, zVec x k : ℝ) : ℂ) else 0 := by
      intro x y
      unfold pauli4
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, Complex.ofReal_prod]
        rw [← Finset.prod_subset (Finset.subset_univ S_sites)]
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp only [w, hk, ↓reduceIte, zVec]
          cases x k <;> simp [pauli1]
        · intro k _ hk; simp [w, hk, pauli1]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin 4, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨k, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        by_cases hks : k ∈ S_sites
        · simp only [w, hks, ↓reduceIte]
          cases hx : x k <;> cases hy : y k <;> simp_all [pauli1]
        · simp [w, hks, pauli1, hk]
    have htr : ((P * pauli4 w).trace).re =
        ∑ x : Q4, (P x x).re * ∏ k ∈ S_sites, zVec x k := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [hdiag_w x x]
        simp only [↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      · intro y _ hyx; rw [hdiag_w y x]; simp [hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [htr]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Q4 => x 0 = false)
      (fun x => (P x x).re * ∏ k ∈ S_sites, zVec x k)).symm
    rw [hpart]
    have hcompl_prod : ∀ x : Q4, ∏ k ∈ S_sites, zVec (compl4 x) k = - ∏ k ∈ S_sites, zVec x k := by
      intro x
      have h1 : ∀ k ∈ S_sites, zVec (compl4 x) k = (-1 : ℝ) * zVec x k := fun k _ => by
        cases hx : x k <;> simp [zVec, compl4, hx]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Odd.neg_one_pow hodd, neg_one_mul]
    have hsumF : ∑ x ∈ Finset.univ.filter (fun x : Q4 => x 0 = false),
        (P x x).re * ∏ k ∈ S_sites, zVec x k =
        ∑ i : Fin 8, (P (base8 i) (base8 i)).re * ∏ k ∈ S_sites, zVec (base8 i) k := by
      refine (Finset.sum_bij (fun i _ => base8 i) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro i _; fin_cases i <;> decide
      · intro a _ b _ h; exact hbase8_inj h
      · intro x hx
        have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
        have : ∀ b1 b2 b3 : Bool, ∃ i : Fin 8, base8 i = ![false, b1, b2, b3] := by
          intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨6, by decide⟩
          · exact ⟨7, by decide⟩
        obtain ⟨i, hi⟩ := this (x 1) (x 2) (x 3)
        exact ⟨i, Finset.mem_univ i, by rw [hi]; ext k; fin_cases k <;> simp [hx0]⟩
    have hsumT : ∑ x ∈ Finset.univ.filter (fun x : Q4 => ¬ x 0 = false),
        (P x x).re * ∏ k ∈ S_sites, zVec x k =
        ∑ i : Fin 8, -((P (compl4 (base8 i)) (compl4 (base8 i))).re *
          ∏ k ∈ S_sites, zVec (base8 i) k) := by
      refine (Finset.sum_bij (fun i _ => compl4 (base8 i)) ?_ ?_ ?_ ?_).symm
      · intro i _; fin_cases i <;> decide
      · intro a _ b _ h; exact hbase8_inj (hcompl4_inj h)
      · intro x hx
        have hx0 : x 0 = true := by
          have := (Finset.mem_filter.mp hx).2; cases h0 : x 0 <;> simp_all
        have : ∀ b1 b2 b3 : Bool, ∃ i : Fin 8, compl4 (base8 i) = ![true, b1, b2, b3] := by
          intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3
          · exact ⟨7, by decide⟩
          · exact ⟨6, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨i, hi⟩ := this (x 1) (x 2) (x 3)
        exact ⟨i, Finset.mem_univ i, by rw [hi]; ext k; fin_cases k <;> simp [hx0]⟩
      · intro i _; rw [hcompl_prod]; ring
    rw [hsumF, hsumT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp only [sgnDiff]; ring
  -- Exact 8×8 orthogonal identity on base8:
  -- ∑_{k : Fin 4} (∑ i, sgnDiff i * z_k(i))^2 + ∑_{k : Fin 4} (∑ i, sgnDiff i * ∏_{j ≠ k} z_j(i))^2
  -- = 8 * ∑ i, sgnDiff i ^ 2 = 8 * ∑ i, d i ^ 2!
  have horth8 :
      (∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * zVec (base8 i) k) ^ 2) +
      (∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * ∏ j ∈ Finset.univ.erase k, zVec (base8 i) j) ^ 2) =
      8 * ∑ i : Fin 8, d i ^ 2 := by
    have hsq : ∀ i : Fin 8, sgnDiff i ^ 2 = d i ^ 2 := fun i => by simp [d, sgnDiff, sq_abs]
    simp_rw [← hsq]
    have he0 : ∀ f : Fin 4 → ℝ, ∏ j ∈ Finset.univ.erase (0 : Fin 4), f j = f 1 * f 2 * f 3 := by
      intro f; have : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      rw [this]; simp [mul_assoc]
    have he1 : ∀ f : Fin 4 → ℝ, ∏ j ∈ Finset.univ.erase (1 : Fin 4), f j = f 0 * f 2 * f 3 := by
      intro f; have : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      rw [this]; simp [mul_assoc]
    have he2 : ∀ f : Fin 4 → ℝ, ∏ j ∈ Finset.univ.erase (2 : Fin 4), f j = f 0 * f 1 * f 3 := by
      intro f; have : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      rw [this]; simp [mul_assoc]
    have he3 : ∀ f : Fin 4 → ℝ, ∏ j ∈ Finset.univ.erase (3 : Fin 4), f j = f 0 * f 1 * f 2 := by
      intro f; have : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
      rw [this]; simp [mul_assoc]
    have hb0 : base8 0 = ![false, false, false, false] := by decide
    have hb1 : base8 1 = ![false, false, false, true] := by decide
    have hb2 : base8 2 = ![false, false, true, false] := by decide
    have hb3 : base8 3 = ![false, false, true, true] := by decide
    have hb4 : base8 4 = ![false, true, false, false] := by decide
    have hb5 : base8 5 = ![false, true, false, true] := by decide
    have hb6 : base8 6 = ![false, true, true, false] := by decide
    have hb7 : base8 7 = ![false, true, true, true] := by decide
    have hq0 : ∀ (a b c d : Bool), (![a, b, c, d] : Q4) 0 = a := fun _ _ _ _ => rfl
    have hq1 : ∀ (a b c d : Bool), (![a, b, c, d] : Q4) 1 = b := fun _ _ _ _ => rfl
    have hq2 : ∀ (a b c d : Bool), (![a, b, c, d] : Q4) 2 = c := fun _ _ _ _ => rfl
    have hq3 : ∀ (a b c d : Bool), (![a, b, c, d] : Q4) 3 = d := fun _ _ _ _ => rfl
    simp only [Fin.sum_univ_four, Fin.sum_univ_eight, he0, he1, he2, he3,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, zVec, hq0, hq1, hq2, hq3,
      Bool.false_eq_true, ↓reduceIte]
    ring
  -- Connect A_sec 1 P and A_sec 3 P to the two sums!
  have hpauli4_eq : ∀ w : W4, pauli4 w = pauliN 4 w := fun _ => rfl
  have hA1_eq : A_sec 1 P = ∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * zVec (base8 i) k) ^ 2 := by
    have hA1N : A_sec 1 P = A_secN 4 1 P := by
      unfold A_sec A_secN
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpauli4_eq w, Matrix.trace_mul_comm]
    rw [hA1N]
    unfold A_secN
    let WZ1 : Finset W4 := Finset.univ.image (fun k : Fin 4 => Function.update (fun _ => 0) k 3)
    have hsub : WZ1 ⊆ Finset.univ.filter (fun w : W4 => pauliWeightN 4 w = 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      fin_cases k <;> decide
    have hzero_out : ∀ w ∈ Finset.univ.filter (fun w : W4 => pauliWeightN 4 w = 1),
        w ∉ WZ1 → ‖(P * pauliN 4 w).trace‖ ^ 2 = 0 := by
      intro w hw hnot
      have hwt1 : (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).card = 1 :=
        (Finset.mem_filter.mp hw).2
      rcases Finset.card_eq_one.mp hwt1 with ⟨k, hk⟩
      have hw_other : ∀ j : Fin 4, j ≠ k → w j = 0 := by
        intro j hj; by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) := by simp [hne]
        rw [hk, Finset.mem_singleton] at this; exact hj this
      have hwk_ne : w k ≠ 0 := by
        have : k ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) := by rw [hk]; simp
        exact (Finset.mem_filter.mp this).2
      have hw_eq : w = Function.update (fun _ : Fin 4 => (0 : Fin 4)) k (w k) := by
        ext j; by_cases hj : j = k
        · subst hj; simp
        · simp [Function.update_of_ne hj, hw_other j hj]
      have h123 : w k = 1 ∨ w k = 2 ∨ w k = 3 := by have := (w k).isLt; omega
      rcases h123 with h1 | h2 | h3
      · rw [hw_eq, h1]; have := (halign k).1; simp [pauliSiteN] at this; simp [this]
      · rw [hw_eq, h2]; have := (halign k).2; simp [pauliSiteN] at this; simp [this]
      · exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [hw_eq, h3]⟩
    rw [← Finset.sum_subset hsub hzero_out, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have htr_eq := hdiag_odd_tr {k} (by simp)
      have hupd : (fun j : Fin 4 => if j ∈ ({k} : Finset (Fin 4)) then (3 : Fin 4) else 0) =
          Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 := by
        ext j; by_cases h : j = k <;> simp [h]
      rw [hupd] at htr_eq
      have him0 : ((P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace).im = 0 := by
        have hconj : star ((P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace) =
            (P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliN_herm, hPH,
            Matrix.trace_mul_comm]
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hnorm : ‖(P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace‖ ^ 2 =
          ((P * pauliN 4 (Function.update (fun _ => 0) k 3)).trace).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
      rw [hnorm, show pauliN 4 _ = pauli4 _ from rfl, htr_eq]
      simp
    · intro a _ b _ h
      by_contra hne
      have := congr_fun h a
      simp [Function.update_self, Function.update_of_ne hne] at this
  have hA3_ge : ∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * ∏ j ∈ Finset.univ.erase k, zVec (base8 i) j) ^ 2 ≤
      A_sec 3 P := by
    let WZ3 : Finset W4 := Finset.univ.image (fun k : Fin 4 => fun j => if j ∈ Finset.univ.erase k then (3 : Fin 4) else 0)
    have hsum_WZ3 : ∑ w ∈ WZ3, ‖(pauli4 w * P).trace‖ ^ 2 =
        ∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * ∏ j ∈ Finset.univ.erase k, zVec (base8 i) j) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => ?_
        let w : W4 := fun j => if j ∈ Finset.univ.erase k then 3 else 0
        have hodd3 : Odd (Finset.univ.erase k : Finset (Fin 4)).card := by
          have : (Finset.univ.erase k : Finset (Fin 4)).card = 3 := by fin_cases k <;> decide
          rw [this]; exact ⟨1, rfl⟩
        have htr_re := hdiag_odd_tr (Finset.univ.erase k) hodd3
        have him0 : ((P * pauli4 w).trace).im = 0 := by
          have hconj : star ((P * pauli4 w).trace) = (P * pauli4 w).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
              hpauli4_eq w, pauliN_herm, hPH, Matrix.trace_mul_comm]
          have him := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        set z : ℂ := (P * pauli4 w).trace
        have hcomm : (pauli4 w * P).trace = z := Matrix.trace_mul_comm (pauli4 w) P
        have htr_re' : z.re = ∑ i : Fin 8, sgnDiff i * ∏ j ∈ Finset.univ.erase k, zVec (base8 i) j := htr_re
        rw [hcomm, Complex.sq_norm, Complex.normSq_apply, him0, mul_zero, add_zero, ← sq, htr_re']
      · intro a _ b _ h
        by_contra hne
        have := congr_fun h a
        simp [hne] at this
    rw [← hsum_WZ3]
    unfold A_sec
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases k <;> decide
  -- Combine: A1 - A3 ≤ 2*A1 - 8*∑ d_i^2 = Q_diag rep d ≤ 34!
  have hQ_eq : 2 * A_sec 1 P - 8 * ∑ i : Fin 8, d i ^ 2 = Q_diag rep d := by
    have hsum_eq : (∑ k : Fin 4, (∑ i : Fin 8, sgnDiff i * zVec (base8 i) k) ^ 2) =
        ∑ k : Fin 4, (∑ i : Fin 8, d i * zVec (rep i) k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => (hd_zvec i k).symm)
    unfold Q_diag; rw [hA1_eq, hsum_eq]
  have hle34 := analytic_face_reduction_diagonal_quad rep hrep_inj hrep_nocompl d hd_nn hd_le1 hd_sum5
  linarith

/-! ## Section 3: Certified Combined Profile Inequality (`A₁ - β A₃ - γ A₄ ≤ 3308 / 100`) -/

def betaVal : ℝ := 434515 / 388476
def gammaVal : ℝ := 3672157 / 648000

set_option maxHeartbeats 1000000 in
/-- **Theorem 3a (Four-qubit rank-five prefix bounds and parity prefix bound `∑ m_i ≤ 9 + √A₄`)**:
For any four-qubit rank-five orthogonal projector `P` with locally `Z`-aligned, ordered
nonnegative biases `m₀ ≥ m₁ ≥ m₂ ≥ m₃ ≥ 0` (up to site permutation and sign flips):
`m₀ ≤ 5`, `m₀ + m₁ ≤ 8`, `m₀ + m₁ + m₂ ≤ 9`, `m₀ + m₁ + m₂ + m₃ ≤ 12`, and
`m₀ + m₁ + m₂ + m₃ ≤ 9 + Real.sqrt (A_sec 4 P)`. -/
theorem rank5_ordered_prefix_and_parity_bounds (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (m0 m1 m2 m3 : ℝ)
    (hperm : ∃ (π : Equiv.Perm (Fin 4)) (sgn : Fin 4 → ℝ),
      (∀ k, sgn k = 1 ∨ sgn k = -1) ∧
      m0 = sgn 0 * ((P * pauliSiteN 4 (π 0) 3).trace).re ∧
      m1 = sgn 1 * ((P * pauliSiteN 4 (π 1) 3).trace).re ∧
      m2 = sgn 2 * ((P * pauliSiteN 4 (π 2) 3).trace).re ∧
      m3 = sgn 3 * ((P * pauliSiteN 4 (π 3) 3).trace).re) :
    m0 ≤ 5 ∧ m0 + m1 ≤ 8 ∧ m0 + m1 + m2 ≤ 9 ∧ m0 + m1 + m2 + m3 ≤ 12 ∧
    m0 + m1 + m2 + m3 ≤ 9 + Real.sqrt (A_sec 4 P) := by
  -- Diagonal entries p x = (P x x).re satisfy 0 ≤ p x ≤ 1 and ∑ p x = 5
  have hp0 : ∀ x : Q4, 0 ≤ (P x x).re := by
    intro x
    have h1 : P x x = ∑ y : Q4, star (P y x) * P y x := by
      have hsq := congr_fun (congr_fun hP2 x) x
      rw [Matrix.mul_apply] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy : P x y = star (P y x) := by
        have h := congr_fun (congr_fun hPH x) y
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hxy]
    rw [h1, Complex.re_sum]
    refine Finset.sum_nonneg fun y _ => ?_
    have : star (P y x) * P y x = ((‖P y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [this, Complex.ofReal_re]; exact sq_nonneg _
  have hp1 : ∀ x : Q4, (P x x).re ≤ 1 := by
    intro x
    have h1PH : (1 - P)ᴴ = 1 - P := by simp [hPH]
    have h1P2 : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    have h1 : (1 - P) x x = ∑ y : Q4, star ((1 - P) y x) * (1 - P) y x := by
      have hsq := congr_fun (congr_fun h1P2 x) x
      rw [Matrix.mul_apply] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy : (1 - P) x y = star ((1 - P) y x) := by
        have h := congr_fun (congr_fun h1PH x) y
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hxy]
    have hnn : 0 ≤ ((1 - P) x x).re := by
      rw [h1, Complex.re_sum]
      refine Finset.sum_nonneg fun y _ => ?_
      have : star ((1 - P) y x) * (1 - P) y x = ((‖(1 - P) y x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [this, Complex.ofReal_re]; exact sq_nonneg _
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hpsum : ∑ x : Q4, (P x x).re = 5 := by
    have h := congrArg Complex.re hPtr
    simpa [Matrix.trace, Matrix.diag_apply] using h
  -- Express m0, m1, m2, m3 via signed diagonal sums over Q4
  rcases hperm with ⟨π, sgn, hsgn, hm0, hm1, hm2, hm3⟩
  let bitOf : ℝ → Bool := fun c => if c = 1 then false else true
  have hbit : ∀ k, (if bitOf (sgn k) then (-1 : ℝ) else 1) = sgn k := fun k => by
    rcases hsgn k with h | h
    · simp [bitOf, h]
    · simp [bitOf, h]; norm_num
  let e : Q4 ≃ Q4 :=
    { toFun := fun x k => xor (x (π k)) (bitOf (sgn k))
      invFun := fun y k => xor (y (π.symm k)) (bitOf (sgn (π.symm k)))
      left_inv := fun x => by
        ext k; simp only [Equiv.apply_symm_apply]
        cases x k <;> cases bitOf (sgn (π.symm k)) <;> simp
      right_inv := fun y => by
        ext k; simp only [Equiv.symm_apply_apply]
        cases y k <;> cases bitOf (sgn k) <;> simp }
  let p : Q4 → ℝ := fun y => (P (e.symm y) (e.symm y)).re
  have hp0' : ∀ y, 0 ≤ p y := fun y => hp0 _
  have hp1' : ∀ y, p y ≤ 1 := fun y => hp1 _
  have hpsum' : ∑ y : Q4, p y = 5 := by
    rw [← Equiv.sum_comp e.symm (fun x => (P x x).re)] at hpsum
    exact hpsum
  have htrace_site : ∀ k : Fin 4,
      sgn k * ((P * pauliSiteN 4 (π k) 3).trace).re = ∑ y : Q4, p y * zVec y k := by
    intro k
    have hdiag : ((P * pauliSiteN 4 (π k) 3).trace).re =
        ∑ x : Q4, (P x x).re * zVec x (π k) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · have hpk : pauliSiteN 4 (π k) 3 x x = ((zVec x (π k) : ℝ) : ℂ) := by
          unfold pauliSiteN pauliN
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π k)), Function.update_self]
          have hrest : ∏ j ∈ Finset.univ.erase (π k),
              pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) (π k) 3 j) (x j) (x j) = 1 :=
            Finset.prod_eq_one fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp [pauli1]
          rw [hrest, mul_one]; cases hx : x (π k) <;> simp [pauli1, zVec, hx]
        rw [hpk]; simp
      · intro y _ hyx
        have h0 : pauliSiteN 4 (π k) 3 y x = 0 := by
          have hex : ∃ j : Fin 4, y j ≠ x j := by
            by_contra hall; push Not at hall; exact hyx (funext hall)
          rcases hex with ⟨j, hj⟩
          unfold pauliSiteN pauliN
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          by_cases hjk : j = π k
          · rw [hjk, Function.update_self]; rw [hjk] at hj
            cases hy : y (π k) <;> cases hx : x (π k) <;> simp_all [pauli1]
          · rw [Function.update_of_ne hjk]; simp [pauli1, hj]
        rw [h0, mul_zero, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hdiag, Finset.mul_sum, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hz : sgn k * zVec (e.symm y) (π k) = zVec y k := by
      rw [← hbit k]
      simp only [e, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, zVec]
      cases y k <;> cases bitOf (sgn k) <;> simp
    simp only [p]; rw [← hz]; ring
  rw [htrace_site 0] at hm0
  rw [htrace_site 1] at hm1
  rw [htrace_site 2] at hm2
  rw [htrace_site 3] at hm3
  -- Prefix bounds by pointwise linear inequalities on zVec y:
  -- (1) m0 = ∑ p y * z0 ≤ ∑ p y = 5
  have hb1 : m0 ≤ 5 := by
    rw [hm0, ← hpsum']
    refine Finset.sum_le_sum fun y _ => ?_
    have : zVec y 0 ≤ 1 := by cases h0 : y 0 <;> simp [zVec, h0]
    nlinarith [hp0' y]
  -- (2) m0 + m1 = ∑ p y * (z0 + z1) ≤ 8:
  --     Only 4 vertices have z0 + z1 = 2; the rest have z0 + z1 ≤ 0!
  --     So ∑ p y * (z0 + z1) ≤ ∑_{z0+z1=2} 2 * p y ≤ ∑_{z0+z1=2} 2 = 8!
  have hb2 : m0 + m1 ≤ 8 := by
    rw [hm0, hm1, ← Finset.sum_add_distrib]
    have hpt : ∀ y : Q4, p y * zVec y 0 + p y * zVec y 1 ≤
        if y 0 = false ∧ y 1 = false then 2 else 0 := by
      intro y
      cases h0 : y 0 <;> cases h1 : y 1 <;> simp [zVec, h0, h1] <;> nlinarith [hp0' y, hp1' y]
    calc ∑ y : Q4, (p y * zVec y 0 + p y * zVec y 1)
        ≤ ∑ y : Q4, (if y 0 = false ∧ y 1 = false then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = 8 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.univ.filter (fun y : Q4 => y 0 = false ∧ y 1 = false)).card = 4 := by decide
          rw [hc]; norm_num
  -- (3) m0 + m1 + m2 = ∑ p y * (z0 + z1 + z2) ≤ 9:
  --     z0+z1+z2 = 3 on 2 vertices, = 1 on 6 vertices, ≤ -1 on 8 vertices!
  --     Using Lagrange multiplier 1: ∑ p y * (z0+z1+z2 - 1) ≤ ∑_{z=3} 2 * p y ≤ 4, so ∑ p y*(z0+z1+z2) ≤ 5 + 4 = 9!
  have hb3 : m0 + m1 + m2 ≤ 9 := by
    have hpt : ∀ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 - 1) ≤
        if y 0 = false ∧ y 1 = false ∧ y 2 = false then (2 : ℝ) else 0 := by
      intro y
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp [zVec, h0, h1, h2] <;>
        nlinarith [hp0' y, hp1' y]
    have hsum_le : ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 - 1) ≤ 4 := by
      calc ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 - 1)
          ≤ ∑ y : Q4, (if y 0 = false ∧ y 1 = false ∧ y 2 = false then (2 : ℝ) else 0) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = 4 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.univ.filter (fun y : Q4 => y 0 = false ∧ y 1 = false ∧ y 2 = false)).card = 2 := by
              decide
            rw [hc]; norm_num
    have hexp : ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 - 1) =
        (m0 + m1 + m2) - 5 := by
      rw [hm0, hm1, hm2, ← hpsum']
      simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  -- (4) m0 + m1 + m2 + m3 ≤ 12:
  --     z0+z1+z2+z3 = 4 on 1 vertex, = 2 on 4 vertices, ≤ 0 on 11 vertices!
  --     With multiplier 2: ∑ p y * (z0+z1+z2+z3 - 2) ≤ ∑_{z=4} 2 * p y ≤ 2, so ∑ ≤ 2*5 + 2 = 12!
  have hb4 : m0 + m1 + m2 + m3 ≤ 12 := by
    have hpt : ∀ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3 - 2) ≤
        if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then (2 : ℝ) else 0 := by
      intro y
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
        simp [zVec, h0, h1, h2, h3] <;> nlinarith [hp0' y, hp1' y]
    have hsum_le : ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3 - 2) ≤ 2 := by
      calc ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3 - 2)
          ≤ ∑ y : Q4, (if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then (2 : ℝ) else 0) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.univ.filter (fun y : Q4 =>
                y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false)).card = 1 := by decide
            rw [hc]; norm_num
    have hexp : ∑ y : Q4, p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3 - 2) =
        (m0 + m1 + m2 + m3) - 10 := by
      have h2 : ∑ y : Q4, p y * 2 = 10 := by
        rw [← Finset.sum_mul, hpsum']; norm_num
      rw [hm0, hm1, hm2, hm3]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h2]
    linarith
  -- (5) Parity prefix bound: m0 + m1 + m2 + m3 ≤ 9 + √(A_sec 4 P)
  have hb5 : m0 + m1 + m2 + m3 ≤ 9 + Real.sqrt (A_sec 4 P) := by
    let Z4 : W4 := fun _ => 3
    have hZ4_wt : pauliWeight Z4 = 4 := by decide
    have ht_le_q : |((P * pauli4 Z4).trace).re| ≤ Real.sqrt (A_sec 4 P) := by
      have hle_sq : ((P * pauli4 Z4).trace).re ^ 2 ≤ A_sec 4 P := by
        have hre_le : ((P * pauli4 Z4).trace).re ^ 2 ≤ ‖(pauli4 Z4 * P).trace‖ ^ 2 := by
          rw [Matrix.trace_mul_comm P (pauli4 Z4), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
          exact le_add_of_nonneg_right (sq_nonneg _)
        have hle_A : ‖(pauli4 Z4 * P).trace‖ ^ 2 ≤ A_sec 4 P := by
          unfold A_sec
          refine Finset.single_le_sum (f := fun w : W4 => ‖(pauli4 w * P).trace‖ ^ 2)
            (fun _ _ => sq_nonneg _) ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ4_wt⟩
        exact le_trans hre_le hle_A
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle_sq
    -- Express Tr(P Z4) = ±(E - O) where E = even-parity mass of p, O = odd-parity mass of p
    let par4 : Q4 → Bool := fun y => xor (xor (y 0) (y 1)) (xor (y 2) (y 3))
    let E_mass : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false), p y
    let O_mass : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = true), p y
    have hEO_sum : E_mass + O_mass = 5 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Q4 => par4 y = false) p
      have hT : Finset.univ.filter (fun y : Q4 => ¬ par4 y = false) =
          Finset.univ.filter (fun y : Q4 => par4 y = true) := by
        ext y; simp
      rw [hT, hpsum'] at hpart; exact hpart
    have hZ4_diff : |E_mass - O_mass| = |((P * pauli4 Z4).trace).re| := by
      have hdiagZ4 : ((P * pauli4 Z4).trace).re =
          ∑ x : Q4, (P x x).re * (zVec x 0 * zVec x 1 * zVec x 2 * zVec x 3) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · have hxx : pauli4 Z4 x x = ((zVec x 0 * zVec x 1 * zVec x 2 * zVec x 3 : ℝ) : ℂ) := by
            simp only [pauli4, Z4, Fin.prod_univ_four, zVec]
            cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp [pauli1]
          rw [hxx]; simp
        · intro y _ hyx
          have h0 : pauli4 Z4 y x = 0 := by
            have hex : ∃ j : Fin 4, y j ≠ x j := by
              by_contra hall; push Not at hall; exact hyx (funext hall)
            rcases hex with ⟨j, hj⟩
            unfold pauli4
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp only [Z4]; cases hy : y j <;> cases hx : x j <;> simp_all [pauli1]
          rw [h0, mul_zero, Complex.zero_re]
        · intro h; exact absurd (Finset.mem_univ x) h
      -- Under e.symm, ∏_k zVec (e.symm y) k = (∏_k sgn k) * (if par4 y then -1 else 1)!
      let sProd : ℝ := sgn 0 * sgn 1 * sgn 2 * sgn 3
      have hsProd_abs : |sProd| = 1 := by
        have habs : ∀ k, |sgn k| = 1 := fun k => by rcases hsgn k with h | h <;> simp [h]
        simp only [sProd, abs_mul, habs]; norm_num
      have hre_eq : ((P * pauli4 Z4).trace).re = sProd * (E_mass - O_mass) := by
        rw [hdiagZ4, ← Equiv.sum_comp e.symm]
        have hprod_y : ∀ y : Q4,
            zVec (e.symm y) 0 * zVec (e.symm y) 1 * zVec (e.symm y) 2 * zVec (e.symm y) 3 =
            sProd * (if par4 y = false then (1 : ℝ) else -1) := by
          intro y
          have hperm_prod : zVec (e.symm y) 0 * zVec (e.symm y) 1 * zVec (e.symm y) 2 * zVec (e.symm y) 3 =
              ∏ k : Fin 4, zVec (e.symm y) (π k) := by
            rw [Equiv.prod_comp π (fun j => zVec (e.symm y) j), Fin.prod_univ_four]
          rw [hperm_prod]
          have hfactor : ∀ k : Fin 4, zVec (e.symm y) (π k) = sgn k * zVec y k := by
            intro k; rw [← hbit k]
            simp only [e, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, zVec]
            cases y k <;> cases bitOf (sgn k) <;> simp
          simp_rw [hfactor, Finset.prod_mul_distrib, Fin.prod_univ_four]
          have hzy : zVec y 0 * zVec y 1 * zVec y 2 * zVec y 3 =
              if par4 y = false then (1 : ℝ) else -1 := by
            have haux : ∀ b0 b1 b2 b3 : Bool,
                (if b0 = true then (-1 : ℝ) else 1) * (if b1 = true then -1 else 1) *
                (if b2 = true then -1 else 1) * (if b3 = true then -1 else 1) =
                if xor (xor b0 b1) (xor b2 b3) = false then 1 else -1 := by
              intro b0 b1 b2 b3
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> norm_num
            exact haux (y 0) (y 1) (y 2) (y 3)
          rw [hzy]
        simp_rw [hprod_y]
        have hsplit : ∑ y : Q4, p y * (sProd * (if par4 y = false then (1 : ℝ) else -1)) =
            sProd * ((∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false), p y) -
                     (∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = true), p y)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Q4 => par4 y = false)
            (fun y => p y * (sProd * (if par4 y = false then (1 : ℝ) else -1)))).symm
          have hT : Finset.univ.filter (fun y : Q4 => ¬ par4 y = false) =
              Finset.univ.filter (fun y : Q4 => par4 y = true) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases par4 y <;> decide
          rw [hpart, hT, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun y hy => by
              rw [(Finset.mem_filter.mp hy).2]; simp only [ite_true]; ring
          · refine Finset.sum_congr rfl fun y hy => by
              rw [(Finset.mem_filter.mp hy).2]; simp only [Bool.true_eq_false, ite_false]; ring
        exact hsplit
      rw [hre_eq, abs_mul, hsProd_abs, one_mul]
    -- On even-parity vertices: z0+z1+z2+z3 ∈ {4, 0, -4} (only 0000 has 4!), so ∑_{even} p y * z ≤ 4!
    -- On odd-parity vertices: z0+z1+z2+z3 ∈ {2, -2}, so ∑_{odd} p y * z ≤ 2 * O_mass!
    -- Wait: E_mass + O_mass = 5 and |E_mass - O_mass| = t ≤ q!
    -- Hence O_mass = (5 - (E_mass - O_mass))/2 ≤ (5 + t)/2!
    -- And ∑_{even} p y * z ≤ 4 * min(1, E_mass) ≤ 4!
    -- Therefore m0 + m1 + m2 + m3 ≤ 4 + 2 * O_mass ≤ 4 + (5 + t) = 9 + t ≤ 9 + √A4!!
    have hsum_even : ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false),
        p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3) ≤ 4 := by
      have hpt : ∀ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false),
          p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3) ≤
          if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then (4 : ℝ) else 0 := by
        intro y hy
        have hpe := (Finset.mem_filter.mp hy).2
        have hp0y := hp0' y
        have hp1y := hp1' y
        simp only [par4, zVec] at hpe ⊢
        cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
          simp only [h0, h1, h2, h3, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
            Bool.true_eq_false, ite_true, ite_false, and_self, and_false, false_and] at hpe ⊢ <;>
          first | exact absurd hpe (by decide) | linarith only [hp0y, hp1y]
      calc ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false),
            p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3)
          ≤ ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false),
              (if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then (4 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ y : Q4, (if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then (4 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by split_ifs <;> norm_num)
        _ = 4 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.univ.filter (fun y : Q4 =>
                y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false)).card = 1 := by decide
            rw [hc]; norm_num
    have hsum_odd : ∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = true),
        p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3) ≤ 2 * O_mass := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hpo := (Finset.mem_filter.mp hy).2
      have hp0y := hp0' y
      simp only [par4, zVec] at hpo ⊢
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
        simp only [h0, h1, h2, h3, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
          ite_true, ite_false] at hpo ⊢ <;>
        first | exact absurd hpo (by decide) | linarith only [hp0y]
    have htot_m : m0 + m1 + m2 + m3 =
        (∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = false),
          p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3)) +
        (∑ y ∈ Finset.univ.filter (fun y : Q4 => par4 y = true),
          p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Q4 => par4 y = false)
        (fun y => p y * (zVec y 0 + zVec y 1 + zVec y 2 + zVec y 3))).symm
      have hT : Finset.univ.filter (fun y : Q4 => ¬ par4 y = false) =
          Finset.univ.filter (fun y : Q4 => par4 y = true) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases par4 y <;> decide
      rw [hT] at hpart
      rw [← hpart, hm0, hm1, hm2, hm3]
      simp only [mul_add, Finset.sum_add_distrib]
    have hO_le : 2 * O_mass ≤ 5 + |E_mass - O_mass| := by
      linarith only [hEO_sum, neg_le_abs (E_mass - O_mass)]
    linarith only [htot_m, hsum_even, hsum_odd, hO_le, hZ4_diff, ht_le_q]
  exact ⟨hb1, hb2, hb3, hb4, hb5⟩


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping

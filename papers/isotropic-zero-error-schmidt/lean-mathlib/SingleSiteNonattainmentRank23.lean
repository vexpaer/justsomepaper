import Mathlib
import SingleSiteNonattainmentCore

/-!
Module 2 (`SingleSiteNonattainmentRank23`):
Unconditional Lean 4 + Mathlib formalization of Section 3 of
`papers/isotropic-zero-error-schmidt/rank-five-single-site-nonattainment/paper.tex`:
- Rank-3 skew-symmetric Kramers bound `Tr(S · spinFlip3 S) ≤ 2 z²` and
  `o_S = A₁(S) + d_S ≥ 12 - 8 z²` (`sec3_rank3_spinFlip_trace_le`).
- Exact complementary rank-1 cube-corner obstruction (`sec3_cube_corner_complement_lower_bound`):
  for any unit vector `v` supported on `{000, 001, 010}` and `R₀ = S₀ - |v⟩⟨v|`,
  `‖(R₀)₃ - a (S₀)₃‖² ≥ (a - 2 l₀)² + 4 l₀ (l₁ + l₂) = a² + 4 (1 - a) l₀ ≥ a²`.
- Unconditional matrix-level contradiction for the `(2, 3)` single-site rank split
  (`sec3_rank_two_three_contradiction`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleSiteNonattainment

/-! ## Section 3: Cube-Corner Projector and Rank-3 Spin-Flip Bound -/

def q1_3 : Q3 := Function.update q0_3 2 true
def q2_3 : Q3 := Function.update q0_3 1 true

def isCorner3 (x : Q3) : Prop := x = q0_3 ∨ x = q1_3 ∨ x = q2_3

instance : DecidablePred isCorner3 := fun x =>
  inferInstanceAs (Decidable (x = q0_3 ∨ x = q1_3 ∨ x = q2_3))

/-- Three-vertex cube-corner projector `S₀` supported on `{000, 001, 010}`. -/
def S0_corner : M3 := Matrix.of fun x y => if x = y ∧ isCorner3 x then 1 else 0

private lemma q_distinct : q0_3 ≠ q1_3 ∧ q0_3 ≠ q2_3 ∧ q1_3 ≠ q2_3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := congr_fun h 2; simp [q0_3, q1_3] at this
  · intro h; have := congr_fun h 1; simp [q0_3, q2_3] at this
  · intro h; have := congr_fun h 2; simp [q1_3, q2_3, q0_3] at this

private lemma S0_props :
    S0_cornerᴴ = S0_corner ∧ S0_corner * S0_corner = S0_corner ∧ S0_corner.trace = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, S0_corner, Matrix.of_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hyx : x ≠ y := Ne.symm hxy; simp [hxy, hyx]
  · ext x y
    simp only [S0_corner, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; by_cases hx : isCorner3 x <;> simp [hx]
      · simp [hxy]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  · simp only [Matrix.trace, Matrix.diag_apply, S0_corner, Matrix.of_apply, true_and]
    have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by
      ext x; simp [isCorner3]
    rw [← Finset.sum_filter, hfilt]
    have ⟨h01, h02, h12⟩ := q_distinct
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    norm_num

private lemma rank_proj_orthonormal_basis (P : M3) (r : ℕ)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPr : P.trace = (r : ℂ)) :
    ∃ (v : Fin r → Q3 → ℂ),
      (∀ i j, ∑ x : Q3, star (v i x) * v j x = if i = j then 1 else 0) ∧
      (∀ i, P.mulVec (v i) = v i) ∧
      P = ∑ i : Fin r, outer3 (v i) := by
  have hHerm : P.IsHermitian := hPH
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hev01 : ∀ i : Q3, ev i = 0 ∨ ev i = 1 := by
    intro i
    have hmul : P.mulVec (b i) = (ev i : ℂ) • (b i : Q3 → ℂ) := hHerm.mulVec_eigenvectorBasis i
    have h2 : P.mulVec (P.mulVec (b i)) = ((ev i : ℂ) * (ev i : ℂ)) • (b i : Q3 → ℂ) := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul]
    have h1 : P.mulVec (P.mulVec (b i)) = (ev i : ℂ) • (b i : Q3 → ℂ) := by
      rw [Matrix.mulVec_mulVec, hP2, hmul]
    have hsub : ((ev i : ℂ) * (ev i : ℂ) - (ev i : ℂ)) • (b i : Q3 → ℂ) = 0 := by
      rw [sub_smul, ← h2, ← h1, sub_self]
    have hne : (b i : Q3 → ℂ) ≠ 0 := by
      intro h0
      have h1' : ‖b i‖ = 1 := b.orthonormal.1 i
      have h0' : b i = 0 := by ext x; exact congr_fun h0 x
      rw [h0', norm_zero] at h1'; norm_num at h1'
    have hsc : (ev i : ℂ) * (ev i : ℂ) - (ev i : ℂ) = 0 := by
      by_contra hsc
      exact hne ((smul_eq_zero.mp hsub).resolve_left hsc)
    have hre : ev i * ev i - ev i = 0 := by
      have := congr_arg Complex.re hsc
      simpa using this
    have hfac : ev i * (ev i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have htr_ev : ∑ i : Q3, ev i = (r : ℝ) := by
    have h := hHerm.trace_eq_sum_eigenvalues
    rw [hPr] at h
    have hre := congr_arg Complex.re h
    simpa using hre.symm
  let idxSet : Finset Q3 := Finset.univ.filter (fun i : Q3 => ev i = 1)
  have hcard : idxSet.card = r := by
    have hsum : ∑ i : Q3, ev i = (idxSet.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Q3 => ev i = 1)]
      have h1 : ∑ i ∈ idxSet, ev i = (idxSet.card : ℝ) := by
        calc ∑ i ∈ idxSet, ev i = ∑ _i ∈ idxSet, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (idxSet.card : ℝ) := by simp
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Q3 => ¬ev i = 1), ev i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        exact (hev01 i).resolve_right (Finset.mem_filter.mp hi).2
      linarith
    exact_mod_cast hsum.symm.trans htr_ev
  let equiv : Fin r ≃ {i : Q3 // i ∈ idxSet} :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let v : Fin r → Q3 → ℂ := fun j x => (b (equiv j).1) x
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j
    have hin : inner ℂ (b (equiv i).1) (b (equiv j).1) =
        ∑ x : Q3, star (v i x) * v j x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, v, mul_comm]
    have hij : (equiv i).1 = (equiv j).1 ↔ i = j := by
      constructor
      · intro h; exact equiv.injective (Subtype.ext h)
      · rintro rfl; rfl
    have horth' := orthonormal_iff_ite.mp b.orthonormal (equiv i).1 (equiv j).1
    rw [hin] at horth'
    simpa [hij] using horth'
  · intro i
    have hi : hHerm.eigenvalues (equiv i).1 = 1 := (Finset.mem_filter.mp (equiv i).2).2
    have hmul := hHerm.mulVec_eigenvectorBasis (equiv i).1
    rw [hi] at hmul
    simpa [v] using hmul
  · have hsp := hHerm.spectral_theorem
    ext x y
    conv_lhs => rw [hsp]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sum_apply, outer3, Matrix.of_apply]
    have hU : ∀ a c : Q3, (hHerm.eigenvectorUnitary : M3) a c = (b c) a := fun a c => rfl
    simp_rw [hU]
    trans (∑ i : Q3, (ev i : ℂ) * ((b i) x * star ((b i) y)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [ev]; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← Finset.sum_subset (Finset.subset_univ idxSet)]
    · symm
      refine Finset.sum_bij (fun j _ => (equiv j).1) ?_ ?_ ?_ ?_
      · intro j _; exact (equiv j).2
      · intro j₁ _ j₂ _ h; exact equiv.injective (Subtype.ext h)
      · intro i hi; exact ⟨equiv.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        have hj : ev (equiv j).1 = 1 := (Finset.mem_filter.mp (equiv j).2).2
        simp [hj, v]
    · intro i _ hi
      have h0 : ev i = 0 := (hev01 i).resolve_right (by simpa [idxSet] using hi)
      simp [h0]

set_option maxHeartbeats 2000000 in
/-- **Section 3 rank-3 Kramers spin-flip bound**:
For any rank-3 orthogonal projector `S` on three qubits with principal-cosine bound
`‖spinFlip3(S) S v‖₂ ≤ z ‖v‖₂`, we have `Tr(S · spinFlip3 S) ≤ 2 z²` and hence
`A₁(S) + d_S ≥ 12 - 8 z²`. -/
theorem sec3_rank3_spinFlip_trace_le (S : M3) (z : ℝ)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hS3 : S.trace = 3)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v) :
    (S * spinFlip3 S).trace.re ≤ 2 * z ^ 2 ∧ 12 - 8 * z ^ 2 ≤ A_sec3 1 S + A_sec3 3 S := by
  rcases rank_proj_orthonormal_basis S 3 hSH hS2 (by simpa using hS3) with ⟨v, hv_orth, hv_eig, hS_eq⟩
  let B : Fin 3 → Fin 3 → ℂ := fun j k => ∑ x : Q3, ∑ y : Q3, v j x * Y3 x y * v k y
  have hB_skew : ∀ j k : Fin 3, B k j = -B j k := fun j k => by
    dsimp only [B]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsk := congr_fun (congr_fun Y3_skew x) y
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    rw [hsk]; ring
  have hB_diag : ∀ j : Fin 3, B j j = 0 := fun j => by
    have h := hB_skew j j
    have h2 : (2 : ℂ) * B j j = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hY3_imag : ∀ x y : Q3, star (Y3 x y) = -Y3 x y := fun x y => by
    have h1 := congr_fun (congr_fun Y3_herm y) x
    have h2 := congr_fun (congr_fun Y3_skew x) y
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.neg_apply] at h1 h2
    rw [h1, h2]
  have htr_B : (S * spinFlip3 S).trace.re =
      2 * (‖B 0 1‖ ^ 2 + ‖B 0 2‖ ^ 2 + ‖B 1 2‖ ^ 2) := by
    have hC : (S * spinFlip3 S).trace = ∑ j : Fin 3, ∑ k : Fin 3, ((‖B j k‖ ^ 2 : ℝ) : ℂ) := by
      unfold spinFlip3
      conv_lhs => rw [hS_eq]
      rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have h1 : (outer3 (v j) * Y3 * (outer3 (v k))ᵀ * Y3).trace =
          (∑ x : Q3, ∑ y : Q3, star (v j x) * Y3 x y * star (v k y)) *
          (∑ p : Q3, ∑ q : Q3, v k p * Y3 p q * v j q) := by
        calc (outer3 (v j) * Y3 * (outer3 (v k))ᵀ * Y3).trace
            = ∑ q : Q3, ∑ p : Q3, ∑ y : Q3, ∑ x : Q3,
                (star (v j x) * Y3 x y * star (v k y)) * (v k p * Y3 p q * v j q) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outer3, Matrix.of_apply,
                Matrix.transpose_apply]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ q : Q3, ∑ p : Q3,
                (∑ y : Q3, ∑ x : Q3, star (v j x) * Y3 x y * star (v k y)) * (v k p * Y3 p q * v j q) := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
          _ = (∑ y : Q3, ∑ x : Q3, star (v j x) * Y3 x y * star (v k y)) *
              (∑ q : Q3, ∑ p : Q3, v k p * Y3 p q * v j q) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ x : Q3, ∑ y : Q3, star (v j x) * Y3 x y * star (v k y)) *
              (∑ p : Q3, ∑ q : Q3, v k p * Y3 p q * v j q) := by
              rw [Finset.sum_comm (f := fun y x => star (v j x) * Y3 x y * star (v k y)),
                Finset.sum_comm (f := fun q p => v k p * Y3 p q * v j q)]
      have hleft : ∑ x : Q3, ∑ y : Q3, star (v j x) * Y3 x y * star (v k y) = -star (B j k) := by
        dsimp only [B]
        rw [star_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul, star_mul, hY3_imag]; ring
      rw [h1, hleft, show (∑ p : Q3, ∑ q : Q3, v k p * Y3 p q * v j q) = B k j from rfl,
        hB_skew j k, neg_mul_neg, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hre := congr_arg Complex.re hC
    rw [Complex.re_sum] at hre
    have hsum : ∑ j : Fin 3, ∑ k : Fin 3, ‖B j k‖ ^ 2 =
        2 * (‖B 0 1‖ ^ 2 + ‖B 0 2‖ ^ 2 + ‖B 1 2‖ ^ 2) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [hB_diag 0, hB_diag 1, hB_diag 2, hB_skew 0 1, hB_skew 0 2, hB_skew 1 2]
      simp only [norm_zero, norm_neg]; ring
    have hre' : (S * spinFlip3 S).trace.re = ∑ j : Fin 3, ∑ k : Fin 3, ‖B j k‖ ^ 2 := by
      rw [hre]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.re_sum]; simp only [Complex.ofReal_re]
    linarith
  have hvec_eval : ∀ c : Fin 3 → ℂ,
      let u : Q3 → ℂ := fun x => ∑ j : Fin 3, c j * v j x
      vecNormSq ((spinFlip3 S).mulVec (S.mulVec u)) =
        ∑ k : Fin 3, ‖∑ j : Fin 3, c j * B j k‖ ^ 2 ∧
      vecNormSq u = ∑ j : Fin 3, ‖c j‖ ^ 2 := by
    intro c u
    have hSu : S.mulVec u = u := by
      have h1 : u = ∑ j : Fin 3, c j • v j := by ext x; simp [u]
      rw [h1, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hv_eig j]
    have hu_norm : vecNormSq u = ∑ j : Fin 3, ‖c j‖ ^ 2 := by
      have hC : (vecNormSq u : ℂ) = ∑ j : Fin 3, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        have h1 : ∑ x : Q3, ((‖u x‖ ^ 2 : ℝ) : ℂ) = ∑ x : Q3, star (u x) * u x :=
          Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1]
        have h1' : ∑ x : Q3, star (u x) * u x =
            ∑ j : Fin 3, ∑ k : Fin 3, (star (c j) * c k) * ∑ x : Q3, star (v j x) * v k x := by
          calc ∑ x : Q3, star (u x) * u x
              = ∑ x : Q3, ∑ j : Fin 3, ∑ k : Fin 3, star (c j) * c k * (star (v j x) * v k x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [u]
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [star_mul]; ring
            _ = ∑ j : Fin 3, ∑ x : Q3, ∑ k : Fin 3, star (c j) * c k * (star (v j x) * v k x) :=
                Finset.sum_comm
            _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ x : Q3, star (c j) * c k * (star (v j x) * v k x) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j : Fin 3, ∑ k : Fin 3, (star (c j) * c k) * ∑ x : Q3, star (v j x) * v k x :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [h1']
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hv_orth]
        rw [Finset.sum_eq_single j]
        · simp [Complex.conj_mul', Complex.ofReal_pow]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hre := congr_arg Complex.re hC
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      exact hre
    refine ⟨?_, hu_norm⟩
    rw [hSu]
    let w : Fin 3 → Q3 → ℂ := fun k x => ∑ y : Q3, Y3 x y * star (v k y)
    have hw_orth : ∀ k₁ k₂ : Fin 3, ∑ x : Q3, star (w k₁ x) * w k₂ x = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      have h1 : ∑ x : Q3, star (w k₁ x) * w k₂ x =
          ∑ y₁ : Q3, ∑ y₂ : Q3, (v k₁ y₁ * star (v k₂ y₂)) * (∑ x : Q3, Y3 y₁ x * Y3 x y₂) := by
        calc ∑ x : Q3, star (w k₁ x) * w k₂ x
            = ∑ x : Q3, ∑ y₁ : Q3, ∑ y₂ : Q3, v k₁ y₁ * star (v k₂ y₂) * (Y3 y₁ x * Y3 x y₂) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [w]
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              have hY := congr_fun (congr_fun Y3_herm y₁) x
              rw [Matrix.conjTranspose_apply] at hY
              rw [star_mul, star_star, hY]; ring
          _ = ∑ y₁ : Q3, ∑ x : Q3, ∑ y₂ : Q3, v k₁ y₁ * star (v k₂ y₂) * (Y3 y₁ x * Y3 x y₂) :=
              Finset.sum_comm
          _ = ∑ y₁ : Q3, ∑ y₂ : Q3, ∑ x : Q3, v k₁ y₁ * star (v k₂ y₂) * (Y3 y₁ x * Y3 x y₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y₁ : Q3, ∑ y₂ : Q3, (v k₁ y₁ * star (v k₂ y₂)) * (∑ x : Q3, Y3 y₁ x * Y3 x y₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have hY2 : ∀ y₁ y₂ : Q3, ∑ x : Q3, Y3 y₁ x * Y3 x y₂ = if y₁ = y₂ then 1 else 0 := fun y₁ y₂ => by
        have h := congr_fun (congr_fun Y3_mul_self y₁) y₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [hY2]
      have h2 : ∑ y₁ : Q3, ∑ y₂ : Q3, v k₁ y₁ * star (v k₂ y₂) * (if y₁ = y₂ then 1 else 0) =
          ∑ y₁ : Q3, star (v k₂ y₁) * v k₁ y₁ := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single y₁]
        · simp [mul_comm]
        · intro y₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ y₁) h
      rw [h2, hv_orth k₂ k₁]
      by_cases h : k₁ = k₂ <;> simp [h, eq_comm]
    let d : Fin 3 → ℂ := fun k => -∑ j : Fin 3, c j * B j k
    have hSFu : (spinFlip3 S).mulVec u = fun x => ∑ k : Fin 3, d k * w k x := by
      funext x
      unfold spinFlip3
      conv_lhs => rw [hS_eq]
      rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ((Y3 * (outer3 (v k))ᵀ * Y3).mulVec u) x =
          (∑ z : Q3, ∑ p : Q3, v k p * Y3 p z * u z) * w k x := by
        calc ((Y3 * (outer3 (v k))ᵀ * Y3).mulVec u) x
            = ∑ z : Q3, ∑ p : Q3, ∑ q : Q3,
                (v k p * Y3 p z * u z) * (Y3 x q * star (v k q)) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, outer3, Matrix.of_apply,
                Matrix.transpose_apply]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ z : Q3, ∑ p : Q3, (v k p * Y3 p z * u z) * w k x := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => ?_
              dsimp only [w]
              exact (Finset.mul_sum _ _ _).symm
          _ = (∑ z : Q3, ∑ p : Q3, v k p * Y3 p z * u z) * w k x := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      rw [hterm]
      refine congrArg (· * w k x) ?_
      dsimp only [d, u, B]
      rw [← Finset.sum_neg_distrib]
      have h1 : ∑ z : Q3, ∑ p : Q3, v k p * Y3 p z * ∑ j : Fin 3, c j * v j z =
          ∑ j : Fin 3, -(c j * ∑ z : Q3, ∑ p : Q3, v j z * Y3 z p * v k p) := by
        calc ∑ z : Q3, ∑ p : Q3, v k p * Y3 p z * ∑ j : Fin 3, c j * v j z
            = ∑ z : Q3, ∑ p : Q3, ∑ j : Fin 3, -(c j * (v j z * Y3 z p * v k p)) := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              have hsk := congr_fun (congr_fun Y3_skew z) p
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
              rw [hsk]; ring
          _ = ∑ z : Q3, ∑ j : Fin 3, ∑ p : Q3, -(c j * (v j z * Y3 z p * v k p)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin 3, ∑ z : Q3, ∑ p : Q3, -(c j * (v j z * Y3 z p * v k p)) :=
              Finset.sum_comm
          _ = ∑ j : Fin 3, -(c j * ∑ z : Q3, ∑ p : Q3, v j z * Y3 z p * v k p) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact h1
    rw [hSFu]
    have hC : (vecNormSq (fun x => ∑ k : Fin 3, d k * w k x) : ℂ) =
        ∑ k : Fin 3, ((‖d k‖ ^ 2 : ℝ) : ℂ) := by
      unfold vecNormSq; rw [Complex.ofReal_sum]
      have h1 : ∑ x : Q3, ((‖∑ k : Fin 3, d k * w k x‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : Q3, star (∑ k : Fin 3, d k * w k x) * ∑ k : Fin 3, d k * w k x :=
        Finset.sum_congr rfl fun x _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1]
      have h1' : ∑ x : Q3, star (∑ k : Fin 3, d k * w k x) * ∑ k : Fin 3, d k * w k x =
          ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, (star (d k₁) * d k₂) * ∑ x : Q3, star (w k₁ x) * w k₂ x := by
        calc ∑ x : Q3, star (∑ k : Fin 3, d k * w k x) * ∑ k : Fin 3, d k * w k x
            = ∑ x : Q3, ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, star (d k₁) * d k₂ * (star (w k₁ x) * w k₂ x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              rw [star_mul]; ring
          _ = ∑ k₁ : Fin 3, ∑ x : Q3, ∑ k₂ : Fin 3, star (d k₁) * d k₂ * (star (w k₁ x) * w k₂ x) :=
              Finset.sum_comm
          _ = ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ x : Q3, star (d k₁) * d k₂ * (star (w k₁ x) * w k₂ x) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, (star (d k₁) * d k₂) * ∑ x : Q3, star (w k₁ x) * w k₂ x :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [h1']
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      simp_rw [hw_orth]
      rw [Finset.sum_eq_single k₁]
      · simp [Complex.conj_mul', Complex.ofReal_pow]
      · intro k₂ _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    have hre := congr_arg Complex.re hC
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    have hnorm_d : ∀ k : Fin 3, ‖d k‖ ^ 2 = ‖∑ j : Fin 3, c j * B j k‖ ^ 2 := fun k => by
      dsimp only [d]; rw [norm_neg]
    simpa only [hnorm_d] using hre
  -- Apply `hop` to the 3 explicit orthogonal test vectors c1, c2, c3:
  let a := B 0 1
  let b := B 0 2
  let cv := B 1 2
  let r2 : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖cv‖ ^ 2
  have hlag : ∀ c : Fin 3 → ℂ,
      (∑ k : Fin 3, ‖∑ j : Fin 3, c j * B j k‖ ^ 2) +
        ‖c 0 * star cv - c 1 * star b + c 2 * star a‖ ^ 2 =
      r2 * (∑ j : Fin 3, ‖c j‖ ^ 2) := by
    intro c
    have hC : (((∑ k : Fin 3, ‖∑ j : Fin 3, c j * B j k‖ ^ 2) +
        ‖c 0 * star cv - c 1 * star b + c 2 * star a‖ ^ 2 : ℝ) : ℂ) =
        ((r2 * (∑ j : Fin 3, ‖c j‖ ^ 2) : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul, r2]
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hsq]
      rw [hB_diag 0, hB_diag 1, hB_diag 2, hB_skew 0 1, hB_skew 0 2, hB_skew 1 2]
      change star (c 0 * 0 + c 1 * -a + c 2 * -b) * (c 0 * 0 + c 1 * -a + c 2 * -b) +
        star (c 0 * a + c 1 * 0 + c 2 * -cv) * (c 0 * a + c 1 * 0 + c 2 * -cv) +
        star (c 0 * b + c 1 * cv + c 2 * 0) * (c 0 * b + c 1 * cv + c 2 * 0) +
        star (c 0 * star cv - c 1 * star b + c 2 * star a) *
          (c 0 * star cv - c 1 * star b + c 2 * star a) =
        (star a * a + star b * b + star cv * cv) *
          (star (c 0) * c 0 + star (c 1) * c 1 + star (c 2) * c 2)
      simp only [mul_zero, zero_add, add_zero, star_add, star_sub, star_mul, star_neg, star_star]
      ring
    exact_mod_cast hC
  have htest : ∀ c : Fin 3 → ℂ, c 0 * star cv - c 1 * star b + c 2 * star a = 0 →
      r2 * (∑ j : Fin 3, ‖c j‖ ^ 2) ≤ z ^ 2 * (∑ j : Fin 3, ‖c j‖ ^ 2) := by
    intro c hc0
    have ⟨he1, he2⟩ := hvec_eval c
    have h1 := hop (fun x => ∑ j : Fin 3, c j * v j x)
    rw [he1, he2] at h1
    have hl := hlag c
    rw [hc0, norm_zero, zero_pow (by norm_num), add_zero] at hl
    linarith
  have ht1 := htest ![star b, star cv, 0] (by simp; ring)
  have ht2 := htest ![star a, 0, -star cv] (by simp; ring)
  have ht3 := htest ![0, star a, star b] (by simp; ring)
  simp [Fin.sum_univ_three] at ht1 ht2 ht3
  have hr2_le : r2 ≤ z ^ 2 := by
    have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
    have hsum : 2 * r2 * r2 ≤ 2 * z ^ 2 * r2 := by
      calc 2 * r2 * r2
          = r2 * (‖b‖ ^ 2 + ‖cv‖ ^ 2) + r2 * (‖a‖ ^ 2 + ‖cv‖ ^ 2) + r2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
            dsimp only [r2]; ring
        _ ≤ z ^ 2 * (‖b‖ ^ 2 + ‖cv‖ ^ 2) + z ^ 2 * (‖a‖ ^ 2 + ‖cv‖ ^ 2) + z ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
            linarith
        _ = 2 * z ^ 2 * r2 := by dsimp only [r2]; ring
    rcases eq_or_lt_of_le hr2_nn with h0 | hpos
    · rw [← h0]; exact sq_nonneg z
    · nlinarith
  have htr_le : (S * spinFlip3 S).trace.re ≤ 2 * z ^ 2 := by
    dsimp only [r2, a, b, cv] at hr2_le; linarith
  have hodd := odd_energy_eq_proj S hSH hS2
  rw [hS3] at hodd
  simp only [Complex.re_ofNat] at hodd
  exact ⟨htr_le, by linarith⟩

/-! ## Section 3: Exact Cube-Corner Complementary Rank-One Obstruction -/

/-- **Section 3 exact cube-corner complement lower bound**:
For any unit vector `v` supported on `{000, 001, 010}` and `R₀ = S₀ - |v⟩⟨v|`, let
`l₀ = |v(000)|²`, `l₁ = |v(001)|²`, `l₂ = |v(010)|²`. Then for any `a ∈ ℝ`,
`‖(R₀)₃ - a (S₀)₃‖² ≥ (a - 2 l₀)² + 4 l₀ (l₁ + l₂) = a² + 4 (1 - a) l₀`,
which is `≥ a²` whenever `a ≤ 1`. -/
theorem sec3_cube_corner_complement_lower_bound (v : Q3 → ℂ) (a : ℝ)
    (hsupp : ∀ x : Q3, ¬isCorner3 x → v x = 0)
    (hv1 : vecNormSq v = 1) :
    let R0 : M3 := S0_corner - outer3 v
    let l0 := ‖v q0_3‖ ^ 2
    let l1 := ‖v q1_3‖ ^ 2
    let l2 := ‖v q2_3‖ ^ 2
    l0 + l1 + l2 = 1 ∧
    (a - 2 * l0) ^ 2 + 4 * l0 * (l1 + l2) ≤ L3_distSq R0 S0_corner a ∧
    (a - 2 * l0) ^ 2 + 4 * l0 * (l1 + l2) = a ^ 2 + 4 * (1 - a) * l0 ∧
    (a ≤ 1 → a ^ 2 ≤ L3_distSq R0 S0_corner a) := by
  intro R0 l0 l1 l2
  have ⟨h01, h02, h12⟩ := q_distinct
  have hl_sum : l0 + l1 + l2 = 1 := by
    have h1 : vecNormSq v = l0 + l1 + l2 := by
      unfold vecNormSq
      have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
        dsimp only [l0, l1, l2]; ring
      · intro x _ hx
        have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
        simp [hsupp x hnot]
    linarith
  have htr_outer : ∀ u : W3Pure,
      (pauli3 (pureToW3 u) * outer3 v).trace =
        ∑ x ∈ ({q0_3, q1_3, q2_3} : Finset Q3), ∑ y ∈ ({q0_3, q1_3, q2_3} : Finset Q3),
          pauli3 (pureToW3 u) x y * v y * star (v x) := fun u => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outer3, Matrix.of_apply]
    have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun y _ => by ring
      · intro y _ hy
        have hnot : ¬isCorner3 y := by simpa [isCorner3] using hy
        simp [hsupp y hnot]
    · intro x _ hx
      have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
      simp [hsupp x hnot]
  have htr_S0 : ∀ u : W3Pure,
      (pauli3 (pureToW3 u) * S0_corner).trace =
        pauli3 (pureToW3 u) q0_3 q0_3 + pauli3 (pureToW3 u) q1_3 q1_3 +
          pauli3 (pureToW3 u) q2_3 q2_3 := fun u => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, S0_corner, Matrix.of_apply]
    have h1 : ∀ x : Q3, ∑ y : Q3, pauli3 (pureToW3 u) x y * (if y = x ∧ isCorner3 y then 1 else 0) =
        if isCorner3 x then pauli3 (pureToW3 u) x x else 0 := fun x => by
      rw [Finset.sum_eq_single x]
      · by_cases hx : isCorner3 x <;> simp [hx]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [h1, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by ext x; simp [isCorner3]
    rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    ring
  -- Define the 5 distinct weight-3 words: ZZZ, ZZX, ZZY, ZXZ, ZYZ.
  let uZZZ : W3Pure := ![2, 2, 2]
  let uZZX : W3Pure := ![2, 2, 0]
  let uZZY : W3Pure := ![2, 2, 1]
  let uZXZ : W3Pure := ![2, 0, 2]
  let uZYZ : W3Pure := ![2, 1, 2]
  -- Evaluate L3_vec at each of the 5 words:
  have hsum3 : ∀ f : Q3 → ℂ, ∑ x ∈ ({q0_3, q1_3, q2_3} : Finset Q3), f x =
      f q0_3 + f q1_3 + f q2_3 := fun f => by
    have hn1 : q0_3 ∉ ({q1_3, q2_3} : Finset Q3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have hn2 : q1_3 ∉ ({q2_3} : Finset Q3) := by
      simp only [Finset.mem_singleton]; exact h12
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, ← add_assoc]
  have hp_ZZZ : ∀ x y : Q3, x ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      y ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      pauli3 (pureToW3 uZZZ) x y =
        if x = y then (if x = q0_3 then 1 else -1) else 0 := by
    intro x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      · simp only [h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte]
        simp [pauli3, pureToW3, uZZZ, q0_3, q1_3, q2_3, Fin.prod_univ_three, pauli1]
  have hp_ZZX : ∀ x y : Q3, x ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      y ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      pauli3 (pureToW3 uZZX) x y =
        if (x = q0_3 ∧ y = q1_3) ∨ (x = q1_3 ∧ y = q0_3) then 1 else 0 := by
    intro x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      · simp only [h01, h01.symm, h02.symm, h12.symm, and_true,
          and_false, or_self, true_or, or_true, ↓reduceIte]
        simp [pauli3, pureToW3, uZZX, q0_3, q1_3, q2_3, Fin.prod_univ_three, pauli1]
  have hp_ZZY : ∀ x y : Q3, x ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      y ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      pauli3 (pureToW3 uZZY) x y =
        if x = q0_3 ∧ y = q1_3 then -Complex.I else if x = q1_3 ∧ y = q0_3 then Complex.I else 0 := by
    intro x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      · simp only [h01, h01.symm, h02.symm, h12.symm, and_true,
          and_false, ↓reduceIte]
        simp [pauli3, pureToW3, uZZY, q0_3, q1_3, q2_3, Fin.prod_univ_three, pauli1]
  have hp_ZXZ : ∀ x y : Q3, x ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      y ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      pauli3 (pureToW3 uZXZ) x y =
        if (x = q0_3 ∧ y = q2_3) ∨ (x = q2_3 ∧ y = q0_3) then 1 else 0 := by
    intro x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      · simp only [h02, h12, h01.symm, h02.symm, and_true,
          and_false, or_self, true_or, or_true, ↓reduceIte]
        simp [pauli3, pureToW3, uZXZ, q0_3, q1_3, q2_3, Fin.prod_univ_three, pauli1]
  have hp_ZYZ : ∀ x y : Q3, x ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      y ∈ ({q0_3, q1_3, q2_3} : Finset Q3) →
      pauli3 (pureToW3 uZYZ) x y =
        if x = q0_3 ∧ y = q2_3 then -Complex.I else if x = q2_3 ∧ y = q0_3 then Complex.I else 0 := by
    intro x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      · simp only [h02, h12, h01.symm, h02.symm, and_true,
          and_false, ↓reduceIte]
        simp [pauli3, pureToW3, uZYZ, q0_3, q1_3, q2_3, Fin.prod_univ_three, pauli1]
  have hZZZ : L3_vec R0 uZZZ - a * L3_vec S0_corner uZZZ = a - 2 * l0 := by
    unfold L3_vec R0
    rw [Matrix.mul_sub, Matrix.trace_sub, htr_S0, htr_outer]
    rw [hp_ZZZ q0_3 q0_3 (by simp) (by simp), hp_ZZZ q1_3 q1_3 (by simp) (by simp),
      hp_ZZZ q2_3 q2_3 (by simp) (by simp)]
    simp only [↓reduceIte, h01.symm, h02.symm]
    simp_rw [hsum3]
    rw [hp_ZZZ q0_3 q0_3 (by simp) (by simp), hp_ZZZ q0_3 q1_3 (by simp) (by simp),
      hp_ZZZ q0_3 q2_3 (by simp) (by simp), hp_ZZZ q1_3 q0_3 (by simp) (by simp),
      hp_ZZZ q1_3 q1_3 (by simp) (by simp), hp_ZZZ q1_3 q2_3 (by simp) (by simp),
      hp_ZZZ q2_3 q0_3 (by simp) (by simp), hp_ZZZ q2_3 q1_3 (by simp) (by simp),
      hp_ZZZ q2_3 q2_3 (by simp) (by simp)]
    simp only [↓reduceIte, h01, h02, h12, h01.symm, h02.symm, h12.symm, zero_mul, add_zero,
      zero_add, one_mul, neg_mul]
    have hre_sq : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.one_re, hre_sq]
    dsimp only [l0, l1, l2] at hl_sum ⊢
    linarith
  have hZZX_Y : (L3_vec R0 uZZX - a * L3_vec S0_corner uZZX) ^ 2 +
      (L3_vec R0 uZZY - a * L3_vec S0_corner uZZY) ^ 2 = 4 * l0 * l1 := by
    have hX : L3_vec R0 uZZX - a * L3_vec S0_corner uZZX = -2 * (star (v q0_3) * v q1_3).re := by
      unfold L3_vec R0
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_S0, htr_outer]
      rw [hp_ZZX q0_3 q0_3 (by simp) (by simp), hp_ZZX q1_3 q1_3 (by simp) (by simp),
        hp_ZZX q2_3 q2_3 (by simp) (by simp)]
      simp only [h01, h01.symm, h02.symm, h12.symm, and_false, false_and, or_self, ↓reduceIte]
      simp_rw [hsum3]
      rw [hp_ZZX q0_3 q0_3 (by simp) (by simp), hp_ZZX q0_3 q1_3 (by simp) (by simp),
        hp_ZZX q0_3 q2_3 (by simp) (by simp), hp_ZZX q1_3 q0_3 (by simp) (by simp),
        hp_ZZX q1_3 q1_3 (by simp) (by simp), hp_ZZX q1_3 q2_3 (by simp) (by simp),
        hp_ZZX q2_3 q0_3 (by simp) (by simp), hp_ZZX q2_3 q1_3 (by simp) (by simp),
        hp_ZZX q2_3 q2_3 (by simp) (by simp)]
      simp only [h01, h01.symm, h02.symm, h12.symm, and_true, and_false,
        or_self, true_or, or_true, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
      have hconj : (v q0_3 * star (v q1_3)).re = (star (v q0_3) * v q1_3).re := by
        rw [← Complex.conj_re (star (v q0_3) * v q1_3)]
        simp [mul_comm]
      simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, mul_zero, sub_zero,
        mul_comm (v q1_3) (star (v q0_3)), hconj]
      ring
    have hY : L3_vec R0 uZZY - a * L3_vec S0_corner uZZY = -2 * (star (v q0_3) * v q1_3).im := by
      unfold L3_vec R0
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_S0, htr_outer]
      rw [hp_ZZY q0_3 q0_3 (by simp) (by simp), hp_ZZY q1_3 q1_3 (by simp) (by simp),
        hp_ZZY q2_3 q2_3 (by simp) (by simp)]
      simp only [h01, h01.symm, h02.symm, h12.symm, and_false, false_and, ↓reduceIte]
      simp_rw [hsum3]
      rw [hp_ZZY q0_3 q0_3 (by simp) (by simp), hp_ZZY q0_3 q1_3 (by simp) (by simp),
        hp_ZZY q0_3 q2_3 (by simp) (by simp), hp_ZZY q1_3 q0_3 (by simp) (by simp),
        hp_ZZY q1_3 q1_3 (by simp) (by simp), hp_ZZY q1_3 q2_3 (by simp) (by simp),
        hp_ZZY q2_3 q0_3 (by simp) (by simp), hp_ZZY q2_3 q1_3 (by simp) (by simp),
        hp_ZZY q2_3 q2_3 (by simp) (by simp)]
      simp only [h01, h01.symm, h02.symm, h12.symm, and_true, and_false,
        ↓reduceIte, zero_mul, add_zero, zero_add]
      have him : (Complex.I * v q0_3 * star (v q1_3)).re = (star (v q0_3) * v q1_3).im := by
        have h1 : Complex.I * v q0_3 * star (v q1_3) = Complex.I * star (star (v q0_3) * v q1_3) := by
          simp only [star_mul, star_star]; ring
        rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_im]
        ring
      have him2 : (-Complex.I * v q1_3 * star (v q0_3)).re = (star (v q0_3) * v q1_3).im := by
        have h1 : -Complex.I * v q1_3 * star (v q0_3) = -(Complex.I * (star (v q0_3) * v q1_3)) := by
          ring
        rw [h1, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
      simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, mul_zero, sub_zero, him, him2]
      ring
    rw [hX, hY]
    have hnorm : (star (v q0_3) * v q1_3).re ^ 2 + (star (v q0_3) * v q1_3).im ^ 2 = l0 * l1 := by
      have h1 : ‖star (v q0_3) * v q1_3‖ ^ 2 = l0 * l1 := by
        rw [norm_mul, norm_star, mul_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      linarith
    linarith
  have hZXZ_Y : (L3_vec R0 uZXZ - a * L3_vec S0_corner uZXZ) ^ 2 +
      (L3_vec R0 uZYZ - a * L3_vec S0_corner uZYZ) ^ 2 = 4 * l0 * l2 := by
    have hX : L3_vec R0 uZXZ - a * L3_vec S0_corner uZXZ = -2 * (star (v q0_3) * v q2_3).re := by
      unfold L3_vec R0
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_S0, htr_outer]
      rw [hp_ZXZ q0_3 q0_3 (by simp) (by simp), hp_ZXZ q1_3 q1_3 (by simp) (by simp),
        hp_ZXZ q2_3 q2_3 (by simp) (by simp)]
      simp only [h02, h12, h01.symm, h02.symm, and_false, false_and, or_self, ↓reduceIte]
      simp_rw [hsum3]
      rw [hp_ZXZ q0_3 q0_3 (by simp) (by simp), hp_ZXZ q0_3 q1_3 (by simp) (by simp),
        hp_ZXZ q0_3 q2_3 (by simp) (by simp), hp_ZXZ q1_3 q0_3 (by simp) (by simp),
        hp_ZXZ q1_3 q1_3 (by simp) (by simp), hp_ZXZ q1_3 q2_3 (by simp) (by simp),
        hp_ZXZ q2_3 q0_3 (by simp) (by simp), hp_ZXZ q2_3 q1_3 (by simp) (by simp),
        hp_ZXZ q2_3 q2_3 (by simp) (by simp)]
      simp only [h02, h12, h01.symm, h02.symm, and_true, and_false,
        or_self, true_or, or_true, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
      have hconj : (v q0_3 * star (v q2_3)).re = (star (v q0_3) * v q2_3).re := by
        rw [← Complex.conj_re (star (v q0_3) * v q2_3)]
        simp [mul_comm]
      simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, mul_zero, sub_zero,
        mul_comm (v q2_3) (star (v q0_3)), hconj]
      ring
    have hY : L3_vec R0 uZYZ - a * L3_vec S0_corner uZYZ = -2 * (star (v q0_3) * v q2_3).im := by
      unfold L3_vec R0
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_S0, htr_outer]
      rw [hp_ZYZ q0_3 q0_3 (by simp) (by simp), hp_ZYZ q1_3 q1_3 (by simp) (by simp),
        hp_ZYZ q2_3 q2_3 (by simp) (by simp)]
      simp only [h02, h12, h01.symm, h02.symm, and_false, false_and, ↓reduceIte]
      simp_rw [hsum3]
      rw [hp_ZYZ q0_3 q0_3 (by simp) (by simp), hp_ZYZ q0_3 q1_3 (by simp) (by simp),
        hp_ZYZ q0_3 q2_3 (by simp) (by simp), hp_ZYZ q1_3 q0_3 (by simp) (by simp),
        hp_ZYZ q1_3 q1_3 (by simp) (by simp), hp_ZYZ q1_3 q2_3 (by simp) (by simp),
        hp_ZYZ q2_3 q0_3 (by simp) (by simp), hp_ZYZ q2_3 q1_3 (by simp) (by simp),
        hp_ZYZ q2_3 q2_3 (by simp) (by simp)]
      simp only [h02, h12, h01.symm, h02.symm, and_true, and_false,
        ↓reduceIte, zero_mul, add_zero, zero_add]
      have him : (Complex.I * v q0_3 * star (v q2_3)).re = (star (v q0_3) * v q2_3).im := by
        have h1 : Complex.I * v q0_3 * star (v q2_3) = Complex.I * star (star (v q0_3) * v q2_3) := by
          simp only [star_mul, star_star]; ring
        rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_im]
        ring
      have him2 : (-Complex.I * v q2_3 * star (v q0_3)).re = (star (v q0_3) * v q2_3).im := by
        have h1 : -Complex.I * v q2_3 * star (v q0_3) = -(Complex.I * (star (v q0_3) * v q2_3)) := by
          ring
        rw [h1, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
      simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, mul_zero, sub_zero, him, him2]
      ring
    rw [hX, hY]
    have hnorm : (star (v q0_3) * v q2_3).re ^ 2 + (star (v q0_3) * v q2_3).im ^ 2 = l0 * l2 := by
      have h1 : ‖star (v q0_3) * v q2_3‖ ^ 2 = l0 * l2 := by
        rw [norm_mul, norm_star, mul_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      linarith
    linarith
  have hsub5 : (a - 2 * l0) ^ 2 + 4 * l0 * (l1 + l2) ≤ L3_distSq R0 S0_corner a := by
    let S5 : Finset W3Pure := {uZZZ, uZZX, uZZY, uZXZ, uZYZ}
    have hle : ∑ u ∈ S5, (L3_vec R0 u - a * L3_vec S0_corner u) ^ 2 ≤ L3_distSq R0 S0_corner a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S5) fun _ _ _ => sq_nonneg _
    have h5eq : ∑ u ∈ S5, (L3_vec R0 u - a * L3_vec S0_corner u) ^ 2 =
        (a - 2 * l0) ^ 2 + 4 * l0 * (l1 + l2) := by
      have hd1 : uZZZ ∉ ({uZZX, uZZY, uZXZ, uZYZ} : Finset W3Pure) := by decide
      have hd2 : uZZX ∉ ({uZZY, uZXZ, uZYZ} : Finset W3Pure) := by decide
      have hd3 : uZZY ∉ ({uZXZ, uZYZ} : Finset W3Pure) := by decide
      have hd4 : uZXZ ∉ ({uZYZ} : Finset W3Pure) := by decide
      dsimp only [S5]
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_insert hd4, Finset.sum_singleton, hZZZ]
      linarith [hZZX_Y, hZXZ_Y]
    linarith
  have halg : (a - 2 * l0) ^ 2 + 4 * l0 * (l1 + l2) = a ^ 2 + 4 * (1 - a) * l0 := by
    have h12' : l1 + l2 = 1 - l0 := by linarith
    rw [h12']; ring
  refine ⟨hl_sum, hsub5, halg, ?_⟩
  intro ha1
  have hl0_nn : 0 ≤ l0 := sq_nonneg _
  nlinarith

/-! ## Section 3: Unconditional Contradiction for the (2, 3) Rank Split -/

set_option maxHeartbeats 2000000 in
set_option linter.constructorNameAsVariable false in
/-- **Section 3 unconditional `(2, 3)` nonattainment theorem**:
For any rank-2 orthogonal projector `R` and rank-3 orthogonal projector `S` on three qubits
(in the aligned sorted 1-qubit basis of `S` with `m₀ ≥ m₁ ≥ m₂ ≥ 0`) with spin-flip operator norm
at most `z ≥ 0`, the Eq. (2) slack bound and Eq. (3) cross-term lower bound at `ε = 17/5000`
are jointly inconsistent (`False`). -/
theorem sec3_rank_two_three_contradiction (R S : M3) (z : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hR_tr : R.trace = 2)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hS_tr : S.trace = 3)
    (hS_align : ∀ k : Fin 3,
      (pauli3 (oneBodyWord k 1) * S).trace = 0 ∧
      (pauli3 (oneBodyWord k 2) * S).trace = 0)
    (hS_ord :
      let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * S).trace).re
      0 ≤ m 2 ∧ m 2 ≤ m 1 ∧ m 1 ≤ m 0)
    (hz : 0 ≤ z)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v)
    (hEq2 : C2_ssn * z ^ 2 + K_rw * (A_sec3 3 S - 1 + 2 * z ^ 2) +
        (p_rw + c_rw) * L3_distSq R S a_ssn ≤ eps_ssn)
    (hCross : 16 * (b_rw + 1) - 12 * b_rw - eps_ssn ≤
        8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
          12 * b_rw)
    (hdS_lb : 1 - 2 * z ^ 2 ≤ A_sec3 3 S) :
    False := by
  have ⟨_, hodd_ge⟩ := sec3_rank3_spinFlip_trace_le S z hSH hS2 hS_tr hop
  let m : Fin 3 → ℝ := fun k => ((pauli3 (oneBodyWord k 3) * S).trace).re
  have ⟨hm2_nn, hm21, hm10⟩ := hS_ord
  have hA1S : A_sec3 1 S = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    have hfilt : Finset.univ.filter (fun w : W3 => pauliWeight3 w = 1) =
        Finset.univ.biUnion (fun k : Fin 3 =>
          ({oneBodyWord k 1, oneBodyWord k 2, oneBodyWord k 3} : Finset W3)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwt
        unfold pauliWeight3 at hwt
        rcases Finset.card_eq_one.mp hwt with ⟨k, hk⟩
        have hwk : w k ≠ 0 := by
          have hm : k ∈ Finset.univ.filter (fun j : Fin 3 => w j ≠ 0) := by rw [hk]; simp
          exact (Finset.mem_filter.mp hm).2
        have hother : ∀ j : Fin 3, j ≠ k → w j = 0 := by
          intro j hj; by_contra hne
          have hm : j ∈ Finset.univ.filter (fun i : Fin 3 => w i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hk, Finset.mem_singleton] at hm; exact hj hm
        refine ⟨k, ?_⟩
        have hfun : w = oneBodyWord k (w k) := by
          funext j; by_cases hjk : j = k
          · subst hjk; simp [oneBodyWord]
          · simp [oneBodyWord, hjk, hother j hjk]
        have hcases : w k = 1 ∨ w k = 2 ∨ w k = 3 := by
          generalize hx : w k = x at hwk ⊢
          fin_cases x
          · exact absurd rfl hwk
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases hcases with h | h | h
        · left; exact hfun.trans (by rw [h])
        · right; left; exact hfun.trans (by rw [h])
        · right; right; exact hfun.trans (by rw [h])
      · have hwt1 : ∀ (k : Fin 3) (a : Fin 4), a ≠ 0 → pauliWeight3 (oneBodyWord k a) = 1 := by
          intro k a ha
          unfold pauliWeight3 oneBodyWord
          have hf : Finset.univ.filter (fun j : Fin 3 => Function.update (fun _ : Fin 3 => (0 : Fin 4)) k a j ≠ 0) = {k} := by
            ext j; by_cases hjk : j = k <;> simp [hjk, ha]
          rw [hf]; simp
        rintro ⟨k, rfl | rfl | rfl⟩
        · exact hwt1 k 1 (by decide)
        · exact hwt1 k 2 (by decide)
        · exact hwt1 k 3 (by decide)
    unfold A_sec3
    rw [hfilt, Finset.sum_biUnion]
    · have hterm : ∀ k : Fin 3, ∑ w ∈ ({oneBodyWord k 1, oneBodyWord k 2, oneBodyWord k 3} : Finset W3),
          ‖(pauli3 w * S).trace‖ ^ 2 = m k ^ 2 := fun k => by
        have h12 : oneBodyWord k 1 ≠ oneBodyWord k 2 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h13 : oneBodyWord k 1 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        have h23 : oneBodyWord k 2 ≠ oneBodyWord k 3 := fun h => by
          have := congr_fun h k; simp [oneBodyWord] at this
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        have ⟨hX, hY⟩ := hS_align k
        rw [hX, hY, pauli3_norm_sq_eq_re_sq _ S hSH]
        simp [m]
      simp_rw [hterm, Fin.sum_univ_three]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        · have hk := congr_fun h k₁; simp [oneBodyWord, hne] at hk
  -- Scalar bounds from Eq. (2):
  have hL3_nn : 0 ≤ L3_distSq R S a_ssn := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC2_pos : 0 < C2_ssn := (sec1_slack_identities.1).2.2.2.2.2.2.2.1
  have hK_pos : 0 < K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
  have hpc_pos : 0 < p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
  have hz2_ub : z ^ 2 ≤ eps_ssn / C2_ssn := by
    rw [le_div_iff₀ hC2_pos]; nlinarith
  have hdS_ub : A_sec3 3 S - 1 + 2 * z ^ 2 ≤ eps_ssn / K_rw := by
    rw [le_div_iff₀ hK_pos]; nlinarith [sq_nonneg z]
  have hdist_ub : L3_distSq R S a_ssn ≤ eps_ssn / (p_rw + c_rw) := by
    rw [le_div_iff₀ hpc_pos]; nlinarith [sq_nonneg z]
  set e1 : ℝ := 6 * (eps_ssn / C2_ssn) + eps_ssn / K_rw
  have he1_bound : 11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) ≤ e1 := by
    linarith
  have he1_sq : e1 ≤ (8064 / 10 ^ 5 : ℝ) ^ 2 := by
    dsimp only [e1]; unfold eps_ssn C2_ssn K_rw p_rw b_rw c_rw; norm_num
  -- Spectral gap and rearrangement deficit for H = ∑ m_i Z_i:
  have hSdiag_01 : ∀ x : Q3, 0 ≤ (S x x).re ∧ (S x x).re ≤ 1 := fun x => by
    have h := congr_fun (congr_fun hS2 x) x
    rw [Matrix.mul_apply] at h
    have hre : (S x x).re = ∑ y : Q3, ‖S x y‖ ^ 2 := by
      have hC : S x x = (∑ y : Q3, ‖S x y‖ ^ 2 : ℝ) := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hhy := congr_fun (congr_fun hSH y) x
        rw [Matrix.conjTranspose_apply] at hhy
        rw [← hhy, mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hC, Complex.ofReal_re]
    have him : (S x x).im = 0 := by
      have hstar : star (S x x) = S x x := by
        have h' := congr_fun (congr_fun hSH x) x
        simpa [Matrix.conjTranspose_apply] using h'
      exact Complex.conj_eq_iff_im.mp hstar
    have hxx : (S x x).re ^ 2 ≤ (S x x).re := by
      have h1 : (S x x).re ^ 2 = ‖S x x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
      rw [h1, hre]
      exact Finset.single_le_sum (f := fun y => ‖S x y‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    constructor <;> nlinarith
  have hSdiag_sum : ∑ x : Q3, (S x x).re = 3 := by
    have h := congr_arg Complex.re hS_tr
    simpa [Matrix.trace, Matrix.diag_apply] using h
  have hm_diag : ∀ k : Fin 3, m k = ∑ x : Q3, (if x k then -(1 : ℝ) else 1) * (S x x).re := fun k => by
    dsimp only [m]
    have hdiag : ∀ x y : Q3, pauli3 (oneBodyWord k 3) x y =
        if x = y then (if x k then (-1 : ℂ) else 1) else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        unfold pauli3 oneBodyWord
        rw [Finset.prod_eq_single k]
        · cases x k <;> simp [pauli1]
        · intro j _ hjk; cases x j <;> simp [hjk, pauli1]
        · intro h; exact absurd (Finset.mem_univ k) h
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ j : Fin 3, x j ≠ y j := by
          by_contra h; push Not at h; exact hxy (funext h)
        rcases hex with ⟨j, hj⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hjk : j = k
        · subst hjk; cases hx : x j <;> cases hy : y j <;> simp_all [oneBodyWord, pauli1]
        · cases hx : x j <;> cases hy : y j <;> simp_all [oneBodyWord, pauli1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag]
    have hsum : ∑ x : Q3, ∑ y : Q3, (if x = y then (if x k then (-1 : ℂ) else 1) else 0) * S y x =
        ∑ x : Q3, (if x k then (-1 : ℂ) else 1) * S x x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by cases x k <;> simp
  let H_ev : Q3 → ℝ := fun x =>
    (if x 0 then -m 0 else m 0) + (if x 1 then -m 1 else m 1) + (if x 2 then -m 2 else m 2)
  have htrSH : ∑ x : Q3, (S x x).re * H_ev x = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    have h0 := hm_diag 0
    have h1 := hm_diag 1
    have h2 := hm_diag 2
    have hmul : m 0 * m 0 + m 1 * m 1 + m 2 * m 2 =
        ∑ x : Q3, (S x x).re * H_ev x := by
      have hm0 : m 0 * m 0 = ∑ x : Q3, (S x x).re * (if x 0 then -m 0 else m 0) := by
        conv_lhs => rhs; rw [h0]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have hm1 : m 1 * m 1 = ∑ x : Q3, (S x x).re * (if x 1 then -m 1 else m 1) := by
        conv_lhs => rhs; rw [h1]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have hm2 : m 2 * m 2 = ∑ x : Q3, (S x x).re * (if x 2 then -m 2 else m 2) := by
        conv_lhs => rhs; rw [h2]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [H_ev]; ring
    linarith
  let lam3 : ℝ := m 0 - m 1 + m 2
  have hrearr : (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) =
      ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) +
      ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
    have ⟨h01, h02, h12⟩ := q_distinct
    have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by ext x; simp [isCorner3]
    have htop : ∑ x ∈ Finset.univ.filter isCorner3, H_ev x = 3 * m 0 + m 1 + m 2 := by
      rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [H_ev, q0_3, q1_3, q2_3]; ring
    have hcard3 : ∑ _x ∈ Finset.univ.filter isCorner3, (1 : ℝ) = 3 := by
      rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]; norm_num
    have hbal : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) =
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 (fun x => (S x x).re)
      rw [hSdiag_sum] at htot
      rw [Finset.sum_sub_distrib, hcard3]
      linarith
    have hsplit_tr : ∑ x : Q3, (S x x).re * H_ev x =
        ∑ x ∈ Finset.univ.filter isCorner3, (S x x).re * H_ev x +
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * H_ev x :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 _).symm
    have hA : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) =
        ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * H_ev x -
        lam3 * ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hB : ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) =
        lam3 * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re -
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * H_ev x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hC : ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * H_ev x =
        ∑ x ∈ Finset.univ.filter isCorner3, H_ev x -
        ∑ x ∈ Finset.univ.filter isCorner3, (S x x).re * H_ev x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hbal] at hA
    linarith [htrSH, htop, hsplit_tr, hA, hB, hC]
  have htop_nn : 0 ≤ ∑ x ∈ Finset.univ.filter isCorner3, (1 - (S x x).re) * (H_ev x - lam3) := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (by linarith [(hSdiag_01 x).2]) ?_
    rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
    · simp [H_ev, lam3, q0_3]; linarith
    · simp [H_ev, lam3, q1_3, q0_3]; linarith
    · simp [H_ev, lam3, q2_3, q0_3]
  have hbot_nn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (hSdiag_01 x).1 ?_
    have hnot : ¬isCorner3 x := (Finset.mem_filter.mp hx).2
    dsimp only [H_ev, lam3]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
    · exfalso; apply hnot; left; funext k; fin_cases k <;> simp [q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; left; funext k; fin_cases k <;> simp [q1_3, q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; right; funext k; fin_cases k <;> simp [q2_3, q0_3, hx0, hx1, hx2]
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
  have hdef_nn : 0 ≤ (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) := by linarith
  have hm_dist : (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 ≤ e1 := by
    have hid : (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 =
        (11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) -
          2 * ((3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) := by ring
    linarith
  have hdef_ub : (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) ≤ e1 / 2 := by
    have hid : 2 * ((3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) =
        (11 - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2)) -
          ((m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2) := by ring
    have hsq_nn : 0 ≤ (m 0 - 3) ^ 2 + (m 1 - 1) ^ 2 + (m 2 - 1) ^ 2 := by positivity
    linarith
  -- Gap g = 2 - 2 * 0.08064 > 0:
  set g_lo : ℝ := 2 - 2 * (8064 / 10 ^ 5)
  have hg_pos : 0 < g_lo := by dsimp only [g_lo]; norm_num
  have hgap : ∀ x : Q3, ¬isCorner3 x → g_lo ≤ lam3 - H_ev x := by
    intro x hnot
    have hm1_dev : |m 0 - 3| ≤ 8064 / 10 ^ 5 := by
      have hsq : (m 0 - 3) ^ 2 ≤ (8064 / 10 ^ 5 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (m 1 - 1), sq_nonneg (m 2 - 1)]
      calc |m 0 - 3| = Real.sqrt ((m 0 - 3) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((8064 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 8064 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have hm2_dev : |m 1 - 1| ≤ 8064 / 10 ^ 5 := by
      have hsq : (m 1 - 1) ^ 2 ≤ (8064 / 10 ^ 5 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (m 0 - 3), sq_nonneg (m 2 - 1)]
      calc |m 1 - 1| = Real.sqrt ((m 1 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((8064 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 8064 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have hm3_dev : |m 2 - 1| ≤ 8064 / 10 ^ 5 := by
      have hsq : (m 2 - 1) ^ 2 ≤ (8064 / 10 ^ 5 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (m 0 - 3), sq_nonneg (m 1 - 1)]
      calc |m 2 - 1| = Real.sqrt ((m 2 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((8064 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 8064 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    rw [abs_le] at hm1_dev hm2_dev hm3_dev
    dsimp only [H_ev, lam3, g_lo]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
    · exfalso; apply hnot; left; funext k; fin_cases k <;> simp [q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; left; funext k; fin_cases k <;> simp [q1_3, q0_3, hx0, hx1, hx2]
    · exfalso; apply hnot; right; right; funext k; fin_cases k <;> simp [q2_3, q0_3, hx0, hx1, hx2]
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
  have htr_1S0_S : hsNormSq3 ((1 - S0_corner) * S) ≤ (4207 / 10 ^ 5 : ℝ) ^ 2 := by
    have ⟨hS0H, hS0_2, _⟩ := S0_props
    have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
    have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]
      abel
    have hhs_eq : hsNormSq3 ((1 - S0_corner) * S) =
        ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re := by
      rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_mul, hSH, h1S0_H]
      have hmul : S * (1 - S0_corner) * ((1 - S0_corner) * S) =
          S * ((1 - S0_corner) * (1 - S0_corner)) * S := by simp only [Matrix.mul_assoc]
      rw [hmul, h1S0_2, Matrix.trace_mul_cycle, hS2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.one_apply, S0_corner, Matrix.of_apply]
      have hrow : ∀ x : Q3, ∑ y : Q3, S x y * ((if y = x then (1 : ℂ) else 0) -
          if y = x ∧ isCorner3 y then 1 else 0) = if isCorner3 x then 0 else S x x := fun x => by
        rw [Finset.sum_eq_single x]
        · by_cases hx : isCorner3 x <;> simp [hx]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hrow]
      rw [Complex.re_sum]
      have hite : ∀ x : Q3, (if isCorner3 x then (0 : ℂ) else S x x).re =
          if ¬isCorner3 x then (S x x).re else 0 := fun x => by
        by_cases hx : isCorner3 x <;> simp [hx]
      simp_rw [hite]
      exact (Finset.sum_filter (fun x => ¬isCorner3 x) (fun x => (S x x).re)).symm
    have hgb : g_lo * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re ≤ e1 / 2 := by
      have h1 : g_lo * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re ≤
          ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hgx := hgap x (Finset.mem_filter.mp hx).2
        nlinarith [(hSdiag_01 x).1]
      calc g_lo * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re
          ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re * (lam3 - H_ev x) := h1
        _ ≤ (3 * m 0 + m 1 + m 2) - (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) := by linarith [hrearr, htop_nn]
        _ ≤ e1 / 2 := hdef_ub
    have hs0_ub : e1 / (2 * g_lo) ≤ (4207 / 10 ^ 5 : ℝ) ^ 2 := by
      dsimp only [e1, g_lo]; unfold eps_ssn C2_ssn K_rw p_rw b_rw c_rw; norm_num
    have hdiv : ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re ≤ e1 / (2 * g_lo) := by
      rw [le_div_iff₀ (by linarith)]
      calc (∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re) * (2 * g_lo)
          = 2 * (g_lo * ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (S x x).re) := by ring
        _ ≤ 2 * (e1 / 2) := mul_le_mul_of_nonneg_left hgb (by norm_num)
        _ = e1 := by ring
    linarith
  -- Eq. (3) leakage bound for (r, s) = (2, 3):
  have hEq3 := (sec1_leakage_bound_eq3 R S 2 3 z hRH hR2 (by simpa using hR_tr) (by norm_num)
    hSH hS2 hz hop).2.2.2 (by linarith [hCross])
  set t : ℝ := Real.sqrt (hsNormSq3 ((1 - S) * R))
  have ht_ub : t ≤ 2213 / 10 ^ 5 := by
    have ht2 : t ^ 2 ≤ (2213 / 10 ^ 5 : ℝ) ^ 2 := by
      have h1 : (3 - b_rw) * t ^ 2 ≤ eps_ssn / 8 + 4 * (b_rw - 1) * (eps_ssn / C2_ssn) := by
        have hb1 : 0 ≤ b_rw - 1 := by unfold b_rw; norm_num
        nlinarith
      simp only [eps_ssn, C2_ssn, K_rw, p_rw, b_rw, c_rw] at h1
      norm_num at h1
      linarith
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt ((2213 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt ht2
      _ = 2213 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
  -- Bound ‖(I - S₀) R‖_F ≤ t + √s₀ ≤ 0.02213 + 0.04207 = 0.06420 < 1:
  have h1S0_R_ub : Real.sqrt (hsNormSq3 ((1 - S0_corner) * R)) ≤ 2213 / 10 ^ 5 + 4207 / 10 ^ 5 := by
    have hsplit : (1 - S0_corner) * R = (1 - S0_corner) * (S * R) + (1 - S0_corner) * ((1 - S) * R) := by
      rw [← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    rw [hsplit]
    have htri := hsNormSq3_add_le ((1 - S0_corner) * (S * R)) ((1 - S0_corner) * ((1 - S) * R))
    have hp1 : hsNormSq3 ((1 - S0_corner) * (S * R)) ≤ hsNormSq3 ((1 - S0_corner) * S) := by
      have h1R_nn : 0 ≤ hsNormSq3 ((1 - S0_corner) * S * (1 - R)) := hsNormSq3_nonneg _
      have hsum : hsNormSq3 ((1 - S0_corner) * S * R) + hsNormSq3 ((1 - S0_corner) * S * (1 - R)) =
          hsNormSq3 ((1 - S0_corner) * S) := by
        rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re]
        have h1RH : (1 - R)ᴴ = 1 - R := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRH]
        have h1R2 : (1 - R) * (1 - R) = 1 - R := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hR2]
          abel
        have hA : (((1 - S0_corner) * S * R)ᴴ * ((1 - S0_corner) * S * R)).trace =
            (R * (((1 - S0_corner) * S)ᴴ * ((1 - S0_corner) * S))).trace := by
          rw [Matrix.conjTranspose_mul, hRH, Matrix.trace_mul_cycle]
          have h1 : (1 - S0_corner) * S * R * R * ((1 - S0_corner) * S)ᴴ =
              (1 - S0_corner) * S * R * ((1 - S0_corner) * S)ᴴ := by
            calc (1 - S0_corner) * S * R * R * ((1 - S0_corner) * S)ᴴ
                = (1 - S0_corner) * S * (R * R) * ((1 - S0_corner) * S)ᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = (1 - S0_corner) * S * R * ((1 - S0_corner) * S)ᴴ := by rw [hR2]
          rw [h1, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
        have hB : (((1 - S0_corner) * S * (1 - R))ᴴ * ((1 - S0_corner) * S * (1 - R))).trace =
            ((1 - R) * (((1 - S0_corner) * S)ᴴ * ((1 - S0_corner) * S))).trace := by
          rw [Matrix.conjTranspose_mul, h1RH, Matrix.trace_mul_cycle]
          have h1 : (1 - S0_corner) * S * (1 - R) * (1 - R) * ((1 - S0_corner) * S)ᴴ =
              (1 - S0_corner) * S * (1 - R) * ((1 - S0_corner) * S)ᴴ := by
            calc (1 - S0_corner) * S * (1 - R) * (1 - R) * ((1 - S0_corner) * S)ᴴ
                = (1 - S0_corner) * S * ((1 - R) * (1 - R)) * ((1 - S0_corner) * S)ᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = (1 - S0_corner) * S * (1 - R) * ((1 - S0_corner) * S)ᴴ := by rw [h1R2]
          rw [h1, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
        rw [hA, hB, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel,
          Matrix.one_mul]
      rw [← Matrix.mul_assoc]; linarith
    have hp2 : hsNormSq3 ((1 - S0_corner) * ((1 - S) * R)) ≤ hsNormSq3 ((1 - S) * R) := by
      have ⟨hS0H, hS0_2, _⟩ := S0_props
      have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
      have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]
        abel
      have hnn : 0 ≤ hsNormSq3 (S0_corner * ((1 - S) * R)) := hsNormSq3_nonneg _
      have hsum : hsNormSq3 ((1 - S0_corner) * ((1 - S) * R)) +
          hsNormSq3 (S0_corner * ((1 - S) * R)) = hsNormSq3 ((1 - S) * R) := by
        rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re]
        have h1 : ((1 - S0_corner) * ((1 - S) * R))ᴴ * ((1 - S0_corner) * ((1 - S) * R)) =
            ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S) * R) := by
          rw [Matrix.conjTranspose_mul, h1S0_H]
          calc ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S0_corner) * ((1 - S) * R))
              = ((1 - S) * R)ᴴ * ((1 - S0_corner) * (1 - S0_corner)) * ((1 - S) * R) := by
                simp only [Matrix.mul_assoc]
            _ = ((1 - S) * R)ᴴ * (1 - S0_corner) * ((1 - S) * R) := by rw [h1S0_2]
        have h2 : (S0_corner * ((1 - S) * R))ᴴ * (S0_corner * ((1 - S) * R)) =
            ((1 - S) * R)ᴴ * S0_corner * ((1 - S) * R) := by
          rw [Matrix.conjTranspose_mul, hS0H]
          calc ((1 - S) * R)ᴴ * S0_corner * (S0_corner * ((1 - S) * R))
              = ((1 - S) * R)ᴴ * (S0_corner * S0_corner) * ((1 - S) * R) := by
                simp only [Matrix.mul_assoc]
            _ = ((1 - S) * R)ᴴ * S0_corner * ((1 - S) * R) := by rw [hS0_2]
        rw [h1, h2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add,
          sub_add_cancel, Matrix.mul_one]
      linarith
    have hrt1 : Real.sqrt (hsNormSq3 ((1 - S0_corner) * (S * R))) ≤ 4207 / 10 ^ 5 := by
      calc Real.sqrt (hsNormSq3 ((1 - S0_corner) * (S * R)))
          ≤ Real.sqrt ((4207 / 10 ^ 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt (le_trans hp1 htr_1S0_S)
        _ = 4207 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have hrt2 : Real.sqrt (hsNormSq3 ((1 - S0_corner) * ((1 - S) * R))) ≤ t :=
      Real.sqrt_le_sqrt hp2
    linarith
  -- Construct unit vector v supported on {q0_3, q1_3, q2_3} orthogonal to range(S₀ R) via 3D cross product!
  rcases rank_proj_orthonormal_basis R 2 hRH hR2 (by simpa using hR_tr) with ⟨u, hu_orth, _, hR_eq⟩
  let a0 := u 0 q0_3; let a1 := u 0 q1_3; let a2 := u 0 q2_3
  let b0 := u 1 q0_3; let b1 := u 1 q1_3; let b2 := u 1 q2_3
  let w0 : ℂ := star (a1 * b2 - a2 * b1)
  let w1 : ℂ := star (a2 * b0 - a0 * b2)
  let w2 : ℂ := star (a0 * b1 - a1 * b0)
  have ⟨h01, h02, h12⟩ := q_distinct
  let wvec : Q3 → ℂ := fun x =>
    if x = q0_3 then w0 else if x = q1_3 then w1 else if x = q2_3 then w2 else 0
  have hw_ne0 : 0 < vecNormSq wvec := by
    by_contra hle; push Not at hle
    have h0 : vecNormSq wvec = 0 := le_antisymm hle (vecNormSq_nonneg _)
    have hw_zero : ∀ x : Q3, wvec x = 0 := fun x => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hw0_z : a1 * b2 - a2 * b1 = 0 := by
      have h := hw_zero q0_3; simp only [wvec, ↓reduceIte, w0, star_eq_zero] at h; exact h
    have hw1_z : a2 * b0 - a0 * b2 = 0 := by
      have h := hw_zero q1_3; simp only [wvec, ↓reduceIte, h01.symm, w1, star_eq_zero] at h; exact h
    have hw2_z : a0 * b1 - a1 * b0 = 0 := by
      have h := hw_zero q2_3; simp only [wvec, ↓reduceIte, h02.symm, h12.symm, w2, star_eq_zero] at h; exact h
    -- If all 2×2 minors vanish, there is a nonzero linear combination (c0, c1) with c0 * a_i + c1 * b_i = 0
    have hex_dep : ∃ c0 c1 : ℂ, ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 ∧
        c0 * a0 + c1 * b0 = 0 ∧ c0 * a1 + c1 * b1 = 0 ∧ c0 * a2 + c1 * b2 = 0 := by
      by_cases ha : a0 = 0 ∧ a1 = 0 ∧ a2 = 0
      · exact ⟨1, 0, by simp, by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
      · push Not at ha
        -- Pick nonzero coordinate of a:
        have hex_k : (a0 ≠ 0) ∨ (a1 ≠ 0) ∨ (a2 ≠ 0) := by
          by_contra h; push Not at h; exact ha h.1 h.2.1 h.2.2
        rcases hex_k with ha0 | ha1 | ha2
        · let nrm := Real.sqrt (‖b0‖ ^ 2 + ‖a0‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b0 / (nrm : ℂ), -a0 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
              div_self (by positivity)]
          · ring
          · have h1 : b0 * a1 + -a0 * b1 = -(a0 * b1 - a1 * b0) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw2_z]; simp
          · have h1 : b0 * a2 + -a0 * b2 = a2 * b0 - a0 * b2 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw1_z]; simp
        · let nrm := Real.sqrt (‖b1‖ ^ 2 + ‖a1‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b1 / (nrm : ℂ), -a1 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
              div_self (by positivity)]
          · have h1 : b1 * a0 + -a1 * b0 = a0 * b1 - a1 * b0 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw2_z]; simp
          · ring
          · have h1 : b1 * a2 + -a1 * b2 = -(a1 * b2 - a2 * b1) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw0_z]; simp
        · let nrm := Real.sqrt (‖b2‖ ^ 2 + ‖a2‖ ^ 2)
          have hn_pos : 0 < nrm := Real.sqrt_pos.mpr (by positivity)
          refine ⟨b2 / (nrm : ℂ), -a2 / (nrm : ℂ), ?_, ?_, ?_, ?_⟩
          · rw [norm_div, norm_div, norm_neg, Complex.norm_of_nonneg (le_of_lt hn_pos),
              div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
              div_self (by positivity)]
          · have h1 : b2 * a0 + -a2 * b0 = -(a2 * b0 - a0 * b2) := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw1_z]; simp
          · have h1 : b2 * a1 + -a2 * b1 = a1 * b2 - a2 * b1 := by ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h1, hw0_z]; simp
          · ring
    rcases hex_dep with ⟨c0, c1, hc_norm, hd0, hd1, hd2⟩
    let u_bad : Q3 → ℂ := fun x => c0 * u 0 x + c1 * u 1 x
    have hu_bad_norm : vecNormSq u_bad = 1 := by
      have hC : (vecNormSq u_bad : ℂ) = 1 := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        have h1 : ∑ x : Q3, ((‖u_bad x‖ ^ 2 : ℝ) : ℂ) = ∑ x : Q3, star (u_bad x) * u_bad x :=
          Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1]
        have hexp : ∑ x : Q3, star (u_bad x) * u_bad x =
            star c0 * c0 * (∑ x : Q3, star (u 0 x) * u 0 x) +
            star c0 * c1 * (∑ x : Q3, star (u 0 x) * u 1 x) +
            star c1 * c0 * (∑ x : Q3, star (u 1 x) * u 0 x) +
            star c1 * c1 * (∑ x : Q3, star (u 1 x) * u 1 x) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by
            dsimp only [u_bad]; simp only [star_add, star_mul]; ring
        rw [hexp, hu_orth 0 0, hu_orth 0 1, hu_orth 1 0, hu_orth 1 1]
        simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
        have hsq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hsq, hsq, ← Complex.ofReal_add, hc_norm]; simp
      exact_mod_cast hC
    have hS0_ubad : S0_corner.mulVec u_bad = 0 := by
      funext x
      simp only [Matrix.mulVec, dotProduct, S0_corner, Matrix.of_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single x]
      · by_cases hx : isCorner3 x
        · simp only [true_and, hx, ↓reduceIte, one_mul]
          rcases hx with rfl | rfl | rfl
          · exact hd0
          · exact hd1
          · exact hd2
        · simp [hx]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    -- Then 1 = vecNormSq ((1 - S0_corner).mulVec u_bad) ≤ hsNormSq3 ((1 - S0_corner) * R) < 1!
    have hge1 : 1 ≤ hsNormSq3 ((1 - S0_corner) * R) := by
      have hRu : R.mulVec u_bad = u_bad := by
        rw [hR_eq, Fin.sum_univ_two, Matrix.add_mulVec]
        funext x
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, outer3, Matrix.of_apply, u_bad]
        have hsum : ∀ i : Fin 2, ∑ y : Q3, u i x * star (u i y) * (c0 * u 0 y + c1 * u 1 y) =
            u i x * (c0 * ∑ y : Q3, star (u i y) * u 0 y + c1 * ∑ y : Q3, star (u i y) * u 1 y) := fun i => by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsum 0, hsum 1, hu_orth 0 0, hu_orth 0 1, hu_orth 1 0, hu_orth 1 1]
        simp; ring
      have h1 : hsNormSq3 ((1 - S0_corner) * R) ≥ vecNormSq (((1 - S0_corner) * R).mulVec u_bad) := by
        -- For any matrix A and unit vector u, ‖A u‖² ≤ ‖A‖_F² by Cauchy-Schwarz!
        unfold vecNormSq hsNormSq3
        refine Finset.sum_le_sum fun x _ => ?_
        have hcs : ‖(((1 - S0_corner) * R).mulVec u_bad) x‖ ^ 2 ≤
            (∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ ^ 2) * vecNormSq u_bad := by
          have h1' : ‖∑ y : Q3, ((1 - S0_corner) * R) x y * u_bad y‖ ≤
              ∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ * ‖u_bad y‖ := by
            calc ‖∑ y : Q3, ((1 - S0_corner) * R) x y * u_bad y‖
                ≤ ∑ y : Q3, ‖((1 - S0_corner) * R) x y * u_bad y‖ := norm_sum_le _ _
              _ = ∑ y : Q3, ‖((1 - S0_corner) * R) x y‖ * ‖u_bad y‖ := by
                  refine Finset.sum_congr rfl fun y _ => norm_mul _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1' 2
          have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun y : Q3 => ‖((1 - S0_corner) * R) x y‖) (fun y : Q3 => ‖u_bad y‖)
          exact le_trans hsq hcs'
        rw [hu_bad_norm, mul_one] at hcs
        exact hcs
      rw [← Matrix.mulVec_mulVec, hRu, Matrix.sub_mulVec, Matrix.one_mulVec, hS0_ubad, sub_zero,
        hu_bad_norm] at h1
      exact h1
    have hlt1 : hsNormSq3 ((1 - S0_corner) * R) < 1 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1S0_R_ub 2
      rw [Real.sq_sqrt (hsNormSq3_nonneg _)] at hsq
      linarith
    linarith
  -- Normalize wvec to unit vector v supported on {q0_3, q1_3, q2_3}:
  let wn : ℝ := Real.sqrt (vecNormSq wvec)
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hw_ne0
  let v : Q3 → ℂ := fun x => wvec x / (wn : ℂ)
  have hv_supp : ∀ x : Q3, ¬isCorner3 x → v x = 0 := fun x hx => by
    have h0 : x ≠ q0_3 := fun h => hx (Or.inl h)
    have h1 : x ≠ q1_3 := fun h => hx (Or.inr (Or.inl h))
    have h2 : x ≠ q2_3 := fun h => hx (Or.inr (Or.inr h))
    simp [v, wvec, h0, h1, h2]
  have hv1 : vecNormSq v = 1 := by
    unfold vecNormSq
    have hterm : ∀ x : Q3, ‖v x‖ ^ 2 = ‖wvec x‖ ^ 2 / vecNormSq wvec := fun x => by
      dsimp only [v]
      rw [norm_div, Complex.norm_of_nonneg (le_of_lt hwn_pos), div_pow, Real.sq_sqrt (le_of_lt hw_ne0)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self (ne_of_gt hw_ne0)
  let R0 : M3 := S0_corner - outer3 v
  -- Check outer3 v * R = 0, so R0 * R = S0_corner * R!
  have hv_orth_u : ∀ i : Fin 2, ∑ x : Q3, star (v x) * u i x = 0 := by
    intro i
    have hsub : ({q0_3, q1_3, q2_3} : Finset Q3) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [v, wvec, ↓reduceIte, h01.symm, h02.symm, h12.symm, star_div₀, w0, w1, w2,
        star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one]; dsimp only [a0, a1, a2, b0, b1, b2]; ring
    · intro x _ hx
      have hnot : ¬isCorner3 x := by simpa [isCorner3] using hx
      simp [hv_supp x hnot]
  have hovR : outer3 v * R = 0 := by
    rw [hR_eq, Fin.sum_univ_two, Matrix.mul_add]
    have hterm : ∀ i : Fin 2, outer3 v * outer3 (u i) = 0 := fun i => by
      ext x y
      simp only [Matrix.mul_apply, outer3, Matrix.of_apply, Matrix.zero_apply]
      have hfac : ∑ z : Q3, v x * star (v z) * (u i z * star (u i y)) =
          v x * (∑ z : Q3, star (v z) * u i z) * star (u i y) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hfac, hv_orth_u i]; ring
    rw [hterm 0, hterm 1, add_zero]
  have ⟨hS0H, hS0_2, hS0_tr⟩ := S0_props
  have hR0H : R0ᴴ = R0 := by
    dsimp only [R0]; rw [Matrix.conjTranspose_sub, hS0H]
    congr 1; ext x y; simp only [outer3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
  have hS0_ov : S0_corner * outer3 v = outer3 v := by
    ext x y
    simp only [Matrix.mul_apply, S0_corner, outer3, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hx : isCorner3 x
      · simp [hx]
      · simp [hx, hv_supp x hx]
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hov_S0 : outer3 v * S0_corner = outer3 v := by
    have h := congr_arg Matrix.conjTranspose hS0_ov
    have hovH : (outer3 v)ᴴ = outer3 v := by
      ext x y; simp only [outer3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
    rw [Matrix.conjTranspose_mul, hS0H, hovH] at h
    exact h
  have hov_2 : outer3 v * outer3 v = outer3 v := by
    ext x y
    simp only [outer3, Matrix.mul_apply, Matrix.of_apply]
    have hfac : ∑ z : Q3, v x * star (v z) * (v z * star (v y)) =
        v x * star (v y) * ∑ z : Q3, star (v z) * v z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    have h1 : ∑ z : Q3, star (v z) * v z = 1 := by
      have h : ∑ z : Q3, star (v z) * v z = (vecNormSq v : ℂ) := by
        unfold vecNormSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h, hv1]; simp
    rw [hfac, h1, mul_one]
  have hov_tr : (outer3 v).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, outer3, Matrix.of_apply]
    have h : ∑ x : Q3, v x * star (v x) = (vecNormSq v : ℂ) := by
      unfold vecNormSq; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h, hv1]; simp
  have hR0_2 : R0 * R0 = R0 := by
    dsimp only [R0]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS0_2, hS0_ov, hov_S0, hov_2]; abel
  have hR0_tr : R0.trace = 2 := by
    dsimp only [R0]; rw [Matrix.trace_sub, hS0_tr, hov_tr]; norm_num
  have hR0_R : R0 * R = S0_corner * R := by
    dsimp only [R0]; rw [Matrix.sub_mul, hovR, sub_zero]
  -- Exact Frobenius distance identities: ‖R - R₀‖_F² = 2 ‖(I - S₀) R‖_F² and ‖S - S₀‖_F² = 2 ‖(I - S₀) S‖_F²:
  have hRR0_hs : hsNormSq3 (R - R0) = 2 * hsNormSq3 ((1 - S0_corner) * R) := by
    rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, hRH, hR0H,
      Matrix.conjTranspose_mul, hRH]
    have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
    have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]
      abel
    rw [h1S0_H]
    have h1 : (R - R0) * (R - R0) = R + R0 - R * R0 - R0 * R := by
      rw [Matrix.sub_mul, Matrix.mul_sub R R R0, Matrix.mul_sub R0 R R0, hR2, hR0_2]; abel
    have h2 : R * (1 - S0_corner) * ((1 - S0_corner) * R) =
        R * ((1 - S0_corner) * (1 - S0_corner)) * R := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h1S0_2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hR_tr, hR0_tr,
      Matrix.trace_mul_comm R R0, hR0_R, Matrix.trace_mul_cycle, hR2, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, hR_tr, Matrix.trace_mul_comm R S0_corner]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]; ring
  have hSS0_hs : hsNormSq3 (S - S0_corner) = 2 * hsNormSq3 ((1 - S0_corner) * S) := by
    rw [hsNormSq3_eq_trace_re, hsNormSq3_eq_trace_re, Matrix.conjTranspose_sub, hSH, hS0H,
      Matrix.conjTranspose_mul, hSH]
    have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
    have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]
      abel
    rw [h1S0_H]
    have h1 : (S - S0_corner) * (S - S0_corner) = S + S0_corner - S * S0_corner - S0_corner * S := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS2, hS0_2]; abel
    have h2 : S * (1 - S0_corner) * ((1 - S0_corner) * S) =
        S * ((1 - S0_corner) * (1 - S0_corner)) * S := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h1S0_2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hS_tr, hS0_tr,
      Matrix.trace_mul_comm S S0_corner, Matrix.trace_mul_cycle, hS2, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, hS_tr, Matrix.trace_mul_comm S S0_corner]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]; ring
  -- Eq. (4) triangle inequality: ‖(R₀)₃ - a (S₀)₃‖ ≤ q₂ < 0.338 < a = 89/259:
  have htri3 : ∀ (f g h : W3Pure → ℝ),
      Real.sqrt (∑ u : W3Pure, (f u + g u) ^ 2) ≤
        Real.sqrt (∑ u : W3Pure, f u ^ 2) + Real.sqrt (∑ u : W3Pure, g u ^ 2) := by
    intro f g _
    have hf : 0 ≤ ∑ u : W3Pure, f u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg : 0 ≤ ∑ u : W3Pure, g u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sqrt_le_left (by positivity)]
    have hcs : (∑ u : W3Pure, |f u| * |g u|) ^ 2 ≤
        (∑ u : W3Pure, f u ^ 2) * (∑ u : W3Pure, g u ^ 2) := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u : W3Pure => |f u|)
        (fun u : W3Pure => |g u|)
      simpa [sq_abs] using h'
    have hcs_rt : ∑ u : W3Pure, |f u| * |g u| ≤
        Real.sqrt (∑ u : W3Pure, f u ^ 2) * Real.sqrt (∑ u : W3Pure, g u ^ 2) := by
      rw [← Real.sqrt_mul hf]; exact Real.le_sqrt_of_sq_le hcs
    have hexp : ∑ u : W3Pure, (f u + g u) ^ 2 ≤
        ∑ u : W3Pure, f u ^ 2 + ∑ u : W3Pure, g u ^ 2 + 2 * ∑ u : W3Pure, |f u| * |g u| := by
      calc ∑ u : W3Pure, (f u + g u) ^ 2
          ≤ ∑ u : W3Pure, (|f u| + |g u|) ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← sq_abs (f u + g u)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
        _ = ∑ u : W3Pure, f u ^ 2 + ∑ u : W3Pure, g u ^ 2 + 2 * ∑ u : W3Pure, |f u| * |g u| := by
            simp only [add_sq, sq_abs, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    have hsq : (Real.sqrt (∑ u : W3Pure, f u ^ 2) + Real.sqrt (∑ u : W3Pure, g u ^ 2)) ^ 2 =
        ∑ u : W3Pure, f u ^ 2 + ∑ u : W3Pure, g u ^ 2 +
          2 * (Real.sqrt (∑ u : W3Pure, f u ^ 2) * Real.sqrt (∑ u : W3Pure, g u ^ 2)) := by
      rw [add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]; ring
    linarith
  have hq2_ub : Real.sqrt (L3_distSq R0 S0_corner a_ssn) < a_ssn := by
    have ha_nn : 0 ≤ a_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.1
    have hsplit1 : Real.sqrt (L3_distSq R0 S0_corner a_ssn) ≤
        Real.sqrt (L3_distSq R0 R 1) +
        Real.sqrt (∑ u : W3Pure, ((L3_vec R u - a_ssn * L3_vec S u) +
          a_ssn * (L3_vec S u - L3_vec S0_corner u)) ^ 2) := by
      have heq : L3_distSq R0 S0_corner a_ssn = ∑ u : W3Pure,
          ((L3_vec R0 u - 1 * L3_vec R u) +
            ((L3_vec R u - a_ssn * L3_vec S u) + a_ssn * (L3_vec S u - L3_vec S0_corner u))) ^ 2 := by
        unfold L3_distSq; refine Finset.sum_congr rfl fun u _ => by ring
      rw [heq]
      exact htri3 _ _ (fun _ => 0)
    have hsplit2 : Real.sqrt (∑ u : W3Pure, ((L3_vec R u - a_ssn * L3_vec S u) +
          a_ssn * (L3_vec S u - L3_vec S0_corner u)) ^ 2) ≤
        Real.sqrt (L3_distSq R S a_ssn) + a_ssn * Real.sqrt (L3_distSq S S0_corner 1) := by
      have h := htri3 (fun u => L3_vec R u - a_ssn * L3_vec S u)
        (fun u => a_ssn * (L3_vec S u - L3_vec S0_corner u)) (fun _ => 0)
      have ha_pull : Real.sqrt (∑ u : W3Pure, (a_ssn * (L3_vec S u - L3_vec S0_corner u)) ^ 2) =
          a_ssn * Real.sqrt (L3_distSq S S0_corner 1) := by
        have h1 : ∑ u : W3Pure, (a_ssn * (L3_vec S u - L3_vec S0_corner u)) ^ 2 =
            a_ssn ^ 2 * L3_distSq S S0_corner 1 := by
          unfold L3_distSq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [h1, Real.sqrt_mul (sq_nonneg a_ssn), Real.sqrt_sq ha_nn]
      rw [ha_pull] at h
      exact h
    have hs_ub : Real.sqrt (L3_distSq R S a_ssn) ≤ 2292 / 10 ^ 5 := by
      have h1 : L3_distSq R S a_ssn ≤ (2292 / 10 ^ 5 : ℝ) ^ 2 := by
        unfold eps_ssn p_rw b_rw c_rw at hdist_ub; linarith
      calc Real.sqrt (L3_distSq R S a_ssn) ≤ Real.sqrt ((2292 / 10 ^ 5 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = 2292 / 10 ^ 5 := Real.sqrt_sq (by norm_num)
    have hR0R_ub : Real.sqrt (L3_distSq R0 R 1) ≤ 4 * (2213 / 10 ^ 5 + 4207 / 10 ^ 5) := by
      have h1 : L3_distSq R0 R 1 ≤ 16 * hsNormSq3 ((1 - S0_corner) * R) := by
        have h := L3_distSq_le_8_hsNormSq R0 R hR0H hRH 1
        simp only [Complex.ofReal_one, one_smul] at h
        have hsym : hsNormSq3 (R0 - R) = hsNormSq3 (R - R0) := by
          unfold hsNormSq3
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            simp only [Matrix.sub_apply]; rw [norm_sub_rev]
        linarith
      calc Real.sqrt (L3_distSq R0 R 1)
          ≤ Real.sqrt (4 ^ 2 * hsNormSq3 ((1 - S0_corner) * R)) := Real.sqrt_le_sqrt (by linarith)
        _ = 4 * Real.sqrt (hsNormSq3 ((1 - S0_corner) * R)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        _ ≤ 4 * (2213 / 10 ^ 5 + 4207 / 10 ^ 5) := by linarith
    have hSS0_ub : Real.sqrt (L3_distSq S S0_corner 1) ≤ 4 * (4207 / 10 ^ 5) := by
      have h1 : L3_distSq S S0_corner 1 ≤ 16 * hsNormSq3 ((1 - S0_corner) * S) := by
        have h := L3_distSq_le_8_hsNormSq S S0_corner hSH hS0H 1
        simp only [Complex.ofReal_one, one_smul] at h
        linarith
      calc Real.sqrt (L3_distSq S S0_corner 1)
          ≤ Real.sqrt ((4 * (4207 / 10 ^ 5 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 4 * (4207 / 10 ^ 5) := Real.sqrt_sq (by norm_num)
    have ha_val : a_ssn = 89 / 259 := sec1_slack_identities.1.1
    rw [ha_val] at hsplit1 hsplit2 hs_ub ⊢
    linarith
  -- Contradiction against sec3_cube_corner_complement_lower_bound:
  have ha_le1 : a_ssn ≤ 1 := by linarith [sec1_slack_identities.1.2.2.2.2.2.1]
  have hlb := (sec3_cube_corner_complement_lower_bound v a_ssn hv_supp hv1).2.2.2 ha_le1
  have ha_nn : 0 ≤ a_ssn := le_of_lt (sec1_slack_identities.1).2.2.2.2.1
  have hlt_sq : L3_distSq R0 S0_corner a_ssn < a_ssn ^ 2 := by
    have h := pow_lt_pow_left₀ hq2_ub (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (show 0 ≤ L3_distSq R0 S0_corner a_ssn from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  linarith

end IsotropicZeroErrorSchmidt.SingleSiteNonattainment

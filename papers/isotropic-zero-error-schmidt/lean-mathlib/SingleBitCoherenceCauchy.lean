import Mathlib
import SingleBitCoherenceCore

/-!
Module 2 (`SingleBitCoherenceCauchy`): unconditional Cauchy–Binet generating polynomial
identity, `det(1 + X • M)` degree-0/1/2 coefficient identities on `5 × 5` matrices, and
rank-5 projector isometry extraction (`Vᴴ * V = 1`, `V * Vᴴ = P`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleBitCoherence

private lemma det_eq_sum_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

private lemma sum_perm_const {n : ℕ} (c : ℂ) :
    ∑ _τ : Equiv.Perm (Fin n), c = ((Nat.factorial n : ℕ) : ℂ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Cauchy–Binet generating polynomial identity** (in permutation-averaged form):
For any `16 × 5` matrix `V` and diagonal weights `z : Q4 → ℂ`,
`det(Vᴴ diag(z) V) = (1 / 120) ∑_{f : Fin 5 → Q4} |det(V ∘ f)|² ∏_{i} z(f i)`. -/
theorem cauchy_binet_diag_det (V : Matrix Q4 (Fin 5) ℂ) (z : Q4 → ℂ) :
    Matrix.det (Vᴴ * Matrix.diagonal z * V) =
      (1 / 120 : ℂ) * ∑ f : Fin 5 → Q4,
        ((‖Matrix.det (fun i j : Fin 5 => V (f i) j)‖ ^ 2 : ℝ) : ℂ) * ∏ i : Fin 5, z (f i) := by
  have hdet_lhs : Matrix.det (Vᴴ * Matrix.diagonal z * V) =
      ∑ f : Fin 5 → Q4, (∏ i : Fin 5, z (f i)) * (∏ i : Fin 5, star (V (f i) i)) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hentry : ∀ i j : Fin 5, (Vᴴ * Matrix.diagonal z * V)ᵀ j i =
        ∑ x : Q4, z x * star (V x i) * V x j := by
      intro i j
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]; ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hentry, Fintype.prod_sum]
    have hpull : ∀ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℤ) • ∑ f : Fin 5 → Q4, ∏ i : Fin 5, z (f i) * star (V (f i) i) * V (f i) (σ i) =
        ∑ f : Fin 5 → Q4, (∏ i : Fin 5, z (f i)) * (∏ i : Fin 5, star (V (f i) i)) *
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, V (f i) (σ i)) := by
      intro σ
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, zsmul_eq_mul, zsmul_eq_mul]
      ring
    trans (∑ σ : Equiv.Perm (Fin 5), ∑ f : Fin 5 → Q4,
        (∏ i : Fin 5, z (f i)) * (∏ i : Fin 5, star (V (f i) i)) *
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, V (f i) (σ i)))
    · refine Finset.sum_congr rfl fun σ _ => hpull σ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, det_eq_sum_row (fun i j : Fin 5 => V (f i) j)]
  have hterm : ∀ τ : Equiv.Perm (Fin 5),
      ∑ f : Fin 5 → Q4,
        (∏ i : Fin 5, z (f i)) *
        ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) =
      Matrix.det (Vᴴ * Matrix.diagonal z * V) := by
    intro τ
    rw [hdet_lhs]
    let e : (Fin 5 → Q4) ≃ (Fin 5 → Q4) := Equiv.arrowCongr τ (Equiv.refl Q4)
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hz : ∏ i : Fin 5, z (f i) = ∏ i : Fin 5, z (e f i) := by
      refine Fintype.prod_equiv τ _ _ fun i => ?_
      simp [e]
    have hv : ∏ i : Fin 5, star (V (f i) (τ i)) = ∏ i : Fin 5, star (V (e f i) i) := by
      refine Fintype.prod_equiv τ _ _ fun i => ?_
      simp [e]
    have hdet_perm : Matrix.det (fun i j : Fin 5 => V (f i) j) =
        (Equiv.Perm.sign τ : ℤ) • Matrix.det (fun i j : Fin 5 => V (e f i) j) := by
      have hsub : Matrix.of (fun i j : Fin 5 => V (f i) j) =
          (Matrix.of (fun i j : Fin 5 => V (e f i) j)).submatrix τ id := by
        ext i j; simp [e]
      change Matrix.det (Matrix.of (fun i j : Fin 5 => V (f i) j)) =
        (Equiv.Perm.sign τ : ℤ) • Matrix.det (Matrix.of (fun i j : Fin 5 => V (e f i) j))
      rw [hsub, Matrix.det_permute, zsmul_eq_mul]
    rw [hz, hv, hdet_perm]
    simp only [zsmul_eq_mul]
    have hsign_sq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    calc (∏ i : Fin 5, z (e f i)) * (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 5, star (V (e f i) i)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * Matrix.det (fun i j : Fin 5 => V (e f i) j))
        = (∏ i : Fin 5, z (e f i)) * (∏ i : Fin 5, star (V (e f i) i)) *
            Matrix.det (fun i j : Fin 5 => V (e f i) j) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by ring
      _ = _ := by rw [hsign_sq, mul_one]
  have hsum_tau : ∑ τ : Equiv.Perm (Fin 5),
      ∑ f : Fin 5 → Q4,
        (∏ i : Fin 5, z (f i)) *
        ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) =
      120 * Matrix.det (Vᴴ * Matrix.diagonal z * V) := by
    calc ∑ τ : Equiv.Perm (Fin 5),
          ∑ f : Fin 5 → Q4,
            (∏ i : Fin 5, z (f i)) *
            ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
            Matrix.det (fun i j : Fin 5 => V (f i) j)
        = ∑ _τ : Equiv.Perm (Fin 5), Matrix.det (Vᴴ * Matrix.diagonal z * V) :=
          Finset.sum_congr rfl fun τ _ => hterm τ
      _ = ((Nat.factorial 5 : ℕ) : ℂ) * Matrix.det (Vᴴ * Matrix.diagonal z * V) :=
          sum_perm_const (n := 5) _
      _ = 120 * Matrix.det (Vᴴ * Matrix.diagonal z * V) := by
          have hfac : ((Nat.factorial 5 : ℕ) : ℂ) = 120 := by norm_num [Nat.factorial]
          rw [hfac]
  have hswap : ∑ τ : Equiv.Perm (Fin 5),
      ∑ f : Fin 5 → Q4,
        (∏ i : Fin 5, z (f i)) *
        ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) =
      ∑ f : Fin 5 → Q4,
        ((‖Matrix.det (fun i j : Fin 5 => V (f i) j)‖ ^ 2 : ℝ) : ℂ) * ∏ i : Fin 5, z (f i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hconj : ∑ τ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) =
        star (Matrix.det (fun i j : Fin 5 => V (f i) j)) := by
      have hdet_eq : Matrix.det (fun i j : Fin 5 => V (f i) j) =
          ∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, V (f i) (τ i) := by
        change (Matrix.of fun i j : Fin 5 => V (f i) j).det = _
        rw [← Matrix.det_transpose, Matrix.det_apply]
        rfl
      rw [hdet_eq, star_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_zsmul, star_prod]
    have hfact : ∑ τ : Equiv.Perm (Fin 5),
        (∏ i : Fin 5, z (f i)) *
        ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) =
        (∏ i : Fin 5, z (f i)) *
        (∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, star (V (f i) (τ i))) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfact, hconj]
    have hnsq : star (Matrix.det (fun i j : Fin 5 => V (f i) j)) *
        Matrix.det (fun i j : Fin 5 => V (f i) j) =
        ((‖Matrix.det (fun i j : Fin 5 => V (f i) j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc (∏ i : Fin 5, z (f i)) * star (Matrix.det (fun i j : Fin 5 => V (f i) j)) *
            Matrix.det (fun i j : Fin 5 => V (f i) j)
        = (star (Matrix.det (fun i j : Fin 5 => V (f i) j)) *
            Matrix.det (fun i j : Fin 5 => V (f i) j)) * ∏ i : Fin 5, z (f i) := by ring
      _ = _ := by rw [hnsq]
  rw [hswap] at hsum_tau
  rw [hsum_tau]
  ring

/-- Polynomial coefficients of `∏ i : Fin 5, (1 + X * C (a i))` at degrees 0, 1, 2. -/
lemma prod_one_add_X_coeffs (a : Fin 5 → ℂ) :
    let P : Polynomial ℂ := ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (a i))
    P.coeff 0 = 1 ∧
    P.coeff 1 = ∑ i : Fin 5, a i ∧
    2 * P.coeff 2 = (∑ i : Fin 5, a i) ^ 2 - ∑ i : Fin 5, a i ^ 2 := by
  intro P
  have hP_expand :
      P = 1 + Polynomial.C (a 0 + a 1 + a 2 + a 3 + a 4) * Polynomial.X +
          Polynomial.C (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 0 * a 4 +
                        a 1 * a 2 + a 1 * a 3 + a 1 * a 4 +
                        a 2 * a 3 + a 2 * a 4 + a 3 * a 4) * Polynomial.X ^ 2 +
          Polynomial.X ^ 3 *
            (Polynomial.C (a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 1 * a 4 +
                           a 0 * a 2 * a 3 + a 0 * a 2 * a 4 + a 0 * a 3 * a 4 +
                           a 1 * a 2 * a 3 + a 1 * a 2 * a 4 + a 1 * a 3 * a 4 +
                           a 2 * a 3 * a 4) +
             Polynomial.C (a 0 * a 1 * a 2 * a 3 + a 0 * a 1 * a 2 * a 4 +
                           a 0 * a 1 * a 3 * a 4 + a 0 * a 2 * a 3 * a 4 +
                           a 1 * a 2 * a 3 * a 4) * Polynomial.X +
             Polynomial.C (a 0 * a 1 * a 2 * a 3 * a 4) * Polynomial.X ^ 2) := by
    simp only [P, Fin.prod_univ_five, map_add, map_mul]
    ring
  rw [hP_expand]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul']
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', Fin.sum_univ_five]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', Fin.sum_univ_five]
    norm_num
    ring

private lemma swap_prod_coeff2 (M : Matrix (Fin 5) (Fin 5) ℂ)
    (A : Matrix (Fin 5) (Fin 5) (Polynomial ℂ))
    (hA : ∀ i j : Fin 5, A i j = if i = j then 1 + Polynomial.X * Polynomial.C (M i i)
          else Polynomial.X * Polynomial.C (M i j))
    (a b : Fin 5) (hne : a ≠ b) :
    (∏ i : Fin 5, A ((Equiv.swap a b) i) i).coeff 2 = M b a * M a b := by
  have hprod : ∏ i : Fin 5, A ((Equiv.swap a b) i) i =
      (Polynomial.X * Polynomial.C (M b a)) * (Polynomial.X * Polynomial.C (M a b)) *
      ∏ i ∈ (Finset.univ.erase a).erase b, (1 + Polynomial.X * Polynomial.C (M i i)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin 5 => A ((Equiv.swap a b) i) i) (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun i : Fin 5 => A ((Equiv.swap a b) i) i) hb_mem, ← mul_assoc]
    congr 1
    · congr 1
      · rw [Equiv.swap_apply_left, hA b a]; simp only [hne.symm, ↓reduceIte]
      · rw [Equiv.swap_apply_right, hA a b]; simp only [hne, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      rw [Equiv.swap_apply_of_ne_of_ne hia hib, hA i i]; simp only [↓reduceIte]
  rw [hprod]
  have hX2 : (Polynomial.X * Polynomial.C (M b a)) * (Polynomial.X * Polynomial.C (M a b)) =
      Polynomial.X ^ 2 * Polynomial.C (M b a * M a b) := by
    rw [map_mul]; ring
  rw [hX2, mul_assoc, Polynomial.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul]
  have hc0 : (∏ i ∈ (Finset.univ.erase a).erase b,
      (1 + Polynomial.X * Polynomial.C (M i i))).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => by simp
  rw [hc0, mul_one]

/-- Characteristic-like generating polynomial `det(1 + X • M)` for a `5 × 5` matrix `M`. -/
def detOneAddX (M : Matrix (Fin 5) (Fin 5) ℂ) : Polynomial ℂ :=
  Matrix.det (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j)))

/-- Polynomial coefficients of `det(1 + X • M)` for a `5 × 5` matrix `M` at degrees 0, 1, 2. -/
lemma det_one_add_X_smul_coeffs (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (detOneAddX M).coeff 0 = 1 ∧
    (detOneAddX M).coeff 1 = M.trace ∧
    2 * (detOneAddX M).coeff 2 = M.trace ^ 2 - (M * M).trace := by
  change (let Q : Polynomial ℂ := detOneAddX M
    Q.coeff 0 = 1 ∧ Q.coeff 1 = M.trace ∧ 2 * Q.coeff 2 = M.trace ^ 2 - (M * M).trace)
  intro Q
  have hcoeff_sum : ∀ (s : Finset (Equiv.Perm (Fin 5))) (f : Equiv.Perm (Fin 5) → Polynomial ℂ) (k : ℕ),
      (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := fun s f k =>
    map_sum (Polynomial.lcoeff ℂ k) f s
  have hcoeff_zsmul : ∀ (z : ℤ) (p : Polynomial ℂ) (k : ℕ),
      (z • p).coeff k = z • p.coeff k := fun z p k =>
    map_zsmul (Polynomial.lcoeff ℂ k) z p
  let A : Matrix (Fin 5) (Fin 5) (Polynomial ℂ) :=
    1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j))
  have hQ_eq : Q = ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, A (σ i) i :=
    Matrix.det_apply A
  have hterm_entry : ∀ (σ : Equiv.Perm (Fin 5)) (i : Fin 5),
      A (σ i) i = if σ i = i then 1 + Polynomial.X * Polynomial.C (M i i)
                  else Polynomial.X * Polynomial.C (M (σ i) i) := by
    intro σ i
    by_cases h : σ i = i
    · simp [A, h]
    · simp [A, h]
  have hX_dvd : ∀ (σ : Equiv.Perm (Fin 5)),
      Polynomial.X ^ (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card ∣
        ∏ i : Fin 5, A (σ i) i := by
    intro σ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 => σ i ≠ i)]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : Polynomial.X ^ (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i), (Polynomial.X : Polynomial ℂ) := by
      simp
    rw [hpow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hterm_entry σ i, hi, ↓reduceIte]
    exact dvd_mul_right _ _
  have hcoeff_zero_of_moved : ∀ (σ : Equiv.Perm (Fin 5)) (k : ℕ),
      k < (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card →
      (∏ i : Fin 5, A (σ i) i).coeff k = 0 := by
    intro σ k hk
    rcases hX_dvd σ with ⟨r, hr⟩
    rw [hr, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le_of_lt hk]
  have hone_prod : ∏ i : Fin 5, A ((1 : Equiv.Perm (Fin 5)) i) i =
      ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (M i i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hterm_entry 1 i]; simp
  have h1c := prod_one_add_X_coeffs (fun i => M i i)
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ_eq, hcoeff_sum Finset.univ (fun σ => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, A (σ i) i) 0,
        Finset.sum_eq_single (1 : Equiv.Perm (Fin 5))]
    · rw [Equiv.Perm.sign_one, Units.val_one, one_zsmul, hone_prod]; exact h1c.1
    · intro σ _ hσ
      have hpos : 0 < (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card := by
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hσ; refine Equiv.ext fun i => ?_
        by_contra hi
        simp only [Equiv.Perm.coe_one, id_eq] at hi
        have : i ∈ Finset.univ.filter (fun j : Fin 5 => σ j ≠ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      rw [hcoeff_zsmul, hcoeff_zero_of_moved σ 0 hpos, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hQ_eq, hcoeff_sum Finset.univ (fun σ => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, A (σ i) i) 1,
        Finset.sum_eq_single (1 : Equiv.Perm (Fin 5))]
    · rw [Equiv.Perm.sign_one, Units.val_one, one_zsmul, hone_prod, h1c.2.1]; rfl
    · intro σ _ hσ
      have hge2 : 1 < (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card := by
        have hpos : ∃ i : Fin 5, σ i ≠ i := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        rcases hpos with ⟨i, hi⟩
        have h2 : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
        exact Finset.one_lt_card.mpr ⟨i, by simp [hi], σ i, by simp [h2], hi.symm⟩
      rw [hcoeff_zsmul, hcoeff_zero_of_moved σ 1 hge2, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let swaps : Finset (Equiv.Perm (Fin 5)) :=
      (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)).image (fun p => Equiv.swap p.1 p.2)
    have h1_not_swaps : (1 : Equiv.Perm (Fin 5)) ∉ swaps := by
      simp only [swaps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨⟨a, b⟩, hab, h1⟩
      have := Equiv.congr_fun h1 a
      simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at this
      exact ne_of_lt hab this.symm
    have hsum_coeff2 : Q.coeff 2 =
        (∏ i : Fin 5, A ((1 : Equiv.Perm (Fin 5)) i) i).coeff 2 +
        ∑ σ ∈ swaps, ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, A (σ i) i).coeff 2 := by
      rw [hQ_eq, hcoeff_sum Finset.univ (fun σ => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 5, A (σ i) i) 2]
      have hsub : insert (1 : Equiv.Perm (Fin 5)) swaps ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert h1_not_swaps, Equiv.Perm.sign_one, Units.val_one, one_zsmul]
      · intro σ _ hσ
        simp only [Finset.mem_insert, not_or] at hσ
        have hgt2 : 2 < (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card := by
          by_contra hle2
          push Not at hle2
          have hge2 : 2 ≤ (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card := by
            have hpos : ∃ i : Fin 5, σ i ≠ i := by
              by_contra hall; push Not at hall; exact hσ.1 (Equiv.ext hall)
            rcases hpos with ⟨i, hi⟩
            have h2 : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
            exact Finset.one_lt_card.mpr ⟨i, by simp [hi], σ i, by simp [h2], hi.symm⟩
          have heq2 : (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i)).card = 2 := by omega
          rcases Finset.card_eq_two.mp heq2 with ⟨a, b, hab, hset⟩
          have ha_mem : a ∈ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i) := by rw [hset]; simp
          have hb_mem : b ∈ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i) := by rw [hset]; simp
          have ha : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
          have hb : σ b ≠ b := (Finset.mem_filter.mp hb_mem).2
          have hσa : σ a = b := by
            have hmem : σ a ∈ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha (σ.injective h)⟩
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact absurd h ha
            · exact h
          have hσb : σ b = a := by
            have hmem : σ b ∈ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hb (σ.injective h)⟩
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact h
            · exact absurd h hb
          have hσ_eq : σ = Equiv.swap a b := by
            ext c
            by_cases hca : c = a
            · subst hca; simp [hσa]
            · by_cases hcb : c = b
              · subst hcb; simp [hσb]
              · have hc_not : c ∉ Finset.univ.filter (fun i : Fin 5 => σ i ≠ i) := by
                  rw [hset]; simp [hca, hcb]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc_not
                rw [hc_not, Equiv.swap_apply_of_ne_of_ne hca hcb]
          apply hσ.2
          simp only [swaps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), hlt, hσ_eq.symm⟩
          · exact ⟨(b, a), hgt, by rw [Equiv.swap_comm, hσ_eq]⟩
        rw [hcoeff_zsmul, hcoeff_zero_of_moved σ 2 hgt2, smul_zero]
    have hswap_inj : Set.InjOn (fun p : Fin 5 × Fin 5 => Equiv.swap p.1 p.2)
        (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2) : Set (Fin 5 × Fin 5)) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hne1 : a₁ ≠ b₁ := ne_of_lt h₁
      have hne2 : a₂ ≠ b₂ := ne_of_lt h₂
      have ha1 := Equiv.congr_fun heq a₁
      simp only [Equiv.swap_apply_left] at ha1
      by_cases h12 : a₁ = a₂
      · subst h12; simp only [Equiv.swap_apply_left] at ha1; exact Prod.ext rfl ha1
      · by_cases h1b : a₁ = b₂
        · subst h1b; simp only [Equiv.swap_apply_right] at ha1; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h12 h1b] at ha1; exact absurd ha1 hne1.symm
    have hswap_val : ∀ p : Fin 5 × Fin 5, p.1 < p.2 →
        ((Equiv.Perm.sign (Equiv.swap p.1 p.2) : ℤ) •
          ∏ i : Fin 5, A ((Equiv.swap p.1 p.2) i) i).coeff 2 = -(M p.2 p.1 * M p.1 p.2) := by
      intro ⟨a, b⟩ hab
      dsimp only at hab ⊢
      have hne : a ≠ b := ne_of_lt hab
      rw [Equiv.Perm.sign_swap hne, hcoeff_zsmul]
      simp only [Units.val_neg, Units.val_one, neg_one_zsmul]
      congr 1
      exact swap_prod_coeff2 M A (fun i j => by by_cases h : i = j <;> simp [A, h]) a b hne
    rw [hsum_coeff2, hone_prod, Finset.sum_image hswap_inj]
    have hswaps_sum : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2),
        ((Equiv.Perm.sign (Equiv.swap p.1 p.2) : ℤ) •
          ∏ i : Fin 5, A ((Equiv.swap p.1 p.2) i) i).coeff 2 =
        - ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), M p.2 p.1 * M p.1 p.2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hswap_val p hp
    rw [hswaps_sum, mul_add, h1c.2.2]
    have htr2 : (M * M).trace = ∑ i : Fin 5, M i i ^ 2 +
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), M p.2 p.1 * M p.1 p.2 := by
      have h1 : (M * M).trace = ∑ p : Fin 5 × Fin 5, M p.1 p.2 * M p.2 p.1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [h1]
      have hsplit : (Finset.univ : Finset (Fin 5 × Fin 5)) =
          Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 = p.2) ∪
          (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2) ∪
           Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1)) := by
        ext ⟨a, b⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 = p.2))
          (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2) ∪
           Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
        rcases h2 with h | h <;> omega
      have hd2 : Disjoint (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2))
          (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
      have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 = p.2), M p.1 p.2 * M p.2 p.1 =
          ∑ i : Fin 5, M i i ^ 2 := by
        have himg : Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 = p.2) =
            Finset.univ.image (fun i : Fin 5 => (i, i)) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨a, Prod.ext rfl h⟩, fun ⟨i, hi⟩ => by cases hi; rfl⟩
        rw [himg, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1), M p.1 p.2 * M p.2 p.1 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), M p.2 p.1 * M p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ⟨a, b⟩ h; exact ⟨(b, a), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h, rfl⟩
        · intro ⟨a, b⟩ _; rfl
      have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), M p.1 p.2 * M p.2 p.1 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), M p.2 p.1 * M p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hdiag, hlt, hgt]; ring
    have htr1 : M.trace = ∑ i : Fin 5, M i i := rfl
    rw [htr2, ← htr1]; ring

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ih => simp [Finset.sum_cons]

/-- If `det(1 + t • M) = ∑ f ∈ s, w f * ∏ i, (1 + t * a f i)` for all `t : ℂ`,
then `M.trace = ∑ f ∈ s, w f * ∑ i, a f i` and
`M.trace ^ 2 - (M * M).trace = ∑ f ∈ s, w f * ((∑ i, a f i) ^ 2 - ∑ i, a f i ^ 2)`. -/
lemma det_one_add_eval_coeffs {ι : Type*} (s : Finset ι)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (w : ι → ℂ) (a : ι → Fin 5 → ℂ)
    (heval : ∀ t : ℂ, Matrix.det (1 + t • M) =
      ∑ f ∈ s, w f * ∏ i : Fin 5, (1 + t * a f i)) :
    M.trace = ∑ f ∈ s, w f * ∑ i : Fin 5, a f i ∧
    M.trace ^ 2 - (M * M).trace =
      ∑ f ∈ s, w f * ((∑ i : Fin 5, a f i) ^ 2 - ∑ i : Fin 5, a f i ^ 2) := by
  have hpoly : detOneAddX M =
      ∑ f ∈ s, Polynomial.C (w f) * ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (a f i)) := by
    unfold detOneAddX
    apply Polynomial.funext
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, map_sum]
    have hL : (Polynomial.evalRingHom t).mapMatrix
          (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j))) =
        1 + t • M := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_add, Polynomial.coe_evalRingHom]
      by_cases hij : i = j <;> simp [hij] <;> ring
    rw [hL, heval t]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  have hdet := det_one_add_X_smul_coeffs M
  constructor
  · rw [← hdet.2.1, hpoly, poly_sum_coeff]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Polynomial.coeff_C_mul, (prod_one_add_X_coeffs (a f)).2.1]
  · rw [← hdet.2.2, hpoly, poly_sum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Polynomial.coeff_C_mul, ← mul_assoc, mul_comm (2 : ℂ), mul_assoc,
      (prod_one_add_X_coeffs (a f)).2.2]

/-- Extract a `16 × 5` isometry `V` with `Vᴴ * V = 1` and `V * Vᴴ = P` for any rank-5 projector `P`. -/
lemma rank5_projector_isometry (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    ∃ V : Matrix Q4 (Fin 5) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  have hHerm : P.IsHermitian := hPH
  let U : Matrix Q4 Q4 ℂ := (hHerm.eigenvectorUnitary : Matrix Q4 Q4 ℂ)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hspec : P = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hHerm.spectral_theorem
  have heig01 : ∀ i : Q4, hHerm.eigenvalues i = 0 ∨ hHerm.eigenvalues i = 1 := by
    intro i
    have hD2 : Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) *
        Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) =
        Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) := by
      have h1 : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hP2]
      rw [hspec] at h1
      have hL : Uᴴ * (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ)) * U =
          Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) *
          Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) := by
        calc Uᴴ * (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ)) * U
            = (Uᴴ * U) * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU_left, one_mul, mul_one, mul_one]
      have hR : Uᴴ * (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ) * U =
          Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) := by
        calc Uᴴ * (U * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU_left, one_mul, mul_one]
      rw [hL, hR] at h1; exact h1
    have hi := congr_fun (congr_fun hD2 i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hre := congrArg Complex.re hi
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have : hHerm.eigenvalues i * (hHerm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let S : Finset Q4 := Finset.univ.filter (fun i : Q4 => hHerm.eigenvalues i = 1)
  have hScard : S.card = 5 := by
    have htr : P.trace = ∑ i : Q4, (hHerm.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hU_left, one_mul, Matrix.trace_diagonal]
    rw [hP5] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    have hsum : ∑ i : Q4, hHerm.eigenvalues i = (S.card : ℝ) := by
      have : ∀ i : Q4, hHerm.eigenvalues i = if i ∈ S then 1 else 0 := fun i => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases heig01 i with h | h <;> simp [h]
      simp_rw [this]; simp
    rw [hsum] at hre
    have h5 : (5 : ℝ) = (S.card : ℝ) := by simpa using hre
    exact_mod_cast h5.symm
  let eS : Fin 5 ≃ {i : Q4 // i ∈ S} := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let V : Matrix Q4 (Fin 5) ℂ := fun x j => U x (eS j).1
  refine ⟨V, ?_, ?_⟩
  · ext a b
    have h := congr_fun (congr_fun hU_left (eS a).1) (eS b).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
    convert h using 1
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (eS a).1 ≠ (eS b).1 := fun heq => hab (eS.injective (Subtype.ext heq))
      simp [hab, hne]
  · rw [hspec]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    have hR : ∑ k : Q4, (∑ j : Q4, U x j * if j = k then (hHerm.eigenvalues j : ℂ) else 0) * star (U y k) =
        ∑ k ∈ S, U x k * star (U y k) := by
      have h1 : ∀ k : Q4, (∑ j : Q4, U x j * if j = k then (hHerm.eigenvalues j : ℂ) else 0) * star (U y k) =
          if k ∈ S then U x k * star (U y k) else 0 := fun k => by
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases heig01 k with h | h <;> simp [h]
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [h1]; simp
    rw [hR]
    symm
    calc ∑ k ∈ S, U x k * star (U y k)
        = ∑ k : {i : Q4 // i ∈ S}, U x k.1 * star (U y k.1) := (Finset.sum_coe_sort S _).symm
      _ = ∑ j : Fin 5, U x (eS j).1 * star (U y (eS j).1) :=
            (Fintype.sum_equiv eS (fun j => U x (eS j).1 * star (U y (eS j).1))
              (fun k => U x k.1 * star (U y k.1)) (fun _ => rfl)).symm

end IsotropicZeroErrorSchmidt.SingleBitCoherence

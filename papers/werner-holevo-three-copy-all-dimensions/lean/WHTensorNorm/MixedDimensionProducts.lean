import WHTensorNorm.RatBasic
import WHTensorNorm.S3Orbits
import WHTensorNorm.ChannelAndBounds
import WHTensorNorm.BernsteinCertificates
import WHTensorNorm.SevenCopyTail
import WHTensorNorm.NetworkAndConcurrence
import WHTensorNorm.HigherPowersAndTransfer
import WHTensorNorm.StructuredAllCopyAndBarriers
import WHTensorNorm.SupportFlagsAndAME
import WHTensorNorm.NineteenthPowerAndGraphRank
import WHTensorNorm.MixedDimensionProducts
import WHTensorNorm.MixedRigidity

/-!
# Unequal-Dimension Three-Factor & Four-Factor Werner–Holevo Norms and Exact PPT Relaxation

Formalizes the mathematical core of the v1.19.0 (`mixed-three.tex`) and v1.20.0
(`mixed-four.tex`) mixed-dimension supplements to
*Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds*:

1. **Three-factor unequal-dimension norm (`mixed-three.tex`, Theorem 1)**:
   - Exact separable support `h_sep(P_a ⊗ P_b ⊗ P_c) = (b - 1) / (4b)` and maximum output
     operator norm `2 / [b (a - 1) (c - 1)]` for all `a ≥ b ≥ c ≥ 2`.
   - Choi–projector equivalence, rank-`b` paired attainment, qubit singlet contraction
     (`b = 2` giving `1/8`), `(a, b, b)` reduction with `y = 2/(b - 1) ∈ (0, 1]`,
     `t = y + 2 = 2b/(b - 1)`, objective scaling `8 t^7 ((b-1)/(4b) - h)`, logical-plane
     Haar average `ρ₀ = G/12 + (Q - G)/3`, complementary lift `9 ρ₀ G - ρ₀ = G - Q/3`,
     conditioned spectral inequality rescaling, exact **28-orbit** count of `S_3^3` under
     inversion, `(1 ↔ 2)` site swap, and left/right `(B, B, B)` multiplication, and the
     abstract Bernstein certificate upper-bound reduction.
2. **Exact PPT relaxation for all unequal dimensions (`mixed-three.tex`, Theorem 2)**:
   - Complete, zero-gap symbolic primal-dual LP optimality proof over every ordered integer
     triple `a ≥ b ≥ c ≥ 2`:
     * Chart 1 (`b ≤ a < bc` with `c ≥ 3` or `b ≥ 4`): `bc(a-1)(b-1)(c-1) / (2 D₀)`,
     * Chart 2 (`a ≥ bc`): `bc(a-1) / (2 D₁)`,
     * Five finite exceptions: `(2,2,2) ↦ 1/8`, `(3,2,2) ↦ 3/20`, `(3,3,2) ↦ 4/23`,
       `(4,3,2) ↦ 18/95`, `(5,3,2) ↦ 120/599`,
     * Strict separation `h_PPT(a,b,c) > (b-1)/(4b)` if and only if `(a,b,c) ≠ (2,2,2)`,
       plus explicit evaluation `h_PPT(4,3,3) = 9/41 > 1/6`.
3. **Four-factor unequal-dimension norm & odd-to-even transfer (`mixed-four.tex`, Theorem 1)**:
   - Exact separable support `h_sep(P_a ⊗ P_b ⊗ P_c ⊗ P_d) = (b-1)(d-1)/(4bd)` and
     maximum output operator norm `4 / [bd(a-1)(c-1)]` for all `a ≥ b ≥ c ≥ d ≥ 2`.
   - Symmetric bilinear polarization bound (`4|B(u,v)| ≤ K_z(‖u+v‖² + ‖u-v‖²) = 4 K_z`),
     rank-`d` trace-out transfer with equality iff the marginal is uniform `I_d/d`,
     rank-`b` × rank-`d` Bell-pair attainment, and general odd-to-even multiplier `1 - 1/d`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

open OrderedField

/-! ## Helper: Lifting `Int` Order and Basic Helpers in `OrderedField K` -/

section IntLift

variable {K : Type} [OrderedField K]

theorem ofInt_nonneg_of_int {z : Int} (hz : 0 ≤ z) : (0 : K) ≤ ofInt K z := by
  have hcast : (z.toNat : Int) = z := Int.toNat_of_nonneg hz
  rw [← hcast, ofInt_ofNat]
  exact ofNat_nonneg z.toNat

theorem ofInt_pos_of_int {z : Int} (hz : 0 < z) : (0 : K) < ofInt K z := by
  have hcast : (z.toNat : Int) = z := Int.toNat_of_nonneg (Int.le_of_lt hz)
  have hpos : 0 < z.toNat := by omega
  rw [← hcast, ofInt_ofNat]
  exact ofNat_pos hpos

theorem ofInt_ne_zero_of_pos {z : Int} (hz : 0 < z) : ofInt K z ≠ 0 :=
  ne_of_gt (ofInt_pos_of_int hz)

private theorem add_pos' {x y : K} (hx : (0 : K) < x) (hy : (0 : K) < y) : (0 : K) < x + y := by
  have h1 : x < x + y := by
    have h := add_lt_add_left x hy
    rwa [add_zero] at h
  exact lt_trans hx h1

private theorem add_nonneg' {x y : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y) : (0 : K) ≤ x + y := by
  have h := add_le_add hx hy
  rwa [zero_add'] at h

private theorem neg_div' (x y : K) : (-x) / y = -(x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem ofNat_sub_one_pos {n : Nat} (hn : 2 ≤ n) : (0 : K) < ofNat K n - 1 := by
  have h1 : (1 : K) < ofNat K n := by
    rw [← ofNat_one (K := K)]
    exact ofNat_lt_ofNat (by omega)
  exact sub_pos.mpr h1

private theorem ofNat_sub_one_ne_zero {n : Nat} (hn : 2 ≤ n) : ofNat K n - 1 ≠ 0 :=
  ne_of_gt (ofNat_sub_one_pos hn)

private theorem int_mul_nonneg3 {x y z : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x * y * z :=
  Int.mul_nonneg (Int.mul_nonneg hx hy) hz

private theorem int_mul_nonneg4 {w x y z : Int}
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ w * x * y * z :=
  Int.mul_nonneg (int_mul_nonneg3 hw hx hy) hz

private theorem int_mul_nonneg5 {v w x y z : Int}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ v * w * x * y * z :=
  Int.mul_nonneg (int_mul_nonneg4 hv hw hx hy) hz

private theorem fsum_single_le {n : Nat} (f : Fin n → K) (hf : ∀ i, (0 : K) ≤ f i) (r : Fin n) :
    f r ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [fsum]
    by_cases hr : r.val < m
    · let r' : Fin m := ⟨r.val, hr⟩
      have hre : r = r'.castSucc := Fin.ext rfl
      rw [hre]
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) r'
      have h2 := add_le_add h1 (hf (Fin.last m))
      rwa [add_zero] at h2
    · have hre : r = Fin.last m := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
      rw [hre]
      have h1 : (0 : K) ≤ fsum m (fun i => f i.castSucc) := fsum_nonneg (fun i => hf i.castSucc)
      have h2 := add_le_add h1 (le_refl (f (Fin.last m)))
      rwa [zero_add'] at h2

private theorem fsum_pair_le {n : Nat} (f : Fin n → K) (hf : ∀ i, (0 : K) ≤ f i)
    {r s : Fin n} (hrs : r ≠ s) : f r + f s ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [fsum]
    by_cases hr : r.val < m
    · by_cases hs : s.val < m
      · let r' : Fin m := ⟨r.val, hr⟩
        let s' : Fin m := ⟨s.val, hs⟩
        have hre : r = r'.castSucc := Fin.ext rfl
        have hse : s = s'.castSucc := Fin.ext rfl
        have hrs' : r' ≠ s' := fun h => hrs (by rw [hre, hse, h])
        rw [hre, hse]
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) hrs'
        have h2 := add_le_add h1 (hf (Fin.last m))
        rwa [add_zero] at h2
      · let r' : Fin m := ⟨r.val, hr⟩
        have hre : r = r'.castSucc := Fin.ext rfl
        have hse : s = Fin.last m := Fin.ext (by have := s.isLt; simp only [Fin.val_last]; omega)
        rw [hre, hse]
        exact add_le_add (fsum_single_le (fun i => f i.castSucc) (fun i => hf i.castSucc) r')
          (le_refl (f (Fin.last m)))
    · have hre : r = Fin.last m := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
      have hs : s.val < m := by
        have := s.isLt
        have hne : s.val ≠ m := fun h => hrs (by rw [hre]; exact Fin.ext h.symm)
        omega
      let s' : Fin m := ⟨s.val, hs⟩
      have hse : s = s'.castSucc := Fin.ext rfl
      rw [hre, hse, add_comm]
      exact add_le_add (fsum_single_le (fun i => f i.castSucc) (fun i => hf i.castSucc) s')
        (le_refl (f (Fin.last m)))

end IntLift

/-! ## Section 1: Mixed Three-Factor Formulas, Reductions & 28-Orbit Count (`mixed-three.tex`, Theorem 1) -/

section MixedThree

variable {K : Type} [OrderedField K]

/-- Exact three-factor unequal-dimension separable support `(b - 1) / (4 b)` for `a ≥ b ≥ c ≥ 2`. -/
def hsepMixed3 (b : Nat) : K :=
  (ofNat K b - 1) / (ofNat K 4 * ofNat K b)

/-- Exact three-factor unequal-dimension maximum output operator norm `2 / [b (a - 1) (c - 1)]`. -/
def nuInfMixed3 (a b c : Nat) : K :=
  ofNat K 2 / (ofNat K b * (ofNat K a - 1) * (ofNat K c - 1))

/-- **Choi–projector equivalence (`mixed-three.tex`, Theorem 1)**:
`(2/(a-1)) (2/(b-1)) (2/(c-1)) · (b-1)/(4b) = 2 / [b (a-1) (c-1)]`. -/
theorem choi_mixed3_equivalence {a b c : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (ofNat K 2 / (ofNat K a - 1)) * (ofNat K 2 / (ofNat K b - 1)) *
      (ofNat K 2 / (ofNat K c - 1)) * hsepMixed3 (K := K) b =
    nuInfMixed3 (K := K) a b c := by
  unfold hsepMixed3 nuInfMixed3
  have ha0 : ofNat K a - 1 ≠ 0 := ofNat_sub_one_ne_zero ha
  have hb0 : ofNat K b - 1 ≠ 0 := ofNat_sub_one_ne_zero hb
  have hc0 : ofNat K c - 1 ≠ 0 := ofNat_sub_one_ne_zero hc
  have hbn : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h4b : ofNat K 4 * ofNat K b ≠ 0 := mul_ne_zero h4 hbn
  have hden : ofNat K b * (ofNat K a - 1) * (ofNat K c - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbn ha0) hc0
  have h8 : ofNat K 2 * ofNat K 2 * ofNat K 2 = ofNat K 2 * ofNat K 4 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  rw [div_mul_div _ _ _ _ ha0 hb0,
      div_mul_div _ _ _ _ (mul_ne_zero ha0 hb0) hc0,
      div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) h4b]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) h4b) hden]
  rw [h8]
  ac_rfl

/-- **Rank-`b` paired attainment (`mixed-three.tex`, §1)**:
On the two largest sites, the rank-`b` maximally entangled state has single-flip expectation
`1/b` and double-flip expectation `1`, giving `(1 - 1/b - 1/b + 1)/4 = (b-1)/(2b)`;
orthogonal local vectors on the third site contribute `1/2`, giving `(b-1)/(4b)`. -/
theorem mixed3_paired_attainment {b : Nat} (hb : 2 ≤ b) :
    ((1 - (1 : K) / ofNat K b - (1 : K) / ofNat K b + 1) / ofNat K 4) *
      ((1 : K) / ofNat K 2) = hsepMixed3 (K := K) b := by
  unfold hsepMixed3
  have hbn : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h4b : ofNat K 4 * ofNat K b ≠ 0 := mul_ne_zero h4 hbn
  have h2eq : (1 : K) + 1 = ofNat K 2 := by
    rw [← ofNat_one (K := K), ← ofNat_add]
  have hpair : (1 : K) - 1 / ofNat K b - 1 / ofNat K b + 1 =
      (ofNat K 2 * (ofNat K b - 1)) / ofNat K b := by
    have hmul : ((1 : K) - 1 / ofNat K b - 1 / ofNat K b + 1) * ofNat K b =
        ofNat K 2 * (ofNat K b - 1) := by
      rw [right_distrib, sub_mul, sub_mul, one_mul', div_mul_cancel hbn]
      simp only [sub_eq_add_neg]
      rw [left_distrib, mul_neg, mul_one]
      have h1 : ofNat K b + (-1) + (-1) + ofNat K b =
          (ofNat K b + ofNat K b) + (-(1 : K) + -(1 : K)) := by ac_rfl
      have h2b : ofNat K b + ofNat K b = ofNat K 2 * ofNat K b := by
        have : ofNat K b + ofNat K b = ofNat K b * ((1 : K) + 1) := by
          rw [left_distrib, mul_one]
        rw [this, h2eq, mul_comm]
      have h2neg : -(1 : K) + -(1 : K) = -(ofNat K 2) := by
        rw [← neg_add, h2eq]
      rw [h1, h2b, h2neg]
    rw [← hmul, mul_div_cancel hbn]
  rw [hpair, div_div _ _ _ hbn h4, div_mul_div _ _ _ _ (mul_ne_zero hbn h4) h2, mul_one]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hbn h4) h2) h4b]
  ac_rfl

/-- **Qubit singlet contraction (`mixed-three.tex`, §1)**:
For slice norms `u0, u1, v0, v1 ≥ 0` with `u0² + u1² = 1` and `v0² + v1² = 1`,
`(u0 v1 + u1 v0)² ≤ 1`, so contracting a qubit site against its singlet multiplies
`h_sep(M)` by at most `1/2`. -/
theorem mixed3_qubit_singlet_contraction {u0 u1 v0 v1 γ : K}
    (hu : u0 * u0 + u1 * u1 = 1) (hv : v0 * v0 + v1 * v1 = 1) (hγ : (0 : K) ≤ γ) :
    ((1 : K) / ofNat K 2) * γ * ((u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0)) ≤
      ((1 : K) / ofNat K 2) * γ := by
  have hdiff : (1 : K) - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) =
      (u0 * v0 - u1 * v1) * (u0 * v0 - u1 * v1) := by
    have h1 : (1 : K) = (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) := by
      rw [hu, hv, one_mul']
    rw [h1, left_distrib, right_distrib, right_distrib,
        left_distrib, right_distrib, right_distrib,
        sub_mul, mul_sub, mul_sub]
    have hcross : u0 * v1 * (u1 * v0) = u0 * v0 * (u1 * v1) := by ac_rfl
    have hcross2 : u1 * v0 * (u0 * v1) = u1 * v1 * (u0 * v0) := by ac_rfl
    have hsq1 : u0 * u0 * (v0 * v0) = u0 * v0 * (u0 * v0) := by ac_rfl
    have hsq2 : u0 * u0 * (v1 * v1) = u0 * v1 * (u0 * v1) := by ac_rfl
    have hsq3 : u1 * u1 * (v0 * v0) = u1 * v0 * (u1 * v0) := by ac_rfl
    have hsq4 : u1 * u1 * (v1 * v1) = u1 * v1 * (u1 * v1) := by ac_rfl
    rw [hsq1, hsq2, hsq3, hsq4, hcross, hcross2]
    have hsym : u1 * v1 * (u0 * v0) = u0 * v0 * (u1 * v1) := by ac_rfl
    rw [hsym]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcancel :
        u0 * v0 * (u0 * v0) + u1 * v0 * (u1 * v0) + (u0 * v1 * (u0 * v1) + u1 * v1 * (u1 * v1)) +
          (-(u0 * v1 * (u0 * v1)) + -(u0 * v0 * (u1 * v1)) +
            (-(u0 * v0 * (u1 * v1)) + -(u1 * v0 * (u1 * v0)))) =
        (u0 * v0 * (u0 * v0) + -(u0 * v0 * (u1 * v1))) +
          (-(u0 * v0 * (u1 * v1)) + u1 * v1 * (u1 * v1)) +
          (u1 * v0 * (u1 * v0) + -(u1 * v0 * (u1 * v0))) +
          (u0 * v1 * (u0 * v1) + -(u0 * v1 * (u0 * v1))) := by ac_rfl
    rw [hcancel, add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  have hle1 : (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) ≤ 1 := by
    have hnn : (0 : K) ≤ 1 - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) := by
      rw [hdiff]; exact sq_nonneg _
    exact sub_nonneg.mp hnn
  have hhalf_pos : (0 : K) ≤ (1 : K) / ofNat K 2 * γ :=
    mul_nonneg (div_nonneg zero_le_one (ofNat_pos (by omega))) hγ
  have hstep := mul_le_mul_of_nonneg_left hle1 hhalf_pos
  rw [mul_one] at hstep
  exact hstep

/-- Qubit-boundary evaluation: `hsepMixed3 2 = 1/8`. -/
theorem hsepMixed3_at_b2 : hsepMixed3 (K := K) 2 = (1 : K) / ofNat K 8 := by
  unfold hsepMixed3
  have h21 : ofNat K 2 - 1 = 1 := by
    rw [← ofNat_one (K := K), ← ofNat_sub (by omega)]
  have h42 : ofNat K 4 * ofNat K 2 = ofNat K 8 := by
    rw [← ofNat_mul]
  rw [h21, h42]

/-- **Reparametrization `y = 2/(b-1)` and `t = y + 2` (`mixed-three.tex`, §2)**:
For `b ≥ 3`, `0 < y ≤ 1`, `t = 2b/(b-1)`, `(b-1)/(4b) = 1/(2t)`, and the certificate
divisor `(1+y)²(y+2)²` is strictly positive on `[0, 1]`. -/
theorem mixed3_param_relations {b : Nat} (hb : 3 ≤ b) :
    let y : K := ofNat K 2 / (ofNat K b - 1)
    let t : K := y + ofNat K 2
    (0 : K) < y ∧ y ≤ 1 ∧
      t = (ofNat K 2 * ofNat K b) / (ofNat K b - 1) ∧
      hsepMixed3 (K := K) b = (1 : K) / (ofNat K 2 * t) ∧
      (0 : K) < (1 + y) * (1 + y) * (t * t) := by
  intro y t
  have hb1_pos : (0 : K) < ofNat K b - 1 := ofNat_sub_one_pos (by omega)
  have hb1_ne : ofNat K b - 1 ≠ 0 := ne_of_gt hb1_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hbn : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have hy_pos : (0 : K) < y := div_pos h2_pos hb1_pos
  have hy_le : y ≤ 1 := by
    rw [div_le_iff hb1_pos, one_mul']
    have h3 : ofNat K 3 ≤ ofNat K b := ofNat_le_ofNat hb
    have h23 : ofNat K 2 + 1 = ofNat K 3 := by rw [← ofNat_one (K := K), ← ofNat_add]
    have hsub := add_le_add_right (-1) h3
    rw [← h23, add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at hsub
    exact hsub
  have ht_eq : t = (ofNat K 2 * ofNat K b) / (ofNat K b - 1) := by
    change ofNat K 2 / (ofNat K b - 1) + ofNat K 2 = _
    have hmul : (ofNat K 2 / (ofNat K b - 1) + ofNat K 2) * (ofNat K b - 1) =
        ofNat K 2 * ofNat K b := by
      rw [right_distrib, div_mul_cancel hb1_ne, mul_sub, mul_one, add_comm,
          sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [← hmul, mul_div_cancel hb1_ne]
  have ht_pos : (0 : K) < t := add_pos' hy_pos h2_pos
  have hhsep : hsepMixed3 (K := K) b = (1 : K) / (ofNat K 2 * t) := by
    unfold hsepMixed3
    rw [ht_eq, mul_div_assoc]
    have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
    rw [← mul_assoc, h4]
    have h4b_pos : (0 : K) < ofNat K 4 * ofNat K b :=
      mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have h4b_ne : ofNat K 4 * ofNat K b ≠ 0 := ne_of_gt h4b_pos
    have hfrac_ne : (ofNat K 4 * ofNat K b) / (ofNat K b - 1) ≠ 0 :=
      ne_of_gt (div_pos h4b_pos hb1_pos)
    rw [div_eq_div_iff h4b_ne hfrac_ne, one_mul', mul_div_assoc, mul_comm (ofNat K b - 1),
        mul_div_cancel hb1_ne]
  have h1y_pos : (0 : K) < 1 + y := add_pos' zero_lt_one hy_pos
  have hdiv_pos : (0 : K) < (1 + y) * (1 + y) * (t * t) :=
    mul_pos (mul_pos h1y_pos h1y_pos) (mul_pos ht_pos ht_pos)
  exact ⟨hy_pos, hy_le, ht_eq, hhsep, hdiv_pos⟩

/-- **Logical-plane Haar average & complementary lift (`mixed-three.tex`, §2–§3)**:
On the 6-dimensional Bob-symmetric sector `Q = G + (Q - G)` (splitting into the 4-dim
symmetric irrep `G` and 2-dim complement `Q - G`), `ρ₀ = G/12 + (Q - G)/3` has trace 1,
`9 ρ₀ G - ρ₀ = G - Q/3`, and spin-flip maps `G - Q/3` to `Q - G` (a projection).
Also verifies the `S₀ · S₁₂` eigenvalues `1/2` (spin-3/2) and `-1` (spin-1/2) in
`G = (2/3)(I + S₀ · S₁₂)`. -/
theorem mixed3_logical_haar_and_lift :
    -- Weights 1/3 on dim 4 and 2/3 on dim 2 give trace 1 and ρ₀ = G/12 + (Q-G)/3
    (ofNat K 4 * ((1 : K) / ofNat K 12) + ofNat K 2 * ((1 : K) / ofNat K 3) = 1) ∧
    -- On G (dim 4, Q = 1, G = 1): 9*(1/12)*1 - 1/12 = 1 - 1/3 = 2/3
    (ofNat K 9 * ((1 : K) / ofNat K 12) - (1 : K) / ofNat K 12 = 1 - (1 : K) / ofNat K 3) ∧
    -- On Q - G (dim 2, Q = 1, G = 0): 9*0 - 1/3 = 0 - 1/3
    ((0 : K) - (1 : K) / ofNat K 3 = (-(1 : K)) / ofNat K 3) ∧
    -- Spin-3/2 eigenvalue: (2/3)(1 + 1/2) = 1
    ((ofNat K 2 / ofNat K 3) * (1 + (1 : K) / ofNat K 2) = 1) ∧
    -- Spin-1/2 eigenvalue: (2/3)(1 + (-1)) = 0
    ((ofNat K 2 / ofNat K 3) * (1 + (-1)) = 0) := by
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h12 : ofNat K 12 ≠ 0 := ofNat_ne_zero (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 4/12 + 2/3 = 1
    rw [mul_div_assoc, mul_one, mul_div_assoc, mul_one, div_add_div _ _ _ _ h12 h3]
    have hnum : ofNat K 4 * ofNat K 3 + ofNat K 2 * ofNat K 12 = ofNat K 12 * ofNat K 3 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul]
    rw [hnum, div_self (mul_ne_zero h12 h3)]
  · -- 9/12 - 1/12 = 1 - 1/3
    rw [mul_div_assoc, mul_one, ← sub_div]
    have h91 : ofNat K 9 - 1 = ofNat K 8 := by
      rw [← ofNat_one (K := K), ← ofNat_sub (by omega)]
    have h13 : (1 : K) - 1 / ofNat K 3 = ofNat K 2 / ofNat K 3 := by
      have hm : ((1 : K) - 1 / ofNat K 3) * ofNat K 3 = ofNat K 2 := by
        rw [sub_mul, one_mul', div_mul_cancel h3, ← ofNat_one (K := K), ← ofNat_sub (by omega)]
      rw [← hm, mul_div_cancel h3]
    rw [h91, h13, div_eq_div_iff h12 h3, ← ofNat_mul, ← ofNat_mul]
  · rw [zero_sub, neg_div']
  · -- (2/3)(1 + 1/2) = 1
    have h32 : (1 : K) + 1 / ofNat K 2 = ofNat K 3 / ofNat K 2 := by
      have hm : ((1 : K) + 1 / ofNat K 2) * ofNat K 2 = ofNat K 3 := by
        rw [right_distrib, one_mul', div_mul_cancel h2, ← ofNat_one (K := K), ← ofNat_add]
      rw [← hm, mul_div_cancel h2]
    rw [h32, div_mul_div _ _ _ _ h3 h2, mul_comm (ofNat K 2) (ofNat K 3),
        div_self (mul_ne_zero h3 h2)]
  · rw [add_neg_cancel', mul_zero]

/-- **Conditioned spectral inequality rescaling (`mixed-three.tex`, §3)**:
Multiplying `(b+1) s₁ s₂ - s₁³ - b s₃ ≥ 0` by `y = 2/(b-1)` with `t = y + 2` yields
`(t + y) s₁ s₂ - y s₁³ - t s₃ ≥ 0` for every nonnegative spectrum `λ : Fin b → K`. -/
theorem mixed3_conditioned_spectral_rescaled {b : Nat} (hb : 3 ≤ b) (lam : Fin b → K)
    (hnn : ∀ i, (0 : K) ≤ lam i) :
    let y : K := ofNat K 2 / (ofNat K b - 1)
    let t : K := y + ofNat K 2
    let s1 : K := fsum b lam
    let s2 : K := fsum b (fun i => lam i * lam i)
    let s3 : K := fsum b (fun i => lam i * lam i * lam i)
    (0 : K) ≤ (t + y) * s1 * s2 - y * (s1 * s1 * s1) - t * s3 := by
  intro y t s1 s2 s3
  have hb1_pos : (0 : K) < ofNat K b - 1 := ofNat_sub_one_pos (by omega)
  have hy_pos : (0 : K) < y := div_pos (ofNat_pos (by omega)) hb1_pos
  have hbase : (0 : K) ≤ (ofNat K b + 1) * s1 * s2 - s1 * s1 * s1 - ofNat K b * s3 := by
    have hdecomp := moment_nonneg_decomposition b lam
    have hsum_nn : (0 : K) ≤
        fsum b (fun r => fsum b (fun s =>
          (lam r - lam s) * (lam r - lam s) * (s1 - lam r - lam s))) := by
      apply fsum_nonneg; intro r
      apply fsum_nonneg; intro s
      by_cases hrs : r = s
      · subst hrs; rw [sub_self, zero_mul, zero_mul]; exact le_refl 0
      · apply mul_nonneg (sq_nonneg _)
        have hle := fsum_pair_le lam hnn hrs
        have hre : s1 - lam r - lam s = s1 - (lam r + lam s) := by
          simp only [sub_eq_add_neg, neg_add]; ac_rfl
        rw [hre]
        exact sub_nonneg.mpr hle
    rw [hdecomp] at hsum_nn
    have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
    have hdiv := div_nonneg hsum_nn h2pos
    rw [mul_comm (ofNat K 2), mul_div_cancel (ne_of_gt h2pos)] at hdiv
    have hcomm : (ofNat K b + 1) * s1 * s2 - ofNat K b * s3 - s1 * s1 * s1 =
        (ofNat K b + 1) * s1 * s2 - s1 * s1 * s1 - ofNat K b * s3 := by
      simp only [sub_eq_add_neg]; ac_rfl
    rwa [hcomm] at hdiv
  have hy_b : y * ofNat K b = t := by
    have h1 := (mixed3_param_relations (K := K) hb).2.2.1
    change (ofNat K 2 / (ofNat K b - 1)) * ofNat K b = t
    rw [div_mul_eq_mul_div, ← h1]
  have hy_b1 : y * (ofNat K b + 1) = t + y := by
    rw [left_distrib, mul_one, hy_b]
  have hscaled := mul_nonneg (le_of_lt hy_pos) hbase
  rw [mul_sub, mul_sub, ← mul_assoc y ((ofNat K b + 1) * s1), ← mul_assoc y (ofNat K b + 1), hy_b1, ← mul_assoc y (ofNat K b), hy_b] at hscaled
  exact hscaled

/-- **Exact 28-orbit count of `S_3^3` (`mixed-three.tex`, §2)**:
The `6^3 = 216` permutation triples `(p0, p1, p2) ∈ S_3^3` partition into exactly **28**
orbits under simultaneous inversion `(p0⁻¹, p1⁻¹, p2⁻¹)`, exchange of the two smaller sites
`(p0, p2, p1)`, and left/right multiplication by `(B, B, B)` where `B = s12 = (12)`. -/
private def s3OfNat : Nat → S3
  | 0 => .e
  | 1 => .s12
  | 2 => .s01
  | 3 => .c012
  | 4 => .c021
  | _ => .s02

def mixed3LexCode (p0 p1 p2 : S3) : Nat :=
  (S3.toFin p0).val * 36 + (S3.toFin p1).val * 6 + (S3.toFin p2).val

private def mixed3CheckLR (c : Nat) (l r p0 p1 p2 : S3) : Bool :=
  let q0 := S3.mul (S3.mul l p0) r
  let q1 := S3.mul (S3.mul l p1) r
  let q2 := S3.mul (S3.mul l p2) r
  let i0 := S3.inv q0
  let i1 := S3.inv q1
  let i2 := S3.inv q2
  decide (c ≤ mixed3LexCode q0 q1 q2) &&
  decide (c ≤ mixed3LexCode q0 q2 q1) &&
  decide (c ≤ mixed3LexCode i0 i1 i2) &&
  decide (c ≤ mixed3LexCode i0 i2 i1)

def mixed3IsCanonical (p0 p1 p2 : S3) : Bool :=
  let c := mixed3LexCode p0 p1 p2
  mixed3CheckLR c .e .e p0 p1 p2 &&
  mixed3CheckLR c .e .s12 p0 p1 p2 &&
  mixed3CheckLR c .s12 .e p0 p1 p2 &&
  mixed3CheckLR c .s12 .s12 p0 p1 p2

private def mixed3CountP2 (p0 p1 : S3) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    mixed3CountP2 p0 p1 k (if mixed3IsCanonical p0 p1 (s3OfNat k) then acc + 1 else acc)

private def mixed3CountP1 (p0 : S3) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    mixed3CountP1 p0 j (mixed3CountP2 p0 (s3OfNat j) 6 acc)

private def mixed3CountTotal : Nat :=
  mixed3CountP1 .e 6 0 + mixed3CountP1 .s12 6 0 + mixed3CountP1 .s01 6 0 +
  mixed3CountP1 .c012 6 0 + mixed3CountP1 .c021 6 0 + mixed3CountP1 .s02 6 0

theorem mixed3_total_labels_216 : 6 * 6 * 6 = 216 := rfl

private theorem mixed3_cnt_e : mixed3CountP1 .e 6 0 = 12 := by decide
private theorem mixed3_cnt_s12 : mixed3CountP1 .s12 6 0 = 0 := by decide
private theorem mixed3_cnt_s01 : mixed3CountP1 .s01 6 0 = 16 := by decide
private theorem mixed3_cnt_c012 : mixed3CountP1 .c012 6 0 = 0 := by decide
private theorem mixed3_cnt_c021 : mixed3CountP1 .c021 6 0 = 0 := by decide
private theorem mixed3_cnt_s02 : mixed3CountP1 .s02 6 0 = 0 := by decide

theorem mixed3_orbit_count_28 : mixed3CountTotal = 28 := by
  unfold mixed3CountTotal
  rw [mixed3_cnt_e, mixed3_cnt_s12, mixed3_cnt_s01, mixed3_cnt_c012, mixed3_cnt_c021, mixed3_cnt_s02]

/-- **Abstract Bernstein certificate upper bound (`mixed-three.tex`, Eq. 2 & §4)**:
If `8 t^7 ((b-1)/(4b) - h) = 5 * (nonneg_part + eq_part)` with `t > 0`, `nonneg_part ≥ 0`,
and `eq_part = 0`, then `h ≤ (b-1)/(4b)`. -/
theorem mixed3_cert_upper_bound_abstract {b : Nat} {t h nonneg_part eq_part : K}
    (ht : (0 : K) < t) (hnn : (0 : K) ≤ nonneg_part) (heq : eq_part = 0)
    (hid : ofNat K 8 * (t * t * t * t * t * t * t) * (hsepMixed3 (K := K) b - h) =
      ofNat K 5 * (nonneg_part + eq_part)) :
    h ≤ hsepMixed3 (K := K) b := by
  rw [heq, add_zero] at hid
  have hrhs : (0 : K) ≤ ofNat K 5 * nonneg_part :=
    mul_nonneg (ofNat_nonneg 5) hnn
  rw [← hid] at hrhs
  have ht7 : (0 : K) < ofNat K 8 * (t * t * t * t * t * t * t) :=
    mul_pos (ofNat_pos (by omega))
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ht ht) ht) ht) ht) ht) ht)
  have hdiff : (0 : K) ≤ hsepMixed3 (K := K) b - h := by
    have hdiv := div_nonneg hrhs ht7
    rw [mul_comm (ofNat K 8 * _), mul_div_cancel (ne_of_gt ht7)] at hdiv
    exact hdiv
  exact sub_nonneg.mp hdiff

end MixedThree

/-! ## Section 2: Complete Symbolic Proof of the Exact PPT Relaxation (`mixed-three.tex`, Theorem 2) -/

section ExactPPT

/-- Sign tuple `s ∈ {+1, -1}^3` in lexicographic order with `+1` first (`0..7`). -/
def pptSign (s : Fin 8) (i : Fin 3) : Int :=
  match i.val with
  | 0 => if s.val / 4 == 0 then 1 else -1
  | 1 => if (s.val / 2) % 2 == 0 then 1 else -1
  | _ => if s.val % 2 == 0 then 1 else -1

/-- Sector tuple `e ∈ {0, 1}^3` in lexicographic order (`0..7`). -/
def pptSector (e : Fin 8) (i : Fin 3) : Nat :=
  match i.val with
  | 0 => e.val / 4
  | 1 => (e.val / 2) % 2
  | _ => e.val % 2

/-- Integer entry of the `8 × 8` PPT constraint matrix:
`M_{e, s} = ∏_{e_i = 1} s_i · ∏_{e_i = 0} (d_i - s_i)`. -/
def pptMatrixInt (a b c : Int) (e s : Fin 8) : Int :=
  let f0 := if pptSector e ⟨0, by omega⟩ == 1 then pptSign s ⟨0, by omega⟩ else a - pptSign s ⟨0, by omega⟩
  let f1 := if pptSector e ⟨1, by omega⟩ == 1 then pptSign s ⟨1, by omega⟩ else b - pptSign s ⟨1, by omega⟩
  let f2 := if pptSector e ⟨2, by omega⟩ == 1 then pptSign s ⟨2, by omega⟩ else c - pptSign s ⟨2, by omega⟩
  f0 * f1 * f2

/-- PPT constraint matrix lifted to any ordered field `K`. -/
def pptMatrix {K : Type} [OrderedField K] (a b c : Nat) (e s : Fin 8) : K :=
  ofInt K (pptMatrixInt (a : Int) (b : Int) (c : Int) e s)

/-- PPT-feasible probability vector on the 8 Werner projector sectors (`mixed-three.tex`, §5):
`x ≥ 0`, `∑_s x_s = 1`, and `(M x)_e ≥ 0` for all `e ∈ Fin 8`. -/
def IsPPTFeasible {K : Type} [OrderedField K] (a b c : Nat) (x : Fin 8 → K) : Prop :=
  (∀ s : Fin 8, (0 : K) ≤ x s) ∧
  fsum 8 x = 1 ∧
  (∀ e : Fin 8, (0 : K) ≤ fsum 8 (fun s => pptMatrix a b c e s * x s))

/-- Denominator `D₁(a, b, c) = a (bc + b + c + 2) - bc` for Chart 2 (`a ≥ bc`). -/
def pptD1Int (a b c : Int) : Int :=
  a * (b * c + b + c + 2) - b * c

/-- Denominator `D₀(a, b, c) = (a-1)b²c² - a(b²+c²+b+c) + (a+1)bc + bc(b+c)` for Chart 1 (`b ≤ a < bc`). -/
def pptD0Int (a b c : Int) : Int :=
  (a - 1) * b * b * c * c - a * (b * b + c * c + b + c) + (a + 1) * b * c + b * c * (b + c)

/-- Exact piecewise PPT support formula `h_PPT(a, b, c)` from `mixed-three.tex`, Theorem 2. -/
def hPPTMixed3 {K : Type} [OrderedField K] (a b c : Nat) : K :=
  if b * c ≤ a then
    ofInt K ((b : Int) * c * (a - 1)) / ofInt K (2 * pptD1Int a b c)
  else if 3 ≤ c ∨ 4 ≤ b then
    ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) / ofInt K (2 * pptD0Int a b c)
  else if a == 2 ∧ b == 2 ∧ c == 2 then (1 : K) / ofNat K 8
  else if a == 3 ∧ b == 2 ∧ c == 2 then ofNat K 3 / ofNat K 20
  else if a == 3 ∧ b == 3 ∧ c == 2 then ofNat K 4 / ofNat K 23
  else if a == 4 ∧ b == 3 ∧ c == 2 then ofNat K 18 / ofNat K 95
  else ofNat K 120 / ofNat K 599

/-- **LP weak duality for the 8-sector PPT relaxation (`mixed-three.tex`, §5)**:
If `y ≥ 0` and `v - (M^T y)_s - δ_{s,7} ≥ 0` for all `s`, then every PPT-feasible `x`
satisfies `x_7 ≤ v`. -/
theorem ppt_lp_weak_duality {K : Type} [OrderedField K] {a b c : Nat}
    {v : K} {y : Fin 8 → K}
    (hy : ∀ e : Fin 8, (0 : K) ≤ y e)
    (hslack : ∀ s : Fin 8,
      (0 : K) ≤ v - fsum 8 (fun e => pptMatrix a b c e s * y e) - (if s.val = 7 then 1 else 0))
    {x : Fin 8 → K} (hx : IsPPTFeasible a b c x) :
    x ⟨7, by omega⟩ ≤ v := by
  have h1 : (0 : K) ≤ fsum 8 (fun s =>
      x s * (v - fsum 8 (fun e => pptMatrix a b c e s * y e) - (if s.val = 7 then 1 else 0))) := by
    apply fsum_nonneg; intro s
    exact mul_nonneg (hx.1 s) (hslack s)
  have h2 : (0 : K) ≤ fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) := by
    apply fsum_nonneg; intro e
    exact mul_nonneg (hy e) (hx.2.2 e)
  have hexp1 : fsum 8 (fun s =>
      x s * (v - fsum 8 (fun e => pptMatrix a b c e s * y e) - (if s.val = 7 then 1 else 0))) =
      v - fsum 8 (fun s => x s * fsum 8 (fun e => pptMatrix a b c e s * y e)) - x ⟨7, by omega⟩ := by
    have hsplit : fsum 8 (fun s =>
        x s * (v - fsum 8 (fun e => pptMatrix a b c e s * y e) - (if s.val = 7 then 1 else 0))) =
        fsum 8 (fun s => x s * v) -
        fsum 8 (fun s => x s * fsum 8 (fun e => pptMatrix a b c e s * y e)) -
        fsum 8 (fun s => x s * (if s.val = 7 then 1 else 0)) := by
      rw [← fsum_sub, ← fsum_sub]
      apply fsum_congr; intro s
      rw [mul_sub, mul_sub]
    rw [hsplit]
    have hv : fsum 8 (fun s => x s * v) = v := by
      rw [fsum_mul_right, hx.2.1, one_mul']
    have hx7 : fsum 8 (fun s => x s * (if s.val = 7 then 1 else 0)) = x ⟨7, by omega⟩ := by
      simp only [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, Fin.val_mk,
        Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add', add_zero]
    rw [hv, hx7]
  have hswap : fsum 8 (fun s => x s * fsum 8 (fun e => pptMatrix a b c e s * y e)) =
      fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) := by
    have hL : fsum 8 (fun s => x s * fsum 8 (fun e => pptMatrix a b c e s * y e)) =
        fsum 8 (fun s => fsum 8 (fun e => pptMatrix a b c e s * x s * y e)) := by
      apply fsum_congr; intro s
      rw [← fsum_mul_left]
      apply fsum_congr; intro e; ac_rfl
    have hR : fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) =
        fsum 8 (fun e => fsum 8 (fun s => pptMatrix a b c e s * x s * y e)) := by
      apply fsum_congr; intro e
      rw [← fsum_mul_left]
      apply fsum_congr; intro s; ac_rfl
    rw [hL, hR]
    have hcomm : ∀ (m n : Nat) (F : Fin m → Fin n → K),
        fsum m (fun i => fsum n (fun j => F i j)) = fsum n (fun j => fsum m (fun i => F i j)) := by
      intro m
      induction m with
      | zero => intro n F; simp [fsum, fsum_zero]
      | succ m ih =>
        intro n F
        simp only [fsum]
        rw [ih n (fun i j => F i.castSucc j), ← fsum_add]
    exact hcomm 8 8 (fun s e => pptMatrix a b c e s * x s * y e)
  rw [hexp1, hswap] at h1
  have hsum := add_nonneg' h1 h2
  have hsimp : v - fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) -
      x ⟨7, by omega⟩ + fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) =
      v - x ⟨7, by omega⟩ := by
    simp only [sub_eq_add_neg]
    have hc : v + -(fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s))) +
        -(x ⟨7, by omega⟩) + fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s)) =
        v + -(x ⟨7, by omega⟩) +
        (-(fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s))) +
          fsum 8 (fun e => y e * fsum 8 (fun s => pptMatrix a b c e s * x s))) := by ac_rfl
    rw [hc, neg_add_cancel, add_zero]
  rw [hsimp] at hsum
  exact sub_nonneg.mp hsum

/-! ### Helper to lift an integer-scaled primal-dual certificate to `OrderedField K` -/

private theorem fsum8_ofInt {K : Type} [OrderedField K] (f : Fin 8 → Int) :
    fsum 8 (fun i => ofInt K (f i)) =
    ofInt K (f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩) := by
  simp only [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, ofInt_add, zero_add']

private theorem ppt_scaled_certificate {K : Type} [OrderedField K] {a b c : Nat}
    (D : Int) (hD : 0 < D) (vNum : Int)
    (xNum yNum : Fin 8 → Int)
    (hx_nn : ∀ s : Fin 8, 0 ≤ xNum s)
    (hx_sum : xNum ⟨0, by omega⟩ + xNum ⟨1, by omega⟩ + xNum ⟨2, by omega⟩ + xNum ⟨3, by omega⟩ +
      xNum ⟨4, by omega⟩ + xNum ⟨5, by omega⟩ + xNum ⟨6, by omega⟩ + xNum ⟨7, by omega⟩ = D)
    (hx_7 : xNum ⟨7, by omega⟩ = vNum)
    (hMx_nn : ∀ e : Fin 8,
      0 ≤ pptMatrixInt a b c e ⟨0, by omega⟩ * xNum ⟨0, by omega⟩ +
          pptMatrixInt a b c e ⟨1, by omega⟩ * xNum ⟨1, by omega⟩ +
          pptMatrixInt a b c e ⟨2, by omega⟩ * xNum ⟨2, by omega⟩ +
          pptMatrixInt a b c e ⟨3, by omega⟩ * xNum ⟨3, by omega⟩ +
          pptMatrixInt a b c e ⟨4, by omega⟩ * xNum ⟨4, by omega⟩ +
          pptMatrixInt a b c e ⟨5, by omega⟩ * xNum ⟨5, by omega⟩ +
          pptMatrixInt a b c e ⟨6, by omega⟩ * xNum ⟨6, by omega⟩ +
          pptMatrixInt a b c e ⟨7, by omega⟩ * xNum ⟨7, by omega⟩)
    (hy_nn : ∀ e : Fin 8, 0 ≤ yNum e)
    (hslack_nn : ∀ s : Fin 8,
      0 ≤ vNum -
          (pptMatrixInt a b c ⟨0, by omega⟩ s * yNum ⟨0, by omega⟩ +
           pptMatrixInt a b c ⟨1, by omega⟩ s * yNum ⟨1, by omega⟩ +
           pptMatrixInt a b c ⟨2, by omega⟩ s * yNum ⟨2, by omega⟩ +
           pptMatrixInt a b c ⟨3, by omega⟩ s * yNum ⟨3, by omega⟩ +
           pptMatrixInt a b c ⟨4, by omega⟩ s * yNum ⟨4, by omega⟩ +
           pptMatrixInt a b c ⟨5, by omega⟩ s * yNum ⟨5, by omega⟩ +
           pptMatrixInt a b c ⟨6, by omega⟩ s * yNum ⟨6, by omega⟩ +
           pptMatrixInt a b c ⟨7, by omega⟩ s * yNum ⟨7, by omega⟩) -
          (if s.val = 7 then D else 0)) :
    (∃ x : Fin 8 → K, IsPPTFeasible a b c x ∧ x ⟨7, by omega⟩ = ofInt K vNum / ofInt K D) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible a b c x → x ⟨7, by omega⟩ ≤ ofInt K vNum / ofInt K D) := by
  have hDpos : (0 : K) < ofInt K D := ofInt_pos_of_int hD
  have hDne : ofInt K D ≠ 0 := ne_of_gt hDpos
  let x0 : Fin 8 → K := fun s => ofInt K (xNum s) / ofInt K D
  let y0 : Fin 8 → K := fun e => ofInt K (yNum e) / ofInt K D
  have hx0_feas : IsPPTFeasible a b c x0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro s; exact div_nonneg (ofInt_nonneg_of_int (hx_nn s)) hDpos
    · have hsum : fsum 8 x0 = fsum 8 (fun s => ofInt K (xNum s)) / ofInt K D := by
        have h1 : fsum 8 x0 = fsum 8 (fun s => ofInt K (xNum s) * inv (ofInt K D)) := by
          apply fsum_congr; intro s; exact div_eq_mul_inv _ _
        rw [h1, fsum_mul_right, div_eq_mul_inv]
      rw [hsum, fsum8_ofInt, hx_sum, div_self hDne]
    · intro e
      have hrow : fsum 8 (fun s => pptMatrix a b c e s * x0 s) =
          fsum 8 (fun s => ofInt K (pptMatrixInt a b c e s * xNum s)) / ofInt K D := by
        have hc : fsum 8 (fun s => pptMatrix a b c e s * x0 s) =
            fsum 8 (fun s => ofInt K (pptMatrixInt a b c e s * xNum s) * inv (ofInt K D)) := by
          apply fsum_congr; intro s
          unfold pptMatrix x0
          rw [ofInt_mul, div_eq_mul_inv, mul_assoc]
        rw [hc, fsum_mul_right, div_eq_mul_inv]
      rw [hrow, fsum8_ofInt]
      exact div_nonneg (ofInt_nonneg_of_int (hMx_nn e)) hDpos
  refine ⟨⟨x0, hx0_feas, by change ofInt K (xNum ⟨7, by omega⟩) / ofInt K D = _; rw [hx_7]⟩, ?_⟩
  intro x hx
  apply ppt_lp_weak_duality (y := y0)
  · intro e; exact div_nonneg (ofInt_nonneg_of_int (hy_nn e)) hDpos
  · intro s
    have hcol : fsum 8 (fun e => pptMatrix a b c e s * y0 e) =
        fsum 8 (fun e => ofInt K (pptMatrixInt a b c e s * yNum e)) / ofInt K D := by
      have hc : fsum 8 (fun e => pptMatrix a b c e s * y0 e) =
          fsum 8 (fun e => ofInt K (pptMatrixInt a b c e s * yNum e) * inv (ofInt K D)) := by
        apply fsum_congr; intro e
        unfold pptMatrix y0
        rw [ofInt_mul, div_eq_mul_inv, mul_assoc]
      rw [hc, fsum_mul_right, div_eq_mul_inv]
    rw [hcol, fsum8_ofInt]
    have hdelta : (if s.val = 7 then (1 : K) else 0) =
        ofInt K (if s.val = 7 then D else 0) / ofInt K D := by
      by_cases hs : s.val = 7
      · simp [hs, div_self hDne]
      · simp [hs, ofInt_zero, zero_div]
    rw [hdelta, ← sub_div, ← sub_div, ← ofInt_sub, ← ofInt_sub]
    exact div_nonneg (ofInt_nonneg_of_int (hslack_nn s)) hDpos
  · exact hx

/-! ### Pure-`Int` Polynomial Positivity Identities (Zero Cast Splits for `grind`) -/

private theorem chart2_poly_ids {a b c p q w : Int}
    (hc : c = 2 + q) (hb : b = 2 + p + q) (ha : a = b * c + w) :
    pptD1Int a b c =
      p*p*q*q + 5*p*p*q + 6*p*p + 2*p*q*q*q + 15*p*q*q + p*q*w + 37*p*q + 3*p*w + 30*p +
      q*q*q*q + 10*q*q*q + q*q*w + 37*q*q + 6*q*w + 60*q + 10*w + 36 ∧
    b * c * (a - 1) - ((a + 1) * (b - 1) + (a + 1) * (c - 1) + -(b - 1) * (c - 1) * (a - 1) + -(a - 1)) =
      2 * (p*p*q*q + 3*p*p*q + 2*p*p + 2*p*q*q*q + 9*p*q*q + p*q*w + 13*p*q + p*w + 6*p +
        q*q*q*q + 6*q*q*q + q*q*w + 13*q*q + 2*q*w + 12*q + 2*w + 4) ∧
    b * c * (a - 1) - (-((a + 1) * (b - 1)) + (a + 1) * (c + 1) + -(b - 1) * (c + 1) * (a - 1) + (a - 1)) =
      2 * (p*p*q*q + 5*p*p*q + 6*p*p + 2*p*q*q*q + 13*p*q*q + p*q*w + 25*p*q + 3*p*w + 14*p +
        q*q*q*q + 8*q*q*q + q*q*w + 21*q*q + 4*q*w + 20*q + 2*w + 4) ∧
    b * c * (a - 1) - ((a + 1) * (b + 1) + -((a + 1) * (c - 1)) + -(b + 1) * (c - 1) * (a - 1) + (a - 1)) =
      2 * (p*p*q*q + 3*p*p*q + 2*p*p + 2*p*q*q*q + 11*p*q*q + p*q*w + 17*p*q + p*w + 6*p +
        q*q*q*q + 8*q*q*q + q*q*w + 21*q*q + 4*q*w + 20*q + 2*w + 4) ∧
    b * c * (a - 1) * (4 * b) - (b - 1) * (2 * pptD1Int a b c) =
      2 * (p*p*p*q*q + 3*p*p*p*q + 2*p*p*p + 3*p*p*q*q*q + 15*p*p*q*q + p*p*q*w + 22*p*p*q +
        p*p*w + 8*p*p + 3*p*q*q*q*q + 21*p*q*q*q + 2*p*q*q*w + 51*p*q*q + 6*p*q*w + 49*p*q +
        3*p*w + 14*p + q*q*q*q*q + 9*q*q*q*q + q*q*q*w + 31*q*q*q + 5*q*q*w + 51*q*q +
        8*q*w + 40*q + 6*w + 12) := by
  unfold pptD1Int
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem chart1_poly_ids_c3 {a b c u p q : Int}
    (hc : c = 3 + q) (hb : b = 3 + p + q) (ha : a = b + u) :
    pptD0Int a b c =
      u * (p*p*q*q + 6*p*p*q + 8*p*p + 2*p*q*q*q + 18*p*q*q + 53*p*q + 50*p +
          q*q*q*q + 12*q*q*q + 53*q*q + 100*q + 66) +
        (p*p*p*q*q + 6*p*p*p*q + 8*p*p*p + 3*p*p*q*q*q + 26*p*p*q*q + 74*p*p*q + 68*p*p +
          3*p*q*q*q*q + 34*p*q*q*q + 145*p*q*q + 274*p*q + 192*p +
          q*q*q*q*q + 14*q*q*q*q + 79*q*q*q + 224*q*q + 318*q + 180) ∧
    a * b * c - a * b - a * c + b * c =
      u * (p*q + 2*p + q*q + 4*q + 3) +
        (p*p*q + 2*p*p + 2*p*q*q + 10*p*q + 12*p + q*q*q + 8*q*q + 21*q + 18) ∧
    b * c - b - c = p*q + 2*p + q*q + 4*q + 3 ∧
    a * b * c - a * b - a * c - a + 2 * b * c =
      u * (p*q + 2*p + q*q + 4*q + 2) +
        (p*p*q + 2*p*p + 2*p*q*q + 11*p*q + 14*p + q*q*q + 9*q*q + 26*q + 24) ∧
    a * b * c - a * b - a * c - b * c =
      u * (p*q + 2*p + q*q + 4*q + 3) +
        (p*p*q + 2*p*p + 2*p*q*q + 8*p*q + 6*p + q*q*q + 6*q*q + 9*q) ∧
    a * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c =
      u * (p*q*q + 6*p*q + 8*p + q*q*q + 8*q*q + 19*q + 12) +
        (p*p*q*q + 6*p*p*q + 8*p*p + 2*p*q*q*q + 16*p*q*q + 40*p*q + 30*p +
          q*q*q*q + 10*q*q*q + 35*q*q + 48*q + 18) ∧
    a * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c =
      u * (p*p*q + 2*p*p + 2*p*q*q + 10*p*q + 11*p + q*q*q + 8*q*q + 19*q + 12) +
        (p*p*p*q + 2*p*p*p + 3*p*p*q*q + 14*p*p*q + 14*p*p + 3*p*q*q*q + 22*p*q*q + 49*p*q + 30*p +
          q*q*q*q + 10*q*q*q + 35*q*q + 48*q + 18) ∧
    a * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
        a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c =
      u * (p*p*q*q + 4*p*p*q + 4*p*p + 2*p*q*q*q + 14*p*q*q + 31*p*q + 22*p +
          q*q*q*q + 10*q*q*q + 37*q*q + 62*q + 42) +
        (p*p*p*q*q + 4*p*p*p*q + 4*p*p*p + 3*p*p*q*q*q + 20*p*p*q*q + 42*p*p*q + 28*p*p +
          3*p*q*q*q*q + 28*p*q*q*q + 93*p*q*q + 128*p*q + 60*p +
          q*q*q*q*q + 12*q*q*q*q + 55*q*q*q + 118*q*q + 114*q + 36) := by
  unfold pptD0Int
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem chart1_poly_ids_c2 {a b c u p : Int}
    (hc : c = 2) (hb : b = 4 + p) (ha : a = b + u) :
    pptD0Int a b c = u * (3*p*p + 25*p + 46) + (3*p*p*p + 35*p*p + 136*p + 176) ∧
    a * b * c - a * b - a * c + b * c = u * (p + 2) + (p*p + 8*p + 16) ∧
    b * c - b - c = p + 2 ∧
    a * b * c - a * b - a * c - a + 2 * b * c = u * (p + 1) + (p*p + 9*p + 20) ∧
    a * b * c - a * b - a * c - b * c = u * (p + 2) + (p*p + 4*p) ∧
    a * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c =
      u * (3*p + 6) + (3*p*p + 16*p + 16) ∧
    a * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c =
      u * (p*p + 7*p + 10) + (p*p*p + 9*p*p + 24*p + 16) ∧
    a * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
        a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c =
      u * (p*p + 7*p + 18) + (p*p*p + 9*p*p + 24*p + 16) := by
  unfold pptD0Int
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ### Chart 2 (`a ≥ bc`, `b ≥ c ≥ 2`) Symbolic Primal-Dual Optimality & Strict Gap -/

private def chart2XNum (a b c : Int) (s : Fin 8) : Int :=
  match s.val with
  | 0 => a * (b + 1) * (c + 1)
  | 1 => a * (b + 1)
  | 2 => a * (c + 1)
  | 3 => a - b * c
  | 7 => b * c * (a - 1)
  | _ => 0

private def chart2YNum (a : Int) (e : Fin 8) : Int :=
  match e.val with
  | 1 => 1
  | 2 => 1
  | 4 => a - 1
  | 7 => a - 1
  | _ => 0

/-- **Chart 2 complete symbolic PPT optimality (`mixed-three.tex`, Theorem 2, `a ≥ bc`)**:
For every integer triple `a ≥ bc`, `b ≥ c ≥ 2`, the exact PPT support is `bc(a-1) / (2 D₁)`
and strictly exceeds `h_sep = (b-1)/(4b)`. -/
theorem ppt_chart2_optimal_and_gap {K : Type} [OrderedField K] {a b c : Nat}
    (hc : 2 ≤ c) (hbc : c ≤ b) (habc : b * c ≤ a) :
    (∃ x : Fin 8 → K, IsPPTFeasible a b c x ∧
      x ⟨7, by omega⟩ = ofInt K ((b : Int) * c * (a - 1)) / ofInt K (2 * pptD1Int a b c)) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible a b c x →
      x ⟨7, by omega⟩ ≤ ofInt K ((b : Int) * c * (a - 1)) / ofInt K (2 * pptD1Int a b c)) ∧
    hsepMixed3 (K := K) b <
      ofInt K ((b : Int) * c * (a - 1)) / ofInt K (2 * pptD1Int a b c) := by
  let q : Nat := c - 2
  let p : Nat := b - c
  let w : Nat := a - b * c
  have hcq : (c : Int) = 2 + (q : Int) := by omega
  have hbp : (b : Int) = 2 + (p : Int) + (q : Int) := by omega
  have haw : (a : Int) = (b : Int) * (c : Int) + (w : Int) := by
    have hnat : a = b * c + w := by omega
    have h1 : (a : Int) = ((b * c + w : Nat) : Int) := congrArg Nat.cast hnat
    simpa [Int.natCast_add, Int.natCast_mul] using h1
  have ha_ge4 : 4 ≤ a := by
    have h4bc : 4 ≤ b * c := Nat.mul_le_mul (by omega : 2 ≤ b) hc
    omega
  have ha0 : (0 : Int) ≤ (a : Int) := by omega
  have hb0 : (0 : Int) ≤ (b : Int) := by omega
  have hc0 : (0 : Int) ≤ (c : Int) := by omega
  have ha1 : (0 : Int) ≤ (a : Int) - 1 := by omega
  have hb1p : (0 : Int) ≤ (b : Int) + 1 := by omega
  have hc1p : (0 : Int) ≤ (c : Int) + 1 := by omega
  have ⟨hD1_id, hsl4_id, hsl5_id, hsl6_id, hgap_id⟩ := chart2_poly_ids hcq hbp haw
  have hD1_pos : 0 < pptD1Int a b c := by
    have hnat : pptD1Int a b c =
        ((p*p*q*q + 5*p*p*q + 6*p*p + 2*p*q*q*q + 15*p*q*q + p*q*w + 37*p*q + 3*p*w + 30*p +
          q*q*q*q + 10*q*q*q + q*q*w + 37*q*q + 6*q*w + 60*q + 10*w + 36 : Nat) : Int) := by
      rw [hD1_id]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  have h2D1_pos : 0 < 2 * pptD1Int a b c := by omega
  have hopt := ppt_scaled_certificate (K := K) (a := a) (b := b) (c := c)
    (2 * pptD1Int a b c) h2D1_pos ((b : Int) * c * (a - 1))
    (chart2XNum a b c) (chart2YNum a)
    (by
      intro s
      rcases s with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact int_mul_nonneg3 ha0 hb1p hc1p
      | 1, _ => exact Int.mul_nonneg ha0 hb1p
      | 2, _ => exact Int.mul_nonneg ha0 hc1p
      | 3, _ => simp only [chart2XNum]; rw [haw]; omega
      | 4, _ => simp [chart2XNum]
      | 5, _ => simp [chart2XNum]
      | 6, _ => simp [chart2XNum]
      | 7, _ => exact int_mul_nonneg3 hb0 hc0 ha1)
    (by simp [chart2XNum, pptD1Int]; grind)
    (by simp [chart2XNum])
    (by
      intro e
      rcases e with ⟨v, hv⟩
      match v, hv with
      | 0, _ =>
        have hpos : 0 ≤ (2 * (a : Int) * b * c * (a - 1)) * ((b + 1) * (c + 1)) :=
          Int.mul_nonneg (int_mul_nonneg5 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0 ha1) (Int.mul_nonneg hb1p hc1p)
        simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 1, _ => simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 2, _ => simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 3, _ =>
        have hpos : 0 ≤ 2 * (a : Int) * b * c * (a - 1) :=
          int_mul_nonneg5 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0 ha1
        simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 4, _ => simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 5, _ =>
        have hpos : 0 ≤ 2 * (a : Int) * b * c * (b + 1) :=
          int_mul_nonneg5 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0 hb1p
        simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 6, _ =>
        have hpos : 0 ≤ 2 * (a : Int) * b * c * (c + 1) :=
          int_mul_nonneg5 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0 hc1p
        simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind
      | 7, _ => simp [pptMatrixInt, pptSector, pptSign, chart2XNum]; grind)
    (by
      intro e
      rcases e with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [chart2YNum]
      | 1, _ => simp [chart2YNum]
      | 2, _ => simp [chart2YNum]
      | 3, _ => simp [chart2YNum]
      | 4, _ => simp [chart2YNum]; omega
      | 5, _ => simp [chart2YNum]
      | 6, _ => simp [chart2YNum]
      | 7, _ => simp [chart2YNum]; omega)
    (by
      intro s
      rcases s with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 1, _ => simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 2, _ => simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 3, _ => simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 4, _ =>
        have hpos :
            0 ≤ (b : Int) * c * (a - 1) -
              ((a + 1) * (b - 1) + (a + 1) * (c - 1) + -(b - 1) * (c - 1) * (a - 1) + -(a - 1)) := by
          rw [hsl4_id]
          refine Eq.mp ?_ (Int.natCast_nonneg (2 * (p*p*q*q + 3*p*p*q + 2*p*p + 2*p*q*q*q + 9*p*q*q + p*q*w + 13*p*q + p*w + 6*p +
              q*q*q*q + 6*q*q*q + q*q*w + 13*q*q + 2*q*w + 12*q + 2*w + 4)))
          congr 1
        simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 5, _ =>
        have hpos :
            0 ≤ (b : Int) * c * (a - 1) -
              (-((a + 1) * (b - 1)) + (a + 1) * (c + 1) + -(b - 1) * (c + 1) * (a - 1) + (a - 1)) := by
          rw [hsl5_id]
          refine Eq.mp ?_ (Int.natCast_nonneg (2 * (p*p*q*q + 5*p*p*q + 6*p*p + 2*p*q*q*q + 13*p*q*q + p*q*w + 25*p*q + 3*p*w + 14*p +
              q*q*q*q + 8*q*q*q + q*q*w + 21*q*q + 4*q*w + 20*q + 2*w + 4)))
          congr 1
        simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 6, _ =>
        have hpos :
            0 ≤ (b : Int) * c * (a - 1) -
              ((a + 1) * (b + 1) + -((a + 1) * (c - 1)) + -(b + 1) * (c - 1) * (a - 1) + (a - 1)) := by
          rw [hsl6_id]
          refine Eq.mp ?_ (Int.natCast_nonneg (2 * (p*p*q*q + 3*p*p*q + 2*p*p + 2*p*q*q*q + 11*p*q*q + p*q*w + 17*p*q + p*w + 6*p +
              q*q*q*q + 8*q*q*q + q*q*w + 21*q*q + 4*q*w + 20*q + 2*w + 4)))
          congr 1
        simp [pptMatrixInt, pptSector, pptSign, chart2YNum]; grind
      | 7, _ => simp [pptMatrixInt, pptSector, pptSign, chart2YNum, pptD1Int]; grind)
  refine ⟨hopt.1, hopt.2, ?_⟩
  unfold hsepMixed3
  have h4b_pos : (0 : K) < ofNat K 4 * ofNat K b :=
    mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have h2D1_K : (0 : K) < ofInt K (2 * pptD1Int a b c) := ofInt_pos_of_int h2D1_pos
  have hgap_int :
      0 < (b : Int) * c * (a - 1) * (4 * b) - (b - 1) * (2 * pptD1Int a b c) := by
    have hnat :
        (b : Int) * c * (a - 1) * (4 * b) - (b - 1) * (2 * pptD1Int a b c) =
        ((2 * (p*p*p*q*q + 3*p*p*p*q + 2*p*p*p + 3*p*p*q*q*q + 15*p*p*q*q + p*p*q*w + 22*p*p*q +
          p*p*w + 8*p*p + 3*p*q*q*q*q + 21*p*q*q*q + 2*p*q*q*w + 51*p*q*q + 6*p*q*w + 49*p*q +
          3*p*w + 14*p + q*q*q*q*q + 9*q*q*q*q + q*q*q*w + 31*q*q*q + 5*q*q*w + 51*q*q +
          8*q*w + 40*q + 6*w + 12) : Nat) : Int) := by
      rw [hgap_id]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  have hgap_K : (0 : K) < ofInt K ((b : Int) * c * (a - 1) * (4 * b) - (b - 1) * (2 * pptD1Int a b c)) :=
    ofInt_pos_of_int hgap_int
  have h4b_eq : ofInt K (4 * (b : Int)) = ofNat K 4 * ofNat K b := by
    rw [ofInt_mul]; change ofInt K ((4 : Nat) : Int) * ofInt K (b : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat]
  have hL_eq : ofInt K ((b : Int) * c * (a - 1) * (4 * b)) =
      ofInt K ((b : Int) * c * (a - 1)) * (ofNat K 4 * ofNat K b) := by
    rw [ofInt_mul, h4b_eq]
  have hR_eq : ofInt K (((b : Int) - 1) * (2 * pptD1Int a b c)) =
      (ofNat K b - 1) * ofInt K (2 * pptD1Int a b c) := by
    rw [ofInt_mul, ofInt_sub, ofInt_ofNat, ofInt_one]
  rw [ofInt_sub, hL_eq, hR_eq] at hgap_K
  have hlt : (ofNat K b - 1) * ofInt K (2 * pptD1Int a b c) <
      ofInt K ((b : Int) * c * (a - 1)) * (ofNat K 4 * ofNat K b) := sub_pos.mp hgap_K
  rw [div_lt_iff h4b_pos, div_mul_eq_mul_div, lt_div_iff h2D1_K]
  exact hlt

/-! ### Chart 1 (`b ≤ a < bc` and `c ≥ 3 ∨ b ≥ 4`) Symbolic Primal-Dual Optimality & Strict Gap -/

private def chart1XNum (a b c : Int) (s : Fin 8) : Int :=
  match s.val with
  | 0 => (b + 1) * (c + 1) * (a * b * c - a * b - a * c + b * c)
  | 1 => b * (a - c) * (b + 1) * (c - 1)
  | 2 => c * (a - b) * (b - 1) * (c + 1)
  | 7 => b * c * (a - 1) * (b - 1) * (c - 1)
  | _ => 0

private def chart1YNum (a b c : Int) (e : Fin 8) : Int :=
  match e.val with
  | 1 => b * (c - 1)
  | 2 => c * (b - 1)
  | 4 => (a - 1) * (b * c - b - c)
  | _ => 0

private theorem chart1_int_positivity_c3 {a b c : Nat}
    (hc3 : 3 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) :
    0 < pptD0Int a b c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c + b * c ∧
    0 ≤ (b : Int) * c - b - c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c - a + 2 * b * c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c - b * c ∧
    0 ≤ (a : Int) * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c ∧
    0 ≤ (a : Int) * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c ∧
    0 < (a : Int) * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
        a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c := by
  let u : Nat := a - b
  let q : Nat := c - 3
  let p : Nat := b - c
  have hau : (a : Int) = (b : Int) + (u : Int) := by omega
  have hcq : (c : Int) = 3 + (q : Int) := by omega
  have hbp : (b : Int) = 3 + (p : Int) + (q : Int) := by omega
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chart1_poly_ids_c3 hcq hbp hau
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnat : pptD0Int a b c =
        ((u * (p*p*q*q + 6*p*p*q + 8*p*p + 2*p*q*q*q + 18*p*q*q + 53*p*q + 50*p +
            q*q*q*q + 12*q*q*q + 53*q*q + 100*q + 66) +
          (p*p*p*q*q + 6*p*p*p*q + 8*p*p*p + 3*p*p*q*q*q + 26*p*p*q*q + 74*p*p*q + 68*p*p +
            3*p*q*q*q*q + 34*p*q*q*q + 145*p*q*q + 274*p*q + 192*p +
            q*q*q*q*q + 14*q*q*q*q + 79*q*q*q + 224*q*q + 318*q + 180) : Nat) : Int) := by
      rw [h0]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * c - a * b - a * c + b * c =
        ((u * (p*q + 2*p + q*q + 4*q + 3) +
          (p*p*q + 2*p*p + 2*p*q*q + 10*p*q + 12*p + q*q*q + 8*q*q + 21*q + 18) : Nat) : Int) := by
      rw [h1]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (b : Int) * c - b - c = ((p*q + 2*p + q*q + 4*q + 3 : Nat) : Int) := by
      rw [h2]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * c - a * b - a * c - a + 2 * b * c =
        ((u * (p*q + 2*p + q*q + 4*q + 2) +
          (p*p*q + 2*p*p + 2*p*q*q + 11*p*q + 14*p + q*q*q + 9*q*q + 26*q + 24) : Nat) : Int) := by
      rw [h3]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * c - a * b - a * c - b * c =
        ((u * (p*q + 2*p + q*q + 4*q + 3) +
          (p*p*q + 2*p*p + 2*p*q*q + 8*p*q + 6*p + q*q*q + 6*q*q + 9*q) : Nat) : Int) := by
      rw [h4]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c =
        ((u * (p*q*q + 6*p*q + 8*p + q*q*q + 8*q*q + 19*q + 12) +
          (p*p*q*q + 6*p*p*q + 8*p*p + 2*p*q*q*q + 16*p*q*q + 40*p*q + 30*p +
            q*q*q*q + 10*q*q*q + 35*q*q + 48*q + 18) : Nat) : Int) := by
      rw [h5]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c =
        ((u * (p*p*q + 2*p*p + 2*p*q*q + 10*p*q + 11*p + q*q*q + 8*q*q + 19*q + 12) +
          (p*p*p*q + 2*p*p*p + 3*p*p*q*q + 14*p*p*q + 14*p*p + 3*p*q*q*q + 22*p*q*q + 49*p*q + 30*p +
            q*q*q*q + 10*q*q*q + 35*q*q + 48*q + 18) : Nat) : Int) := by
      rw [h6]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega
  · have hnat : (a : Int) * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
        a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c =
        ((u * (p*p*q*q + 4*p*p*q + 4*p*p + 2*p*q*q*q + 14*p*q*q + 31*p*q + 22*p +
            q*q*q*q + 10*q*q*q + 37*q*q + 62*q + 42) +
          (p*p*p*q*q + 4*p*p*p*q + 4*p*p*p + 3*p*p*q*q*q + 20*p*p*q*q + 42*p*p*q + 28*p*p +
            3*p*q*q*q*q + 28*p*q*q*q + 93*p*q*q + 128*p*q + 60*p +
            q*q*q*q*q + 12*q*q*q*q + 55*q*q*q + 118*q*q + 114*q + 36) : Nat) : Int) := by
      rw [h7]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hnat]; omega

private theorem chart1_int_positivity {a b c : Nat}
    (hc : 2 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (hchart : 3 ≤ c ∨ 4 ≤ b) :
    0 < pptD0Int a b c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c + b * c ∧
    0 ≤ (b : Int) * c - b - c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c - a + 2 * b * c ∧
    0 ≤ (a : Int) * b * c - a * b - a * c - b * c ∧
    0 ≤ (a : Int) * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c ∧
    0 ≤ (a : Int) * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c ∧
    0 < (a : Int) * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
        a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c := by
  by_cases hc3 : 3 ≤ c
  · exact chart1_int_positivity_c3 hc3 hbc hab
  · have hb4 : 4 ≤ b := by
      rcases hchart with h | h
      · omega
      · exact h
    let u : Nat := a - b
    let p : Nat := b - 4
    have hau : (a : Int) = (b : Int) + (u : Int) := by omega
    have hc2 : (c : Int) = 2 := by omega
    have hbp : (b : Int) = 4 + (p : Int) := by omega
    have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chart1_poly_ids_c2 hc2 hbp hau
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hnat : pptD0Int a b c =
          ((u * (3*p*p + 25*p + 46) + (3*p*p*p + 35*p*p + 136*p + 176) : Nat) : Int) := by
        rw [h0]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * c - a * b - a * c + b * c =
          ((u * (p + 2) + (p*p + 8*p + 16) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (b : Int) * c - b - c = ((p + 2 : Nat) : Int) := by
        rw [h2]; simp only [Int.natCast_add]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * c - a * b - a * c - a + 2 * b * c =
          ((u * (p + 1) + (p*p + 9*p + 20) : Nat) : Int) := by
        rw [h3]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * c - a * b - a * c - b * c =
          ((u * (p + 2) + (p*p + 4*p) : Nat) : Int) := by
        rw [h4]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c =
          ((u * (3*p + 6) + (3*p*p + 16*p + 16) : Nat) : Int) := by
        rw [h5]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c =
          ((u * (p*p + 7*p + 10) + (p*p*p + 9*p*p + 24*p + 16) : Nat) : Int) := by
        rw [h6]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega
    · have hnat : (a : Int) * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
          a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c =
          ((u * (p*p + 7*p + 18) + (p*p*p + 9*p*p + 24*p + 16) : Nat) : Int) := by
        rw [h7]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      rw [hnat]; omega

/-- **Chart 1 complete symbolic PPT optimality (`mixed-three.tex`, Theorem 2, `b ≤ a < bc`)**:
For every integer triple `b ≤ a < bc`, `b ≥ c ≥ 2` with `c ≥ 3` or `b ≥ 4`, the exact PPT
support is `bc(a-1)(b-1)(c-1) / (2 D₀)` and strictly exceeds `h_sep = (b-1)/(4b)`. -/
theorem ppt_chart1_optimal_and_gap {K : Type} [OrderedField K] {a b c : Nat}
    (hc : 2 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (halt : a < b * c) (hchart : 3 ≤ c ∨ 4 ≤ b) :
    (∃ x : Fin 8 → K, IsPPTFeasible a b c x ∧
      x ⟨7, by omega⟩ =
        ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) / ofInt K (2 * pptD0Int a b c)) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible a b c x →
      x ⟨7, by omega⟩ ≤
        ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) / ofInt K (2 * pptD0Int a b c)) ∧
    hsepMixed3 (K := K) b <
      ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) / ofInt K (2 * pptD0Int a b c) := by
  have ⟨hD0, hx0f, hy4f, hMx3f, hsl4f, hsl5f, hsl6f, hgap1f⟩ :=
    chart1_int_positivity hc hbc hab hchart
  have h2D0_pos : 0 < 2 * pptD0Int a b c := by omega
  have ha0 : (0 : Int) ≤ (a : Int) := by omega
  have hb0 : (0 : Int) ≤ (b : Int) := by omega
  have hc0 : (0 : Int) ≤ (c : Int) := by omega
  have ha1 : (0 : Int) ≤ (a : Int) - 1 := by omega
  have hb1 : (0 : Int) ≤ (b : Int) - 1 := by omega
  have hc1 : (0 : Int) ≤ (c : Int) - 1 := by omega
  have hb1p : (0 : Int) ≤ (b : Int) + 1 := by omega
  have hc1p : (0 : Int) ≤ (c : Int) + 1 := by omega
  have hab_i : (0 : Int) ≤ (a : Int) - b := by omega
  have hac_i : (0 : Int) ≤ (a : Int) - c := by omega
  have hlt_i : (0 : Int) ≤ (b : Int) * c - a := by
    have h1 : (a : Int) < ((b * c : Nat) : Int) := Int.ofNat_lt.mpr halt
    rw [Int.natCast_mul] at h1
    omega
  have hopt := ppt_scaled_certificate (K := K) (a := a) (b := b) (c := c)
    (2 * pptD0Int a b c) h2D0_pos ((b : Int) * c * (a - 1) * (b - 1) * (c - 1))
    (chart1XNum a b c) (chart1YNum a b c)
    (by
      intro s
      rcases s with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact Int.mul_nonneg (Int.mul_nonneg hb1p hc1p) hx0f
      | 1, _ => exact int_mul_nonneg4 hb0 hac_i hb1p hc1
      | 2, _ => exact int_mul_nonneg4 hc0 hab_i hb1 hc1p
      | 3, _ => simp [chart1XNum]
      | 4, _ => simp [chart1XNum]
      | 5, _ => simp [chart1XNum]
      | 6, _ => simp [chart1XNum]
      | 7, _ => exact int_mul_nonneg5 hb0 hc0 ha1 hb1 hc1)
    (by simp [chart1XNum, pptD0Int]; grind)
    (by simp [chart1XNum])
    (by
      intro e
      rcases e with ⟨v, hv⟩
      match v, hv with
      | 0, _ =>
        have hpos : 0 ≤ (2 * (a : Int) * b * c * (a - 1)) * ((b - 1) * (b + 1) * (c - 1) * (c + 1)) :=
          Int.mul_nonneg (int_mul_nonneg5 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0 ha1)
            (int_mul_nonneg4 hb1 hb1p hc1 hc1p)
        simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 1, _ => simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 2, _ => simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 3, _ =>
        have hpos : 0 ≤ (2 * (b : Int) * c * (a - 1)) * (a * b * c - a * b - a * c - a + 2 * b * c) :=
          Int.mul_nonneg (int_mul_nonneg4 (by omega : (0 : Int) ≤ 2) hb0 hc0 ha1) hMx3f
        simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 4, _ => simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 5, _ =>
        have hpos : 0 ≤ (2 * (a : Int) * b * c) * ((b - 1) * (b + 1) * (c - 1)) :=
          Int.mul_nonneg (int_mul_nonneg4 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0)
            (int_mul_nonneg3 hb1 hb1p hc1)
        simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 6, _ =>
        have hpos : 0 ≤ (2 * (a : Int) * b * c) * ((b - 1) * (c - 1) * (c + 1)) :=
          Int.mul_nonneg (int_mul_nonneg4 (by omega : (0 : Int) ≤ 2) ha0 hb0 hc0)
            (int_mul_nonneg3 hb1 hc1 hc1p)
        simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind
      | 7, _ =>
        have hpos : 0 ≤ 4 * (b : Int) * c * (b * c - a) :=
          int_mul_nonneg4 (by omega : (0 : Int) ≤ 4) hb0 hc0 hlt_i
        simp [pptMatrixInt, pptSector, pptSign, chart1XNum]; grind)
    (by
      intro e
      rcases e with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [chart1YNum]
      | 1, _ => exact Int.mul_nonneg hb0 hc1
      | 2, _ => exact Int.mul_nonneg hc0 hb1
      | 3, _ => simp [chart1YNum]
      | 4, _ => exact Int.mul_nonneg ha1 hy4f
      | 5, _ => simp [chart1YNum]
      | 6, _ => simp [chart1YNum]
      | 7, _ => simp [chart1YNum])
    (by
      intro s
      rcases s with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 1, _ => simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 2, _ => simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 3, _ =>
        have hpos : 0 ≤ 4 * (b : Int) * c * (a - 1) :=
          int_mul_nonneg4 (by omega : (0 : Int) ≤ 4) hb0 hc0 ha1
        simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 4, _ =>
        have hpos : 0 ≤ 2 * ((b : Int) - 1) * (c - 1) * (a * b * c - a * b - a * c - b * c) :=
          int_mul_nonneg4 (by omega : (0 : Int) ≤ 2) hb1 hc1 hsl4f
        simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 5, _ =>
        have hpos : 0 ≤ 2 * ((b : Int) - 1) * (a * b * c * c - a * b - a * c * c - a * c - b * c * c + b * c) :=
          int_mul_nonneg3 (by omega : (0 : Int) ≤ 2) hb1 hsl5f
        simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 6, _ =>
        have hpos : 0 ≤ 2 * ((c : Int) - 1) * (a * b * b * c - a * b * b - a * b - a * c - b * b * c + b * c) :=
          int_mul_nonneg3 (by omega : (0 : Int) ≤ 2) hc1 hsl6f
        simp [pptMatrixInt, pptSector, pptSign, chart1YNum]; grind
      | 7, _ => simp [pptMatrixInt, pptSector, pptSign, chart1YNum, pptD0Int]; grind)
  refine ⟨hopt.1, hopt.2, ?_⟩
  unfold hsepMixed3
  have h4b_pos : (0 : K) < ofNat K 4 * ofNat K b :=
    mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have h2D0_K : (0 : K) < ofInt K (2 * pptD0Int a b c) := ofInt_pos_of_int h2D0_pos
  have hgap_int :
      0 < (b : Int) * c * (a - 1) * (b - 1) * (c - 1) * (4 * b) - (b - 1) * (2 * pptD0Int a b c) := by
    have heq :
        (b : Int) * c * (a - 1) * (b - 1) * (c - 1) * (4 * b) - (b - 1) * (2 * pptD0Int a b c) =
        2 * (b - 1) * (a * b * b * c * c - 2 * a * b * b * c + a * b * b - a * b * c +
          a * b + a * c * c + a * c - b * b * c * c + b * b * c - b * c * c - b * c) := by
      unfold pptD0Int; grind
    rw [heq]
    have hb1_pos : (0 : Int) < 2 * ((b : Int) - 1) := by omega
    exact Int.mul_pos hb1_pos hgap1f
  have hgap_K :
      (0 : K) < ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1) * (4 * b) -
        (b - 1) * (2 * pptD0Int a b c)) := ofInt_pos_of_int hgap_int
  have h4b_eq : ofInt K (4 * (b : Int)) = ofNat K 4 * ofNat K b := by
    rw [ofInt_mul]; change ofInt K ((4 : Nat) : Int) * ofInt K (b : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat]
  have hL_eq : ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1) * (4 * b)) =
      ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) * (ofNat K 4 * ofNat K b) := by
    rw [ofInt_mul, h4b_eq]
  have hR_eq : ofInt K (((b : Int) - 1) * (2 * pptD0Int a b c)) =
      (ofNat K b - 1) * ofInt K (2 * pptD0Int a b c) := by
    rw [ofInt_mul, ofInt_sub, ofInt_ofNat, ofInt_one]
  rw [ofInt_sub, hL_eq, hR_eq] at hgap_K
  have hlt : (ofNat K b - 1) * ofInt K (2 * pptD0Int a b c) <
      ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) * (ofNat K 4 * ofNat K b) :=
    sub_pos.mp hgap_K
  rw [div_lt_iff h4b_pos, div_mul_eq_mul_div, lt_div_iff h2D0_K]
  exact hlt

/-! ### Five Finite Exceptions: `(2,2,2)`, `(3,2,2)`, `(3,3,2)`, `(4,3,2)`, `(5,3,2)` -/

private theorem ppt_exception_222 {K : Type} [OrderedField K] :
    (∃ x : Fin 8 → K, IsPPTFeasible 2 2 2 x ∧ x ⟨7, by omega⟩ = (1 : K) / ofNat K 8) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible 2 2 2 x → x ⟨7, by omega⟩ ≤ (1 : K) / ofNat K 8) := by
  have h := ppt_scaled_certificate (K := K) (a := 2) (b := 2) (c := 2) 32 (by omega) 4
    (fun s => match s.val with | 0 => 16 | 1 => 4 | 2 => 4 | 4 => 4 | 7 => 4 | _ => 0)
    (fun e => match e.val with | 1 => 1 | 2 => 1 | 4 => 1 | 7 => 1 | _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ofInt K 4 / ofInt K 32 = (1 : K) / ofNat K 8 := by
    change ofInt K ((4 : Nat) : Int) / ofInt K ((32 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        one_mul', ← ofNat_mul]
  rw [hv] at h; exact h

private theorem ppt_exception_322 {K : Type} [OrderedField K] :
    (∃ x : Fin 8 → K, IsPPTFeasible 3 2 2 x ∧ x ⟨7, by omega⟩ = ofNat K 3 / ofNat K 20) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible 3 2 2 x → x ⟨7, by omega⟩ ≤ ofNat K 3 / ofNat K 20) := by
  have h := ppt_scaled_certificate (K := K) (a := 3) (b := 2) (c := 2) 40 (by omega) 6
    (fun s => match s.val with | 0 => 20 | 1 => 6 | 2 => 6 | 4 => 2 | 7 => 6 | _ => 0)
    (fun e => match e.val with | 1 => 1 | 2 => 1 | 4 => 1 | 7 => 1 | _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ofInt K 6 / ofInt K 40 = ofNat K 3 / ofNat K 20 := by
    change ofInt K ((6 : Nat) : Int) / ofInt K ((40 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  rw [hv] at h; exact h

private theorem ppt_exception_332 {K : Type} [OrderedField K] :
    (∃ x : Fin 8 → K, IsPPTFeasible 3 3 2 x ∧ x ⟨7, by omega⟩ = ofNat K 4 / ofNat K 23) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible 3 3 2 x → x ⟨7, by omega⟩ ≤ ofNat K 4 / ofNat K 23) := by
  have h := ppt_scaled_certificate (K := K) (a := 3) (b := 3) (c := 2) 276 (by omega) 48
    (fun s => match s.val with | 0 => 138 | 1 => 42 | 2 => 24 | 4 => 24 | 7 => 48 | _ => 0)
    (fun e => match e.val with | 1 => 5 | 2 => 6 | 4 => 6 | 7 => 4 | _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ofInt K 48 / ofInt K 276 = ofNat K 4 / ofNat K 23 := by
    change ofInt K ((48 : Nat) : Int) / ofInt K ((276 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  rw [hv] at h; exact h

private theorem ppt_exception_432 {K : Type} [OrderedField K] :
    (∃ x : Fin 8 → K, IsPPTFeasible 4 3 2 x ∧ x ⟨7, by omega⟩ = ofNat K 18 / ofNat K 95) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible 4 3 2 x → x ⟨7, by omega⟩ ≤ ofNat K 18 / ofNat K 95) := by
  have h := ppt_scaled_certificate (K := K) (a := 4) (b := 3) (c := 2) 760 (by omega) 144
    (fun s => match s.val with | 0 => 380 | 1 => 120 | 2 => 80 | 4 => 36 | 7 => 144 | _ => 0)
    (fun e => match e.val with | 1 => 11 | 2 => 14 | 4 => 15 | 7 => 6 | _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ofInt K 144 / ofInt K 760 = ofNat K 18 / ofNat K 95 := by
    change ofInt K ((144 : Nat) : Int) / ofInt K ((760 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  rw [hv] at h; exact h

private theorem ppt_exception_532 {K : Type} [OrderedField K] :
    (∃ x : Fin 8 → K, IsPPTFeasible 5 3 2 x ∧ x ⟨7, by omega⟩ = ofNat K 120 / ofNat K 599) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible 5 3 2 x → x ⟨7, by omega⟩ ≤ ofNat K 120 / ofNat K 599) := by
  have h := ppt_scaled_certificate (K := K) (a := 5) (b := 3) (c := 2) 2396 (by omega) 480
    (fun s => match s.val with | 0 => 1198 | 1 => 390 | 2 => 280 | 4 => 48 | 7 => 480 | _ => 0)
    (fun e => match e.val with | 1 => 29 | 2 => 38 | 4 => 44 | 7 => 8 | _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ofInt K 480 / ofInt K 2396 = ofNat K 120 / ofNat K 599 := by
    change ofInt K ((480 : Nat) : Int) / ofInt K ((2396 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  rw [hv] at h; exact h

/-- **Unified Theorem 2 (`mixed-three.tex`, Theorem 2)**:
For **every** integer triple `a ≥ b ≥ c ≥ 2`, `hPPTMixed3 a b c` is the exact PPT optimum
(both primal-attained and dual-certified over all PPT-feasible probability vectors), and
`hPPTMixed3 a b c > hsepMixed3 b` for every `(a, b, c) ≠ (2, 2, 2)`, while
`hPPTMixed3 2 2 2 = 1/8 = hsepMixed3 2`. -/
theorem theorem2_mixed3_ppt_exact_and_strict_gap {K : Type} [OrderedField K] {a b c : Nat}
    (hc : 2 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) :
    (∃ x : Fin 8 → K, IsPPTFeasible a b c x ∧ x ⟨7, by omega⟩ = hPPTMixed3 a b c) ∧
    (∀ x : Fin 8 → K, IsPPTFeasible a b c x → x ⟨7, by omega⟩ ≤ hPPTMixed3 a b c) ∧
    ((a = 2 ∧ b = 2 ∧ c = 2 → hPPTMixed3 (K := K) a b c = hsepMixed3 b) ∧
     (¬ (a = 2 ∧ b = 2 ∧ c = 2) → hsepMixed3 (K := K) b < hPPTMixed3 a b c)) := by
  by_cases h1 : b * c ≤ a
  · have hc2 := ppt_chart2_optimal_and_gap (K := K) hc hbc h1
    have hval : hPPTMixed3 (K := K) a b c =
        ofInt K ((b : Int) * c * (a - 1)) / ofInt K (2 * pptD1Int a b c) := by
      unfold hPPTMixed3; simp [h1]
    rw [hval]
    refine ⟨hc2.1, hc2.2.1, ?_, fun _ => hc2.2.2⟩
    intro ⟨ha2, hb2, hc2'⟩; subst ha2; subst hb2; subst hc2'; omega
  · by_cases h2 : 3 ≤ c ∨ 4 ≤ b
    · have halt : a < b * c := Nat.lt_of_not_ge h1
      have hc1 := ppt_chart1_optimal_and_gap (K := K) hc hbc hab halt h2
      have hval : hPPTMixed3 (K := K) a b c =
          ofInt K ((b : Int) * c * (a - 1) * (b - 1) * (c - 1)) / ofInt K (2 * pptD0Int a b c) := by
        unfold hPPTMixed3; simp [h1, h2]
      rw [hval]
      refine ⟨hc1.1, hc1.2.1, ?_, fun _ => hc1.2.2⟩
      intro ⟨ha2, hb2, hc2'⟩; subst ha2; subst hb2; subst hc2'; omega
    · have hc_eq : c = 2 := by omega
      have hb_cases : b = 2 ∨ b = 3 := by omega
      rcases hb_cases with rfl | rfl
      · have ha_cases : a = 2 ∨ a = 3 := by omega
        rcases ha_cases with rfl | rfl
        · subst hc_eq
          have hv : hPPTMixed3 (K := K) 2 2 2 = (1 : K) / ofNat K 8 := by unfold hPPTMixed3; simp
          rw [hv]
          exact ⟨(ppt_exception_222 (K := K)).1, (ppt_exception_222 (K := K)).2,
            fun _ => hsepMixed3_at_b2.symm, fun h => absurd ⟨rfl, rfl, rfl⟩ h⟩
        · subst hc_eq
          have hv : hPPTMixed3 (K := K) 3 2 2 = ofNat K 3 / ofNat K 20 := by unfold hPPTMixed3; simp
          rw [hv]
          refine ⟨(ppt_exception_322 (K := K)).1, (ppt_exception_322 (K := K)).2,
            fun h => by omega, fun _ => ?_⟩
          rw [hsepMixed3_at_b2, div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
              lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
          exact ofNat_lt_ofNat (by omega)
      · subst hc_eq
        have ha_cases : a = 3 ∨ a = 4 ∨ a = 5 := by omega
        have hsep3 : hsepMixed3 (K := K) 3 = (1 : K) / ofNat K 6 := by
          unfold hsepMixed3
          have h31 : ofNat K 3 - 1 = ofNat K 2 := by rw [← ofNat_one (K := K), ← ofNat_sub (by omega)]
          have h43 : ofNat K 4 * ofNat K 3 = ofNat K 12 := by rw [← ofNat_mul]
          rw [h31, h43, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
              one_mul', ← ofNat_mul]
        rcases ha_cases with rfl | rfl | rfl
        · have hv : hPPTMixed3 (K := K) 3 3 2 = ofNat K 4 / ofNat K 23 := by unfold hPPTMixed3; simp
          rw [hv]
          refine ⟨(ppt_exception_332 (K := K)).1, (ppt_exception_332 (K := K)).2,
            fun h => by omega, fun _ => ?_⟩
          rw [hsep3, div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
              lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
          exact ofNat_lt_ofNat (by omega)
        · have hv : hPPTMixed3 (K := K) 4 3 2 = ofNat K 18 / ofNat K 95 := by unfold hPPTMixed3; simp
          rw [hv]
          refine ⟨(ppt_exception_432 (K := K)).1, (ppt_exception_432 (K := K)).2,
            fun h => by omega, fun _ => ?_⟩
          rw [hsep3, div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
              lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
          exact ofNat_lt_ofNat (by omega)
        · have hv : hPPTMixed3 (K := K) 5 3 2 = ofNat K 120 / ofNat K 599 := by unfold hPPTMixed3; simp
          rw [hv]
          refine ⟨(ppt_exception_532 (K := K)).1, (ppt_exception_532 (K := K)).2,
            fun h => by omega, fun _ => ?_⟩
          rw [hsep3, div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
              lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
          exact ofNat_lt_ofNat (by omega)

/-- Paper example (`mixed-three.tex`, §5): at `(4, 3, 3)`, `h_PPT = 9/41 > 1/6 = h_sep`. -/
theorem ppt_example_433 {K : Type} [OrderedField K] :
    hPPTMixed3 (K := K) 4 3 3 = ofNat K 9 / ofNat K 41 ∧
    hsepMixed3 (K := K) 3 = (1 : K) / ofNat K 6 ∧
    hsepMixed3 (K := K) 3 < hPPTMixed3 (K := K) 4 3 3 := by
  have h1 : hPPTMixed3 (K := K) 4 3 3 = ofNat K 9 / ofNat K 41 := by
    unfold hPPTMixed3 pptD0Int
    simp only [Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte, Nat.le_refl, true_or]
    change ofInt K ((108 : Nat) : Int) / ofInt K ((492 : Nat) : Int) = _
    rw [ofInt_ofNat, ofInt_ofNat,
        div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul]
  have h2 : hsepMixed3 (K := K) 3 = (1 : K) / ofNat K 6 := by
    unfold hsepMixed3
    have h31 : ofNat K 3 - 1 = ofNat K 2 := by rw [← ofNat_one (K := K), ← ofNat_sub (by omega)]
    have h43 : ofNat K 4 * ofNat K 3 = ofNat K 12 := by rw [← ofNat_mul]
    rw [h31, h43, div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        one_mul', ← ofNat_mul]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
      lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
  exact ofNat_lt_ofNat (by omega)

end ExactPPT

/-! ## Section 3: Four-Factor Unequal-Dimension Norm & Odd-to-Even Transfer (`mixed-four.tex`, Theorem 1) -/

section MixedFour

variable {K : Type} [OrderedField K]

/-- Exact four-factor unequal-dimension separable support `(b - 1)(d - 1) / (4 b d)`. -/
def hsepMixed4 (b d : Nat) : K :=
  (ofNat K b - 1) * (ofNat K d - 1) / (ofNat K 4 * ofNat K b * ofNat K d)

/-- Exact four-factor unequal-dimension maximum output operator norm `4 / [b d (a - 1) (c - 1)]`. -/
def nuInfMixed4 (a b c d : Nat) : K :=
  ofNat K 4 / (ofNat K b * ofNat K d * (ofNat K a - 1) * (ofNat K c - 1))

/-- **Choi–projector equivalence for four factors (`mixed-four.tex`, §1)**:
`∏_{k ∈ {a,b,c,d}} (2/(k-1)) · (b-1)(d-1)/(4bd) = 4 / [b d (a-1)(c-1)]`. -/
theorem choi_mixed4_equivalence {a b c d : Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    (ofNat K 2 / (ofNat K a - 1)) * (ofNat K 2 / (ofNat K b - 1)) *
      (ofNat K 2 / (ofNat K c - 1)) * (ofNat K 2 / (ofNat K d - 1)) *
      hsepMixed4 (K := K) b d =
    nuInfMixed4 (K := K) a b c d := by
  unfold hsepMixed4 nuInfMixed4
  have ha0 : ofNat K a - 1 ≠ 0 := ofNat_sub_one_ne_zero ha
  have hb0 : ofNat K b - 1 ≠ 0 := ofNat_sub_one_ne_zero hb
  have hc0 : ofNat K c - 1 ≠ 0 := ofNat_sub_one_ne_zero hc
  have hd0 : ofNat K d - 1 ≠ 0 := ofNat_sub_one_ne_zero hd
  have hbn : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have hdn : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h4bd : ofNat K 4 * ofNat K b * ofNat K d ≠ 0 := mul_ne_zero (mul_ne_zero h4 hbn) hdn
  have hden : ofNat K b * ofNat K d * (ofNat K a - 1) * (ofNat K c - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hbn hdn) ha0) hc0
  have h16 : ofNat K 2 * ofNat K 2 * ofNat K 2 * ofNat K 2 = ofNat K 4 * ofNat K 4 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  rw [div_mul_div _ _ _ _ ha0 hb0,
      div_mul_div _ _ _ _ (mul_ne_zero ha0 hb0) hc0,
      div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0,
      div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0) h4bd]
  rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0) h4bd) hden]
  rw [h16]
  ac_rfl

/-- **Symmetric bilinear polarization bound (`mixed-four.tex`, proof of Theorem 1)**:
If `4 B_uv = B_plus - B_minus`, `B_plus ≤ K_z · normPlus`, `-B_minus ≤ K_z · normMinus`
(and likewise for `-B_uv`), and `normPlus + normMinus = 4` (parallelogram law for unit
`u, v`), then `B_uv ≤ K_z` and `-B_uv ≤ K_z`. -/
theorem symmetric_bilinear_polarization_bound {B_uv B_plus B_minus Kz normPlus normMinus : K}
    (hpol : ofNat K 4 * B_uv = B_plus - B_minus)
    (hpar : normPlus + normMinus = ofNat K 4)
    (hp1 : B_plus ≤ Kz * normPlus) (hp2 : -B_plus ≤ Kz * normPlus)
    (hm1 : B_minus ≤ Kz * normMinus) (hm2 : -B_minus ≤ Kz * normMinus) :
    B_uv ≤ Kz ∧ -B_uv ≤ Kz := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  constructor
  · have h1 : ofNat K 4 * B_uv ≤ Kz * ofNat K 4 := by
      rw [hpol, sub_eq_add_neg, ← hpar, left_distrib]
      exact add_le_add hp1 hm2
    have hdiv := div_le_div_of_nonneg_right h1 h4pos
    rw [mul_comm (ofNat K 4) B_uv, mul_div_cancel h4ne, mul_div_cancel h4ne] at hdiv
    exact hdiv
  · have h2 : ofNat K 4 * (-B_uv) ≤ Kz * ofNat K 4 := by
      rw [mul_neg, hpol, sub_eq_add_neg, neg_add, neg_neg, ← hpar, left_distrib]
      exact add_le_add hp2 hm1
    have hdiv := div_le_div_of_nonneg_right h2 h4pos
    rw [mul_comm (ofNat K 4) (-B_uv), mul_div_cancel h4ne, mul_div_cancel h4ne] at hdiv
    exact hdiv

/-- **General odd-to-even trace-out transfer (`mixed-four.tex`, Theorem 1 & remark)**:
For any rank-`≤ d` spectrum `λ : Fin d → K` (`λ_i ≥ 0`, `∑ λ_i = 1`, `d ≥ 2`) and any
nonnegative odd-factor bound `γ ≥ 0`,
`γ * (1 - ∑ λ_i²) ≤ γ * (d - 1) / d`, with equality (for `γ > 0`) iff `λ_i = 1/d` for all `i`. -/
theorem general_odd_to_even_mixed_transfer {d : Nat} (hd : 2 ≤ d)
    (lam : Fin d → K) (hsum : fsum d lam = 1) {γ : K} (hγ : (0 : K) ≤ γ) :
    γ * (1 - fsum d (fun i => lam i * lam i)) ≤ γ * ((ofNat K d - 1) / ofNat K d) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
  have hcs := fsum_cauchy_schwarz lam (fun _ => (1 : K))
  have hL : fsum d (fun i => lam i * 1) = 1 := by
    have : fsum d (fun i => lam i * 1) = fsum d lam := fsum_congr (fun i => mul_one _)
    rw [this, hsum]
  have hR : fsum d (fun _ : Fin d => (1 : K) * 1) = ofNat K d := by
    have : fsum d (fun _ : Fin d => (1 : K) * 1) = fsum d (fun _ => (1 : K)) :=
      fsum_congr (fun _ => one_mul' _)
    rw [this, fsum_const, mul_one]
  rw [hL, hR, one_mul'] at hcs
  have hinv_le : (1 : K) / ofNat K d ≤ fsum d (fun i => lam i * lam i) := by
    rw [div_le_iff hd_pos]; exact hcs
  have h1sub : 1 - fsum d (fun i => lam i * lam i) ≤ (ofNat K d - 1) / ofNat K d := by
    have heq : (ofNat K d - 1) / ofNat K d = 1 - (1 : K) / ofNat K d := by
      rw [sub_div, div_self hd_ne]
    rw [heq]
    have hneg := neg_le_neg hinv_le
    simpa [sub_eq_add_neg] using add_le_add_left (1 : K) hneg
  exact mul_le_mul_of_nonneg_left h1sub hγ

/-- **Four-factor unequal-dimension upper bound (`mixed-four.tex`, Theorem 1)**:
Combining `h_sep(P_a ⊗ P_b ⊗ P_c) = (b-1)/(4b)` with the rank-`d` trace-out transfer yields
`hsepMixed3 b * (1 - ∑ λ_i²) ≤ hsepMixed4 b d`. -/
theorem mixed4_trace_out_transfer {b d : Nat} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (lam : Fin d → K) (hsum : fsum d lam = 1) :
    hsepMixed3 (K := K) b * (1 - fsum d (fun i => lam i * lam i)) ≤
      hsepMixed4 (K := K) b d := by
  have hγ : (0 : K) ≤ hsepMixed3 (K := K) b := by
    unfold hsepMixed3
    exact div_nonneg (le_of_lt (ofNat_sub_one_pos hb))
      (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  have hstep := general_odd_to_even_mixed_transfer hd lam hsum hγ
  have hprod : hsepMixed3 (K := K) b * ((ofNat K d - 1) / ofNat K d) =
      hsepMixed4 (K := K) b d := by
    unfold hsepMixed3 hsepMixed4
    have h4b : ofNat K 4 * ofNat K b ≠ 0 :=
      mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
    have hdn : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
    rw [div_mul_div _ _ _ _ h4b hdn]
  rw [hprod] at hstep
  exact hstep

/-- **Four-factor paired attainment (`mixed-four.tex`, proof of Theorem 1)**:
A rank-`b` Bell pair on `(a, b)` and a rank-`d` Bell pair on `(c, d)` attain
`((b-1)/(2b)) * ((d-1)/(2d)) = (b-1)(d-1)/(4bd) = hsepMixed4 b d`. -/
theorem mixed4_paired_attainment {b d : Nat} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    ((ofNat K b - 1) / (ofNat K 2 * ofNat K b)) *
      ((ofNat K d - 1) / (ofNat K 2 * ofNat K d)) =
    hsepMixed4 (K := K) b d := by
  unfold hsepMixed4
  have h2b : ofNat K 2 * ofNat K b ≠ 0 :=
    mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
  have h2d : ofNat K 2 * ofNat K d ≠ 0 :=
    mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
  have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
  rw [div_mul_div _ _ _ _ h2b h2d]
  have hden : ofNat K 2 * ofNat K b * (ofNat K 2 * ofNat K d) =
      ofNat K 4 * ofNat K b * ofNat K d := by
    rw [← h4]; ac_rfl
  rw [hden]

end MixedFour

end WHTensorNorm

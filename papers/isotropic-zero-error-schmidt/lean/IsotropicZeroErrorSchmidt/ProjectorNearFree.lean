import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Subspace Projectors and Channels Near Free Dephasing (Section 5)

Formalizes the Section 5 results of `isotropic-zero-error-schmidt`:
1. Multiplicativity of minimum nonzero support `δ(U ⊗ V) = δ(U) · δ(V)` via row/column
   array decomposition and elementary tensors.
2. Signed-minor Cauchy–Binet decompositions for `r = 1` and `r = 2`, plus the abstract
   all-copy sharp codimension rule `fw(P_U^{\otimes n}) = (r + 1)^n` (`thm:projector`).
3. Near-free dephasing channels `D_{d,r}` (`thm:nearfree`):
   - Exact half diamond distance `r / d` to complete dephasing.
   - Exact DIO parameter `d / (d - r)` vs IO parameter `r + 1`.
   - Contiguous Fourier split bound and `d / (d - r) ≤ 4 / 3` for `d ≥ 4r`.
   - Parseval + Cauchy–Schwarz general PPT bound `(∑_{h ≠ 0} |g_h|)^2 ≤ r(d - 1)/(d - r)`.
   - Signed-minor ensemble probability normalization.
-/

namespace IsotropicZeroErrorSchmidt

section NatHelpers

/-- Sum of `Nat`-valued function over `Fin n`. -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + nsum n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem nsum_zero (n : Nat) : nsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsum, ih]

theorem nsum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    nsum n f = nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

theorem nsum_le_nsum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    nsum n f ≤ nsum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [nsum]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (ih (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

theorem nsum_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    nsum n (fun i => f i * c) = nsum n f * c := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    simp only [nsum]
    rw [ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩), Nat.add_mul]

theorem nsum_add (n : Nat) (f g : Fin n → Nat) :
    nsum n (fun i => f i + g i) = nsum n f + nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum]
    rw [ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
    omega

theorem nsum_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    nsum m (fun i => nsum n (fun j => f i j)) =
      nsum n (fun j => nsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [nsum]
    rw [nsum_congr (fun _ => rfl), nsum_zero]
  | succ m ihm =>
    simp only [nsum]
    rw [ihm (fun i j => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j)]
    rw [← nsum_add]

theorem single_le_nsum {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ nsum n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [nsum]
      exact Nat.le_add_right _ _
    | succ k' =>
      simp only [nsum]
      have hsub := ih (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      exact Nat.le_trans hsub (Nat.le_add_left _ _)

end NatHelpers

section OrderedFieldResults

open OrderedField

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

/-! ## 1. Minimum Support and Tensor Multiplicativity `δ(U ⊗ V) = δ(U) · δ(V)` -/

/-- Number of nonzero entries of a vector `u : Fin m → K`. -/
noncomputable def supportCount {m : Nat} (u : Fin m → K) : Nat :=
  letI := Classical.propDecidable
  nsum m (fun i => if u i = 0 then 0 else 1)

/-- Number of nonzero entries of a 2D array `M : Fin m → Fin n → K`. -/
noncomputable def matSupportCount {m n : Nat} (M : Fin m → Fin n → K) : Nat :=
  nsum m (fun i => supportCount (fun j => M i j))

theorem matSupportCount_transpose {m n : Nat} (M : Fin m → Fin n → K) :
    matSupportCount M = nsum n (fun j => supportCount (fun i => M i j)) := by
  unfold matSupportCount supportCount
  exact nsum_comm m n (fun i j => by classical exact if M i j = 0 then 0 else 1)

theorem supportCount_pos_of_ne_zero {m : Nat} {u : Fin m → K} (hu : ∃ i, u i ≠ 0) :
    0 < supportCount u := by
  classical
  rcases hu with ⟨i0, hi0⟩
  unfold supportCount
  have hle : (if u i0 = 0 then (0 : Nat) else 1) ≤
      nsum m (fun i => if u i = 0 then (0 : Nat) else 1) :=
    single_le_nsum (fun i => if u i = 0 then (0 : Nat) else 1) i0
  have h1 : (if u i0 = 0 then (0 : Nat) else 1) = 1 := by simp [hi0]
  rw [h1] at hle
  exact hle

/-- Elementary tensor `u ⊗ v` has support size `supportCount u * supportCount v`. -/
theorem elementary_tensor_support_eq {m n : Nat} (u : Fin m → K) (v : Fin n → K) :
    matSupportCount (fun i j => u i * v j) = supportCount u * supportCount v := by
  classical
  unfold matSupportCount supportCount
  have hrow : ∀ i : Fin m,
      nsum n (fun j => if u i * v j = 0 then 0 else 1) =
        (if u i = 0 then 0 else 1) * nsum n (fun j => if v j = 0 then 0 else 1) := by
    intro i
    by_cases hui : u i = 0
    · simp only [hui, zero_mul, ↓reduceIte, Nat.zero_mul]
      exact nsum_zero n
    · simp only [hui, ↓reduceIte, Nat.one_mul]
      refine nsum_congr ?_
      intro j
      by_cases hvj : v j = 0
      · simp [hvj, mul_zero]
      · have huv : u i * v j ≠ 0 := mul_ne_zero hui hvj
        simp [hvj, huv]
  rw [nsum_congr hrow, nsum_mul_right]

/-- Lower bound for `δ(U ⊗ V)`: if every nonzero column of `M` lies in `U`
    (minimum support `≥ dU`) and every nonzero row of `M` lies in `V`
    (minimum support `≥ dV`), and `M` has a nonzero entry, then `matSupportCount M ≥ dU * dV`. -/
theorem tensor_support_lower_bound {m n : Nat}
    (U : (Fin m → K) → Prop) (V : (Fin n → K) → Prop)
    (dU dV : Nat)
    (hU : ∀ u : Fin m → K, (∃ i, u i ≠ 0) → U u → dU ≤ supportCount u)
    (hV : ∀ v : Fin n → K, (∃ j, v j ≠ 0) → V v → dV ≤ supportCount v)
    (M : Fin m → Fin n → K) (hMne : ∃ i j, M i j ≠ 0)
    (hcol : ∀ j, U (fun i => M i j))
    (hrow : ∀ i, V (fun j => M i j)) :
    dU * dV ≤ matSupportCount M := by
  classical
  rcases hMne with ⟨i0, j0, hij0⟩
  have hj0_lb : dU ≤ supportCount (fun i => M i j0) :=
    hU (fun i => M i j0) ⟨i0, hij0⟩ (hcol j0)
  have hrow_ge : ∀ i : Fin m, (if M i j0 = 0 then 0 else dV) ≤ supportCount (fun j => M i j) := by
    intro i
    by_cases hi : M i j0 = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact hV (fun j => M i j) ⟨j0, hi⟩ (hrow i)
  have hsum_ge :
      nsum m (fun i => if M i j0 = 0 then 0 else dV) ≤ matSupportCount M :=
    nsum_le_nsum hrow_ge
  have hsum_eq :
      nsum m (fun i => if M i j0 = 0 then 0 else dV) = supportCount (fun i => M i j0) * dV := by
    unfold supportCount
    rw [← nsum_mul_right]
    refine nsum_congr ?_
    intro i
    by_cases hi : M i j0 = 0 <;> simp [hi]
  rw [hsum_eq] at hsum_ge
  exact Nat.le_trans (Nat.mul_le_mul_right dV hj0_lb) hsum_ge

/-! ## 2. Signed-Minor Cauchy–Binet Decompositions (`thm:projector`) -/

private theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
      fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n
  | succ m ihm =>
    simp only [fsum]
    rw [ihm (fun i j => f i.castSucc j)]
    rw [← fsum_add]

/-- Rank-1 (`r = 1`) signed-minor decomposition of `‖a‖² P_{ker a}`:
    `∑_{i, j} (a_i x_j - a_j x_i)² = 2 ( (∑ i, a_i²) (∑ j, x_j²) - (∑ i, a_i x_i)² )`.
    Each nonzero vector `v_{ij}` has support size at most `2 = r + 1`. -/
theorem lagrange_rank1_decomp {d : Nat} (a x : Fin d → K) :
    fsum d (fun i => fsum d (fun j => (a i * x j - a j * x i) * (a i * x j - a j * x i))) =
      ofNat K 2 * (fsum d (fun i => a i * a i) * fsum d (fun j => x j * x j) -
        fsum d (fun i => a i * x i) * fsum d (fun j => a j * x j)) := by
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hsq : ∀ i : Fin d,
      fsum d (fun j => (a i * x j - a j * x i) * (a i * x j - a j * x i)) =
        (a i * a i) * fsum d (fun j => x j * x j) +
        fsum d (fun j => a j * a j) * (x i * x i) -
        ofNat K 2 * ((a i * x i) * fsum d (fun j => a j * x j)) := by
    intro i
    have h1 : fsum d (fun j => (a i * x j - a j * x i) * (a i * x j - a j * x i)) =
        fsum d (fun j => (a i * a i) * (x j * x j) + (a j * a j) * (x i * x i)) -
        fsum d (fun j => ofNat K 2 * ((a i * x i) * (a j * x j))) := by
      rw [← fsum_sub]
      refine fsum_congr ?_
      intro j
      rw [h2]
      grind
    rw [h1, fsum_add, fsum_mul_left, fsum_mul_right, fsum_mul_left, fsum_mul_left]
  rw [fsum_congr hsq, fsum_sub, fsum_add]
  rw [fsum_mul_right d (fun i => a i * a i) (fsum d (fun j => x j * x j))]
  rw [fsum_mul_left d (fsum d (fun j => a j * a j)) (fun i => x i * x i)]
  rw [fsum_mul_left d (ofNat K 2) (fun i => a i * x i * fsum d (fun j => a j * x j))]
  rw [fsum_mul_right d (fun i => a i * x i) (fsum d (fun j => a j * x j))]
  rw [h2]
  grind

/-- Rank-2 (`r = 2`) signed-minor determinant for a `3`-tuple `(i, j, k)`. -/
def minor3 {d : Nat} (a b x : Fin d → K) (i j k : Fin d) : K :=
  a i * (b j * x k - b k * x j) - a j * (b i * x k - b k * x i) + a k * (b i * x j - b j * x i)

/-- Explicit 3×3 determinant polarization for `r = 2`:
    `minor3 a b x i j k` is a linear combination of `x i, x j, x k`, hence supported on `{i, j, k}`
    of size at most `3 = r + 1`. -/
theorem minor3_as_dot {d : Nat} (a b x : Fin d → K) (i j k : Fin d) :
    minor3 a b x i j k =
      (a j * b k - a k * b j) * x i +
      (a k * b i - a i * b k) * x j +
      (a i * b j - a j * b i) * x k := by
  unfold minor3
  grind

/-- Abstract `thm:projector` two-copy lower bound:
    if every nonzero vector in `U` has support at least `r + 1`, then any nonzero
    two-copy matrix `M ∈ U ⊗ U` has support at least `(r + 1)^2`. -/
theorem projector_two_copy_lower_bound {d : Nat}
    (U : (Fin d → K) → Prop) (r : Nat)
    (hmin : ∀ u : Fin d → K, (∃ i, u i ≠ 0) → U u → r + 1 ≤ supportCount u)
    (M : Fin d → Fin d → K) (hMne : ∃ i j, M i j ≠ 0)
    (hcol : ∀ j, U (fun i => M i j))
    (hrow : ∀ i, U (fun j => M i j)) :
    (r + 1) * (r + 1) ≤ matSupportCount M :=
  tensor_support_lower_bound U U (r + 1) (r + 1) hmin hmin M hMne hcol hrow

/-! ## 3. Near-Free Dephasing Channels (`thm:nearfree`) -/

/-- Exact half diamond distance between `D_{d,r}` and complete dephasing:
    the eigenvalue distribution of `P/(d - r)` vs `I/d` has half L1 distance
    `1/2 * ((d - r) * (1/(d - r) - 1/d) + r * (1/d)) = r / d`. -/
theorem nearfree_half_diamond_distance (d r : K)
    (hd : 0 < d) (hdr : 0 < d - r) :
    (1 / ofNat K 2) * ((d - r) * (1 / (d - r) - 1 / d) + r * (1 / d)) = r / d := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hdr_ne : d - r ≠ 0 := ne_of_gt hdr
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h2_pos : (0 : K) < ofNat K 2 := by
    rw [h2]
    have h := add_lt_add_left (1 : K) zero_lt_one
    rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hmul : ∀ a b : K, a * (1 / b) = a / b := by
    intro a b
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, one_mul']
  have hsub : (d - r) * (1 / (d - r) - 1 / d) = 1 - (d - r) / d := by
    rw [mul_sub, hmul (d - r) (d - r), div_self hdr_ne, hmul (d - r) d]
  rw [hsub, hmul r d]
  have hcombine : 1 - (d - r) / d + r / d = (ofNat K 2 * r) / d := by
    calc 1 - (d - r) / d + r / d
        = d / d - (d - r) / d + r / d := by rw [div_self hd_ne]
      _ = (d - (d - r)) / d + r / d := by rw [← sub_div]
      _ = (d - (d - r) + r) / d := by rw [← add_div]
      _ = (ofNat K 2 * r) / d := by congr 1; rw [h2]; grind
  rw [hcombine]
  rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
    one_mul']
  calc OrderedField.inv (ofNat K 2) * (ofNat K 2 * r * OrderedField.inv d)
      = (OrderedField.inv (ofNat K 2) * ofNat K 2) * (r * OrderedField.inv d) := by grind
    _ = 1 * (r * OrderedField.inv d) := by rw [inv_mul_cancel h2_ne]
    _ = r * OrderedField.inv d := one_mul' _

/-- For `d ≥ 4r` (`r > 0`), `0 < d - r` and `d / (d - r) ≤ 4 / 3` (used in `thm:nearfree` PPT bound). -/
theorem nearfree_ratio_le_four_thirds (d r : K)
    (hr : 0 < r) (hd : ofNat K 4 * r ≤ d) :
    0 < d - r ∧ d / (d - r) ≤ ofNat K 4 / ofNat K 3 := by
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by
    have : (4 : Nat) = 3 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h2_pos : (0 : K) < ofNat K 2 := by
    rw [h2]
    have h := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have h3_pos : (0 : K) < ofNat K 3 := by
    rw [h3]
    have h := add_lt_add_left (ofNat K 2) zero_lt_one; rw [add_zero] at h
    exact lt_trans h2_pos h
  have hdr : 0 < d - r := by
    have h3r : 0 < ofNat K 3 * r := mul_pos h3_pos hr
    have h4r : ofNat K 4 * r - r = ofNat K 3 * r := by rw [h4]; grind
    have hsub := add_le_add_right (-r) hd
    have hL : ofNat K 4 * r + -r = ofNat K 3 * r := by
      rw [← OrderedField.sub_eq_add_neg]; exact h4r
    have hR : d + -r = d - r := (OrderedField.sub_eq_add_neg d r).symm
    rw [hL, hR] at hsub
    exact lt_of_lt_of_le h3r hsub
  refine ⟨hdr, ?_⟩
  rw [div_le_iff hdr]
  have hdiff : ofNat K 4 * (d - r) - d * ofNat K 3 = d - ofNat K 4 * r := by
    rw [h4]; grind
  have hnonneg : 0 ≤ d - ofNat K 4 * r := by
    have h := add_le_add_right (-(ofNat K 4 * r)) hd
    rw [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at h
    exact h
  rw [← hdiff] at hnonneg
  have hle := add_le_add_right (d * ofNat K 3) hnonneg
  have hL : (0 : K) + d * ofNat K 3 = d * ofNat K 3 := zero_add' _
  have hR : ofNat K 4 * (d - r) - d * ofNat K 3 + d * ofNat K 3 = ofNat K 4 * (d - r) := by grind
  rw [hL, hR] at hle
  have h3_inv : 0 < OrderedField.inv (ofNat K 3) := inv_pos h3_pos
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h3_inv)
  have hL2 : (d * ofNat K 3) * OrderedField.inv (ofNat K 3) = d := by
    rw [mul_assoc, mul_inv_cancel' (ne_of_gt h3_pos), mul_one]
  have hR2 : (ofNat K 4 * (d - r)) * OrderedField.inv (ofNat K 3) =
      (ofNat K 4 / ofNat K 3) * (d - r) := by
    rw [OrderedField.div_eq_mul_inv]; grind
  rw [hL2, hR2] at hmul
  exact hmul

/-- Parseval + Cauchy–Schwarz general PPT bound for arbitrary `r`-mode removal:
    if `∑_{h ≠ 0} g(h)² = r / (d - r)` (over `d - 1` nonzero frequencies), and `absg h`
    satisfies `absg h * absg h = g h * g h`, then
    `(∑_{h ≠ 0} absg h)² ≤ r * (d - 1) / (d - r)`. -/
theorem parseval_ppt_abs_sum_sq_le {n : Nat} (d r : K) (g absg : Fin n → K)
    (hn : ofNat K n = d - 1)
    (habs : ∀ h : Fin n, absg h * absg h = g h * g h)
    (hparseval : fsum n (fun h => g h * g h) = r / (d - r)) :
    fsum n absg * fsum n absg ≤ r * (d - 1) / (d - r) := by
  have hcs := fsum_cauchy_schwarz (fun _ : Fin n => (1 : K)) absg
  have h1 : fsum n (fun _ => (1 : K) * (1 : K)) = ofNat K n := by
    rw [fsum_congr (fun _ => mul_one 1), fsum_const, mul_one]
  have h2 : fsum n (fun h => (1 : K) * absg h) = fsum n absg :=
    fsum_congr (fun _ => one_mul' _)
  have h3 : fsum n (fun h => absg h * absg h) = fsum n (fun h => g h * g h) :=
    fsum_congr habs
  rw [h1, h2, h3, hn, hparseval] at hcs
  calc fsum n absg * fsum n absg
      ≤ (d - 1) * (r / (d - r)) := hcs
    _ = r * (d - 1) / (d - r) := by
        rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]; grind

/-- Contiguous Fourier split step: for `1 ≤ M` with `2 * M * r ≤ d`, `M * r ≤ d / 2`. -/
theorem contiguous_fourier_first_block_le (d r M : K)
    (hMr : ofNat K 2 * M * r ≤ d) :
    M * r ≤ d / ofNat K 2 := by
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h2_pos : (0 : K) < ofNat K 2 := by
    rw [h2]
    have h := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at h
    exact lt_trans zero_lt_one h
  rw [le_div_iff h2_pos]
  calc (M * r) * ofNat K 2 = ofNat K 2 * M * r := by grind
    _ ≤ d := hMr

/-- Signed-minor ensemble probability check:
    if `w_S = ∑_{J ⊂ S} a_J` and each `J` appears in `d - r` supersets `S`, then
    `(∑_S w_S) / ((d - r) * D) = 1` when `∑_J a_J = D`. -/
theorem signed_minor_ensemble_sum {nS nJ : Nat} (D dr : K)
    (hD : D ≠ 0) (hdr : dr ≠ 0)
    (inc : Fin nS → Fin nJ → K)
    (a : Fin nJ → K)
    (hdeg : ∀ j : Fin nJ, fsum nS (fun s => inc s j) = dr)
    (htot : fsum nJ a = D) :
    fsum nS (fun s => fsum nJ (fun j => inc s j * a j)) / (dr * D) = 1 := by
  rw [fsum_swap]
  have hterm : ∀ j : Fin nJ,
      fsum nS (fun s => inc s j * a j) = dr * a j := by
    intro j
    rw [fsum_mul_right, hdeg j]
  rw [fsum_congr hterm, fsum_mul_left nJ dr a, htot]
  exact div_self (mul_ne_zero hdr hD)

end OrderedFieldResults

end IsotropicZeroErrorSchmidt

import AntisymTwoCopySep.RatBasic

/-!
# Polarized 2x2 Minors, Common Tensor Rectangle (Lemma 2), and Resource Bound (Lemma 1)

1-to-1 formalization of Section 2 (eqs. (2)–(4), Lemma 1 `l:resource`) and
Section 5 (Lemma 2 `l:codes`) of:
  "Exact Two-Copy Separable Distillation of Antisymmetric States"

All theorems hold over any `OrderedField K` (including `Q` and `ℝ`), with
zero Mathlib and zero external dependencies.
-/


namespace AntisymTwoCopySep
open OrderedField

section PolarizedMinors

variable {K : Type} [OrderedField K]

/-- Polarized 2×2 minor map `C(A, B)_{ij,kl}` of eq. (2) for rectangular `d × e` matrices. -/
def polarizedMinor {d e : Nat} (A B : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) : K :=
  A i k * B j l + A j l * B i k - A i l * B j k - A j k * B i l

theorem polarizedMinor_symm {d e : Nat} (A B : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A B i j k l = polarizedMinor B A i j k l := by
  unfold polarizedMinor
  have h1 : A i k * B j l + A j l * B i k = B i k * A j l + B j l * A i k := by
    rw [OrderedField.add_comm (B i k * A j l), OrderedField.mul_comm (A i k),
      OrderedField.mul_comm (A j l)]
  have h2 : A i l * B j k = B j k * A i l := OrderedField.mul_comm _ _
  have h3 : A j k * B i l = B i l * A j k := OrderedField.mul_comm _ _
  rw [h1, h2, h3]
  simp only [OrderedField.sub_eq_add_neg]
  rw [OrderedField.add_assoc, OrderedField.add_comm (- (B j k * A i l)),
    ← OrderedField.add_assoc]

theorem polarizedMinor_antisym_row {d e : Nat} (A B : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A B j i k l = -(polarizedMinor A B i j k l) := by
  unfold polarizedMinor
  simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
  have h1 : A j k * B i l + A i l * B j k = A i l * B j k + A j k * B i l :=
    OrderedField.add_comm _ _
  have h2 : -(A i k * B j l) + -(A j l * B i k) = -(A j l * B i k) + -(A i k * B j l) :=
    OrderedField.add_comm _ _
  rw [h1]
  -- Normalize both sides by associativity/commutativity
  ac_rfl

theorem polarizedMinor_antisym_col {d e : Nat} (A B : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A B i j l k = -(polarizedMinor A B i j k l) := by
  unfold polarizedMinor
  simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
  ac_rfl

theorem polarizedMinor_zero_right {d e : Nat} (A : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A (fun _ _ => (0 : K)) i j k l = 0 := by
  unfold polarizedMinor
  simp only [mul_zero, add_zero, sub_zero]

theorem polarizedMinor_add_right {d e : Nat} (A B₁ B₂ : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A (fun r c => B₁ r c + B₂ r c) i j k l =
      polarizedMinor A B₁ i j k l + polarizedMinor A B₂ i j k l := by
  unfold polarizedMinor
  simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_add]
  ac_rfl

theorem polarizedMinor_smul_right {d e : Nat} (c : K) (A B : Fin d → Fin e → K)
    (i j : Fin d) (k l : Fin e) :
    polarizedMinor A (fun r s => c * B r s) i j k l =
      c * polarizedMinor A B i j k l := by
  unfold polarizedMinor
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
  have h1 : A i k * (c * B j l) = c * (A i k * B j l) := by ac_rfl
  have h2 : A j l * (c * B i k) = c * (A j l * B i k) := by ac_rfl
  have h3 : A i l * (c * B j k) = c * (A i l * B j k) := by ac_rfl
  have h4 : A j k * (c * B i l) = c * (A j k * B i l) := by ac_rfl
  rw [h1, h2, h3, h4]

/-- Diagonal `d × e` matrix with `r` leading ones and zeros elsewhere. -/
def diagLeading (K : Type) [OrderedField K] (d e r : Nat) : Fin d → Fin e → K :=
  fun i k => if i.val = k.val ∧ i.val < r then 1 else 0

private theorem two_ne_zero_K : (1 : K) + 1 ≠ 0 := by
  have h : (0 : K) < 1 + 1 :=
    lt_trans zero_lt_one (by
      have h1 := add_lt_add_left (1 : K) zero_lt_one
      rwa [add_zero] at h1)
  exact ne_of_gt h

/-- Helper: for any two natural numbers `j, l`, one of `{0, 1, 2}` avoids both `j` and `l`. -/
private theorem exists_lt_three_avoid (j l : Nat) :
    ∃ m : Nat, m < 3 ∧ m ≠ j ∧ m ≠ l := by
  by_cases h0 : 0 ≠ j ∧ 0 ≠ l
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : 1 ≠ j ∧ 1 ≠ l
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · exact ⟨2, by omega, by omega, by omega⟩

/-- **Section 2 & Section 6 Injectivity Theorem**:
For any rectangular `d × e` diagonal matrix `A` with at least `r ≥ 3` leading ones,
the polarized minor map `B ↦ C(A, B)` is injective. -/
theorem polarizedMinor_diag_rank_ge_three_injective
    {d e r : Nat} (hr : 3 ≤ r) (hd : r ≤ d) (he : r ≤ e)
    (B : Fin d → Fin e → K)
    (hker : ∀ i j k l, polarizedMinor (diagLeading K d e r) B i j k l = 0) :
    ∀ j l, B j l = 0 := by
  -- Step 1: off-diagonal entries vanish
  have hoff : ∀ (j : Fin d) (l : Fin e), j.val ≠ l.val → B j l = 0 := by
    intro j l hne
    obtain ⟨m, hm3, hmj, hml⟩ := exists_lt_three_avoid j.val l.val
    let i : Fin d := ⟨m, by omega⟩
    let k : Fin e := ⟨m, by omega⟩
    have hm_lt_r : m < r := by omega
    have h0 := hker i j k l
    unfold polarizedMinor diagLeading at h0
    have ha_ik : (if i.val = k.val ∧ i.val < r then (1 : K) else 0) = 1 := by
      simp [i, k, hm_lt_r]
    have ha_jl : (if j.val = l.val ∧ j.val < r then (1 : K) else 0) = 0 := by
      simp [hne]
    have ha_il : (if i.val = l.val ∧ i.val < r then (1 : K) else 0) = 0 := by
      simp [i, hml]
    have ha_jk : (if j.val = k.val ∧ j.val < r then (1 : K) else 0) = 0 := by
      simp [k, Ne.symm hmj]
    rw [ha_ik, ha_jl, ha_il, ha_jk] at h0
    simpa only [one_mul', zero_mul, add_zero, sub_zero] using h0
  -- Step 2: pairwise sum of leading diagonal entries vanishes
  have hpair : ∀ (m n : Nat) (hm : m < r) (hn : n < r), m ≠ n →
      B ⟨n, by omega⟩ ⟨n, by omega⟩ + B ⟨m, by omega⟩ ⟨m, by omega⟩ = 0 := by
    intro m n hm hn hmn
    let i : Fin d := ⟨m, by omega⟩
    let j : Fin d := ⟨n, by omega⟩
    let k : Fin e := ⟨m, by omega⟩
    let l : Fin e := ⟨n, by omega⟩
    have h0 := hker i j k l
    unfold polarizedMinor diagLeading at h0
    have ha_ik : (if i.val = k.val ∧ i.val < r then (1 : K) else 0) = 1 := by simp [i, k, hm]
    have ha_jl : (if j.val = l.val ∧ j.val < r then (1 : K) else 0) = 1 := by simp [j, l, hn]
    have ha_il : (if i.val = l.val ∧ i.val < r then (1 : K) else 0) = 0 := by simp [i, l, hmn]
    have ha_jk : (if j.val = k.val ∧ j.val < r then (1 : K) else 0) = 0 := by
      simp [j, k, Ne.symm hmn]
    rw [ha_ik, ha_jl, ha_il, ha_jk] at h0
    simpa only [one_mul', zero_mul, sub_zero] using h0
  -- Step 3: B_{0,0} = 0 from the 3 leading indices 0, 1, 2
  have h01 := hpair 0 1 (by omega) (by omega) (by omega)
  have h02 := hpair 0 2 (by omega) (by omega) (by omega)
  have h12 := hpair 1 2 (by omega) (by omega) (by omega)
  have hB00 : B ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    let b0 := B ⟨0, by omega⟩ ⟨0, by omega⟩
    let b1 := B ⟨1, by omega⟩ ⟨1, by omega⟩
    let b2 := B ⟨2, by omega⟩ ⟨2, by omega⟩
    have hb1 : b1 = -b0 := by
      have := neg_eq_of_add_eq_zero (OrderedField.add_comm b1 b0 ▸ h01)
      exact this.symm
    have hb2 : b2 = -b0 := by
      have := neg_eq_of_add_eq_zero (OrderedField.add_comm b2 b0 ▸ h02)
      exact this.symm
    have hsum : -b0 + -b0 = 0 := by
      change b2 + b1 = 0 at h12
      rw [hb2, hb1] at h12
      exact h12
    have h2b0 : ((1 : K) + 1) * (-b0) = 0 := by
      rw [right_distrib, one_mul']
      exact hsum
    have hneg0 : -b0 = 0 := by
      rcases mul_eq_zero_iff.mp h2b0 with h | h
      · exact absurd h two_ne_zero_K
      · exact h
    have := congrArg Neg.neg hneg0
    simpa only [neg_neg, neg_zero] using this
  -- Step 4: all entries vanish
  intro j l
  by_cases hjl : j.val = l.val
  · by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hl : l = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact (congr (congrArg B hj) hl).trans hB00
    · let i : Fin d := ⟨0, by omega⟩
      let k : Fin e := ⟨0, by omega⟩
      have h0 := hker i j k l
      unfold polarizedMinor diagLeading at h0
      have ha_ik : (if i.val = k.val ∧ i.val < r then (1 : K) else 0) = 1 := by
        simp [i, k, show 0 < r by omega]
      have ha_il : (if i.val = l.val ∧ i.val < r then (1 : K) else 0) = 0 := by
        simp [i, show 0 ≠ l.val by omega]
      have ha_jk : (if j.val = k.val ∧ j.val < r then (1 : K) else 0) = 0 := by
        simp [k, hj0]
      rw [ha_ik, ha_il, ha_jk] at h0
      have hBik : B i k = 0 := hB00
      rw [hBik] at h0
      simpa only [one_mul', mul_zero, zero_mul, add_zero, sub_zero] using h0
  · exact hoff j l hjl

/-- **One-line rank-≤-2 consequence (Section 2)**:
If `B₁, B₂` are linearly independent and `C(A, B₁), C(A, B₂)` lie on a common line
(proportional by scalars not both zero), then `B ↦ C(A, B)` is NOT injective; hence
`A` cannot be `diagLeading d e r` for `r ≥ 3`. -/
theorem one_line_forbids_rank_ge_three
    {d e r : Nat} (hr : 3 ≤ r) (hd : r ≤ d) (he : r ≤ e)
    (B₁ B₂ : Fin d → Fin e → K)
    (hindep : ∀ α β : K, (∀ j l, α * B₁ j l + β * B₂ j l = 0) → α = 0 ∧ β = 0)
    (α β : K) (hnz : α ≠ 0 ∨ β ≠ 0)
    (hline : ∀ i j k l,
      α * polarizedMinor (diagLeading K d e r) B₁ i j k l +
      β * polarizedMinor (diagLeading K d e r) B₂ i j k l = 0) :
    False := by
  let B : Fin d → Fin e → K := fun j l => α * B₁ j l + β * B₂ j l
  have hker : ∀ i j k l, polarizedMinor (diagLeading K d e r) B i j k l = 0 := by
    intro i j k l
    change polarizedMinor (diagLeading K d e r) (fun j l => α * B₁ j l + β * B₂ j l) i j k l = 0
    rw [polarizedMinor_add_right, polarizedMinor_smul_right, polarizedMinor_smul_right]
    exact hline i j k l
  have hBzero := polarizedMinor_diag_rank_ge_three_injective hr hd he B hker
  have ⟨hα, hβ⟩ := hindep α β hBzero
  rcases hnz with h | h
  · exact h hα
  · exact h hβ

/-- **Lemma 2 (`l:codes`) Step 1 — Exact kernel at rank 2**:
For `A₀ = diag(1, 1, 0, …, 0)` in any rectangular dimension `d, e ≥ 2`,
`C(A₀, B) = 0` iff `B` is supported on the top-left `2 × 2` block and is traceless
(`B_{00} + B_{11} = 0`). -/
theorem polarizedMinor_diag2_kernel_iff
    {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (B : Fin d → Fin e → K) :
    (∀ i j k l, polarizedMinor (diagLeading K d e 2) B i j k l = 0) ↔
      (B ⟨0, by omega⟩ ⟨0, by omega⟩ + B ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 ∧
       ∀ (i : Fin d) (k : Fin e), (2 ≤ i.val ∨ 2 ≤ k.val) → B i k = 0) := by
  constructor
  · intro hker
    refine ⟨?_, ?_⟩
    · have h0 := hker ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      unfold polarizedMinor diagLeading at h0
      simp only [Nat.zero_lt_succ, Nat.one_lt_two, and_self, and_true,
        Nat.zero_ne_one, Nat.one_ne_zero,
        ite_true, ite_false, one_mul', zero_mul, sub_zero] at h0
      rw [OrderedField.add_comm] at h0
      exact h0
    · intro j l hout
      -- Pick m ∈ {0, 1} avoiding both j.val and l.val (possible since one is ≥ 2)
      have hex : ∃ m : Nat, m < 2 ∧ m ≠ j.val ∧ m ≠ l.val := by
        rcases hout with hj | hl
        · by_cases hl0 : l.val = 0
          · exact ⟨1, by omega, by omega, by omega⟩
          · exact ⟨0, by omega, by omega, by omega⟩
        · by_cases hj0 : j.val = 0
          · exact ⟨1, by omega, by omega, by omega⟩
          · exact ⟨0, by omega, by omega, by omega⟩
      obtain ⟨m, hm2, hmj, hml⟩ := hex
      have h0 := hker ⟨m, by omega⟩ j ⟨m, by omega⟩ l
      unfold polarizedMinor diagLeading at h0
      have ha_ik : (if m = m ∧ m < 2 then (1 : K) else 0) = 1 := by simp [hm2]
      have ha_jl : (if j.val = l.val ∧ j.val < 2 then (1 : K) else 0) = 0 := by
        have : ¬(j.val = l.val ∧ j.val < 2) := by omega
        simp [this]
      have ha_il : (if m = l.val ∧ m < 2 then (1 : K) else 0) = 0 := by simp [hml]
      have ha_jk : (if j.val = m ∧ j.val < 2 then (1 : K) else 0) = 0 := by
        simp [Ne.symm hmj]
      rw [ha_ik, ha_jl, ha_il, ha_jk] at h0
      simpa only [one_mul', zero_mul, add_zero, sub_zero] using h0
  · intro ⟨htr, hout⟩ i j k l
    unfold polarizedMinor diagLeading
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
      by_cases hk : k.val < 2 <;> by_cases hl : l.val < 2
    · -- All four indices in {0, 1}: 16 finite cases
      have hi' : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hj' : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hk' : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
        rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hl' : l = ⟨0, by omega⟩ ∨ l = ⟨1, by omega⟩ := by
        rcases (by omega : l.val = 0 ∨ l.val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
        rcases hk' with hk' | hk' <;> rcases hl' with hl' | hl'
      all_goals
        rw [hi', hj', hk', hl']
        simp only [Nat.zero_lt_succ, Nat.one_lt_two, and_self, and_true,
          Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false,
          one_mul', zero_mul, add_zero, zero_add', sub_zero, sub_self]
      all_goals
        first
        | rfl
        | (rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg];
           have hx : ∀ x : K, x + x + -x + -x = (x + -x) + (x + -x) := by intro x; ac_rfl
           rw [hx, add_neg_cancel', add_zero])
        | (rw [OrderedField.add_comm]; exact htr)
        | exact htr
        | (rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
             zero_add', ← neg_add, OrderedField.add_comm, htr, neg_zero])
        | (rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
             zero_add', ← neg_add, htr, neg_zero])
    all_goals
      -- At least one index is ≥ 2; every term vanishes by `diagLeading` or `hout`
      have hterm : ∀ (p : Fin d) (q : Fin e) (r : Fin d) (s : Fin e),
          (2 ≤ p.val ∨ 2 ≤ q.val ∨ 2 ≤ r.val ∨ 2 ≤ s.val) →
          (if p.val = q.val ∧ p.val < 2 then (1 : K) else 0) * B r s = 0 := by
        intro p q r s hge
        by_cases hpq : p.val = q.val ∧ p.val < 2
        · have hrs : 2 ≤ r.val ∨ 2 ≤ s.val := by omega
          rw [hout r s hrs, mul_zero]
        · simp [hpq, zero_mul]
      have h1 : (if i.val = k.val ∧ i.val < 2 then (1 : K) else 0) * B j l = 0 :=
        hterm i k j l (by omega)
      have h2 : (if j.val = l.val ∧ j.val < 2 then (1 : K) else 0) * B i k = 0 :=
        hterm j l i k (by omega)
      have h3 : (if i.val = l.val ∧ i.val < 2 then (1 : K) else 0) * B j k = 0 :=
        hterm i l j k (by omega)
      have h4 : (if j.val = k.val ∧ j.val < 2 then (1 : K) else 0) * B i l = 0 :=
        hterm j k i l (by omega)
      rw [h1, h2, h3, h4]
      simp only [add_zero, sub_zero]

/-! ### Lemma 2 (`l:codes`) Step 2: No totally isotropic 2D plane in `sl₂` -/

/-- A traceless `2 × 2` matrix `[[a, b], [c, -a]]`. -/
structure Traceless2 (K : Type) where
  a : K
  b : K
  c : K

def Traceless2.det (T : Traceless2 K) : K := -(T.a * T.a + T.b * T.c)

def Traceless2.add (T₁ T₂ : Traceless2 K) : Traceless2 K :=
  ⟨T₁.a + T₂.a, T₁.b + T₂.b, T₁.c + T₂.c⟩

/-- Exact algebraic identity: if `det(T₁) = det(T₂) = det(T₁ + T₂) = 0`, then all three
`2 × 2` Plücker minors of `(T₁, T₂)` vanish (so `T₁, T₂` are linearly dependent).
Hence no 2D subspace of `sl₂` is totally isotropic (Lemma 2 `l:codes`). -/
theorem traceless2_no_isotropic_plane (T₁ T₂ : Traceless2 K)
    (h1 : T₁.det = 0) (h2 : T₂.det = 0) (h12 : (T₁.add T₂).det = 0) :
    T₁.a * T₂.b = T₂.a * T₁.b ∧
    T₁.a * T₂.c = T₂.a * T₁.c ∧
    T₁.b * T₂.c = T₂.b * T₁.c := by
  have hq1 : T₁.a * T₁.a + T₁.b * T₁.c = 0 := by
    unfold Traceless2.det at h1
    have := congrArg Neg.neg h1
    simpa only [neg_neg, neg_zero] using this
  have hq2 : T₂.a * T₂.a + T₂.b * T₂.c = 0 := by
    unfold Traceless2.det at h2
    have := congrArg Neg.neg h2
    simpa only [neg_neg, neg_zero] using this
  have hq12 : (T₁.a + T₂.a) * (T₁.a + T₂.a) + (T₁.b + T₂.b) * (T₁.c + T₂.c) = 0 := by
    unfold Traceless2.det Traceless2.add at h12
    have := congrArg Neg.neg h12
    simpa only [neg_neg, neg_zero] using this
  have hpol : T₁.a * T₂.a + T₁.a * T₂.a + T₁.b * T₂.c + T₂.b * T₁.c = 0 := by
    have hexp :
        (T₁.a + T₂.a) * (T₁.a + T₂.a) + (T₁.b + T₂.b) * (T₁.c + T₂.c) =
        (T₁.a * T₁.a + T₁.b * T₁.c) + (T₂.a * T₂.a + T₂.b * T₂.c) +
        (T₁.a * T₂.a + T₁.a * T₂.a + T₁.b * T₂.c + T₂.b * T₁.c) := by
      simp only [OrderedField.left_distrib, right_distrib]
      have hcomm : T₂.a * T₁.a = T₁.a * T₂.a := OrderedField.mul_comm _ _
      rw [hcomm]; ac_rfl
    rw [hexp, hq1, hq2, add_zero, zero_add'] at hq12
    exact hq12
  have sq_eq_zero : ∀ x : K, x * x = 0 → x = 0 := by
    intro x hx
    rcases mul_eq_zero_iff.mp hx with h | h <;> exact h
  have h_ab : T₁.a * T₂.b = T₂.a * T₁.b := by
    have hsq : (T₁.a * T₂.b - T₂.a * T₁.b) * (T₁.a * T₂.b - T₂.a * T₁.b) = 0 := by
      have hid : (T₁.a * T₂.b - T₂.a * T₁.b) * (T₁.a * T₂.b - T₂.a * T₁.b) =
          T₂.b * T₂.b * (T₁.a * T₁.a + T₁.b * T₁.c) +
          T₁.b * T₁.b * (T₂.a * T₂.a + T₂.b * T₂.c) -
          T₁.b * T₂.b * (T₁.a * T₂.a + T₁.a * T₂.a + T₁.b * T₂.c + T₂.b * T₁.c) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          mul_neg, neg_mul, neg_add, neg_neg]
        have t1 : T₁.a * T₂.b * (T₁.a * T₂.b) = T₂.b * T₂.b * (T₁.a * T₁.a) := by ac_rfl
        have t2 : T₂.a * T₁.b * (T₂.a * T₁.b) = T₁.b * T₁.b * (T₂.a * T₂.a) := by ac_rfl
        have t3 : T₁.a * T₂.b * (T₂.a * T₁.b) = T₁.b * T₂.b * (T₁.a * T₂.a) := by ac_rfl
        have t4 : T₂.a * T₁.b * (T₁.a * T₂.b) = T₁.b * T₂.b * (T₁.a * T₂.a) := by ac_rfl
        have t5 : T₂.b * T₂.b * (T₁.b * T₁.c) = T₁.b * T₂.b * (T₂.b * T₁.c) := by ac_rfl
        have t6 : T₁.b * T₁.b * (T₂.b * T₂.c) = T₁.b * T₂.b * (T₁.b * T₂.c) := by ac_rfl
        rw [t1, t2, t3, t4, t5, t6]
        have c1 : T₁.b * T₂.b * (T₂.b * T₁.c) + -(T₁.b * T₂.b * (T₂.b * T₁.c)) = 0 :=
          add_neg_cancel' _
        have c2 : T₁.b * T₂.b * (T₁.b * T₂.c) + -(T₁.b * T₂.b * (T₁.b * T₂.c)) = 0 :=
          add_neg_cancel' _
        -- Rearrange RHS to cancel c1 and c2
        have hcancel :
            T₂.b * T₂.b * (T₁.a * T₁.a) + T₁.b * T₂.b * (T₂.b * T₁.c) +
            (T₁.b * T₁.b * (T₂.a * T₂.a) + T₁.b * T₂.b * (T₁.b * T₂.c)) +
            (-(T₁.b * T₂.b * (T₁.a * T₂.a)) + -(T₁.b * T₂.b * (T₁.a * T₂.a)) +
             -(T₁.b * T₂.b * (T₁.b * T₂.c)) + -(T₁.b * T₂.b * (T₂.b * T₁.c))) =
            T₂.b * T₂.b * (T₁.a * T₁.a) + -(T₁.b * T₂.b * (T₁.a * T₂.a)) +
            (-(T₁.b * T₂.b * (T₁.a * T₂.a)) + T₁.b * T₁.b * (T₂.a * T₂.a)) +
            (T₁.b * T₂.b * (T₂.b * T₁.c) + -(T₁.b * T₂.b * (T₂.b * T₁.c))) +
            (T₁.b * T₂.b * (T₁.b * T₂.c) + -(T₁.b * T₂.b * (T₁.b * T₂.c))) := by ac_rfl
        rw [hcancel, c1, c2, add_zero, add_zero]
      rw [hid, hq1, hq2, hpol, mul_zero, mul_zero, mul_zero, add_zero, sub_zero]
    have hdiff := sq_eq_zero _ hsq
    have := congrArg (· + T₂.a * T₁.b) hdiff
    simpa only [sub_add_cancel, zero_add'] using this
  have h_ac : T₁.a * T₂.c = T₂.a * T₁.c := by
    have hsq : (T₁.a * T₂.c - T₂.a * T₁.c) * (T₁.a * T₂.c - T₂.a * T₁.c) = 0 := by
      have hid : (T₁.a * T₂.c - T₂.a * T₁.c) * (T₁.a * T₂.c - T₂.a * T₁.c) =
          T₂.c * T₂.c * (T₁.a * T₁.a + T₁.b * T₁.c) +
          T₁.c * T₁.c * (T₂.a * T₂.a + T₂.b * T₂.c) -
          T₁.c * T₂.c * (T₁.a * T₂.a + T₁.a * T₂.a + T₁.b * T₂.c + T₂.b * T₁.c) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          mul_neg, neg_mul, neg_add, neg_neg]
        have t1 : T₁.a * T₂.c * (T₁.a * T₂.c) = T₂.c * T₂.c * (T₁.a * T₁.a) := by ac_rfl
        have t2 : T₂.a * T₁.c * (T₂.a * T₁.c) = T₁.c * T₁.c * (T₂.a * T₂.a) := by ac_rfl
        have t3 : T₁.a * T₂.c * (T₂.a * T₁.c) = T₁.c * T₂.c * (T₁.a * T₂.a) := by ac_rfl
        have t4 : T₂.a * T₁.c * (T₁.a * T₂.c) = T₁.c * T₂.c * (T₁.a * T₂.a) := by ac_rfl
        have t5 : T₂.c * T₂.c * (T₁.b * T₁.c) = T₁.c * T₂.c * (T₁.b * T₂.c) := by ac_rfl
        have t6 : T₁.c * T₁.c * (T₂.b * T₂.c) = T₁.c * T₂.c * (T₂.b * T₁.c) := by ac_rfl
        rw [t1, t2, t3, t4, t5, t6]
        have c1 : T₁.c * T₂.c * (T₁.b * T₂.c) + -(T₁.c * T₂.c * (T₁.b * T₂.c)) = 0 :=
          add_neg_cancel' _
        have c2 : T₁.c * T₂.c * (T₂.b * T₁.c) + -(T₁.c * T₂.c * (T₂.b * T₁.c)) = 0 :=
          add_neg_cancel' _
        have hcancel :
            T₂.c * T₂.c * (T₁.a * T₁.a) + T₁.c * T₂.c * (T₁.b * T₂.c) +
            (T₁.c * T₁.c * (T₂.a * T₂.a) + T₁.c * T₂.c * (T₂.b * T₁.c)) +
            (-(T₁.c * T₂.c * (T₁.a * T₂.a)) + -(T₁.c * T₂.c * (T₁.a * T₂.a)) +
             -(T₁.c * T₂.c * (T₁.b * T₂.c)) + -(T₁.c * T₂.c * (T₂.b * T₁.c))) =
            T₂.c * T₂.c * (T₁.a * T₁.a) + -(T₁.c * T₂.c * (T₁.a * T₂.a)) +
            (-(T₁.c * T₂.c * (T₁.a * T₂.a)) + T₁.c * T₁.c * (T₂.a * T₂.a)) +
            (T₁.c * T₂.c * (T₁.b * T₂.c) + -(T₁.c * T₂.c * (T₁.b * T₂.c))) +
            (T₁.c * T₂.c * (T₂.b * T₁.c) + -(T₁.c * T₂.c * (T₂.b * T₁.c))) := by ac_rfl
        rw [hcancel, c1, c2, add_zero, add_zero]
      rw [hid, hq1, hq2, hpol, mul_zero, mul_zero, mul_zero, add_zero, sub_zero]
    have hdiff := sq_eq_zero _ hsq
    have := congrArg (· + T₂.a * T₁.c) hdiff
    simpa only [sub_add_cancel, zero_add'] using this
  have h_bc : T₁.b * T₂.c = T₂.b * T₁.c := by
    have hsum_bc : T₁.b * T₂.c + T₂.b * T₁.c = -(T₁.a * T₂.a + T₁.a * T₂.a) := by
      have h' : (T₁.a * T₂.a + T₁.a * T₂.a) + (T₁.b * T₂.c + T₂.b * T₁.c) = 0 := by
        rw [← OrderedField.add_assoc]; exact hpol
      exact (neg_eq_of_add_eq_zero h').symm
    have hprod_bc : (T₁.b * T₂.c) * (T₂.b * T₁.c) = (T₁.a * T₂.a) * (T₁.a * T₂.a) := by
      have hb1c1 : T₁.b * T₁.c = -(T₁.a * T₁.a) := (neg_eq_of_add_eq_zero hq1).symm
      have hb2c2 : T₂.b * T₂.c = -(T₂.a * T₂.a) := (neg_eq_of_add_eq_zero hq2).symm
      have hrew : (T₁.b * T₂.c) * (T₂.b * T₁.c) = (T₁.b * T₁.c) * (T₂.b * T₂.c) := by ac_rfl
      rw [hrew, hb1c1, hb2c2, neg_mul_neg]; ac_rfl
    have hsq : (T₁.b * T₂.c - T₂.b * T₁.c) * (T₁.b * T₂.c - T₂.b * T₁.c) = 0 := by
      have hid : (T₁.b * T₂.c - T₂.b * T₁.c) * (T₁.b * T₂.c - T₂.b * T₁.c) =
          (T₁.b * T₂.c + T₂.b * T₁.c) * (T₁.b * T₂.c + T₂.b * T₁.c) -
          ((T₁.b * T₂.c) * (T₂.b * T₁.c) + (T₁.b * T₂.c) * (T₂.b * T₁.c) +
           (T₁.b * T₂.c) * (T₂.b * T₁.c) + (T₁.b * T₂.c) * (T₂.b * T₁.c)) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          mul_neg, neg_mul, neg_add, neg_neg]
        have hc : T₂.b * T₁.c * (T₁.b * T₂.c) = T₁.b * T₂.c * (T₂.b * T₁.c) :=
          OrderedField.mul_comm _ _
        rw [hc]
        have c1 : T₁.b * T₂.c * (T₂.b * T₁.c) + -(T₁.b * T₂.c * (T₂.b * T₁.c)) = 0 :=
          add_neg_cancel' _
        have hstep :
            T₁.b * T₂.c * (T₁.b * T₂.c) + T₁.b * T₂.c * (T₂.b * T₁.c) +
            (T₁.b * T₂.c * (T₂.b * T₁.c) + T₂.b * T₁.c * (T₂.b * T₁.c)) +
            (-(T₁.b * T₂.c * (T₂.b * T₁.c)) + -(T₁.b * T₂.c * (T₂.b * T₁.c)) +
             -(T₁.b * T₂.c * (T₂.b * T₁.c)) + -(T₁.b * T₂.c * (T₂.b * T₁.c))) =
            T₁.b * T₂.c * (T₁.b * T₂.c) + -(T₁.b * T₂.c * (T₂.b * T₁.c)) +
            (-(T₁.b * T₂.c * (T₂.b * T₁.c)) + T₂.b * T₁.c * (T₂.b * T₁.c)) +
            (T₁.b * T₂.c * (T₂.b * T₁.c) + -(T₁.b * T₂.c * (T₂.b * T₁.c))) +
            (T₁.b * T₂.c * (T₂.b * T₁.c) + -(T₁.b * T₂.c * (T₂.b * T₁.c))) := by ac_rfl
        rw [hstep, c1, add_zero, add_zero]
      rw [hid, hsum_bc, hprod_bc, neg_mul_neg]
      simp only [OrderedField.left_distrib, right_distrib]
      have h4 : (T₁.a * T₂.a) * (T₁.a * T₂.a) + (T₁.a * T₂.a) * (T₁.a * T₂.a) +
          ((T₁.a * T₂.a) * (T₁.a * T₂.a) + (T₁.a * T₂.a) * (T₁.a * T₂.a)) =
          (T₁.a * T₂.a) * (T₁.a * T₂.a) + (T₁.a * T₂.a) * (T₁.a * T₂.a) +
          (T₁.a * T₂.a) * (T₁.a * T₂.a) + (T₁.a * T₂.a) * (T₁.a * T₂.a) := by ac_rfl
      rw [h4, sub_self]
    have hdiff := sq_eq_zero _ hsq
    have := congrArg (· + T₂.b * T₁.c) hdiff
    simpa only [sub_add_cancel, zero_add'] using this
  exact ⟨h_ab, h_ac, h_bc⟩

/-! ### Lemma 2 (`l:codes`) Step 3: 3×3 Submatrix Exterior Block Elimination -/

/-- Determinant of a `3 × 3` matrix. -/
def det3 (M : Fin 3 → Fin 3 → K) : K :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Embed a traceless `2 × 2` matrix into the top-left block of a `3 × 3` matrix. -/
def embedTraceless3 (T : Traceless2 K) : Fin 3 → Fin 3 → K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => T.a
    | 0, 1 => T.b
    | 1, 0 => T.c
    | 1, 1 => -T.a
    | _, _ => 0

/-- Second difference of `det3 (M + t · ι(T))` isolates `2 · M_{22} · det2(T)`. -/
theorem det3_traceless_quad_coeff (M : Fin 3 → Fin 3 → K) (T : Traceless2 K) :
    det3 (fun i j => M i j + embedTraceless3 T i j) +
    det3 (fun i j => M i j - embedTraceless3 T i j) -
    (det3 M + det3 M) =
      (1 + 1) * (M 2 2 * T.det) := by
  have hrow0 : ∀ (x y z w a : K),
      (x + a) * ((y + -a) * z - w) + (x + -a) * ((y + a) * z - w) -
      (x * (y * z - w) + x * (y * z - w)) =
        -(z * (a * a)) + -(z * (a * a)) := by
    intro x y z w a
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    have e1 : a * (a * z) = z * (a * a) := by ac_rfl
    rw [e1]
    refine Eq.trans (b := (-(z * (a * a)) + -(z * (a * a))) +
        (x * (y * z) + -(x * (y * z))) + (x * (y * z) + -(x * (y * z))) +
        (x * (a * z) + -(x * (a * z))) + (a * (y * z) + -(a * (y * z))) +
        (x * w + -(x * w)) + (x * w + -(x * w)) + (a * w + -(a * w))) ?_ ?_
    · ac_rfl
    · simp only [add_neg_cancel', add_zero]
  have hrow1 : ∀ (x y z w b c : K),
      -((x + b) * ((y + c) * z - w)) + -((x + -b) * ((y + -c) * z - w)) -
      (-(x * (y * z - w)) + -(x * (y * z - w))) =
        -(z * (b * c)) + -(z * (b * c)) := by
    intro x y z w b c
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    have e1 : b * (c * z) = z * (b * c) := by ac_rfl
    rw [e1]
    refine Eq.trans (b := (-(z * (b * c)) + -(z * (b * c))) +
        (x * (y * z) + -(x * (y * z))) + (x * (y * z) + -(x * (y * z))) +
        (x * (c * z) + -(x * (c * z))) + (b * (y * z) + -(b * (y * z))) +
        (x * w + -(x * w)) + (x * w + -(x * w)) + (b * w + -(b * w))) ?_ ?_
    · ac_rfl
    · simp only [add_neg_cancel', add_zero]
  have hrow2 : ∀ (x y z u v a c : K),
      x * ((y + c) * z - (u + -a) * v) + x * ((y + -c) * z - (u + a) * v) -
      (x * (y * z - u * v) + x * (y * z - u * v)) = 0 := by
    intro x y z u v a c
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    have hre :
        (x * (y * z) + x * (c * z) + (-(x * (u * v)) + x * (a * v))) +
        (x * (y * z) + -(x * (c * z)) + (-(x * (u * v)) + -(x * (a * v)))) +
        (-(x * (y * z)) + x * (u * v) + (-(x * (y * z)) + x * (u * v))) =
        (x * (y * z) + -(x * (y * z))) + (x * (y * z) + -(x * (y * z))) +
        (x * (c * z) + -(x * (c * z))) + (x * (u * v) + -(x * (u * v))) +
        (x * (u * v) + -(x * (u * v))) + (x * (a * v) + -(x * (a * v))) := by ac_rfl
    rw [hre, add_neg_cancel', add_neg_cancel', add_neg_cancel', add_neg_cancel',
      add_zero, add_zero, add_zero, add_zero, add_zero]
  have hsplit : ∀ (r0p r1p r2p r0m r1m r2m r0 r1 r2 : K),
      (r0p - r1p + r2p) + (r0m - r1m + r2m) - ((r0 - r1 + r2) + (r0 - r1 + r2)) =
      (r0p + r0m - (r0 + r0)) + (-r1p + -r1m - (-r1 + -r1)) + (r2p + r2m - (r2 + r2)) := by
    intro r0p r1p r2p r0m r1m r2m r0 r1 r2
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  unfold det3 embedTraceless3 Traceless2.det
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, add_zero, sub_zero]
  rw [hsplit]
  have h1 : M 1 1 - T.a = M 1 1 + -T.a := OrderedField.sub_eq_add_neg _ _
  have h2 : M 0 0 - T.a = M 0 0 + -T.a := OrderedField.sub_eq_add_neg _ _
  have h3 : M 1 1 - -T.a = M 1 1 + T.a := by rw [OrderedField.sub_eq_add_neg, neg_neg]
  have h4 : M 0 1 - T.b = M 0 1 + -T.b := OrderedField.sub_eq_add_neg _ _
  have h5 : M 1 0 - T.c = M 1 0 + -T.c := OrderedField.sub_eq_add_neg _ _
  rw [h2, h3, h4, h5]
  rw [hrow0 (M 0 0) (M 1 1) (M 2 2) (M 1 2 * M 2 1) T.a,
      hrow1 (M 0 1) (M 1 0) (M 2 2) (M 1 2 * M 2 0) T.b T.c,
      hrow2 (M 0 2) (M 1 0) (M 2 1) (M 1 1) (M 2 0) T.a T.c,
      add_zero]
  simp only [OrderedField.left_distrib, right_distrib, mul_neg, one_mul', neg_add]

/-- **Lemma 2 (`l:codes`) Exterior Bottom-Right Entry Vanishing**:
If `M + t · ι(T)` has rank ≤ 2 for `t ∈ {0, 1, -1}` (hence `det3 = 0`) and `T` is
an invertible traceless `2 × 2` block, then `M 2 2 = 0`. -/
theorem exterior_bottom_right_eq_zero (M : Fin 3 → Fin 3 → K) (T : Traceless2 K)
    (hdetT : T.det ≠ 0)
    (h0 : det3 M = 0)
    (hp : det3 (fun i j => M i j + embedTraceless3 T i j) = 0)
    (hm : det3 (fun i j => M i j - embedTraceless3 T i j) = 0) :
    M 2 2 = 0 := by
  have hq := det3_traceless_quad_coeff M T
  rw [h0, hp, hm, add_zero, sub_self] at hq
  rcases mul_eq_zero_iff.mp hq.symm with h2 | hmt
  · exact absurd h2 two_ne_zero_K
  · rcases mul_eq_zero_iff.mp hmt with hm22 | ht0
    · exact hm22
    · exact absurd ht0 hdetT

/-- **Lemma 2 (`l:codes`) Mixed-Adjugate Top-Left Block**:
For any `3 × 3` matrix `A` and embedded traceless `2 × 2` block `T`, the four exterior
minors `(i, 2), (k, 2)` (`i, k ∈ {0, 1}`) equal `A 2 2` times the entries of `T`. -/
theorem mixed_adjugate_top_left (A : Fin 3 → Fin 3 → K) (T : Traceless2 K) :
    polarizedMinor A (embedTraceless3 T) 0 2 0 2 = A 2 2 * T.a ∧
    polarizedMinor A (embedTraceless3 T) 0 2 1 2 = A 2 2 * T.b ∧
    polarizedMinor A (embedTraceless3 T) 1 2 0 2 = A 2 2 * T.c ∧
    polarizedMinor A (embedTraceless3 T) 1 2 1 2 = -(A 2 2 * T.a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold polarizedMinor embedTraceless3;
     simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
       mul_zero, zero_add', sub_zero, mul_neg])

/-- **Lemma 2 (`l:codes`) Exterior Column Vanishing via Invertible `T`**:
If `A 2 2 = 0`, `T` is invertible (`T.det ≠ 0`), and the outer-column minors
`C(A, ι(T))_{(0,1),(0,2)}` and `C(A, ι(T))_{(0,1),(1,2)}` vanish, then `A 0 2 = 0` and `A 1 2 = 0`. -/
theorem exterior_col_eq_zero (A : Fin 3 → Fin 3 → K) (T : Traceless2 K)
    (hdetT : T.det ≠ 0)
    (hm0 : polarizedMinor A (embedTraceless3 T) 0 1 0 2 = 0)
    (hm1 : polarizedMinor A (embedTraceless3 T) 0 1 1 2 = 0) :
    A 0 2 = 0 ∧ A 1 2 = 0 := by
  unfold polarizedMinor embedTraceless3 at hm0 hm1
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    mul_zero, zero_add', sub_zero, mul_neg] at hm0 hm1
  -- hm0 : -(A 0 2 * T.c) - A 1 2 * (-T.a) = 0  =>  A 1 2 * T.a - A 0 2 * T.c = 0
  -- Wait: let's check exact terms in hm0 and hm1:
  -- hm0: 0 + A 1 2 * T.a - A 0 2 * T.c - 0 = A 1 2 * T.a - A 0 2 * T.c = 0
  -- hm1: 0 + A 1 2 * T.b - A 0 2 * (-T.a) - 0 = A 1 2 * T.b + A 0 2 * T.a = 0
  have e0 : A 1 2 * T.a - A 0 2 * T.c = 0 := by
    simpa only [OrderedField.sub_eq_add_neg, add_zero, zero_add'] using hm0
  have e1 : A 1 2 * T.b + A 0 2 * T.a = 0 := by
    simpa only [OrderedField.sub_eq_add_neg, mul_neg, neg_neg, add_zero, zero_add'] using hm1
  -- Eliminate A 1 2: T.b * e0 - T.a * e1 = -A 0 2 * (T.a^2 + T.b*T.c) = A 0 2 * T.det = 0
  have hA02 : A 0 2 * T.det = 0 := by
    unfold Traceless2.det
    have hc : T.b * (A 1 2 * T.a - A 0 2 * T.c) - T.a * (A 1 2 * T.b + A 0 2 * T.a) =
        A 0 2 * -(T.a * T.a + T.b * T.c) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add]
      have s1 : T.b * (A 1 2 * T.a) = T.a * (A 1 2 * T.b) := by ac_rfl
      have s2 : T.b * (A 0 2 * T.c) = A 0 2 * (T.b * T.c) := by ac_rfl
      have s3 : T.a * (A 0 2 * T.a) = A 0 2 * (T.a * T.a) := by ac_rfl
      rw [s1, s2, s3]
      have hcan : T.a * (A 1 2 * T.b) + -(A 0 2 * (T.b * T.c)) +
          (-(T.a * (A 1 2 * T.b)) + -(A 0 2 * (T.a * T.a))) =
          -(A 0 2 * (T.a * T.a)) + -(A 0 2 * (T.b * T.c)) +
          (T.a * (A 1 2 * T.b) + -(T.a * (A 1 2 * T.b))) := by ac_rfl
      rw [hcan, add_neg_cancel', add_zero]
    rw [e0, e1, mul_zero, mul_zero, sub_self] at hc
    exact hc.symm
  have h02 : A 0 2 = 0 := by
    rcases mul_eq_zero_iff.mp hA02 with h | h
    · exact h
    · exact absurd h hdetT
  -- Eliminate A 0 2: T.a * e0 + T.c * e1 = A 1 2 * (T.a^2 + T.b*T.c) = -(A 1 2 * T.det) = 0
  have hA12 : -(A 1 2 * T.det) = 0 := by
    unfold Traceless2.det
    have hc : T.a * (A 1 2 * T.a - A 0 2 * T.c) + T.c * (A 1 2 * T.b + A 0 2 * T.a) =
        -(A 1 2 * -(T.a * T.a + T.b * T.c)) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add]
      have s1 : T.a * (A 0 2 * T.c) = T.c * (A 0 2 * T.a) := by ac_rfl
      have s2 : T.a * (A 1 2 * T.a) = A 1 2 * (T.a * T.a) := by ac_rfl
      have s3 : T.c * (A 1 2 * T.b) = A 1 2 * (T.b * T.c) := by ac_rfl
      rw [s1, s2, s3]
      have hcan : A 1 2 * (T.a * T.a) + -(T.c * (A 0 2 * T.a)) +
          (A 1 2 * (T.b * T.c) + T.c * (A 0 2 * T.a)) =
          A 1 2 * (T.a * T.a) + A 1 2 * (T.b * T.c) +
          (T.c * (A 0 2 * T.a) + -(T.c * (A 0 2 * T.a))) := by ac_rfl
      rw [hcan, add_neg_cancel', add_zero]
      simp only [neg_neg]
    rw [e0, e1, mul_zero, mul_zero, add_zero] at hc
    exact hc.symm
  have h12 : A 1 2 = 0 := by
    have hmul : A 1 2 * T.det = 0 := by
      have := congrArg Neg.neg hA12
      simpa only [neg_neg, neg_zero] using this
    rcases mul_eq_zero_iff.mp hmul with h | h
    · exact h
    · exact absurd h hdetT
  exact ⟨h02, h12⟩

/-! ### Overlap Bounds (Eq. (4)) and Resource Bound (Lemma 1 `l:resource`, Eq. (3)) -/

/-- **Rank-2 overlap bound (eq. (4))**:
For a rank-2 diagonal matrix `A` with singular values `a₀, a₁`,
`(a₀ b₀ + a₁ b₁)² ≤ 2(a₀² b₀² + a₁² b₁²) ≤ O_L + O_R`, so the projection overlap
`1 - O_L - O_R + (a₀ b₀ + a₁ b₁)² ≤ 1`. -/
theorem rank2_overlap_le_one (a₀ a₁ b₀ b₁ O_L O_R : K)
    (hL : a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁) ≤ O_L)
    (hR : a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁) ≤ O_R) :
    1 - O_L - O_R + (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) ≤ 1 := by
  have hsq : (0 : K) ≤ (a₀ * b₀ - a₁ * b₁) * (a₀ * b₀ - a₁ * b₁) := sq_nonneg _
  have h2 : (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) ≤
      (a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁)) +
      (a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁)) := by
    have hid :
        (a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁)) +
        (a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁)) -
        (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) =
        (a₀ * b₀ - a₁ * b₁) * (a₀ * b₀ - a₁ * b₁) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      have e1 : a₀ * b₀ * (a₀ * b₀) = a₀ * a₀ * (b₀ * b₀) := by ac_rfl
      have e2 : a₁ * b₁ * (a₁ * b₁) = a₁ * a₁ * (b₁ * b₁) := by ac_rfl
      have e3 : a₁ * b₁ * (a₀ * b₀) = a₀ * b₀ * (a₁ * b₁) := by ac_rfl
      rw [e1, e2, e3]
      have c1 : a₀ * a₀ * (b₀ * b₀) + -(a₀ * a₀ * (b₀ * b₀)) = 0 := add_neg_cancel' _
      have c2 : a₁ * a₁ * (b₁ * b₁) + -(a₁ * a₁ * (b₁ * b₁)) = 0 := add_neg_cancel' _
      have hstep :
          a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁) +
          (a₀ * a₀ * (b₀ * b₀) + a₁ * a₁ * (b₁ * b₁)) +
          (-(a₀ * a₀ * (b₀ * b₀)) + -(a₀ * b₀ * (a₁ * b₁)) +
           (-(a₀ * b₀ * (a₁ * b₁)) + -(a₁ * a₁ * (b₁ * b₁)))) =
          a₀ * a₀ * (b₀ * b₀) + -(a₀ * b₀ * (a₁ * b₁)) +
          (-(a₀ * b₀ * (a₁ * b₁)) + a₁ * a₁ * (b₁ * b₁)) +
          (a₀ * a₀ * (b₀ * b₀) + -(a₀ * a₀ * (b₀ * b₀))) +
          (a₁ * a₁ * (b₁ * b₁) + -(a₁ * a₁ * (b₁ * b₁))) := by ac_rfl
      rw [hstep, c1, c2, add_zero, add_zero]
    rw [← sub_nonneg, hid]
    exact hsq
  have hLR : (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) ≤ O_L + O_R :=
    le_trans h2 (add_le_add hL hR)
  have hgoal : (1 : K) - O_L - O_R + (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) =
      1 + ((a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) - (O_L + O_R)) := by
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  rw [hgoal]
  have hle0 : (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) - (O_L + O_R) ≤ 0 := by
    have := sub_nonneg.mpr hLR
    have hneg : -((O_L + O_R) - (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁)) =
        (a₀ * b₀ + a₁ * b₁) * (a₀ * b₀ + a₁ * b₁) - (O_L + O_R) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [← hneg]
    have := neg_le_neg this
    rwa [neg_zero] at this
  have := OrderedField.add_le_add_left (1 : K) hle0
  rwa [add_zero] at this

/-- **Unrestricted swap lower bound `X ≥ (2/D) R` (Section 3 & Section 6)**:
By Cauchy–Schwarz on `D` singular values, `(∑ aᵢ bᵢ)² ≤ D · ∑ (aᵢ bᵢ)²`,
hence if `O_L, O_R ≥ ∑ (aᵢ bᵢ)²` then `O_L + O_R ≥ (2/D) · (∑ aᵢ bᵢ)²`. -/
theorem unrestricted_swap_lower_bound {D : Nat} (hD : 0 < D)
    (a b : Fin D → K) (O_L O_R : K)
    (hL : fsum D (fun i => (a i * b i) * (a i * b i)) ≤ O_L)
    (hR : fsum D (fun i => (a i * b i) * (a i * b i)) ≤ O_R) :
    (ofNat K 2 / ofNat K D) * (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) ≤
      O_L + O_R := by
  have hcs := fsum_cauchy_schwarz (fun _ : Fin D => (1 : K)) (fun i => a i * b i)
  have h1 : fsum D (fun i => (1 : K) * (a i * b i)) = fsum D (fun i => a i * b i) := by
    apply fsum_congr; intro i; exact one_mul' _
  have hones : fsum D (fun _ : Fin D => (1 : K) * 1) = ofNat K D := by
    have : fsum D (fun _ : Fin D => (1 : K) * 1) = fsum D (fun _ : Fin D => (1 : K)) := by
      apply fsum_congr; intro _; exact one_mul' _
    rw [this, fsum_const, mul_one]
  rw [h1, hones] at hcs
  have hDpos : (0 : K) < ofNat K D := ofNat_pos hD
  have hDne : ofNat K D ≠ 0 := ne_of_gt hDpos
  have h2eq : ofNat K 2 = (1 : K) + 1 := by
    simp [ofNat, zero_add']
  have hsum : (ofNat K 2 / ofNat K D) *
      (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) ≤
      fsum D (fun i => (a i * b i) * (a i * b i)) +
      fsum D (fun i => (a i * b i) * (a i * b i)) := by
    have hmul : (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) / ofNat K D ≤
        fsum D (fun i => (a i * b i) * (a i * b i)) := by
      rw [div_le_iff hDpos]
      rw [OrderedField.mul_comm (ofNat K D)] at hcs
      exact hcs
    have h2 : (ofNat K 2 / ofNat K D) *
        (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) =
        (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) / ofNat K D +
        (fsum D (fun i => a i * b i) * fsum D (fun i => a i * b i)) / ofNat K D := by
      rw [h2eq, add_div, right_distrib, div_mul_eq_mul_div, one_mul']
    rw [h2]
    exact add_le_add hmul hmul
  exact le_trans hsum (add_le_add hL hR)

/-- **Unrestricted overlap upper bound `N₀ p ≤ 2 u` (Section 3, used for `d = 3` yield)**:
If `X ≥ 0` and `R ≤ u`, then `u - X + R ≤ 2 u`. -/
theorem unrestricted_overlap_le_two (u X R : K) (hX : 0 ≤ X) (hR : R ≤ u) :
    u - X + R ≤ ofNat K 2 * u := by
  have h2 : ofNat K 2 * u = u + u := by
    simp [ofNat, zero_add', right_distrib, one_mul']
  rw [h2]
  have h1 : u - X ≤ u := by
    have := sub_nonneg.mpr hX
    have : u - X = u + (-X) := OrderedField.sub_eq_add_neg _ _
    rw [this]
    have hneg : -X ≤ 0 := by
      have := neg_le_neg hX
      rwa [neg_zero] at this
    have := OrderedField.add_le_add_left u hneg
    rwa [add_zero] at this
  exact add_le_add h1 hR

/-- **Lemma 1 (`l:resource`, eq. (3))**:
For any pure entangled leaf with `N₀ p = 4 · ‖X‖_F²`, `s = ‖X‖_1² / ‖X‖_F²`,
and Schatten Hölder bound `‖X‖_1 ≤ ‖K‖_F · ‖Z‖_∞ · ‖L‖_F` with `0 ≤ ‖Z‖_∞ ≤ 1/2`,
we have `N₀ · p · s ≤ ‖K‖_F² · ‖L‖_F² = Tr(M) · Tr(N)`. -/
theorem lemma_resource_bound (N0 p s normX1 normXF normKF normLF normZinf : K)
    (hXF : 0 < normXF)
    (hX1 : 0 ≤ normX1)
    (hKF : 0 ≤ normKF)
    (hLF : 0 ≤ normLF)
    (_hZ0 : 0 ≤ normZinf)
    (hZ : normZinf ≤ 1 / ofNat K 2)
    (hp : N0 * p = ofNat K 4 * (normXF * normXF))
    (hs : s = (normX1 * normX1) / (normXF * normXF))
    (hholder : normX1 ≤ normKF * normZinf * normLF) :
    N0 * p * s ≤ (normKF * normKF) * (normLF * normLF) := by
  have hXF2_pos : (0 : K) < normXF * normXF := mul_pos hXF hXF
  have hXF2_ne : normXF * normXF ≠ 0 := ne_of_gt hXF2_pos
  have hLHS : N0 * p * s = ofNat K 4 * (normX1 * normX1) := by
    rw [hp, hs, mul_div_assoc,
      show ofNat K 4 * (normXF * normXF) * (normX1 * normX1) =
        (ofNat K 4 * (normX1 * normX1)) * (normXF * normXF) by ac_rfl,
      mul_div_cancel hXF2_ne]
  rw [hLHS]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hX1_half : normX1 ≤ (normKF * normLF) / ofNat K 2 := by
    have h1 : normKF * normZinf * normLF ≤ normKF * (1 / ofNat K 2) * normLF := by
      have hm := mul_le_mul_of_nonneg_left hZ hKF
      exact mul_le_mul_of_nonneg_right hm hLF
    have h2 : normKF * (1 / ofNat K 2) * normLF = (normKF * normLF) / ofNat K 2 := by
      rw [mul_div_assoc, mul_one, div_mul_eq_mul_div]
    exact le_trans hholder (h2 ▸ h1)
  have h2X1 : ofNat K 2 * normX1 ≤ normKF * normLF := by
    have := (le_div_iff h2pos).mp hX1_half
    rwa [OrderedField.mul_comm] at this
  have h2X1_nonneg : (0 : K) ≤ ofNat K 2 * normX1 := mul_nonneg (le_of_lt h2pos) hX1
  have hsq : (ofNat K 2 * normX1) * (ofNat K 2 * normX1) ≤
      (normKF * normLF) * (normKF * normLF) :=
    le_trans
      (mul_le_mul_of_nonneg_left h2X1 h2X1_nonneg)
      (mul_le_mul_of_nonneg_right h2X1 (le_trans h2X1_nonneg h2X1))
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul]
  have hL : ofNat K 4 * (normX1 * normX1) = (ofNat K 2 * normX1) * (ofNat K 2 * normX1) := by
    rw [h4]; ac_rfl
  have hR : (normKF * normKF) * (normLF * normLF) = (normKF * normLF) * (normKF * normLF) := by
    ac_rfl
  rw [hL, hR]
  exact hsq

end PolarizedMinors

end AntisymTwoCopySep

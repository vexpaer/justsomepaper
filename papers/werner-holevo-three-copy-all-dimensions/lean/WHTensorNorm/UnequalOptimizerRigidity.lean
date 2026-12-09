import WHTensorNorm.RatBasic
import WHTensorNorm.UnequalFiveSixAndQutritFourth

/-!
# Optimizer Rigidity in Unequal Five- and Six-Site Werner–Holevo Profiles

Formalizes the complete analytic and algebraic rigidity framework from:
- `mixed-unequal-optimizer-rigidity/unequal-optimizer-rigidity.tex` (v1.26.0, `d ∈ {3, 4}`)
- Equality-case sections of `uniform-five-dimensional-fourth.tex` (v1.27.0, `d = 5`) and
  `uniform-six-dimensional-fourth.tex` (v1.28.0, `d = 6`)

All theorems are proved for general `d ≥ 3` over an arbitrary `OrderedField K` (zero Mathlib,
standard Lean 4 axioms only):
1. **Newton equality dichotomy & purity separation**: vanishing of the three-replica Newton
   probe `(d + 1) S_1 S_2 - S_1^3 - d S_3 = 0` on a nonnegative nonzero spectrum in dimension
   `d ≥ 3` forces every marginal to be either pure (rank 1, purity `1`) or flat of full rank
   `d` (purity `1/d`), strictly forbidding any rank-2 marginal.
2. **Product-subspace lemma**: every additive space of rank-`≤ 1` matrices in `K^{m × n}`
   has either a common left factor or a common right factor.
3. **Rectangular Bell obstruction (Lemma 1 of v1.26.0)**: for any `d ≥ 3`, complex
   polarization of a linear space of flat-first-marginal Bell amplitudes (`M M* ∝ I_d`)
   forces Hilbert–Schmidt orthogonal amplitudes to have pairwise orthogonal rowspaces
   (`M_r M_s* = 0`), yielding an explicit rank-1 covector projection `w = M_0* e_0 + M_1* e_1`
   whose conditioned marginal on `ℂ^d` is exact diagonal `diag(c_0^2, c_1^2, 0, ..., 0)` of
   rank 2 — contradicting the Newton dichotomy.
4. **Six-factor equality & exact singlet-slice criterion**: exact equality characterization
   in the rank-`f` trace-out transfer (`1 - Tr σ^2 ≤ 1 - 1/f` iff `σ` is uniform of rank `f`),
   exterior-square Schmidt rank `C(r, 2) > 1` for `r ≥ 3` vs. `C(2, 2) = 1`, and the exact
   `f = 2` singlet-slice upper bound and iff equality criterion (opposite slice norm
   agreement, five-site cross-slice optimality, and triangle equality).
-/

namespace WHTensorNorm

namespace UnequalOptimizerRigidity

open OrderedField
open UnequalQutritFourth

variable {K : Type} [OrderedField K]

-- ============================================================================
-- Helper lemmas over OrderedField K
-- ============================================================================

private theorem add_nonneg_of_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) :
    (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

private theorem add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) :
    (0 : K) < a + b := by
  have h := add_le_add (le_refl a) hb
  rw [add_zero] at h
  exact lt_of_lt_of_le ha h

private theorem add_pos_of_nonneg_of_pos {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) :
    (0 : K) < a + b := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

private theorem sq_nonneg' (x : K) : (0 : K) ≤ x * x := by
  by_cases h : (0 : K) ≤ x
  · exact mul_nonneg h h
  · have hx : x ≤ 0 := le_of_lt (lt_of_not_le h)
    have hnx : (0 : K) ≤ -x := neg_nonneg_of_nonpos hx
    have hsq : (0 : K) ≤ (-x) * (-x) := mul_nonneg hnx hnx
    rwa [neg_mul_neg] at hsq

private theorem sq_pos_of_ne_zero {x : K} (hx : x ≠ 0) : (0 : K) < x * x := by
  by_cases h : (0 : K) < x
  · exact mul_pos h h
  · have hle : x ≤ 0 := by
      by_cases h1 : x ≤ 0
      · exact h1
      · exact False.elim (h (lt_of_not_le h1))
    have hlt : x < 0 := by
      by_cases h1 : x < 0
      · exact h1
      · exfalso
        have hge : (0 : K) ≤ x := by
          by_cases h2 : (0 : K) ≤ x
          · exact h2
          · exact False.elim (h1 (lt_of_not_le h2))
        exact hx (le_antisymm hle hge)
    have hnx : (0 : K) < -x := by
      have hsub : (0 : K) < 0 - x := sub_pos.mpr hlt
      rwa [sub_eq_add_neg, zero_add'] at hsub
    have hsq : (0 : K) < (-x) * (-x) := mul_pos hnx hnx
    rwa [neg_mul_neg] at hsq

private theorem sq_eq_zero_iff {x : K} : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · exact False.elim (ne_of_gt (sq_pos_of_ne_zero hx) h)
  · intro h; rw [h, zero_mul]

private theorem add_eq_zero_iff_of_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha0 : a = 0 := by
      apply le_antisymm _ ha
      have h1 := add_le_add (le_refl a) hb
      rw [add_zero, h] at h1
      exact h1
    have hb0 : b = 0 := by
      rw [ha0, zero_add'] at h; exact h
    exact ⟨ha0, hb0⟩
  · rintro ⟨ha0, hb0⟩; rw [ha0, hb0, add_zero]

private theorem neg_add_cancel'' (a : K) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel']

private theorem fsum_neg' {n : Nat} (f : Fin n → K) :
    fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => simp only [fsum, neg_zero]
  | succ m ih => simp only [fsum, neg_add, ih]

private theorem fsum_eq_zero_iff_of_nonneg {n : Nat} {f : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) :
    fsum n f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      simp only [fsum] at hsum
      have hpref : (0 : K) ≤ fsum m (fun i => f i.castSucc) :=
        fsum_nonneg (fun i => hf i.castSucc)
      have hlast : (0 : K) ≤ f (Fin.last m) := hf (Fin.last m)
      rcases (add_eq_zero_iff_of_nonneg hpref hlast).mp hsum with ⟨hp0, hl0⟩
      have ih' := ih (fun i => hf i.castSucc) hp0
      intro i
      by_cases hi : i.val < m
      · have heq : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [heq]; exact ih' ⟨i.val, hi⟩
      · have hi2 := i.isLt
        have heq : i = Fin.last m := Fin.ext (by show i.val = m; omega)
        rw [heq]; exact hl0
  · intro hz
    have hcongr : fsum n f = fsum n (fun _ => (0 : K)) := by
      apply fsum_congr; intro i; exact hz i
    rw [hcongr, fsum_zero]

private theorem fsum_single_le {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i) (i0 : Fin n) :
    f i0 ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [fsum]
    by_cases hi : i0.val < m
    · have hle : f i0 ≤ fsum m (fun j => f j.castSucc) :=
        ih (fun j => hf j.castSucc) ⟨i0.val, hi⟩
      have h2 := add_le_add hle (hf (Fin.last m))
      rwa [add_zero] at h2
    · have hi2 := i0.isLt
      have heq : i0 = Fin.last m := Fin.ext (by show i0.val = m; omega)
      rw [heq]
      have h1 := add_le_add (fsum_nonneg (fun j => hf j.castSucc)) (le_refl (f (Fin.last m)))
      rwa [zero_add'] at h1

private theorem fsum_two_le {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i)
    {i1 i2 : Fin n} (hne : i1 ≠ i2) :
    f i1 + f i2 ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 i1
  | succ m ih =>
    simp only [fsum]
    by_cases h1 : i1.val < m
    · by_cases h2 : i2.val < m
      · have hne' : (⟨i1.val, h1⟩ : Fin m) ≠ ⟨i2.val, h2⟩ := by
          intro heq; apply hne; exact Fin.ext (by simpa using congrArg Fin.val heq)
        have hstep := ih (fun j => hf j.castSucc) hne'
        have h3 := add_le_add hstep (hf (Fin.last m))
        rwa [add_zero] at h3
      · have hi2 := i2.isLt
        have heq2 : i2 = Fin.last m := Fin.ext (by show i2.val = m; omega)
        rw [heq2]
        exact add_le_add (fsum_single_le (fun j => hf j.castSucc) ⟨i1.val, h1⟩) (le_refl _)
    · have hi1 := i1.isLt
      have heq1 : i1 = Fin.last m := Fin.ext (by show i1.val = m; omega)
      have h2 : i2.val < m := by
        by_cases hlt : i2.val < m
        · exact hlt
        · exfalso; apply hne; apply Fin.ext; have := i2.isLt; omega
      rw [heq1, add_comm]
      exact add_le_add (fsum_single_le (fun j => hf j.castSucc) ⟨i2.val, h2⟩) (le_refl _)

private theorem fsum_three_le {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i)
    {i1 i2 i3 : Fin n} (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    f i1 + f i2 + f i3 ≤ fsum n f := by
  induction n with
  | zero => exact Fin.elim0 i1
  | succ m ih =>
    simp only [fsum]
    by_cases c1 : i1.val < m
    · by_cases c2 : i2.val < m
      · by_cases c3 : i3.val < m
        · have hstep := ih (fun j => hf j.castSucc)
            (i1 := ⟨i1.val, c1⟩) (i2 := ⟨i2.val, c2⟩) (i3 := ⟨i3.val, c3⟩)
            (fun h => h12 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h13 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h23 (Fin.ext (by simpa using congrArg Fin.val h)))
          have h := add_le_add hstep (hf (Fin.last m))
          rwa [add_zero] at h
        · have heq3 : i3 = Fin.last m := Fin.ext (by have := i3.isLt; show i3.val = m; omega)
          rw [heq3]
          exact add_le_add
            (fsum_two_le (fun j => hf j.castSucc)
              (i1 := ⟨i1.val, c1⟩) (i2 := ⟨i2.val, c2⟩)
              (fun h => h12 (Fin.ext (by simpa using congrArg Fin.val h))))
            (le_refl _)
      · have heq2 : i2 = Fin.last m := Fin.ext (by have := i2.isLt; show i2.val = m; omega)
        have c3 : i3.val < m := by
          by_cases h : i3.val < m
          · exact h
          · exfalso; apply h23; apply Fin.ext; have := i2.isLt; have := i3.isLt; omega
        rw [heq2]
        have hre : f i1 + f (Fin.last m) + f i3 = (f i1 + f i3) + f (Fin.last m) := by ac_rfl
        rw [hre]
        exact add_le_add
          (fsum_two_le (fun j => hf j.castSucc)
            (i1 := ⟨i1.val, c1⟩) (i2 := ⟨i3.val, c3⟩)
            (fun h => h13 (Fin.ext (by simpa using congrArg Fin.val h))))
          (le_refl _)
    · have heq1 : i1 = Fin.last m := Fin.ext (by have := i1.isLt; show i1.val = m; omega)
      have c2 : i2.val < m := by
        by_cases h : i2.val < m
        · exact h
        · exfalso; apply h12; apply Fin.ext; have := i1.isLt; have := i2.isLt; omega
      have c3 : i3.val < m := by
        by_cases h : i3.val < m
        · exact h
        · exfalso; apply h13; apply Fin.ext; have := i1.isLt; have := i3.isLt; omega
      rw [heq1]
      have hre : f (Fin.last m) + f i2 + f i3 = (f i2 + f i3) + f (Fin.last m) := by ac_rfl
      rw [hre]
      exact add_le_add
        (fsum_two_le (fun j => hf j.castSucc)
          (i1 := ⟨i2.val, c2⟩) (i2 := ⟨i3.val, c3⟩)
          (fun h => h23 (Fin.ext (by simpa using congrArg Fin.val h))))
        (le_refl _)

private theorem fsum_const (n : Nat) (c : K) :
    fsum n (fun _ => c) = ofNat K n * c := by
  induction n with
  | zero => simp only [fsum, ofNat_zero, zero_mul]
  | succ m ih =>
    simp only [fsum, ih]
    have hsucc : ofNat K (m + 1) = ofNat K m + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [hsucc, right_distrib, one_mul']

private theorem fsum_ite_eq {n : Nat} (i : Fin n) (a : K) :
    fsum n (fun j => if i = j then a else (0 : K)) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [fsum]
    by_cases hi : i.val < m
    · have hne : ¬ (i = Fin.last m) := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp only [hne, ↓reduceIte, add_zero]
      have hcongr : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) =
          fsum m (fun j : Fin m => if (⟨i.val, hi⟩ : Fin m) = j then a else (0 : K)) := by
        apply fsum_congr; intro j
        have hiff : (i = j.castSucc) ↔ (⟨i.val, hi⟩ : Fin m) = j := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
        by_cases h : (⟨i.val, hi⟩ : Fin m) = j
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (mt hiff.mp h), if_neg h]
      rw [hcongr, ih ⟨i.val, hi⟩]
    · have hi2 := i.isLt
      have heq : i = Fin.last m := Fin.ext (by show i.val = m; omega)
      have hzero : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) = 0 := by
        have hcongr : fsum m (fun j : Fin m => if i = j.castSucc then a else (0 : K)) =
            fsum m (fun _ => (0 : K)) := by
          apply fsum_congr; intro j
          have hj := j.isLt
          have hne : ¬ (i = j.castSucc) := by
            intro h; have := congrArg Fin.val h; simp [heq] at this; omega
          simp [hne]
        rw [hcongr, fsum_zero]
      rw [hzero, zero_add']
      simp [heq]

private theorem exists_third_fin {d : Nat} (hd : 3 ≤ d) (r s : Fin d) :
    ∃ t : Fin d, t ≠ r ∧ t ≠ s := by
  by_cases h0 : r.val ≠ 0 ∧ s.val ≠ 0
  · exact ⟨⟨0, by omega⟩,
      fun h => h0.1 (by simpa using congrArg Fin.val h.symm),
      fun h => h0.2 (by simpa using congrArg Fin.val h.symm)⟩
  · by_cases h1 : r.val ≠ 1 ∧ s.val ≠ 1
    · exact ⟨⟨1, by omega⟩,
        fun h => h1.1 (by simpa using congrArg Fin.val h.symm),
        fun h => h1.2 (by simpa using congrArg Fin.val h.symm)⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h; have hv : r.val = 2 := by simpa using congrArg Fin.val h.symm
        omega
      · intro h; have hv : s.val = 2 := by simpa using congrArg Fin.val h.symm
        omega

-- ============================================================================
-- Section 1: Newton Equality Dichotomy & Purity Separation (d ≥ 3)
-- ============================================================================

/-- The three-replica Newton probe `(d + 1) S_1 S_2 - S_1^3 - d S_3`. -/
def newtonProbe (d : Nat) (lam : Fin d → K) : K :=
  ofNat K (d + 1) * powSum1 d lam * powSum2 d lam -
  powSum1 d lam * powSum1 d lam * powSum1 d lam -
  ofNat K d * powSum3 d lam

/-- Each pairwise term `(λ_r - λ_s)^2 (S_1 - λ_r - λ_s)` in the Newton probe is nonnegative. -/
private theorem newton_term_nonneg {d : Nat} {lam : Fin d → K} (hlam : ∀ r, (0 : K) ≤ lam r)
    (r s : Fin d) :
    (0 : K) ≤ (lam r - lam s) * (lam r - lam s) * (powSum1 d lam - lam r - lam s) := by
  by_cases hrs : r = s
  · rw [hrs, sub_self, zero_mul, zero_mul]; exact le_refl 0
  · have h2le : lam r + lam s ≤ powSum1 d lam := fsum_two_le hlam hrs
    have hrem : (0 : K) ≤ powSum1 d lam - lam r - lam s := by
      have h := sub_nonneg.mpr h2le
      have heq : powSum1 d lam - (lam r + lam s) = powSum1 d lam - lam r - lam s := by
        simp only [sub_eq_add_neg, neg_add, add_assoc]
      rwa [heq] at h
    exact mul_nonneg (sq_nonneg' _) hrem

/-- **Newton equality dichotomy** (`unequal-optimizer-rigidity.tex`, Section 1):
    For `d ≥ 3` and any nonnegative nonzero spectrum `λ : Fin d → K`, vanishing of the
    three-replica Newton probe forces the spectrum to be either **pure** (rank 1) or
    **flat of full rank `d`** (`λ_r = S_1 / d` for all `r`). -/
theorem newton_probe_zero_dichotomy {d : Nat} (hd : 3 ≤ d) {lam : Fin d → K}
    (hlam : ∀ r, (0 : K) ≤ lam r) (hpos : (0 : K) < powSum1 d lam)
    (hzero : newtonProbe d lam = 0) :
    (∃ r0 : Fin d, (∀ r : Fin d, r ≠ r0 → lam r = 0) ∧ lam r0 = powSum1 d lam) ∨
    (∀ r : Fin d, lam r = powSum1 d lam / ofNat K d) := by
  have hdouble :
      fsum d (fun r => fsum d (fun s =>
        (lam r - lam s) * (lam r - lam s) * (powSum1 d lam - lam r - lam s))) = 0 := by
    have hid := haar_spectral_probe_identity d lam
    unfold newtonProbe at hzero
    rw [hzero, mul_zero] at hid
    exact hid
  have hrow0 : ∀ r : Fin d,
      fsum d (fun s => (lam r - lam s) * (lam r - lam s) * (powSum1 d lam - lam r - lam s)) = 0 :=
    (fsum_eq_zero_iff_of_nonneg (fun r =>
      fsum_nonneg (fun s => newton_term_nonneg hlam r s))).mp hdouble
  have hterm0 : ∀ r s : Fin d,
      (lam r - lam s) * (lam r - lam s) * (powSum1 d lam - lam r - lam s) = 0 := fun r =>
    (fsum_eq_zero_iff_of_nonneg (fun s => newton_term_nonneg hlam r s)).mp (hrow0 r)
  -- There exists at least one strictly positive eigenvalue
  have hex_pos : ∃ p : Fin d, (0 : K) < lam p := by
    by_cases hall0 : ∀ r : Fin d, lam r = 0
    · exfalso
      have hs0 : powSum1 d lam = 0 := (fsum_eq_zero_iff_of_nonneg hlam).mpr hall0
      exact ne_of_gt hpos hs0
    · by_cases hex : ∃ p : Fin d, (0 : K) < lam p
      · exact hex
      · exfalso; apply hall0; intro r
        have hle : lam r ≤ 0 := by
          by_cases h : (0 : K) < lam r
          · exact False.elim (hex ⟨r, h⟩)
          · by_cases h2 : lam r ≤ 0
            · exact h2
            · exact False.elim (h (lt_of_not_le h2))
        exact le_antisymm hle (hlam r)
  rcases hex_pos with ⟨p, hp_pos⟩
  by_cases hex_zero : ∃ z : Fin d, lam z = 0
  · -- Case 1: there is a zero eigenvalue z, so p ≠ z and every other eigenvalue must vanish (pure)
    rcases hex_zero with ⟨z, hz⟩
    left
    have hpz : p ≠ z := by intro heq; rw [heq, hz] at hp_pos; exact lt_irrefl _ hp_pos
    have hpz_ne : lam p - lam z ≠ 0 := by rw [hz, sub_eq_add_neg, neg_zero, add_zero]; exact ne_of_gt hp_pos
    have hsq_pos : (0 : K) < (lam p - lam z) * (lam p - lam z) := sq_pos_of_ne_zero hpz_ne
    have hrem0 : powSum1 d lam - lam p - lam z = 0 := by
      have ht := hterm0 p z
      by_cases hr : powSum1 d lam - lam p - lam z = 0
      · exact hr
      · exfalso
        exact mul_ne_zero (ne_of_gt hsq_pos) hr ht
    have hall_other : ∀ r : Fin d, r ≠ p → lam r = 0 := by
      intro r hrp
      by_cases hrz : r = z
      · rw [hrz, hz]
      · have h3le : lam p + lam z + lam r ≤ powSum1 d lam :=
          fsum_three_le hlam hpz (Ne.symm hrp) (Ne.symm hrz)
        have hle0 : lam r ≤ 0 := by
          have hsub := sub_nonneg.mpr h3le
          have heq : powSum1 d lam - (lam p + lam z + lam r) =
              (powSum1 d lam - lam p - lam z) - lam r := by
            simp only [sub_eq_add_neg, neg_add, add_assoc]
          rw [heq, hrem0, sub_eq_add_neg, zero_add'] at hsub
          have hneg := neg_le_neg hsub
          rwa [neg_neg, neg_zero] at hneg
        exact le_antisymm hle0 (hlam r)
    refine ⟨p, hall_other, ?_⟩
    have hsum_p : powSum1 d lam = lam p := by
      unfold powSum1
      have hcongr : fsum d lam = fsum d (fun r => if p = r then lam p else (0 : K)) := by
        apply fsum_congr; intro r
        by_cases hpr : p = r
        · rw [if_pos hpr, hpr]
        · rw [if_neg hpr, hall_other r (Ne.symm hpr)]
      rw [hcongr, fsum_ite_eq]
    exact hsum_p.symm
  · -- Case 2: all eigenvalues are strictly positive, so for d ≥ 3 every pair must be equal (flat)
    right
    have hall_pos : ∀ r : Fin d, (0 : K) < lam r := by
      intro r
      by_cases h : (0 : K) < lam r
      · exact h
      · exfalso; apply hex_zero; refine ⟨r, ?_⟩
        have hle : lam r ≤ 0 := by
          by_cases h1 : lam r ≤ 0
          · exact h1
          · exact False.elim (h (lt_of_not_le h1))
        exact le_antisymm hle (hlam r)
    have hall_eq : ∀ r s : Fin d, lam r = lam s := by
      intro r s
      by_cases hrs : r = s
      · rw [hrs]
      · rcases exists_third_fin hd r s with ⟨t, htr, hts⟩
        have h3le : lam r + lam s + lam t ≤ powSum1 d lam :=
          fsum_three_le hlam hrs (Ne.symm htr) (Ne.symm hts)
        have hrem_pos : (0 : K) < powSum1 d lam - lam r - lam s := by
          have hsub := sub_nonneg.mpr h3le
          have heq : powSum1 d lam - (lam r + lam s + lam t) =
              (powSum1 d lam - lam r - lam s) - lam t := by
            simp only [sub_eq_add_neg, neg_add, add_assoc]
          rw [heq] at hsub
          exact lt_of_lt_of_le (hall_pos t) (sub_nonneg.mp hsub)
        have hsq0 : (lam r - lam s) * (lam r - lam s) = 0 := by
          have ht := hterm0 r s
          by_cases h0 : (lam r - lam s) * (lam r - lam s) = 0
          · exact h0
          · exfalso; exact mul_ne_zero h0 (ne_of_gt hrem_pos) ht
        have hdiff0 : lam r - lam s = 0 := sq_eq_zero_iff.mp hsq0
        have hadd := congrArg (fun x => x + lam s) hdiff0
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel'', add_zero, zero_add'] at hadd
        exact hadd
    intro r
    have hsum_eq : powSum1 d lam = ofNat K d * lam r := by
      unfold powSum1
      have hcongr : fsum d lam = fsum d (fun _ => lam r) := by
        apply fsum_congr; intro s; exact hall_eq s r
      rw [hcongr, fsum_const]
    have hd_ne : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
    rw [hsum_eq, mul_comm, mul_div_cancel hd_ne]

/-- Normalized purity `S_2 / S_1^2` under the Newton equality takes only the two
    separated values `1` (pure) and `1 / d` (flat), with strict gap `(d - 1) / d > 0`. -/
theorem newton_purity_dichotomy {d : Nat} (hd : 3 ≤ d) {lam : Fin d → K}
    (hlam : ∀ r, (0 : K) ≤ lam r) (hpos : (0 : K) < powSum1 d lam)
    (hzero : newtonProbe d lam = 0) :
    powSum2 d lam / (powSum1 d lam * powSum1 d lam) = 1 ∨
    powSum2 d lam / (powSum1 d lam * powSum1 d lam) = 1 / ofNat K d := by
  have hs1 : powSum1 d lam ≠ 0 := ne_of_gt hpos
  have hs1sq : powSum1 d lam * powSum1 d lam ≠ 0 := mul_ne_zero hs1 hs1
  rcases newton_probe_zero_dichotomy hd hlam hpos hzero with ⟨r0, hother, hr0⟩ | hflat
  · left
    have hs2 : powSum2 d lam = powSum1 d lam * powSum1 d lam := by
      unfold powSum2
      have hcongr : fsum d (fun r => lam r * lam r) =
          fsum d (fun r => if r0 = r then lam r0 * lam r0 else (0 : K)) := by
        apply fsum_congr; intro r
        by_cases hr : r0 = r
        · rw [if_pos hr, hr]
        · rw [if_neg hr, hother r (Ne.symm hr), zero_mul]
      rw [hcongr, fsum_ite_eq, hr0]
    rw [hs2, div_self hs1sq]
  · right
    have hd_ne : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
    have hs2 : powSum2 d lam = ofNat K d * ((powSum1 d lam / ofNat K d) * (powSum1 d lam / ofNat K d)) := by
      unfold powSum2
      have hcongr : fsum d (fun r => lam r * lam r) =
          fsum d (fun _ => (powSum1 d lam / ofNat K d) * (powSum1 d lam / ofNat K d)) := by
        apply fsum_congr; intro r; rw [hflat r]
      rw [hcongr, fsum_const]
    rw [hs2, div_mul_div _ _ _ _ hd_ne hd_ne, div_eq_div_iff hs1sq hd_ne, one_mul']
    have hcancel : ofNat K d * (powSum1 d lam * powSum1 d lam / (ofNat K d * ofNat K d)) * ofNat K d =
        powSum1 d lam * powSum1 d lam := by
      calc ofNat K d * (powSum1 d lam * powSum1 d lam / (ofNat K d * ofNat K d)) * ofNat K d
          = (powSum1 d lam * powSum1 d lam / (ofNat K d * ofNat K d)) * (ofNat K d * ofNat K d) := by ac_rfl
        _ = powSum1 d lam * powSum1 d lam := div_mul_cancel (mul_ne_zero hd_ne hd_ne)
    exact hcancel

/-- **Rank-2 exclusion**: for `d ≥ 3`, any nonnegative spectrum with at least two strictly
    positive eigenvalues and at least one zero eigenvalue has strictly positive Newton probe
    (cannot vanish). -/
theorem newton_forbids_rank_two {d : Nat} (hd : 3 ≤ d) {lam : Fin d → K}
    (hlam : ∀ r, (0 : K) ≤ lam r)
    {r1 r2 r3 : Fin d} (h12 : r1 ≠ r2)
    (hp1 : (0 : K) < lam r1) (hp2 : (0 : K) < lam r2) (hz3 : lam r3 = 0) :
    (0 : K) < newtonProbe d lam := by
  have hs_pos : (0 : K) < powSum1 d lam :=
    lt_of_lt_of_le hp1 (fsum_single_le hlam r1)
  have hnn : (0 : K) ≤ newtonProbe d lam := by
    unfold newtonProbe
    exact haar_spectral_probe_nonneg d lam hlam
  by_cases h0 : newtonProbe d lam = 0
  · exfalso
    rcases newton_probe_zero_dichotomy hd hlam hs_pos h0 with ⟨r0, hother, _⟩ | hflat
    · by_cases h1 : r1 = r0
      · have h2ne : r2 ≠ r0 := by rw [← h1]; exact Ne.symm h12
        have h2z := hother r2 h2ne
        rw [h2z] at hp2; exact lt_irrefl _ hp2
      · have h1z := hother r1 h1
        rw [h1z] at hp1; exact lt_irrefl _ hp1
    · have h3 := hflat r3
      rw [hz3] at h3
      have hpos3 : (0 : K) < powSum1 d lam / ofNat K d :=
        div_pos hs_pos (ofNat_pos (by omega))
      exact ne_of_gt hpos3 h3.symm
  · by_cases hpos' : (0 : K) < newtonProbe d lam
    · exact hpos'
    · exfalso
      have hle : newtonProbe d lam ≤ 0 := by
        by_cases h1 : newtonProbe d lam ≤ 0
        · exact h1
        · exact False.elim (hpos' (lt_of_not_le h1))
      exact h0 (le_antisymm hle hnn)

-- ============================================================================
-- Section 2: Product-Subspace Lemma (U ⊗ V)
-- ============================================================================

/-- Rank-`≤ 1` (product) matrix `(u ⊗ v)_{i,j} = u_i v_j`. -/
def rankOneMat {m n : Nat} (u : Fin m → K) (v : Fin n → K) : Fin m → Fin n → K :=
  fun i j => u i * v j

/-- `2 × 2` minor of a matrix `M` at rows `(i1, i2)` and columns `(j1, j2)`. -/
def minor2x2 {m n : Nat} (M : Fin m → Fin n → K) (i1 i2 : Fin m) (j1 j2 : Fin n) : K :=
  M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1

/-- Every `2 × 2` minor of a product matrix `u ⊗ v` vanishes. -/
theorem minor2x2_rankOne_eq_zero {m n : Nat} (u : Fin m → K) (v : Fin n → K)
    (i1 i2 : Fin m) (j1 j2 : Fin n) :
    minor2x2 (rankOneMat u v) i1 i2 j1 j2 = 0 := by
  unfold minor2x2 rankOneMat
  have heq : u i1 * v j1 * (u i2 * v j2) = u i1 * v j2 * (u i2 * v j1) := by ac_rfl
  rw [heq, sub_self]

/-- Exact factorization of a `2 × 2` minor of `u1 ⊗ v1 + u2 ⊗ v2`. -/
theorem minor2x2_sum_two_rankOne {m n : Nat}
    (u1 u2 : Fin m → K) (v1 v2 : Fin n → K) (i1 i2 : Fin m) (j1 j2 : Fin n) :
    minor2x2 (fun i j => u1 i * v1 j + u2 i * v2 j) i1 i2 j1 j2 =
    (u1 i1 * u2 i2 - u1 i2 * u2 i1) * (v1 j1 * v2 j2 - v1 j2 * v2 j1) := by
  unfold minor2x2
  rw [right_distrib, left_distrib, left_distrib, right_distrib, left_distrib, left_distrib,
      sub_mul, mul_sub, mul_sub]
  have t1 : u1 i1 * v1 j1 * (u1 i2 * v1 j2) = u1 i1 * v1 j2 * (u1 i2 * v1 j1) := by ac_rfl
  have t2 : u2 i1 * v2 j1 * (u2 i2 * v2 j2) = u2 i1 * v2 j2 * (u2 i2 * v2 j1) := by ac_rfl
  have t3 : u1 i1 * v1 j1 * (u2 i2 * v2 j2) = u1 i1 * u2 i2 * (v1 j1 * v2 j2) := by ac_rfl
  have t4 : u2 i1 * v2 j1 * (u1 i2 * v1 j2) = u1 i2 * u2 i1 * (v1 j2 * v2 j1) := by ac_rfl
  have t5 : u1 i1 * v1 j2 * (u2 i2 * v2 j1) = u1 i1 * u2 i2 * (v1 j2 * v2 j1) := by ac_rfl
  have t6 : u2 i1 * v2 j2 * (u1 i2 * v1 j1) = u1 i2 * u2 i1 * (v1 j1 * v2 j2) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc u1 i1 * v1 j2 * (u1 i2 * v1 j1) + u1 i1 * u2 i2 * (v1 j1 * v2 j2) +
        (u1 i2 * u2 i1 * (v1 j2 * v2 j1) + u2 i1 * v2 j2 * (u2 i2 * v2 j1)) +
        (-(u1 i1 * v1 j2 * (u1 i2 * v1 j1)) + -(u1 i1 * u2 i2 * (v1 j2 * v2 j1)) +
         (-(u1 i2 * u2 i1 * (v1 j1 * v2 j2)) + -(u2 i1 * v2 j2 * (u2 i2 * v2 j1))))
      = (u1 i1 * u2 i2 * (v1 j1 * v2 j2) + -(u1 i1 * u2 i2 * (v1 j2 * v2 j1)) +
         (-(u1 i2 * u2 i1 * (v1 j1 * v2 j2)) + u1 i2 * u2 i1 * (v1 j2 * v2 j1))) +
        ((u1 i1 * v1 j2 * (u1 i2 * v1 j1) + -(u1 i1 * v1 j2 * (u1 i2 * v1 j1))) +
         (u2 i1 * v2 j2 * (u2 i2 * v2 j1) + -(u2 i1 * v2 j2 * (u2 i2 * v2 j1)))) := by ac_rfl
    _ = u1 i1 * u2 i2 * (v1 j1 * v2 j2) + -(u1 i1 * u2 i2 * (v1 j2 * v2 j1)) +
        (-(u1 i2 * u2 i1 * (v1 j1 * v2 j2)) + u1 i2 * u2 i1 * (v1 j2 * v2 j1)) := by
        rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]

/-- Two vectors in `K^m` are proportional (linearly dependent). -/
def VecProp {m : Nat} (u1 u2 : Fin m → K) : Prop :=
  (∀ i, u1 i = 0) ∨ ∃ c : K, ∀ i, u2 i = c * u1 i

/-- Vanishing of all `2 × 2` determinants `u1_i u2_j - u1_j u2_i = 0` implies proportionality. -/
theorem vec_proportional_of_all_2x2_zero {m : Nat} {u1 u2 : Fin m → K}
    (hdet : ∀ i1 i2 : Fin m, u1 i1 * u2 i2 - u1 i2 * u2 i1 = 0) :
    VecProp u1 u2 := by
  by_cases h0 : ∀ i, u1 i = 0
  · exact Or.inl h0
  · right
    have hex : ∃ i0 : Fin m, u1 i0 ≠ 0 := by
      by_cases h : ∃ i0 : Fin m, u1 i0 ≠ 0
      · exact h
      · exfalso; apply h0; intro i
        by_cases hi : u1 i = 0
        · exact hi
        · exact False.elim (h ⟨i, hi⟩)
    rcases hex with ⟨i0, hi0⟩
    refine ⟨u2 i0 / u1 i0, fun i => ?_⟩
    have hd := hdet i0 i
    have heq : u1 i0 * u2 i = u1 i * u2 i0 := by
      have h := congrArg (fun x => x + u1 i * u2 i0) hd
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel'', add_zero, zero_add'] at h
      exact h
    have hmul : u1 i0 * u2 i = u1 i0 * (u2 i0 / u1 i0 * u1 i) := by
      calc u1 i0 * u2 i = u1 i * u2 i0 := heq
        _ = u1 i * (u2 i0 / u1 i0 * u1 i0) := by rw [div_mul_cancel hi0]
        _ = u1 i0 * (u2 i0 / u1 i0 * u1 i) := by ac_rfl
    have hinv := congrArg (fun x => inv (u1 i0) * x) hmul
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hi0, one_mul', one_mul'] at hinv
    exact hinv

/-- **Sum of two product vectors**: `u1 ⊗ v1 + u2 ⊗ v2` is a product vector only if
    `u1, u2` are proportional or `v1, v2` are proportional. -/
theorem product_sum_criterion {m n : Nat}
    {u1 u2 u3 : Fin m → K} {v1 v2 v3 : Fin n → K}
    (hsum : ∀ i j, u1 i * v1 j + u2 i * v2 j = u3 i * v3 j) :
    VecProp u1 u2 ∨ VecProp v1 v2 := by
  by_cases hu : ∀ i1 i2, u1 i1 * u2 i2 - u1 i2 * u2 i1 = 0
  · exact Or.inl (vec_proportional_of_all_2x2_zero hu)
  · right
    apply vec_proportional_of_all_2x2_zero
    intro j1 j2
    have hex : ∃ i1 i2, u1 i1 * u2 i2 - u1 i2 * u2 i1 ≠ 0 := by
      by_cases h : ∃ i1 i2, u1 i1 * u2 i2 - u1 i2 * u2 i1 ≠ 0
      · exact h
      · exfalso; apply hu; intro i1 i2
        by_cases h0 : u1 i1 * u2 i2 - u1 i2 * u2 i1 = 0
        · exact h0
        · exact False.elim (h ⟨i1, i2, h0⟩)
    rcases hex with ⟨i1, i2, hne⟩
    have hm0 : minor2x2 (fun i j => u1 i * v1 j + u2 i * v2 j) i1 i2 j1 j2 = 0 := by
      have heq : (fun i j => u1 i * v1 j + u2 i * v2 j) = rankOneMat u3 v3 := by
        funext i j; exact hsum i j
      rw [heq]
      exact minor2x2_rankOne_eq_zero u3 v3 i1 i2 j1 j2
    rw [minor2x2_sum_two_rankOne] at hm0
    by_cases hv : v1 j1 * v2 j2 - v1 j2 * v2 j1 = 0
    · exact hv
    · exact False.elim (mul_ne_zero hne hv hm0)

/-- **Product-subspace lemma** (`unequal-optimizer-rigidity.tex`, Section 2):
    If an additive family `L` of matrices in `K^{m × n}` consists solely of product matrices,
    then either all matrices in `L` share a common left factor `u0` or all share a common
    right factor `v0`. -/
theorem product_subspace_common_factor {m n : Nat}
    (L : (Fin m → Fin n → K) → Prop)
    (hAdd : ∀ M1 M2, L M1 → L M2 → L (fun i j => M1 i j + M2 i j))
    (hProd : ∀ M, L M → ∃ u v, M = rankOneMat u v) :
    (∃ u0 : Fin m → K, ∀ M, L M → ∃ v : Fin n → K, M = rankOneMat u0 v) ∨
    (∃ v0 : Fin n → K, ∀ M, L M → ∃ u : Fin m → K, M = rankOneMat u v0) := by
  -- Check whether there exist two elements in L with non-proportional left factors
  by_cases hLeftAll : ∃ u0 : Fin m → K, ∀ M, L M → ∃ v : Fin n → K, M = rankOneMat u0 v
  · exact Or.inl hLeftAll
  · right
    -- If every M ∈ L is 0, pick v0 = 0
    by_cases hallZero : ∀ M, L M → M = rankOneMat (fun _ => 0) (fun _ => 0)
    · refine ⟨fun _ => 0, fun M hM => ⟨fun _ => 0, hallZero M hM⟩⟩
    · -- Pick a nonzero M1 = u1 ⊗ v1 in L
      have hex1 : ∃ M1, L M1 ∧ M1 ≠ rankOneMat (fun _ => 0) (fun _ => 0) := by
        by_cases h : ∃ M1, L M1 ∧ M1 ≠ rankOneMat (fun _ => 0) (fun _ => 0)
        · exact h
        · exfalso; apply hallZero; intro M hM
          by_cases hz : M = rankOneMat (fun _ => 0) (fun _ => 0)
          · exact hz
          · exact False.elim (h ⟨M, hM, hz⟩)
      rcases hex1 with ⟨M1, hL1, hne1⟩
      rcases hProd M1 hL1 with ⟨u1, v1, rfl⟩
      have hu1_ne : ¬ ∀ i, u1 i = 0 := by
        intro hz; apply hne1; funext i j; simp [rankOneMat, hz i, zero_mul]
      have hv1_ne : ¬ ∀ j, v1 j = 0 := by
        intro hz; apply hne1; funext i j; simp [rankOneMat, hz j, mul_zero]
      -- Since u1 is not a common left factor, there exists M2 = u2 ⊗ v2 ∈ L not of form u1 ⊗ _
      have hex2 : ∃ M2, L M2 ∧ ¬ ∃ v, M2 = rankOneMat u1 v := by
        by_cases h : ∃ M2, L M2 ∧ ¬ ∃ v, M2 = rankOneMat u1 v
        · exact h
        · exfalso; apply hLeftAll; refine ⟨u1, fun M hM => ?_⟩
          by_cases hv : ∃ v, M = rankOneMat u1 v
          · exact hv
          · exact False.elim (h ⟨M, hM, hv⟩)
      rcases hex2 with ⟨M2, hL2, hnotu1⟩
      rcases hProd M2 hL2 with ⟨u2, v2, rfl⟩
      have hnotPropU : ¬ VecProp u1 u2 := by
        rintro (hz | ⟨c, hc⟩)
        · exact hu1_ne hz
        · apply hnotu1
          refine ⟨fun j => c * v2 j, ?_⟩
          funext i j; unfold rankOneMat; dsimp only; rw [hc i]; ac_rfl
      -- By product_sum_criterion on M1 + M2, v1 and v2 must be proportional, with v2 = c2 * v1
      rcases hProd _ (hAdd _ _ hL1 hL2) with ⟨u3, v3, hsum12⟩
      have hvProp12 : VecProp v1 v2 := by
        rcases product_sum_criterion (fun i j => congrFun (congrFun hsum12 i) j) with hu | hv
        · exact False.elim (hnotPropU hu)
        · exact hv
      -- Show v1 is a common right factor for ALL M ∈ L!
      refine ⟨v1, fun M hLM => ?_⟩
      rcases hProd M hLM with ⟨u, v, rfl⟩
      -- If u is not proportional to u1, then M1 + M forces v proportional to v1!
      by_cases huProp : VecProp u1 u
      · -- u = c * u1; if u = 0 then M = 0 = 0 ⊗ v1. Otherwise compare M with M2!
        rcases huProp with hz | ⟨c, hc⟩
        · exact False.elim (hu1_ne hz)
        · by_cases hc0 : c = 0
          · refine ⟨fun _ => 0, ?_⟩
            funext i j; simp [rankOneMat, hc i, hc0, zero_mul]
          · -- u = c * u1 with c ≠ 0, so u and u2 are NOT proportional!
            have hnotPropU2 : ¬ VecProp u u2 := by
              rintro (hz | ⟨c', hc'⟩)
              · apply hu1_ne; intro i
                have hi := hz i; rw [hc i] at hi
                by_cases hu1i : u1 i = 0
                · exact hu1i
                · exact False.elim (mul_ne_zero hc0 hu1i hi)
              · apply hnotPropU; right; refine ⟨c' * c, fun i => ?_⟩
                rw [hc' i, hc i, mul_assoc]
            rcases hProd _ (hAdd _ _ hLM hL2) with ⟨u4, v4, hsumM2⟩
            have hvPropM2 : VecProp v v2 := by
              rcases product_sum_criterion (fun i j => congrFun (congrFun hsumM2 i) j) with hu' | hv'
              · exact False.elim (hnotPropU2 hu')
              · exact hv'
            -- Also v2 = c2 * v1 with c2 ≠ 0 (since M2 ≠ 0)
            rcases hvProp12 with hz1 | ⟨c2, hc2⟩
            · exact False.elim (hv1_ne hz1)
            · have hc2_ne : c2 ≠ 0 := by
                intro h0; apply hnotu1; refine ⟨fun _ => 0, ?_⟩
                funext i j; simp [rankOneMat, hc2 j, h0, zero_mul, mul_zero]
              rcases hvPropM2 with hzv | ⟨d, hd⟩
              · refine ⟨fun _ => 0, ?_⟩
                funext i j; simp [rankOneMat, hzv j, mul_zero, zero_mul]
              · have hd_ne : d ≠ 0 := by
                  intro h0; apply hnotu1; refine ⟨fun _ => 0, ?_⟩
                  funext i j; simp [rankOneMat, hd j, h0, zero_mul, mul_zero]
                refine ⟨fun i => (c2 / d) * u i, ?_⟩
                funext i j; unfold rankOneMat
                have hvj : v j = (c2 / d) * v1 j := by
                  have h1 : d * v j = c2 * v1 j := by rw [← hd j, hc2 j]
                  have h2 : d * v j = d * ((c2 / d) * v1 j) := by
                    calc d * v j = c2 * v1 j := h1
                      _ = (c2 / d * d) * v1 j := by rw [div_mul_cancel hd_ne]
                      _ = d * ((c2 / d) * v1 j) := by ac_rfl
                  have h3 := congrArg (fun x => inv d * x) h2
                  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hd_ne, one_mul', one_mul'] at h3
                  exact h3
                rw [hvj]; ac_rfl
      · -- u and u1 are not proportional, so M1 + M forces v proportional to v1 directly
        rcases hProd _ (hAdd _ _ hL1 hLM) with ⟨u4, v4, hsum1M⟩
        rcases product_sum_criterion (fun i j => congrFun (congrFun hsum1M i) j) with hu' | hv'
        · exact False.elim (huProp hu')
        · rcases hv' with hz1 | ⟨c, hc⟩
          · exact False.elim (hv1_ne hz1)
          · refine ⟨fun i => c * u i, ?_⟩
            funext i j; unfold rankOneMat; dsimp only; rw [hc j]; ac_rfl

-- ============================================================================
-- Section 3: Complex Matrices & Rectangular Bell Obstruction (v1.26.0 Lemma 1)
-- ============================================================================

/-- Complexification `K[i]` of an arbitrary `OrderedField K`. -/
structure ComplexK (K : Type) where
  re : K
  im : K

def cZero : ComplexK K := ⟨0, 0⟩
def cOne : ComplexK K := ⟨1, 0⟩
def cI : ComplexK K := ⟨0, 1⟩
def cAdd (z w : ComplexK K) : ComplexK K := ⟨z.re + w.re, z.im + w.im⟩
def cNeg (z : ComplexK K) : ComplexK K := ⟨-z.re, -z.im⟩
def cSub (z w : ComplexK K) : ComplexK K := ⟨z.re - w.re, z.im - w.im⟩
def cMul (z w : ComplexK K) : ComplexK K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def cConj (z : ComplexK K) : ComplexK K := ⟨z.re, -z.im⟩
def cNormSq (z : ComplexK K) : K := z.re * z.re + z.im * z.im

/-- Finite sum of `ComplexK K` values. -/
def cSum : (n : Nat) → (Fin n → ComplexK K) → ComplexK K
  | 0, _ => cZero
  | n + 1, f => cAdd (cSum n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem cSum_re (n : Nat) (f : Fin n → ComplexK K) :
    (cSum n f).re = fsum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [cSum, cAdd, fsum, ih]

private theorem cSum_im (n : Nat) (f : Fin n → ComplexK K) :
    (cSum n f).im = fsum n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [cSum, cAdd, fsum, ih]

omit [OrderedField K] in
private theorem cExt {z w : ComplexK K} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; rw [hre, him]

/-- `d × D` complex matrix over `ComplexK K`. -/
abbrev MatC (K : Type) (d D : Nat) := Fin d → Fin D → ComplexK K

/-- Matrix product `M N*` (shape `d × d`) of two `d × D` complex matrices. -/
def matMulAdj {d D : Nat} (M N : MatC K d D) : MatC K d d :=
  fun i j => cSum D (fun l => cMul (M i l) (cConj (N j l)))

/-- Hilbert–Schmidt inner product `Tr(M N*)`. -/
def hsInner {d D : Nat} (M N : MatC K d D) : ComplexK K :=
  cSum d (fun i => matMulAdj M N i i)

/-- A `d × D` amplitude matrix `M` has a flat first marginal (`M M* = c I_d`). -/
def IsFlatBell {d D : Nat} (M : MatC K d D) : Prop :=
  ∃ c : K, ∀ i j : Fin d, matMulAdj M M i j = if i = j then ⟨c, 0⟩ else cZero

/-- Exact complex polarization identity for the entry `a_1 * conj(b_2) + b_1 * conj(a_2)`
    using `(a + b)(a + b)* - (a - b)(a - b)*`. -/
private theorem mat_polar_re_part {d D : Nat} (M1 M2 : MatC K d D) (i j : Fin d) :
    cSub (matMulAdj (fun r l => cAdd (M1 r l) (M2 r l)) (fun r l => cAdd (M1 r l) (M2 r l)) i j)
         (matMulAdj (fun r l => cSub (M1 r l) (M2 r l)) (fun r l => cSub (M1 r l) (M2 r l)) i j) =
    ⟨ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M2 M1 i j).re,
     ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M2 M1 i j).im⟩ := by
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hbilin : ∀ a b c d : K,
      (a + b) * (c + d) - (a - b) * (c - d) = ofNat K 2 * (a * d) + ofNat K 2 * (b * c) := by
    intro a b c d
    rw [right_distrib, left_distrib, left_distrib, sub_mul, mul_sub, mul_sub,
        h2, right_distrib, one_mul', right_distrib, one_mul']
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc a * c + a * d + (b * c + b * d) + (-(a * c) + a * d + (b * c + -(b * d)))
        = (a * d + a * d + (b * c + b * c)) + ((a * c + -(a * c)) + (b * d + -(b * d))) := by ac_rfl
      _ = a * d + a * d + (b * c + b * c) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  apply cExt
  · simp only [cSub, matMulAdj, cSum_re]
    rw [← fsum_sub, ← fsum_mul_left, ← fsum_mul_left, ← fsum_add]
    apply fsum_congr; intro l
    simp only [cMul, cConj, cAdd, mul_neg]
    have e1 := hbilin (M1 i l).re (M2 i l).re (M1 j l).re (M2 j l).re
    have e2 := hbilin (M1 i l).im (M2 i l).im (M1 j l).im (M2 j l).im
    have hstep : ∀ x1 y1 x2 y2 : K,
        (x1 - -y1) - (x2 - -y2) = (x1 - x2) + (y1 - y2) := fun x1 y1 x2 y2 => by
      simp only [sub_eq_add_neg, neg_neg, neg_add]; ac_rfl
    have hstepR : ∀ x1 y1 x2 y2 : K,
        ofNat K 2 * (x1 - -y1) + ofNat K 2 * (x2 - -y2) =
        (ofNat K 2 * x1 + ofNat K 2 * x2) + (ofNat K 2 * y1 + ofNat K 2 * y2) := fun x1 y1 x2 y2 => by
      simp only [sub_eq_add_neg, neg_neg, left_distrib]; ac_rfl
    rw [hstep, hstepR, e1, e2]
  · simp only [cSub, matMulAdj, cSum_im]
    rw [← fsum_sub, ← fsum_mul_left, ← fsum_mul_left, ← fsum_add]
    apply fsum_congr; intro l
    simp only [cMul, cConj, cAdd, mul_neg]
    have e1 := hbilin (M1 i l).re (M2 i l).re (M1 j l).im (M2 j l).im
    have e2 := hbilin (M1 i l).im (M2 i l).im (M1 j l).re (M2 j l).re
    have hstep : ∀ x1 y1 x2 y2 : K,
        (-x1 + y1) - (-x2 + y2) = -(x1 - x2) + (y1 - y2) := fun x1 y1 x2 y2 => by
      simp only [sub_eq_add_neg, neg_neg, neg_add]; ac_rfl
    have hstepR : ∀ x1 y1 x2 y2 : K,
        ofNat K 2 * (-x1 + y1) + ofNat K 2 * (-x2 + y2) =
        -(ofNat K 2 * x1 + ofNat K 2 * x2) + (ofNat K 2 * y1 + ofNat K 2 * y2) := fun x1 y1 x2 y2 => by
      simp only [left_distrib, mul_neg, neg_add]; ac_rfl
    rw [hstep, hstepR, e1, e2]

/-- Exact complex polarization identity for `i * (M1 M2* - M2 M1*)` via
    `(M1 + i M2)(M1 + i M2)* - (M1 - i M2)(M1 - i M2)*`. -/
private theorem mat_polar_im_part {d D : Nat} (M1 M2 : MatC K d D) (i j : Fin d) :
    let iM2 : MatC K d D := fun r l => cMul cI (M2 r l)
    cSub (matMulAdj (fun r l => cAdd (M1 r l) (iM2 r l)) (fun r l => cAdd (M1 r l) (iM2 r l)) i j)
         (matMulAdj (fun r l => cSub (M1 r l) (iM2 r l)) (fun r l => cSub (M1 r l) (iM2 r l)) i j) =
    ⟨ofNat K 2 * (matMulAdj M1 M2 i j).im - ofNat K 2 * (matMulAdj M2 M1 i j).im,
     -(ofNat K 2 * (matMulAdj M1 M2 i j).re) + ofNat K 2 * (matMulAdj M2 M1 i j).re⟩ := by
  intro iM2
  have h1 := mat_polar_re_part M1 iM2 i j
  rw [h1]
  have hM1i : matMulAdj M1 iM2 i j = ⟨(matMulAdj M1 M2 i j).im, -(matMulAdj M1 M2 i j).re⟩ := by
    apply cExt
    · simp only [matMulAdj, iM2, cSum_re, cSum_im]
      apply fsum_congr; intro l
      simp only [cMul, cI, cConj, zero_mul, one_mul', sub_eq_add_neg, zero_add', mul_neg, neg_neg]
    · simp only [matMulAdj, iM2, cSum_re, cSum_im, ← fsum_neg']
      apply fsum_congr; intro l
      simp only [cMul, cI, cConj, zero_mul, one_mul', sub_eq_add_neg, zero_add', mul_neg, neg_neg, neg_add]
  have hiM1 : matMulAdj iM2 M1 i j = ⟨-(matMulAdj M2 M1 i j).im, (matMulAdj M2 M1 i j).re⟩ := by
    apply cExt
    · simp only [matMulAdj, iM2, cSum_re, cSum_im, ← fsum_neg']
      apply fsum_congr; intro l
      simp only [cMul, cI, cConj, zero_mul, one_mul', sub_eq_add_neg, zero_add', mul_neg, neg_mul, neg_neg, neg_add]
      ac_rfl
    · simp only [matMulAdj, iM2, cSum_re, cSum_im]
      apply fsum_congr; intro l
      simp only [cMul, cI, cConj, zero_mul, one_mul', sub_eq_add_neg, zero_add', mul_neg, neg_mul, neg_neg]
      ac_rfl
  rw [hM1i, hiM1]
  apply cExt
  · simp only [mul_neg, sub_eq_add_neg]
  · simp only [mul_neg]

/-- **Complex polarization of flat Bell amplitudes** (`unequal-optimizer-rigidity.tex`, Lemma 1):
    If `M1 + M2`, `M1 - M2`, `M1 + i M2`, and `M1 - i M2` all have flat first marginals
    (`M M* ∝ I_d`), then `M1 M2*` is a complex scalar multiple of `I_d`. -/
theorem bell_subspace_polarization {d D : Nat} {M1 M2 : MatC K d D}
    (hPlus : IsFlatBell (fun r l => cAdd (M1 r l) (M2 r l)))
    (hMinus : IsFlatBell (fun r l => cSub (M1 r l) (M2 r l)))
    (hIPlus : IsFlatBell (fun r l => cAdd (M1 r l) (cMul cI (M2 r l))))
    (hIMinus : IsFlatBell (fun r l => cSub (M1 r l) (cMul cI (M2 r l)))) :
    ∃ alpha : ComplexK K, ∀ i j : Fin d,
      matMulAdj M1 M2 i j = if i = j then alpha else cZero := by
  rcases hPlus with ⟨cp, hcp⟩
  rcases hMinus with ⟨cm, hcm⟩
  rcases hIPlus with ⟨cip, hcip⟩
  rcases hIMinus with ⟨cim, hcim⟩
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  refine ⟨⟨(cp - cm) / ofNat K 4, (cip - cim) / ofNat K 4⟩, fun i j => ?_⟩
  have hre := mat_polar_re_part M1 M2 i j
  have him := mat_polar_im_part M1 M2 i j
  rw [hcp i j, hcm i j] at hre
  dsimp only at him
  rw [hcip i j, hcim i j] at him
  -- Extract the 4 real equations from hre and him!
  have hre_re := congrArg ComplexK.re hre
  have hre_im := congrArg ComplexK.im hre
  have him_re := congrArg ComplexK.re him
  have him_im := congrArg ComplexK.im him
  -- Note: (M1 M2* + M2 M1*).re = (cp - cm) δ_ij, (M1 M2* + M2 M1*).im = 0
  -- and (M1 M2* - M2 M1*).im = (cip - cim) δ_ij, -(M1 M2* - M2 M1*).re = 0
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, cSub] at hre_re hre_im him_re him_im ⊢
    apply cExt
    · -- 2 a + 2 b = cp - cm and -2 a + 2 b = 0 => 4 a = cp - cm
      have hsum : ofNat K 4 * (matMulAdj M1 M2 j j).re = cp - cm := by
        have h1 : ofNat K 2 * (matMulAdj M1 M2 j j).re + ofNat K 2 * (matMulAdj M2 M1 j j).re =
            cp - cm := hre_re.symm
        have h2 : -(ofNat K 2 * (matMulAdj M1 M2 j j).re) + ofNat K 2 * (matMulAdj M2 M1 j j).re =
            0 := by
          rw [← him_im, sub_self]
        have hdiff := congrArg (fun x => x - 0) h1
        rw [sub_eq_add_neg, neg_zero, add_zero] at hdiff
        have hsub : (ofNat K 2 * (matMulAdj M1 M2 j j).re + ofNat K 2 * (matMulAdj M2 M1 j j).re) -
            (-(ofNat K 2 * (matMulAdj M1 M2 j j).re) + ofNat K 2 * (matMulAdj M2 M1 j j).re) =
            cp - cm := by rw [h1, h2, sub_eq_add_neg, neg_zero, add_zero]
        rw [← hsub, h4eq, right_distrib]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        calc ofNat K 2 * (matMulAdj M1 M2 j j).re + ofNat K 2 * (matMulAdj M1 M2 j j).re
            = ofNat K 2 * (matMulAdj M1 M2 j j).re + ofNat K 2 * (matMulAdj M1 M2 j j).re +
              (ofNat K 2 * (matMulAdj M2 M1 j j).re + -(ofNat K 2 * (matMulAdj M2 M1 j j).re)) := by
                rw [add_neg_cancel', add_zero]
          _ = ofNat K 2 * (matMulAdj M1 M2 j j).re + ofNat K 2 * (matMulAdj M2 M1 j j).re +
              (ofNat K 2 * (matMulAdj M1 M2 j j).re + -(ofNat K 2 * (matMulAdj M2 M1 j j).re)) := by ac_rfl
      rw [← hsum, mul_comm, mul_div_cancel h4]
    · -- 2 a' + 2 b' = 0 and 2 a' - 2 b' = cip - cim => 4 a' = cip - cim
      have hsum : ofNat K 4 * (matMulAdj M1 M2 j j).im = cip - cim := by
        have h1 : ofNat K 2 * (matMulAdj M1 M2 j j).im + ofNat K 2 * (matMulAdj M2 M1 j j).im =
            0 := by rw [← hre_im, sub_self]
        have h2 : ofNat K 2 * (matMulAdj M1 M2 j j).im - ofNat K 2 * (matMulAdj M2 M1 j j).im =
            cip - cim := him_re.symm
        have hadd : (ofNat K 2 * (matMulAdj M1 M2 j j).im + ofNat K 2 * (matMulAdj M2 M1 j j).im) +
            (ofNat K 2 * (matMulAdj M1 M2 j j).im - ofNat K 2 * (matMulAdj M2 M1 j j).im) =
            cip - cim := by rw [h1, h2, zero_add']
        rw [← hadd, h4eq, right_distrib]
        simp only [sub_eq_add_neg]
        calc ofNat K 2 * (matMulAdj M1 M2 j j).im + ofNat K 2 * (matMulAdj M1 M2 j j).im
            = ofNat K 2 * (matMulAdj M1 M2 j j).im + ofNat K 2 * (matMulAdj M1 M2 j j).im +
              (ofNat K 2 * (matMulAdj M2 M1 j j).im + -(ofNat K 2 * (matMulAdj M2 M1 j j).im)) := by
                rw [add_neg_cancel', add_zero]
          _ = ofNat K 2 * (matMulAdj M1 M2 j j).im + ofNat K 2 * (matMulAdj M2 M1 j j).im +
              (ofNat K 2 * (matMulAdj M1 M2 j j).im + -(ofNat K 2 * (matMulAdj M2 M1 j j).im)) := by ac_rfl
      rw [← hsum, mul_comm, mul_div_cancel h4]
  · simp only [hij, ↓reduceIte, cSub, cZero] at hre_re hre_im him_re him_im ⊢
    apply cExt
    · have h1 : ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M2 M1 i j).re = 0 := by
        rw [← hre_re, sub_self]
      have h2 : -(ofNat K 2 * (matMulAdj M1 M2 i j).re) + ofNat K 2 * (matMulAdj M2 M1 i j).re = 0 := by
        rw [← him_im, sub_self]
      have hsum : ofNat K 4 * (matMulAdj M1 M2 i j).re = 0 := by
        have hsub : (ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M2 M1 i j).re) -
            (-(ofNat K 2 * (matMulAdj M1 M2 i j).re) + ofNat K 2 * (matMulAdj M2 M1 i j).re) = 0 := by
          rw [h1, h2, sub_self]
        rw [← hsub, h4eq, right_distrib]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        calc ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M1 M2 i j).re
            = ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M1 M2 i j).re +
              (ofNat K 2 * (matMulAdj M2 M1 i j).re + -(ofNat K 2 * (matMulAdj M2 M1 i j).re)) := by
                rw [add_neg_cancel', add_zero]
          _ = ofNat K 2 * (matMulAdj M1 M2 i j).re + ofNat K 2 * (matMulAdj M2 M1 i j).re +
              (ofNat K 2 * (matMulAdj M1 M2 i j).re + -(ofNat K 2 * (matMulAdj M2 M1 i j).re)) := by ac_rfl
      by_cases h0 : (matMulAdj M1 M2 i j).re = 0
      · exact h0
      · exact False.elim (mul_ne_zero h4 h0 hsum)
    · have h1 : ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M2 M1 i j).im = 0 := by
        rw [← hre_im, sub_self]
      have h2 : ofNat K 2 * (matMulAdj M1 M2 i j).im - ofNat K 2 * (matMulAdj M2 M1 i j).im = 0 := by
        rw [← him_re, sub_self]
      have hsum : ofNat K 4 * (matMulAdj M1 M2 i j).im = 0 := by
        have hadd : (ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M2 M1 i j).im) +
            (ofNat K 2 * (matMulAdj M1 M2 i j).im - ofNat K 2 * (matMulAdj M2 M1 i j).im) = 0 := by
          rw [h1, h2, add_zero]
        rw [← hadd, h4eq, right_distrib]
        simp only [sub_eq_add_neg]
        calc ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M1 M2 i j).im
            = ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M1 M2 i j).im +
              (ofNat K 2 * (matMulAdj M2 M1 i j).im + -(ofNat K 2 * (matMulAdj M2 M1 i j).im)) := by
                rw [add_neg_cancel', add_zero]
          _ = ofNat K 2 * (matMulAdj M1 M2 i j).im + ofNat K 2 * (matMulAdj M2 M1 i j).im +
              (ofNat K 2 * (matMulAdj M1 M2 i j).im + -(ofNat K 2 * (matMulAdj M2 M1 i j).im)) := by ac_rfl
      by_cases h0 : (matMulAdj M1 M2 i j).im = 0
      · exact h0
      · exact False.elim (mul_ne_zero h4 h0 hsum)

/-- **Rowspace orthogonality**: if `d ≥ 1`, `M1 M2* = α I_d`, and `M1, M2` are Hilbert–Schmidt
    orthogonal (`Tr(M1 M2*) = 0`), then `M1 M2* = 0` identically. -/
theorem bell_subspace_orthogonal_rowspaces {d D : Nat} (hd : 1 ≤ d) {M1 M2 : MatC K d D}
    {alpha : ComplexK K}
    (hScalar : ∀ i j : Fin d, matMulAdj M1 M2 i j = if i = j then alpha else cZero)
    (hHS : hsInner M1 M2 = cZero) :
    ∀ i j : Fin d, matMulAdj M1 M2 i j = cZero := by
  have hd_ne : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
  have htr_re : ofNat K d * alpha.re = 0 := by
    have h := congrArg ComplexK.re hHS
    simp only [hsInner, cSum_re, cZero] at h
    have hc : fsum d (fun i => (matMulAdj M1 M2 i i).re) = fsum d (fun _ => alpha.re) := by
      apply fsum_congr; intro i; rw [hScalar i i]; simp
    rw [hc, fsum_const] at h
    exact h
  have htr_im : ofNat K d * alpha.im = 0 := by
    have h := congrArg ComplexK.im hHS
    simp only [hsInner, cSum_im, cZero] at h
    have hc : fsum d (fun i => (matMulAdj M1 M2 i i).im) = fsum d (fun _ => alpha.im) := by
      apply fsum_congr; intro i; rw [hScalar i i]; simp
    rw [hc, fsum_const] at h
    exact h
  have ha_re : alpha.re = 0 := by
    by_cases h : alpha.re = 0
    · exact h
    · exact False.elim (mul_ne_zero hd_ne h htr_re)
  have ha_im : alpha.im = 0 := by
    by_cases h : alpha.im = 0
    · exact h
    · exact False.elim (mul_ne_zero hd_ne h htr_im)
  have ha0 : alpha = cZero := cExt ha_re ha_im
  intro i j
  rw [hScalar i j, ha0]
  by_cases hij : i = j <;> simp [hij]

/-- Action of a complex matrix `M : MatC K d D` on a covector `w : Fin D → ComplexK K`. -/
def matVecC {d D : Nat} (M : MatC K d D) (w : Fin D → ComplexK K) : Fin d → ComplexK K :=
  fun i => cSum D (fun l => cMul (M i l) (w l))

/-- Conditioned first-site marginal `T_w = ∑_t (M_t w)(M_t w)*` after projecting the second
    site `ℂ^D` onto a rank-1 covector `w`. -/
def conditionedMarginal {r d D : Nat} (M : Fin r → MatC K d D) (w : Fin D → ComplexK K) :
    MatC K d d :=
  fun i j => cSum r (fun t => cMul (matVecC (M t) w i) (cConj (matVecC (M t) w j)))

/-- **Rectangular Bell Obstruction Lemma** (`unequal-optimizer-rigidity.tex`, Lemma 1):
    For `d ≥ 3` and any Schmidt expansion of rank `r ≥ 2` across `k | L` with pairwise
    rowspace-orthogonal flat Bell amplitudes `M_0, ..., M_{r-1}` (`M_t M_t* = c_t I_d`,
    `M_t M_s* = 0` for `t ≠ s`, and `c_0, c_1 > 0`), the explicit rank-1 projection covector
    `w = M_0* e_0 + M_1* e_1` on `ℂ^D` produces a conditioned marginal on `ℂ^d` that is
    exact diagonal `diag(c_0^2, c_1^2, 0, ..., 0)` of rank 2 — whose Newton probe is
    strictly positive (`> 0`), contradicting the vanishing of all Newton probes. -/
theorem rectangular_bell_rank_two_projection {r d D : Nat}
    (hd : 3 ≤ d) (hr : 2 ≤ r)
    (M : Fin r → MatC K d D) (c : Fin r → K)
    (hFlat : ∀ t : Fin r, ∀ i j : Fin d,
      matMulAdj (M t) (M t) i j = if i = j then ⟨c t, 0⟩ else cZero)
    (hOrth : ∀ t s : Fin r, t ≠ s → ∀ i j : Fin d, matMulAdj (M t) (M s) i j = cZero)
    (hc0 : (0 : K) < c ⟨0, by omega⟩) (hc1 : (0 : K) < c ⟨1, by omega⟩) :
    let e0 : Fin d := ⟨0, by omega⟩
    let e1 : Fin d := ⟨1, by omega⟩
    let w : Fin D → ComplexK K := fun l =>
      cAdd (cConj (M ⟨0, by omega⟩ e0 l)) (cConj (M ⟨1, by omega⟩ e1 l))
    let diagSpec : Fin d → K := fun i =>
      if i = e0 then c ⟨0, by omega⟩ * c ⟨0, by omega⟩
      else if i = e1 then c ⟨1, by omega⟩ * c ⟨1, by omega⟩
      else 0
    (∀ i j : Fin d,
      conditionedMarginal M w i j = if i = j then ⟨diagSpec i, 0⟩ else cZero) ∧
    (0 : K) < newtonProbe d diagSpec := by
  intro e0 e1 w diagSpec
  let t0 : Fin r := ⟨0, by omega⟩
  let t1 : Fin r := ⟨1, by omega⟩
  have ht01 : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp [t0, t1] at this
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  -- Compute M_t w = M_t M_0* e_0 + M_t M_1* e_1
  have hMw : ∀ (t : Fin r) (i : Fin d),
      matVecC (M t) w i = cAdd (matMulAdj (M t) (M t0) i e0) (matMulAdj (M t) (M t1) i e1) := by
    intro t i
    apply cExt
    · simp only [matVecC, matMulAdj, w, t0, t1, cAdd, cSum_re]
      rw [← fsum_add]
      apply fsum_congr; intro l
      simp only [cMul, cConj, left_distrib, sub_eq_add_neg, neg_add]
      ac_rfl
    · simp only [matVecC, matMulAdj, w, t0, t1, cAdd, cSum_im]
      rw [← fsum_add]
      apply fsum_congr; intro l
      simp only [cMul, cConj, left_distrib]
      ac_rfl
  -- Evaluate M_t w explicitly for t = t0, t = t1, and t ∉ {t0, t1}
  have hMw0 : ∀ i : Fin d,
      matVecC (M t0) w i = if i = e0 then ⟨c t0, 0⟩ else cZero := by
    intro i
    rw [hMw t0 i, hFlat t0 i e0, hOrth t0 t1 ht01 i e1]
    by_cases hi : i = e0 <;> simp [hi, cAdd, cZero, add_zero]
  have hMw1 : ∀ i : Fin d,
      matVecC (M t1) w i = if i = e1 then ⟨c t1, 0⟩ else cZero := by
    intro i
    rw [hMw t1 i, hOrth t1 t0 (Ne.symm ht01) i e0, hFlat t1 i e1]
    by_cases hi : i = e1 <;> simp [hi, cAdd, cZero, zero_add']
  have hMwOther : ∀ (t : Fin r), t ≠ t0 → t ≠ t1 → ∀ i : Fin d,
      matVecC (M t) w i = cZero := by
    intro t h0 h1 i
    rw [hMw t i, hOrth t t0 h0 i e0, hOrth t t1 h1 i e1]
    simp [cAdd, cZero, add_zero]
  -- Helper: extract two terms t0, t1 from a sum over Fin r when all other terms vanish
  have hsum_two : ∀ (g : Fin r → K), (∀ t, t ≠ t0 → t ≠ t1 → g t = 0) →
      fsum r g = g t0 + g t1 := by
    intro g hg
    have hcongr : fsum r g = fsum r (fun t =>
        (if t0 = t then g t0 else (0 : K)) + (if t1 = t then g t1 else (0 : K))) := by
      apply fsum_congr; intro t
      by_cases h0 : t0 = t
      · have h1 : ¬ (t1 = t) := by rw [← h0]; exact Ne.symm ht01
        rw [if_pos h0, if_neg h1, add_zero, h0]
      · by_cases h1 : t1 = t
        · rw [if_neg h0, if_pos h1, zero_add', h1]
        · rw [if_neg h0, if_neg h1, add_zero, hg t (Ne.symm h0) (Ne.symm h1)]
    rw [hcongr, fsum_add, fsum_ite_eq, fsum_ite_eq]
  constructor
  · intro i j
    apply cExt
    · simp only [conditionedMarginal, cSum_re]
      rw [hsum_two _ (fun t h0 h1 => by rw [hMwOther t h0 h1 i, hMwOther t h0 h1 j]; simp [cMul, cConj, cZero, zero_mul, sub_self])]
      rw [hMw0 i, hMw0 j, hMw1 i, hMw1 j]
      by_cases hi0 : i = e0
      · subst hi0
        by_cases hj0 : j = e0
        · subst hj0
          simp only [↓reduceIte, he01, diagSpec, t0, cMul, cConj, cZero,
                     zero_mul, neg_zero, sub_self, add_zero]
          simp only [sub_eq_add_neg, neg_zero, add_zero]
        · have hij : e0 ≠ j := Ne.symm hj0
          by_cases hj1 : j = e1
          · subst hj1
            simp only [↓reduceIte, he01, Ne.symm he01, cMul, cConj, cZero,
                       zero_mul, mul_zero, neg_zero, sub_self, add_zero]
          · simp only [↓reduceIte, hj0, hj1, hij, he01, cMul, cConj, cZero,
                       mul_zero, neg_zero, sub_self, add_zero]
      · by_cases hi1 : i = e1
        · subst hi1
          by_cases hj1 : j = e1
          · subst hj1
            simp only [↓reduceIte, Ne.symm he01, diagSpec, t1, cMul, cConj, cZero,
                       zero_mul, neg_zero, sub_self, zero_add']
            simp only [sub_eq_add_neg, neg_zero, add_zero]
          · have hij : e1 ≠ j := Ne.symm hj1
            by_cases hj0 : j = e0
            · subst hj0
              simp only [↓reduceIte, he01, Ne.symm he01, cMul, cConj, cZero,
                         zero_mul, mul_zero, neg_zero, sub_self, add_zero]
            · simp only [↓reduceIte, hj0, hj1, hij, Ne.symm he01, cMul, cConj, cZero,
                         mul_zero, neg_zero, sub_self, add_zero]
        · by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, hi0, hi1, diagSpec, cMul, cConj, cZero,
                       zero_mul, neg_zero, sub_self, add_zero]
          · by_cases hj0 : j = e0
            · subst hj0
              simp only [↓reduceIte, hi0, hi1, he01, cMul, cConj, cZero,
                         zero_mul, mul_zero, neg_zero, sub_self, add_zero]
            · by_cases hj1 : j = e1
              · subst hj1
                simp only [↓reduceIte, hi0, hi1, Ne.symm he01, cMul, cConj, cZero,
                           zero_mul, mul_zero, neg_zero, sub_self, add_zero]
              · simp only [↓reduceIte, hi0, hi1, hj0, hj1, hij, cMul, cConj, cZero,
                           zero_mul, neg_zero, sub_self, add_zero]
    · simp only [conditionedMarginal, cSum_im]
      rw [hsum_two _ (fun t h0 h1 => by rw [hMwOther t h0 h1 i, hMwOther t h0 h1 j]; simp [cMul, cConj, cZero, zero_mul, add_zero])]
      have him0 : ∀ k : Fin d, (matVecC (M t0) w k).im = 0 := fun k => by
        rw [hMw0 k]; by_cases hk : k = e0 <;> simp [hk, cZero]
      have him1 : ∀ k : Fin d, (matVecC (M t1) w k).im = 0 := fun k => by
        rw [hMw1 k]; by_cases hk : k = e1 <;> simp [hk, cZero]
      simp only [cMul, cConj, him0 i, him0 j, him1 i, him1 j, neg_zero, mul_zero, zero_mul, add_zero]
      by_cases hij : i = j <;> simp [hij, cZero]
  · -- Apply newton_forbids_rank_two to diagSpec with r1 = e0, r2 = e1, r3 = ⟨2, _⟩
    have hnn : ∀ i : Fin d, (0 : K) ≤ diagSpec i := by
      intro i
      by_cases h0 : i = e0
      · simp [diagSpec, h0]; exact sq_nonneg' _
      · by_cases h1 : i = e1
        · simp [diagSpec, h1]; exact sq_nonneg' _
        · simp [diagSpec, h0, h1]; exact le_refl 0
    have hp0 : (0 : K) < diagSpec e0 := by simp [diagSpec]; exact mul_pos hc0 hc0
    have hp1 : (0 : K) < diagSpec e1 := by simp [diagSpec, Ne.symm he01]; exact mul_pos hc1 hc1
    have hz2 : diagSpec ⟨2, by omega⟩ = 0 := by
      have h20 : (⟨2, by omega⟩ : Fin d) ≠ e0 := by intro h; have := congrArg Fin.val h; simp [e0] at this
      have h21 : (⟨2, by omega⟩ : Fin d) ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e1] at this
      simp [diagSpec, h20, h21]
    exact newton_forbids_rank_two hd hnn he01 hp0 hp1 hz2

-- ============================================================================
-- Section 4: Six-Factor Equality, Exterior-Square Rigidity & Singlet-Slice Criterion
-- ============================================================================

/-- Exact variance identity: `f * ∑ p_i^2 - (∑ p_i)^2 = (1/2) * ∑_{i,j} (p_i - p_j)^2`
    (here in factor-2 form `2 (f ∑ p_i^2 - (∑ p_i)^2) = ∑_{i,j} (p_i - p_j)^2`). -/
theorem variance_double_sum_identity (f : Nat) (p : Fin f → K) :
    fsum f (fun i => fsum f (fun j => (p i - p j) * (p i - p j))) =
    ofNat K 2 * (ofNat K f * fsum f (fun i => p i * p i) - fsum f p * fsum f p) := by
  have hexpand : ∀ i j : Fin f, (p i - p j) * (p i - p j) =
      p i * p i + p j * p j - ofNat K 2 * (p i * p j) := by
    intro i j
    have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [sub_mul, mul_sub, mul_sub, h2, right_distrib, one_mul']
    have e1 : p j * p i = p i * p j := by ac_rfl
    rw [e1]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have h1 : fsum f (fun i => fsum f (fun j => (p i - p j) * (p i - p j))) =
      fsum f (fun i => fsum f (fun j => p i * p i + p j * p j - ofNat K 2 * (p i * p j))) := by
    apply fsum_congr; intro i; apply fsum_congr; intro j; exact hexpand i j
  rw [h1]
  have hinner : ∀ i : Fin f,
      fsum f (fun j => p i * p i + p j * p j - ofNat K 2 * (p i * p j)) =
      ofNat K f * (p i * p i) + fsum f (fun j => p j * p j) - ofNat K 2 * (p i * fsum f p) := by
    intro i
    rw [fsum_sub, fsum_add, fsum_const, fsum_mul_left, fsum_mul_left]
  have h2 : fsum f (fun i => fsum f (fun j => p i * p i + p j * p j - ofNat K 2 * (p i * p j))) =
      fsum f (fun i => ofNat K f * (p i * p i) + fsum f (fun j => p j * p j) -
        ofNat K 2 * (p i * fsum f p)) := by
    apply fsum_congr; intro i; exact hinner i
  rw [h2, fsum_sub, fsum_add, fsum_mul_left, fsum_const, fsum_mul_left, fsum_mul_right]
  have h2def : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  rw [mul_sub]
  have hdouble : ofNat K f * fsum f (fun i => p i * p i) + ofNat K f * fsum f (fun i => p i * p i) =
      ofNat K 2 * (ofNat K f * fsum f (fun i => p i * p i)) := by
    rw [h2def, right_distrib, one_mul']
  rw [hdouble]

/-- **Six-factor trace-out transfer equality** (`unequal-optimizer-rigidity.tex`, Section 3):
    For `f ≥ 1` and a probability spectrum `p : Fin f → K` (`p_i ≥ 0`, `∑ p_i = 1`),
    `1 - ∑ p_i^2 ≤ 1 - 1 / f`, with equality **if and only if** `p` is uniform (`p_i = 1 / f`). -/
theorem trace_out_transfer_equality_iff {f : Nat} (hf : 1 ≤ f) {p : Fin f → K}
    (hp_sum : fsum f p = 1) :
    (1 - fsum f (fun i => p i * p i) ≤ 1 - 1 / ofNat K f) ∧
    (1 - fsum f (fun i => p i * p i) = 1 - 1 / ofNat K f ↔
      ∀ i : Fin f, p i = 1 / ofNat K f) := by
  have hf_pos : (0 : K) < ofNat K f := ofNat_pos (by omega)
  have hf_ne : ofNat K f ≠ 0 := ne_of_gt hf_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hvar := variance_double_sum_identity f p
  rw [hp_sum, mul_one] at hvar
  have hnn_double : (0 : K) ≤ fsum f (fun i => fsum f (fun j => (p i - p j) * (p i - p j))) :=
    fsum_nonneg (fun i => fsum_nonneg (fun j => sq_nonneg' _))
  have hnn_diff : (0 : K) ≤ ofNat K f * fsum f (fun i => p i * p i) - 1 := by
    rw [hvar] at hnn_double
    by_cases h : (0 : K) ≤ ofNat K f * fsum f (fun i => p i * p i) - 1
    · exact h
    · exfalso
      have hlt : ofNat K f * fsum f (fun i => p i * p i) - 1 < 0 := lt_of_not_le h
      have hneg := mul_lt_mul_of_pos_left hlt h2_pos
      rw [mul_zero] at hneg
      exact lt_irrefl _ (lt_of_lt_of_le hneg hnn_double)
  have h1le : 1 / ofNat K f ≤ fsum f (fun i => p i * p i) := by
    have hge : 1 ≤ ofNat K f * fsum f (fun i => p i * p i) := sub_nonneg.mp hnn_diff
    have hdiv := div_le_div_of_nonneg_right hge hf_pos
    rwa [mul_comm, mul_div_cancel hf_ne] at hdiv
  constructor
  · have hneg := neg_le_neg h1le
    have hadd := add_le_add (le_refl (1 : K)) hneg
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
  · constructor
    · intro heq
      have hsum_sq : fsum f (fun i => p i * p i) = 1 / ofNat K f := by
        have h1 := congrArg (fun x => 1 - x) heq
        simp only [sub_eq_add_neg, neg_add, neg_neg] at h1
        have hc : ∀ x : K, 1 + (-1 + x) = x := fun x => by
          rw [← add_assoc, add_neg_cancel', zero_add']
        rw [hc, hc] at h1
        exact h1
      have hd0 : fsum f (fun i => fsum f (fun j => (p i - p j) * (p i - p j))) = 0 := by
        rw [hvar, hsum_sq, mul_div_assoc (ofNat K f) 1 (ofNat K f), mul_one,
            div_self hf_ne, sub_self, mul_zero]
      have hrow0 : ∀ i, fsum f (fun j => (p i - p j) * (p i - p j)) = 0 :=
        (fsum_eq_zero_iff_of_nonneg (fun i => fsum_nonneg (fun j => sq_nonneg' _))).mp hd0
      have hall_eq : ∀ i j : Fin f, p i = p j := by
        intro i j
        have hij := (fsum_eq_zero_iff_of_nonneg (fun k => sq_nonneg' (p i - p k))).mp (hrow0 i) j
        have hdiff := sq_eq_zero_iff.mp hij
        have hadd := congrArg (fun x => x + p j) hdiff
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel'', add_zero, zero_add'] at hadd
        exact hadd
      intro i
      have hs : fsum f p = ofNat K f * p i := by
        have hcongr : fsum f p = fsum f (fun _ => p i) := by
          apply fsum_congr; intro j; exact hall_eq j i
        rw [hcongr, fsum_const]
      rw [hp_sum] at hs
      have hdiv := congrArg (fun x => x / ofNat K f) hs
      rw [mul_comm, mul_div_cancel hf_ne] at hdiv
      exact hdiv.symm
    · intro hunif
      have hsq : fsum f (fun i => p i * p i) = 1 / ofNat K f := by
        have hcongr : fsum f (fun i => p i * p i) =
            fsum f (fun _ => (1 / ofNat K f) * (1 / ofNat K f)) := by
          apply fsum_congr; intro i; rw [hunif i]
        rw [hcongr, fsum_const, div_mul_div _ _ _ _ hf_ne hf_ne, mul_one,
            mul_div_assoc (ofNat K f) 1 (ofNat K f * ofNat K f), mul_one,
            div_eq_div_iff (mul_ne_zero hf_ne hf_ne) hf_ne]
        rw [one_mul']
      rw [hsq]

/-- **Exterior-square Schmidt rank threshold** (`unequal-optimizer-rigidity.tex`, Section 3):
    For rank `r ≥ 3`, the exterior square has Schmidt rank `C(r, 2) = r(r - 1)/2 ≥ 3 > 1`
    (forcing identical-tester rigidity up to phase for `f ≥ 3`), whereas for `r = 2` it
    has Schmidt rank `C(2, 2) = 1` (permitting non-identical singlet-slice maximizers). -/
theorem exterior_square_schmidt_rank_gt_one (r : Nat) (hr : 3 ≤ r) :
    1 < r * (r - 1) / 2 := by
  have h1 : 3 ≤ r := hr
  have h2 : 2 ≤ r - 1 := by omega
  have hprod : 6 ≤ r * (r - 1) := Nat.mul_le_mul h1 h2
  omega

theorem exterior_square_schmidt_rank_two : 2 * (2 - 1) / 2 = 1 := rfl

/-- Exact unit-circle Cauchy–Schwarz gap identity for `f = 2` opposite slice norms:
    `2 (1 - (a0 b1 + a1 b0)) = (a0 - b1)^2 + (a1 - b0)^2` whenever `a0^2 + a1^2 = 1`
    and `b0^2 + b1^2 = 1`. -/
theorem singlet_unit_circle_cs_identity {a0 a1 b0 b1 : K}
    (ha : a0 * a0 + a1 * a1 = 1) (hb : b0 * b0 + b1 * b1 = 1) :
    ofNat K 2 * (1 - (a0 * b1 + a1 * b0)) =
    (a0 - b1) * (a0 - b1) + (a1 - b0) * (a1 - b0) := by
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
      mul_sub, mul_one, h2, right_distrib, one_mul']
  have e1 : b1 * a0 = a0 * b1 := by ac_rfl
  have e2 : b0 * a1 = a1 * b0 := by ac_rfl
  rw [e1, e2]
  have hsum2 : (a0 * a0 + a1 * a1) + (b0 * b0 + b1 * b1) = 1 + 1 := by rw [ha, hb]
  rw [← hsum2]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  ac_rfl

/-- **Exact `f = 2` singlet-slice upper bound and equality criterion**
    (`unequal-optimizer-rigidity.tex`, final paragraph):
    For unit testers `(x_0, x_1)` and `(y_0, y_1)` with slice norms `a_0, a_1, b_0, b_1 ≥ 0`
    (`a_0^2 + a_1^2 = 1`, `b_0^2 + b_1^2 = 1`), cross-slice projected norms `u ≤ h a_0 b_1`,
    `v ≤ h a_1 b_0` (with `h > 0`), and combined singlet norm `w ≤ u + v`:
    1. `w ≤ h` (giving singlet overlap `≤ h^2 / 2`);
    2. `w = h` **if and only if** all three hold: triangle equality `w = u + v`,
       both cross slices optimize the five-site projector (`u = h a_0 b_1 ∧ v = h a_1 b_0`),
       and the opposite slice norm vectors agree (`a_0 = b_1 ∧ a_1 = b_0`). -/
theorem singlet_slice_upper_bound_and_equality {a0 a1 b0 b1 u v w h : K}
    (hh : (0 : K) < h)
    (ha : a0 * a0 + a1 * a1 = 1) (hb : b0 * b0 + b1 * b1 = 1)
    (hu : u ≤ h * (a0 * b1)) (hv : v ≤ h * (a1 * b0)) (hw : w ≤ u + v) :
    w ≤ h ∧
    (w = h ↔ w = u + v ∧ u = h * (a0 * b1) ∧ v = h * (a1 * b0) ∧ a0 = b1 ∧ a1 = b0) := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hcs_id := singlet_unit_circle_cs_identity ha hb
  have hcs_nn : (0 : K) ≤ 1 - (a0 * b1 + a1 * b0) := by
    have hsq : (0 : K) ≤ ofNat K 2 * (1 - (a0 * b1 + a1 * b0)) := by
      rw [hcs_id]; exact add_nonneg_of_nonneg (sq_nonneg' _) (sq_nonneg' _)
    by_cases hle : (0 : K) ≤ 1 - (a0 * b1 + a1 * b0)
    · exact hle
    · exfalso
      have hlt := mul_lt_mul_of_pos_left (lt_of_not_le hle) h2_pos
      rw [mul_zero] at hlt
      exact lt_irrefl _ (lt_of_lt_of_le hlt hsq)
  have hcs : a0 * b1 + a1 * b0 ≤ 1 := sub_nonneg.mp hcs_nn
  have huv : u + v ≤ h * (a0 * b1 + a1 * b0) := by
    rw [left_distrib]; exact add_le_add hu hv
  have hprod : h * (a0 * b1 + a1 * b0) ≤ h := by
    have h1 := mul_le_mul_of_nonneg_left hcs (le_of_lt hh)
    rwa [mul_one] at h1
  refine ⟨le_trans hw (le_trans huv hprod), ?_⟩
  constructor
  · intro heq
    have hw_uv : w = u + v := by
      apply le_antisymm hw
      rw [heq]; exact le_trans huv hprod
    have huv_eq : u + v = h * (a0 * b1 + a1 * b0) := by
      apply le_antisymm huv
      rw [← hw_uv, heq]; exact hprod
    have hprod_eq : h * (a0 * b1 + a1 * b0) = h := by
      rw [← huv_eq, ← hw_uv, heq]
    have hu_eq : u = h * (a0 * b1) := by
      apply le_antisymm hu
      have h1 : h * (a0 * b1) + v ≤ u + v := by
        rw [huv_eq, left_distrib]; exact add_le_add (le_refl _) hv
      have h2 := add_le_add h1 (le_refl (-v))
      rwa [add_assoc, add_neg_cancel', add_zero, add_assoc, add_neg_cancel', add_zero] at h2
    have hv_eq : v = h * (a1 * b0) := by
      apply le_antisymm hv
      have h1 : u + h * (a1 * b0) ≤ u + v := by
        rw [huv_eq, left_distrib]; exact add_le_add hu (le_refl _)
      have h2 := add_le_add (le_refl (-u)) h1
      rwa [← add_assoc, neg_add_cancel'', zero_add', ← add_assoc, neg_add_cancel'', zero_add'] at h2
    have hcs_eq : a0 * b1 + a1 * b0 = 1 := by
      have h1 := congrArg (fun x => x / h) hprod_eq
      rw [mul_comm, mul_div_cancel (ne_of_gt hh), div_self (ne_of_gt hh)] at h1
      exact h1
    have hsq0 : (a0 - b1) * (a0 - b1) + (a1 - b0) * (a1 - b0) = 0 := by
      rw [← hcs_id, hcs_eq, sub_self, mul_zero]
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg' _) (sq_nonneg' _)).mp hsq0 with ⟨h0, h1⟩
    have ha0b1 : a0 = b1 := by
      have hd := sq_eq_zero_iff.mp h0
      have hadd := congrArg (fun x => x + b1) hd
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel'', add_zero, zero_add'] at hadd
      exact hadd
    have ha1b0 : a1 = b0 := by
      have hd := sq_eq_zero_iff.mp h1
      have hadd := congrArg (fun x => x + b0) hd
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel'', add_zero, zero_add'] at hadd
      exact hadd
    exact ⟨hw_uv, hu_eq, hv_eq, ha0b1, ha1b0⟩
  · rintro ⟨hw_uv, hu_eq, hv_eq, ha0b1, ha1b0⟩
    rw [hw_uv, hu_eq, hv_eq, ← left_distrib, ← ha0b1, ← ha1b0, ha, mul_one]

end UnequalOptimizerRigidity

end WHTensorNorm

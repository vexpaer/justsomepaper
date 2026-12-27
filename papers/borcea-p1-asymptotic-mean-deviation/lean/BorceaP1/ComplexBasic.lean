import BorceaP1.RatBasic

/-!
# Complex Numbers, Square Roots, General AM–GM & $\ell^p$-Variance Monotonicity

Self-contained algebraic and geometric infrastructure over any `OrderedField K` /
`OrderedFieldWithSqrt K` (covering `ℝ` and any real closed field, with zero Mathlib):

1. `pow`, `fprod`, `bernoulli_nonneg`, and the general `m`-variable AM–GM inequality
   `am_gm_fprod : fprod m x ≤ pow (fsum m x / m) m`.
2. `OrderedFieldWithSqrt K` with `sqrt_le_sqrt`, `sqrt_mul`, `sqrt_div`, and the
   exact Theorem 52 lower bound `sqrt_lower_bound : 1 + u/2 - u²/8 ≤ sqrt (1 + u)`.
3. Complex numbers `Cx K` with `absC`, triangle inequality `absC_tri`, reverse
   triangle inequality `absC_sub_ge`, finite complex sums `fsumC`, and `absC_fsumC_le`.
4. $\ell^p$-norm monotonicity (`σ₁ ≤ σ₂ ≤ σ_∞`) for Theorem 1's corollary.
-/

namespace BorceaP1

open OrderedField

/-! ### Powers, Finite Products & General `m`-Variable AM–GM -/

section PowerAndAMGM

variable {K : Type} [OrderedField K]

def pow (a : K) : Nat → K
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_zero (a : K) : pow a 0 = 1 := rfl
theorem pow_succ (a : K) (n : Nat) : pow a (n + 1) = pow a n * a := rfl
theorem pow_one (a : K) : pow a 1 = a := by simp [pow, one_mul']

theorem pow_one_base : ∀ n : Nat, pow (1 : K) n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, pow_one_base n, mul_one]

theorem pow_nonneg {a : K} (ha : (0 : K) ≤ a) : ∀ n : Nat, (0 : K) ≤ pow a n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : K} (ha : (0 : K) < a) : ∀ n : Nat, (0 : K) < pow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_mul (a b : K) : ∀ n : Nat, pow (a * b) n = pow a n * pow b n
  | 0 => by simp [pow, one_mul']
  | n + 1 => by
      simp only [pow, pow_mul a b n]
      ac_rfl

theorem pow_div (a b : K) (hb : b ≠ 0) : ∀ n : Nat, pow (a / b) n = pow a n / pow b n
  | 0 => by simp [pow, div_one]
  | n + 1 => by
      have hbn : pow b n ≠ 0 := by
        induction n with
        | zero => exact one_ne_zero
        | succ k ih => exact mul_ne_zero ih hb
      simp only [pow, pow_div a b hb n]
      exact div_mul_div _ _ _ _ hbn hb

theorem pow_le_pow {a b : K} (ha : (0 : K) ≤ a) (hab : a ≤ b) : ∀ n : Nat, pow a n ≤ pow b n
  | 0 => le_refl 1
  | n + 1 => by
      have hb : (0 : K) ≤ b := le_trans ha hab
      have ih := pow_le_pow ha hab n
      exact le_trans (mul_le_mul_of_nonneg_right ih ha)
        (mul_le_mul_of_nonneg_left hab (pow_nonneg hb n))

/-- Bernoulli's inequality for `u ≥ 0`: `1 + n u ≤ (1 + u)^n`. -/
theorem bernoulli_nonneg {u : K} (hu : (0 : K) ≤ u) :
    ∀ n : Nat, 1 + ofNat K n * u ≤ pow (1 + u) n
  | 0 => by simp [pow, ofNat, zero_mul, add_zero]; exact le_refl 1
  | n + 1 => by
      have h1u : (0 : K) ≤ 1 + u := by
        have := add_le_add zero_le_one hu; rwa [add_zero] at this
      have ih := bernoulli_nonneg hu n
      have hmul := mul_le_mul_of_nonneg_right ih h1u
      have hexp : (1 + ofNat K n * u) * (1 + u) =
          (1 + ofNat K (n + 1) * u) + ofNat K n * (u * u) := by
        rw [ofNat, right_distrib, one_mul', left_distrib, right_distrib, one_mul', mul_one]
        have h1 : ofNat K n * u * u = ofNat K n * (u * u) := mul_assoc ..
        rw [h1]; ac_rfl
      have hsq : (0 : K) ≤ ofNat K n * (u * u) := mul_nonneg (ofNat_nonneg n) (sq_nonneg u)
      have hle : 1 + ofNat K (n + 1) * u ≤ (1 + ofNat K (n + 1) * u) + ofNat K n * (u * u) := by
        have := add_le_add_left (1 + ofNat K (n + 1) * u) hsq
        rwa [add_zero] at this
      rw [← hexp] at hle
      exact le_trans hle hmul

/-- Key step for AM–GM: for `m ≥ 1` and `0 ≤ t < m`, `(1 - t/m)^m * (1 + t) ≤ 1`. -/
theorem am_gm_step_ineq {m : Nat} (hm : 0 < m) {t : K} (ht0 : (0 : K) ≤ t) (htm : t < ofNat K m) :
    pow (1 - t / ofNat K m) m * (1 + t) ≤ 1 := by
  have hm_pos : (0 : K) < ofNat K m := ofNat_pos hm
  have hm_ne : ofNat K m ≠ 0 := ne_of_gt hm_pos
  have hmt_pos : (0 : K) < ofNat K m - t := sub_pos.mpr htm
  have hmt_ne : ofNat K m - t ≠ 0 := ne_of_gt hmt_pos
  have hbase_eq : 1 - t / ofNat K m = (ofNat K m - t) / ofNat K m := by
    rw [sub_div, div_self hm_ne]
  have hbase_pos : (0 : K) < 1 - t / ofNat K m := by
    rw [hbase_eq]; exact div_pos hmt_pos hm_pos
  have hinv_eq : 1 / (1 - t / ofNat K m) = 1 + t / (ofNat K m - t) := by
    rw [hbase_eq]
    have h1 : 1 + t / (ofNat K m - t) = ofNat K m / (ofNat K m - t) := by
      rw [← div_self hmt_ne, ← add_div, sub_add_cancel]
    rw [h1, div_eq_div_iff (ne_of_gt (div_pos hmt_pos hm_pos)) hmt_ne, one_mul',
        mul_div_assoc, mul_comm (ofNat K m), mul_div_cancel hm_ne]
  have hu : (0 : K) ≤ t / (ofNat K m - t) := div_nonneg ht0 hmt_pos
  have hbern := bernoulli_nonneg hu m
  rw [← hinv_eq] at hbern
  have hge_1t : 1 + t ≤ 1 + ofNat K m * (t / (ofNat K m - t)) := by
    apply add_le_add_left
    have hdiff : ofNat K m * (t / (ofNat K m - t)) - t = (t * t) / (ofNat K m - t) := by
      have ht_eq : t = (t * (ofNat K m - t)) / (ofNat K m - t) := (mul_div_cancel hmt_ne).symm
      rw [mul_div_assoc]
      conv => lhs; rhs; rw [ht_eq]
      rw [← sub_div, mul_sub]
      congr 1
      rw [mul_comm t (ofNat K m), sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          ← add_assoc, add_neg_cancel', zero_add']
    exact sub_nonneg.mp (hdiff.symm ▸ div_nonneg (sq_nonneg t) hmt_pos)
  have h1t_le : 1 + t ≤ pow (1 / (1 - t / ofNat K m)) m := le_trans hge_1t hbern
  have hpow_pos : (0 : K) < pow (1 - t / ofNat K m) m := pow_pos hbase_pos m
  have hpow_ne : pow (1 - t / ofNat K m) m ≠ 0 := ne_of_gt hpow_pos
  have hpow_inv : pow (1 / (1 - t / ofNat K m)) m = 1 / pow (1 - t / ofNat K m) m := by
    rw [pow_div 1 (1 - t / ofNat K m) (ne_of_gt hbase_pos) m, pow_one_base m]
  rw [hpow_inv] at h1t_le
  have hmul := mul_le_mul_of_nonneg_left h1t_le (le_of_lt hpow_pos)
  rwa [mul_div_assoc, mul_one, div_self hpow_ne] at hmul

def fprod {K : Type} [OrderedField K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 1
  | n + 1, f => fprod n (fun i => f i.castSucc) * f (Fin.last n)

theorem fprod_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ fprod n f := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem fprod_pos {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) < f i) :
    (0 : K) < fprod n f := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem fprod_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    fprod n f = fprod n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fprod]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem fprod_mul {n : Nat} (f g : Fin n → K) :
    fprod n (fun i => f i * g i) = fprod n f * fprod n g := by
  induction n with
  | zero => simp [fprod, one_mul']
  | succ k ih => simp only [fprod, ih]; ac_rfl

theorem fprod_le_fprod {n : Nat} {f g : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    fprod n f ≤ fprod n g := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
      simp only [fprod]
      have hg : ∀ i : Fin (k + 1), (0 : K) ≤ g i := fun i => le_trans (hf i) (hfg i)
      exact le_trans
        (mul_le_mul_of_nonneg_right (ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc)) (hf (Fin.last k)))
        (mul_le_mul_of_nonneg_left (hfg (Fin.last k)) (fprod_nonneg (fun i => hg i.castSucc)))

/-- Helper: swap index `j` to `Fin.last n` preserving `fsum` and `fprod`. -/
def swapLast {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = j then Fin.last n
  else if i = Fin.last n then j
  else i

theorem fsum_extract {n : Nat} (f : Fin (n + 1) → K) (j : Fin (n + 1)) :
    fsum (n + 1) f = fsum n (fun i => f (swapLast j i.castSucc)) + f j := by
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [fsum]
    congr 1
    apply fsum_congr; intro i
    unfold swapLast
    have hne : i.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · have hjlt : j.val < n := by
      have := j.isLt; have : j.val ≠ n := fun h => hj (Fin.ext h); omega
    let j' : Fin n := ⟨j.val, hjlt⟩
    have hj_eq : j = j'.castSucc := Fin.ext rfl
    have hgoal : ∀ i : Fin n,
        f (swapLast j i.castSucc) = if i = j' then f (Fin.last n) else f i.castSucc := by
      intro i
      unfold swapLast
      by_cases hi : i = j'
      · subst hi; simp [hj_eq.symm]
      · have hne1 : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simpa [j'] using this))
        have hne2 : i.castSucc ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne1, hne2, hi]
    have hrep : ∀ (r : Nat) (g : Fin r → K) (k : Fin r) (v : K),
        fsum r (fun i => if i = k then v else g i) + g k = fsum r g + v := by
      intro r; induction r with
      | zero => intro _ k; exact Fin.elim0 k
      | succ s ihs =>
          intro g k v
          simp only [fsum]
          by_cases hk : k = Fin.last s
          · subst hk
            have hpre : fsum s (fun i => if i.castSucc = Fin.last s then v else g i.castSucc) =
                fsum s (fun i => g i.castSucc) := by
              apply fsum_congr; intro i
              have hne : i.castSucc ≠ Fin.last s := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp [hne]
            rw [hpre]; simp only [↓reduceIte]; ac_rfl
          · have hklt : k.val < s := by
              have := k.isLt; have : k.val ≠ s := fun h => hk (Fin.ext h); omega
            let k' : Fin s := ⟨k.val, hklt⟩
            have hkeq : k = k'.castSucc := Fin.ext rfl
            have hpre : fsum s (fun i => if i.castSucc = k then v else g i.castSucc) =
                fsum s (fun i => if i = k' then v else g i.castSucc) := by
              apply fsum_congr; intro i
              have hiff : i.castSucc = k ↔ i = k' := by
                constructor
                · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa [k'] using this)
                · intro h; subst h; exact hkeq.symm
              by_cases hi : i = k'
              · rw [if_pos (hiff.mpr hi), if_pos hi]
              · rw [if_neg (mt hiff.mp hi), if_neg hi]
            have hne_last : Fin.last s ≠ k := Ne.symm hk
            rw [hpre, if_neg hne_last]
            have hihs := ihs (fun i => g i.castSucc) k' v
            have hgk : g k = g k'.castSucc := congrArg g hkeq
            rw [hgk]
            calc fsum s (fun i => if i = k' then v else g i.castSucc) + g (Fin.last s) + g k'.castSucc
                = (fsum s (fun i => if i = k' then v else g i.castSucc) + g k'.castSucc) + g (Fin.last s) := by ac_rfl
              _ = (fsum s (fun i => g i.castSucc) + v) + g (Fin.last s) := by rw [hihs]
              _ = fsum s (fun i => g i.castSucc) + g (Fin.last s) + v := by ac_rfl
    simp only [fsum]
    rw [fsum_congr hgoal]
    have := hrep n (fun i => f i.castSucc) j' (f (Fin.last n))
    simpa [← hj_eq] using this.symm

theorem fprod_extract {n : Nat} (f : Fin (n + 1) → K) (j : Fin (n + 1)) :
    fprod (n + 1) f = fprod n (fun i => f (swapLast j i.castSucc)) * f j := by
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [fprod]
    congr 1
    apply fprod_congr; intro i
    unfold swapLast
    have hne : i.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · have hjlt : j.val < n := by
      have := j.isLt; have : j.val ≠ n := fun h => hj (Fin.ext h); omega
    let j' : Fin n := ⟨j.val, hjlt⟩
    have hj_eq : j = j'.castSucc := Fin.ext rfl
    have hgoal : ∀ i : Fin n,
        f (swapLast j i.castSucc) = if i = j' then f (Fin.last n) else f i.castSucc := by
      intro i
      unfold swapLast
      by_cases hi : i = j'
      · subst hi; simp [hj_eq.symm]
      · have hne1 : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simpa [j'] using this))
        have hne2 : i.castSucc ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne1, hne2, hi]
    have hrep : ∀ (r : Nat) (g : Fin r → K) (k : Fin r) (v : K),
        fprod r (fun i => if i = k then v else g i) * g k = fprod r g * v := by
      intro r; induction r with
      | zero => intro _ k; exact Fin.elim0 k
      | succ s ihs =>
          intro g k v
          simp only [fprod]
          by_cases hk : k = Fin.last s
          · subst hk
            have hpre : fprod s (fun i => if i.castSucc = Fin.last s then v else g i.castSucc) =
                fprod s (fun i => g i.castSucc) := by
              apply fprod_congr; intro i
              have hne : i.castSucc ≠ Fin.last s := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp [hne]
            rw [hpre]; simp only [↓reduceIte]; ac_rfl
          · have hklt : k.val < s := by
              have := k.isLt; have : k.val ≠ s := fun h => hk (Fin.ext h); omega
            let k' : Fin s := ⟨k.val, hklt⟩
            have hkeq : k = k'.castSucc := Fin.ext rfl
            have hpre : fprod s (fun i => if i.castSucc = k then v else g i.castSucc) =
                fprod s (fun i => if i = k' then v else g i.castSucc) := by
              apply fprod_congr; intro i
              have hiff : i.castSucc = k ↔ i = k' := by
                constructor
                · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa [k'] using this)
                · intro h; subst h; exact hkeq.symm
              by_cases hi : i = k'
              · rw [if_pos (hiff.mpr hi), if_pos hi]
              · rw [if_neg (mt hiff.mp hi), if_neg hi]
            have hne_last : Fin.last s ≠ k := Ne.symm hk
            rw [hpre, if_neg hne_last]
            have hihs := ihs (fun i => g i.castSucc) k' v
            have hgk : g k = g k'.castSucc := congrArg g hkeq
            rw [hgk]
            calc fprod s (fun i => if i = k' then v else g i.castSucc) * g (Fin.last s) * g k'.castSucc
                = (fprod s (fun i => if i = k' then v else g i.castSucc) * g k'.castSucc) * g (Fin.last s) := by ac_rfl
              _ = (fprod s (fun i => g i.castSucc) * v) * g (Fin.last s) := by rw [hihs]
              _ = fprod s (fun i => g i.castSucc) * g (Fin.last s) * v := by ac_rfl
    simp only [fprod]
    rw [fprod_congr hgoal]
    have := hrep n (fun i => f i.castSucc) j' (f (Fin.last n))
    simpa [← hj_eq] using this.symm

/-- **General `m`-variable AM–GM Inequality over any `OrderedField K`**:
    For any `m ≥ 1` and `x : Fin m → K` with `x_i ≥ 0`,
    `∏_{i=1}^m x_i ≤ ((1/m) ∑_{i=1}^m x_i)^m`. -/
theorem am_gm_fprod : ∀ {m : Nat} (_hm : 0 < m) (x : Fin m → K),
    (∀ i, (0 : K) ≤ x i) → fprod m x ≤ pow (fsum m x / ofNat K m) m
  | 0, hm, _, _ => by omega
  | 1, _, x, _ => by
      simp only [fprod, fsum, pow, zero_add', one_mul', ofNat_one, div_one]
      exact le_refl (x (Fin.last 0))
  | m + 2, _, x, hx => by
      let n := m + 1
      have hn_pos : (0 : K) < ofNat K n := ofNat_pos (by omega)
      have hn1_pos : (0 : K) < ofNat K (n + 1) := ofNat_pos (by omega)
      have hn_ne : ofNat K n ≠ 0 := ne_of_gt hn_pos
      have hn1_ne : ofNat K (n + 1) ≠ 0 := ne_of_gt hn1_pos
      let A := fsum (n + 1) x / ofNat K (n + 1)
      have hA_nonneg : (0 : K) ≤ A := div_nonneg (fsum_nonneg hx) hn1_pos
      by_cases hA0 : A = 0
      · have hsum0 : fsum (n + 1) x = 0 := by
          have := congrArg (· * ofNat K (n + 1)) hA0
          rwa [div_mul_cancel hn1_ne, zero_mul] at this
        have hx0 : x (Fin.last n) = 0 := by
          have hpre : (0 : K) ≤ fsum n (fun i => x i.castSucc) := fsum_nonneg (fun i => hx i.castSucc)
          have hle : x (Fin.last n) ≤ fsum (n + 1) x := by
            simp only [fsum]
            have := add_le_add_right (x (Fin.last n)) hpre
            rwa [zero_add'] at this
          rw [hsum0] at hle
          exact le_antisymm hle (hx (Fin.last n))
        have hprod0 : fprod (n + 1) x = 0 := by simp [fprod, hx0, mul_zero]
        change fprod (n + 1) x ≤ pow A (n + 1)
        rw [hprod0, hA0]
        exact pow_nonneg (le_refl 0) (n + 1)
      · have hA_pos : (0 : K) < A := by
          rw [lt_iff_le_not_le]; exact ⟨hA_nonneg, fun hle => hA0 (le_antisymm hle hA_nonneg)⟩
        have hex : ∃ j : Fin (n + 1), A ≤ x j := by
          have hw_sum : fsum (n + 1) (fun _ => (1 : K) / ofNat K (n + 1)) = 1 := by
            rw [fsum_const, mul_div_assoc, mul_one, div_self hn1_ne]
          have hsum_eq : fsum (n + 1) (fun i => ((1 : K) / ofNat K (n + 1)) * x i) = A := by
            rw [fsum_mul_left, div_mul_eq_mul_div, one_mul']
          exact exists_le_of_fsum_le (fun _ => div_nonneg zero_le_one hn1_pos) hw_sum (hsum_eq ▸ le_refl A)
        rcases hex with ⟨j, hj⟩
        let y : Fin n → K := fun i => x (swapLast j i.castSucc)
        have hy : ∀ i, (0 : K) ≤ y i := fun i => hx _
        have hih := am_gm_fprod (m := n) (by omega) y hy
        have hprod_eq : fprod (n + 1) x = fprod n y * x j := fprod_extract x j
        have hsum_eq : fsum (n + 1) x = fsum n y + x j := fsum_extract x j
        let B := fsum n y / ofNat K n
        have hB_nonneg : (0 : K) ≤ B := div_nonneg (fsum_nonneg hy) hn_pos
        have hle1 : fprod (n + 1) x ≤ pow B n * x j := by
          rw [hprod_eq]
          exact mul_le_mul_of_nonneg_right hih (hx j)
        let t := (x j - A) / A
        have ht0 : (0 : K) ≤ t := div_nonneg (sub_nonneg.mpr hj) hA_pos
        have hxj_eq : x j = A * (1 + t) := by
          dsimp only [t]
          rw [left_distrib, mul_one, mul_div_assoc, mul_comm A, mul_div_cancel hA0, add_comm, sub_add_cancel]
        have hsum_A : fsum (n + 1) x = ofNat K (n + 1) * A := by
          dsimp only [A]; rw [mul_div_assoc, mul_comm, mul_div_cancel hn1_ne]
        have hB_eq : B = A * (1 - t / ofNat K n) := by
          have h1 : fsum n y = ofNat K n * A - (x j - A) := by
            have h2 : fsum n y + x j = (ofNat K n + 1) * A := by
              rw [← hsum_eq, hsum_A, ofNat]
            rw [right_distrib, one_mul'] at h2
            apply add_right_cancel (c := x j)
            rw [h2, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
            calc ofNat K n * A + A = ofNat K n * A + A + (x j + -x j) := by rw [add_neg_cancel', add_zero]
              _ = ofNat K n * A + (-x j + A) + x j := by ac_rfl
          have h2 : B = (ofNat K n * A - (x j - A)) / ofNat K n := congrArg (· / ofNat K n) h1
          rw [h2, sub_div, mul_comm (ofNat K n) A, mul_div_cancel hn_ne]
          have h3 : (x j - A) / ofNat K n = A * (t / ofNat K n) := by
            dsimp only [t]
            rw [mul_div_assoc, mul_div_assoc, mul_comm A, mul_div_cancel hA0]
          rw [h3, mul_sub, mul_one]
        by_cases htm : t < ofNat K n
        · have hstep := am_gm_step_ineq (m := n) (by omega) ht0 htm
          have hpow_B : pow B n = pow A n * pow (1 - t / ofNat K n) n := by
            rw [hB_eq, pow_mul]
          have hbound : pow B n * x j ≤ pow A (n + 1) := by
            rw [hpow_B, hxj_eq]
            have hrearr : pow A n * pow (1 - t / ofNat K n) n * (A * (1 + t)) =
                pow A (n + 1) * (pow (1 - t / ofNat K n) n * (1 + t)) := by
              rw [pow_succ A n]; ac_rfl
            rw [hrearr]
            have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hA_nonneg (n + 1))
            rwa [mul_one] at hmul
          exact le_trans hle1 hbound
        · have hle_t : ofNat K n ≤ t := by
            apply Classical.byContradiction
            intro hnot
            exact htm (lt_of_not_le hnot)
          have h1sub : 1 - t / ofNat K n ≤ 0 := by
            have h1 : 1 ≤ t / ofNat K n := by rwa [le_div_iff hn_pos, one_mul']
            have h2 := sub_nonneg.mpr h1
            have h3 := neg_le_neg h2
            rw [neg_zero] at h3
            have heq : -(t / ofNat K n - 1) = 1 - t / ofNat K n := by
              rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
            rwa [heq] at h3
          have hB_le0 : B ≤ 0 := by
            rw [hB_eq]
            have := mul_le_mul_of_nonneg_left h1sub hA_nonneg
            rwa [mul_zero] at this
          have hB0 : B = 0 := le_antisymm hB_le0 hB_nonneg
          have hpowB0 : pow B n = 0 := by
            change pow B (m + 1) = 0
            rw [hB0, pow_succ, mul_zero]
          rw [hpowB0, zero_mul] at hle1
          exact le_trans hle1 (pow_nonneg hA_nonneg (n + 1))

end PowerAndAMGM

/-! ### Ordered Field with Square Roots (`OrderedFieldWithSqrt`) -/

class OrderedFieldWithSqrt (K : Type) extends OrderedField K where
  sqrt : K → K
  sqrt_nonneg : ∀ x : K, (0 : K) ≤ x → (0 : K) ≤ sqrt x
  sqrt_sq : ∀ x : K, (0 : K) ≤ x → sqrt x * sqrt x = x

namespace OrderedFieldWithSqrt

variable {K : Type} [OrderedFieldWithSqrt K]

theorem sqrt_zero : sqrt (0 : K) = 0 := by
  have h := sqrt_sq (0 : K) (le_refl 0)
  rcases mul_eq_zero_iff.mp h with h0 | h0 <;> exact h0

theorem sqrt_eq_of_sq {a x : K} (ha : (0 : K) ≤ a) (hx : (0 : K) ≤ x) (hsq : a * a = x) :
    sqrt x = a := by
  have h1 : (sqrt x - a) * (sqrt x + a) = 0 := by
    rw [sub_mul, left_distrib, left_distrib, sqrt_sq x hx, hsq]
    have hc : a * sqrt x = sqrt x * a := mul_comm ..
    rw [hc, sub_eq_add_neg, neg_add]
    calc x + sqrt x * a + (-(sqrt x * a) + -x)
        = (x + -x) + (sqrt x * a + -(sqrt x * a)) := by ac_rfl
      _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_zero]
  rcases mul_eq_zero_iff.mp h1 with hsub | hadd
  · have := congrArg (· + a) hsub
    rwa [sub_add_cancel, zero_add'] at this
  · have hs : (0 : K) ≤ sqrt x := sqrt_nonneg x hx
    have hle1 : sqrt x ≤ 0 := by
      have h := add_le_add_left (sqrt x) ha
      rw [add_zero, hadd] at h; exact h
    have hle2 : a ≤ 0 := by
      have h := add_le_add_right a hs
      rw [zero_add', hadd] at h; exact h
    rw [le_antisymm hle1 hs, le_antisymm hle2 ha]

theorem sqrt_mul_self {a : K} (ha : (0 : K) ≤ a) : sqrt (a * a) = a :=
  sqrt_eq_of_sq ha (sq_nonneg a) rfl

theorem sqrt_one : sqrt (1 : K) = 1 :=
  sqrt_eq_of_sq zero_le_one zero_le_one (one_mul' 1)

theorem sqrt_pos {x : K} (hx : (0 : K) < x) : (0 : K) < sqrt x := by
  have hnn := sqrt_nonneg x (le_of_lt hx)
  rw [lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have hz : sqrt x = 0 := le_antisymm hle hnn
  have hsq := sqrt_sq x (le_of_lt hx)
  rw [hz, zero_mul] at hsq
  exact ne_of_gt hx hsq.symm

theorem sqrt_le_sqrt {x y : K} (hx : (0 : K) ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y := by
  have hy : (0 : K) ≤ y := le_trans hx hxy
  rcases le_total (sqrt x) (sqrt y) with h | h
  · exact h
  · have hsq : sqrt y * sqrt y ≤ sqrt x * sqrt x :=
      le_trans (mul_le_mul_of_nonneg_right h (sqrt_nonneg y hy))
        (mul_le_mul_of_nonneg_left h (sqrt_nonneg x hx))
    rw [sqrt_sq x hx, sqrt_sq y hy] at hsq
    have heq : x = y := le_antisymm hxy hsq
    rw [heq]; exact le_refl _

theorem sqrt_mul {x y : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y) :
    sqrt (x * y) = sqrt x * sqrt y := by
  apply sqrt_eq_of_sq (mul_nonneg (sqrt_nonneg x hx) (sqrt_nonneg y hy)) (mul_nonneg hx hy)
  calc (sqrt x * sqrt y) * (sqrt x * sqrt y)
      = (sqrt x * sqrt x) * (sqrt y * sqrt y) := by ac_rfl
    _ = x * y := by rw [sqrt_sq x hx, sqrt_sq y hy]

theorem sqrt_div {x y : K} (hx : (0 : K) ≤ x) (hy : (0 : K) < y) :
    sqrt (x / y) = sqrt x / sqrt y := by
  have hsy_pos : (0 : K) < sqrt y := sqrt_pos hy
  have hsy_ne : sqrt y ≠ 0 := ne_of_gt hsy_pos
  apply sqrt_eq_of_sq (div_nonneg (sqrt_nonneg x hx) hsy_pos) (div_nonneg hx hy)
  rw [div_mul_div _ _ _ _ hsy_ne hsy_ne, sqrt_sq x hx, sqrt_sq y (le_of_lt hy)]

/-- **Exact Elementary Square-Root Lower Bound (used in Lemma 3.1 / Theorem 52)**:
    For all `u ≥ 0`, `1 + u / 2 - u² / 8 ≤ sqrt (1 + u)`. -/
theorem sqrt_lower_bound {u : K} (hu : (0 : K) ≤ u) :
    1 + u / ofNat K 2 - (u * u) / ofNat K 8 ≤ sqrt (1 + u) := by
  have h1u : (0 : K) ≤ 1 + u := by
    have := add_le_add zero_le_one hu; rwa [add_zero] at this
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h64_pos : (0 : K) < ofNat K 64 := ofNat_pos (by omega)
  let L := 1 + u / ofNat K 2 - (u * u) / ofNat K 8
  rcases le_total L 0 with hL0 | hL0
  · exact le_trans hL0 (sqrt_nonneg (1 + u) h1u)
  · have hu_le8 : u ≤ ofNat K 8 := by
      rcases le_total u (ofNat K 8) with h | h
      · exact h
      · have h8L : ofNat K 8 * L = ofNat K 8 + ofNat K 4 * u - u * u := by
          dsimp only [L]
          rw [mul_sub, left_distrib, mul_one, mul_div_assoc, mul_div_assoc,
              mul_comm (ofNat K 8) (u * u), mul_div_cancel (ne_of_gt h8_pos)]
          congr 1; congr 1
          have h8eq : ofNat K 8 = ofNat K 4 * ofNat K 2 := by rw [← ofNat_mul]
          rw [h8eq, mul_assoc, mul_comm (ofNat K 2) u, ← mul_assoc, mul_div_cancel (ne_of_gt h2_pos)]
        have h8L_nn : (0 : K) ≤ ofNat K 8 + ofNat K 4 * u - u * u := by
          rw [← h8L]; exact mul_nonneg (le_of_lt h8_pos) hL0
        have hu4 : ofNat K 4 ≤ u - ofNat K 4 := by
          have h84 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
          rw [h84] at h
          have := add_le_add_right (-ofNat K 4) h
          rwa [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at this
        have hprod : ofNat K 32 ≤ u * (u - ofNat K 4) := by
          have h32 : ofNat K 32 = ofNat K 8 * ofNat K 4 := by rw [← ofNat_mul]
          rw [h32]
          exact le_trans (mul_le_mul_of_nonneg_right h (ofNat_nonneg 4))
            (mul_le_mul_of_nonneg_left hu4 hu)
        have hneg : ofNat K 8 + ofNat K 4 * u - u * u ≤ -(ofNat K 24) := by
          have heq : ofNat K 8 + ofNat K 4 * u - u * u = ofNat K 8 - u * (u - ofNat K 4) := by
            rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
                mul_comm u (ofNat K 4)]; ac_rfl
          rw [heq]
          have h24 : ofNat K 8 - ofNat K 32 = -(ofNat K 24) := by
            have h32 : ofNat K 32 = ofNat K 8 + ofNat K 24 := by rw [← ofNat_add]
            rw [h32, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel', zero_add']
          rw [← h24]
          have hadd := add_le_add_left (ofNat K 8) (neg_le_neg hprod)
          rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
        have hcontra : (0 : K) ≤ -(ofNat K 24) := le_trans h8L_nn hneg
        have h24_pos : (0 : K) < ofNat K 24 := ofNat_pos (by omega)
        have h24_le0 : ofNat K 24 ≤ 0 := by
          have := neg_le_neg hcontra; rwa [neg_neg, neg_zero] at this
        exact False.elim (not_le_of_lt h24_pos h24_le0)
    have hdiff_id : ofNat K 64 * ((1 + u) - L * L) = (u * u * u) * (ofNat K 8 - u) := by
      have h8L : ofNat K 8 * L = ofNat K 8 + ofNat K 4 * u - u * u := by
        dsimp only [L]
        rw [mul_sub, left_distrib, mul_one, mul_div_assoc, mul_div_assoc,
            mul_comm (ofNat K 8) (u * u), mul_div_cancel (ne_of_gt h8_pos)]
        congr 1; congr 1
        have h8eq : ofNat K 8 = ofNat K 4 * ofNat K 2 := by rw [← ofNat_mul]
        rw [h8eq, mul_assoc, mul_comm (ofNat K 2) u, ← mul_assoc, mul_div_cancel (ne_of_gt h2_pos)]
      have h64L2 : ofNat K 64 * (L * L) = (ofNat K 8 * L) * (ofNat K 8 * L) := by
        have h64 : ofNat K 64 = ofNat K 8 * ofNat K 8 := by rw [← ofNat_mul]
        rw [h64]; ac_rfl
      rw [mul_sub, h64L2, h8L]
      have hexp : (ofNat K 8 + ofNat K 4 * u - u * u) * (ofNat K 8 + ofNat K 4 * u - u * u) =
          ofNat K 64 * (1 + u) - (u * u * u) * (ofNat K 8 - u) := by
        have h64 : ofNat K 8 * ofNat K 8 = ofNat K 64 := (ofNat_mul 8 8).symm
        have h32 : ofNat K 8 * ofNat K 4 = ofNat K 32 := (ofNat_mul 8 4).symm
        have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := (ofNat_mul 4 4).symm
        have h32_add : ofNat K 32 + ofNat K 32 = ofNat K 64 := (ofNat_add 32 32).symm
        have h8_add : ofNat K 8 + ofNat K 8 = ofNat K 16 := (ofNat_add 8 8).symm
        have h4_add : ofNat K 4 + ofNat K 4 = ofNat K 8 := (ofNat_add 4 4).symm
        let A := ofNat K 8 + ofNat K 4 * u
        let B := u * u
        have hAB : (A - B) * (A - B) = A * A - (A * B + A * B) + B * B := by
          rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
              sub_eq_add_neg (A * A), neg_add, neg_add, neg_neg, mul_comm B A]; ac_rfl
        have hA2 : A * A = ofNat K 64 + ofNat K 64 * u + ofNat K 16 * (u * u) := by
          dsimp only [A]
          rw [left_distrib, right_distrib, right_distrib, h64]
          have t1 : ofNat K 8 * (ofNat K 4 * u) = ofNat K 32 * u := by rw [← mul_assoc, h32]
          have t2 : ofNat K 4 * u * ofNat K 8 = ofNat K 32 * u := by rw [mul_comm (ofNat K 4 * u), ← mul_assoc, h32]
          have t3 : ofNat K 4 * u * (ofNat K 4 * u) = ofNat K 16 * (u * u) := by
            calc ofNat K 4 * u * (ofNat K 4 * u) = (ofNat K 4 * ofNat K 4) * (u * u) := by ac_rfl
              _ = ofNat K 16 * (u * u) := by rw [h16]
          rw [t1, t2, t3, add_assoc (ofNat K 64), ← add_assoc (ofNat K 32 * u), ← right_distrib, h32_add, ← add_assoc]
        have h2AB : A * B + A * B = ofNat K 16 * (u * u) + ofNat K 8 * (u * u * u) := by
          dsimp only [A, B]
          rw [right_distrib]
          have t1 : ofNat K 4 * u * (u * u) = ofNat K 4 * (u * u * u) := by ac_rfl
          rw [t1]
          calc ofNat K 8 * (u * u) + ofNat K 4 * (u * u * u) + (ofNat K 8 * (u * u) + ofNat K 4 * (u * u * u))
              = (ofNat K 8 + ofNat K 8) * (u * u) + (ofNat K 4 + ofNat K 4) * (u * u * u) := by
                  rw [right_distrib, right_distrib]; ac_rfl
            _ = ofNat K 16 * (u * u) + ofNat K 8 * (u * u * u) := by rw [h8_add, h4_add]
        have hLHS : (A - B) * (A - B) = ofNat K 64 + ofNat K 64 * u - ofNat K 8 * (u * u * u) + (u * u) * (u * u) := by
          rw [hAB, hA2, h2AB]
          dsimp only [B]
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
          calc ofNat K 64 + ofNat K 64 * u + ofNat K 16 * (u * u) +
                (-(ofNat K 16 * (u * u)) + -(ofNat K 8 * (u * u * u))) + u * u * (u * u)
              = (ofNat K 64 + ofNat K 64 * u + -(ofNat K 8 * (u * u * u)) + u * u * (u * u)) +
                (ofNat K 16 * (u * u) + -(ofNat K 16 * (u * u))) := by ac_rfl
            _ = ofNat K 64 + ofNat K 64 * u + -(ofNat K 8 * (u * u * u)) + u * u * (u * u) := by
                rw [add_neg_cancel', add_zero]
        rw [hLHS, left_distrib, mul_one, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            neg_add, neg_neg]
        have t4 : u * u * u * ofNat K 8 = ofNat K 8 * (u * u * u) := mul_comm ..
        have t5 : u * u * u * u = u * u * (u * u) := by ac_rfl
        rw [t4, t5]; ac_rfl
      rw [hexp, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    have hdiff_nn : (0 : K) ≤ (1 + u) - L * L := by
      have hprod_nn : (0 : K) ≤ (u * u * u) * (ofNat K 8 - u) :=
        mul_nonneg (mul_nonneg (sq_nonneg u) hu) (sub_nonneg.mpr hu_le8)
      rw [← hdiff_id] at hprod_nn
      have h := mul_le_mul_of_nonneg_left hprod_nn (le_of_lt (inv_pos h64_pos))
      rwa [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h64_pos), one_mul'] at h
    have hL2_le : L * L ≤ 1 + u := sub_nonneg.mp hdiff_nn
    have hsqrt := sqrt_le_sqrt (sq_nonneg L) hL2_le
    rwa [sqrt_mul_self hL0] at hsqrt

end OrderedFieldWithSqrt

/-! ### Complex Numbers `Cx K` over `OrderedField K` / `OrderedFieldWithSqrt K` -/

structure Cx (K : Type) where
  re : K
  im : K

namespace Cx

theorem ext {K : Type} {z w : Cx K} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

section FieldOps

variable {K : Type} [OrderedField K]

def zero : Cx K := ⟨0, 0⟩
def one : Cx K := ⟨1, 0⟩
def ofReal (x : K) : Cx K := ⟨x, 0⟩
def add (z w : Cx K) : Cx K := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : Cx K) : Cx K := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : Cx K) : Cx K := ⟨-z.re, -z.im⟩
def mul (z w : Cx K) : Cx K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : Cx K) : Cx K := ⟨z.re, -z.im⟩
def normSq (z : Cx K) : K := z.re * z.re + z.im * z.im
def smul (c : K) (z : Cx K) : Cx K := ⟨c * z.re, c * z.im⟩
def inv (z : Cx K) : Cx K := ⟨z.re / normSq z, (-z.im) / normSq z⟩
def div (z w : Cx K) : Cx K := mul z (inv w)

instance : Zero (Cx K) := ⟨zero⟩
instance : One (Cx K) := ⟨one⟩
instance : Add (Cx K) := ⟨add⟩
instance : Sub (Cx K) := ⟨sub⟩
instance : Neg (Cx K) := ⟨neg⟩
instance : Mul (Cx K) := ⟨mul⟩
instance : Div (Cx K) := ⟨div⟩

theorem normSq_nonneg (z : Cx K) : (0 : K) ≤ normSq z := by
  unfold normSq
  have := add_le_add (sq_nonneg z.re) (sq_nonneg z.im)
  rwa [add_zero] at this

theorem normSq_eq_zero_iff {z : Cx K} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have hr0 : z.re * z.re = 0 := by
      have h1 : z.re * z.re ≤ 0 := by
        have := add_le_add_left (z.re * z.re) (sq_nonneg z.im)
        rwa [add_zero, h] at this
      exact le_antisymm h1 (sq_nonneg z.re)
    have hi0 : z.im * z.im = 0 := by
      rw [hr0, zero_add'] at h; exact h
    have hr : z.re = 0 := (mul_eq_zero_iff.mp hr0).elim id id
    have hi : z.im = 0 := (mul_eq_zero_iff.mp hi0).elim id id
    exact ext hr hi
  · intro h; subst h; unfold normSq; change (0 : K) * 0 + 0 * 0 = 0
    rw [zero_mul, add_zero]

theorem normSq_pos {z : Cx K} (hz : z ≠ 0) : (0 : K) < normSq z := by
  rw [lt_iff_le_not_le]
  exact ⟨normSq_nonneg z, fun hle => hz (normSq_eq_zero_iff.mp (le_antisymm hle (normSq_nonneg z)))⟩

theorem normSq_conj (z : Cx K) : normSq (conj z) = normSq z := by
  unfold normSq conj; simp only [neg_mul_neg]

theorem normSq_neg (z : Cx K) : normSq (-z) = normSq z := by
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [neg_mul_neg, neg_mul_neg]

theorem normSq_ofReal (x : K) : normSq (ofReal x) = x * x := by
  unfold normSq ofReal; simp [zero_mul, add_zero]

theorem normSq_one : normSq (1 : Cx K) = 1 := by
  change (1 : K) * 1 + 0 * 0 = 1; rw [one_mul', zero_mul, add_zero]

theorem normSq_mul (z w : Cx K) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
      (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
    (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  rw [sub_mul, mul_sub, mul_sub, left_distrib, right_distrib, right_distrib,
      left_distrib, right_distrib, right_distrib]
  have t1 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by ac_rfl
  have t2 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by ac_rfl
  have t3 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by ac_rfl
  have t4 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by ac_rfl
  have c1 : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by ac_rfl
  have c2 : z.im * w.im * (z.re * w.re) = z.re * w.im * (z.im * w.re) := by ac_rfl
  have c3 : z.im * w.re * (z.re * w.im) = z.re * w.im * (z.im * w.re) := by ac_rfl
  rw [t1, t2, t3, t4, c1, c2, c3, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  let X := z.re * w.im * (z.im * w.re)
  change z.re * z.re * (w.re * w.re) + -X + (-X + z.im * z.im * (w.im * w.im)) +
      (z.re * z.re * (w.im * w.im) + X + (X + z.im * z.im * (w.re * w.re))) = _
  calc z.re * z.re * (w.re * w.re) + -X + (-X + z.im * z.im * (w.im * w.im)) +
        (z.re * z.re * (w.im * w.im) + X + (X + z.im * z.im * (w.re * w.re)))
      = (z.re * z.re * (w.re * w.re) + z.im * z.im * (w.re * w.re) +
          (z.re * z.re * (w.im * w.im) + z.im * z.im * (w.im * w.im))) +
        ((X + -X) + (X + -X)) := by ac_rfl
    _ = z.re * z.re * (w.re * w.re) + z.im * z.im * (w.re * w.re) +
          (z.re * z.re * (w.im * w.im) + z.im * z.im * (w.im * w.im)) := by
        rw [add_neg_cancel', add_zero, add_zero]

theorem mul_inv_cancelC {z : Cx K} (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : normSq z ≠ 0 := ne_of_gt (normSq_pos hz)
  apply ext
  · change z.re * (z.re / normSq z) - z.im * ((-z.im) / normSq z) = 1
    rw [mul_div_assoc, mul_div_assoc, ← sub_div, mul_neg, sub_eq_add_neg, neg_neg]
    exact div_self hns
  · change z.re * ((-z.im) / normSq z) + z.im * (z.re / normSq z) = 0
    rw [mul_div_assoc, mul_div_assoc, ← add_div, mul_neg, mul_comm z.im z.re, neg_add_cancel, zero_div]

theorem normSq_inv {z : Cx K} (hz : z ≠ 0) : normSq (inv z) = 1 / normSq z := by
  have hns : normSq z ≠ 0 := ne_of_gt (normSq_pos hz)
  have h := congrArg normSq (mul_inv_cancelC hz)
  rw [normSq_mul, normSq_one] at h
  calc normSq (inv z) = (normSq z * normSq (inv z)) / normSq z := by
        rw [mul_comm, mul_div_cancel hns]
    _ = 1 / normSq z := by rw [h]

theorem normSq_div (z : Cx K) {w : Cx K} (hw : w ≠ 0) : normSq (z / w) = normSq z / normSq w := by
  change normSq (z * inv w) = _
  rw [normSq_mul, normSq_inv hw, mul_div_assoc, mul_one]

theorem add_commC (z w : Cx K) : z + w = w + z :=
  ext (add_comm z.re w.re) (add_comm z.im w.im)

theorem add_assocC (a b c : Cx K) : (a + b) + c = a + (b + c) :=
  ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)

theorem zero_addC (z : Cx K) : 0 + z = z :=
  ext (zero_add' z.re) (zero_add' z.im)

theorem add_zeroC (z : Cx K) : z + 0 = z :=
  ext (add_zero z.re) (add_zero z.im)

theorem mul_commC (z w : Cx K) : z * w = w * z :=
  ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; rw [mul_comm z.re, mul_comm z.im])
      (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; rw [mul_comm z.re, mul_comm z.im, add_comm])

theorem mul_assocC (a b c : Cx K) : (a * b) * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [sub_mul, right_distrib, mul_sub, left_distrib, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc]; ac_rfl
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [sub_mul, right_distrib, left_distrib, mul_sub, sub_eq_add_neg, sub_eq_add_neg,
        mul_assoc, mul_assoc, mul_assoc, mul_assoc]; ac_rfl

theorem one_mulC (z : Cx K) : 1 * z = z :=
  ext (by change 1 * z.re - 0 * z.im = z.re; rw [one_mul', zero_mul, sub_zero])
      (by change 1 * z.im + 0 * z.re = z.im; rw [one_mul', zero_mul, add_zero])

theorem mul_oneC (z : Cx K) : z * 1 = z := by rw [mul_commC, one_mulC]

theorem left_distribC (a b c : Cx K) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [left_distrib, left_distrib, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [left_distrib, left_distrib]; ac_rfl

theorem right_distribC (a b c : Cx K) : (a + b) * c = a * c + b * c := by
  rw [mul_commC, left_distribC, mul_commC c a, mul_commC c b]

theorem sub_eq_add_negC (z w : Cx K) : z - w = z + (-w) :=
  ext (sub_eq_add_neg z.re w.re) (sub_eq_add_neg z.im w.im)

theorem mul_subC (a b c : Cx K) : a * (b - c) = a * b - a * c := by
  apply ext
  · change a.re * (b.re - c.re) - a.im * (b.im - c.im) =
      (a.re * b.re - a.im * b.im) - (a.re * c.re - a.im * c.im)
    rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]; ac_rfl
  · change a.re * (b.im - c.im) + a.im * (b.re - c.re) =
      (a.re * b.im + a.im * b.re) - (a.re * c.im + a.im * c.re)
    rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl

theorem sub_mulC (a b c : Cx K) : (a - b) * c = a * c - b * c := by
  rw [mul_commC, mul_subC, mul_commC c a, mul_commC c b]

theorem div_mul_cancelC {z w : Cx K} (hw : w ≠ 0) : (z / w) * w = z := by
  change (z * inv w) * w = z
  rw [mul_assocC, mul_commC (inv w) w, mul_inv_cancelC hw, mul_oneC]

theorem re_sq_le_normSq (z : Cx K) : z.re * z.re ≤ normSq z := by
  unfold normSq
  have := add_le_add_left (z.re * z.re) (sq_nonneg z.im)
  rwa [add_zero] at this

theorem im_sq_le_normSq (z : Cx K) : z.im * z.im ≤ normSq z := by
  unfold normSq
  have := add_le_add_right (z.im * z.im) (sq_nonneg z.re)
  rwa [zero_add'] at this

/-- Finite complex sum over `Fin n`. -/
def fsumC : (n : Nat) → (Fin n → Cx K) → Cx K
  | 0, _ => 0
  | n + 1, f => fsumC n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsumC_re (n : Nat) (f : Fin n → Cx K) : (fsumC n f).re = fsum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fsumC, fsum]; exact congrArg (· + (f (Fin.last k)).re) (ih _)

theorem fsumC_im (n : Nat) (f : Fin n → Cx K) : (fsumC n f).im = fsum n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fsumC, fsum]; exact congrArg (· + (f (Fin.last k)).im) (ih _)

theorem fsumC_congr {n : Nat} {f g : Fin n → Cx K} (h : ∀ i, f i = g i) : fsumC n f = fsumC n g :=
  ext (by rw [fsumC_re, fsumC_re]; exact fsum_congr (fun i => congrArg Cx.re (h i)))
      (by rw [fsumC_im, fsumC_im]; exact fsum_congr (fun i => congrArg Cx.im (h i)))

theorem fsumC_add (n : Nat) (f g : Fin n → Cx K) :
    fsumC n (fun i => f i + g i) = fsumC n f + fsumC n g :=
  ext (by rw [fsumC_re]; exact fsum_add n (fun i => (f i).re) (fun i => (g i).re) ▸ by rw [← fsumC_re, ← fsumC_re]; rfl)
      (by rw [fsumC_im]; exact fsum_add n (fun i => (f i).im) (fun i => (g i).im) ▸ by rw [← fsumC_im, ← fsumC_im]; rfl)

theorem fsumC_sub (n : Nat) (f g : Fin n → Cx K) :
    fsumC n (fun i => f i - g i) = fsumC n f - fsumC n g :=
  ext (by rw [fsumC_re]; exact fsum_sub n (fun i => (f i).re) (fun i => (g i).re) ▸ by rw [← fsumC_re, ← fsumC_re]; rfl)
      (by rw [fsumC_im]; exact fsum_sub n (fun i => (f i).im) (fun i => (g i).im) ▸ by rw [← fsumC_im, ← fsumC_im]; rfl)

theorem fsumC_mul_left (n : Nat) (c : Cx K) (f : Fin n → Cx K) :
    fsumC n (fun i => c * f i) = c * fsumC n f := by
  induction n with
  | zero =>
      apply ext
      · change (0 : K) = c.re * 0 - c.im * 0; rw [mul_zero, mul_zero, sub_self]
      · change (0 : K) = c.re * 0 + c.im * 0; rw [mul_zero, mul_zero, add_zero]
  | succ k ih =>
      simp only [fsumC]
      rw [ih (fun i => f i.castSucc), left_distribC]

theorem fsumC_const (n : Nat) (c : Cx K) : fsumC n (fun _ => c) = smul (ofNat K n) c :=
  ext (by rw [fsumC_re, fsum_const]; rfl) (by rw [fsumC_im, fsum_const]; rfl)

theorem fsumC_conj (n : Nat) (f : Fin n → Cx K) :
    fsumC n (fun i => conj (f i)) = conj (fsumC n f) := by
  apply ext
  · rw [fsumC_re]; exact (fsumC_re n f).symm
  · rw [fsumC_im]
    change fsum n (fun i => -(f i).im) = -(fsumC n f).im
    rw [fsumC_im]
    have hneg : ∀ (m : Nat) (g : Fin m → K), fsum m (fun i => -g i) = -fsum m g := by
      intro m g; induction m with
      | zero => exact neg_zero.symm
      | succ k ih => simp only [fsum, ih, neg_add]
    exact hneg n (fun i => (f i).im)

end FieldOps

section NormOps

variable {K : Type} [OrderedFieldWithSqrt K]
open OrderedFieldWithSqrt

/-- Complex modulus `|z| = sqrt(re² + im²)`. -/
def absC (z : Cx K) : K := sqrt (normSq z)

theorem absC_nonneg (z : Cx K) : (0 : K) ≤ absC z := sqrt_nonneg _ (normSq_nonneg z)
theorem absC_sq (z : Cx K) : absC z * absC z = normSq z := sqrt_sq _ (normSq_nonneg z)
theorem absC_zero : absC (0 : Cx K) = 0 := by unfold absC normSq; change sqrt (0 * 0 + 0 * 0) = 0; rw [zero_mul, add_zero, sqrt_zero]
theorem absC_one : absC (1 : Cx K) = 1 := by unfold absC; rw [normSq_one, sqrt_one]
theorem absC_conj (z : Cx K) : absC (conj z) = absC z := by unfold absC; rw [normSq_conj]
theorem absC_neg (z : Cx K) : absC (-z) = absC z := by unfold absC; rw [normSq_neg]

theorem absC_ofReal_nonneg {x : K} (hx : (0 : K) ≤ x) : absC (ofReal x) = x := by
  unfold absC; rw [normSq_ofReal, sqrt_mul_self hx]

theorem absC_smul {c : K} (hc : (0 : K) ≤ c) (z : Cx K) : absC (smul c z) = c * absC z := by
  unfold absC smul
  have heq : normSq ⟨c * z.re, c * z.im⟩ = (c * c) * normSq z := by
    unfold normSq; dsimp only; rw [left_distrib]; congr 1 <;> ac_rfl
  rw [heq, sqrt_mul (sq_nonneg c) (normSq_nonneg z), sqrt_mul_self hc]

theorem absC_mul (z w : Cx K) : absC (z * w) = absC z * absC w := by
  unfold absC; rw [normSq_mul, sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]

theorem absC_div (z : Cx K) {w : Cx K} (hw : w ≠ 0) : absC (z / w) = absC z / absC w := by
  unfold absC; rw [normSq_div z hw, sqrt_div (normSq_nonneg z) (normSq_pos hw)]

theorem absC_pos {z : Cx K} (hz : z ≠ 0) : (0 : K) < absC z := sqrt_pos (normSq_pos hz)

theorem absC_eq_zero_iff {z : Cx K} : absC z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq := absC_sq z
    rw [h, zero_mul] at hsq
    exact normSq_eq_zero_iff.mp hsq.symm
  · intro h; subst h; exact absC_zero

theorem re_le_absC (z : Cx K) : z.re ≤ absC z := by
  rcases le_total z.re 0 with h | h
  · exact le_trans h (absC_nonneg z)
  · have := sqrt_le_sqrt (sq_nonneg z.re) (re_sq_le_normSq z)
    rwa [sqrt_mul_self h] at this

theorem neg_re_le_absC (z : Cx K) : -z.re ≤ absC z := by
  have := re_le_absC (-z); rwa [absC_neg] at this

theorem im_le_absC (z : Cx K) : z.im ≤ absC z := by
  rcases le_total z.im 0 with h | h
  · exact le_trans h (absC_nonneg z)
  · have := sqrt_le_sqrt (sq_nonneg z.im) (im_sq_le_normSq z)
    rwa [sqrt_mul_self h] at this

theorem neg_im_le_absC (z : Cx K) : -z.im ≤ absC z := by
  have := im_le_absC (-z); rwa [absC_neg] at this

/-- **Complex Triangle Inequality**: `|z + w| ≤ |z| + |w|`. -/
theorem absC_tri (z w : Cx K) : absC (z + w) ≤ absC z + absC w := by
  have hrhs_nn : (0 : K) ≤ absC z + absC w := by
    have := add_le_add (absC_nonneg z) (absC_nonneg w); rwa [add_zero] at this
  have hre : z.re * w.re + z.im * w.im ≤ absC z * absC w := by
    have h1 := re_le_absC (z * conj w)
    have heq : (z * conj w).re = z.re * w.re + z.im * w.im := by
      change z.re * w.re - z.im * (-w.im) = _
      rw [mul_neg, sub_eq_add_neg, neg_neg]
    rwa [heq, absC_mul, absC_conj] at h1
  have hsq : normSq (z + w) ≤ (absC z + absC w) * (absC z + absC w) := by
    have hL : normSq (z + w) = normSq z + normSq w + (z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im) := by
      change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) = _
      unfold normSq
      rw [left_distrib, right_distrib, right_distrib, left_distrib, right_distrib, right_distrib]
      have c1 : w.re * z.re = z.re * w.re := mul_comm ..
      have c2 : w.im * z.im = z.im * w.im := mul_comm ..
      rw [c1, c2]; ac_rfl
    have hR : (absC z + absC w) * (absC z + absC w) =
        normSq z + normSq w + absC z * absC w + absC z * absC w := by
      rw [left_distrib, right_distrib, right_distrib, absC_sq, absC_sq, mul_comm (absC w) (absC z)]; ac_rfl
    rw [hL, hR]
    exact add_le_add (add_le_add_left (normSq z + normSq w) hre) hre
  have hsqrt := sqrt_le_sqrt (normSq_nonneg (z + w)) hsq
  rwa [sqrt_mul_self hrhs_nn] at hsqrt

theorem absC_sub_tri (z w : Cx K) : absC (z - w) ≤ absC z + absC w := by
  rw [sub_eq_add_negC]
  have := absC_tri z (-w)
  rwa [absC_neg] at this

theorem absC_sub_ge (z w : Cx K) : absC z - absC w ≤ absC (z - w) := by
  have heq : z = (z - w) + w := ext (sub_add_cancel z.re w.re).symm (sub_add_cancel z.im w.im).symm
  have h := absC_tri (z - w) w
  rw [← heq] at h
  have h1 := add_le_add_right (-absC w) h
  rwa [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at h1

theorem absC_fsumC_le (n : Nat) (f : Fin n → Cx K) :
    absC (fsumC n f) ≤ fsum n (fun i => absC (f i)) := by
  induction n with
  | zero => simp only [fsumC, fsum, absC_zero]; exact le_refl 0
  | succ k ih =>
      simp only [fsumC, fsum]
      exact le_trans (absC_tri _ _) (add_le_add_right _ (ih (fun i => f i.castSucc)))

end NormOps

end Cx

/-! ### $\ell^p$-Variance Monotonicity (`σ₁ ≤ σ₂ ≤ σ_∞`) for Theorem 1 Corollary -/

section LpMonotonicity

variable {K : Type} [OrderedFieldWithSqrt K]
open OrderedFieldWithSqrt Cx

/-- For any `n ≥ 1` points `z_1, ..., z_n ∈ Cx K` and center `w ∈ Cx K`:
    `((1/n) ∑ |z_j - w|)² ≤ (1/n) ∑ |z_j - w|²` (`σ₁(z, w) ≤ σ₂(z, w)`). -/
theorem mean_dev_sq_le_quad_var {n : Nat} (hn : 0 < n) (z : Fin n → Cx K) (w : Cx K) :
    (fsum n (fun j => absC (z j - w)) / ofNat K n) *
    (fsum n (fun j => absC (z j - w)) / ofNat K n) ≤
      fsum n (fun j => normSq (z j - w)) / ofNat K n := by
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have hn_ne : ofNat K n ≠ 0 := ne_of_gt hn_pos
  have hcs := fsum_cauchy_schwarz (n := n) (fun _ => (1 : K)) (fun j => absC (z j - w))
  have h1 : fsum n (fun j => (1 : K) * absC (z j - w)) = fsum n (fun j => absC (z j - w)) :=
    fsum_congr (fun j => one_mul' _)
  have h2 : fsum n (fun _ => (1 : K) * 1) = ofNat K n := by
    rw [fsum_congr (fun _ => one_mul' (1 : K)), fsum_const, mul_one]
  have h3 : fsum n (fun j => absC (z j - w) * absC (z j - w)) = fsum n (fun j => normSq (z j - w)) :=
    fsum_congr (fun j => absC_sq _)
  rw [h1, h2, h3] at hcs
  rw [div_mul_div _ _ _ _ hn_ne hn_ne, div_le_iff (mul_pos hn_pos hn_pos),
      div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel hn_ne]
  rwa [mul_comm (fsum n (fun j => normSq (z j - w)))]

/-- `σ₁(z, w) ≤ σ₂(z, w)` (monotonicity of $p$-variance from $p=1$ to $p=2$). -/
theorem mean_dev_le_quad_var {n : Nat} (hn : 0 < n) (z : Fin n → Cx K) (w : Cx K) :
    fsum n (fun j => absC (z j - w)) / ofNat K n ≤
      sqrt (fsum n (fun j => normSq (z j - w)) / ofNat K n) := by
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have hnn : (0 : K) ≤ fsum n (fun j => absC (z j - w)) / ofNat K n :=
    div_nonneg (fsum_nonneg (fun j => absC_nonneg _)) hn_pos
  have hsqrt := sqrt_le_sqrt (sq_nonneg _) (mean_dev_sq_le_quad_var hn z w)
  rwa [sqrt_mul_self hnn] at hsqrt

/-- `σ₁(z, w) ≤ σ_∞(z, w)`: if `|z_j - w| ≤ M` for all `j`, then `(1/n) ∑ |z_j - w| ≤ M`. -/
theorem mean_dev_le_max_dev {n : Nat} (hn : 0 < n) (z : Fin n → Cx K) (w : Cx K) (M : K)
    (hM : ∀ j, absC (z j - w) ≤ M) :
    fsum n (fun j => absC (z j - w)) / ofNat K n ≤ M := by
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  rw [div_le_iff hn_pos, mul_comm, ← fsum_const]
  exact fsum_le_fsum hM

end LpMonotonicity

end BorceaP1

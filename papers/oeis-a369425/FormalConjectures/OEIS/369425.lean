/-
Copyright 2026 The Formal Conjectures Authors.


Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at


    https://www.apache.org/licenses/LICENSE-2.0


Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


module


public import FormalConjecturesUtil


/-!
# OEIS A369425: Mikhail Kurkov's Cross-Polytope Convolution Conjecture and General Threshold Identity


In January 2024, Joerg Arndt introduced **OEIS A369425** as the expansion of
$$A(x) = \sum_{m=1}^{\infty} x^{m(m+1)/2} \left(\frac{1+x}{1-x}\right)^m \in \mathbb{Z}[[x]].$$
On June 13, 2026, Mikhail Kurkov posed the following conjecture on OEIS A369425:
> $a(n) = b(n) - b(n-2)$ where $b(n) = \sum_{k=1}^{n} \mathrm{A142978}(n-k+1, \mathrm{A003056}(k))$,
> with $\mathrm{A142978}(r, m) = \sum_{i=0}^{r-1} \binom{r-1}{i}\binom{m+i}{r}$ the $m$-dimensional
> cross-polytope figurate numbers and $\mathrm{A003056}(k)$ the inverse triangular function
> ($\mathrm{A003056}(k) = m \iff m(m+1)/2 \le k < (m+1)(m+2)/2$).


In this file we prove Kurkov's conjecture as a special case of a general threshold theorem:
for **any** strictly increasing sequence $t : \mathbb{N} \to \mathbb{N}$ with $t(0) = 0$ and
its generalized inverse $u_t(k) := \max\{m \in \mathbb{N} : t(m) \le k\}$, define
$$A_t(x) := \sum_{m=1}^{\infty} x^{t(m)} \left(\frac{1+x}{1-x}\right)^m, \qquad
  B_t(x) := \sum_{n=1}^{\infty} \left(\sum_{k=1}^{n} \mathrm{A142978}(n - k + 1, u_t(k))\right) x^n.$$
We prove in `ℤ⟦X⟧`:
1. `two_mul_A142978_eq_coeff`: $2\,\mathrm{A142978}(r, m) = [x^r]\left(\frac{1+x}{1-x}\right)^m$
   for all $r \ge 1, m \ge 0$.
2. `one_sub_X_sq_mul_BSeries_eq_aSeries`: $(1 - X^2)\, B_t(X) = A_t(X)$ for every strictly
   increasing $t$ with $t(0) = 0$.
3. `conjecture_kurkov_a369425`: specializing to $t(m) = m(m+1)/2$ resolves Mikhail Kurkov's
   June 13, 2026 conjecture on OEIS A369425 ($a(n) = b(n) - b(n-2)$ for all $n \ge 1$, with
   $b(0) = 0$).


*References:*
- [A369425](https://oeis.org/A369425), Joerg Arndt (Jan 23, 2024) and Mikhail Kurkov (Jun 13, 2026).
- [A142978](https://oeis.org/A142978), Peter Bala (Jul 15, 2008).
- [A003056](https://oeis.org/A003056), N. J. A. Sloane.
-/


@[expose] public section


namespace OeisA369425


open Finset PowerSeries


/-- The geometric series $\sum_{n \ge 0} x^n = (1 - x)^{-1} \in \mathbb{Z}[[x]]$. -/
noncomputable def geomOne : ℤ⟦X⟧ :=
  PowerSeries.mk fun _ => 1


/-- The Cayley-transform series $\frac{1+x}{1-x} = (1 + x)(1 - x)^{-1} \in \mathbb{Z}[[x]]$. -/
noncomputable def cayleySeries : ℤ⟦X⟧ :=
  (1 + X) * geomOne


/-- OEIS A142978: cross-polytope figurate numbers
$T(n, k) = \sum_{i=0}^{n-1} \binom{n-1}{i}\binom{k+i}{n}$ for $n \ge 1$ (and $0$ for $n = 0$). -/
def A142978 (n k : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ i ∈ range n, Nat.choose (n - 1) i * Nat.choose (k + i) n


/-- The generalized inverse $u_t(k) = \max\{m \le k : t(m) \le k\}$ of a strictly increasing
threshold sequence $t : \mathbb{N} \to \mathbb{N}$ with $t(0) = 0$. -/
def invThreshold (t : ℕ → ℕ) (k : ℕ) : ℕ :=
  (range (k + 1)).sup fun m => if t m ≤ k then m else 0


/-- The triangular threshold $t_{\triangle}(m) = m(m+1)/2$. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2


/-- OEIS A003056: the inverse triangular sequence $u_{\triangle}(k) = m$ iff
$m(m+1)/2 \le k < (m+1)(m+2)/2$. -/
def A003056 (k : ℕ) : ℕ := invThreshold tri k


/-- The general threshold generating function
$A_t(x) = \sum_{m=1}^{\infty} x^{t(m)} \left(\frac{1+x}{1-x}\right)^m \in \mathbb{Z}[[x]]$. -/
noncomputable def aSeries (t : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Icc 1 n, coeff n (X ^ (t m) * cayleySeries ^ m)


/-- The sequence $a_t(n) = [x^n] A_t(x)$. At $t = \mathrm{tri}$, this is OEIS A369425. -/
noncomputable def aSeq (t : ℕ → ℕ) (n : ℕ) : ℤ :=
  coeff n (aSeries t)


/-- The convolution sequence $b_t(n) = \sum_{k=1}^{n} \mathrm{A142978}(n - k + 1, u_t(k))$
(with $b_t(0) = 0$). -/
def bSeq (t : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, (A142978 (n - k + 1) (invThreshold t k) : ℤ)


/-- The generating function $B_t(x) = \sum_{n=0}^{\infty} b_t(n) x^n \in \mathbb{Z}[[x]]$. -/
noncomputable def BSeries (t : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk (bSeq t)


/-- OEIS A369425: $a(n) = [x^n] \sum_{m \ge 1} x^{m(m+1)/2} ((1+x)/(1-x))^m$. -/
noncomputable def a369425 (n : ℕ) : ℤ := aSeq tri n


/-- Kurkov's auxiliary sequence $b(n) = \sum_{k=1}^{n} \mathrm{A142978}(n - k + 1, \mathrm{A003056}(k))$. -/
def b369425 (n : ℕ) : ℤ := bSeq tri n


/-! ### Part 1: Algebraic Properties of `cayleySeries` and `A142978` -/


section Helpers
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false


private lemma one_sub_X_mul_geomOne : (1 - X : ℤ⟦X⟧) * geomOne = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | n
  · simp [geomOne]
  · simp [geomOne, coeff_succ_X_mul]


private lemma one_sub_X_mul_cayley : (1 - X : ℤ⟦X⟧) * cayleySeries = 1 + X := by
  unfold cayleySeries
  calc
    (1 - X) * ((1 + X) * geomOne) = (1 + X) * ((1 - X) * geomOne) := by ring
    _ = 1 + X := by rw [one_sub_X_mul_geomOne, mul_one]


private lemma coeff_zero_cayleyPow (m : ℕ) : coeff 0 (cayleySeries ^ m) = 1 := by
  have h1 : coeff 0 cayleySeries = 1 := by
    simp [cayleySeries, geomOne, add_mul]
  rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, h1, one_pow]


private lemma coeff_one_cayleyPow (m : ℕ) : coeff 1 (cayleySeries ^ m) = 2 * (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (1 - X : ℤ⟦X⟧) * cayleySeries ^ (m + 1) = (1 + X) * cayleySeries ^ m := by
      calc
        (1 - X) * cayleySeries ^ (m + 1)
            = ((1 - X) * cayleySeries) * cayleySeries ^ m := by rw [pow_succ']; ring
        _ = (1 + X) * cayleySeries ^ m := by rw [one_sub_X_mul_cayley]
    have h1 := congrArg (coeff 1) hmul
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, add_mul, one_mul, map_add,
      coeff_succ_X_mul, coeff_zero_cayleyPow, coeff_zero_cayleyPow, ih] at h1
    push_cast
    linarith


private lemma A142978_zero_right (r : ℕ) : A142978 r 0 = 0 := by
  unfold A142978
  split_ifs with hr
  · rfl
  · apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [zero_add, Nat.choose_eq_zero_of_lt hi, mul_zero]


private lemma A142978_one_left (m : ℕ) : A142978 1 m = m := by
  unfold A142978; simp


private lemma A142978_delannoy (r m : ℕ) (hr : 1 ≤ r) :
    A142978 (r + 1) (m + 1) = A142978 (r + 1) m + A142978 r m + A142978 r (m + 1) := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r + 1 ≠ 0 := by omega
  simp only [A142978, hr0, hr1, ↓reduceIte, Nat.add_sub_cancel]
  -- Split ∑_{i=0}^r C(r, i) C(m+1+i, r+1) using C(m+1+i, r+1) = C(m+i, r) + C(m+i, r+1)
  have h1 :
      ∑ i ∈ range (r + 1), Nat.choose r i * Nat.choose (m + 1 + i) (r + 1) =
      (∑ i ∈ range (r + 1), Nat.choose r i * Nat.choose (m + i) (r + 1)) +
      (∑ i ∈ range (r + 1), Nat.choose r i * Nat.choose (m + i) r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have : m + 1 + i = (m + i) + 1 := by omega
    rw [this, Nat.choose_succ_succ, mul_add]
    ring
  rw [h1]
  -- Now split ∑_{i=0}^r C(r, i) C(m+i, r) using C(r, i) = C(r-1, i) + C(r-1, i-1)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have h2 :
      ∑ i ∈ range (r' + 2), Nat.choose (r' + 1) i * Nat.choose (m + i) (r' + 1) =
      (∑ i ∈ range (r' + 1), Nat.choose r' i * Nat.choose (m + i) (r' + 1)) +
      (∑ i ∈ range (r' + 1), Nat.choose r' i * Nat.choose (m + 1 + i) (r' + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, add_zero]
    have hsplit :
        ∑ i ∈ range (r' + 1), Nat.choose (r' + 1) (i + 1) * Nat.choose (m + (i + 1)) (r' + 1) =
        (∑ i ∈ range (r' + 1), Nat.choose r' i * Nat.choose (m + 1 + i) (r' + 1)) +
        (∑ i ∈ range (r' + 1), Nat.choose r' (i + 1) * Nat.choose (m + (i + 1)) (r' + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have : m + (i + 1) = m + 1 + i := by omega
      rw [Nat.choose_succ_succ, add_mul, this]
    rw [hsplit]
    have hdrop :
        ∑ i ∈ range (r' + 1), Nat.choose r' (i + 1) * Nat.choose (m + (i + 1)) (r' + 1) =
        ∑ i ∈ range r', Nat.choose r' (i + 1) * Nat.choose (m + (i + 1)) (r' + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r'), zero_mul, add_zero]
    rw [hdrop]
    have hcomb :
        (∑ i ∈ range r', Nat.choose r' (i + 1) * Nat.choose (m + (i + 1)) (r' + 1)) +
          Nat.choose m (r' + 1) =
        ∑ i ∈ range (r' + 1), Nat.choose r' i * Nat.choose (m + i) (r' + 1) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    linarith
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  linarith


/-- The generating series $F_m(x) = \sum_{r \ge 1} \mathrm{A142978}(r, m) x^r \in \mathbb{Z}[[x]]$. -/
private noncomputable def FSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun r => (A142978 r m : ℤ)


private lemma FSeries_zero : FSeries 0 = 0 := by
  ext r
  simp [FSeries, A142978_zero_right]


private lemma coeff_zero_FSeries (m : ℕ) : coeff 0 (FSeries m) = 0 := by
  simp [FSeries, A142978]


private lemma two_mul_A142978_eq_coeff (m : ℕ) :
    ∀ r : ℕ, 1 ≤ r → 2 * (A142978 r m : ℤ) = coeff r (cayleySeries ^ m) := by
  induction m with
  | zero =>
    intro r hr
    rw [A142978_zero_right, Nat.cast_zero, mul_zero, pow_zero, coeff_one, if_neg (by omega)]
  | succ m ihm =>
    intro r hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    induction r' with
    | zero =>
      rw [A142978_one_left, coeff_one_cayleyPow]
    | succ r' ihr =>
      have hmul : (1 - X : ℤ⟦X⟧) * cayleySeries ^ (m + 1) = (1 + X) * cayleySeries ^ m := by
        calc
          (1 - X) * cayleySeries ^ (m + 1)
              = ((1 - X) * cayleySeries) * cayleySeries ^ m := by rw [pow_succ']; ring
          _ = (1 + X) * cayleySeries ^ m := by rw [one_sub_X_mul_cayley]
      have hcoeff := congrArg (coeff (r' + 2)) hmul
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, add_mul, one_mul, map_add,
        coeff_succ_X_mul] at hcoeff
      have hdel : (A142978 (r' + 2) (m + 1) : ℤ) =
          (A142978 (r' + 2) m : ℤ) + (A142978 (r' + 1) m : ℤ) + (A142978 (r' + 1) (m + 1) : ℤ) := by
        exact_mod_cast A142978_delannoy (r' + 1) m (Nat.succ_pos r')
      have h1 := ihm (r' + 2) (by omega)
      have h2 := ihm (r' + 1) (by omega)
      have h3 := ihr (by omega)
      linarith


private lemma two_mul_FSeries (m : ℕ) :
    (2 : ℤ⟦X⟧) * FSeries m = cayleySeries ^ m - 1 := by
  ext r
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) := by simp
  rw [h2, coeff_C_mul, FSeries, coeff_mk, map_sub]
  rcases r with _ | r
  · simp [A142978, coeff_zero_cayleyPow]
  · rw [two_mul_A142978_eq_coeff m (r + 1) (Nat.succ_pos r), coeff_one, if_neg (Nat.succ_ne_zero r),
      sub_zero]


private lemma one_add_X_mul_FSeries_sub (m : ℕ) :
    (1 + X : ℤ⟦X⟧) * (FSeries (m + 1) - FSeries m) = X * cayleySeries ^ (m + 1) := by
  have hmul : (1 - X : ℤ⟦X⟧) * ((2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m))) =
      (1 - X) * ((2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1))) := by
    have hdiff : (2 : ℤ⟦X⟧) * (FSeries (m + 1) - FSeries m) =
        cayleySeries ^ (m + 1) - cayleySeries ^ m := by
      rw [mul_sub, two_mul_FSeries, two_mul_FSeries]; ring
    calc
      (1 - X) * ((2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m)))
          = (1 + X) * ((1 - X) * ((2 : ℤ⟦X⟧) * (FSeries (m + 1) - FSeries m))) := by ring
      _ = (1 + X) * ((1 - X) * (cayleySeries ^ (m + 1) - cayleySeries ^ m)) := by rw [hdiff]
      _ = (1 + X) * (((1 - X) * cayleySeries - (1 - X)) * cayleySeries ^ m) := by
            rw [pow_succ']; ring
      _ = (1 + X) * (((1 + X) - (1 - X)) * cayleySeries ^ m) := by rw [one_sub_X_mul_cayley]
      _ = (2 : ℤ⟦X⟧) * X * ((1 + X) * cayleySeries ^ m) := by ring
      _ = (2 : ℤ⟦X⟧) * X * ((1 - X) * cayleySeries * cayleySeries ^ m) := by
            rw [one_sub_X_mul_cayley]
      _ = (1 - X) * ((2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1))) := by rw [pow_succ']; ring
  have hcancel1 : (2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m)) =
      (2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1)) := by
    have := congrArg (fun S => geomOne * S) hmul
    have hg : geomOne * (1 - X : ℤ⟦X⟧) = 1 := by rw [mul_comm]; exact one_sub_X_mul_geomOne
    calc
      (2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m))
          = (geomOne * (1 - X)) * ((2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m))) := by
              rw [hg, one_mul]
      _ = geomOne * ((1 - X) * ((2 : ℤ⟦X⟧) * ((1 + X) * (FSeries (m + 1) - FSeries m)))) := by ring
      _ = geomOne * ((1 - X) * ((2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1)))) := this
      _ = (geomOne * (1 - X)) * ((2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1))) := by ring
      _ = (2 : ℤ⟦X⟧) * (X * cayleySeries ^ (m + 1)) := by rw [hg, one_mul]
  ext n
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) := by simp
  have hn := congrArg (coeff n) hcancel1
  rw [h2, coeff_C_mul, coeff_C_mul] at hn
  omega


/-! ### Part 2: Generalized Threshold Inverse and Telescoping Summation -/


private lemma strictMono_le {t : ℕ → ℕ} (hmono : StrictMono t) : ∀ m : ℕ, m ≤ t m := by
  intro m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : t m < t (m + 1) := hmono (Nat.lt_succ_self m)
    omega


private lemma invThreshold_eq_iff {t : ℕ → ℕ} (ht0 : t 0 = 0) (hmono : StrictMono t) (k m : ℕ) :
    invThreshold t k = m ↔ t m ≤ k ∧ k < t (m + 1) := by
  unfold invThreshold
  constructor
  · intro hsup
    have hle : ∀ j ∈ range (k + 1), (if t j ≤ k then j else 0) ≤ m := by
      intro j hj
      rw [← hsup]
      exact Finset.le_sup (f := fun j => if t j ≤ k then j else 0) hj
    have htm_le : t m ≤ k := by
      by_cases hm0 : m = 0
      · subst hm0; omega
      · -- Since sup = m > 0, there exists j ∈ range (k+1) with (if t j ≤ k then j else 0) = m
        have hex : ∃ j ∈ range (k + 1), (if t j ≤ k then j else 0) = m := by
          by_contra hall
          push Not at hall
          have hlt : (range (k + 1)).sup (fun j => if t j ≤ k then j else 0) < m := by
            rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hm0)]
            intro j hj
            exact lt_of_le_of_ne (hle j hj) (hall j hj)
          omega
        obtain ⟨j, _, hj⟩ := hex
        split_ifs at hj with htj
        · subst hj; exact htj
        · omega
    have hk_lt : k < t (m + 1) := by
      by_contra hge
      push Not at hge
      have hm1_le : m + 1 ≤ k := le_trans (strictMono_le hmono (m + 1)) hge
      have hmem : m + 1 ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle' := hle (m + 1) hmem
      simp only [hge, ↓reduceIte] at hle'
      omega
    exact ⟨htm_le, hk_lt⟩
  · rintro ⟨htm, hlt⟩
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro j _
      split_ifs with htj
      · by_contra hgt
        push Not at hgt
        have : t (m + 1) ≤ t j := hmono.monotone (by omega)
        omega
      · exact Nat.zero_le m
    · have hm_le : m ≤ k := le_trans (strictMono_le hmono m) htm
      have hmem : m ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
      have hge := Finset.le_sup (f := fun j => if t j ≤ k then j else 0) hmem
      simpa [htm] using hge


private lemma one_sub_X_mul_sum_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 - X : ℤ⟦X⟧) * ∑ k ∈ Ico a b, X ^ (k - 1) = X ^ (a - 1) - X ^ (b - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hIco : Ico a (a + (d + 1)) = insert (a + d) (Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + d ∉ Ico a (a + d) := by simp
    rw [hIco, Finset.sum_insert hnot, mul_add, ih (Nat.le_add_right a d)]
    have hpow : a + (d + 1) - 1 = (a + d - 1) + 1 := by omega
    rw [hpow, pow_succ]
    ring


private lemma sum_by_parts_FSeries {t : ℕ → ℕ} (_hmono : StrictMono t) (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Ico 1 M, (X ^ (t m - 1) - X ^ (t (m + 1) - 1)) * FSeries m =
      (∑ m ∈ Ico 1 M, X ^ (t m - 1) * (FSeries m - FSeries (m - 1))) -
        X ^ (t M - 1) * FSeries (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => simp [FSeries_zero]
  | succ k ih =>
    have hIco : Ico 1 (1 + (k + 1)) = insert (1 + k) (Ico 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : 1 + k ∉ Ico 1 (1 + k) := by simp
    rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (Nat.le_add_right 1 k)]
    have h1 : 1 + (k + 1) - 1 = 1 + k := by omega
    have h2 : 1 + k + 1 = 1 + (k + 1) := by omega
    rw [h1, h2]
    ring


private lemma coeff_X_pow_mul_FSeries_eq_zero_of_le {a m N : ℕ} (h : N ≤ a) :
    coeff N (X ^ a * FSeries m) = 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · have heq : N - a = 0 := by omega
    rw [heq, coeff_zero_FSeries]
  · rfl


private lemma tri_zero : tri 0 = 0 := rfl


private lemma tri_strictMono : StrictMono tri := by
  intro a b hab
  unfold tri
  have h1 : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
  have h2 : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  obtain ⟨qa, hqa⟩ := h1
  obtain ⟨qb, hqb⟩ := h2
  rw [hqa, hqb, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  nlinarith


end Helpers


/-! ### Main Theorems -/


/-- **Theorem 1 (Cross-Polytope Generating Function Identity).**
For all $r \ge 1$ and $m \in \mathbb{N}$,
$$2 \cdot \mathrm{A142978}(r, m) = [x^r] \left(\frac{1+x}{1-x}\right)^m.$$ -/
@[category research solved, AMS 5 11]
theorem A142978_cayley_spec {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    2 * (A142978 r m : ℤ) = coeff r (cayleySeries ^ m) :=
  two_mul_A142978_eq_coeff m r hr


/-- **Theorem 2 (General Threshold Generating Function Identity).**
For every strictly increasing threshold sequence $t : \mathbb{N} \to \mathbb{N}$ with $t(0) = 0$,
$$(1 - X^2) \cdot B_t(X) = A_t(X) \qquad \text{in } \mathbb{Z}[[X]].$$ -/
@[category research solved, AMS 5 11]
theorem one_sub_X_sq_mul_BSeries_eq_aSeries {t : ℕ → ℕ} (ht0 : t 0 = 0) (hmono : StrictMono t) :
    (1 - X ^ 2 : ℤ⟦X⟧) * BSeries t = aSeries t := by
  ext N
  let M := N + 1
  have hM : 1 ≤ M := Nat.succ_pos N
  -- Define the truncated series `B_trunc` matching `BSeries t` through degree `N`.
  let B_trunc : ℤ⟦X⟧ := ∑ k ∈ Ico (t 1) (t M), X ^ (k - 1) * FSeries (invThreshold t k)
  have hB_agree : ∀ n : ℕ, n ≤ N → coeff n (BSeries t) = coeff n B_trunc := by
    intro n hn
    simp only [BSeries, coeff_mk, bSeq, B_trunc, map_sum]
    have ht1 : 1 ≤ t 1 := strictMono_le hmono 1
    have htM : N + 1 ≤ t M := strictMono_le hmono M
    -- Rewrite both sums over `Icc 1 (t M - 1)` where extra terms vanish.
    have hL :
        ∑ k ∈ Icc 1 n, (A142978 (n - k + 1) (invThreshold t k) : ℤ) =
        ∑ k ∈ Ico (t 1) (t M),
          if k ≤ n then (A142978 (n - k + 1) (invThreshold t k) : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      have hsub1 : (Ico (t 1) (t M)).filter (· ≤ n) ⊆ Icc 1 n := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        rw [Finset.mem_Icc]
        omega
      symm
      apply Finset.sum_subset hsub1
      intro k hk hnot
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hnot
      have hk_lt_t1 : k < t 1 := by omega
      have hu0 : invThreshold t k = 0 :=
        (invThreshold_eq_iff ht0 hmono k 0).mpr ⟨by omega, hk_lt_t1⟩
      rw [hu0, A142978_zero_right, Nat.cast_zero]
    rw [hL]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : 1 ≤ k := le_trans ht1 hk.1
    rw [coeff_X_pow_mul']
    split_ifs with h1 h2
    · have hsub : n - (k - 1) = n - k + 1 := by omega
      simp [FSeries, hsub]
    · exfalso; omega
    · have heq : n - (k - 1) = 0 := by omega
      rw [heq, coeff_zero_FSeries]
    · rfl
  -- Hence `coeff N ((1 - X^2) * BSeries t) = coeff N ((1 - X^2) * B_trunc)`.
  have hcoeff_eq : coeff N ((1 - X ^ 2 : ℤ⟦X⟧) * BSeries t) =
      coeff N ((1 - X ^ 2 : ℤ⟦X⟧) * B_trunc) := by
    rw [sub_mul, one_mul, map_sub, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    rw [hB_agree N le_rfl]
    split_ifs with h2
    · rw [hB_agree (N - 2) (by omega)]
    · rfl
  rw [hcoeff_eq]
  -- Group `B_trunc` by fibers `Ico (t m) (t (m + 1))` for `m ∈ Ico 1 M`.
  have hgroup :
      B_trunc = ∑ m ∈ Ico 1 M, (∑ k ∈ Ico (t m) (t (m + 1)), X ^ (k - 1)) * FSeries m := by
    have hdisj : (Ico 1 M : Set ℕ).PairwiseDisjoint (fun m => Ico (t m) (t (m + 1))) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Ico] at hk1 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t (m₁ + 1) ≤ t m₂ := hmono.monotone (by omega)
        omega
      · have : t (m₂ + 1) ≤ t m₁ := hmono.monotone (by omega)
        omega
    have hunion : (Ico 1 M).biUnion (fun m => Ico (t m) (t (m + 1))) = Ico (t 1) (t M) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨m, ⟨hm1, hmM⟩, hkm1, hkm2⟩
        exact ⟨le_trans (hmono.monotone hm1) hkm1, lt_of_lt_of_le hkm2 (hmono.monotone (by omega))⟩
      · rintro ⟨hk1, hkM⟩
        refine ⟨invThreshold t k, ?_, (invThreshold_eq_iff ht0 hmono k _).mp rfl⟩
        have hspec := (invThreshold_eq_iff ht0 hmono k (invThreshold t k)).mp rfl
        constructor
        · by_contra hlt
          have h0 : invThreshold t k = 0 := by omega
          rw [h0, zero_add] at hspec; omega
        · by_contra hge
          push Not at hge
          have : t M ≤ t (invThreshold t k) := hmono.monotone hge
          omega
    dsimp only [B_trunc]
    rw [← hunion, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [(invThreshold_eq_iff ht0 hmono k m).mpr hk]
  -- Now multiply by `(1 - X^2) = (1 + X) * (1 - X)`.
  have h1mX :
      (1 - X : ℤ⟦X⟧) * B_trunc =
        (∑ m ∈ Ico 1 M, X ^ (t m - 1) * (FSeries m - FSeries (m - 1))) -
          X ^ (t M - 1) * FSeries (M - 1) := by
    rw [hgroup, Finset.mul_sum]
    have hterm : ∀ m ∈ Ico 1 M,
        (1 - X : ℤ⟦X⟧) * ((∑ k ∈ Ico (t m) (t (m + 1)), X ^ (k - 1)) * FSeries m) =
        (X ^ (t m - 1) - X ^ (t (m + 1) - 1)) * FSeries m := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [← mul_assoc, one_sub_X_mul_sum_Ico (le_trans hm.1 (strictMono_le hmono m))
        (hmono.monotone (Nat.le_succ m))]
    rw [Finset.sum_congr rfl hterm, sum_by_parts_FSeries hmono M hM]
  have h1mX2 :
      (1 - X ^ 2 : ℤ⟦X⟧) * B_trunc =
        (∑ m ∈ Ico 1 M, X ^ (t m) * cayleySeries ^ m) -
          (1 + X) * (X ^ (t M - 1) * FSeries (M - 1)) := by
    have hfac : (1 - X ^ 2 : ℤ⟦X⟧) = (1 + X) * (1 - X) := by ring
    rw [hfac, mul_assoc, h1mX, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Ico] at hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have htm1 : 1 ≤ t (m' + 1) := le_trans (by omega) (strictMono_le hmono (m' + 1))
    have hpow : (X : ℤ⟦X⟧) ^ (t (m' + 1) - 1) * X = X ^ (t (m' + 1)) := by
      rw [← pow_succ, Nat.sub_add_cancel htm1]
    calc
      (1 + X) * (X ^ (t (m' + 1) - 1) * (FSeries (m' + 1) - FSeries (m' + 1 - 1)))
          = X ^ (t (m' + 1) - 1) * ((1 + X) * (FSeries (m' + 1) - FSeries m')) := by
              simp only [Nat.add_sub_cancel]; ring
      _ = X ^ (t (m' + 1) - 1) * (X * cayleySeries ^ (m' + 1)) := by
            rw [one_add_X_mul_FSeries_sub]
      _ = (X ^ (t (m' + 1) - 1) * X) * cayleySeries ^ (m' + 1) := by ring
      _ = X ^ (t (m' + 1)) * cayleySeries ^ (m' + 1) := by rw [hpow]
  rw [h1mX2, map_sub, map_sum]
  -- The tail term `(1 + X) * (X^(t M - 1) * FSeries (M - 1))` has coefficient 0 at degree N.
  have htail : coeff N ((1 + X : ℤ⟦X⟧) * (X ^ (t M - 1) * FSeries (M - 1))) = 0 := by
    have htM : N ≤ t M - 1 := by
      have := strictMono_le hmono M
      omega
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul_FSeries_eq_zero_of_le htM, zero_add]
    have hshift : X * (X ^ (t M - 1) * FSeries (M - 1)) = X ^ (t M) * FSeries (M - 1) := by
      have : 1 ≤ t M := le_trans hM (strictMono_le hmono M)
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel this]
    rw [hshift, coeff_X_pow_mul_FSeries_eq_zero_of_le (by omega)]
  rw [htail, sub_zero, aSeries, coeff_mk]
  have hIco_eq : Ico 1 M = Icc 1 N := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc, M]; omega
  rw [hIco_eq]


/-- **Corollary 1 (Coefficient Form of the General Threshold Identity).**
For every strictly increasing $t : \mathbb{N} \to \mathbb{N}$ with $t(0) = 0$:
- $a_t(0) = 0$, $a_t(1) = b_t(1)$,
- $a_t(n + 2) = b_t(n + 2) - b_t(n)$ for all $n \in \mathbb{N}$. -/
@[category research solved, AMS 5 11]
theorem aSeq_eq_bSeq_sub {t : ℕ → ℕ} (ht0 : t 0 = 0) (hmono : StrictMono t) :
    (aSeq t 1 = bSeq t 1) ∧ ∀ n : ℕ, aSeq t (n + 2) = bSeq t (n + 2) - bSeq t n := by
  have hS := one_sub_X_sq_mul_BSeries_eq_aSeries ht0 hmono
  constructor
  · have h1 := congrArg (coeff 1) hS
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul'] at h1
    simp only [Nat.not_le.mpr (by decide : 1 < 2), ↓reduceIte, sub_zero, BSeries, coeff_mk] at h1
    exact h1.symm
  · intro n
    have hn := congrArg (coeff (n + 2)) hS
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul'] at hn
    simp only [Nat.le_add_left 2 n, ↓reduceIte, Nat.add_sub_cancel, BSeries, coeff_mk] at hn
    exact hn.symm


/-- **Theorem 3 (Resolution of Mikhail Kurkov's June 13, 2026 Conjecture on OEIS A369425).**
For all $n \in \mathbb{N}$:
- $a(1) = b(1)$,
- $a(n + 2) = b(n + 2) - b(n)$,
where $b(n) = \sum_{k=1}^{n} \mathrm{A142978}(n - k + 1, \mathrm{A003056}(k))$ and
$a(n) = [x^n] \sum_{m \ge 1} x^{m(m+1)/2} ((1+x)/(1-x))^m$. -/
@[category research solved, AMS 5 11]
theorem conjecture_kurkov_a369425 :
    a369425 1 = b369425 1 ∧ ∀ n : ℕ, a369425 (n + 2) = b369425 (n + 2) - b369425 n :=
  aSeq_eq_bSeq_sub tri_zero tri_strictMono


/-! ### Initial Terms Verification (Matching OEIS A369425) -/


@[category test, AMS 5 11]
theorem a369425_initial :
    (a369425 1, a369425 2, a369425 3, a369425 4, a369425 5, a369425 6) = (1, 2, 3, 6, 10, 15) := by
  have h1 := conjecture_kurkov_a369425.1
  have h2 := conjecture_kurkov_a369425.2
  rw [h1, h2 0, h2 1, h2 2, h2 3, h2 4]
  decide


end OeisA369425
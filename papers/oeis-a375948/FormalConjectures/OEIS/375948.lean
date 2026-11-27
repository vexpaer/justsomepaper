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
# OEIS A375948: Mikhail Kurkov's Coupled Binomial Recurrence and the General $r$-Family $(1 + r - r e^x)^{-(1+1/r)}$


In September 2024, Seiichi Manyama introduced **OEIS A375948** as the expansion of the exponential
generating function $1 / (3 - 2 e^x)^{3/2}$, equivalently
$$a(n) = \sum_{k=0}^{n} (2k+1)!! \, S(n, k).$$
On June 14, 2026, Mikhail Kurkov posed the following conjecture on OEIS A375948:
> $a(n) = b(n-1) + 2 \sum_{j=0}^{n-1} \binom{n}{j} a(j)$ for $n > 0$, where
> $b(n) = b(n-1) + \sum_{j=0}^{n-1} \binom{n-1}{j} a(j+1)$ for $n > 0$ with $b(0) = 1$,
> and $b(n) = \mathrm{A305404}(n+1)$.


In this file we resolve Kurkov's conjecture completely by proving a general one-parameter family
theorem for every $r \in \mathbb{N}$: setting $\operatorname{rfact}(r, k) = \prod_{i=0}^{k-1} (r i + 1)$,
$$c_r(n) = \sum_{k=0}^{n} \operatorname{rfact}(r, k) \, S(n, k), \qquad
  a_r(n) = \sum_{k=0}^{n} \operatorname{rfact}(r, k+1) \, S(n, k),$$
we prove:
1. `kurkov_coupled_eq`: the mutually recursive Kurkov pair `(aKurkov r n, bKurkov r n)` satisfies
   `aKurkov r n = aSeq r n` and `bKurkov r n = cSeq r (n + 1)` for all $r, n \in \mathbb{N}$.
2. `egfC_pow_mul` and `egfA_pow_mul`: in `PowerSeries ℚ`, for all $r \ge 1$,
   $$\bigl((1 + r) - r e^x\bigr) C_r(x)^r = 1 \qquad \text{and} \qquad
     \bigl((1 + r) - r e^x\bigr)^{r+1} A_r(x)^r = 1,$$
   establishing $C_r(x) = (1 + r - r e^x)^{-1/r}$ and $A_r(x) = (1 + r - r e^x)^{-(r+1)/r}$.
3. `conjecture_kurkov_a375948`: specializing to $r = 2$ resolves Mikhail Kurkov's June 14, 2026
   conjecture on OEIS A375948 and OEIS A305404.
4. `coupled_recurrence_a375949`: specializing to $r = 3$ establishes the analogous coupled
   recurrence for OEIS A375949 ($1 / (4 - 3 e^x)^{4/3}$).


*References:*
- [A375948](https://oeis.org/A375948), Seiichi Manyama (Sep 3, 2024) and Mikhail Kurkov (Jun 14, 2026).
- [A305404](https://oeis.org/A305404), Ilya Gutkovskiy (May 31, 2018).
- [A375949](https://oeis.org/A375949), Seiichi Manyama (Sep 3, 2024).
-/


@[expose] public section


namespace OeisA375948


open Finset PowerSeries


/-- The $r$-stepped rising factorial $\prod_{i=0}^{k-1} (r i + 1)$.
At $r = 2$, `rfact 2 k = (2k - 1)!!` (`A001147 k`); at $r = 3$, `rfact 3 k = A007559 k`. -/
def rfact (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (r * k + 1) * rfact r k


/-- The companion Stirling transform $c_r(n) = \sum_{k=0}^{n} \operatorname{rfact}(r, k)\, S(n, k)$
with e.g.f. $(1 + r - r e^x)^{-1/r}$. At $r = 2$, this is OEIS A305404. -/
def cSeq (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), rfact r k * Nat.stirlingSecond n k


/-- The primary Stirling transform $a_r(n) = \sum_{k=0}^{n} \operatorname{rfact}(r, k+1)\, S(n, k)$
with e.g.f. $(1 + r - r e^x)^{-(r+1)/r}$. At $r = 2$, this is OEIS A375948; at $r = 3$, OEIS A375949. -/
def aSeq (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond n k


/-- Mikhail Kurkov's mutually recursive pair `(aKurkov r n, bKurkov r n)`, defined by
strong recursion on `n`:
- `(a(0), b(0)) = (1, 1)`,
- `a(n) = b(n - 1) + r * ∑_{j=0}^{n-1} C(n, j) * a(j)` for `n > 0`,
- `b(n) = b(n - 1) + ∑_{j=0}^{n-1} C(n - 1, j) * a(j + 1)` for `n > 0`. -/
def kurkovPair (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let a_next := (kurkovPair r n).2 +
      r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1
    let b_next := (kurkovPair r n).2 +
      ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 *
        (if h : j.1 < n then (kurkovPair r (j.1 + 1)).1 else a_next)
    (a_next, b_next)
termination_by n => n
decreasing_by
  · omega
  · have := Finset.mem_range.mp j.2; omega
  · omega


/-- The first sequence in Kurkov's coupled recurrence. -/
def aKurkov (r n : ℕ) : ℕ := (kurkovPair r n).1


/-- The second sequence in Kurkov's coupled recurrence. -/
def bKurkov (r n : ℕ) : ℕ := (kurkovPair r n).2


/-- Exponential generating function $\sum_{n \ge 0} c_r(n) \frac{x^n}{n!} \in \mathbb{Q}[[x]]$. -/
noncomputable def egfC (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (cSeq r n : ℚ) / (n.factorial : ℚ)


/-- Exponential generating function $\sum_{n \ge 0} a_r(n) \frac{x^n}{n!} \in \mathbb{Q}[[x]]$. -/
noncomputable def egfA (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (aSeq r n : ℚ) / (n.factorial : ℚ)


/-- OEIS A375948: $a(n) = \sum_{k=0}^{n} (2k+1)!! \, S(n, k)$. -/
def a375948 (n : ℕ) : ℕ := aSeq 2 n


/-- OEIS A305404: $c(n) = \sum_{k=0}^{n} (2k-1)!! \, S(n, k)$. -/
def a305404 (n : ℕ) : ℕ := cSeq 2 n


/-- OEIS A375949: $a(n) = \sum_{k=0}^{n} \mathrm{A007559}(k+1) \, S(n, k)$. -/
def a375949 (n : ℕ) : ℕ := aSeq 3 n


/-! ### Part 1: Binomial Transform of Stirling Numbers and Exact Recurrences -/


section Helpers
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false


/-- Standard binomial-Stirling identity: $\sum_{j=0}^{n} \binom{n}{j} S(j, k) = S(n + 1, k + 1)$. -/
private lemma sum_choose_stirlingSecond (n k : ℕ) :
    ∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond j k =
      Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · decide
    · simp [Nat.stirlingSecond_eq_zero_of_lt]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul]
    have hsplit :
        ∑ j ∈ range (n + 1), Nat.choose (n + 1) (j + 1) * Nat.stirlingSecond (j + 1) k =
        (∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond (j + 1) k) +
        (∑ j ∈ range (n + 1), Nat.choose n (j + 1) * Nat.stirlingSecond (j + 1) k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, add_mul]
    rw [hsplit]
    -- Second sum plus the j=0 term equals ∑_{j=0}^{n} C(n, j) S(j, k) = S(n+1, k+1)
    have hsecond :
        (∑ j ∈ range (n + 1), Nat.choose n (j + 1) * Nat.stirlingSecond (j + 1) k) +
          Nat.stirlingSecond 0 k =
        ∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond j k := by
      have hdrop :
          ∑ j ∈ range (n + 1), Nat.choose n (j + 1) * Nat.stirlingSecond (j + 1) k =
          ∑ j ∈ range n, Nat.choose n (j + 1) * Nat.stirlingSecond (j + 1) k := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
      rw [hdrop]
      symm
      rw [Finset.sum_range_succ']
      simp
    -- First sum: expand S(j+1, k)
    rcases k with _ | k
    · simp only [Nat.stirlingSecond_succ_zero, mul_zero, Finset.sum_const_zero, zero_add]
      have h1 : ∀ m : ℕ, Nat.stirlingSecond (m + 1) 1 = 1 := by
        intro m; induction m with
        | zero => decide
        | succ m ihm => rw [Nat.stirlingSecond_succ_succ, ihm, Nat.stirlingSecond_succ_zero]
      rw [h1 (n + 1)]; rfl
    · have hfirst :
          ∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond (j + 1) (k + 1) =
          (k + 1) * Nat.stirlingSecond (n + 1) (k + 2) + Nat.stirlingSecond (n + 1) (k + 1) := by
        have hstep :
            ∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond (j + 1) (k + 1) =
            (k + 1) * (∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond j (k + 1)) +
            (∑ j ∈ range (n + 1), Nat.choose n j * Nat.stirlingSecond j k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.stirlingSecond_succ_succ]
          ring
        rw [hstep, ih (k + 1), ih k]
      rw [add_assoc, hsecond, ih (k + 1), hfirst, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      ring


/-- Master identity 1: $c_r(n + 1) = \sum_{j=0}^{n} \binom{n}{j} a_r(j)$. -/
private lemma cSeq_succ_eq_binom_sum_aSeq (r n : ℕ) :
    cSeq r (n + 1) = ∑ j ∈ range (n + 1), Nat.choose n j * aSeq r j := by
  unfold aSeq
  have h1 :
      ∑ j ∈ range (n + 1), Nat.choose n j *
        (∑ k ∈ range (j + 1), rfact r (k + 1) * Nat.stirlingSecond j k) =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        Nat.choose n j * (rfact r (k + 1) * Nat.stirlingSecond j k) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mul_sum]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp hj)))
    intro k _ hnot
    rw [Finset.mem_range] at hnot
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), mul_zero, mul_zero]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
        Nat.choose n j * (rfact r (k + 1) * Nat.stirlingSecond j k) =
      ∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond (n + 1) (k + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← sum_choose_stirlingSecond n k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [h2]
  unfold cSeq
  rw [Finset.sum_range_succ']
  simp


/-- Master identity 2: $(r + 1) a_r(n) = c_r(n) + r \, c_r(n + 1)$. -/
private lemma mul_aSeq_eq_cSeq_add_mul_cSeq_succ (r n : ℕ) :
    (r + 1) * aSeq r n = cSeq r n + r * cSeq r (n + 1) := by
  have hcsucc :
      cSeq r (n + 1) = ∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond (n + 1) (k + 1) := by
    unfold cSeq
    rw [Finset.sum_range_succ']
    simp
  rw [hcsucc]
  have hexpand :
      ∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond (n + 1) (k + 1) =
      (∑ k ∈ range (n + 1), rfact r (k + 1) * ((k + 1) * Nat.stirlingSecond n (k + 1))) +
      (∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond n k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.stirlingSecond_succ_succ]
    ring
  rw [hexpand]
  -- Reindex the first sum: ∑_{k=0}^n rfact r (k+1) * (k+1) * S(n, k+1) = ∑_{k=0}^n rfact r k * k * S(n, k)
  have hshift :
      ∑ k ∈ range (n + 1), rfact r (k + 1) * ((k + 1) * Nat.stirlingSecond n (k + 1)) =
      ∑ k ∈ range (n + 1), rfact r k * (k * Nat.stirlingSecond n k) := by
    have hdrop :
        ∑ k ∈ range (n + 1), rfact r (k + 1) * ((k + 1) * Nat.stirlingSecond n (k + 1)) =
        ∑ k ∈ range n, rfact r (k + 1) * ((k + 1) * Nat.stirlingSecond n (k + 1)) := by
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n),
        mul_zero, mul_zero, add_zero]
    rw [hdrop]
    symm
    rw [Finset.sum_range_succ']
    simp
  rw [hshift]
  unfold aSeq cSeq
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← add_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hrf : rfact r (k + 1) = (r * k + 1) * rfact r k := rfl
  rw [hrf]
  ring


/-- First Kurkov recurrence for `aSeq` and `cSeq`:
$a_r(n + 1) = c_r(n + 1) + r \sum_{j=0}^{n} \binom{n + 1}{j} a_r(j)$. -/
private lemma aSeq_succ_recurrence (r n : ℕ) :
    aSeq r (n + 1) = cSeq r (n + 1) + r * ∑ j ∈ range (n + 1), Nat.choose (n + 1) j * aSeq r j := by
  have h1 := cSeq_succ_eq_binom_sum_aSeq r (n + 1)
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at h1
  have h2 := mul_aSeq_eq_cSeq_add_mul_cSeq_succ r (n + 1)
  rw [h1] at h2
  linarith


/-- Second Kurkov recurrence for `cSeq` and `aSeq`:
$c_r(n + 2) = c_r(n + 1) + \sum_{j=0}^{n} \binom{n}{j} a_r(j + 1)$. -/
private lemma cSeq_succ_succ_recurrence (r n : ℕ) :
    cSeq r (n + 2) = cSeq r (n + 1) + ∑ j ∈ range (n + 1), Nat.choose n j * aSeq r (j + 1) := by
  rw [cSeq_succ_eq_binom_sum_aSeq r (n + 1), cSeq_succ_eq_binom_sum_aSeq r n]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul]
  have hsplit :
      ∑ j ∈ range (n + 1), Nat.choose (n + 1) (j + 1) * aSeq r (j + 1) =
      (∑ j ∈ range (n + 1), Nat.choose n j * aSeq r (j + 1)) +
      (∑ j ∈ range (n + 1), Nat.choose n (j + 1) * aSeq r (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ, add_mul]
  rw [hsplit]
  have hdrop :
      ∑ j ∈ range (n + 1), Nat.choose n (j + 1) * aSeq r (j + 1) =
      ∑ j ∈ range n, Nat.choose n (j + 1) * aSeq r (j + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
  rw [hdrop]
  have hhead :
      (∑ j ∈ range n, Nat.choose n (j + 1) * aSeq r (j + 1)) + aSeq r 0 =
      ∑ j ∈ range (n + 1), Nat.choose n j * aSeq r j := by
    symm
    rw [Finset.sum_range_succ']
    simp
  linarith


/-! ### Part 2: Exact Formal Power Series Identities in `ℚ⟦X⟧` -/


private lemma coeff_exp_mul_egf (f : ℕ → ℕ) (n : ℕ) :
    coeff n (PowerSeries.exp ℚ * PowerSeries.mk fun k => (f k : ℚ) / (k.factorial : ℚ)) =
      (∑ j ∈ range (n + 1), (Nat.choose n j : ℚ) * (f j : ℚ)) / (n.factorial : ℚ) := by
  rw [coeff_mul]
  have hanti :
      ∑ p ∈ antidiagonal n,
        coeff p.1 (PowerSeries.exp ℚ) *
          coeff p.2 (PowerSeries.mk fun k => (f k : ℚ) / (k.factorial : ℚ)) =
      ∑ j ∈ range (n + 1),
        (1 / ((n - j).factorial : ℚ)) * ((f j : ℚ) / (j.factorial : ℚ)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    -- Reverse index i ↦ n - i so j = i is the second coordinate:
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : j ≤ n := Nat.lt_succ_iff.mp hj
    have h1 : n.succ - 1 - j = n - j := by omega
    have hsub : n - (n - j) = j := Nat.sub_sub_self hle
    simp only [coeff_exp, coeff_mk, h1, hsub, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hanti, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hle : j ≤ n := Nat.lt_succ_iff.mp hj
  have hch : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hne1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hne2 : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hne3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  rw [← hch]
  ring


private lemma derivative_egfC (r : ℕ) :
    PowerSeries.derivative ℚ (egfC r) = PowerSeries.exp ℚ * egfA r := by
  ext n
  rw [PowerSeries.coeff_derivative, egfC, coeff_mk, egfA, coeff_exp_mul_egf]
  have hcs := cSeq_succ_eq_binom_sum_aSeq r n
  have hcast : (cSeq r (n + 1) : ℚ) = ∑ j ∈ range (n + 1), (Nat.choose n j : ℚ) * (aSeq r j : ℚ) := by
    exact_mod_cast hcs
  rw [hcast, Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  push_cast
  ring


private lemma linear_egf_relation (r : ℕ) :
    (PowerSeries.C ((1 + r : ℕ) : ℚ) - PowerSeries.C (r : ℚ) * PowerSeries.exp ℚ) * egfA r =
      egfC r := by
  ext n
  rw [sub_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul, egfA, coeff_exp_mul_egf, egfC, coeff_mk,
    coeff_mk]
  have h1 : ∑ j ∈ range (n + 1), (Nat.choose n j : ℚ) * (aSeq r j : ℚ) = (cSeq r (n + 1) : ℚ) := by
    exact_mod_cast (cSeq_succ_eq_binom_sum_aSeq r n).symm
  have h2 : ((r + 1 : ℕ) : ℚ) * (aSeq r n : ℚ) = (cSeq r n : ℚ) + (r : ℚ) * (cSeq r (n + 1) : ℚ) := by
    exact_mod_cast mul_aSeq_eq_cSeq_add_mul_cSeq_succ r n
  rw [h1]
  have hne : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  push_cast at h2 ⊢
  linarith


private lemma eq_of_derivative_eq_zero {F : ℚ⟦X⟧} (hderiv : PowerSeries.derivative ℚ F = 0)
    (hconst : PowerSeries.constantCoeff F = 1) : F = 1 := by
  ext n
  rcases n with _ | n
  · simpa [coeff_zero_eq_constantCoeff] using hconst
  · have h := congrArg (coeff n) hderiv
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hne : (n : ℚ) + 1 ≠ 0 := by positivity
    have h0 : coeff (n + 1) F = 0 := (mul_eq_zero.mp h).resolve_right hne
    simp [h0]


end Helpers


/-! ### Main Theorems -/


/-- **Theorem 1 (General $r$-Family Coupled Recurrence).**
For every $r, n \in \mathbb{N}$, Mikhail Kurkov's mutually recursive pair satisfies
`aKurkov r n = aSeq r n` and `bKurkov r n = cSeq r (n + 1)`. -/
@[category research solved, AMS 5 11]
theorem kurkovPair_eq (r : ℕ) : ∀ n : ℕ, kurkovPair r n = (aSeq r n, cSeq r (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · unfold kurkovPair aSeq cSeq
      simp [Finset.sum_range_succ, rfact, Nat.stirlingSecond_self]
    · conv_lhs => unfold kurkovPair
      have hbn : (kurkovPair r n).2 = cSeq r (n + 1) := by
        rw [ih n (Nat.lt_succ_self n)]
      have hsum1 :
          ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1 =
          ∑ j ∈ range (n + 1), Nat.choose (n + 1) j * aSeq r j := by
        have hcongr :
            ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1 =
            ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * aSeq r j.1 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [ih j.1 (Finset.mem_range.mp j.2)]
        rw [hcongr]
        exact Finset.sum_attach (range (n + 1)) (fun j => Nat.choose (n + 1) j * aSeq r j)
      have ha_eq :
          (kurkovPair r n).2 +
            r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1 =
          aSeq r (n + 1) := by
        rw [hbn, hsum1, ← aSeq_succ_recurrence]
      have hsum2 :
          ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 *
            (if h : j.1 < n then (kurkovPair r (j.1 + 1)).1
             else (kurkovPair r n).2 +
               r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1) =
          ∑ j ∈ range (n + 1), Nat.choose n j * aSeq r (j + 1) := by
        have hcongr :
            ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 *
              (if h : j.1 < n then (kurkovPair r (j.1 + 1)).1
               else (kurkovPair r n).2 +
                 r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1) =
            ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 * aSeq r (j.1 + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          have hj := Finset.mem_range.mp j.2
          split_ifs with hlt
          · rw [ih (j.1 + 1) (Nat.succ_lt_succ hlt)]
          · have hjeq : j.1 = n := by omega
            rw [hjeq, ha_eq]
        rw [hcongr]
        exact Finset.sum_attach (range (n + 1)) (fun j => Nat.choose n j * aSeq r (j + 1))
      have hb_eq :
          (kurkovPair r n).2 +
            ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 *
              (if h : j.1 < n then (kurkovPair r (j.1 + 1)).1
               else (kurkovPair r n).2 +
                 r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1) =
          cSeq r (n + 2) := by
        rw [hsum2, hbn, ← cSeq_succ_succ_recurrence]
      exact Prod.ext ha_eq hb_eq


/-- **Theorem 2 (Exact Algebraic E.G.F. Identity for $C_r(x)$).**
For every $r \ge 1$, the formal exponential generating function $C_r(x) = \sum_{n \ge 0} c_r(n) x^n/n!$
satisfies $\bigl((1 + r) - r e^x\bigr) C_r(x)^r = 1$ in $\mathbb{Q}[[x]]$. -/
@[category research solved, AMS 5 11]
theorem egfC_pow_mul {r : ℕ} (hr : 1 ≤ r) :
    (PowerSeries.C ((1 + r : ℕ) : ℚ) - PowerSeries.C (r : ℚ) * PowerSeries.exp ℚ) *
      (egfC r) ^ r = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let D : ℚ⟦X⟧ := PowerSeries.C ((1 + (m + 1) : ℕ) : ℚ) -
    PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ
  change D * (egfC (m + 1)) ^ (m + 1) = 1
  apply eq_of_derivative_eq_zero
  · rw [Derivation.leibniz, Derivation.leibniz_pow]
    have hD : PowerSeries.derivative ℚ D =
        -(PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ) := by
      simp [D, map_sub, Derivation.leibniz, PowerSeries.derivative_exp]
    rw [hD, derivative_egfC]
    have hlin : D * egfA (m + 1) = egfC (m + 1) := linear_egf_relation (m + 1)
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have hC : ((m + 1 : ℕ) : ℚ⟦X⟧) = PowerSeries.C ((m + 1 : ℕ) : ℚ) := by simp
    calc
      D * (((m + 1 : ℕ) : ℚ⟦X⟧) * ((egfC (m + 1)) ^ m * (PowerSeries.exp ℚ * egfA (m + 1)))) +
          (egfC (m + 1)) ^ (m + 1) * -(PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ)
          = (PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ) *
              ((egfC (m + 1)) ^ m * (D * egfA (m + 1))) -
            (PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ) * (egfC (m + 1)) ^ (m + 1) := by
              rw [hC]; ring
      _ = (PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ) * (egfC (m + 1)) ^ (m + 1) -
            (PowerSeries.C ((m + 1 : ℕ) : ℚ) * PowerSeries.exp ℚ) * (egfC (m + 1)) ^ (m + 1) := by
              rw [hlin, ← pow_succ]
      _ = 0 := sub_self _
  · have hC0 : PowerSeries.constantCoeff (egfC (m + 1)) = 1 := by
      simp [egfC, cSeq, rfact]
    simp [D, hC0, PowerSeries.constantCoeff_exp]


/-- **Theorem 3 (Exact Algebraic E.G.F. Identity for $A_r(x)$).**
For every $r \ge 1$, the formal exponential generating function $A_r(x) = \sum_{n \ge 0} a_r(n) x^n/n!$
satisfies $\bigl((1 + r) - r e^x\bigr)^{r+1} A_r(x)^r = 1$ in $\mathbb{Q}[[x]]$. -/
@[category research solved, AMS 5 11]
theorem egfA_pow_mul {r : ℕ} (hr : 1 ≤ r) :
    (PowerSeries.C ((1 + r : ℕ) : ℚ) - PowerSeries.C (r : ℚ) * PowerSeries.exp ℚ) ^ (r + 1) *
      (egfA r) ^ r = 1 := by
  let D : ℚ⟦X⟧ := PowerSeries.C ((1 + r : ℕ) : ℚ) - PowerSeries.C (r : ℚ) * PowerSeries.exp ℚ
  calc
    D ^ (r + 1) * (egfA r) ^ r = D * (D * egfA r) ^ r := by rw [pow_succ', mul_pow]; ring
    _ = D * (egfC r) ^ r := by rw [linear_egf_relation r]
    _ = 1 := egfC_pow_mul hr


/-- **Corollary 1 (Resolution of Mikhail Kurkov's June 14, 2026 Conjecture on OEIS A375948).**
For every $n \in \mathbb{N}$:
1. `aKurkov 2 n = a375948 n` and `bKurkov 2 n = a305404 (n + 1)`.
2. The exponential generating function of OEIS A375948 satisfies $(3 - 2 e^x)^3 A(x)^2 = 1$. -/
@[category research solved, AMS 5 11]
theorem conjecture_kurkov_a375948 (n : ℕ) :
    aKurkov 2 n = a375948 n ∧ bKurkov 2 n = a305404 (n + 1) := by
  unfold aKurkov bKurkov a375948 a305404
  rw [kurkovPair_eq 2 n]
  exact ⟨rfl, rfl⟩


/-- Verification of the OEIS A375948 e.g.f. equation $(3 - 2 e^x)^3 A(x)^2 = 1$. -/
@[category research solved, AMS 5 11]
theorem egf_a375948_spec :
    (PowerSeries.C (3 : ℚ) - PowerSeries.C (2 : ℚ) * PowerSeries.exp ℚ) ^ 3 *
      (egfA 2) ^ 2 = 1 := by
  simpa using egfA_pow_mul (r := 2) (by decide)


/-- **Corollary 2 (Coupled Binomial Recurrence for OEIS A375949).**
For every $n \in \mathbb{N}$, `aKurkov 3 n = a375949 n` and $(4 - 3 e^x)^4 A_3(x)^3 = 1$. -/
@[category research solved, AMS 5 11]
theorem coupled_recurrence_a375949 (n : ℕ) :
    aKurkov 3 n = a375949 n ∧ bKurkov 3 n = cSeq 3 (n + 1) := by
  unfold aKurkov bKurkov a375949
  rw [kurkovPair_eq 3 n]
  exact ⟨rfl, rfl⟩


/-! ### Initial Terms Verification (Matching OEIS A375948, A305404, A375949) -/


@[category test, AMS 5 11]
theorem a375948_initial :
    (a375948 0, a375948 1, a375948 2, a375948 3, a375948 4) = (1, 3, 18, 153, 1683) := by
  decide


@[category test, AMS 5 11]
theorem a305404_initial :
    (a305404 0, a305404 1, a305404 2, a305404 3, a305404 4) = (1, 1, 4, 25, 217) := by
  decide


@[category test, AMS 5 11]
theorem a375949_initial :
    (a375949 0, a375949 1, a375949 2, a375949 3, a375949 4) = (1, 4, 32, 368, 5520) := by
  decide


end OeisA375948
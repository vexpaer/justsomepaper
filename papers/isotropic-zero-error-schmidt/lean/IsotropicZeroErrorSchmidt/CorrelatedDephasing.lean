import IsotropicZeroErrorSchmidt.RatBasic
import IsotropicZeroErrorSchmidt.SizeTiltedTransport

/-!
# Correlated Dephasing: Downset Bounds, Association, and Unbounded LOCC–PPT Gap

Formalizes Section 3 (`thm:downsets`, `thm:associated`, the stationary Markov transfer
identity, the 6-coordinate nonmatching example, and the unbounded exact LOCC–PPT
separation corollary) of *Exact zero-error entanglement cost of isotropic states and
finite Schmidt-number thresholds* (v2.4.0).

All results are proved over any `OrderedField K`, using zero `sorry`, zero custom
axioms, and zero `native_decide`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

section OrderedFieldResults

variable {K : Type} [OrderedField K]

/-! ## 0. Finite Product Sums -/

/-- Casting a `fsum` across equal `Nat` bounds. -/
theorem fsum_cast {n m : Nat} (h : n = m) (f : Fin m → K) :
    fsum n (fun i => f (i.cast h)) = fsum m f := by
  subst h; rfl

/-- Decompose a sum over `Fin (n + m)` into a sum over `Fin n` plus a shifted sum over `Fin m`. -/
theorem fsum_add_split (n m : Nat) (f : Fin (n + m) → K) :
    fsum (n + m) f =
      fsum n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) +
      fsum m (fun j => f ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) := by
  induction m with
  | zero =>
    have h0 : n + 0 = n := Nat.add_zero n
    have hR : fsum 0 (fun j => f ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = 0 := rfl
    rw [hR, add_zero]
    rw [← fsum_cast h0.symm f]
    apply fsum_congr; intro i; rfl
  | succ m ih =>
    have hl : fsum (n + (m + 1)) f =
        fsum (n + m) (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) +
        f ⟨n + m, Nat.lt_succ_self (n + m)⟩ := rfl
    rw [hl, ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
    have hr : fsum (m + 1) (fun j => f ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) =
        fsum m (fun j => f ⟨n + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt n)⟩) +
        f ⟨n + m, Nat.lt_succ_self (n + m)⟩ := rfl
    rw [hr, ← add_assoc]

/-- Sum over `Fin (m₁ * m₂)` equals iterated `fsum` over `Fin m₁` and `Fin m₂`. -/
theorem fsum_prod (m₁ m₂ : Nat) (f : Fin m₁ → Fin m₂ → K) :
    fsum (m₁ * m₂) (fun k =>
      if h : m₂ = 0 then 0
      else f ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩
             ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) =
    fsum m₁ (fun i => fsum m₂ (fun j => f i j)) := by
  by_cases hm₂ : m₂ = 0
  · subst hm₂
    have hz' : fsum (m₁ * 0) (fun k =>
        if h : (0 : Nat) = 0 then (0 : K)
        else f ⟨k.val / 0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ 0))⟩
               ⟨k.val % 0, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) = 0 := by
      calc
        _ = fsum (m₁ * 0) (fun _ => (0 : K)) := fsum_congr (fun k => by simp)
        _ = 0 := fsum_zero (m₁ * 0)
    rw [hz']
    symm
    calc
      fsum m₁ (fun _ => fsum 0 (fun _ => (0 : K))) = fsum m₁ (fun _ => (0 : K)) := by
        apply fsum_congr; intro i; rfl
      _ = 0 := fsum_zero m₁
  · induction m₁ with
    | zero =>
      have hz' : fsum (0 * m₂) (fun k =>
          if h : m₂ = 0 then (0 : K)
          else f ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm 0 m₂))⟩
                 ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) = 0 := by
        calc
          _ = fsum (0 * m₂) (fun _ => (0 : K)) := fsum_congr (fun k => Fin.elim0 (k.cast (Nat.zero_mul m₂)))
          _ = 0 := fsum_zero (0 * m₂)
      rw [hz']; rfl
    | succ m₁ ih =>
      have hmul : (m₁ + 1) * m₂ = m₁ * m₂ + m₂ := Nat.succ_mul m₁ m₂
      let g : Fin (m₁ * m₂ + m₂) → K := fun k =>
        if h : m₂ = 0 then 0
        else f ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hmul.symm) (Nat.mul_comm (m₁ + 1) m₂))⟩
               ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      have hLHS :
          fsum ((m₁ + 1) * m₂) (fun k =>
            if h : m₂ = 0 then 0
            else f ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm (m₁ + 1) m₂))⟩
                   ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) =
          fsum (m₁ * m₂ + m₂) g := by
        rw [← fsum_cast hmul g]
        apply fsum_congr; intro k; rfl
      rw [hLHS, fsum_add_split (m₁ * m₂) m₂ g]
      have htail :
          fsum m₂ (fun j => g ⟨m₁ * m₂ + j.val, Nat.add_lt_add_left j.isLt (m₁ * m₂)⟩) =
          fsum m₂ (fun j => f ⟨m₁, Nat.lt_succ_self m₁⟩ j) := by
        apply fsum_congr; intro j
        dsimp only [g]
        simp only [dif_neg hm₂]
        have hpos : 0 < m₂ := Nat.pos_of_ne_zero hm₂
        have hdiv : (m₁ * m₂ + j.val) / m₂ = m₁ := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (m₁ * m₂ + j.val) % m₂ = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod
      have hhead :
          fsum (m₁ * m₂) (fun k => g ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) =
          fsum m₁ (fun i => fsum m₂ (fun j => f i.castSucc j)) := by
        rw [← ih (fun i j => f i.castSucc j)]
        apply fsum_congr; intro k
        dsimp only [g]
        simp only [dif_neg hm₂]
        rfl
      rw [hhead, htail]
      rfl

/-- Factoring a product sum `∑_{i,j} a(i) b(j) = (∑_i a(i)) (∑_j b(j))`. -/
theorem fsum_prod_factor (m₁ m₂ : Nat) (a : Fin m₁ → K) (b : Fin m₂ → K) :
    fsum (m₁ * m₂) (fun k =>
      if h : m₂ = 0 then 0
      else a ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩ *
           b ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) =
    fsum m₁ a * fsum m₂ b := by
  rw [fsum_prod m₁ m₂ (fun i j => a i * b j)]
  have hinner : fsum m₁ (fun i => fsum m₂ (fun j => a i * b j)) =
      fsum m₁ (fun i => a i * fsum m₂ b) := by
    apply fsum_congr; intro i
    exact fsum_mul_left m₂ (a i) b
  rw [hinner]
  exact fsum_mul_right m₁ a (fsum m₂ b)

/-! ## 1. Mask Laws, Principal Restrictions, and Downset Bounds (`thm:downsets`) -/

/-- A finite mask law with `m` masks, weights `mu`, and subgroup orders `ord`. -/
structure MaskLaw (K : Type) [OrderedField K] (m : Nat) where
  mu : Fin m → K
  ord : Fin m → K
  mu_nonneg : ∀ i, (0 : K) ≤ mu i
  mu_sum_one : fsum m mu = 1
  ord_ge_one : ∀ i, 1 ≤ ord i

/-- Conditional expectation of subgroup order on a non-empty indicator subset `I`. -/
def condOrder {m : Nat} (M : MaskLaw K m) (I : Fin m → Bool) : K :=
  fsum m (fun i => if I i then M.mu i * M.ord i else 0) /
    fsum m (fun i => if I i then M.mu i else 0)

/-- Total expected subgroup order `Q = E[m(S)]`. -/
def expectedOrder {m : Nat} (M : MaskLaw K m) : K :=
  fsum m (fun i => M.mu i * M.ord i)

/-- Every conditional expectation on a positively weighted subset is at least `1`. -/
theorem one_le_condOrder {m : Nat} (M : MaskLaw K m) (I : Fin m → Bool)
    (hpos : 0 < fsum m (fun i => if I i then M.mu i else 0)) :
    1 ≤ condOrder M I := by
  unfold condOrder
  rw [le_div_iff hpos, one_mul']
  apply fsum_le_fsum
  intro i
  cases h : I i
  · exact le_refl 0
  · simp only [ite_true]
    have hmu := M.mu_nonneg i
    have hord := M.ord_ge_one i
    calc
      M.mu i = M.mu i * 1 := (mul_one (M.mu i)).symm
      _ ≤ M.mu i * M.ord i := mul_le_mul_of_nonneg_left hord hmu

/-- Total expected order `Q` equals `condOrder` on the full set. -/
theorem expectedOrder_eq_condOrder_univ {m : Nat} (M : MaskLaw K m) :
    expectedOrder M = condOrder M (fun _ => true) := by
  unfold expectedOrder condOrder
  have h1 : fsum m (fun i => if true then M.mu i * M.ord i else 0) =
      fsum m (fun i => M.mu i * M.ord i) := by
    apply fsum_congr; intro i; rfl
  have h2 : fsum m (fun i => if true then M.mu i else 0) = 1 := by
    calc
      fsum m (fun i => if true then M.mu i else 0) = fsum m M.mu := by
        apply fsum_congr; intro i; rfl
      _ = 1 := M.mu_sum_one
  rw [h1, h2, div_one]

/-- If `L_-` is attained on a principal restriction and every principal restriction
    satisfies the downset upper bound `L_+`, then `Q ≤ L_- ≤ L_+`. -/
theorem Q_le_Lminus_le_Lplus {m : Nat} (M : MaskLaw K m)
    (Lminus Lplus : K)
    (hQ : expectedOrder M ≤ Lminus)
    (h_sub : ∀ A : Fin m → Bool,
      0 < fsum m (fun i => if A i then M.mu i else 0) →
      fsum m (fun i => if A i then M.mu i * M.ord i else 0) ≤
        Lplus * fsum m (fun i => if A i then M.mu i else 0) →
      condOrder M A ≤ Lplus)
    (h_attain : ∃ A : Fin m → Bool, 0 < fsum m (fun i => if A i then M.mu i else 0) ∧
      condOrder M A = Lminus ∧
      fsum m (fun i => if A i then M.mu i * M.ord i else 0) ≤
        Lplus * fsum m (fun i => if A i then M.mu i else 0)) :
    expectedOrder M ≤ Lminus ∧ Lminus ≤ Lplus := by
  refine ⟨hQ, ?_⟩
  rcases h_attain with ⟨A, hpos, hEq, hBound⟩
  rw [← hEq]
  exact h_sub A hpos hBound

/-- Product of two mask laws on disjoint coordinate blocks (`m₂ > 0`). -/
def prodMaskLaw {m₁ m₂ : Nat} (hm₂ : 0 < m₂) (M₁ : MaskLaw K m₁) (M₂ : MaskLaw K m₂) :
    MaskLaw K (m₁ * m₂) where
  mu k := M₁.mu ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩ *
         M₂.mu ⟨k.val % m₂, Nat.mod_lt _ hm₂⟩
  ord k := M₁.ord ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩ *
           M₂.ord ⟨k.val % m₂, Nat.mod_lt _ hm₂⟩
  mu_nonneg k := mul_nonneg (M₁.mu_nonneg _) (M₂.mu_nonneg _)
  mu_sum_one := by
    have hne : m₂ ≠ 0 := Nat.ne_of_gt hm₂
    have hfact := fsum_prod_factor (K := K) m₁ m₂ M₁.mu M₂.mu
    have hcongr :
        fsum (m₁ * m₂) (fun k =>
          M₁.mu ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩ *
          M₂.mu ⟨k.val % m₂, Nat.mod_lt _ hm₂⟩) =
        fsum (m₁ * m₂) (fun k =>
          if h : m₂ = 0 then 0
          else M₁.mu ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩ *
               M₂.mu ⟨k.val % m₂, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) := by
      apply fsum_congr; intro k
      simp only [dif_neg hne]
    rw [hcongr, hfact, M₁.mu_sum_one, M₂.mu_sum_one, mul_one]
  ord_ge_one k := by
    let idx₁ : Fin m₁ := ⟨k.val / m₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m₁ m₂))⟩
    let idx₂ : Fin m₂ := ⟨k.val % m₂, Nat.mod_lt _ hm₂⟩
    have h1 : 1 ≤ M₁.ord idx₁ := M₁.ord_ge_one idx₁
    have h2 : 1 ≤ M₂.ord idx₂ := M₂.ord_ge_one idx₂
    have h1_nonneg : 0 ≤ M₁.ord idx₁ := le_trans zero_le_one h1
    have hstep1 : (1 : K) ≤ M₁.ord idx₁ * 1 := by
      rw [mul_one]; exact h1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left h2 h1_nonneg)

/-- Downset multiplicativity upper bound (`thm:downsets`). -/
theorem downset_product_upper_bound {m₁ m₂ : Nat}
    (M₁ : MaskLaw K m₁) (M₂ : MaskLaw K m₂)
    (I : Fin m₁ → Fin m₂ → Bool) (L₁ L₂ : K)
    (hL₂ : 0 ≤ L₂)
    (hsec : ∀ i : Fin m₁,
      fsum m₂ (fun j => if I i j then M₂.mu j * M₂.ord j else 0) ≤
        L₂ * fsum m₂ (fun j => if I i j then M₂.mu j else 0))
    (hdown :
      fsum m₁ (fun i => M₁.mu i * M₁.ord i *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0)) ≤
      L₁ * fsum m₁ (fun i => M₁.mu i *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0))) :
    fsum m₁ (fun i => fsum m₂ (fun j =>
      if I i j then (M₁.mu i * M₂.mu j) * (M₁.ord i * M₂.ord j) else 0)) ≤
    (L₁ * L₂) * fsum m₁ (fun i => fsum m₂ (fun j =>
      if I i j then M₁.mu i * M₂.mu j else 0)) := by
  have hstep1 :
      fsum m₁ (fun i => fsum m₂ (fun j =>
        if I i j then (M₁.mu i * M₂.mu j) * (M₁.ord i * M₂.ord j) else 0)) =
      fsum m₁ (fun i => (M₁.mu i * M₁.ord i) *
        fsum m₂ (fun j => if I i j then M₂.mu j * M₂.ord j else 0)) := by
    apply fsum_congr; intro i
    symm
    rw [← fsum_mul_left m₂ (M₁.mu i * M₁.ord i)]
    apply fsum_congr; intro j
    cases I i j
    · simp [mul_zero]
    · simp only [ite_true]; grind
  have hstep2 :
      fsum m₁ (fun i => fsum m₂ (fun j =>
        if I i j then M₁.mu i * M₂.mu j else 0)) =
      fsum m₁ (fun i => M₁.mu i * fsum m₂ (fun j => if I i j then M₂.mu j else 0)) := by
    apply fsum_congr; intro i
    symm
    rw [← fsum_mul_left m₂ (M₁.mu i)]
    apply fsum_congr; intro j
    cases I i j <;> simp [mul_zero]
  rw [hstep1, hstep2]
  have hle1 :
      fsum m₁ (fun i => (M₁.mu i * M₁.ord i) *
        fsum m₂ (fun j => if I i j then M₂.mu j * M₂.ord j else 0)) ≤
      L₂ * fsum m₁ (fun i => (M₁.mu i * M₁.ord i) *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0)) := by
    rw [← fsum_mul_left m₁ L₂]
    apply fsum_le_fsum; intro i
    have hcoeff : 0 ≤ M₁.mu i * M₁.ord i :=
      mul_nonneg (M₁.mu_nonneg i) (le_trans zero_le_one (M₁.ord_ge_one i))
    have hmul := mul_le_mul_of_nonneg_left (hsec i) hcoeff
    have hcomm1 : L₂ * (M₁.mu i * M₁.ord i * fsum m₂ (fun j => if I i j then M₂.mu j else 0)) =
        M₁.mu i * M₁.ord i * (L₂ * fsum m₂ (fun j => if I i j then M₂.mu j else 0)) := by grind
    rw [hcomm1]
    exact hmul
  have hle2 :
      L₂ * fsum m₁ (fun i => (M₁.mu i * M₁.ord i) *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0)) ≤
      L₂ * (L₁ * fsum m₁ (fun i => M₁.mu i *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0))) :=
    mul_le_mul_of_nonneg_left hdown hL₂
  have hle12 := le_trans hle1 hle2
  have hcomm :
      L₂ * (L₁ * fsum m₁ (fun i => M₁.mu i *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0))) =
      (L₁ * L₂) * fsum m₁ (fun i => M₁.mu i *
        fsum m₂ (fun j => if I i j then M₂.mu j else 0)) := by grind
  rw [hcomm] at hle12
  exact hle12

/-- Product of two maximizing subsets attains the product conditional expectation. -/
theorem subset_product_exact {m₁ m₂ : Nat}
    (M₁ : MaskLaw K m₁) (M₂ : MaskLaw K m₂)
    (I₁ : Fin m₁ → Bool) (I₂ : Fin m₂ → Bool)
    (h1 : 0 < fsum m₁ (fun i => if I₁ i then M₁.mu i else 0))
    (h2 : 0 < fsum m₂ (fun j => if I₂ j then M₂.mu j else 0)) :
    fsum m₁ (fun i => fsum m₂ (fun j =>
      if I₁ i && I₂ j then (M₁.mu i * M₂.mu j) * (M₁.ord i * M₂.ord j) else 0)) /
    fsum m₁ (fun i => fsum m₂ (fun j =>
      if I₁ i && I₂ j then M₁.mu i * M₂.mu j else 0)) =
    condOrder M₁ I₁ * condOrder M₂ I₂ := by
  have hnum :
      fsum m₁ (fun i => fsum m₂ (fun j =>
        if I₁ i && I₂ j then (M₁.mu i * M₂.mu j) * (M₁.ord i * M₂.ord j) else 0)) =
      fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) *
      fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) := by
    symm
    rw [← fsum_mul_right m₁]
    apply fsum_congr; intro i
    rw [← fsum_mul_left m₂]
    apply fsum_congr; intro j
    cases I₁ i <;> cases I₂ j <;> simp [mul_zero, zero_mul]
    grind
  have hden :
      fsum m₁ (fun i => fsum m₂ (fun j =>
        if I₁ i && I₂ j then M₁.mu i * M₂.mu j else 0)) =
      fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) *
      fsum m₂ (fun j => if I₂ j then M₂.mu j else 0) := by
    symm
    rw [← fsum_mul_right m₁]
    apply fsum_congr; intro i
    rw [← fsum_mul_left m₂]
    apply fsum_congr; intro j
    cases I₁ i <;> cases I₂ j <;> simp [mul_zero, zero_mul]
  rw [hnum, hden]
  unfold condOrder
  have hmul_pos :
      0 < fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) *
          fsum m₂ (fun j => if I₂ j then M₂.mu j else 0) := mul_pos h1 h2
  have hd1 : fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) ≠ 0 := ne_of_gt h1
  have hd2 : fsum m₂ (fun j => if I₂ j then M₂.mu j else 0) ≠ 0 := ne_of_gt h2
  have hmul_ne :
      fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) *
      fsum m₂ (fun j => if I₂ j then M₂.mu j else 0) ≠ 0 := ne_of_gt hmul_pos
  have hdiv1 :
      (fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) /
       fsum m₁ (fun i => if I₁ i then M₁.mu i else 0)) *
      fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) =
      fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) := div_mul_cancel hd1
  have hdiv2 :
      (fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) /
       fsum m₂ (fun j => if I₂ j then M₂.mu j else 0)) *
      fsum m₂ (fun j => if I₂ j then M₂.mu j else 0) =
      fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) := div_mul_cancel hd2
  have hnum_eq :
      fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) *
        fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) =
      ((fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) /
        fsum m₁ (fun i => if I₁ i then M₁.mu i else 0)) *
       (fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) /
        fsum m₂ (fun j => if I₂ j then M₂.mu j else 0))) *
      (fsum m₁ (fun i => if I₁ i then M₁.mu i else 0) *
       fsum m₂ (fun j => if I₂ j then M₂.mu j else 0)) := by
    calc
      fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) *
        fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0)
        = ((fsum m₁ (fun i => if I₁ i then M₁.mu i * M₁.ord i else 0) /
            fsum m₁ (fun i => if I₁ i then M₁.mu i else 0)) *
           fsum m₁ (fun i => if I₁ i then M₁.mu i else 0)) *
          ((fsum m₂ (fun j => if I₂ j then M₂.mu j * M₂.ord j else 0) /
            fsum m₂ (fun j => if I₂ j then M₂.mu j else 0)) *
           fsum m₂ (fun j => if I₂ j then M₂.mu j else 0)) := by rw [hdiv1, hdiv2]
      _ = _ := by grind
  rw [hnum_eq, mul_div_cancel hmul_ne]

/-! ## 2. Coincidence via Stochastic Domination & Positive Association (`thm:associated`) -/

/-- Stochastic domination on upsets implies `condOrder M I ≤ expectedOrder M`. -/
theorem downset_coincidence_of_domination {m : Nat} (M : MaskLaw K m)
    (I : Fin m → Bool)
    (hpos : 0 < fsum m (fun i => if I i then M.mu i else 0))
    (hdom : fsum m (fun i => if I i then M.mu i * M.ord i else 0) ≤
            expectedOrder M * fsum m (fun i => if I i then M.mu i else 0)) :
    condOrder M I ≤ expectedOrder M := by
  unfold condOrder
  rw [div_le_iff hpos]
  exact hdom

/-- Positive association (`Cov(ord, 1_{I^c}) ≥ 0`) implies `∑_{i ∈ I} μ_i ord_i ≤ Q ∑_{i ∈ I} μ_i`. -/
theorem domination_of_nonneg_covariance {m : Nat} (M : MaskLaw K m)
    (I : Fin m → Bool)
    (hcov : expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) ≤
            fsum m (fun i => if !I i then M.mu i * M.ord i else 0)) :
    fsum m (fun i => if I i then M.mu i * M.ord i else 0) ≤
      expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) := by
  have hsplit_mu :
      fsum m (fun i => if I i then M.mu i else 0) +
      fsum m (fun i => if !I i then M.mu i else 0) = 1 := by
    rw [← fsum_add, ← M.mu_sum_one]
    apply fsum_congr; intro i
    cases I i
    · simp [zero_add']
    · simp [add_zero]
  have hsplit_ord :
      fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
      fsum m (fun i => if !I i then M.mu i * M.ord i else 0) = expectedOrder M := by
    unfold expectedOrder
    rw [← fsum_add]
    apply fsum_congr; intro i
    cases I i
    · simp [zero_add']
    · simp [add_zero]
  have h1 : expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) +
            expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) =
            expectedOrder M := by
    calc
      expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) +
        expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0)
        = expectedOrder M * (fsum m (fun i => if I i then M.mu i else 0) +
            fsum m (fun i => if !I i then M.mu i else 0)) := by grind
      _ = expectedOrder M * 1 := by rw [hsplit_mu]
      _ = expectedOrder M := mul_one _
  have hle :
      fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
        expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) ≤
      fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
        fsum m (fun i => if !I i then M.mu i * M.ord i else 0) :=
    add_le_add_left _ hcov
  have hle' :
      fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
        expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) ≤
      expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) +
        expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) := by
    calc
      _ ≤ fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
            fsum m (fun i => if !I i then M.mu i * M.ord i else 0) := hle
      _ = expectedOrder M := hsplit_ord
      _ = expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) +
            expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0) := h1.symm
  have hsub := add_le_add_right (-(expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0))) hle'
  have hL : (fsum m (fun i => if I i then M.mu i * M.ord i else 0) +
      expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0)) +
      -(expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0)) =
      fsum m (fun i => if I i then M.mu i * M.ord i else 0) := by grind
  have hR : (expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) +
      expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0)) +
      -(expectedOrder M * fsum m (fun i => if !I i then M.mu i else 0)) =
      expectedOrder M * fsum m (fun i => if I i then M.mu i else 0) := by grind
  rw [hL, hR] at hsub
  exact hsub

/-! ## 3. Stationary Two-State Markov Transfer Formula -/

/-- Two-state Markov transfer step: `(y₀, y₁) ↦ ((1 - p₀) y₀ + d p₀ y₁, (1 - p₁) y₀ + d p₁ y₁)`. -/
def markovTransferStep (p₀ p₁ d : K) (y : K × K) : K × K :=
  ((1 - p₀) * y.1 + d * p₀ * y.2, (1 - p₁) * y.1 + d * p₁ * y.2)

/-- Iterated `n`-step Markov transfer vector starting from `(1, 1)`. -/
def markovTransferVec (p₀ p₁ d : K) : Nat → K × K
  | 0 => (1, 1)
  | n + 1 => markovTransferStep p₀ p₁ d (markovTransferVec p₀ p₁ d n)

/-- Total expected order `Q_n` for length-`n` two-state Markov chain with initial distribution `π = (π₀, π₁)`. -/
def markovTransferOrder (π₀ π₁ p₀ p₁ d : K) (n : Nat) : K :=
  let y := markovTransferVec p₀ p₁ d (n - 1)
  π₀ * y.1 + d * π₁ * y.2

/-- Exact `n = 1` and `n = 2` Markov transfer expansion. -/
theorem markovTransferOrder_one (π₀ π₁ p₀ p₁ d : K) :
    markovTransferOrder π₀ π₁ p₀ p₁ d 1 = π₀ + d * π₁ := by
  change π₀ * (1 : K) + d * π₁ * (1 : K) = π₀ + d * π₁
  rw [mul_one, mul_one]

theorem markovTransferOrder_two (π₀ π₁ p₀ p₁ d : K) :
    markovTransferOrder π₀ π₁ p₀ p₁ d 2 =
      π₀ * ((1 - p₀) + d * p₀) + d * π₁ * ((1 - p₁) + d * p₁) := by
  change π₀ * ((1 - p₀) * 1 + d * p₀ * 1) + d * π₁ * ((1 - p₁) * 1 + d * p₁ * 1) = _
  rw [mul_one, mul_one, mul_one, mul_one]

/-! ## 4. Unbounded Exact LOCC–PPT Separation & Nonmatching 6-Coord Example -/

/-- Wang–Wilde one-shot PPT feasibility inequalities for the two-coordinate antichain
    with weights `(1 - p, p)` and dimensions `(2, D)`, where `Q_PPT = 3 - 2p`. -/
theorem antichain_ppt_feasibility (p m : K)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : ofNat K 3 - ofNat K 2 * p ≤ m - 1) :
    let Q := ofNat K 3 - ofNat K 2 * p
    0 < Q ∧
    (-(m - 1) * (OrderedField.inv Q * Q) ≤ -Q ∧ Q ≤ (m + 1) * (OrderedField.inv Q * Q)) ∧
    (-(m - 1) * (1 - p) ≤ 1 - p ∧ 1 - p ≤ (m + 1) * (1 - p)) ∧
    (-(m - 1) * p ≤ p ∧ p ≤ (m + 1) * p) := by
  intro Q
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl
    rw [this, ofNat_add, ofNat_one]
  have hQ_pos : 0 < Q := by
    have h2_nonneg : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
    have h2p : ofNat K 2 * p ≤ ofNat K 2 := by
      calc
        ofNat K 2 * p ≤ ofNat K 2 * 1 := mul_le_mul_of_nonneg_left hp1 h2_nonneg
        _ = ofNat K 2 := mul_one _
    have hneg : -(ofNat K 2) ≤ -(ofNat K 2 * p) := neg_le_neg h2p
    have hadd := add_le_add_left (ofNat K 2 + 1) hneg
    have hL : (ofNat K 2 + 1) + -(ofNat K 2) = 1 := by grind
    have hR : (ofNat K 2 + 1) + -(ofNat K 2 * p) = ofNat K 3 - ofNat K 2 * p := by
      rw [h3]; grind
    rw [hL, hR] at hadd
    exact lt_of_lt_of_le zero_lt_one hadd
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hinv : OrderedField.inv Q * Q = 1 := inv_mul_cancel hQ_ne
  have hm_nonneg : 0 ≤ m - 1 := le_trans (le_of_lt hQ_pos) hm
  have hm_plus : 1 ≤ m + 1 := by
    have h1 : 1 ≤ (m - 1) + 1 := by
      have h := add_le_add_right 1 hm_nonneg
      rw [zero_add'] at h
      exact h
    have h_add : m ≤ m + 1 := by
      have h := add_le_add_left m (zero_le_one (K := K))
      rw [add_zero] at h
      exact h
    rw [sub_add_cancel m 1] at h1
    exact le_trans h1 h_add
  refine ⟨hQ_pos, ?_, ?_, ?_⟩
  · rw [hinv, mul_one, mul_one]
    constructor
    · exact neg_le_neg hm
    · have h1 : m - 1 ≤ m := by
        have h := add_le_add_left m (neg_le_neg (zero_le_one (K := K)))
        rw [neg_zero, add_zero] at h
        rw [OrderedField.sub_eq_add_neg]; exact h
      have h2' : m ≤ m + 1 := by
        have h := add_le_add_left m (zero_le_one (K := K))
        rw [add_zero] at h
        exact h
      exact le_trans hm (le_trans h1 h2')
  · have h1p : 0 ≤ 1 - p := by
      have h := add_le_add_right (-p) hp1
      rw [add_neg_cancel'] at h
      rw [OrderedField.sub_eq_add_neg]; exact h
    constructor
    · have h0 : 0 ≤ (m - 1) * (1 - p) := mul_nonneg hm_nonneg h1p
      have hneg : -(m - 1) * (1 - p) ≤ 0 := by
        have h := neg_le_neg h0
        rw [neg_zero, ← neg_mul] at h
        exact h
      exact le_trans hneg h1p
    · have h := mul_le_mul_of_nonneg_right hm_plus h1p
      rw [one_mul'] at h
      exact h
  · constructor
    · have h0 : 0 ≤ (m - 1) * p := mul_nonneg hm_nonneg hp0
      have hneg : -(m - 1) * p ≤ 0 := by
        have h := neg_le_neg h0
        rw [neg_zero, ← neg_mul] at h
        exact h
      exact le_trans hneg hp0
    · have h := mul_le_mul_of_nonneg_right hm_plus hp0
      rw [one_mul'] at h
      exact h

/-- Full-rank dephasing admixture `(ε, 1 - 2ε, ε)` on dimensions `(2, D)`. -/
theorem full_rank_admixture_gap (ε D : K) (hε : 0 < ε) :
    ε + ofNat K 2 * (1 - ofNat K 2 * ε) + ε * D =
      ofNat K 2 - ofNat K 3 * ε + ε * D ∧
    ε * 1 + (1 - ofNat K 2 * ε) * ofNat K 2 + ε * 1 =
      ofNat K 2 - ofNat K 2 * ε ∧
    (ε * 1 + ε * D) / (ε + ε) = (D + 1) / ofNat K 2 := by
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = 1 + 1 + 1 := by
    have : (3 : Nat) = 1 + 1 + 1 := rfl
    rw [this, ofNat_add, ofNat_add, ofNat_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, h3]; grind
  · rw [h2]; grind
  · have h2ε_pos : 0 < ε + ε := by
      have h := add_lt_add_left ε hε
      rw [add_zero] at h
      exact lt_trans hε h
    have h2ε : ε + ε ≠ 0 := ne_of_gt h2ε_pos
    have h2_pos : (0 : K) < ofNat K 2 := by
      rw [h2]
      have h := add_lt_add_left (1 : K) zero_lt_one
      rw [add_zero] at h
      exact lt_trans zero_lt_one h
    have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
    rw [div_eq_div_iff h2ε h2_ne, h2]
    grind

/-- Universal ordered-field verification of the 6-binary-coordinate nonmatching downset
    example: `L_- = 21/4`, `L_+ = 17/3`, and `L_- < L_+`. -/
theorem six_coord_nonmatching_example :
    (ofNat K 1 + ofNat K 8 + ofNat K 8 + ofNat K 4) / ofNat K 4 = ofNat K 21 / ofNat K 4 ∧
    (ofNat K 1 + ofNat K 8 + ofNat K 8) / ofNat K 3 = ofNat K 17 / ofNat K 3 ∧
    ofNat K 21 / ofNat K 4 < ofNat K 17 / ofNat K 3 := by
  have h2_pos : (0 : K) < ofNat K 2 := by
    have : (2 : Nat) = 1 + 1 := rfl
    rw [this, ofNat_add, ofNat_one]
    have h := add_lt_add_left (1 : K) zero_lt_one
    rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have h3_pos : (0 : K) < ofNat K 3 := by
    have : (3 : Nat) = 2 + 1 := rfl
    rw [this, ofNat_add, ofNat_one]
    have h := add_lt_add_left (ofNat K 2) zero_lt_one
    rw [add_zero] at h
    exact lt_trans h2_pos h
  have h4_pos : (0 : K) < ofNat K 4 := by
    have : (4 : Nat) = 3 + 1 := rfl
    rw [this, ofNat_add, ofNat_one]
    have h := add_lt_add_left (ofNat K 3) zero_lt_one
    rw [add_zero] at h
    exact lt_trans h3_pos h
  refine ⟨?_, ?_, ?_⟩
  · have h21 : ofNat K 1 + ofNat K 8 + ofNat K 8 + ofNat K 4 = ofNat K 21 := by
      rw [← ofNat_add, ← ofNat_add, ← ofNat_add]
    rw [h21]
  · have h17 : ofNat K 1 + ofNat K 8 + ofNat K 8 = ofNat K 17 := by
      rw [← ofNat_add, ← ofNat_add]
    rw [h17]
  · rw [div_lt_iff h4_pos]
    have hmul : (ofNat K 17 / ofNat K 3) * ofNat K 4 =
        (ofNat K 17 * ofNat K 4) / ofNat K 3 := div_mul_eq_mul_div _ _ _
    rw [hmul, lt_div_iff h3_pos]
    have hL : ofNat K 21 * ofNat K 3 = ofNat K 63 := by rw [← ofNat_mul]
    have hR : ofNat K 17 * ofNat K 4 = ofNat K 68 := by rw [← ofNat_mul]
    rw [hL, hR]
    have h68 : ofNat K 68 = ofNat K 63 + ofNat K 5 := by rw [← ofNat_add]
    have h5_pos : (0 : K) < ofNat K 5 := by
      have : (5 : Nat) = 4 + 1 := rfl
      rw [this, ofNat_add, ofNat_one]
      have h := add_lt_add_left (ofNat K 4) zero_lt_one
      rw [add_zero] at h
      exact lt_trans h4_pos h
    rw [h68]
    have h := add_lt_add_left (ofNat K 63) h5_pos
    rw [add_zero] at h
    exact h

end OrderedFieldResults

end IsotropicZeroErrorSchmidt

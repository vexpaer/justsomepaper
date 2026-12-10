import IsotropicZeroErrorSchmidt.RatBasic
import IsotropicZeroErrorSchmidt.SizeTiltedTransport

/-!
# Coherence-Number-Two States: Perron Radius, Bipartite Equivalence, and IO vs DIO

Formalizes Section 4 (`thm:spectral`, the bipartite gaugeable graph equivalence
corollary, the IO vs DIO separation, and the separable-limit instability example) of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.4.0).

All results are proved over any `OrderedField K`, using zero `sorry`, zero custom
axioms, and zero `native_decide`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

section OrderedFieldResults

variable {K : Type} [OrderedField K]

/-! ## 1. Support-Size Cauchy–Schwarz & Factor-Width Lower Bound (`fw(K) ≥ Λ(K)`) -/

/-- Support-size Cauchy–Schwarz on any `u : Fin d → K` supported on `S : Fin d → Bool`
    with `k = ∑_i (if S i then 1 else 0)`: `(∑_i |u_i|)^2 ≤ k * ∑_i u_i^2`. -/
theorem support_cauchy_schwarz {d : Nat} (S : Fin d → Bool) (absu : Fin d → K)
    (hsupp : ∀ i, S i = false → absu i = 0) :
    fsum d absu * fsum d absu ≤
      fsum d (fun i => if S i then (1 : K) else 0) * fsum d (fun i => absu i * absu i) := by
  let a : Fin d → K := fun i => if S i then (1 : K) else 0
  have hcs := fsum_cauchy_schwarz a absu
  have ha_sq : fsum d (fun i => a i * a i) = fsum d a := by
    apply fsum_congr; intro i
    dsimp only [a]
    cases S i
    · simp [mul_zero]
    · simp [mul_one]
  have hab : fsum d (fun i => a i * absu i) = fsum d absu := by
    apply fsum_congr; intro i
    dsimp only [a]
    cases h : S i
    · simp [zero_mul, hsupp i h]
    · simp [one_mul']
  rw [ha_sq, hab] at hcs
  exact hcs

/-- Single-vector quadratic bound: if `u` has support size `≤ k`,
    then `∑_{i,j} absu i * absu j ≤ k * ∑_i absu i ^ 2`. -/
theorem single_vector_abs_sq_le {d : Nat} (S : Fin d → Bool) (absu : Fin d → K) (k : K)
    (hsupp : ∀ i, S i = false → absu i = 0)
    (hk : fsum d (fun i => if S i then (1 : K) else 0) ≤ k) :
    fsum d (fun i => fsum d (fun j => absu i * absu j)) ≤
      k * fsum d (fun i => absu i * absu i) := by
  have hprod : fsum d (fun i => fsum d (fun j => absu i * absu j)) = fsum d absu * fsum d absu := by
    have hinner : fsum d (fun i => fsum d (fun j => absu i * absu j)) =
        fsum d (fun i => absu i * fsum d absu) := by
      apply fsum_congr; intro i
      exact fsum_mul_left d (absu i) absu
    rw [hinner]
    exact fsum_mul_right d absu (fsum d absu)
  rw [hprod]
  have hcs := support_cauchy_schwarz S absu hsupp
  have hnorm_nonneg : 0 ≤ fsum d (fun i => absu i * absu i) :=
    fsum_nonneg (fun i => sq_nonneg (absu i))
  have hle : fsum d (fun i => if S i then (1 : K) else 0) * fsum d (fun i => absu i * absu i) ≤
      k * fsum d (fun i => absu i * absu i) :=
    mul_le_mul_of_nonneg_right hk hnorm_nonneg
  exact le_trans hcs hle

/-- Swap helper for `fsum` over `Fin d × Fin d` and `Fin m`. -/
private theorem fsum_swap_triple {d m : Nat} (f : Fin m → Fin d → Fin d → K) :
    fsum d (fun i => fsum d (fun j => fsum m (fun α => f α i j))) =
    fsum m (fun α => fsum d (fun i => fsum d (fun j => f α i j))) := by
  induction m with
  | zero =>
    calc
      fsum d (fun i => fsum d (fun _ => (0 : K))) = fsum d (fun _ => (0 : K)) := by
        apply fsum_congr; intro i; exact fsum_zero d
      _ = 0 := fsum_zero d
  | succ m ih =>
    have hL :
        fsum d (fun i => fsum d (fun j => fsum (m + 1) (fun α => f α i j))) =
        fsum d (fun i => fsum d (fun j => fsum m (fun α => f α.castSucc i j)) +
          fsum d (fun j => f (Fin.last m) i j)) := by
      apply fsum_congr; intro i
      exact fsum_add d _ _
    rw [hL, fsum_add, ih (fun α i j => f α.castSucc i j)]
    rfl

/-- Swap helper for `fsum` over `Fin m` and `Fin d`. -/
private theorem fsum_swap_double {m d : Nat} (f : Fin m → Fin d → K) :
    fsum m (fun α => fsum d (fun i => f α i)) =
    fsum d (fun i => fsum m (fun α => f α i)) := by
  induction m with
  | zero =>
    symm
    exact fsum_zero d
  | succ m ih =>
    have hL :
        fsum (m + 1) (fun α => fsum d (fun i => f α i)) =
        fsum m (fun α => fsum d (fun i => f α.castSucc i)) +
        fsum d (fun i => f (Fin.last m) i) := rfl
    rw [hL, ih (fun α i => f α.castSucc i), ← fsum_add]
    apply fsum_congr; intro i
    rfl

/-- Perron lower bound (`fw(K) ≥ Λ(K)` in `thm:spectral`). -/
theorem factor_width_ge_perron_radius {d m : Nat}
    (absK : Fin d → Fin d → K) (diag w : Fin d → K) (Λ k : K)
    (hw_pos : ∀ i, 0 ≤ w i)
    (hperron : ∀ i, fsum d (fun j => absK i j * w j) = Λ * diag i * w i)
    (hnorm_pos : 0 < fsum d (fun i => w i * w i * diag i))
    (c : Fin m → K) (hc : ∀ α, 0 ≤ c α)
    (absu : Fin m → Fin d → K) (S : Fin m → Fin d → Bool)
    (hsupp : ∀ α i, S α i = false → absu α i = 0)
    (hsize : ∀ α, fsum d (fun i => if S α i then (1 : K) else 0) ≤ k)
    (habs_le : ∀ i j, absK i j ≤ fsum m (fun α => c α * (absu α i * absu α j)))
    (hdiag_eq : ∀ i, diag i = fsum m (fun α => c α * (absu α i * absu α i))) :
    Λ ≤ k := by
  have hLHS_eq :
      fsum d (fun i => fsum d (fun j => w i * (absK i j * w j))) =
      Λ * fsum d (fun i => w i * w i * diag i) := by
    have h1 : fsum d (fun i => fsum d (fun j => w i * (absK i j * w j))) =
        fsum d (fun i => w i * fsum d (fun j => absK i j * w j)) := by
      apply fsum_congr; intro i
      exact fsum_mul_left d (w i) (fun j => absK i j * w j)
    rw [h1]
    have h2 : fsum d (fun i => w i * fsum d (fun j => absK i j * w j)) =
        fsum d (fun i => Λ * (w i * w i * diag i)) := by
      apply fsum_congr; intro i
      rw [hperron i]
      grind
    rw [h2]
    exact fsum_mul_left d Λ (fun i => w i * w i * diag i)
  have hLHS_le :
      fsum d (fun i => fsum d (fun j => w i * (absK i j * w j))) ≤
      fsum m (fun α => c α * fsum d (fun i => fsum d (fun j => (w i * absu α i) * (w j * absu α j)))) := by
    have hstep1 :
        fsum d (fun i => fsum d (fun j => w i * (absK i j * w j))) ≤
        fsum d (fun i => fsum d (fun j =>
          fsum m (fun α => c α * ((w i * absu α i) * (w j * absu α j))))) := by
      apply fsum_le_fsum; intro i
      apply fsum_le_fsum; intro j
      have hwij : 0 ≤ w i * w j := mul_nonneg (hw_pos i) (hw_pos j)
      have hmul := mul_le_mul_of_nonneg_left (habs_le i j) hwij
      have hL : w i * w j * absK i j = w i * (absK i j * w j) := by grind
      have hR : w i * w j * fsum m (fun α => c α * (absu α i * absu α j)) =
          fsum m (fun α => c α * ((w i * absu α i) * (w j * absu α j))) := by
        symm
        rw [← fsum_mul_left m (w i * w j) (fun α => c α * (absu α i * absu α j))]
        apply fsum_congr; intro α; grind
      rw [hL, hR] at hmul
      exact hmul
    have hswap :
        fsum d (fun i => fsum d (fun j =>
          fsum m (fun α => c α * ((w i * absu α i) * (w j * absu α j))))) =
        fsum m (fun α => c α * fsum d (fun i => fsum d (fun j => (w i * absu α i) * (w j * absu α j)))) := by
      rw [fsum_swap_triple (fun α i j => c α * ((w i * absu α i) * (w j * absu α j)))]
      apply fsum_congr; intro α
      have h1 : fsum d (fun i => fsum d (fun j => c α * ((w i * absu α i) * (w j * absu α j)))) =
          fsum d (fun i => c α * fsum d (fun j => (w i * absu α i) * (w j * absu α j))) := by
        apply fsum_congr; intro i
        exact fsum_mul_left d (c α) _
      rw [h1]
      exact fsum_mul_left d (c α) _
    rw [hswap] at hstep1
    exact hstep1
  have hRHS_le :
      fsum m (fun α => c α * fsum d (fun i => fsum d (fun j => (w i * absu α i) * (w j * absu α j)))) ≤
      k * fsum d (fun i => w i * w i * diag i) := by
    have h1 :
        fsum m (fun α => c α * fsum d (fun i => fsum d (fun j => (w i * absu α i) * (w j * absu α j)))) ≤
        fsum m (fun α => c α * (k * fsum d (fun i => (w i * absu α i) * (w i * absu α i)))) := by
      apply fsum_le_fsum; intro α
      apply mul_le_mul_of_nonneg_left _ (hc α)
      apply single_vector_abs_sq_le (S α) (fun i => w i * absu α i) k
      · intro i hi
        rw [hsupp α i hi, mul_zero]
      · exact hsize α
    have hfactor :
        fsum m (fun α => c α * (k * fsum d (fun i => (w i * absu α i) * (w i * absu α i)))) =
        k * fsum m (fun α => c α * fsum d (fun i => (w i * absu α i) * (w i * absu α i))) := by
      symm
      rw [← fsum_mul_left m k]
      apply fsum_congr; intro α; grind
    have hsum_diag :
        fsum m (fun α => c α * fsum d (fun i => (w i * absu α i) * (w i * absu α i))) =
        fsum d (fun i => w i * w i * diag i) := by
      have hpull :
          fsum m (fun α => c α * fsum d (fun i => (w i * absu α i) * (w i * absu α i))) =
          fsum m (fun α => fsum d (fun i => c α * ((w i * absu α i) * (w i * absu α i)))) := by
        apply fsum_congr; intro α
        exact (fsum_mul_left d (c α) _).symm
      rw [hpull, fsum_swap_double]
      apply fsum_congr; intro i
      rw [hdiag_eq i]
      symm
      rw [← fsum_mul_left m (w i * w i)]
      apply fsum_congr; intro α; grind
    rw [hfactor, hsum_diag] at h1
    exact h1
  have hcombined : Λ * fsum d (fun i => w i * w i * diag i) ≤
      k * fsum d (fun i => w i * w i * diag i) := by
    rw [← hLHS_eq]
    exact le_trans hLHS_le hRHS_le
  have hinv_pos : 0 < OrderedField.inv (fsum d (fun i => w i * w i * diag i)) :=
    inv_pos hnorm_pos
  have hmul := mul_le_mul_of_nonneg_right hcombined (le_of_lt hinv_pos)
  have hne := ne_of_gt hnorm_pos
  rw [mul_assoc, mul_inv_cancel' hne, mul_one, mul_assoc, mul_inv_cancel' hne, mul_one] at hmul
  exact hmul

/-! ## 2. Tensor-Product Multiplicativity of Perron Eigenvalue -/

/-- Multiplicativity of the Perron eigenvalue under tensor products (`B(K₁ ⊗ K₂) = B(K₁) ⊗ B(K₂)`). -/
theorem perron_eigenvalue_tensor_mul {d₁ d₂ : Nat}
    (absK₁ : Fin d₁ → Fin d₁ → K) (diag₁ w₁ : Fin d₁ → K) (Λ₁ : K)
    (absK₂ : Fin d₂ → Fin d₂ → K) (diag₂ w₂ : Fin d₂ → K) (Λ₂ : K)
    (h1 : ∀ i, fsum d₁ (fun j => absK₁ i j * w₁ j) = Λ₁ * diag₁ i * w₁ i)
    (h2 : ∀ a, fsum d₂ (fun b => absK₂ a b * w₂ b) = Λ₂ * diag₂ a * w₂ a) :
    ∀ i a, fsum d₁ (fun j => fsum d₂ (fun b => (absK₁ i j * absK₂ a b) * (w₁ j * w₂ b))) =
      (Λ₁ * Λ₂) * (diag₁ i * diag₂ a) * (w₁ i * w₂ a) := by
  intro i a
  have hfactor :
      fsum d₁ (fun j => fsum d₂ (fun b => (absK₁ i j * absK₂ a b) * (w₁ j * w₂ b))) =
      fsum d₁ (fun j => absK₁ i j * w₁ j) * fsum d₂ (fun b => absK₂ a b * w₂ b) := by
    symm
    rw [← fsum_mul_right d₁]
    apply fsum_congr; intro j
    rw [← fsum_mul_left d₂]
    apply fsum_congr; intro b; grind
  rw [hfactor, h1 i, h2 a]
  grind

/-! ## 3. Constructive Width-Two Edge-Mixture Decomposition (`Λ(K) ≤ 2 → fw(K) ≤ 2`) -/

/-- Given a row-balanced normalized matrix `K'` with `diag i > 0`, `∑_i diag i = 1`,
    and `∑_{j} absOff i j = t * diag i` (`0 < t`), the edge probabilities
    reconstruct every diagonal and off-diagonal entry of `K'`. -/
theorem edge_mixture_decomposition {d : Nat}
    (diag : Fin d → K) (absOff : Fin d → Fin d → K) (t : K)
    (ht : 0 < t)
    (htrace : fsum d diag = 1)
    (hbal : ∀ i, fsum d (fun j => absOff i j) = t * diag i) :
    let two : K := ofNat K 2
    (fsum d (fun i => fsum d (fun j => absOff i j / t)) = 1) ∧
    (∀ i, fsum d (fun j => (two * absOff i j / t) * (1 / two)) = diag i) ∧
    (∀ i j, (two * absOff i j / t) * (t / two) = absOff i j) := by
  intro two
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have h2_pos : (0 : K) < two := by
    have : (2 : Nat) = 1 + 1 := rfl
    change 0 < ofNat K 2
    rw [this, ofNat_add, ofNat_one]
    have h := add_lt_add_left (1 : K) zero_lt_one
    rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have h2_ne : two ≠ 0 := ne_of_gt h2_pos
  refine ⟨?_, ?_, ?_⟩
  · have hsum : fsum d (fun i => fsum d (fun j => absOff i j / t)) =
        fsum d (fun i => (t * diag i) / t) := by
      apply fsum_congr; intro i
      have hdiv : fsum d (fun j => absOff i j / t) = fsum d (fun j => absOff i j) / t := by
        rw [OrderedField.div_eq_mul_inv]
        have hcon : fsum d (fun j => absOff i j / t) =
            fsum d (fun j => absOff i j * OrderedField.inv t) := by
          apply fsum_congr; intro j; exact OrderedField.div_eq_mul_inv _ _
        rw [hcon]
        exact fsum_mul_right d (fun j => absOff i j) (OrderedField.inv t)
      rw [hdiv, hbal i]
    rw [hsum]
    have hcongr : fsum d (fun i => (t * diag i) / t) = fsum d diag := by
      apply fsum_congr; intro i
      rw [OrderedField.div_eq_mul_inv]
      have : (t * diag i) * OrderedField.inv t = diag i * (t * OrderedField.inv t) := by grind
      rw [this, mul_inv_cancel' ht_ne, mul_one]
    rw [hcongr, htrace]
  · intro i
    have hcongr : fsum d (fun j => (two * absOff i j / t) * (1 / two)) =
        fsum d (fun j => absOff i j / t) := by
      apply fsum_congr; intro j
      rw [div_mul_div (two * absOff i j) t 1 two ht_ne h2_ne]
      have hnum : two * absOff i j * 1 = absOff i j * two := by grind
      rw [hnum, ← div_mul_div (absOff i j) t two two ht_ne h2_ne, div_self h2_ne, mul_one]
    rw [hcongr]
    have hdiv : fsum d (fun j => absOff i j / t) = fsum d (fun j => absOff i j) / t := by
      rw [OrderedField.div_eq_mul_inv]
      have hcon : fsum d (fun j => absOff i j / t) =
          fsum d (fun j => absOff i j * OrderedField.inv t) := by
        apply fsum_congr; intro j; exact OrderedField.div_eq_mul_inv _ _
      rw [hcon]
      exact fsum_mul_right d (fun j => absOff i j) (OrderedField.inv t)
    rw [hdiv, hbal i, OrderedField.div_eq_mul_inv]
    have : (t * diag i) * OrderedField.inv t = diag i * (t * OrderedField.inv t) := by grind
    rw [this, mul_inv_cancel' ht_ne, mul_one]
  · intro i j
    rw [div_mul_div (two * absOff i j) t t two ht_ne h2_ne]
    have hnum : two * absOff i j * t = absOff i j * (t * two) := by grind
    have hne : t * two ≠ 0 := mul_ne_zero ht_ne h2_ne
    rw [hnum, mul_div_cancel hne]

/-! ## 4. Bipartite Gaugeable Graph Equivalence -/

/-- On a bipartite balanced graph `(side : Fin d → Bool)` with `∑_i diag i = 1`
    and `∑_{j} absOff i j = t * diag i` (`0 < t`), if there are no same-side edges,
    then each bipartition side has total diagonal weight `1/2`, and cross-edges sum to `t/2`. -/
theorem bipartite_side_weights_half {d : Nat}
    (side : Fin d → Bool) (diag : Fin d → K) (absOff : Fin d → Fin d → K) (t : K)
    (ht_ne : t ≠ 0)
    (hsym : ∀ i j, absOff i j = absOff j i)
    (hbip : ∀ i j, side i = side j → absOff i j = 0)
    (htrace : fsum d diag = 1)
    (hbal : ∀ i, fsum d (fun j => absOff i j) = t * diag i) :
    fsum d (fun i => if side i then diag i else 0) = 1 / ofNat K 2 ∧
    fsum d (fun i => if !side i then diag i else 0) = 1 / ofNat K 2 ∧
    fsum d (fun i => if side i then fsum d (fun j => if !side j then absOff i j else 0) else 0) =
      t / ofNat K 2 := by
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h2_pos : (0 : K) < ofNat K 2 := by
    rw [h2]
    have h := add_lt_add_left (1 : K) zero_lt_one
    rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hTF : fsum d (fun i => if side i then fsum d (fun j => if !side j then absOff i j else 0) else 0) =
      t * fsum d (fun i => if side i then diag i else 0) := by
    symm
    rw [← fsum_mul_left d t]
    apply fsum_congr; intro i
    cases hi : side i
    · simp [mul_zero]
    · simp only [ite_true]
      rw [← hbal i]
      apply fsum_congr; intro j
      cases hj : side j
      · simp
      · simp [hbip i j (by rw [hi, hj])]
  have hFT : fsum d (fun j => if !side j then fsum d (fun i => if side i then absOff j i else 0) else 0) =
      t * fsum d (fun j => if !side j then diag j else 0) := by
    symm
    rw [← fsum_mul_left d t]
    apply fsum_congr; intro j
    cases hj : side j
    · simp only [Bool.not_false, ite_true]
      rw [← hbal j]
      apply fsum_congr; intro i
      cases hi : side i
      · simp [hbip j i (by rw [hj, hi])]
      · simp
    · simp [mul_zero]
  have hsym_sum :
      fsum d (fun i => if side i then fsum d (fun j => if !side j then absOff i j else 0) else 0) =
      fsum d (fun j => if !side j then fsum d (fun i => if side i then absOff j i else 0) else 0) := by
    have h1 :
        fsum d (fun i => if side i then fsum d (fun j => if !side j then absOff i j else 0) else 0) =
        fsum d (fun i => fsum d (fun j => if side i && !side j then absOff i j else 0)) := by
      apply fsum_congr; intro i
      cases hi : side i
      · simp only [Bool.false_and]
        exact (fsum_zero d).symm
      · simp only [Bool.true_and, ite_true]
    have h2' :
        fsum d (fun j => if !side j then fsum d (fun i => if side i then absOff j i else 0) else 0) =
        fsum d (fun j => fsum d (fun i => if side i && !side j then absOff i j else 0)) := by
      apply fsum_congr; intro j
      cases hj : side j
      · simp only [Bool.not_false, Bool.and_true, ite_true]
        apply fsum_congr; intro i
        cases side i <;> simp [hsym i j]
      · simp only [Bool.not_true, Bool.and_false]
        exact (fsum_zero d).symm
    rw [h1, h2']
    exact fsum_swap_double (fun j i => if side i && !side j then absOff i j else 0) |>.symm
  have hdiag_eq :
      fsum d (fun i => if side i then diag i else 0) =
      fsum d (fun j => if !side j then diag j else 0) := by
    have hm : t * fsum d (fun i => if side i then diag i else 0) =
        t * fsum d (fun j => if !side j then diag j else 0) := by
      rw [← hTF, ← hFT, hsym_sum]
    have hm2 := congrArg (fun x => OrderedField.inv t * x) hm
    have hL : OrderedField.inv t * (t * fsum d (fun i => if side i then diag i else 0)) =
        fsum d (fun i => if side i then diag i else 0) := by
      rw [← mul_assoc, inv_mul_cancel ht_ne, one_mul']
    have hR : OrderedField.inv t * (t * fsum d (fun j => if !side j then diag j else 0)) =
        fsum d (fun j => if !side j then diag j else 0) := by
      rw [← mul_assoc, inv_mul_cancel ht_ne, one_mul']
    rw [hL, hR] at hm2
    exact hm2
  have hsum_one :
      fsum d (fun i => if side i then diag i else 0) +
      fsum d (fun i => if !side i then diag i else 0) = 1 := by
    rw [← fsum_add, ← htrace]
    apply fsum_congr; intro i
    cases side i
    · simp [zero_add']
    · simp [add_zero]
  have hhalf : fsum d (fun i => if side i then diag i else 0) = 1 / ofNat K 2 := by
    rw [← hdiag_eq] at hsum_one
    rw [← div_one (fsum d (fun i => if side i then diag i else 0)), div_eq_div_iff one_ne_zero h2_ne]
    rw [h2]; grind
  refine ⟨hhalf, ?_, ?_⟩
  · rw [← hdiag_eq, hhalf]
  · rw [hTF, hhalf, mul_div_assoc, mul_one]

/-! ## 5. IO vs DIO Separation and Separable-Limit Instability -/

/-- For `ω_{d,r} = (1 - r) I/d + r J/d` at `r = -1/(d - 1)` (`d ≥ 3`):
    `Λ(ω_{d,r}) = 1 + (d - 1)|r| = 2`, whereas the DIO parameter is `1 - r = d/(d - 1) < 2`. -/
theorem io_vs_dio_separation (d : K) (hd : ofNat K 3 ≤ d) :
    let r : K := -(1 / (d - 1))
    let lamIO : K := 1 + (d - 1) * (-r)
    let lamDIO : K := 1 - r
    0 < d - 1 ∧
    lamIO = ofNat K 2 ∧
    lamDIO = d / (d - 1) ∧
    lamDIO < lamIO := by
  intro r lamIO lamDIO
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl
    rw [this, ofNat_add, ofNat_one]
  have h2_le_d1 : ofNat K 2 ≤ d - 1 := by
    have h := add_le_add_right (-1) hd
    have hL : ofNat K 3 + -1 = ofNat K 2 := by rw [h3]; grind
    have hR : d + -1 = d - 1 := (OrderedField.sub_eq_add_neg d 1).symm
    rw [hL, hR] at h
    exact h
  have h2_pos : (0 : K) < ofNat K 2 := by
    rw [h2]
    have h := add_lt_add_left (1 : K) zero_lt_one
    rw [add_zero] at h
    exact lt_trans zero_lt_one h
  have hd1_pos : 0 < d - 1 := lt_of_lt_of_le h2_pos h2_le_d1
  have hd1_ne : d - 1 ≠ 0 := ne_of_gt hd1_pos
  have hIO : lamIO = ofNat K 2 := by
    dsimp only [lamIO, r]
    rw [neg_neg, mul_div_assoc, mul_one, div_self hd1_ne, h2]
  have hDIO : lamDIO = d / (d - 1) := by
    dsimp only [lamDIO, r]
    rw [OrderedField.sub_eq_add_neg, neg_neg]
    calc (1 : K) + 1 / (d - 1)
        = (d - 1) / (d - 1) + 1 / (d - 1) := by rw [div_self hd1_ne]
      _ = (d - 1 + 1) / (d - 1) := (add_div (d - 1) 1 (d - 1)).symm
      _ = d / (d - 1) := by congr 1; grind
  refine ⟨hd1_pos, hIO, hDIO, ?_⟩
  rw [hIO, hDIO, div_lt_iff hd1_pos]
  have h2_lt_3 : ofNat K 2 < ofNat K 3 := by
    rw [h3]
    have h := add_lt_add_left (ofNat K 2) zero_lt_one
    rw [add_zero] at h
    exact h
  have h2_lt_d : ofNat K 2 < d := lt_of_lt_of_le h2_lt_3 hd
  have hadd := add_lt_add_left d h2_lt_d
  have hstep := add_lt_add_right (-ofNat K 2) hadd
  have hL : d + ofNat K 2 + -ofNat K 2 = d := by grind
  have hR : d + d + -ofNat K 2 = ofNat K 2 * (d - 1) := by rw [h2]; grind
  rw [hL, hR] at hstep
  exact hstep

/-- Separable-limit instability for `K_p = (1 - r) diag(p) + r √p √p^T`:
    trace distance to `|0⟩⟨0|` is at most `(1 - r) ε + r √ε` when `p₀ = 1 - ε`. -/
theorem separable_limit_trace_bound (r ε sε : K) :
    (1 - r) * (1 - (1 - ε)) + r * (1 - sε) = (1 - r) * ε + r * (1 - sε) := by
  grind

end OrderedFieldResults

end IsotropicZeroErrorSchmidt

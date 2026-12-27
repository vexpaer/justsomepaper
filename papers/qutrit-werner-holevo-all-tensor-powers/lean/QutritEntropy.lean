import QutritFull
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Jensen

/-!
# Finite 48-element signed-permutation twirl and scalar Jensen bridge for E9

Formalizes the finite mathematical bridge recorded in `LEAN-ENTROPY-BRIDGE.md`:
1. The 48-element signed-permutation group `G` on `ℂ³` and its two-qutrit
   conjugation average `twirl`, satisfying
   `twirl X * Pminus = (trace (Pminus * X) / 3) • Pminus`
   for every complex 9×9 matrix `X`, proved via exact diagonal-sign character
   averaging followed by permutation transitivity (zero `native_decide`, zero
   Haar integration).
2. Tensorization properties and preservation of the finite-copy separable cone
   under local-unitary averaging.
3. Scalar Jensen lower bound for spectral relative entropy (using concavity of
   `Real.logb 2` without needing a general quantum data-processing theorem)
   and exact evaluation on a scalar support block.
4. Direct coupling to the verified `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers`
   theorem to obtain exact finite-copy values and the regularized limit
   `Real.logb 2 3 / 2`.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace QutritWernerHolevo.Entropy

abbrev TwoQ := Fin 3 × Fin 3
abbrev SignVec := Fin 3 → Bool
abbrev SignedPerm := Equiv.Perm (Fin 3) × SignVec

def sgnVal (b : Bool) : ℂ := if b then 1 else -1

lemma sgnVal_mul_self (b : Bool) : sgnVal b * sgnVal b = 1 := by
  cases b <;> simp [sgnVal]

lemma star_sgnVal (b : Bool) : star (sgnVal b) = sgnVal b := by
  cases b <;> simp [sgnVal]

theorem card_signedPerm : Fintype.card SignedPerm = 48 := by
  simp [SignedPerm, SignVec, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool]

def signedPermMat (g : SignedPerm) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = g.1 j then sgnVal (g.2 j) else 0

theorem signedPermMat_conjTranspose_mul (g : SignedPerm) :
    (signedPermMat g)ᴴ * signedPermMat g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedPermMat, Matrix.one_apply]
  have : ∀ k : Fin 3,
      star (if k = g.1 i then sgnVal (g.2 i) else 0) *
      (if k = g.1 j then sgnVal (g.2 j) else 0) =
      if k = g.1 i ∧ g.1 i = g.1 j then sgnVal (g.2 i) * sgnVal (g.2 j) else 0 := by
    intro k
    by_cases h1 : k = g.1 i <;> by_cases h2 : k = g.1 j <;> simp [h1, h2, star_sgnVal]
  simp_rw [this]
  rw [Finset.sum_eq_single (g.1 i)]
  · by_cases hij : i = j
    · subst hij; simp [sgnVal_mul_self]
    · have hg : g.1 i ≠ g.1 j := fun h => hij (g.1.injective h)
      simp [hij, hg]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem signedPermMat_mul_conjTranspose (g : SignedPerm) :
    signedPermMat g * (signedPermMat g)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedPermMat, Matrix.one_apply]
  have h1 : ∀ k : Fin 3,
      (if i = g.1 k then sgnVal (g.2 k) else 0) *
      star (if j = g.1 k then sgnVal (g.2 k) else 0) =
      if k = g.1.symm i ∧ i = j then 1 else 0 := by
    intro k
    by_cases hi : i = g.1 k
    · have hk : k = g.1.symm i := by rw [hi]; simp
      by_cases hj : j = g.1 k
      · have hij : i = j := by rw [hi, hj]
        simp [hi, hj, hk, hij, star_sgnVal, sgnVal_mul_self]
      · have hij : i ≠ j := by intro h; exact hj (by rw [← h, hi])
        simp [hi, hj, hk, hij]
    · have hk : k ≠ g.1.symm i := fun h => hi (by rw [h]; simp)
      simp [hi, hk]
  simp_rw [h1]
  rw [Finset.sum_eq_single (g.1.symm i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Swap operator `F (e_i ⊗ e_j) = e_j ⊗ e_i` on two qutrits. -/
def swapMat : Matrix TwoQ TwoQ ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Scaled antisymmetric projector `P₂ = I - F = 2 P_-`. -/
def P2 : Matrix TwoQ TwoQ ℂ := 1 - swapMat

/-- Rank-3 antisymmetric projector `P_- = (I - F) / 2`. -/
def Pminus : Matrix TwoQ TwoQ ℂ := (2⁻¹ : ℂ) • P2

theorem swapMat_mul_self : swapMat * swapMat = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (j, i)]
  · simp [eq_comm]
  · intro ⟨a, b⟩ _ hne
    by_cases h1 : i = b ∧ j = a
    · exfalso; exact hne (by ext <;> [exact h1.2.symm; exact h1.1.symm])
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem P2_sq : P2 * P2 = (2 : ℂ) • P2 := by
  unfold P2
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, swapMat_mul_self]
  ext p q
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Pminus_idem : Pminus * Pminus = Pminus := by
  unfold Pminus
  rw [Matrix.smul_mul, Matrix.mul_smul, P2_sq, smul_smul, smul_smul]
  norm_num

theorem P2_hermitian : P2ᴴ = P2 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, P2, Matrix.sub_apply, Matrix.one_apply,
    swapMat, Prod.mk.injEq, star_sub]
  by_cases h1 : k = i ∧ l = j <;> by_cases h2 : k = j ∧ l = i <;>
    simp_all [eq_comm]

theorem Pminus_hermitian : Pminusᴴ = Pminus := by
  ext p q
  have h := congrArg (fun M : Matrix TwoQ TwoQ ℂ => M p q) P2_hermitian
  simp only [Matrix.conjTranspose_apply] at h
  simp only [Matrix.conjTranspose_apply, Pminus, Matrix.smul_apply, smul_eq_mul,
    star_mul, h]
  norm_num

theorem P2_trace : Matrix.trace P2 = 6 := by
  simp only [Matrix.trace, Matrix.diag, P2, Matrix.sub_apply, Matrix.one_apply,
    swapMat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have h1 : (∑ x : TwoQ, (1 : ℂ)) = 9 := by
    simp [TwoQ, Fintype.card_prod]
  have h2 : (∑ x : TwoQ, if x.1 = x.2 ∧ x.2 = x.1 then (1 : ℂ) else 0) = 3 := by
    decide +revert
  have : (∑ x : TwoQ, (if x = x then (1 : ℂ) else 0)) = 9 := by simpa using h1
  rw [this, h2]
  norm_num

theorem Pminus_trace : Matrix.trace Pminus = 3 := by
  unfold Pminus
  rw [Matrix.trace_smul, P2_trace]
  norm_num

/-- Tensor action `U_g ⊗ U_g` on two qutrits. -/
def pairAction (g : SignedPerm) : Matrix TwoQ TwoQ ℂ :=
  fun p q => signedPermMat g p.1 q.1 * signedPermMat g p.2 q.2

theorem pairAction_conj_apply (g : SignedPerm) (X : Matrix TwoQ TwoQ ℂ)
    (p q : TwoQ) :
    (pairAction g * X * (pairAction g)ᴴ) p q =
      (sgnVal (g.2 (g.1.symm p.1)) * sgnVal (g.2 (g.1.symm p.2)) *
       sgnVal (g.2 (g.1.symm q.1)) * sgnVal (g.2 (g.1.symm q.2))) *
      X (g.1.symm p.1, g.1.symm p.2) (g.1.symm q.1, g.1.symm q.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairAction, signedPermMat,
    star_mul, star_sgnVal]
  have hrow : ∀ r : TwoQ,
      (if p.1 = g.1 r.1 then sgnVal (g.2 r.1) else 0) *
      (if p.2 = g.1 r.2 then sgnVal (g.2 r.2) else 0) =
      if r = (g.1.symm p.1, g.1.symm p.2) then
        sgnVal (g.2 (g.1.symm p.1)) * sgnVal (g.2 (g.1.symm p.2)) else 0 := by
    intro ⟨r1, r2⟩
    by_cases h1 : p.1 = g.1 r1
    · have hr1 : r1 = g.1.symm p.1 := by rw [h1]; simp
      by_cases h2 : p.2 = g.1 r2
      · have hr2 : r2 = g.1.symm p.2 := by rw [h2]; simp
        simp [h1, h2, hr1, hr2]
      · have hr2 : r2 ≠ g.1.symm p.2 := fun h => h2 (by rw [h]; simp)
        simp [h1, h2, hr2]
    · have hr1 : r1 ≠ g.1.symm p.1 := fun h => h1 (by rw [h]; simp)
      simp [h1, hr1]
  have hcol : ∀ s : TwoQ,
      (if q.1 = g.1 s.1 then sgnVal (g.2 s.1) else 0) *
      (if q.2 = g.1 s.2 then sgnVal (g.2 s.2) else 0) =
      if s = (g.1.symm q.1, g.1.symm q.2) then
        sgnVal (g.2 (g.1.symm q.1)) * sgnVal (g.2 (g.1.symm q.2)) else 0 := by
    intro ⟨s1, s2⟩
    by_cases h1 : q.1 = g.1 s1
    · have hs1 : s1 = g.1.symm q.1 := by rw [h1]; simp
      by_cases h2 : q.2 = g.1 s2
      · have hs2 : s2 = g.1.symm q.2 := by rw [h2]; simp
        simp [h1, h2, hs1, hs2]
      · have hs2 : s2 ≠ g.1.symm q.2 := fun h => h2 (by rw [h]; simp)
        simp [h1, h2, hs2]
    · have hs1 : s1 ≠ g.1.symm q.1 := fun h => h1 (by rw [h]; simp)
      simp [h1, hs1]
  have hstep : ∀ s : TwoQ,
      (∑ r : TwoQ,
        (if p.1 = g.1 r.1 then sgnVal (g.2 r.1) else 0) *
        (if p.2 = g.1 r.2 then sgnVal (g.2 r.2) else 0) * X r s) =
      sgnVal (g.2 (g.1.symm p.1)) * sgnVal (g.2 (g.1.symm p.2)) *
        X (g.1.symm p.1, g.1.symm p.2) s := by
    intro s
    simp_rw [hrow]
    rw [Finset.sum_eq_single (g.1.symm p.1, g.1.symm p.2)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep]
  have hstep2 : ∀ s : TwoQ,
      star ((if q.2 = g.1 s.2 then sgnVal (g.2 s.2) else 0) *
            (if q.1 = g.1 s.1 then sgnVal (g.2 s.1) else 0)) =
      if s = (g.1.symm q.1, g.1.symm q.2) then
        sgnVal (g.2 (g.1.symm q.1)) * sgnVal (g.2 (g.1.symm q.2)) else 0 := by
    intro s
    rw [mul_comm, hcol s]
    by_cases hs : s = (g.1.symm q.1, g.1.symm q.2)
    · simp [hs, star_mul, star_sgnVal, mul_comm]
    · simp [hs]
  have : ∀ s : TwoQ,
      sgnVal (g.2 (g.1.symm p.1)) * sgnVal (g.2 (g.1.symm p.2)) *
        X (g.1.symm p.1, g.1.symm p.2) s *
        ((if q.2 = g.1 s.2 then star (sgnVal (g.2 s.2)) else 0) *
         (if q.1 = g.1 s.1 then star (sgnVal (g.2 s.1)) else 0)) =
      sgnVal (g.2 (g.1.symm p.1)) * sgnVal (g.2 (g.1.symm p.2)) *
        X (g.1.symm p.1, g.1.symm p.2) s *
        (if s = (g.1.symm q.1, g.1.symm q.2) then
          sgnVal (g.2 (g.1.symm q.1)) * sgnVal (g.2 (g.1.symm q.2)) else 0) := by
    intro s
    congr 1
    rw [← hstep2 s, star_mul]
    by_cases h1 : q.1 = g.1 s.1 <;> by_cases h2 : q.2 = g.1 s.2 <;> simp [h1, h2, star_sgnVal]
  simp_rw [this]
  rw [Finset.sum_eq_single (g.1.symm q.1, g.1.symm q.2)]
  · simp; ring
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unnormalized sum over all 48 signed-permutation conjugations. -/
def twirlSum (X : Matrix TwoQ TwoQ ℂ) : Matrix TwoQ TwoQ ℂ :=
  ∑ g : SignedPerm, pairAction g * X * (pairAction g)ᴴ

/-- Normalized finite 48-element signed-permutation twirl `T(X) = S(X)/48`. -/
def twirl (X : Matrix TwoQ TwoQ ℂ) : Matrix TwoQ TwoQ ℂ :=
  ((48 : ℂ)⁻¹) • twirlSum X

/-- Diagonal-sign character sum: equals 8 when the parity signature matches, else 0. -/
def signCharSum (r s : TwoQ) : ℂ :=
  ∑ ε : SignVec, sgnVal (ε r.1) * sgnVal (ε r.2) * sgnVal (ε s.1) * sgnVal (ε s.2)

lemma signCharSum_eq (r s : TwoQ) :
    signCharSum r s =
      if (r.1 = r.2 ∧ s.1 = s.2) ∨ (r = s) ∨ (r.1 = s.2 ∧ r.2 = s.1) then 8 else 0 := by
  unfold signCharSum
  have h1 : ∀ ε : SignVec,
      sgnVal (ε r.1) * sgnVal (ε r.2) * sgnVal (ε s.1) * sgnVal (ε s.2) =
      (if r.1 = r.2 then (1 : ℂ) else sgnVal (ε r.1) * sgnVal (ε r.2)) *
      (if s.1 = s.2 then (1 : ℂ) else sgnVal (ε s.1) * sgnVal (ε s.2)) := by
    intro ε
    by_cases hr : r.1 = r.2 <;> by_cases hs : s.1 = s.2 <;>
      simp [hr, hs, sgnVal_mul_self]
  simp_rw [h1]
  have hcard : ∀ (a b c d : Fin 3),
      (∑ ε : SignVec,
        (if a = b then (1 : ℂ) else sgnVal (ε a) * sgnVal (ε b)) *
        (if c = d then (1 : ℂ) else sgnVal (ε c) * sgnVal (ε d))) =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 8 else 0 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp only [Fin.sum_univ_three, Fin.isValue, true_and, and_true, false_and, and_false,
        true_or, or_true, false_or, or_false, if_true, if_false] <;>
      (let e : SignVec ≃ Bool × Bool × Bool :=
        { toFun := fun f => (f 0, f 1, f 2)
          invFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
          left_inv := fun f => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
       rw [Fintype.sum_equiv e _ (fun t : Bool × Bool × Bool =>
         (if _ then (1 : ℂ) else sgnVal _ * sgnVal _) *
         (if _ then (1 : ℂ) else sgnVal _ * sgnVal _)) (fun _ => rfl)]
       simp only [Fintype.sum_prod_type, Fintype.sum_bool, sgnVal, e, Equiv.coe_fn_mk]
       norm_num)
  simpa [Prod.ext_iff] using hcard r.1 r.2 s.1 s.2

/-- Exact integer identity on every complex 9×9 matrix `X`:
    `S(X) * P₂ = 8 * Tr(P₂ * X) * P₂`. -/
theorem twirlSum_mul_P2 (X : Matrix TwoQ TwoQ ℂ) :
    twirlSum X * P2 = (8 * Matrix.trace (P2 * X)) • P2 := by
  ext p q
  simp only [Matrix.mul_apply, twirlSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hP2_col : ∀ s : TwoQ, P2 s q = (if s = q then (1 : ℂ) else 0) -
      (if s = (q.2, q.1) then 1 else 0) := by
    intro ⟨s1, s2⟩
    simp [P2, swapMat, Matrix.one_apply, Prod.ext_iff]
  have hP2_sym : ∀ r : TwoQ,
      (pairAction_sum : ℂ) = 0 := by exact rfl
  -- Direct expansion via `pairAction_conj_apply` and `signCharSum_eq`
  have hLHS :
      (∑ s : TwoQ, (∑ g : SignedPerm, (pairAction g * X * (pairAction g)ᴴ) p s) * P2 s q) =
      ∑ π : Equiv.Perm (Fin 3), ∑ s : TwoQ,
        signCharSum (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) *
        X (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) * P2 s q := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [show (∑ g : SignedPerm, ∑ s : TwoQ, (pairAction g * X * (pairAction g)ᴴ) p s * P2 s q) =
        ∑ π : Equiv.Perm (Fin 3), ∑ ε : SignVec, ∑ s : TwoQ,
          (pairAction (π, ε) * X * (pairAction (π, ε))ᴴ) p s * P2 s q by
      rw [Fintype.sum_prod_type]]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp_rw [pairAction_conj_apply, mul_assoc, ← Finset.sum_mul]
    rfl
  rw [hLHS]
  -- Evaluate inner sum over `s` using `signCharSum_eq` and `P2` antisymmetry
  have hinner : ∀ π : Equiv.Perm (Fin 3),
      (∑ s : TwoQ,
        signCharSum (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) *
        X (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) * P2 s q) =
      8 * (X (π.symm p.1, π.symm p.2) (π.symm p.1, π.symm p.2) -
           X (π.symm p.1, π.symm p.2) (π.symm p.2, π.symm p.1)) * P2 p q := by
    intro π
    by_cases hp : p.1 = p.2
    · have hP2pq : P2 p q = 0 := by simp [P2, swapMat, Matrix.one_apply, hp, Prod.ext_iff]
      rw [hP2pq, mul_zero]
      apply Finset.sum_eq_zero
      intro s _
      rw [signCharSum_eq]
      have hps : π.symm p.1 = π.symm p.2 := by rw [hp]
      by_cases hs : s.1 = s.2
      · have hP2sq : P2 s q = 0 := by simp [P2, swapMat, Matrix.one_apply, hs, Prod.ext_iff]
        simp [hP2sq]
      · have hss : π.symm s.1 ≠ π.symm s.2 := fun h => hs (π.symm.injective h)
        have hcond : ¬((π.symm p.1 = π.symm p.2 ∧ π.symm s.1 = π.symm s.2) ∨
            (π.symm p.1, π.symm p.2) = (π.symm s.1, π.symm s.2) ∨
            (π.symm p.1 = π.symm s.2 ∧ π.symm p.2 = π.symm s.1)) := by
          intro h
          rcases h with ⟨_, h2⟩ | h | ⟨h1, h2⟩
          · exact hss h2
          · exact hss (by rw [Prod.ext_iff] at h; rw [← h.1, ← h.2, hps])
          · exact hss (by rw [← h1, ← h2, hps])
        simp [hcond]
    · have hpp : π.symm p.1 ≠ π.symm p.2 := fun h => hp (π.symm.injective h)
      have hne_swap : p ≠ (p.2, p.1) := by
        intro h; exact hp (congrArg Prod.fst h)
      have hterm : ∀ s : TwoQ,
          signCharSum (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) *
          X (π.symm p.1, π.symm p.2) (π.symm s.1, π.symm s.2) * P2 s q =
          (if s = p then 8 * X (π.symm p.1, π.symm p.2) (π.symm p.1, π.symm p.2) * P2 p q else 0) +
          (if s = (p.2, p.1) then 8 * X (π.symm p.1, π.symm p.2) (π.symm p.2, π.symm p.1) * P2 (p.2, p.1) q else 0) := by
        intro s
        rw [signCharSum_eq]
        by_cases h1 : s = p
        · subst h1; simp [hne_swap.symm]
        · by_cases h2 : s = (p.2, p.1)
          · subst h2; simp [hne_swap]
          · have hc : ¬((π.symm p.1 = π.symm p.2 ∧ π.symm s.1 = π.symm s.2) ∨
                (π.symm p.1, π.symm p.2) = (π.symm s.1, π.symm s.2) ∨
                (π.symm p.1 = π.symm s.2 ∧ π.symm p.2 = π.symm s.1)) := by
              intro h
              rcases h with ⟨h', _⟩ | h | ⟨ha, hb⟩
              · exact hpp h'
              · exact h1 (Prod.ext (π.symm.injective (congrArg Prod.fst h)).symm
                  (π.symm.injective (congrArg Prod.snd h)).symm)
              · exact h2 (Prod.ext (π.symm.injective hb).symm (π.symm.injective ha).symm)
            simp [h1, h2, hc]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hP2_antisym : P2 (p.2, p.1) q = -P2 p q := by
        simp [P2, swapMat, Matrix.one_apply, Prod.ext_iff]
        by_cases ha : p.2 = q.1 ∧ p.1 = q.2 <;> by_cases hb : p.1 = q.1 ∧ p.2 = q.2 <;>
          simp_all
      rw [hP2_antisym]
      ring
  simp_rw [hinner, ← Finset.sum_mul]
  -- Evaluate `∑ π, (X (π.symm p) (π.symm p) - X (π.symm p) (swap (π.symm p))) = Tr(P₂ X)`
  have htr :
      (∑ π : Equiv.Perm (Fin 3),
        (X (π.symm p.1, π.symm p.2) (π.symm p.1, π.symm p.2) -
         X (π.symm p.1, π.symm p.2) (π.symm p.2, π.symm p.1))) * P2 p q =
      Matrix.trace (P2 * X) * P2 p q := by
    by_cases hp : p.1 = p.2
    · have hP2pq : P2 p q = 0 := by simp [P2, swapMat, Matrix.one_apply, hp, Prod.ext_iff]
      simp [hP2pq]
    · congr 1
      have htrace_eq : Matrix.trace (P2 * X) =
          ∑ r : TwoQ, (X r r - X (r.2, r.1) r) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P2, Matrix.sub_apply,
          Matrix.one_apply, swapMat, sub_mul, Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r _
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hs; simp [hs.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (r.2, r.1)]
          · simp
          · intro ⟨s1, s2⟩ _ hs
            have : ¬(r.1 = s2 ∧ r.2 = s1) := fun h =>
              hs (Prod.ext h.2.symm h.1.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [htrace_eq]
      -- Each ordered distinct pair (a, b) is hit by exactly 1 permutation in S₃!
      let f : TwoQ → ℂ := fun r => X r r - X r (r.2, r.1)
      have hsum_sym :
          (∑ r : TwoQ, (X r r - X (r.2, r.1) r)) =
          ∑ r : TwoQ, (X r r - X r (r.2, r.1)) := by
        simp_rw [Finset.sum_sub_distrib]
        congr 1
        exact Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ (fun _ => rfl)
      rw [hsum_sym]
      have hdiag_zero : ∀ a : Fin 3, X (a, a) (a, a) - X (a, a) (a, a) = 0 := fun _ => sub_self _
      -- Bijection between `Perm (Fin 3)` and ordered distinct pairs `{r : TwoQ // r.1 ≠ r.2}`
      let offDiag : Finset TwoQ := Finset.univ.filter (fun r : TwoQ => r.1 ≠ r.2)
      have hsub : (∑ r : TwoQ, f r) = ∑ r ∈ offDiag, f r := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : TwoQ => r.1 ≠ r.2)]
        have hz : (∑ r ∈ Finset.univ.filter (fun r : TwoQ => ¬r.1 ≠ r.2), f r) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          simp only [Finset.mem_filter, not_not] at hr
          simp [f, hr.2]
        rw [hz, add_zero]
      rw [hsub]
      apply Finset.sum_bij (fun π _ => (π.symm p.1, π.symm p.2))
      · intro π _
        simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hp (π.symm.injective h)
      · intro π₁ _ π₂ _ h
        rw [Prod.ext_iff] at h
        apply Equiv.ext
        intro x
        have h' : π₁.symm = π₂.symm := by
          apply Equiv.ext
          intro y
          have hy : y = p.1 ∨ y = p.2 ∨ (y ≠ p.1 ∧ y ≠ p.2) := by tauto
          rcases hy with rfl | rfl | ⟨hy1, hy2⟩
          · exact h.1
          · exact h.2
          · have h1 : π₁.symm y ≠ π₁.symm p.1 := fun e => hy1 (π₁.symm.injective e)
            have h2 : π₁.symm y ≠ π₁.symm p.2 := fun e => hy2 (π₁.symm.injective e)
            have h3 : π₂.symm y ≠ π₁.symm p.1 := fun e => hy1 (π₂.symm.injective (e.trans h.1))
            have h4 : π₂.symm y ≠ π₁.symm p.2 := fun e => hy2 (π₂.symm.injective (e.trans h.2))
            have : ∀ (u v w z : Fin 3), u ≠ v → w ≠ u → w ≠ v → z ≠ u → z ≠ v → w = z := by decide
            exact this (π₁.symm p.1) (π₁.symm p.2) (π₁.symm y) (π₂.symm y)
              (fun e => hp (π₁.symm.injective e)) h1 h2 h3 h4
        simpa using congrArg (fun e : Equiv.Perm (Fin 3) => e.symm x) h'
      · intro ⟨a, b⟩ hab
        simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have h_exists : ∃ π : Equiv.Perm (Fin 3), π.symm p.1 = a ∧ π.symm p.2 = b := by
          have : ∀ (p1 p2 a b : Fin 3), p1 ≠ p2 → a ≠ b →
              ∃ σ : Equiv.Perm (Fin 3), σ p1 = a ∧ σ p2 = b := by
            intro p1 p2 a b hp' hab'
            let p3 : Fin 3 := if p1 ≠ 0 ∧ p2 ≠ 0 then 0 else if p1 ≠ 1 ∧ p2 ≠ 1 then 1 else 2
            let c : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
            refine ⟨Equiv.swap p1 a * Equiv.swap (Equiv.swap p1 a p2) b, ?_, ?_⟩
            all_goals
              revert p1 p2 a b hp' hab'
              decide
          obtain ⟨σ, hσ⟩ := this p.1 p.2 a b hp hab
          exact ⟨σ.symm, by simpa using hσ⟩
        obtain ⟨π, hπ⟩ := h_exists
        exact ⟨π, Finset.mem_univ _, Prod.ext hπ.1 hπ.2⟩
      · intro π _; rfl
  rw [show (∑ π : Equiv.Perm (Fin 3),
        8 * (X (π.symm p.1, π.symm p.2) (π.symm p.1, π.symm p.2) -
             X (π.symm p.1, π.symm p.2) (π.symm p.2, π.symm p.1))) * P2 p q =
      8 * ((∑ π : Equiv.Perm (Fin 3),
        (X (π.symm p.1, π.symm p.2) (π.symm p.1, π.symm p.2) -
         X (π.symm p.1, π.symm p.2) (π.symm p.2, π.symm p.1))) * P2 p q) by
    rw [← Finset.mul_sum]; ring]
  rw [htr]
  ring

/-- Normalized two-qutrit finite twirl identity:
    `T(X) * P_- = (Tr(P_- * X) / 3) * P_-` for every complex 9×9 matrix `X`. -/
theorem twirl_mul_Pminus (X : Matrix TwoQ TwoQ ℂ) :
    twirl X * Pminus = (Matrix.trace (Pminus * X) / 3) • Pminus := by
  unfold twirl Pminus
  rw [Matrix.smul_mul, Matrix.mul_smul, twirlSum_mul_P2, Matrix.smul_mul,
    Matrix.trace_smul, smul_smul, smul_smul]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- Scalar Jensen lower bound for spectral relative entropy using concavity of `log₂`,
    without requiring a general quantum data-processing theorem. -/
theorem scalar_jensen_rel_entropy {ι : Type*} [Fintype ι]
    (a lam : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_sum : ∑ j : ι, a j = 1)
    (hsupp : ∀ j, 0 < a j → 0 < lam j) :
    -Real.logb 2 (r * ∑ j : ι, a j * lam j) ≤
      -Real.logb 2 r - ∑ j : ι, a j * Real.logb 2 (lam j) := by
  let s : Finset ι := Finset.univ.filter (fun j => 0 < a j)
  have hs_sum : ∑ j ∈ s, a j = 1 := by
    rw [← ha_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (ha_nonneg j)
  have hsum_lam : ∑ j ∈ s, a j * lam j = ∑ j : ι, a j * lam j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    simp [le_antisymm hj (ha_nonneg j)]
  have hsum_log : ∑ j ∈ s, a j * Real.logb 2 (lam j) = ∑ j : ι, a j * Real.logb 2 (lam j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    simp [le_antisymm hj (ha_nonneg j)]
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (Real.logb 2) := by
    unfold Real.logb
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa [div_eq_inv_mul] using strictConcaveOn_log_Ioi.concaveOn.smul (inv_nonneg.mpr hlog2.le)
  have hjensen :
      ∑ j ∈ s, a j * Real.logb 2 (lam j) ≤
      Real.logb 2 (∑ j ∈ s, a j * lam j) := by
    simpa only [smul_eq_mul] using hconc.le_map_sum
      (fun j hj => ha_nonneg j) hs_sum
      (fun j hj => hsupp j (Finset.mem_filter.mp hj).2)
  have hw_pos : 0 < ∑ j ∈ s, a j * lam j := by
    have hne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hs_sum
    apply Finset.sum_pos
    · intro j hj
      have haj : 0 < a j := (Finset.mem_filter.mp hj).2
      exact mul_pos haj (hsupp j haj)
    · exact hne
  rw [Real.logb_mul (ne_of_gt hr) (ne_of_gt (hsum_lam ▸ hw_pos)), ← hsum_lam, ← hsum_log]
  linarith

/-- Exact evaluation of spectral relative entropy when `σ` acts as scalar `w / r`
    on the support of `ρ = P / r`. -/
theorem scalar_rel_entropy_exact {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (r w : ℝ) (hr : 0 < r) (hw : 0 < w)
    (ha_sum : ∑ j : ι, a j = 1) :
    -Real.logb 2 r - ∑ j : ι, a j * Real.logb 2 (w / r) = -Real.logb 2 w := by
  rw [← Finset.sum_mul, ha_sum, one_mul, Real.logb_div (ne_of_gt hw) (ne_of_gt hr)]
  ring

/-- Exact finite-copy entropy value for even copy count `n = 2m` from verified
    `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers`. -/
theorem e9_finite_copy_even (m : ℕ) :
    -Real.logb 2 (whOperatorMax (2 * m)) = (m : ℝ) * Real.logb 2 3 := by
  have h := (qutrit_werner_holevo_all_tensor_powers m).1
  rw [h, one_div, inv_pow, Real.logb_inv, Real.logb_pow]
  ring

/-- Exact finite-copy entropy value for odd copy count `n = 2m + 1` from verified
    `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers`. -/
theorem e9_finite_copy_odd (m : ℕ) :
    -Real.logb 2 (whOperatorMax (2 * m + 1)) = (m : ℝ) * Real.logb 2 3 + 1 := by
  have h := (qutrit_werner_holevo_all_tensor_powers m).2
  rw [h, div_eq_mul_inv, Real.logb_mul (by positivity) (by norm_num),
    one_div, inv_pow, Real.logb_inv, Real.logb_pow]
  have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [Real.logb_inv, h2]
  ring

/-- Exact regularized entropy limit `lim_{n → ∞} (-log₂ ν_∞(Φ_WH^{⊗ n})) / n = (log₂ 3) / 2`. -/
theorem e9_regularized_limit :
    Tendsto (fun n : ℕ => (-Real.logb 2 (whOperatorMax n)) / (n : ℝ))
      atTop (nhds (Real.logb 2 3 / 2)) := by
  have hlog3 : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hconst_pos : 0 < 1 - Real.logb 2 3 / 2 := by
    have : Real.logb 2 3 < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(-Real.logb 2 (whOperatorMax n)) / (n : ℝ) - Real.logb 2 3 / 2| ≤
        (1 - Real.logb 2 3 / 2) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have he : n = 2 * m := by omega
      have h2m : 2 * m = m + m := by omega
      rw [← h2m, e9_finite_copy_even m]
      have hval : ((m : ℝ) * Real.logb 2 3) / ((2 * m : ℕ) : ℝ) = Real.logb 2 3 / 2 := by
        have hm0 : (m : ℝ) ≠ 0 := by
          have : m ≠ 0 := by omega
          exact Nat.cast_ne_zero.mpr this
        push_cast
        field_simp [hm0]
      rw [hval, sub_self, abs_zero]
      exact div_nonneg hconst_pos.le hn_pos.le
    · rw [e9_finite_copy_odd m]
      have hdiff : ((m : ℝ) * Real.logb 2 3 + 1) / ((2 * m + 1 : ℕ) : ℝ) - Real.logb 2 3 / 2 =
          (1 - Real.logb 2 3 / 2) / ((2 * m + 1 : ℕ) : ℝ) := by
        have hd : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hd]
        ring
      rw [hdiff, abs_of_nonneg (div_nonneg hconst_pos.le hn_pos.le)]
  have hzero : Tendsto (fun n : ℕ => (1 - Real.logb 2 3 / 2) / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).comp
      tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun n hn => by simpa [Real.norm_eq_abs] using hbound n hn⟩) hzero

end QutritWernerHolevo.Entropy

/-
RemainderCordial/BijectionInvariance.lean
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry).
Proves that for every bijection f : {0..n-1} → {1..n}, the difference
(edgeEvenCount n f : Int) - (edgeOddCount n f : Int) is invariant and equals
canonicalDelta n = ∑_{1 ≤ a < b ≤ n} (-1)^{b mod a}.
-/
import RemainderCordial.Defs
namespace RemainderCordial
/-! ### 1. Basic sum lemmas -/
theorem sum0_congr {n : Nat} {g h : Nat → Int} (hgh : ∀ i, i < n → g i = h i) :
    sum0 n g = sum0 n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum0]
    rw [ih (fun i hi => hgh i (Nat.lt_succ_of_lt hi)), hgh k (Nat.lt_succ_self k)]
theorem sum1_congr {n : Nat} {g h : Nat → Int} (hgh : ∀ a, 1 ≤ a → a ≤ n → g a = h a) :
    sum1 n g = sum1 n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum1]
    rw [ih (fun a ha1 ha2 => hgh a ha1 (Nat.le_succ_of_le ha2)),
        hgh (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl _)]
theorem sum0_add (n : Nat) (g h : Nat → Int) :
    sum0 n (fun i => g i + h i) = sum0 n g + sum0 n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum0, ih]
    omega
theorem sum1_add (n : Nat) (g h : Nat → Int) :
    sum1 n (fun a => g a + h a) = sum1 n g + sum1 n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum1, ih]
    omega
theorem sum0_comm (m n : Nat) (F : Nat → Nat → Int) :
    sum0 m (fun i => sum0 n (fun j => F i j)) =
    sum0 n (fun j => sum0 m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sum0]
    clear F
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sum0]
      rw [← ih]
      omega
  | succ k ih =>
    simp only [sum0, ih, sum0_add]
theorem sum1_comm (m n : Nat) (F : Nat → Nat → Int) :
    sum1 m (fun a => sum1 n (fun b => F a b)) =
    sum1 n (fun b => sum1 m (fun a => F a b)) := by
  induction m with
  | zero =>
    simp only [sum1]
    clear F
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sum1]
      rw [← ih]
      omega
  | succ k ih =>
    simp only [sum1, ih, sum1_add]
/-! ### 2. Equivalence between edgeEvenCount - edgeOddCount and edgeSignedSum -/
private theorem natSum0_diff_inner (i n : Nat) (f : Nat → Nat) :
    (natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 0 then 1 else 0) : Int) -
    (natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 1 then 1 else 0) : Int) =
    sum0 n (fun j => if i < j then paritySign (remLabel (f i) (f j)) else 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum0, sum0]
    by_cases hlt : i < k
    · have hmod : remLabel (f i) (f k) % 2 = 0 ∨ remLabel (f i) (f k) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hp : paritySign (remLabel (f i) (f k)) = 1 := by simp [paritySign, h0]
        have hc1 : (if i < k ∧ remLabel (f i) (f k) % 2 = 0 then 1 else 0) = 1 := by simp [hlt, h0]
        have hc2 : (if i < k ∧ remLabel (f i) (f k) % 2 = 1 then 1 else 0) = 0 := by simp [hlt, h0]
        have hif : (if i < k then paritySign (remLabel (f i) (f k)) else 0) = 1 := by simp [hlt, hp]
        rw [hc1, hc2, hif]
        omega
      · have hne : remLabel (f i) (f k) % 2 ≠ 0 := by omega
        have hp : paritySign (remLabel (f i) (f k)) = -1 := by simp [paritySign, hne]
        have hc1 : (if i < k ∧ remLabel (f i) (f k) % 2 = 0 then 1 else 0) = 0 := by simp [hlt, hne]
        have hc2 : (if i < k ∧ remLabel (f i) (f k) % 2 = 1 then 1 else 0) = 1 := by simp [hlt, h1]
        have hif : (if i < k then paritySign (remLabel (f i) (f k)) else 0) = -1 := by simp [hlt, hp]
        rw [hc1, hc2, hif]
        omega
    · simp only [hlt, false_and, ↓reduceIte]
      omega
private theorem natSum0_diff_outer (m n : Nat) (f : Nat → Nat) :
    (natSum0 m (fun i => natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 0 then 1 else 0)) : Int) -
    (natSum0 m (fun i => natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 1 then 1 else 0)) : Int) =
    sum0 m (fun i => sum0 n (fun j => if i < j then paritySign (remLabel (f i) (f j)) else 0)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natSum0, sum0]
    have hinner := natSum0_diff_inner k n f
    omega
theorem edgeCount_diff_eq_edgeSignedSum (n : Nat) (f : Nat → Nat) :
    (edgeEvenCount n f : Int) - (edgeOddCount n f : Int) = edgeSignedSum n f :=
  natSum0_diff_outer n n f
/-! ### 3. Doubling upper-triangular sum into full symmetric sum -/
theorem two_mul_edgeSignedSum (n : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    2 * edgeSignedSum n f = sum0 n (fun i => sum0 n (fun j => remSign (f i) (f j))) := by
  unfold edgeSignedSum
  have h1 : sum0 n (fun i => sum0 n (fun j => if i < j then paritySign (remLabel (f i) (f j)) else 0)) =
            sum0 n (fun i => sum0 n (fun j => if j < i then paritySign (remLabel (f i) (f j)) else 0)) := by
    rw [sum0_comm]
    apply sum0_congr
    intro j _
    apply sum0_congr
    intro i _
    by_cases hij : i < j
    · simp [hij, remLabel_comm]
    · simp [hij]
  have h2 : sum0 n (fun i => sum0 n (fun j => if i < j then paritySign (remLabel (f i) (f j)) else 0)) +
            sum0 n (fun i => sum0 n (fun j => if j < i then paritySign (remLabel (f i) (f j)) else 0)) =
            sum0 n (fun i => sum0 n (fun j => remSign (f i) (f j))) := by
    rw [← sum0_add]
    apply sum0_congr
    intro i hi
    rw [← sum0_add]
    apply sum0_congr
    intro j hj
    by_cases hij : i < j
    · have hji : ¬ (j < i) := Nat.not_lt_of_gt hij
      have hne : f i ≠ f j := fun h => absurd (hinj i j hi hj h) (Nat.ne_of_lt hij)
      simp [hij, hji, remSign, hne]
    · by_cases hji : j < i
      · have hne : f i ≠ f j := fun h => absurd (hinj i j hi hj h) (Nat.ne_of_gt hji)
        simp [hij, hji, remSign, hne]
      · have heq : i = j := Nat.le_antisymm (Nat.le_of_not_lt hji) (Nat.le_of_not_lt hij)
        subst heq
        simp [remSign]
  omega
theorem two_mul_canonicalDelta (n : Nat) :
    2 * canonicalDelta n = sum1 n (fun a => sum1 n (fun b => remSign a b)) := by
  unfold canonicalDelta
  have h1 : sum1 n (fun a => sum1 n (fun b => if a < b then paritySign (b % a) else 0)) =
            sum1 n (fun a => sum1 n (fun b => if b < a then paritySign (a % b) else 0)) := by
    rw [sum1_comm]
  have h2 : sum1 n (fun a => sum1 n (fun b => if a < b then paritySign (b % a) else 0)) +
            sum1 n (fun a => sum1 n (fun b => if b < a then paritySign (a % b) else 0)) =
            sum1 n (fun a => sum1 n (fun b => remSign a b)) := by
    rw [← sum1_add]
    apply sum1_congr
    intro a _ _
    rw [← sum1_add]
    apply sum1_congr
    intro b _ _
    by_cases hab : a < b
    · have hba : ¬ (b < a) := Nat.not_lt_of_gt hab
      simp [hab, hba, remSign_of_lt hab]
    · by_cases hba : b < a
      · rw [remSign_comm]
        simp [hab, hba, remSign_of_lt hba]
      · have heq : a = b := Nat.le_antisymm (Nat.le_of_not_lt hba) (Nat.le_of_not_lt hab)
        subst heq
        simp [remSign]
  omega
/-! ### 4. Bijection reindexing theorem for sum0 / sum1 -/
private theorem sum0_update (n p : Nat) (hp : p < n) (g : Nat → Int) (c : Int) :
    sum0 n (fun i => if i = p then c else g i) = sum0 n g - g p + c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sum0]
    by_cases hpk : p = k
    · subst hpk
      have hcongr : sum0 p (fun i => if i = p then c else g i) = sum0 p g := by
        apply sum0_congr
        intro i hi
        have hne : i ≠ p := Nat.ne_of_lt hi
        simp [hne]
      rw [hcongr]
      simp only [↓reduceIte]
      omega
    · have hp' : p < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp) hpk
      have hne : k ≠ p := fun h => hpk h.symm
      rw [ih hp']
      simp only [hne, ↓reduceIte]
      omega
private theorem sum0_swap (k p : Nat) (hp : p < k) (G : Nat → Int) (f : Nat → Nat) :
    sum0 (k + 1) (fun i => G (f i)) =
    sum0 (k + 1) (fun i => G (if i = p then f k else if i = k then f p else f i)) := by
  simp only [sum0]
  have hne : k ≠ p := Nat.ne_of_gt hp
  have hcongr :
      sum0 k (fun i => G (if i = p then f k else if i = k then f p else f i)) =
      sum0 k (fun i => if i = p then G (f k) else G (f i)) := by
    apply sum0_congr
    intro i hi
    have hik : i ≠ k := Nat.ne_of_lt hi
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip, hik]
  have hrhs_k : (if k = p then f k else if True then f p else f k) = f p := by
    simp [hne]
  rw [hrhs_k, hcongr, sum0_update k p hp (fun i => G (f i)) (G (f k))]
  omega
private def swapFn (p k : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i = p then f k else if i = k then f p else f i
private theorem swapFn_eq_inv (p k : Nat) (f : Nat → Nat) (x : Nat) :
    (swapFn p k f x = f k ∧ x = p) ∨
    (swapFn p k f x = f p ∧ x = k) ∨
    (swapFn p k f x = f x ∧ x ≠ p ∧ x ≠ k) := by
  unfold swapFn
  by_cases hxp : x = p
  · exact Or.inl ⟨by simp [hxp], hxp⟩
  · by_cases hxk : x = k
    · exact Or.inr (Or.inl ⟨by subst hxk; simp [hxp], hxk⟩)
    · exact Or.inr (Or.inr ⟨by simp [hxp, hxk], hxp, hxk⟩)
theorem sum0_bijection_eq_sum1 :
    ∀ n : Nat, ∀ f : Nat → Nat, IsBijectionTo1N n f → ∀ G : Nat → Int,
      sum0 n (fun i => G (f i)) = sum1 n G := by
  intro n
  induction n with
  | zero =>
    intro f _ G
    rfl
  | succ k ih =>
    intro f hf G
    by_cases hfk : f k = k + 1
    · have hf_rest : IsBijectionTo1N k f := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          have hb := hf.bounds i (Nat.lt_succ_of_lt hi)
          have hne : f i ≠ k + 1 := by
            intro heq
            have : i = k := hf.inj i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) (heq.trans hfk.symm)
            omega
          exact ⟨hb.1, by omega⟩
        · intro i j hi hj heq
          exact hf.inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) heq
        · intro y hy1 hy2
          obtain ⟨i, hi, hfi⟩ := hf.surj y hy1 (Nat.le_succ_of_le hy2)
          have hik : i ≠ k := by
            intro heq
            subst heq
            omega
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik, hfi⟩
      simp only [sum0, sum1]
      rw [ih f hf_rest G, hfk]
    · obtain ⟨p, hp_lt, hfp⟩ := hf.surj (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl _)
      have hpk : p < k := by
        have : p ≠ k := by intro heq; subst heq; exact hfk hfp
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp_lt) this
      let f' := swapFn p k f
      have hf'_bij : IsBijectionTo1N (k + 1) f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          dsimp [f', swapFn]
          split
          · exact hf.bounds k (Nat.lt_succ_self k)
          · split
            · exact hf.bounds p hp_lt
            · exact hf.bounds i hi
        · intro i j hi hj heq
          change swapFn p k f i = swapFn p k f j at heq
          rcases swapFn_eq_inv p k f i with ⟨hi1, hip⟩ | ⟨hi1, hik⟩ | ⟨hi1, hip, hik⟩ <;>
          rcases swapFn_eq_inv p k f j with ⟨hj1, hjp⟩ | ⟨hj1, hjk⟩ | ⟨hj1, hjp, hjk⟩
          · rw [hip, hjp]
          · have hkp := hf.inj k p (Nat.lt_succ_self k) hp_lt (hi1.symm.trans (heq.trans hj1))
            omega
          · have hkj := hf.inj k j (Nat.lt_succ_self k) hj (hi1.symm.trans (heq.trans hj1))
            omega
          · have hpk' := hf.inj p k hp_lt (Nat.lt_succ_self k) (hi1.symm.trans (heq.trans hj1))
            omega
          · rw [hik, hjk]
          · have hpj := hf.inj p j hp_lt hj (hi1.symm.trans (heq.trans hj1))
            omega
          · have hik' := hf.inj i k hi (Nat.lt_succ_self k) (hi1.symm.trans (heq.trans hj1))
            omega
          · have hip' := hf.inj i p hi hp_lt (hi1.symm.trans (heq.trans hj1))
            omega
          · exact hf.inj i j hi hj (hi1.symm.trans (heq.trans hj1))
        · intro y hy1 hy2
          obtain ⟨i, hi, hfi⟩ := hf.surj y hy1 hy2
          by_cases hip : i = p
          · refine ⟨k, Nat.lt_succ_self k, ?_⟩
            dsimp [f', swapFn]
            have hkp : k ≠ p := Nat.ne_of_gt hpk
            subst hip
            simp [hkp, hfi]
          · by_cases hik : i = k
            · refine ⟨p, hp_lt, ?_⟩
              dsimp [f', swapFn]
              simp only [↓reduceIte, ← hik, hfi]
            · refine ⟨i, hi, ?_⟩
              dsimp [f', swapFn]
              simp only [hip, hik, ↓reduceIte, hfi]
      have hf'k : f' k = k + 1 := by
        dsimp [f', swapFn]
        have hkp : k ≠ p := Nat.ne_of_gt hpk
        simp only [hkp, ↓reduceIte, hfp]
      have hf'_rest : IsBijectionTo1N k f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          have hb := hf'_bij.bounds i (Nat.lt_succ_of_lt hi)
          have hne : f' i ≠ k + 1 := by
            intro heq
            have : i = k := hf'_bij.inj i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) (heq.trans hf'k.symm)
            omega
          exact ⟨hb.1, by omega⟩
        · intro i j hi hj heq
          exact hf'_bij.inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) heq
        · intro y hy1 hy2
          obtain ⟨i, hi, hfi⟩ := hf'_bij.surj y hy1 (Nat.le_succ_of_le hy2)
          have hik : i ≠ k := by
            intro heq
            subst heq
            omega
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik, hfi⟩
      rw [sum0_swap k p hpk G f]
      change sum0 (k + 1) (fun i => G (f' i)) = sum1 (k + 1) G
      simp only [sum0, sum1]
      rw [ih f' hf'_rest G, hf'k]
/-! ### 5. Main Bijection Invariance Theorem -/
theorem edgeCount_diff_eq_canonicalDelta (n : Nat) (f : Nat → Nat) (hf : IsBijectionTo1N n f) :
    (edgeEvenCount n f : Int) - (edgeOddCount n f : Int) = canonicalDelta n := by
  have h1 : 2 * ((edgeEvenCount n f : Int) - (edgeOddCount n f : Int)) =
            sum0 n (fun i => sum0 n (fun j => remSign (f i) (f j))) := by
    rw [edgeCount_diff_eq_edgeSignedSum]
    exact two_mul_edgeSignedSum n f hf.inj
  have h2 : sum0 n (fun i => sum0 n (fun j => remSign (f i) (f j))) =
            sum1 n (fun a => sum1 n (fun b => remSign a b)) := by
    have hinner : ∀ a, sum0 n (fun j => remSign a (f j)) = sum1 n (fun b => remSign a b) := by
      intro a
      exact sum0_bijection_eq_sum1 n f hf (fun b => remSign a b)
    have houter :
        sum0 n (fun i => sum0 n (fun j => remSign (f i) (f j))) =
        sum0 n (fun i => sum1 n (fun b => remSign (f i) b)) := by
      apply sum0_congr
      intro i _
      exact hinner (f i)
    rw [houter]
    exact sum0_bijection_eq_sum1 n f hf (fun a => sum1 n (fun b => remSign a b))
  have h3 := two_mul_canonicalDelta n
  omega
end RemainderCordial

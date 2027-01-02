import OMAStatements.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
import Mathlib.Tactic

/-! Scoped reduction; the two displayed hypotheses are not established here.
Source: https://arxiv.org/abs/2609.13106
Credit: @vexpaer
-/

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

noncomputable def localMul {n : ℕ} (U A : LocalMatrix n) : LocalMatrix n :=
  fun i j => ∑ k : Register n, U i k * A k j

theorem localMul_unitary {n : ℕ} {U A : LocalMatrix n}
    (hU : IsLocalUnitary U) (hA : IsLocalUnitary A) :
    IsLocalUnitary (localMul U A) := by
  classical
  intro j k
  calc
    (∑ i : Register n, conj (localMul U A i j) * localMul U A i k) =
        ∑ i : Register n, ∑ l : Register n, ∑ m : Register n,
          (conj (U i l) * conj (A l j)) * (U i m * A m k) := by
      simp only [localMul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ l : Register n, ∑ i : Register n, ∑ m : Register n,
          (conj (U i l) * conj (A l j)) * (U i m * A m k) :=
      Finset.sum_comm
    _ = ∑ l : Register n, ∑ m : Register n, ∑ i : Register n,
          (conj (U i l) * conj (A l j)) * (U i m * A m k) := by
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = ∑ l : Register n, ∑ m : Register n,
          (conj (A l j) * A m k) *
            (∑ i : Register n, conj (U i l) * U i m) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ l : Register n, conj (A l j) * A l k := by
      apply Finset.sum_congr rfl
      intro l _
      calc
        (∑ m : Register n, (conj (A l j) * A m k) *
          (∑ i : Register n, conj (U i l) * U i m)) =
            ∑ m : Register n, (conj (A l j) * A m k) *
              (if l = m then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [hU l m]
        _ = conj (A l j) * A l k := by
          simp [mul_ite]
    _ = if j = k then 1 else 0 := hA j k

theorem localAction_comp {nA nB : ℕ}
    (U A : LocalMatrix nA) (V B : LocalMatrix nB) (ψ : State nA nB) :
    localAction U V (localAction A B ψ) =
      localAction (localMul U A) (localMul V B) ψ := by
  classical
  funext a b
  calc
    localAction U V (localAction A B ψ) a b =
        ∑ c : Register nA, ∑ d : Register nB,
          ∑ e : Register nA, ∑ f : Register nB,
            U a c * V b d * (A c e * B d f * ψ e f) := by
      simp only [localAction, Finset.mul_sum]
    _ = ∑ c : Register nA, ∑ e : Register nA, ∑ d : Register nB,
          ∑ f : Register nB, U a c * V b d * (A c e * B d f * ψ e f) := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ e : Register nA, ∑ c : Register nA, ∑ d : Register nB,
          ∑ f : Register nB, U a c * V b d * (A c e * B d f * ψ e f) :=
      Finset.sum_comm
    _ = ∑ e : Register nA, ∑ c : Register nA, ∑ f : Register nB,
          ∑ d : Register nB, U a c * V b d * (A c e * B d f * ψ e f) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ e : Register nA, ∑ f : Register nB, ∑ c : Register nA,
          ∑ d : Register nB, U a c * V b d * (A c e * B d f * ψ e f) := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = localAction (localMul U A) (localMul V B) ψ a b := by
      simp only [localAction, localMul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- Equal dimensions and only a single local action. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 0 < r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W Z : LocalMatrix n), IsLocalUnitary W → IsLocalUnitary Z →
    stabilizerEntropy (cbState (nA := n) (nB := n) μ) ≤
      stabilizerEntropy (localAction W Z (cbState μ))

/-- Low-register embedding when a zero high-order binary digit is appended. -/
def liftReg {n : ℕ} (a : Register n) : Register (n + 1) :=
  ⟨a.val, by rw [pow_succ]; have := a.isLt; omega⟩

theorem pauliStringEntry_low {n : ℕ} (p : Fin (n + 1) → Fin 4)
    (a c : Register n) :
    pauliStringEntry p (liftReg a) (liftReg c) =
      pauliStringEntry (fun i => p i.castSucc) a c *
        pauliEntry (p (Fin.last n)) false false := by
  unfold pauliStringEntry
  rw [Fin.prod_univ_castSucc]
  simp [liftReg, Nat.testBit_eq_false_of_lt a.isLt,
    Nat.testBit_eq_false_of_lt c.isLt]

theorem pauliEntry_zero_zero (p : Fin 4) :
    pauliEntry p false false = if p.val = 0 ∨ p.val = 3 then 1 else 0 := by
  fin_cases p <;> norm_num [pauliEntry]

theorem sum_liftReg {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Register (n + 1) → α)
    (hz : ∀ a, 2 ^ n ≤ a.val → f a = 0) :
    (∑ a : Register (n + 1), f a) = ∑ a : Register n, f (liftReg a) := by
  classical
  calc
    (∑ a : Register (n + 1), f a) =
        ∑ a ∈ Finset.univ.filter (fun a : Register (n + 1) => a.val < 2 ^ n), f a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      apply hz
      simpa using ha
    _ = ∑ a : Register n, f (liftReg a) := by
      symm
      apply Finset.sum_bij (fun a _ => liftReg a)
      · intro a _
        simp [liftReg, a.isLt]
      · intro a _ b _ e
        apply Fin.ext
        simpa [liftReg] using congrArg (fun x : Register (n + 1) => x.val) e
      · intro b hb
        have hb' : b.val < 2 ^ n := by simpa using hb
        exact ⟨⟨b.val, hb'⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro a _
        rfl

noncomputable def zeroPadLeft {n m : ℕ} (ψ : State n m) : State (n + 1) m :=
  fun a b => if ha : a.val < 2 ^ n then ψ ⟨a.val, ha⟩ b else 0

theorem zeroPadLeft_low {n m : ℕ} (ψ : State n m) (a : Register n)
    (b : Register m) : zeroPadLeft ψ (liftReg a) b = ψ a b := by
  simp [zeroPadLeft, liftReg, a.isLt]

theorem zeroPadLeft_high {n m : ℕ} (ψ : State n m) (a : Register (n + 1))
    (b : Register m) (ha : 2 ^ n ≤ a.val) : zeroPadLeft ψ a b = 0 := by
  simp [zeroPadLeft, not_lt_of_ge ha]

theorem pauliExpectation_zeroPadLeft {n m : ℕ} (ψ : State n m)
    (p : Fin (n + 1) → Fin 4) (q : Fin m → Fin 4) :
    pauliExpectation (zeroPadLeft ψ) p q =
      if (p (Fin.last n)).val = 0 ∨ (p (Fin.last n)).val = 3 then
        pauliExpectation ψ (fun i => p i.castSucc) q else 0 := by
  classical
  unfold pauliExpectation
  have ha := sum_liftReg (n := n) (fun a : Register (n + 1) =>
    ∑ b : Register m, ∑ c : Register (n + 1), ∑ d : Register m,
      conj (zeroPadLeft ψ a b) * pauliStringEntry p a c *
        pauliStringEntry q b d * zeroPadLeft ψ c d)
    (by
      intro a hz
      have hh : ∀ b : Register m, zeroPadLeft ψ a b = 0 :=
        fun b => zeroPadLeft_high ψ a b hz
      simp [hh])
  rw [ha]
  have hc :
      (∑ a : Register n, ∑ b : Register m, ∑ c : Register (n + 1), ∑ d : Register m,
        conj (zeroPadLeft ψ (liftReg a) b) * pauliStringEntry p (liftReg a) c *
          pauliStringEntry q b d * zeroPadLeft ψ c d) =
      (∑ a : Register n, ∑ b : Register m, ∑ c : Register n, ∑ d : Register m,
        conj (zeroPadLeft ψ (liftReg a) b) * pauliStringEntry p (liftReg a) (liftReg c) *
          pauliStringEntry q b d * zeroPadLeft ψ (liftReg c) d) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply sum_liftReg
    intro c hz
    have hh : ∀ d : Register m, zeroPadLeft ψ c d = 0 :=
      fun d => zeroPadLeft_high ψ c d hz
    simp [hh]
  rw [hc]
  simp only [zeroPadLeft_low, pauliStringEntry_low, pauliEntry_zero_zero]
  split_ifs with h <;> simp

noncomputable def pauliSnocEquiv (n : ℕ) :
    ((Fin n → Fin 4) × Fin 4) ≃ (Fin (n + 1) → Fin 4) where
  toFun x := Fin.snoc x.1 x.2
  invFun p := (Fin.init p, p (Fin.last n))
  left_inv := by rintro ⟨p, z⟩; simp
  right_inv := by intro p; exact Fin.snoc_init_self p

theorem stabilizerPurity_zeroPadLeft {n m : ℕ} (ψ : State n m) :
    stabilizerPurity (zeroPadLeft ψ) = stabilizerPurity ψ := by
  classical
  unfold stabilizerPurity
  have hs :
      (∑ p : Fin (n + 1) → Fin 4, ∑ q : Fin m → Fin 4,
          (pauliExpectation (zeroPadLeft ψ) p q) ^ 4) =
      ∑ p : Fin n → Fin 4, ∑ z : Fin 4, ∑ q : Fin m → Fin 4,
          (pauliExpectation (zeroPadLeft ψ) (Fin.snoc p z) q) ^ 4 := by
    rw [← Equiv.sum_comp (pauliSnocEquiv n)
      (fun p => ∑ q : Fin m → Fin 4,
        (pauliExpectation (zeroPadLeft ψ) p q) ^ 4),
      Fintype.sum_prod_type] <;> rfl
  rw [hs]
  have hd : (∑ p : Fin n → Fin 4, ∑ z : Fin 4, ∑ q : Fin m → Fin 4,
          (pauliExpectation (zeroPadLeft ψ) (Fin.snoc p z) q) ^ 4) =
      ∑ p : Fin n → Fin 4, 2 * ∑ q : Fin m → Fin 4,
          (pauliExpectation ψ p q) ^ 4 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.sum_univ_four]
    norm_num [pauliExpectation_zeroPadLeft] <;> ring
  rw [hd, ← Finset.mul_sum, show n + 1 + m = n + m + 1 by omega, pow_succ]
  have hn : (2 : ℝ) ^ (n + m) ≠ 0 := by positivity
  field_simp [hn] <;> ring

theorem stabilizerEntropy_zeroPadLeft {n m : ℕ} (ψ : State n m) :
    stabilizerEntropy (zeroPadLeft ψ) = stabilizerEntropy ψ := by
  unfold stabilizerEntropy
  rw [stabilizerPurity_zeroPadLeft]

noncomputable def zeroPadUnitary {n : ℕ} (U : LocalMatrix n) : LocalMatrix (n + 1) :=
  fun a c =>
    if ha : a.val < 2 ^ n then
      if hc : c.val < 2 ^ n then U ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
    else if c.val < 2 ^ n then 0 else if a = c then 1 else 0

theorem zeroPadUnitary_low {n : ℕ} (U : LocalMatrix n) (a c : Register n) :
    zeroPadUnitary U (liftReg a) (liftReg c) = U a c := by
  simp [zeroPadUnitary, liftReg, a.isLt, c.isLt]

theorem zeroPadUnitary_crossHL {n : ℕ} (U : LocalMatrix n)
    (a : Register (n + 1)) (c : Register n) (ha : 2 ^ n ≤ a.val) :
    zeroPadUnitary U a (liftReg c) = 0 := by
  simp [zeroPadUnitary, liftReg, not_lt_of_ge ha, c.isLt]

theorem zeroPadUnitary_crossLH {n : ℕ} (U : LocalMatrix n)
    (a : Register n) (c : Register (n + 1)) (hc : 2 ^ n ≤ c.val) :
    zeroPadUnitary U (liftReg a) c = 0 := by
  simp [zeroPadUnitary, liftReg, a.isLt, not_lt_of_ge hc]

theorem zeroPadUnitary_isUnitary {n : ℕ} {U : LocalMatrix n}
    (hU : IsLocalUnitary U) : IsLocalUnitary (zeroPadUnitary U) := by
  classical
  intro j k
  by_cases hj : j.val < 2 ^ n <;> by_cases hk : k.val < 2 ^ n
  · let j' : Register n := ⟨j.val, hj⟩
    let k' : Register n := ⟨k.val, hk⟩
    have ej : liftReg j' = j := Fin.ext rfl
    have ek : liftReg k' = k := Fin.ext rfl
    rw [← ej, ← ek]
    have hsum := sum_liftReg (n := n)
      (fun i : Register (n + 1) =>
        conj (zeroPadUnitary U i (liftReg j')) * zeroPadUnitary U i (liftReg k'))
      (by intro i hi; rw [zeroPadUnitary_crossHL U i j' hi]; simp)
    rw [hsum]
    simp only [zeroPadUnitary_low]
    rw [hU j' k']
    have eqv : liftReg j' = liftReg k' ↔ j' = k' := by
      constructor
      · intro h
        apply Fin.ext
        exact congrArg (fun x : Register (n + 1) => x.val) h
      · intro h
        rw [h]
    simp only [eqv]
  · have hne : j ≠ k := by
      intro h
      subst k
      exact hk hj
    simp only [hne, if_false]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < 2 ^ n <;> simp [zeroPadUnitary, hi, hj, hk]
  · have hne : j ≠ k := by
      intro h
      subst k
      exact hj hk
    simp only [hne, if_false]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < 2 ^ n <;> simp [zeroPadUnitary, hi, hj, hk]
  · have hcol (i : Register (n + 1)) (a : Register (n + 1))
        (ha : ¬ a.val < 2 ^ n) :
        zeroPadUnitary U i a = if i = a then 1 else 0 := by
      by_cases hi : i.val < 2 ^ n
      · have hne : i ≠ a := by intro h; exact ha (h ▸ hi)
        simp [zeroPadUnitary, hi, ha, hne]
      · simp [zeroPadUnitary, hi, ha]
    simp_rw [hcol _ j hj, hcol _ k hk]
    by_cases h : j = k
    · subst k
      simp [apply_ite]
    · simp only [h, if_false]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = j
      · subst i
        simp [h]
      · simp [hi]

theorem zeroPadLeft_cbState {n m r : ℕ} (μ : Fin r → ℝ) (hr : r ≤ 2 ^ n) :
    zeroPadLeft (cbState (nA := n) (nB := m) μ) =
      cbState (nA := n + 1) (nB := m) μ := by
  funext a b
  by_cases ha : a.val < 2 ^ n
  · simp [zeroPadLeft, cbState, ha]
  · have hn : ¬ a.val < r := by omega
    simp [zeroPadLeft, cbState, ha, hn]

theorem zeroPadLeft_localAction {n m : ℕ} (U : LocalMatrix n) (V : LocalMatrix m)
    (ψ : State n m) :
    localAction (zeroPadUnitary U) V (zeroPadLeft ψ) =
      zeroPadLeft (localAction U V ψ) := by
  classical
  funext a b
  by_cases ha : a.val < 2 ^ n
  · let a' : Register n := ⟨a.val, ha⟩
    have ea : liftReg a' = a := Fin.ext rfl
    rw [← ea, zeroPadLeft_low]
    unfold localAction
    rw [sum_liftReg (n := n) (fun c : Register (n + 1) =>
      ∑ d : Register m, zeroPadUnitary U (liftReg a') c * V b d * zeroPadLeft ψ c d)
      (by intro c hc
          have hzero : ∀ d : Register m, zeroPadLeft ψ c d = 0 :=
            fun d => zeroPadLeft_high ψ c d hc
          simp [hzero])]
    simp only [zeroPadUnitary_low, zeroPadLeft_low]
  · rw [zeroPadLeft_high _ a b (Nat.le_of_not_gt ha)]
    unfold localAction
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro d _
    by_cases hc : c.val < 2 ^ n
    · simp [zeroPadUnitary, ha, hc]
    · rw [zeroPadLeft_high _ c d (Nat.le_of_not_gt hc)]
      simp


theorem left_transport (nA nB r : ℕ) (_hnA : 1 ≤ nA) (_hnB : 1 ≤ nB)
    (hrA : r ≤ 2 ^ nA) (_hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ)
    (U : LocalMatrix nA) (V : LocalMatrix nB)
    (hU : IsLocalUnitary U) (_hV : IsLocalUnitary V) :
    ∃ W : LocalMatrix (nA + 1), IsLocalUnitary W ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := nA + 1) (nB := nB) μ) ∧
      stabilizerEntropy (localAction U V
        (cbState (nA := nA) (nB := nB) μ)) =
        stabilizerEntropy (localAction W V (cbState μ)) := by
  refine ⟨zeroPadUnitary U, zeroPadUnitary_isUnitary hU, ?_, ?_⟩
  · rw [← zeroPadLeft_cbState μ hrA, stabilizerEntropy_zeroPadLeft]
  · rw [← zeroPadLeft_cbState μ hrA, zeroPadLeft_localAction,
      stabilizerEntropy_zeroPadLeft]

/-- Exchange the tensor factors without complex conjugation. -/
def swapState {n m : ℕ} (ψ : State n m) : State m n :=
  fun b a => ψ a b

theorem swapState_cbState {n m r : ℕ} (μ : Fin r → ℝ) :
    swapState (cbState (nA := n) (nB := m) μ) =
      cbState (nA := m) (nB := n) μ := by
  funext b a
  by_cases h : a.val = b.val
  · by_cases ha : a.val < r
    · have hb : b.val < r := by omega
      simp [swapState, cbState, ha, hb, h]
    · have hb : ¬ b.val < r := by omega
      simp [swapState, cbState, ha, hb]
  · have h' : b.val ≠ a.val := Ne.symm h
    simp [swapState, cbState, h, h']

theorem swapState_localAction {n m : ℕ} (U : LocalMatrix n)
    (V : LocalMatrix m) (ψ : State n m) :
    swapState (localAction U V ψ) = localAction V U (swapState ψ) := by
  classical
  funext b a
  simp only [swapState, localAction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem pauliExpectation_swapState {n m : ℕ} (ψ : State n m)
    (p : Fin m → Fin 4) (q : Fin n → Fin 4) :
    pauliExpectation (swapState ψ) p q = pauliExpectation ψ q p := by
  classical
  unfold pauliExpectation
  apply congrArg Complex.re
  simp only [swapState]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem stabilizerPurity_swapState {n m : ℕ} (ψ : State n m) :
    stabilizerPurity (swapState ψ) = stabilizerPurity ψ := by
  classical
  unfold stabilizerPurity
  simp only [pauliExpectation_swapState]
  rw [Finset.sum_comm, Nat.add_comm m n]

theorem stabilizerEntropy_swapState {n m : ℕ} (ψ : State n m) :
    stabilizerEntropy (swapState ψ) = stabilizerEntropy ψ := by
  unfold stabilizerEntropy
  rw [stabilizerPurity_swapState]

theorem right_transport (nA nB r : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ)
    (U : LocalMatrix nA) (V : LocalMatrix nB)
    (hU : IsLocalUnitary U) (hV : IsLocalUnitary V) :
    ∃ Z : LocalMatrix (nB + 1), IsLocalUnitary Z ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := nA) (nB := nB + 1) μ) ∧
      stabilizerEntropy (localAction U V
        (cbState (nA := nA) (nB := nB) μ)) =
        stabilizerEntropy (localAction U Z (cbState μ)) := by
  obtain ⟨Z, hZ, hc, ho⟩ := left_transport nB nA r hnB hnA hrB hrA μ V U hV hU
  refine ⟨Z, hZ, ?_, ?_⟩
  · calc
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
          stabilizerEntropy (swapState (cbState (nA := nA) (nB := nB) μ)) :=
        (stabilizerEntropy_swapState _).symm
      _ = stabilizerEntropy (cbState (nA := nB) (nB := nA) μ) := by rw [swapState_cbState]
      _ = stabilizerEntropy (cbState (nA := nB + 1) (nB := nA) μ) := hc
      _ = stabilizerEntropy (swapState (cbState (nA := nA) (nB := nB + 1) μ)) := by rw [swapState_cbState]
      _ = stabilizerEntropy (cbState (nA := nA) (nB := nB + 1) μ) :=
        stabilizerEntropy_swapState _
  · calc
      stabilizerEntropy (localAction U V (cbState (nA := nA) (nB := nB) μ)) =
          stabilizerEntropy (swapState (localAction U V (cbState (nA := nA) (nB := nB) μ))) :=
        (stabilizerEntropy_swapState _).symm
      _ = stabilizerEntropy (localAction V U (cbState (nA := nB) (nB := nA) μ)) := by
        rw [swapState_localAction, swapState_cbState]
      _ = stabilizerEntropy (localAction Z U (cbState (nA := nB + 1) (nB := nA) μ)) := ho
      _ = stabilizerEntropy (swapState (localAction U Z (cbState (nA := nA) (nB := nB + 1) μ))) := by
        rw [swapState_localAction, swapState_cbState]
      _ = stabilizerEntropy (localAction U Z (cbState (nA := nA) (nB := nB + 1) μ)) :=
        stabilizerEntropy_swapState _

/-- Single-qubit zero-ancilla transport on either register. No optimality
hypothesis appears here. -/
def H2 : Prop :=
  (∀ (nA nB r : ℕ), 1 ≤ nA → 1 ≤ nB →
    r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ) (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    ∃ W : LocalMatrix (nA + 1), IsLocalUnitary W ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := nA + 1) (nB := nB) μ) ∧
      stabilizerEntropy (localAction U V
        (cbState (nA := nA) (nB := nB) μ)) =
        stabilizerEntropy (localAction W V (cbState μ))) ∧
  (∀ (nA nB r : ℕ), 1 ≤ nA → 1 ≤ nB →
    r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ) (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    ∃ Z : LocalMatrix (nB + 1), IsLocalUnitary Z ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := nA) (nB := nB + 1) μ) ∧
      stabilizerEntropy (localAction U V
        (cbState (nA := nA) (nB := nB) μ)) =
        stabilizerEntropy (localAction U Z (cbState μ)))

theorem transport_proved : H2 := ⟨left_transport, right_transport⟩

theorem oneStep_suffices (h1 : H1) (h2 : H2) :
    ∀ (d nA nB r : ℕ), (nA - nB) + (nB - nA) = d →
    1 ≤ nA → 1 ≤ nB → 0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) ≤
      stabilizerEntropy (localAction U V (cbState μ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro nA nB r hd hnA hnB hr hrA hrB μ hp ha hnorm U V hU hV
    rcases lt_trichotomy nA nB with hlt | heq | hgt
    · rcases h2.1 nA nB r hnA hnB hrA hrB μ U V hU hV with
        ⟨W, hW, hc, ho⟩
      rw [hc, ho]
      have hle : r ≤ 2 ^ (nA + 1) := by rw [pow_succ]; omega
      exact ih ((nA + 1 - nB) + (nB - (nA + 1))) (by omega)
        (nA + 1) nB r rfl (by omega) hnB hr hle hrB μ hp ha hnorm W V hW hV
    · subst nB
      exact h1 nA r hnA hr hrA μ hp ha hnorm U V hU hV
    · rcases h2.2 nA nB r hnA hnB hrA hrB μ U V hU hV with
        ⟨Z, hZ, hc, ho⟩
      rw [hc, ho]
      have hle : r ≤ 2 ^ (nB + 1) := by rw [pow_succ]; omega
      exact ih ((nA - (nB + 1)) + (nB + 1 - nA)) (by omega)
        nA (nB + 1) r rfl hnA (by omega) hr hrA hle μ hp ha hnorm U Z hU hZ

theorem main : H1 → H2 →
    type_of% @OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.main := by
  intro h1 h2
  intro nA nB r hnA hnB hr hrA hrB μ hμpos hμanti hμnorm ψ _hψunit
    A B hA hB hψ U V hU hV
  rw [hψ, localAction_comp]
  exact oneStep_suffices h1 h2 _ nA nB r rfl hnA hnB hr hrA hrB μ
    hμpos hμanti hμnorm (localMul U A) (localMul V B)
    (localMul_unitary hU hA) (localMul_unitary hV hB)

theorem balanced_suffices : H1 →
    type_of% @OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.main := by
  intro h1
  exact main h1 transport_proved

theorem balanced_transport (h2 : H2) :
    ∀ (d nA nB r : ℕ), (nA - nB) + (nB - nA) = d →
    1 ≤ nA → 1 ≤ nB → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ) (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    ∃ n : ℕ, 1 ≤ n ∧ r ≤ 2 ^ n ∧
      ∃ W Z : LocalMatrix n, IsLocalUnitary W ∧ IsLocalUnitary Z ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := n) (nB := n) μ) ∧
      stabilizerEntropy (localAction U V
        (cbState (nA := nA) (nB := nB) μ)) =
        stabilizerEntropy (localAction W Z (cbState (nA := n) (nB := n) μ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro nA nB r hd hnA hnB hrA hrB μ U V hU hV
    rcases lt_trichotomy nA nB with hlt | heq | hgt
    · rcases h2.1 nA nB r hnA hnB hrA hrB μ U V hU hV with
        ⟨W, hW, hc, ho⟩
      have hle : r ≤ 2 ^ (nA + 1) := by rw [pow_succ]; omega
      obtain ⟨n, hn, hrn, Y, Z, hY, hZ, hc', ho'⟩ :=
        ih ((nA + 1 - nB) + (nB - (nA + 1))) (by omega)
          (nA + 1) nB r rfl (by omega) hnB hle hrB μ W V hW hV
      exact ⟨n, hn, hrn, Y, Z, hY, hZ, hc.trans hc', ho.trans ho'⟩
    · subst nB
      exact ⟨nA, hnA, hrA, U, V, hU, hV, rfl, rfl⟩
    · rcases h2.2 nA nB r hnA hnB hrA hrB μ U V hU hV with
        ⟨Z, hZ, hc, ho⟩
      have hle : r ≤ 2 ^ (nB + 1) := by rw [pow_succ]; omega
      obtain ⟨n, hn, hrn, W, Y, hW, hY, hc', ho'⟩ :=
        ih ((nA - (nB + 1)) + (nB + 1 - nA)) (by omega)
          nA (nB + 1) r rfl hnA (by omega) hrA hle μ U Z hU hZ
      exact ⟨n, hn, hrn, W, Y, hW, hY, hc.trans hc', ho.trans ho'⟩

/-- The exact H2 statement of the submitted R2 reduction. -/
theorem original_transport :
    ∀ (nA nB r : ℕ), 1 ≤ nA → 1 ≤ nB →
    r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ),
    ∀ (A U : LocalMatrix nA) (B V : LocalMatrix nB),
    IsLocalUnitary A → IsLocalUnitary B →
    IsLocalUnitary U → IsLocalUnitary V →
    ∃ n : ℕ, 1 ≤ n ∧ r ≤ 2 ^ n ∧
      ∃ W Z : LocalMatrix n,
      IsLocalUnitary W ∧ IsLocalUnitary Z ∧
      stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) =
        stabilizerEntropy (cbState (nA := n) (nB := n) μ) ∧
      stabilizerEntropy (localAction U V (localAction A B
        (cbState (nA := nA) (nB := nB) μ))) =
        stabilizerEntropy (localAction W Z
          (cbState (nA := n) (nB := n) μ)) := by
  intro nA nB r hnA hnB hrA hrB μ A U B V hA hB hU hV
  rw [localAction_comp]
  exact balanced_transport transport_proved _ nA nB r rfl hnA hnB hrA hrB μ
    (localMul U A) (localMul V B) (localMul_unitary hU hA) (localMul_unitary hV hB)

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2

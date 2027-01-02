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

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2

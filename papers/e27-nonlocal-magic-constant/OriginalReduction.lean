-- SPDX-License-Identifier: Apache-2.0
import OMAStatements.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

-- Credit: @vexpaer
-- Source: https://arxiv.org/abs/2609.13106
-- Candidate reduction: balanced registers suffice by padding with |0>.
-- Submitted in PR #437033.

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators

/-- Only equal-size registers and computational-basis input are needed. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 0 < r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W Z : LocalMatrix n), IsLocalUnitary W → IsLocalUnitary Z →
    stabilizerEntropy (cbState (nA := n) (nB := n) μ) ≤
      stabilizerEntropy (localAction W Z (cbState μ))

/-- Padding with local zero ancillas preserves both entropies and combines
the two successive local actions. This transport identity is independent of
optimality and even of normalization of the Schmidt coefficients. -/
def H2 : Prop :=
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
          (cbState (nA := n) (nB := n) μ))

theorem main : H1 → H2 →
    type_of% @OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro nA nB r hnA hnB hr hrA hrB μ hμpos hμanti hμnorm ψ _hψunit
    A B hA hB hψ U V hU hV
  rcases h2 nA nB r hnA hnB hrA hrB μ A U B V hA hB hU hV with
    ⟨n, hn, hrn, W, Z, hW, hZ, hcb, hout⟩
  rw [hψ, hcb, hout]
  exact h1 n r hn hr hrn μ hμpos hμanti hμnorm W Z hW hZ

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2

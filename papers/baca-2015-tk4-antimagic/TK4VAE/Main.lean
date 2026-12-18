/-
TK4VAE/Main.lean
Pure Init-only Lean 4.36.0 complete resolution of Conjecture 21 of
Bača, Semaničová-Feňovčíková, Wang & Zhang (2015):
  t K_4 admits an (a, 1)-VAE labeling (and equivalently an E-SVMT labeling)
  if and only if t ≥ 2.
-/

import TK4VAE.Defs
import TK4VAE.Impossibility
import TK4VAE.EvenCase
import TK4VAE.OddCase

namespace TK4VAE

/-- Explicit `(7*t + 2, 1)`-VAE labeling for every `t ≥ 2`. -/
theorem exists_a1vae_of_ge_two (t : Nat) (ht : 2 ≤ t) :
    ∃ g, IsA1VAELabeling t (7 * t + 2) g := by
  by_cases heven : t % 2 = 0
  · have hm : 1 ≤ t / 2 := by omega
    have hteq : t = 2 * (t / 2) := by omega
    rw [hteq]
    exact ⟨evenEdgeLabel (t / 2), exists_a1vae_even (t / 2) hm⟩
  · by_cases ht3 : t = 3
    · subst ht3
      exact ⟨threeEdgeLabel, exists_a1vae_three⟩
    · have hm : 1 ≤ (t - 3) / 2 := by omega
      have hteq : t = 2 * ((t - 3) / 2) + 3 := by omega
      rw [hteq]
      exact ⟨oddGe5EdgeLabel ((t - 3) / 2), exists_a1vae_odd_ge5 ((t - 3) / 2) hm⟩

/-- Complete characterization of `(a, 1)`-VAE labelings of `t K_4` for all `t ≥ 1`. -/
theorem conjecture21_complete_characterization (t : Nat) (ht : 1 ≤ t) :
    (∃ a g, IsA1VAELabeling t a g) ↔ 2 ≤ t := by
  constructor
  · intro hex
    by_cases h1 : t = 1
    · subst h1
      exact absurd hex not_exists_a1vae_one
    · omega
  · intro ht2
    have ⟨g, hg⟩ := exists_a1vae_of_ge_two t ht2
    exact ⟨7 * t + 2, g, hg⟩

/-- Complete characterization of E-SVMT (strong VMT) labelings of `t K_4` for all `t ≥ 1`. -/
theorem conjecture21_esvmt_characterization (t : Nat) (ht : 1 ≤ t) :
    (∃ k fV fE, IsESVMTLabeling t k fV fE) ↔ 2 ≤ t := by
  constructor
  · intro hex
    by_cases h1 : t = 1
    · subst h1
      exact absurd hex not_exists_esvmt_one
    · omega
  · intro ht2
    have ⟨g, hg⟩ := exists_a1vae_of_ge_two t ht2
    exact ⟨17 * t + 2, _, g, by
      have h := a1vae_to_esvmt ht hg
      have heq : 10 * t + (7 * t + 2) = 17 * t + 2 := by omega
      rwa [heq] at h⟩

end TK4VAE

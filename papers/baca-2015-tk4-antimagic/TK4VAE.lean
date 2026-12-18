/-
TK4VAE.lean
Root module for the complete Lean 4.36.0 formalization of
Bača, Semaničová-Feňovčíková, Wang & Zhang (2015) Conjecture 21:
t K_4 admits an (a, 1)-VAE labeling (and E-SVMT labeling) iff t ≥ 2.
-/

import TK4VAE.Defs
import TK4VAE.Impossibility
import TK4VAE.EvenCase
import TK4VAE.OddCase
import TK4VAE.Main

#print axioms TK4VAE.not_exists_a1vae_one
#print axioms TK4VAE.exists_a1vae_of_ge_two
#print axioms TK4VAE.conjecture21_complete_characterization
#print axioms TK4VAE.conjecture21_esvmt_characterization

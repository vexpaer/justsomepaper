import VolkmannWSR3Trees.RootedTree
import VolkmannWSR3Trees.SimpleGraphTree
import VolkmannWSR3Trees.ExtremalFamily

/-!
# Volkmann's Conjecture (2021) on Weak Signed Roman 3-Domination in Trees

Main results (pure Lean 4.36.0, zero Mathlib, zero `sorry`, standard axioms only):
1. `VolkmannWSR3.volkmann_wsr3_tree_bound`:
   For every finite tree `G` of order `n ≥ 2` and every WSR3DF `f : Fin n → {-1, 1, 2}`,
   `5 * graphWeight f ≥ 4 * n + 7` (i.e. `γ_{wsR}^3(G) ≥ (4n + 7) / 5`).
2. `VolkmannWSR3.volkmann_sr3_tree_bound`:
   Corollary for signed Roman 3-domination: `γ_{sR}^3(G) ≥ (4n + 7) / 5`.
3. `VolkmannWSR3.extremal_sharpness`:
   For every `t : Nat`, `extremalTree t` is a tree of order `n = 5t + 2` admitting an
   SR3DF (and WSR3DF) of exact weight `4t + 3`, achieving `5 * ω(f) = 4 * n + 7`.
-/

#print axioms VolkmannWSR3.rooted_tree_wsr3_bound
#print axioms VolkmannWSR3.volkmann_wsr3_tree_bound
#print axioms VolkmannWSR3.volkmann_sr3_tree_bound
#print axioms VolkmannWSR3.extremal_sharpness

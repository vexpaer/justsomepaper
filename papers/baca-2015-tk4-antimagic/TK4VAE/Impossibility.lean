/-
TK4VAE/Impossibility.lean
Pure Init-only Lean 4.36.0 proof that K_4 (t = 1) admits no (a, 1)-VAE labeling
and no E-SVMT labeling.
-/

import TK4VAE.Defs

namespace TK4VAE

/-- Sum of all 4 vertex weights in a single copy of `K_4` equals twice the sum of its 6 edges. -/
theorem sum_weights_eq_twice_edges (g : Nat → Nat → Nat) (i : Nat) :
    vertexWeight g i 0 + vertexWeight g i 1 + vertexWeight g i 2 + vertexWeight g i 3 =
    2 * (g i 0 + g i 1 + g i 2 + g i 3 + g i 4 + g i 5) := by
  dsimp [vertexWeight]
  omega

/-- Key algebraic identity for `K_4`: `(w0 + w3) + 2 * z' = (w1 + w2) + 2 * z`,
    so `w0 + w3 = w1 + w2` forces `z = z'`. -/
theorem pair_sum_diff_eq (g : Nat → Nat → Nat) (i : Nat) :
    (vertexWeight g i 0 + vertexWeight g i 3) + 2 * g i 5 =
    (vertexWeight g i 1 + vertexWeight g i 2) + 2 * g i 4 ∧
    (vertexWeight g i 0 + vertexWeight g i 2) + 2 * g i 3 =
    (vertexWeight g i 1 + vertexWeight g i 3) + 2 * g i 2 ∧
    (vertexWeight g i 0 + vertexWeight g i 1) + 2 * g i 1 =
    (vertexWeight g i 2 + vertexWeight g i 3) + 2 * g i 0 := by
  dsimp [vertexWeight]
  omega

/-- Any 4 distinct integers in `{a, a+1, a+2, a+3}` must have a pair-partition
    with equal pair sums `a + (a+3) = (a+1) + (a+2)`. -/
private theorem four_consecutive_equal_pair_sum (a w0 w1 w2 w3 : Nat)
    (h0 : a ≤ w0 ∧ w0 ≤ a + 3) (h1 : a ≤ w1 ∧ w1 ≤ a + 3)
    (h2 : a ≤ w2 ∧ w2 ≤ a + 3) (h3 : a ≤ w3 ∧ w3 ≤ a + 3)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) :
    w0 + w1 = w2 + w3 ∨ w0 + w2 = w1 + w3 ∨ w0 + w3 = w1 + w2 := by
  omega

/-- `K_4` (`t = 1`) admits no `(a, 1)`-VAE labeling for any `a`. -/
theorem not_exists_a1vae_one : ¬ ∃ a g, IsA1VAELabeling 1 a g := by
  rintro ⟨a, g, hg⟩
  have hr0 := hg.weight_range 0 0 (by omega)
  have hr1 := hg.weight_range 0 1 (by omega)
  have hr2 := hg.weight_range 0 2 (by omega)
  have hr3 := hg.weight_range 0 3 (by omega)
  have h01 : vertexWeight g 0 0 ≠ vertexWeight g 0 1 := fun h => by
    have := (hg.weight_inj 0 0 0 1 (by omega) (by omega) h).2; contradiction
  have h02 : vertexWeight g 0 0 ≠ vertexWeight g 0 2 := fun h => by
    have := (hg.weight_inj 0 0 0 2 (by omega) (by omega) h).2; contradiction
  have h03 : vertexWeight g 0 0 ≠ vertexWeight g 0 3 := fun h => by
    have := (hg.weight_inj 0 0 0 3 (by omega) (by omega) h).2; contradiction
  have h12 : vertexWeight g 0 1 ≠ vertexWeight g 0 2 := fun h => by
    have := (hg.weight_inj 0 1 0 2 (by omega) (by omega) h).2; contradiction
  have h13 : vertexWeight g 0 1 ≠ vertexWeight g 0 3 := fun h => by
    have := (hg.weight_inj 0 1 0 3 (by omega) (by omega) h).2; contradiction
  have h23 : vertexWeight g 0 2 ≠ vertexWeight g 0 3 := fun h => by
    have := (hg.weight_inj 0 2 0 3 (by omega) (by omega) h).2; contradiction
  have heq := four_consecutive_equal_pair_sum a _ _ _ _ hr0 hr1 hr2 hr3 h01 h02 h03 h12 h13 h23
  have ⟨hZ, hY, hX⟩ := pair_sum_diff_eq g 0
  rcases heq with h | h | h
  · have : g 0 0 = g 0 1 := by omega
    have := (hg.edge_inj 0 0 0 1 (by omega) (by omega) (by omega) (by omega) this).2
    omega
  · have : g 0 2 = g 0 3 := by omega
    have := (hg.edge_inj 0 2 0 3 (by omega) (by omega) (by omega) (by omega) this).2
    omega
  · have : g 0 4 = g 0 5 := by omega
    have := (hg.edge_inj 0 4 0 5 (by omega) (by omega) (by omega) (by omega) this).2
    omega

/-- `K_4` (`t = 1`) admits no E-SVMT labeling for any `k`. -/
theorem not_exists_esvmt_one : ¬ ∃ k fV fE, IsESVMTLabeling 1 k fV fE := by
  rintro ⟨k, fV, fE, hf⟩
  have hv := (hf.vertex_range 0 0 (by omega)).1
  have he0 := (hf.edge_range 0 0 (by omega) (by omega)).1
  have he2 := (hf.edge_range 0 2 (by omega) (by omega)).1
  have he4 := (hf.edge_range 0 4 (by omega) (by omega)).1
  have hm := hf.magic 0 0 (by omega)
  dsimp [totalVertexWeight, vertexWeight] at hm
  have hk : 10 ≤ k := by omega
  exact not_exists_a1vae_one ⟨k - 10, fE, esvmt_to_a1vae (by omega) hk hf⟩

end TK4VAE

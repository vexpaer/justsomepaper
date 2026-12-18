/-
TK4VAE/Defs.lean
Pure Init-only Lean 4.36.0 definitions for (a, 1)-vertex-antimagic edge (VAE)
and E-super vertex-magic total (E-SVMT) labelings of t K_4.
-/

namespace TK4VAE

/-- Vertex weight of vertex `r : Fin 4` in copy `i` of `K_4` under edge labeling `g`.
    Edge indices in copy `i`:
    0: (0,1), 1: (2,3), 2: (0,2), 3: (1,3), 4: (0,3), 5: (1,2). -/
def vertexWeight (g : Nat → Nat → Nat) (i : Nat) (r : Fin 4) : Nat :=
  match r with
  | ⟨0, _⟩ => g i 0 + g i 2 + g i 4
  | ⟨1, _⟩ => g i 0 + g i 3 + g i 5
  | ⟨2, _⟩ => g i 1 + g i 2 + g i 5
  | ⟨3, _⟩ => g i 1 + g i 3 + g i 4

/-- An `(a, 1)`-vertex-antimagic edge labeling of `t K_4`. -/
structure IsA1VAELabeling (t a : Nat) (g : Nat → Nat → Nat) : Prop where
  edge_range : ∀ i k, i < t → k < 6 → 1 ≤ g i k ∧ g i k ≤ 6 * t
  edge_inj : ∀ i₁ k₁ i₂ k₂, i₁ < t → k₁ < 6 → i₂ < t → k₂ < 6 →
    g i₁ k₁ = g i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂
  weight_range : ∀ i (r : Fin 4), i < t →
    a ≤ vertexWeight g i r ∧ vertexWeight g i r ≤ a + 4 * t - 1
  weight_inj : ∀ i₁ (r₁ : Fin 4) i₂ (r₂ : Fin 4), i₁ < t → i₂ < t →
    vertexWeight g i₁ r₁ = vertexWeight g i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂

/-- Total vertex-plus-edge weight in an E-SVMT labeling. -/
def totalVertexWeight (fV : Nat → Fin 4 → Nat) (fE : Nat → Nat → Nat)
    (i : Nat) (r : Fin 4) : Nat :=
  fV i r + vertexWeight fE i r

/-- An E-super vertex-magic total (E-SVMT / strong VMT) labeling of `t K_4`
    with magic constant `k`. -/
structure IsESVMTLabeling (t k : Nat) (fV : Nat → Fin 4 → Nat) (fE : Nat → Nat → Nat) : Prop where
  edge_range : ∀ i c, i < t → c < 6 → 1 ≤ fE i c ∧ fE i c ≤ 6 * t
  edge_inj : ∀ i₁ c₁ i₂ c₂, i₁ < t → c₁ < 6 → i₂ < t → c₂ < 6 →
    fE i₁ c₁ = fE i₂ c₂ → i₁ = i₂ ∧ c₁ = c₂
  vertex_range : ∀ i (r : Fin 4), i < t →
    6 * t + 1 ≤ fV i r ∧ fV i r ≤ 10 * t
  vertex_inj : ∀ i₁ (r₁ : Fin 4) i₂ (r₂ : Fin 4), i₁ < t → i₂ < t →
    fV i₁ r₁ = fV i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂
  magic : ∀ i (r : Fin 4), i < t → totalVertexWeight fV fE i r = k

/-- Equivalence between `(a, 1)`-VAE and E-SVMT labelings of `t K_4`
    with `k = 10 * t + a` (when `a = 7 * t + 2`, `k = 17 * t + 2`). -/
theorem a1vae_to_esvmt {t a : Nat} {g : Nat → Nat → Nat}
    (_ht : 1 ≤ t) (hg : IsA1VAELabeling t a g) :
    IsESVMTLabeling t (10 * t + a) (fun i r => 10 * t + a - vertexWeight g i r) g where
  edge_range := hg.edge_range
  edge_inj := hg.edge_inj
  vertex_range := fun i r hi => by
    have ⟨hlo, hhi⟩ := hg.weight_range i r hi
    omega
  vertex_inj := fun i₁ r₁ i₂ r₂ hi₁ hi₂ heq => by
    have ⟨hlo₁, hhi₁⟩ := hg.weight_range i₁ r₁ hi₁
    have ⟨hlo₂, hhi₂⟩ := hg.weight_range i₂ r₂ hi₂
    have hweq : vertexWeight g i₁ r₁ = vertexWeight g i₂ r₂ := by omega
    exact hg.weight_inj i₁ r₁ i₂ r₂ hi₁ hi₂ hweq
  magic := fun i r hi => by
    have ⟨hlo, hhi⟩ := hg.weight_range i r hi
    dsimp [totalVertexWeight]
    omega

theorem esvmt_to_a1vae {t k : Nat} {fV : Nat → Fin 4 → Nat} {fE : Nat → Nat → Nat}
    (_ht : 1 ≤ t) (hk : 10 * t ≤ k) (hf : IsESVMTLabeling t k fV fE) :
    IsA1VAELabeling t (k - 10 * t) fE where
  edge_range := hf.edge_range
  edge_inj := hf.edge_inj
  weight_range := fun i r hi => by
    have ⟨hlo, hhi⟩ := hf.vertex_range i r hi
    have hm := hf.magic i r hi
    dsimp [totalVertexWeight] at hm
    omega
  weight_inj := fun i₁ r₁ i₂ r₂ hi₁ hi₂ hweq => by
    have hm₁ := hf.magic i₁ r₁ hi₁
    have hm₂ := hf.magic i₂ r₂ hi₂
    dsimp [totalVertexWeight] at hm₁ hm₂
    have hveq : fV i₁ r₁ = fV i₂ r₂ := by omega
    exact hf.vertex_inj i₁ r₁ i₂ r₂ hi₁ hi₂ hveq

end TK4VAE

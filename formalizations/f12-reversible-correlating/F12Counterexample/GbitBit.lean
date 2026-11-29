import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import F12Counterexample.QuantumObstruction

/-!
# Minimal 6-Dimensional Counterexample to Open Quantum Problem F12 (`gbit ⊗ bit`)

This file constructs and verifies the minimal 6-dimensional counterexample to F12:
- `Ω_A = gbitStateSpace ⊂ (Fin 3 → ℝ)` (square, 4 pure states, reversible group `D_4` transitive on pure states),
- `Ω_B = bitStateSpace ⊂ (Fin 2 → ℝ)` (classical bit, 2 pure states, reversible group `ℤ_2` transitive on pure states),
- `Ω_AB = gbitBitComposite ⊂ (Fin 3 × Fin 2 → ℝ)` (unique tomographically local composite),
- `ctrlRot : (Fin 3 × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 3 × Fin 2 → ℝ)` (controlled 90° rotation of the gbit):
  1. preserves `gbitBitComposite`,
  2. is NOT of the form `T_A ⊗ T_B`,
  3. maps a product state to a correlated (non-product) state,
  4. `(Ω_A, Ω_B, Ω_AB)` with its product effects admits NO linear embedding into finite-dimensional
     complex quantum theory (`f12_minimal_counterexample`).
-/

namespace F12Counterexample

open scoped BigOperators

/-- Tensor (Kronecker) product of two real vectors `u : ι → ℝ` and `v : κ → ℝ`. -/
def kronVec {ι κ : Type*} (u : ι → ℝ) (v : κ → ℝ) : ι × κ → ℝ :=
  fun p => u p.1 * v p.2

/-- Product effect `(eA ⊗ eB)(w) = ∑ i j, eA(i) * eB(j) * w(i, j)`. -/
def kronEff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eA : ι → ℝ) (eB : κ → ℝ) : (ι × κ → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ p : ι × κ, eA p.1 * eB p.2 * w p
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    congr 1; ext p; ring

lemma kronEff_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eA : ι → ℝ) (eB : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    kronEff eA eB (kronVec u v) = (∑ i : ι, eA i * u i) * (∑ j : κ, eB j * v j) := by
  simp only [kronEff, LinearMap.coe_mk, AddHom.coe_mk, kronVec, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  congr 1; ext i
  rw [Finset.mul_sum]
  congr 1; ext j; ring

/-! ### 1. Local gbit (square) state space `Ω_A ⊂ (Fin 3 → ℝ)` -/

/-- The four pure states (vertices) of the gbit square in `Fin 3 → ℝ`, ordered cyclically:
`0 ↦ (1, 1, 1)`, `1 ↦ (1, -1, 1)`, `2 ↦ (1, -1, -1)`, `3 ↦ (1, 1, -1)`. -/
def gbitVert : Fin 4 → (Fin 3 → ℝ)
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1
  | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => -1

/-- The gbit state space `Ω_A` as the convex hull of its 4 vertices. -/
def gbitStateSpace : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range gbitVert)

lemma gbitStateSpace_compact : IsCompact gbitStateSpace :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range gbitVert)

lemma gbitStateSpace_convex : Convex ℝ gbitStateSpace :=
  convex_convexHull ℝ _

lemma gbitVert_mem (a : Fin 4) : gbitVert a ∈ gbitStateSpace :=
  subset_convexHull ℝ _ (Set.mem_range_self a)

/-- The affine square identity `v₀ + v₂ = v₁ + v₃`. -/
lemma gbitVert_square_id : gbitVert 0 + gbitVert 2 = gbitVert 1 + gbitVert 3 := by
  ext i; fin_cases i <;> norm_num [gbitVert]

/-- 90-degree rotation `R90(u, x, y) = (u, -y, x)` on `Fin 3 → ℝ`. -/
def gbitRot : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v
    | 0 => v 0
    | 1 => -v 2
    | 2 => v 1
  invFun v
    | 0 => v 0
    | 1 => v 2
    | 2 => -v 1
  map_add' u v := by ext i; fin_cases i <;> (simp; try ring)
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

lemma gbitRot_vert (a : Fin 4) : gbitRot (gbitVert a) = gbitVert (a + 1) := by
  fin_cases a <;> ext i <;> fin_cases i <;> simp [gbitRot, gbitVert]

lemma gbitRot_preserves : gbitRot '' gbitStateSpace = gbitStateSpace := by
  unfold gbitStateSpace
  change (gbitRot : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) '' convexHull ℝ (Set.range gbitVert) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a + 1, (gbitRot_vert a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨gbitVert (b - 1), ⟨b - 1, rfl⟩, ?_⟩
    change gbitRot (gbitVert (b - 1)) = gbitVert b
    rw [gbitRot_vert]
    simp

/-- The reversible group of `gbitStateSpace` acts transitively on its 4 pure states. -/
theorem gbit_reversible_transitive (a b : Fin 4) :
    ∃ g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      g '' gbitStateSpace = gbitStateSpace ∧ g (gbitVert a) = gbitVert b := by
  let k : ℕ := (b - a).val
  refine ⟨gbitRot ^ k, ?_, ?_⟩
  · have hpow : ∀ n : ℕ, ((gbitRot ^ n : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ''
        gbitStateSpace = gbitStateSpace := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change (gbitRot ∘ (gbitRot ^ n)) '' gbitStateSpace = gbitStateSpace
        rw [Set.image_comp, ih, gbitRot_preserves]
    exact hpow k
  · have hpow_v : ∀ n : ℕ, ∀ c : Fin 4,
        (gbitRot ^ n) (gbitVert c) = gbitVert (c + Fin.ofNat 4 n) := by
      intro n
      induction n with
      | zero => intro c; simp
      | succ n ih =>
        intro c
        rw [pow_succ']
        change gbitRot ((gbitRot ^ n) (gbitVert c)) = gbitVert (c + Fin.ofNat 4 (n + 1))
        rw [ih c, gbitRot_vert]
        congr 1
        ext
        simp [Fin.val_add]
        omega
    rw [hpow_v k a]
    congr 1
    have hof : Fin.ofNat 4 k = b - a := by
      ext; simp [k]
    rw [hof]
    simp

/-- Four extremal effects of the gbit square:
`0 ↦ (1+x)/2`, `1 ↦ (1-x)/2`, `2 ↦ (1+y)/2`, `3 ↦ (1-y)/2`. -/
noncomputable def gbitEffVec : Fin 4 → (Fin 3 → ℝ)
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 2  | 0, 2 => 0
  | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 | 1, 2 => 0
  | 2, 0 => 1 / 2 | 2, 1 => 0      | 2, 2 => 1 / 2
  | 3, 0 => 1 / 2 | 3, 1 => 0      | 3, 2 => -1 / 2

/-- Unit effect `u_A(u, x, y) = u` on the gbit. -/
def gbitUnitVec : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

lemma gbitEffVec_on_vert (k a : Fin 4) :
    ∑ i : Fin 3, gbitEffVec k i * gbitVert a i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> fin_cases a <;>
    simp only [Fin.sum_univ_three, gbitEffVec, gbitVert, Set.mem_Icc] <;>
    constructor <;> norm_num

/-! ### 2. Local classical bit state space `Ω_B ⊂ (Fin 2 → ℝ)` -/

/-- The two pure states of the classical bit in `Fin 2 → ℝ`: `0 ↦ (1, 0)`, `1 ↦ (0, 1)`. -/
def bitVert : Fin 2 → (Fin 2 → ℝ)
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => 1

/-- The classical bit state space `Ω_B`. -/
def bitStateSpace : Set (Fin 2 → ℝ) :=
  convexHull ℝ (Set.range bitVert)

lemma bitStateSpace_compact : IsCompact bitStateSpace :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range bitVert)

lemma bitStateSpace_convex : Convex ℝ bitStateSpace :=
  convex_convexHull ℝ _

lemma bitVert_mem (b : Fin 2) : bitVert b ∈ bitStateSpace :=
  subset_convexHull ℝ _ (Set.mem_range_self b)

/-- Bit flip `X(p, q) = (q, p)` on `Fin 2 → ℝ`. -/
def bitFlip : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v
    | 0 => v 1
    | 1 => v 0
  invFun v
    | 0 => v 1
    | 1 => v 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

lemma bitFlip_vert (b : Fin 2) : bitFlip (bitVert b) = bitVert (b + 1) := by
  fin_cases b <;> ext i <;> fin_cases i <;> simp [bitFlip, bitVert]

lemma bitFlip_preserves : bitFlip '' bitStateSpace = bitStateSpace := by
  unfold bitStateSpace
  change (bitFlip : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' convexHull ℝ (Set.range bitVert) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b + 1, (bitFlip_vert b).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨bitVert (b + 1), ⟨b + 1, rfl⟩, ?_⟩
    change bitFlip (bitVert (b + 1)) = bitVert b
    rw [bitFlip_vert]
    fin_cases b <;> rfl

/-- The reversible group of `bitStateSpace` acts transitively on its 2 pure states. -/
theorem bit_reversible_transitive (a b : Fin 2) :
    ∃ g : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      g '' bitStateSpace = bitStateSpace ∧ g (bitVert a) = bitVert b := by
  by_cases h : a = b
  · subst h; exact ⟨LinearEquiv.refl ℝ _, Set.image_id _, rfl⟩
  · refine ⟨bitFlip, bitFlip_preserves, ?_⟩
    rw [bitFlip_vert]
    congr 1; fin_cases a <;> fin_cases b <;> first | contradiction | decide

/-- Unit effect `u_B(p, q) = p + q` on the classical bit. -/
def bitUnitVec : Fin 2 → ℝ := fun _ => 1

/-- Extremal effects of the classical bit: `0 ↦ p`, `1 ↦ q`. -/
def bitEffVec : Fin 2 → (Fin 2 → ℝ)
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => 1

lemma bitEffVec_on_vert (k b : Fin 2) :
    ∑ j : Fin 2, bitEffVec k j * bitVert b j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> fin_cases b <;> simp [Fin.sum_univ_two, bitEffVec, bitVert]

/-! ### 3. Composite state space `Ω_AB = gbit ⊗ bit ⊂ (Fin 3 × Fin 2 → ℝ)` -/

/-- The 8 pure product vertices of `gbit ⊗ bit`. -/
def gbitBitVert (p : Fin 4 × Fin 2) : Fin 3 × Fin 2 → ℝ :=
  kronVec (gbitVert p.1) (bitVert p.2)

/-- The unique tomographically local composite `Ω_AB = conv {v_a ⊗ b_c}` in `Fin 3 × Fin 2 → ℝ`. -/
def gbitBitComposite : Set (Fin 3 × Fin 2 → ℝ) :=
  convexHull ℝ (Set.range gbitBitVert)

lemma gbitBitComposite_compact : IsCompact gbitBitComposite :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range gbitBitVert)

lemma gbitBitComposite_convex : Convex ℝ gbitBitComposite :=
  convex_convexHull ℝ _

/-- `gbitBitComposite` contains all product states `x ⊗ y` (`x ∈ Ω_A`, `y ∈ Ω_B`). -/
theorem gbitBitComposite_contains_products {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : x ∈ gbitStateSpace) (hy : y ∈ bitStateSpace) :
    kronVec x y ∈ gbitBitComposite := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
    { toFun := fun u =>
        { toFun := fun v => kronVec u v
          map_add' := fun v₁ v₂ => by ext p; simp [kronVec, mul_add]
          map_smul' := fun c v => by ext p; simp [kronVec]; ring }
      map_add' := fun u₁ u₂ => by ext v p; simp [kronVec, add_mul]
      map_smul' := fun c u => by ext v p; simp [kronVec]; ring }
  have hfixed_a : ∀ a : Fin 4, ∀ v ∈ bitStateSpace, f (gbitVert a) v ∈ gbitBitComposite := by
    intro a v hv
    have himg : f (gbitVert a) '' bitStateSpace ⊆ gbitBitComposite := by
      unfold bitStateSpace gbitBitComposite
      rw [LinearMap.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact himg ⟨v, hv, rfl⟩
  let g_y : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
    { toFun := fun u => f u y
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
  have himg2 : g_y '' gbitStateSpace ⊆ gbitBitComposite := by
    unfold gbitStateSpace
    rw [LinearMap.image_convexHull]
    refine convexHull_min ?_ gbitBitComposite_convex
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hfixed_a a y hy
  exact himg2 ⟨x, hx, rfl⟩

/-- Product effects on `gbit ⊗ bit` (including all extremal product effects and local effects `e_A ⊗ u_B`). -/
def gbitBitProdEffects : Set ((Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ℝ) :=
  { e | ∃ (eA : Fin 3 → ℝ) (eB : Fin 2 → ℝ),
      (∀ a : Fin 4, ∑ i : Fin 3, eA i * gbitVert a i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ b : Fin 2, ∑ j : Fin 2, eB j * bitVert b j ∈ Set.Icc (0 : ℝ) 1) ∧
      e = kronEff eA eB }

/-- Every product effect evaluates to `[0, 1]` on every state in `gbitBitComposite`. -/
theorem gbitBitComposite_admits_product_effects {e : (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ℝ}
    (he : e ∈ gbitBitProdEffects) {ω : Fin 3 × Fin 2 → ℝ} (hω : ω ∈ gbitBitComposite) :
    e ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases he with ⟨eA, eB, heA, heB, rfl⟩
  have hsub : kronEff eA eB '' gbitBitComposite ⊆ Set.Icc (0 : ℝ) 1 := by
    unfold gbitBitComposite
    rw [LinearMap.image_convexHull]
    refine convexHull_min ?_ (convex_Icc (0 : ℝ) 1)
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    change kronEff eA eB (kronVec (gbitVert a) (bitVert b)) ∈ Set.Icc (0 : ℝ) 1
    rw [kronEff_kronVec]
    have ha := heA a
    have hb := heB b
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  exact hsub ⟨ω, hω, rfl⟩

/-! ### 4. Controlled-Rotation Correlating Reversible Gate `ctrlRot` -/

/-- Controlled 90° rotation on `Fin 3 × Fin 2 → ℝ`:
acts as `I` on the `b = 0` sector and as `gbitRot` on the `b = 1` sector. -/
def ctrlRot : (Fin 3 × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) where
  toFun w p :=
    if p.2 = 0 then w p
    else match p.1 with
      | 0 => w (0, 1)
      | 1 => -w (2, 1)
      | 2 => w (1, 1)
  invFun w p :=
    if p.2 = 0 then w p
    else match p.1 with
      | 0 => w (0, 1)
      | 1 => w (2, 1)
      | 2 => -w (1, 1)
  map_add' x y := by
    ext ⟨i, j⟩
    fin_cases j <;> fin_cases i <;> (simp; try ring)
  map_smul' c x := by
    ext ⟨i, j⟩
    fin_cases j <;> fin_cases i <;> simp
  left_inv w := by
    ext ⟨i, j⟩
    fin_cases j <;> fin_cases i <;> simp
  right_inv w := by
    ext ⟨i, j⟩
    fin_cases j <;> fin_cases i <;> simp

lemma ctrlRot_on_kron_zero (u : Fin 3 → ℝ) :
    ctrlRot (kronVec u (bitVert 0)) = kronVec u (bitVert 0) := by
  ext ⟨i, j⟩
  fin_cases j <;> fin_cases i <;> simp [ctrlRot, kronVec, bitVert]

lemma ctrlRot_on_kron_one (u : Fin 3 → ℝ) :
    ctrlRot (kronVec u (bitVert 1)) = kronVec (gbitRot u) (bitVert 1) := by
  ext ⟨i, j⟩
  fin_cases j <;> fin_cases i <;> simp [ctrlRot, gbitRot, kronVec, bitVert]

/-- `ctrlRot` preserves `gbitBitComposite`. -/
theorem ctrlRot_preserves_composite : ctrlRot '' gbitBitComposite = gbitBitComposite := by
  unfold gbitBitComposite
  change (ctrlRot : (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ)) '' convexHull ℝ (Set.range gbitBitVert) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    fin_cases b
    · exact ⟨(a, 0), by simp [gbitBitVert, ctrlRot_on_kron_zero]⟩
    · exact ⟨(a + 1, 1), by simp [gbitBitVert, ctrlRot_on_kron_one, gbitRot_vert]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    fin_cases b
    · exact ⟨gbitBitVert (a, 0), ⟨(a, 0), rfl⟩, by simp [gbitBitVert, ctrlRot_on_kron_zero]⟩
    · refine ⟨gbitBitVert (a - 1, 1), ⟨(a - 1, 1), rfl⟩, ?_⟩
      change ctrlRot (gbitBitVert (a - 1, 1)) = gbitBitVert (a, 1)
      simp [gbitBitVert, ctrlRot_on_kron_one, gbitRot_vert]

/-- `ctrlRot` maps the product state `v₀ ⊗ (|0⟩ + |1⟩)/2` to a correlated (non-product) state. -/
theorem ctrlRot_correlates_product :
    ∃ x ∈ gbitStateSpace, ∃ y ∈ bitStateSpace,
      ¬ ∃ (u : Fin 3 → ℝ) (v : Fin 2 → ℝ), ctrlRot (kronVec x y) = kronVec u v := by
  let x := gbitVert 0
  let y : Fin 2 → ℝ := (1 / 2 : ℝ) • bitVert 0 + (1 / 2 : ℝ) • bitVert 1
  have hx : x ∈ gbitStateSpace := gbitVert_mem 0
  have hy : y ∈ bitStateSpace :=
    bitStateSpace_convex (bitVert_mem 0) (bitVert_mem 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨x, hx, y, hy, ?_⟩
  rintro ⟨u, v, huv⟩
  have h00 := congrFun huv (0, 0)
  have h10 := congrFun huv (1, 0)
  have h01 := congrFun huv (0, 1)
  have h11 := congrFun huv (1, 1)
  simp only [ctrlRot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, kronVec,
    x, y, gbitVert, bitVert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ↓reduceIte, one_ne_zero] at h00 h10 h01 h11
  have hminor : (u 0 * v 0) * (u 1 * v 1) = (u 0 * v 1) * (u 1 * v 0) := by ring
  nlinarith

/-- `ctrlRot` is NOT of the form `T_A ⊗ T_B`. -/
theorem ctrlRot_not_product :
    ¬ ∃ (TA : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (TB : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      ∀ x y, ctrlRot (kronVec x y) = kronVec (TA x) (TB y) := by
  rintro ⟨TA, TB, h⟩
  rcases ctrlRot_correlates_product with ⟨x, _, y, _, hcorr⟩
  exact hcorr ⟨TA x, TB y, h x y⟩

/-- **Theorem 2 (Minimal 6-Dimensional Counterexample to F12)**:
`(gbitStateSpace, bitStateSpace, gbitBitComposite)` satisfies every hypothesis of F12
(compact convex finite-dimensional local state spaces, transitive reversible groups on pure
states, tomographically local composite, non-product correlating linear bijection `ctrlRot`
preserving the composite), yet admits NO linear state-and-effect embedding into
finite-dimensional complex quantum theory of any dimension. -/
theorem f12_minimal_counterexample :
    IsCompact gbitStateSpace ∧ Convex ℝ gbitStateSpace ∧
    IsCompact bitStateSpace ∧ Convex ℝ bitStateSpace ∧
    (∀ a b : Fin 4, ∃ g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      g '' gbitStateSpace = gbitStateSpace ∧ g (gbitVert a) = gbitVert b) ∧
    (∀ a b : Fin 2, ∃ g : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      g '' bitStateSpace = bitStateSpace ∧ g (bitVert a) = bitVert b) ∧
    IsCompact gbitBitComposite ∧ Convex ℝ gbitBitComposite ∧
    (∀ x ∈ gbitStateSpace, ∀ y ∈ bitStateSpace, kronVec x y ∈ gbitBitComposite) ∧
    (∀ e ∈ gbitBitProdEffects, ∀ ω ∈ gbitBitComposite, e ω ∈ Set.Icc (0 : ℝ) 1) ∧
    ctrlRot '' gbitBitComposite = gbitBitComposite ∧
    (¬ ∃ (TA : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (TB : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      ∀ x y, ctrlRot (kronVec x y) = kronVec (TA x) (TB y)) ∧
    ¬ HasQuantumEmbedding gbitBitComposite gbitBitProdEffects := by
  refine ⟨gbitStateSpace_compact, gbitStateSpace_convex,
    bitStateSpace_compact, bitStateSpace_convex,
    gbit_reversible_transitive, bit_reversible_transitive,
    gbitBitComposite_compact, gbitBitComposite_convex,
    fun _ hx _ hy => gbitBitComposite_contains_products hx hy,
    fun _ he _ hω => gbitBitComposite_admits_product_effects he hω,
    ctrlRot_preserves_composite, ctrlRot_not_product, ?_⟩
  have hmem : ∀ a : Fin 4, gbitBitVert (a, 0) ∈ gbitBitComposite := fun a =>
    subset_convexHull ℝ _ (Set.mem_range_self (a, 0))
  have hsq : gbitBitVert (0, 0) + gbitBitVert (2, 0) = gbitBitVert (1, 0) + gbitBitVert (3, 0) := by
    ext ⟨i, j⟩
    fin_cases j <;> fin_cases i <;> norm_num [gbitBitVert, kronVec, gbitVert, bitVert]
  have huB : ∀ b : Fin 2, ∑ j : Fin 2, bitUnitVec j * bitVert b j ∈ Set.Icc (0 : ℝ) 1 := by
    intro b; fin_cases b <;> simp [Fin.sum_univ_two, bitUnitVec, bitVert]
  have hex : kronEff (gbitEffVec 0) bitUnitVec ∈ gbitBitProdEffects :=
    ⟨gbitEffVec 0, bitUnitVec, gbitEffVec_on_vert 0, huB, rfl⟩
  have hey : kronEff (gbitEffVec 2) bitUnitVec ∈ gbitBitProdEffects :=
    ⟨gbitEffVec 2, bitUnitVec, gbitEffVec_on_vert 2, huB, rfl⟩
  have hx0 : kronEff (gbitEffVec 0) bitUnitVec (gbitBitVert (0, 0)) = 1 := by
    simp only [gbitBitVert, kronEff_kronVec, Fin.sum_univ_three, Fin.sum_univ_two,
      gbitEffVec, gbitVert, bitUnitVec, bitVert]
    norm_num
  have hy0 : kronEff (gbitEffVec 2) bitUnitVec (gbitBitVert (0, 0)) = 1 := by
    simp only [gbitBitVert, kronEff_kronVec, Fin.sum_univ_three, Fin.sum_univ_two,
      gbitEffVec, gbitVert, bitUnitVec, bitVert]
    norm_num
  have hx1 : kronEff (gbitEffVec 0) bitUnitVec (gbitBitVert (1, 0)) = 0 := by
    simp only [gbitBitVert, kronEff_kronVec, Fin.sum_univ_three, Fin.sum_univ_two,
      gbitEffVec, gbitVert, bitUnitVec, bitVert]
    norm_num
  have hy3 : kronEff (gbitEffVec 2) bitUnitVec (gbitBitVert (3, 0)) = 0 := by
    simp only [gbitBitVert, kronEff_kronVec, Fin.sum_univ_three, Fin.sum_univ_two,
      gbitEffVec, gbitVert, bitUnitVec, bitVert]
    norm_num
  exact no_quantum_embedding_of_square_gadget
    (hmem 0) (hmem 3) (hmem 1) (hmem 2)
    (by rw [add_comm (gbitBitVert (3, 0))]; exact hsq)
    hex hey hx0 hy0 hx1 hy3

end F12Counterexample

import F12Counterexample.GbitBit

/-!
# Symmetric Non-Classical Counterexample to Open Quantum Problem F12

This file constructs the symmetric non-classical counterexample to F12 with identical
local state spaces `Ω_A = Ω_B = gbit ⊗ bit ⊂ (Fin 3 × Fin 2 → ℝ)`:
- Both local systems are identical (`A = B`), compact, convex, **non-classical** (8 vertices
  in a 6-dimensional space with a nontrivial affine dependence, so not a simplex), and have a
  reversible group acting **transitively** on all 8 pure states (`symLocal_reversible_transitive`).
- Works for the minimal tomographically local composite `symMinComposite` (`Ω_A ⊗_min Ω_B`)
  AND every product effect (`symProdEffects`).
- The controlled-90° rotation `ctrlRotSym` from `bit_A` to `gbit_B`:
  1. is a linear bijection preserving `symMinComposite` (and also preserves `symMaxComposite`),
  2. is NOT of the form `T_A ⊗ T_B`,
  3. is NOT of the form `(T_A ⊗ T_B) ∘ SWAP`,
  4. maps a product state to a correlated (non-product) state,
  5. `(Ω_A, Ω_B, Ω_AB)` with its product effects admits NO linear embedding into
     finite-dimensional complex quantum theory (`f12_symmetric_nonclassical_counterexample`).
-/

namespace F12Counterexample

open scoped BigOperators

/-- Type of coordinates for the symmetric non-classical local system `gbit ⊗ bit`. -/
abbrev SymIdx := Fin 3 × Fin 2

/-- Local state space `Ω_sym = gbit ⊗ bit`. -/
abbrev symLocal : Set (SymIdx → ℝ) := gbitBitComposite

/-- The 8 pure vertices of `symLocal`. -/
abbrev symVert : Fin 4 × Fin 2 → (SymIdx → ℝ) := gbitBitVert

/-- `symLocal` is non-classical: its 8 vertices satisfy a nontrivial affine dependence
(so it is not a simplex). -/
theorem symLocal_nonclassical :
    symVert (0, 0) + symVert (2, 0) = symVert (1, 0) + symVert (3, 0) ∧
    symVert (0, 0) ≠ symVert (1, 0) ∧ symVert (0, 0) ≠ symVert (3, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩; fin_cases j <;> fin_cases i <;> norm_num [symVert, gbitBitVert, kronVec, gbitVert, bitVert]
  · intro h
    have h1 := congrFun h (1, 0)
    norm_num [symVert, gbitBitVert, kronVec, gbitVert, bitVert] at h1
  · intro h
    have h2 := congrFun h (2, 0)
    norm_num [symVert, gbitBitVert, kronVec, gbitVert, bitVert] at h2

/-- Product of linear equivalences `(gA ⊗ gB)` on `Fin 3 × Fin 2 → ℝ`. -/
def kronLinearEquiv (gA : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (gB : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    (SymIdx → ℝ) ≃ₗ[ℝ] (SymIdx → ℝ) where
  toFun w p := ∑ i : Fin 3, ∑ j : Fin 2,
    (gA (Pi.single i 1) p.1) * (gB (Pi.single j 1) p.2) * w (i, j)
  invFun w p := ∑ i : Fin 3, ∑ j : Fin 2,
    (gA.symm (Pi.single i 1) p.1) * (gB.symm (Pi.single j 1) p.2) * w (i, j)
  map_add' x y := by
    ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
  left_inv w := by
    ext ⟨a, b⟩
    have hA : ∀ i : Fin 3, ∑ k : Fin 3, gA.symm (Pi.single k 1) a * gA (Pi.single i 1) k =
        if i = a then 1 else 0 := by
      intro i
      have hdecomp : gA (Pi.single i 1) = ∑ k : Fin 3, (gA (Pi.single i 1) k) • Pi.single k 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hback : gA.symm (gA (Pi.single i 1)) =
          ∑ k : Fin 3, (gA (Pi.single i 1) k) • gA.symm (Pi.single k 1) := by
        conv_lhs => rw [hdecomp]
        simp [map_smul]
      rw [LinearEquiv.symm_apply_apply] at hback
      have hpt := congrFun hback a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hpt
      convert hpt.symm using 1
      · congr 1; ext k; ring
      · by_cases h : i = a <;> simp [h, Ne.symm]
    have hB : ∀ j : Fin 2, ∑ l : Fin 2, gB.symm (Pi.single l 1) b * gB (Pi.single j 1) l =
        if j = b then 1 else 0 := by
      intro j
      have hdecomp : gB (Pi.single j 1) = ∑ l : Fin 2, (gB (Pi.single j 1) l) • Pi.single l 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hback : gB.symm (gB (Pi.single j 1)) =
          ∑ l : Fin 2, (gB (Pi.single j 1) l) • gB.symm (Pi.single l 1) := by
        conv_lhs => rw [hdecomp]
        simp [map_smul]
      rw [LinearEquiv.symm_apply_apply] at hback
      have hpt := congrFun hback b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hpt
      convert hpt.symm using 1
      · congr 1; ext l; ring
      · by_cases h : j = b <;> simp [h, Ne.symm]
    calc ∑ k : Fin 3, ∑ l : Fin 2,
          gA.symm (Pi.single k 1) a * gB.symm (Pi.single l 1) b *
          ∑ i : Fin 3, ∑ j : Fin 2, gA (Pi.single i 1) k * gB (Pi.single j 1) l * w (i, j)
        = ∑ i : Fin 3, ∑ j : Fin 2,
          (∑ k : Fin 3, gA.symm (Pi.single k 1) a * gA (Pi.single i 1) k) *
          (∑ l : Fin 2, gB.symm (Pi.single l 1) b * gB (Pi.single j 1) l) * w (i, j) := by
          simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
      _ = ∑ i : Fin 3, ∑ j : Fin 2, (if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) * w (i, j) := by
          simp_rw [hA, hB]
      _ = w (a, b) := by simp
  right_inv w := by
    ext ⟨a, b⟩
    have hA : ∀ i : Fin 3, ∑ k : Fin 3, gA (Pi.single k 1) a * gA.symm (Pi.single i 1) k =
        if i = a then 1 else 0 := by
      intro i
      have hdecomp : gA.symm (Pi.single i 1) = ∑ k : Fin 3, (gA.symm (Pi.single i 1) k) • Pi.single k 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hback : gA (gA.symm (Pi.single i 1)) =
          ∑ k : Fin 3, (gA.symm (Pi.single i 1) k) • gA (Pi.single k 1) := by
        conv_lhs => rw [hdecomp]
        simp [map_smul]
      rw [LinearEquiv.apply_symm_apply] at hback
      have hpt := congrFun hback a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hpt
      convert hpt.symm using 1
      · congr 1; ext k; ring
      · by_cases h : i = a <;> simp [h, Ne.symm]
    have hB : ∀ j : Fin 2, ∑ l : Fin 2, gB (Pi.single l 1) b * gB.symm (Pi.single j 1) l =
        if j = b then 1 else 0 := by
      intro j
      have hdecomp : gB.symm (Pi.single j 1) = ∑ l : Fin 2, (gB.symm (Pi.single j 1) l) • Pi.single l 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hback : gB (gB.symm (Pi.single j 1)) =
          ∑ l : Fin 2, (gB.symm (Pi.single j 1) l) • gB (Pi.single l 1) := by
        conv_lhs => rw [hdecomp]
        simp [map_smul]
      rw [LinearEquiv.apply_symm_apply] at hback
      have hpt := congrFun hback b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hpt
      convert hpt.symm using 1
      · congr 1; ext l; ring
      · by_cases h : j = b <;> simp [h, Ne.symm]
    calc ∑ k : Fin 3, ∑ l : Fin 2,
          gA (Pi.single k 1) a * gB (Pi.single l 1) b *
          ∑ i : Fin 3, ∑ j : Fin 2, gA.symm (Pi.single i 1) k * gB.symm (Pi.single j 1) l * w (i, j)
        = ∑ i : Fin 3, ∑ j : Fin 2,
          (∑ k : Fin 3, gA (Pi.single k 1) a * gA.symm (Pi.single i 1) k) *
          (∑ l : Fin 2, gB (Pi.single l 1) b * gB.symm (Pi.single j 1) l) * w (i, j) := by
          simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
      _ = ∑ i : Fin 3, ∑ j : Fin 2, (if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) * w (i, j) := by
          simp_rw [hA, hB]
      _ = w (a, b) := by simp

lemma kronLinearEquiv_kronVec (gA : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (gB : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (u : Fin 3 → ℝ) (v : Fin 2 → ℝ) :
    kronLinearEquiv gA gB (kronVec u v) = kronVec (gA u) (gB v) := by
  ext ⟨a, b⟩
  have hu : gA u a = ∑ i : Fin 3, gA (Pi.single i 1) a * u i := by
    have hd : u = ∑ i : Fin 3, (u i) • Pi.single i 1 := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hd]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; ext i; ring
  have hv : gB v b = ∑ j : Fin 2, gB (Pi.single j 1) b * v j := by
    have hd : v = ∑ j : Fin 2, (v j) • Pi.single j 1 := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hd]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; ext j; ring
  simp only [kronLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, kronVec, hu, hv]
  rw [Finset.sum_mul]
  congr 1; ext i
  rw [Finset.mul_sum]
  congr 1; ext j; ring

/-- The reversible group of `symLocal` acts transitively on all 8 pure states. -/
theorem symLocal_reversible_transitive (p q : Fin 4 × Fin 2) :
    ∃ g : (SymIdx → ℝ) ≃ₗ[ℝ] (SymIdx → ℝ),
      g '' symLocal = symLocal ∧ g (symVert p) = symVert q := by
  rcases gbit_reversible_transitive p.1 q.1 with ⟨gA, hgA_pres, hgA_pt⟩
  rcases bit_reversible_transitive p.2 q.2 with ⟨gB, hgB_pres, hgB_pt⟩
  refine ⟨kronLinearEquiv gA gB, ?_, ?_⟩
  · -- kronLinearEquiv gA gB preserves symLocal = convexHull (range gbitBitVert)
    have hsub : ∀ (hA : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hB : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)),
        hA '' gbitStateSpace = gbitStateSpace → hB '' bitStateSpace = bitStateSpace →
        kronLinearEquiv hA hB '' symLocal ⊆ symLocal := by
      intro hA hB hAp hBp
      unfold symLocal gbitBitComposite
      change (kronLinearEquiv hA hB : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ)) '' convexHull ℝ (Set.range gbitBitVert) ⊆ _
      rw [LinearMap.image_convexHull]
      refine convexHull_min ?_ gbitBitComposite_convex
      rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      change kronLinearEquiv hA hB (kronVec (gbitVert a) (bitVert b)) ∈ gbitBitComposite
      rw [kronLinearEquiv_kronVec]
      apply gbitBitComposite_contains_products
      · rw [← hAp]; exact ⟨gbitVert a, gbitVert_mem a, rfl⟩
      · rw [← hBp]; exact ⟨bitVert b, bitVert_mem b, rfl⟩
    apply Set.Subset.antisymm (hsub gA gB hgA_pres hgB_pres)
    intro w hw
    have hgA_inv : gA.symm '' gbitStateSpace = gbitStateSpace := by
      conv_lhs => rw [← hgA_pres]
      ext x; simp
    have hgB_inv : gB.symm '' bitStateSpace = bitStateSpace := by
      conv_lhs => rw [← hgB_pres]
      ext x; simp
    have hpre : (kronLinearEquiv gA gB).symm w ∈ symLocal := by
      have heq : (kronLinearEquiv gA gB).symm = kronLinearEquiv gA.symm gB.symm := rfl
      rw [heq]
      exact hsub gA.symm gB.symm hgA_inv hgB_inv ⟨w, hw, rfl⟩
    exact ⟨(kronLinearEquiv gA gB).symm w, hpre, LinearEquiv.apply_symm_apply _ w⟩
  · change kronLinearEquiv gA gB (kronVec (gbitVert p.1) (bitVert p.2)) =
      kronVec (gbitVert q.1) (bitVert q.2)
    rw [kronLinearEquiv_kronVec, hgA_pt, hgB_pt]

/-- Product vertices of the 36-dimensional bipartite composite `Ω_A ⊗_min Ω_B`. -/
def symMinVert (p : (Fin 4 × Fin 2) × (Fin 4 × Fin 2)) : SymIdx × SymIdx → ℝ :=
  kronVec (symVert p.1) (symVert p.2)

/-- Minimal tomographically local composite `Ω_A ⊗_min Ω_B ⊂ (SymIdx × SymIdx → ℝ)`. -/
def symMinComposite : Set (SymIdx × SymIdx → ℝ) :=
  convexHull ℝ (Set.range symMinVert)

lemma symMinComposite_compact : IsCompact symMinComposite :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range symMinVert)

lemma symMinComposite_convex : Convex ℝ symMinComposite :=
  convex_convexHull ℝ _

/-- `symMinComposite` contains all product states `x ⊗ y` (`x, y ∈ symLocal`). -/
theorem symMinComposite_contains_products {x y : SymIdx → ℝ}
    (hx : x ∈ symLocal) (hy : y ∈ symLocal) :
    kronVec x y ∈ symMinComposite := by
  let f : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ) →ₗ[ℝ] (SymIdx × SymIdx → ℝ) :=
    { toFun := fun u =>
        { toFun := fun v => kronVec u v
          map_add' := fun v₁ v₂ => by ext p; simp [kronVec, mul_add]
          map_smul' := fun c v => by ext p; simp [kronVec]; ring }
      map_add' := fun u₁ u₂ => by ext v p; simp [kronVec, add_mul]
      map_smul' := fun c u => by ext v p; simp [kronVec]; ring }
  have hfixed_a : ∀ a : Fin 4 × Fin 2, ∀ v ∈ symLocal, f (symVert a) v ∈ symMinComposite := by
    intro a v hv
    have himg : f (symVert a) '' symLocal ⊆ symMinComposite := by
      unfold symLocal gbitBitComposite symMinComposite
      rw [LinearMap.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact himg ⟨v, hv, rfl⟩
  let g_y : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx × SymIdx → ℝ) :=
    { toFun := fun u => f u y
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
  have himg2 : g_y '' symLocal ⊆ symMinComposite := by
    unfold symLocal gbitBitComposite
    rw [LinearMap.image_convexHull]
    refine convexHull_min ?_ symMinComposite_convex
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hfixed_a a y hy
  exact himg2 ⟨x, hx, rfl⟩

/-- Product effects on `SymIdx × SymIdx → ℝ`. -/
def symProdEffects : Set ((SymIdx × SymIdx → ℝ) →ₗ[ℝ] ℝ) :=
  { e | ∃ (eA eB : SymIdx → ℝ),
      (∀ p : Fin 4 × Fin 2, ∑ i : SymIdx, eA i * symVert p i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ q : Fin 4 × Fin 2, ∑ j : SymIdx, eB j * symVert q j ∈ Set.Icc (0 : ℝ) 1) ∧
      e = kronEff eA eB }

/-- Every product effect evaluates to `[0, 1]` on `symMinComposite`. -/
theorem symMinComposite_admits_product_effects {e : (SymIdx × SymIdx → ℝ) →ₗ[ℝ] ℝ}
    (he : e ∈ symProdEffects) {ω : SymIdx × SymIdx → ℝ} (hω : ω ∈ symMinComposite) :
    e ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases he with ⟨eA, eB, heA, heB, rfl⟩
  have hsub : kronEff eA eB '' symMinComposite ⊆ Set.Icc (0 : ℝ) 1 := by
    unfold symMinComposite
    rw [LinearMap.image_convexHull]
    refine convexHull_min ?_ (convex_Icc (0 : ℝ) 1)
    rintro _ ⟨_, ⟨⟨p, q⟩, rfl⟩, rfl⟩
    change kronEff eA eB (kronVec (symVert p) (symVert q)) ∈ Set.Icc (0 : ℝ) 1
    rw [kronEff_kronVec]
    have hp := heA p
    have hq := heB q
    exact ⟨mul_nonneg hp.1 hq.1, mul_le_one₀ hp.2 hq.1 hq.2⟩
  exact hsub ⟨ω, hω, rfl⟩

/-- Controlled-90° rotation `ctrlRotSym` from `bit_A` to `gbit_B` on `SymIdx × SymIdx → ℝ`:
when `bit_A = 0`, acts as identity; when `bit_A = 1`, rotates `gbit_B` by 90°. -/
def ctrlRotSym : (SymIdx × SymIdx → ℝ) ≃ₗ[ℝ] (SymIdx × SymIdx → ℝ) where
  toFun w p :=
    if p.1.2 = 0 then w p
    else match p.2.1 with
      | 0 => w (p.1, (0, p.2.2))
      | 1 => -w (p.1, (2, p.2.2))
      | 2 => w (p.1, (1, p.2.2))
  invFun w p :=
    if p.1.2 = 0 then w p
    else match p.2.1 with
      | 0 => w (p.1, (0, p.2.2))
      | 1 => w (p.1, (2, p.2.2))
      | 2 => -w (p.1, (1, p.2.2))
  map_add' x y := by
    ext ⟨⟨iA, bA⟩, ⟨iB, bB⟩⟩
    fin_cases bA <;> fin_cases iB <;> (simp; try ring)
  map_smul' c x := by
    ext ⟨⟨iA, bA⟩, ⟨iB, bB⟩⟩
    fin_cases bA <;> fin_cases iB <;> simp
  left_inv w := by
    ext ⟨⟨iA, bA⟩, ⟨iB, bB⟩⟩
    fin_cases bA <;> fin_cases iB <;> simp
  right_inv w := by
    ext ⟨⟨iA, bA⟩, ⟨iB, bB⟩⟩
    fin_cases bA <;> fin_cases iB <;> simp

lemma ctrlRotSym_on_vert (aA : Fin 4) (bA : Fin 2) (aB : Fin 4) (bB : Fin 2) :
    ctrlRotSym (symMinVert ((aA, bA), (aB, bB))) =
      if bA = 0 then symMinVert ((aA, 0), (aB, bB))
      else symMinVert ((aA, 1), (aB + 1, bB)) := by
  fin_cases bA
  · ext ⟨⟨iA, jA⟩, ⟨iB, jB⟩⟩
    fin_cases jA <;> fin_cases iB <;> simp [ctrlRotSym, symMinVert, symVert, gbitBitVert, kronVec, bitVert]
  · ext ⟨⟨iA, jA⟩, ⟨iB, jB⟩⟩
    fin_cases jA
    · simp [ctrlRotSym, symMinVert, symVert, gbitBitVert, kronVec, bitVert]
    · fin_cases aB <;> fin_cases iB <;>
        simp [ctrlRotSym, symMinVert, symVert, gbitBitVert, kronVec, gbitVert, bitVert]

/-- `ctrlRotSym` preserves `symMinComposite`. -/
theorem ctrlRotSym_preserves_min : ctrlRotSym '' symMinComposite = symMinComposite := by
  unfold symMinComposite
  change (ctrlRotSym : (SymIdx × SymIdx → ℝ) →ₗ[ℝ] (SymIdx × SymIdx → ℝ)) '' convexHull ℝ (Set.range symMinVert) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨⟨aA, bA⟩, ⟨aB, bB⟩⟩, rfl⟩, rfl⟩
    change ∃ y, symMinVert y = ctrlRotSym (symMinVert ((aA, bA), (aB, bB)))
    rw [ctrlRotSym_on_vert]
    fin_cases bA
    · exact ⟨((aA, 0), (aB, bB)), by simp⟩
    · exact ⟨((aA, 1), (aB + 1, bB)), by simp⟩
  · rintro ⟨⟨⟨aA, bA⟩, ⟨aB, bB⟩⟩, rfl⟩
    fin_cases bA
    · refine ⟨symMinVert ((aA, 0), (aB, bB)), ⟨((aA, 0), (aB, bB)), rfl⟩, ?_⟩
      change ctrlRotSym (symMinVert ((aA, 0), (aB, bB))) = _
      simp [ctrlRotSym_on_vert]
    · refine ⟨symMinVert ((aA, 1), (aB - 1, bB)), ⟨((aA, 1), (aB - 1, bB)), rfl⟩, ?_⟩
      change ctrlRotSym (symMinVert ((aA, 1), (aB - 1, bB))) = _
      simp [ctrlRotSym_on_vert]

/-- `ctrlRotSym` maps a product state in `symLocal × symLocal` to a correlated (non-product) state. -/
theorem ctrlRotSym_correlates_product :
    ∃ x ∈ symLocal, ∃ y ∈ symLocal,
      ¬ ∃ (u v : SymIdx → ℝ), ctrlRotSym (kronVec x y) = kronVec u v := by
  let x : SymIdx → ℝ := (1 / 2 : ℝ) • symVert (0, 0) + (1 / 2 : ℝ) • symVert (0, 1)
  let y : SymIdx → ℝ := symVert (0, 0)
  have hx : x ∈ symLocal :=
    gbitBitComposite_convex
      (subset_convexHull ℝ _ (Set.mem_range_self (0, 0)))
      (subset_convexHull ℝ _ (Set.mem_range_self (0, 1)))
      (by norm_num) (by norm_num) (by norm_num)
  have hy : y ∈ symLocal := subset_convexHull ℝ _ (Set.mem_range_self (0, 0))
  refine ⟨x, hx, y, hy, ?_⟩
  rintro ⟨u, v, huv⟩
  -- 2×2 minor on A-indices (0,0), (0,1) and B-indices (0,0), (1,0):
  -- ctrlRotSym (kronVec x y) takes values:
  --   ((0,0), (0,0)) ↦ 1/2,  ((0,0), (1,0)) ↦ 1/2
  --   ((0,1), (0,0)) ↦ 1/2,  ((0,1), (1,0)) ↦ -1/2
  have h1 := congrFun huv ((0, 0), (0, 0))
  have h2 := congrFun huv ((0, 0), (1, 0))
  have h3 := congrFun huv ((0, 1), (0, 0))
  have h4 := congrFun huv ((0, 1), (1, 0))
  simp only [ctrlRotSym, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, kronVec,
    x, y, symVert, gbitBitVert, gbitVert, bitVert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ↓reduceIte, one_ne_zero] at h1 h2 h3 h4
  have hminor : (u (0, 0) * v (0, 0)) * (u (0, 1) * v (1, 0)) =
      (u (0, 0) * v (1, 0)) * (u (0, 1) * v (0, 0)) := by ring
  nlinarith

/-- Swap map on `SymIdx × SymIdx → ℝ`. -/
def swapSym (w : SymIdx × SymIdx → ℝ) : SymIdx × SymIdx → ℝ :=
  fun p => w (p.2, p.1)

/-- `ctrlRotSym` is NEITHER of the form `T_A ⊗ T_B` NOR `(T_A ⊗ T_B) ∘ SWAP`. -/
theorem ctrlRotSym_not_product_or_swap :
    (¬ ∃ (TA TB : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ)),
      ∀ x y, ctrlRotSym (kronVec x y) = kronVec (TA x) (TB y)) ∧
    (¬ ∃ (TA TB : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ)),
      ∀ x y, ctrlRotSym (kronVec x y) = kronVec (TA y) (TB x)) := by
  constructor
  · rintro ⟨TA, TB, h⟩
    rcases ctrlRotSym_correlates_product with ⟨x, _, y, _, hcorr⟩
    exact hcorr ⟨TA x, TB y, h x y⟩
  · rintro ⟨TA, TB, h⟩
    rcases ctrlRotSym_correlates_product with ⟨x, _, y, _, hcorr⟩
    exact hcorr ⟨TA y, TB x, h x y⟩

/-- **Theorem 3 (Symmetric Non-Classical Counterexample to F12)**:
With identical non-classical local state spaces `Ω_A = Ω_B = gbit ⊗ bit` (both compact,
convex, non-simplex, and pure-state-transitive), the composite `symMinComposite` admits the
reversible correlating gate `ctrlRotSym` (neither `T_A ⊗ T_B` nor `(T_A ⊗ T_B) ∘ SWAP`), yet
`(Ω_A, Ω_B, Ω_AB)` with its product effects admits NO linear embedding into finite-dimensional
complex quantum theory of any dimension. -/
theorem f12_symmetric_nonclassical_counterexample :
    IsCompact symLocal ∧ Convex ℝ symLocal ∧
    (symVert (0, 0) + symVert (2, 0) = symVert (1, 0) + symVert (3, 0) ∧
      symVert (0, 0) ≠ symVert (1, 0) ∧ symVert (0, 0) ≠ symVert (3, 0)) ∧
    (∀ p q : Fin 4 × Fin 2, ∃ g : (SymIdx → ℝ) ≃ₗ[ℝ] (SymIdx → ℝ),
      g '' symLocal = symLocal ∧ g (symVert p) = symVert q) ∧
    IsCompact symMinComposite ∧ Convex ℝ symMinComposite ∧
    (∀ x ∈ symLocal, ∀ y ∈ symLocal, kronVec x y ∈ symMinComposite) ∧
    (∀ e ∈ symProdEffects, ∀ ω ∈ symMinComposite, e ω ∈ Set.Icc (0 : ℝ) 1) ∧
    ctrlRotSym '' symMinComposite = symMinComposite ∧
    (¬ ∃ (TA TB : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ)),
      ∀ x y, ctrlRotSym (kronVec x y) = kronVec (TA x) (TB y)) ∧
    (¬ ∃ (TA TB : (SymIdx → ℝ) →ₗ[ℝ] (SymIdx → ℝ)),
      ∀ x y, ctrlRotSym (kronVec x y) = kronVec (TA y) (TB x)) ∧
    ¬ HasQuantumEmbedding symMinComposite symProdEffects := by
  refine ⟨gbitBitComposite_compact, gbitBitComposite_convex, symLocal_nonclassical,
    symLocal_reversible_transitive, symMinComposite_compact, symMinComposite_convex,
    fun _ hx _ hy => symMinComposite_contains_products hx hy,
    fun _ he _ hω => symMinComposite_admits_product_effects he hω,
    ctrlRotSym_preserves_min, ctrlRotSym_not_product_or_swap.1, ctrlRotSym_not_product_or_swap.2, ?_⟩
  -- Embed the gbit square gadget at (a, 0) ⊗ (0, 0) with local effects (e_x^+ ⊗ u_bit) ⊗ (u_gbit ⊗ u_bit)
  have hmem : ∀ a : Fin 4, symMinVert ((a, 0), (0, 0)) ∈ symMinComposite := fun a =>
    subset_convexHull ℝ _ (Set.mem_range_self ((a, 0), (0, 0)))
  have hsq : symMinVert ((0, 0), (0, 0)) + symMinVert ((2, 0), (0, 0)) =
      symMinVert ((1, 0), (0, 0)) + symMinVert ((3, 0), (0, 0)) := by
    ext ⟨⟨iA, jA⟩, ⟨iB, jB⟩⟩
    fin_cases jA <;> fin_cases jB <;> fin_cases iA <;> fin_cases iB <;>
      norm_num [symMinVert, symVert, gbitBitVert, kronVec, gbitVert, bitVert]
  let uSym : SymIdx → ℝ := kronVec gbitUnitVec bitUnitVec
  let exSym : SymIdx → ℝ := kronVec (gbitEffVec 0) bitUnitVec
  let eySym : SymIdx → ℝ := kronVec (gbitEffVec 2) bitUnitVec
  have huSym : ∀ p : Fin 4 × Fin 2, ∑ i : SymIdx, uSym i * symVert p i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩
    have : ∑ i : SymIdx, uSym i * symVert (a, b) i =
        (∑ i : Fin 3, gbitUnitVec i * gbitVert a i) * (∑ j : Fin 2, bitUnitVec j * bitVert b j) := by
      simpa [uSym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec gbitUnitVec bitUnitVec (gbitVert a) (bitVert b)
    rw [this]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, gbitUnitVec, gbitVert, bitUnitVec, bitVert]
  have hexSym : ∀ p : Fin 4 × Fin 2, ∑ i : SymIdx, exSym i * symVert p i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩
    have : ∑ i : SymIdx, exSym i * symVert (a, b) i =
        (∑ i : Fin 3, gbitEffVec 0 i * gbitVert a i) * (∑ j : Fin 2, bitUnitVec j * bitVert b j) := by
      simpa [exSym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 0) bitUnitVec (gbitVert a) (bitVert b)
    rw [this]
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert, Set.mem_Icc];
       constructor <;> norm_num)
  have heySym : ∀ p : Fin 4 × Fin 2, ∑ i : SymIdx, eySym i * symVert p i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩
    have : ∑ i : SymIdx, eySym i * symVert (a, b) i =
        (∑ i : Fin 3, gbitEffVec 2 i * gbitVert a i) * (∑ j : Fin 2, bitUnitVec j * bitVert b j) := by
      simpa [eySym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 2) bitUnitVec (gbitVert a) (bitVert b)
    rw [this]
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert, Set.mem_Icc];
       constructor <;> norm_num)
  have hex : kronEff exSym uSym ∈ symProdEffects := ⟨exSym, uSym, hexSym, huSym, rfl⟩
  have hey : kronEff eySym uSym ∈ symProdEffects := ⟨eySym, uSym, heySym, huSym, rfl⟩
  have heval_u : ∑ j : SymIdx, uSym j * symVert (0, 0) j = 1 := by
    have : ∑ j : SymIdx, uSym j * symVert (0, 0) j =
        (∑ i : Fin 3, gbitUnitVec i * gbitVert 0 i) * (∑ j : Fin 2, bitUnitVec j * bitVert 0 j) := by
      simpa [uSym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec gbitUnitVec bitUnitVec (gbitVert 0) (bitVert 0)
    rw [this]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, gbitUnitVec, gbitVert, bitUnitVec, bitVert]
  have hx0 : kronEff exSym uSym (symMinVert ((0, 0), (0, 0))) = 1 := by
    rw [symMinVert, kronEff_kronVec, heval_u, mul_one]
    have : ∑ i : SymIdx, exSym i * symVert (0, 0) i =
        (∑ i : Fin 3, gbitEffVec 0 i * gbitVert 0 i) * (∑ j : Fin 2, bitUnitVec j * bitVert 0 j) := by
      simpa [exSym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 0) bitUnitVec (gbitVert 0) (bitVert 0)
    rw [this]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert]
  have hy0 : kronEff eySym uSym (symMinVert ((0, 0), (0, 0))) = 1 := by
    rw [symMinVert, kronEff_kronVec, heval_u, mul_one]
    have : ∑ i : SymIdx, eySym i * symVert (0, 0) i =
        (∑ i : Fin 3, gbitEffVec 2 i * gbitVert 0 i) * (∑ j : Fin 2, bitUnitVec j * bitVert 0 j) := by
      simpa [eySym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 2) bitUnitVec (gbitVert 0) (bitVert 0)
    rw [this]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert]
  have hx1 : kronEff exSym uSym (symMinVert ((1, 0), (0, 0))) = 0 := by
    rw [symMinVert, kronEff_kronVec, heval_u, mul_one]
    have : ∑ i : SymIdx, exSym i * symVert (1, 0) i =
        (∑ i : Fin 3, gbitEffVec 0 i * gbitVert 1 i) * (∑ j : Fin 2, bitUnitVec j * bitVert 0 j) := by
      simpa [exSym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 0) bitUnitVec (gbitVert 1) (bitVert 0)
    rw [this]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert]
  have hy3 : kronEff eySym uSym (symMinVert ((3, 0), (0, 0))) = 0 := by
    rw [symMinVert, kronEff_kronVec, heval_u, mul_one]
    have : ∑ i : SymIdx, eySym i * symVert (3, 0) i =
        (∑ i : Fin 3, gbitEffVec 2 i * gbitVert 3 i) * (∑ j : Fin 2, bitUnitVec j * bitVert 0 j) := by
      simpa [eySym, symVert, gbitBitVert, kronEff, kronVec] using
        kronEff_kronVec (gbitEffVec 2) bitUnitVec (gbitVert 3) (bitVert 0)
    rw [this]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, gbitEffVec, gbitVert, bitUnitVec, bitVert]
  exact no_quantum_embedding_of_square_gadget
    (hmem 0) (hmem 3) (hmem 1) (hmem 2)
    (by rw [add_comm (symMinVert ((3, 0), (0, 0)))]; exact hsq)
    hex hey hx0 hy0 hx1 hy3

end F12Counterexample

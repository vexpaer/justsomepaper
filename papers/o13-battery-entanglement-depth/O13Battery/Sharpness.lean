import O13Battery.MainTheorem

/-!
# Sharpness of the Entanglement-Depth Speed Frontier (Balanced Cluster-Flip Construction)

This file constructs, for every `N ≥ 1`, `1 ≤ k ≤ N`, and `T > 0`, an explicit
time-independent Hermitian Hamiltonian `H` on `N` qubits whose complete-charging
trajectory from `|↓⟩^{⊗N}` to `e^{iθ} |↑⟩^{⊗N}` at time `T` has entanglement depth
at most `k` along `[0, T]` and achieves the exact frontier rate
`η = η_K = 1 / √⌈N / k⌉`.
-/

namespace O13Battery

open Complex Matrix Finset Real

/-- Balanced partition of `Fin N` into `m = ⌈N / k⌉` nonempty blocks of size `≤ k`,
assigning qubit `i` to block `i % m`. -/
noncomputable def balancedPartition {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (_hkN : k ≤ N) :
    BlockPartition N (Nat.ceil ((N : ℝ) / k)) :=
  let m := Nat.ceil ((N : ℝ) / k)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hk))
  have hm_le_N : m ≤ N := by
    rw [Nat.ceil_le]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_le_self (Nat.cast_nonneg N) h1
  { block := fun α => Finset.univ.filter (fun i : Fin N => i.1 % m = α.1)
    nonempty := fun α => by
      refine ⟨⟨α.1, lt_of_lt_of_le α.2 hm_le_N⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.mod_eq_of_lt α.2
    disjoint := fun α β hne => by
      rw [Finset.disjoint_left]
      intro i hiα hiβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiα hiβ
      exact hne (Fin.ext (hiα.symm.trans hiβ))
    cover := fun i => ⟨⟨i.1 % m, Nat.mod_lt _ hm_pos⟩, by simp⟩ }

lemma balancedPartition_card_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkN : k ≤ N)
    (α : Fin (Nat.ceil ((N : ℝ) / k))) :
    ((balancedPartition hN hk hkN).block α).card ≤ k := by
  let m := Nat.ceil ((N : ℝ) / k)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hk))
  have hN_le_mk : N ≤ m * k := by
    have h : (N : ℝ) / k ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ (Nat.cast_pos.2 hk)] at h
    exact_mod_cast (by linarith : (N : ℝ) ≤ (m : ℝ) * k)
  have hinj : ∀ i ∈ (balancedPartition hN hk hkN).block α,
      ∀ j ∈ (balancedPartition hN hk hkN).block α, i.1 / m = j.1 / m → i = j := by
    intro i hi j hj hdiv
    simp only [balancedPartition, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hi' : i.1 % m = α.1 := hi
    have hj' : j.1 % m = α.1 := hj
    apply Fin.ext
    rw [← Nat.div_add_mod i.1 m, ← Nat.div_add_mod j.1 m, hdiv, hi', hj']
  have hlt_k : ∀ i ∈ (balancedPartition hN hk hkN).block α, i.1 / m < k := by
    intro i _
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 hN_le_mk)
  let f : Fin N → Fin k := fun i =>
    if h : i.1 / m < k then ⟨i.1 / m, h⟩ else ⟨0, hk⟩
  have hcard := Finset.card_le_card_of_injOn f (fun i _ => Finset.mem_univ (f i))
    (fun i hi j hj hfeq => by
      have hi' : i.1 / m < k := hlt_k i hi
      have hj' : j.1 / m < k := hlt_k j hj
      have hval : i.1 / m = j.1 / m := by
        simpa [f, hi', hj'] using congrArg Fin.val hfeq
      exact hinj i hi j hj hval)
  exact hcard.trans_eq (by simp)

/-- Local flip condition on block `α`: `x` and `y` are opposite constant bitstrings on `P.block α`
and agree everywhere outside `P.block α`. -/
def isBlockFlip {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x y : QubitBasis N) : Prop :=
  ((restrictBasis P α x = (fun _ => false) ∧ restrictBasis P α y = (fun _ => true)) ∨
   (restrictBasis P α x = (fun _ => true) ∧ restrictBasis P α y = (fun _ => false))) ∧
  ∀ i : Fin N, i ∉ P.block α → x i = y i

instance {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x y : QubitBasis N) :
    Decidable (isBlockFlip P α x y) := by
  unfold isBlockFlip
  infer_instance

/-- Cluster-flip Hamiltonian `H_m = g ∑_α X_α` with coupling `g : ℝ`. -/
def clusterFlipMatrix {N m : ℕ} (P : BlockPartition N m) (g : ℝ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  fun x y => ∑ α : Fin m, if isBlockFlip P α x y then (g : ℂ) else 0

lemma isBlockFlip_symm {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x y : QubitBasis N) :
    isBlockFlip P α x y ↔ isBlockFlip P α y x := by
  unfold isBlockFlip
  constructor <;> rintro ⟨h1 | h1, h2⟩
  · exact ⟨Or.inr ⟨h1.2, h1.1⟩, fun i hi => (h2 i hi).symm⟩
  · exact ⟨Or.inl ⟨h1.2, h1.1⟩, fun i hi => (h2 i hi).symm⟩
  · exact ⟨Or.inr ⟨h1.2, h1.1⟩, fun i hi => (h2 i hi).symm⟩
  · exact ⟨Or.inl ⟨h1.2, h1.1⟩, fun i hi => (h2 i hi).symm⟩

lemma clusterFlipMatrix_isHermitian {N m : ℕ} (P : BlockPartition N m) (g : ℝ) :
    (clusterFlipMatrix P g).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, clusterFlipMatrix, star_sum]
  apply Finset.sum_congr rfl; intro α _
  by_cases h : isBlockFlip P α y x
  · rw [if_pos h, if_pos ((isBlockFlip_symm P α y x).1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h ((isBlockFlip_symm P α x y).1 h')), star_zero]

/-- Explicit cluster-flip product trajectory:
`φ_t(x) = ∏ α, (if x|_{B_α} = all-false then cos(gt) else if x|_{B_α} = all-true then -I sin(gt) else 0)`. -/
noncomputable def clusterFlipOrbit {N m : ℕ} (P : BlockPartition N m) (g t : ℝ) : QubitState N :=
  fun x => ∏ α : Fin m,
    if restrictBasis P α x = (fun _ => false) then (Real.cos (g * t) : ℂ)
    else if restrictBasis P α x = (fun _ => true) then -Complex.I * (Real.sin (g * t) : ℂ)
    else 0

lemma clusterFlipOrbit_isProduct {N m : ℕ} (P : BlockPartition N m) (g t : ℝ) :
    IsProductAcross P (clusterFlipOrbit P g t) :=
  ⟨fun _ b =>
    if b = (fun _ => false) then (Real.cos (g * t) : ℂ)
    else if b = (fun _ => true) then -Complex.I * (Real.sin (g * t) : ℂ)
    else 0,
   fun _ => rfl⟩

lemma block_false_ne_true {N m : ℕ} (P : BlockPartition N m) (α : Fin m) :
    (fun _ : {i : Fin N // i ∈ P.block α} => false) ≠ (fun _ => true) := by
  intro h
  obtain ⟨i, hi⟩ := P.nonempty α
  exact Bool.false_ne_true (congrFun h ⟨i, hi⟩)

lemma clusterFlipOrbit_zero {N m : ℕ} (P : BlockPartition N m) (g : ℝ) :
    clusterFlipOrbit P g 0 = allDown N := by
  ext x
  simp only [clusterFlipOrbit, mul_zero, Real.cos_zero, Complex.ofReal_one,
    Real.sin_zero, Complex.ofReal_zero, mul_zero, allDown]
  by_cases hx : x = (fun _ => false)
  · subst hx
    rw [if_pos rfl]
    apply Finset.prod_eq_one; intro α _
    have h : restrictBasis P α (fun _ => false) = (fun _ => false) := rfl
    rw [if_pos h]
  · rw [if_neg hx]
    have hex : ∃ i : Fin N, x i ≠ false := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨α, hα⟩ := P.cover i
    have hne : restrictBasis P α x ≠ (fun _ => false) := by
      intro heq; exact hi (congrFun heq ⟨i, hα⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ α)
    rw [if_neg hne]
    split_ifs <;> rfl

lemma clusterFlipOrbit_T {N m : ℕ} (P : BlockPartition N m) {T : ℝ} (hT : 0 < T) :
    clusterFlipOrbit P (Real.pi / (2 * T)) T =
    fun x => Complex.exp (Complex.I * ((-(m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) * allUp N x := by
  have hgt : Real.pi / (2 * T) * T = Real.pi / 2 := by field_simp
  ext x
  simp only [clusterFlipOrbit, hgt, Real.cos_pi_div_two, Complex.ofReal_zero,
    Real.sin_pi_div_two, Complex.ofReal_one, mul_one, allUp]
  by_cases hx : x = (fun _ => true)
  · subst hx
    rw [if_pos rfl, mul_one]
    have hprod : ∏ α : Fin m, (if restrictBasis P α (fun _ => true) = (fun _ => false) then (0 : ℂ)
        else if restrictBasis P α (fun _ => true) = (fun _ => true) then -Complex.I else 0) =
        (-Complex.I) ^ m := by
      calc _ = ∏ _α : Fin m, (-Complex.I) := by
            apply Finset.prod_congr rfl; intro α _
            have hne : restrictBasis P α (fun _ => true) ≠ (fun _ => false) :=
              (block_false_ne_true P α).symm
            have htr : restrictBasis P α (fun _ => true) = (fun _ => true) := rfl
            rw [if_neg hne, if_pos htr]
        _ = (-Complex.I) ^ m := by simp
    rw [hprod]
    have hexp : Complex.exp (Complex.I * ((-(m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) = (-Complex.I) ^ m := by
      have h1 : Complex.I * ((-(m : ℝ) * Real.pi / 2 : ℝ) : ℂ) =
          (m : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_nat_mul]
      congr 1
      have h2 : -(Real.pi / 2 : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    exact hexp.symm
  · rw [if_neg hx, mul_zero]
    have hex : ∃ i : Fin N, x i ≠ true := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨α, hα⟩ := P.cover i
    have hne : restrictBasis P α x ≠ (fun _ => true) := by
      intro heq; exact hi (congrFun heq ⟨i, hα⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ α)
    by_cases h1 : restrictBasis P α x = (fun _ => false)
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg hne]

/-- `clusterFlipOrbit P g t` satisfies the exact Schrödinger equation `d/dt φ(t) = -I * H_m *ᵥ φ(t)`. -/
lemma clusterFlipOrbit_hasDerivAt {N m : ℕ} (P : BlockPartition N m) (g t : ℝ) (x : QubitBasis N) :
    HasDerivAt (fun s => clusterFlipOrbit P g s x)
      (-Complex.I * (clusterFlipMatrix P g).mulVec (clusterFlipOrbit P g t) x) t := by
  -- Differentiate the product ∏ α, factor α s x
  let factor : Fin m → ℝ → ℂ := fun α s =>
    if restrictBasis P α x = (fun _ => false) then (Real.cos (g * s) : ℂ)
    else if restrictBasis P α x = (fun _ => true) then -Complex.I * (Real.sin (g * s) : ℂ)
    else 0
  let factor' : Fin m → ℂ := fun α =>
    if restrictBasis P α x = (fun _ => false) then -(g : ℂ) * (Real.sin (g * t) : ℂ)
    else if restrictBasis P α x = (fun _ => true) then -Complex.I * (g : ℂ) * (Real.cos (g * t) : ℂ)
    else 0
  have hfd : ∀ α : Fin m, HasDerivAt (factor α) (factor' α) t := by
    intro α
    dsimp only [factor, factor']
    split_ifs
    · have hlin : HasDerivAt (fun s : ℝ => g * s) g t := by
        simpa using (hasDerivAt_id t).const_mul g
      have h1 : HasDerivAt (fun s : ℝ => Real.cos (g * s)) (-Real.sin (g * t) * g) t :=
        (Real.hasDerivAt_cos (g * t)).comp t hlin
      have h2 : HasDerivAt (fun s : ℝ => (Real.cos (g * s) : ℂ)) ((-Real.sin (g * t) * g : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      have heq : ((-Real.sin (g * t) * g : ℝ) : ℂ) = -(g : ℂ) * (Real.sin (g * t) : ℂ) := by
        push_cast; ring
      rwa [heq] at h2
    · have hlin : HasDerivAt (fun s : ℝ => g * s) g t := by
        simpa using (hasDerivAt_id t).const_mul g
      have h1 : HasDerivAt (fun s : ℝ => Real.sin (g * s)) (Real.cos (g * t) * g) t :=
        (Real.hasDerivAt_sin (g * t)).comp t hlin
      have h2 : HasDerivAt (fun s : ℝ => -Complex.I * (Real.sin (g * s) : ℂ))
          (-Complex.I * ((Real.cos (g * t) * g : ℝ) : ℂ)) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul (-Complex.I)
      have heq : -Complex.I * ((Real.cos (g * t) * g : ℝ) : ℂ) = -Complex.I * (g : ℂ) * (Real.cos (g * t) : ℂ) := by
        push_cast; ring
      rwa [heq] at h2
    · exact hasDerivAt_const t (0 : ℂ)
  have hprod_d := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
    (f := factor) (f' := factor') (fun α _ => hfd α)
  suffices hval : -Complex.I * (clusterFlipMatrix P g).mulVec (clusterFlipOrbit P g t) x =
      ∑ α : Fin m, (∏ β ∈ Finset.univ.erase α, factor β t) * factor' α by
    rw [hval]
    simpa [clusterFlipOrbit, factor, smul_eq_mul] using hprod_d
  simp only [Matrix.mulVec, dotProduct, clusterFlipMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro α _
  -- For fixed α, there is at most one y with isBlockFlip P α x y!
  by_cases hxf : restrictBasis P α x = (fun _ => false)
  · let y0 : QubitBasis N := swapBlock P α (fun _ => true) x
    have hy0_flip : isBlockFlip P α x y0 := by
      refine ⟨Or.inl ⟨hxf, ?_⟩, ?_⟩
      · ext ⟨i, hi⟩; simp [y0, restrictBasis, swapBlock, hi]
      · intro i hi; simp [y0, swapBlock, hi]
    have huniq : ∀ y : QubitBasis N, isBlockFlip P α x y ↔ y = y0 := by
      intro y; constructor
      · rintro ⟨⟨_, hyt⟩ | ⟨hxt, _⟩, hrest⟩
        · ext i
          by_cases hi : i ∈ P.block α
          · simp only [y0, swapBlock, hi, ↓reduceIte]
            exact congrFun hyt ⟨i, hi⟩
          · simp only [y0, swapBlock, hi, ↓reduceIte]
            exact (hrest i hi).symm
        · exact absurd (hxf.symm.trans hxt) (block_false_ne_true P α)
      · rintro rfl; exact hy0_flip
    have hsum_y : ∑ y : QubitBasis N, -Complex.I * ((if isBlockFlip P α x y then (g : ℂ) else 0) *
          clusterFlipOrbit P g t y) =
        -Complex.I * ((g : ℂ) * clusterFlipOrbit P g t y0) := by
      rw [Finset.sum_eq_single y0]
      · rw [if_pos hy0_flip]
      · intro y _ hy; rw [if_neg (fun h => hy ((huniq y).1 h)), zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y0) h
    rw [hsum_y]
    -- Factor clusterFlipOrbit P g t y0 = (-I * sin(gt)) * ∏ β ≠ α, factor β t
    have hy0_orb : clusterFlipOrbit P g t y0 =
        (-Complex.I * (Real.sin (g * t) : ℂ)) * ∏ β ∈ Finset.univ.erase α, factor β t := by
      unfold clusterFlipOrbit
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
      congr 1
      · have hyt : restrictBasis P α y0 = (fun _ => true) := by
          ext ⟨i, hi⟩; simp [y0, restrictBasis, swapBlock, hi]
        rw [if_neg (hyt.symm ▸ (block_false_ne_true P α).symm), if_pos hyt]
      · apply Finset.prod_congr rfl; intro β hβ
        have hres : restrictBasis P β y0 = restrictBasis P β x := by
          ext ⟨i, hi⟩
          have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α (Finset.ne_of_mem_erase hβ)) hi
          simp [y0, restrictBasis, swapBlock, hnot]
        simp [factor, hres]
    rw [hy0_orb]
    simp only [factor', hxf, ↓reduceIte]
    have hI : -Complex.I * -Complex.I = -1 := by simp
    calc -Complex.I * ((g : ℂ) * (-Complex.I * (Real.sin (g * t) : ℂ) * ∏ β ∈ Finset.univ.erase α, factor β t))
        = (-Complex.I * -Complex.I) * ((g : ℂ) * (Real.sin (g * t) : ℂ) * ∏ β ∈ Finset.univ.erase α, factor β t) := by ring
      _ = (∏ β ∈ Finset.univ.erase α, factor β t) * (-(g : ℂ) * (Real.sin (g * t) : ℂ)) := by rw [hI]; ring
  · by_cases hxt : restrictBasis P α x = (fun _ => true)
    · let y0 : QubitBasis N := swapBlock P α (fun _ => false) x
      have hy0_flip : isBlockFlip P α x y0 := by
        refine ⟨Or.inr ⟨hxt, ?_⟩, ?_⟩
        · ext ⟨i, hi⟩; simp [y0, restrictBasis, swapBlock, hi]
        · intro i hi; simp [y0, swapBlock, hi]
      have huniq : ∀ y : QubitBasis N, isBlockFlip P α x y ↔ y = y0 := by
        intro y; constructor
        · rintro ⟨⟨hxf', _⟩ | ⟨_, hyf⟩, hrest⟩
          · exact absurd hxf' hxf
          · ext i
            by_cases hi : i ∈ P.block α
            · simp only [y0, swapBlock, hi, ↓reduceIte]
              exact congrFun hyf ⟨i, hi⟩
            · simp only [y0, swapBlock, hi, ↓reduceIte]
              exact (hrest i hi).symm
        · rintro rfl; exact hy0_flip
      have hsum_y : ∑ y : QubitBasis N, -Complex.I * ((if isBlockFlip P α x y then (g : ℂ) else 0) *
            clusterFlipOrbit P g t y) =
          -Complex.I * ((g : ℂ) * clusterFlipOrbit P g t y0) := by
        rw [Finset.sum_eq_single y0]
        · rw [if_pos hy0_flip]
        · intro y _ hy; rw [if_neg (fun h => hy ((huniq y).1 h)), zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ y0) h
      rw [hsum_y]
      have hy0_orb : clusterFlipOrbit P g t y0 =
          (Real.cos (g * t) : ℂ) * ∏ β ∈ Finset.univ.erase α, factor β t := by
        unfold clusterFlipOrbit
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
        congr 1
        · have hyf : restrictBasis P α y0 = (fun _ => false) := by
            ext ⟨i, hi⟩; simp [y0, restrictBasis, swapBlock, hi]
          rw [if_pos hyf]
        · apply Finset.prod_congr rfl; intro β hβ
          have hres : restrictBasis P β y0 = restrictBasis P β x := by
            ext ⟨i, hi⟩
            have hnot : i ∉ P.block α := Finset.disjoint_left.1 (P.disjoint β α (Finset.ne_of_mem_erase hβ)) hi
            simp [y0, restrictBasis, swapBlock, hnot]
          simp [factor, hres]
      rw [hy0_orb]
      dsimp only [factor']
      rw [if_neg hxf, if_pos hxt]
      ring
    · -- Neither all-false nor all-true on block α: both sides are 0!
      simp only [factor', hxf, hxt, ↓reduceIte, mul_zero]
      apply Finset.sum_eq_zero; intro y _
      have hnot : ¬ isBlockFlip P α x y := by
        rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
        · exact hxf h1
        · exact hxt h1
      rw [if_neg hnot, zero_mul, mul_zero]

/-- ODE uniqueness for the Schrödinger equation: any two solutions of `d/dt ψ(t) = -I * H *ᵥ ψ(t)`
for a Hermitian matrix `H` with the same initial state `ψ(0)` coincide for all `t ∈ ℝ`!
(Proof: `d/dt ‖ψ₁(t) - ψ₂(t)‖² = 2 Re ⟨ψ₁ - ψ₂ | -I H (ψ₁ - ψ₂)⟩ = 0` since `H` is Hermitian!) -/
lemma schrodinger_unique {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₁ ψ₂ : ℝ → QubitState N)
    (h0 : ψ₁ 0 = ψ₂ 0)
    (hd1 : ∀ t x, HasDerivAt (fun s => ψ₁ s x) (-Complex.I * H.mulVec (ψ₁ t) x) t)
    (hd2 : ∀ t x, HasDerivAt (fun s => ψ₂ s x) (-Complex.I * H.mulVec (ψ₂ t) x) t) :
    ∀ t : ℝ, ψ₁ t = ψ₂ t := by
  let δ : ℝ → QubitState N := fun t x => ψ₁ t x - ψ₂ t x
  let E : ℝ → ℝ := fun t => qNormSq (δ t)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E 0 t := by
    intro t
    have hδd : ∀ x, HasDerivAt (fun s => δ s x) (-Complex.I * H.mulVec (δ t) x) t := by
      intro x
      have h := (hd1 t x).fun_sub (hd2 t x)
      have heq : -Complex.I * H.mulVec (ψ₁ t) x - -Complex.I * H.mulVec (ψ₂ t) x =
          -Complex.I * H.mulVec (δ t) x := by
        simp only [Matrix.mulVec, dotProduct, δ, mul_sub, Finset.sum_sub_distrib]
      rwa [heq] at h
    have hE_d : HasDerivAt E (2 * (qInner (δ t) (fun x => -Complex.I * H.mulVec (δ t) x)).re) t := by
      have hterm : ∀ x : QubitBasis N, HasDerivAt (fun s => Complex.normSq (δ s x))
          (2 * (starRingEnd ℂ (δ t x) * (-Complex.I * H.mulVec (δ t) x)).re) t := by
        intro x
        have hre : HasDerivAt (fun s => (δ s x).re) ((-Complex.I * H.mulVec (δ t) x).re) t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hδd x)
        have him : HasDerivAt (fun s => (δ s x).im) ((-Complex.I * H.mulVec (δ t) x).im) t :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hδd x)
        have hsq := (hre.fun_mul hre).fun_add (him.fun_mul him)
        have hf_eq : (fun s => (δ s x).re * (δ s x).re + (δ s x).im * (δ s x).im) =
            (fun s => Complex.normSq (δ s x)) := by
          ext s; simp [Complex.normSq_apply]
        have hd_eq : ((-Complex.I * H.mulVec (δ t) x).re * (δ t x).re +
              (δ t x).re * (-Complex.I * H.mulVec (δ t) x).re) +
            ((-Complex.I * H.mulVec (δ t) x).im * (δ t x).im +
              (δ t x).im * (-Complex.I * H.mulVec (δ t) x).im) =
            2 * (starRingEnd ℂ (δ t x) * (-Complex.I * H.mulVec (δ t) x)).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        rw [hf_eq, hd_eq] at hsq
        exact hsq
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (QubitBasis N)))
        (fun x _ => hterm x)
      have hd_eq : ∑ x : QubitBasis N, 2 * (starRingEnd ℂ (δ t x) * (-Complex.I * H.mulVec (δ t) x)).re =
          2 * (qInner (δ t) (fun x => -Complex.I * H.mulVec (δ t) x)).re := by
        simp only [qInner, Complex.re_sum, Finset.mul_sum]
      rwa [hd_eq] at hsum
    -- Show Re ⟨δ | -I H δ⟩ = 0 because ⟨δ | H δ⟩ is real (H is Hermitian)!
    have hreal_H : starRingEnd ℂ (qInner (δ t) (H.mulVec (δ t))) = qInner (δ t) (H.mulVec (δ t)) := by
      simp only [qInner, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      have hHyx : starRingEnd ℂ (H y x) = H x y := by
        have := congrFun (congrFun hH.eq x) y
        simpa [Matrix.conjTranspose_apply] using this
      rw [starRingEnd_self_apply, hHyx]; ring
    have him0 : (qInner (δ t) (H.mulVec (δ t))).im = 0 := by
      have h := congrArg Complex.im hreal_H
      simp only [Complex.conj_im] at h
      linarith
    have hzero : 2 * (qInner (δ t) (fun x => -Complex.I * H.mulVec (δ t) x)).re = 0 := by
      have h1 : qInner (δ t) (fun x => -Complex.I * H.mulVec (δ t) x) =
          -Complex.I * qInner (δ t) (H.mulVec (δ t)) := by
        simp only [qInner, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [h1]
      simp [Complex.mul_re, him0]
    rwa [hzero] at hE_d
  have hE_const : ∀ t : ℝ, E t = E 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hE_deriv s).differentiableAt)
      (fun s => (hE_deriv s).deriv) t 0
  have hE0 : E 0 = 0 := by
    simp [E, qNormSq, δ, h0]
  intro t; ext x
  have hEt : E t = 0 := (hE_const t).trans hE0
  have hnn : ∀ y ∈ (Finset.univ : Finset (QubitBasis N)), 0 ≤ Complex.normSq (δ t y) :=
    fun _ _ => Complex.normSq_nonneg _
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hEt x (Finset.mem_univ x)
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 hx0)

/-- **Main Theorem 3 (Exact Sharpness of the Entanglement-Depth Speed Frontier)**:
For every `N ≥ 1`, `1 ≤ k ≤ N`, and `T > 0`, there exists a time-independent Hermitian
Hamiltonian `H` on `N` qubits such that:
1. `H` completely charges `|↓⟩^{⊗N}` to `e^{iθ} |↑⟩^{⊗N}` at time `T`,
2. `EntDepthLe k (unitaryEvolution H hH t (allDown N))` for all `t ∈ [0, T]`,
3. Both the global and cyclic QSL-normalized rates attain the exact frontier
   `η = 1 / √⌈N / k⌉`! -/
theorem o13_sharpness_cluster_flip {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkN : k ≤ N)
    {T : ℝ} (hT : 0 < T) :
    ∃ (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian) (θ : ℝ),
      unitaryEvolution H hH T (allDown N) = (fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x) ∧
      (∀ t ∈ Set.Icc 0 T, EntDepthLe k (unitaryEvolution H hH t (allDown N))) ∧
      max (Real.pi / (2 * energySD H (allDown N)))
          (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) / T =
        1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) := by
  set m : ℕ := Nat.ceil ((N : ℝ) / k)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hk))
  let P := balancedPartition hN hk hkN
  set g : ℝ := Real.pi / (2 * T)
  have hg_pos : 0 < g := div_pos Real.pi_pos (by positivity)
  let H := clusterFlipMatrix P g
  let hH := clusterFlipMatrix_isHermitian P g
  -- Show unitaryEvolution H hH t (allDown N) = clusterFlipOrbit P g t for all t ∈ ℝ!
  have horbit_eq : ∀ t : ℝ, unitaryEvolution H hH t (allDown N) = clusterFlipOrbit P g t :=
    schrodinger_unique H hH (fun t => unitaryEvolution H hH t (allDown N)) (clusterFlipOrbit P g)
      ((unitaryEvolution_zero H hH (allDown N)).trans (clusterFlipOrbit_zero P g).symm)
      (fun t x => unitaryEvolution_hasDerivAt H hH (allDown N) t x)
      (fun t x => clusterFlipOrbit_hasDerivAt P g t x)
  -- Final state at T
  have hfinal : unitaryEvolution H hH T (allDown N) =
      fun x => Complex.exp (Complex.I * ((-(m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) * allUp N x := by
    rw [horbit_eq T]; exact clusterFlipOrbit_T P hT
  -- Entanglement depth ≤ k along all of [0, T]
  have hdepth : ∀ t ∈ Set.Icc 0 T, EntDepthLe k (unitaryEvolution H hH t (allDown N)) := by
    intro t _
    rw [horbit_eq t]
    exact ⟨m, P, balancedPartition_card_le hN hk hkN, clusterFlipOrbit_isProduct P g t⟩
  -- Compute energyExpect H (allDown N) = 0 and energyVar H (allDown N) = m * g²
  have hH_down : ∀ x : QubitBasis N, H.mulVec (allDown N) x =
      ∑ α : Fin m, if isBlockFlip P α x (fun _ => false) then (g : ℂ) else 0 := by
    intro x
    simp only [Matrix.mulVec, dotProduct, allDown, H, clusterFlipMatrix]
    rw [Finset.sum_eq_single (fun _ : Fin N => false)]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp0 : energyExpect H (allDown N) = 0 := by
    unfold energyExpect qInner
    rw [Finset.sum_eq_single (fun _ : Fin N => false)]
    · rw [allDown, if_pos rfl, map_one, one_mul, hH_down]
      have h0 : ∑ α : Fin m, (if isBlockFlip P α (fun _ => false) (fun _ => false) then (g : ℂ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro α _
        have hnot : ¬ isBlockFlip P α (fun _ => false) (fun _ => false) := by
          rintro ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ <;> exact block_false_ne_true P α h
        rw [if_neg hnot]
      rw [h0, Complex.zero_re]
    · intro x _ hx; simp [allDown, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For each x, at most one α has isBlockFlip P α x (fun _ => false), namely x = swapBlock P α true false!
  have hnorm_H_down : qNormSq (H.mulVec (allDown N)) = (m : ℝ) * g ^ 2 := by
    unfold qNormSq
    let flipState : Fin m → QubitBasis N := fun α => swapBlock P α (fun _ => true) (fun _ => false)
    have hflip_inj : Function.Injective flipState := by
      intro α β heq
      obtain ⟨i, hi⟩ := P.nonempty α
      have h1 : flipState α i = true := by simp [flipState, swapBlock, hi]
      have h2 : flipState β i = true := heq ▸ h1
      by_contra hne
      have hnot : i ∉ P.block β := Finset.disjoint_left.1 (P.disjoint α β hne) hi
      have h3 : flipState β i = false := by simp [flipState, swapBlock, hnot]
      exact Bool.false_ne_true (h3.symm.trans h2)
    have hflip_iff : ∀ (α : Fin m) (x : QubitBasis N),
        isBlockFlip P α x (fun _ => false) ↔ x = flipState α := by
      intro α x; constructor
      · rintro ⟨⟨_, hfalse⟩ | ⟨hxt, _⟩, hrest⟩
        · exact absurd hfalse (block_false_ne_true P α)
        · ext i
          by_cases hi : i ∈ P.block α
          · simp only [flipState, swapBlock, hi, ↓reduceIte]
            exact congrFun hxt ⟨i, hi⟩
          · simp only [flipState, swapBlock, hi, ↓reduceIte]
            exact hrest i hi
      · rintro rfl
        refine ⟨Or.inr ⟨?_, rfl⟩, ?_⟩
        · ext ⟨i, hi⟩; simp [flipState, restrictBasis, swapBlock, hi]
        · intro i hi; simp [flipState, swapBlock, hi]
    have hval_x : ∀ x : QubitBasis N, Complex.normSq (H.mulVec (allDown N) x) =
        ∑ α : Fin m, if x = flipState α then g ^ 2 else 0 := by
      intro x
      rw [hH_down x]
      by_cases hex : ∃ α : Fin m, x = flipState α
      · obtain ⟨α, rfl⟩ := hex
        have hsum1 : ∑ β : Fin m, (if isBlockFlip P β (flipState α) (fun _ => false) then (g : ℂ) else 0) = (g : ℂ) := by
          rw [Finset.sum_eq_single α]
          · rw [if_pos ((hflip_iff α _).2 rfl)]
          · intro β _ hβα; rw [if_neg (fun h => hβα (hflip_inj ((hflip_iff β _).1 h).symm))]
          · intro h; exact absurd (Finset.mem_univ α) h
        have hsum2 : ∑ β : Fin m, (if flipState α = flipState β then g ^ 2 else 0) = g ^ 2 := by
          rw [Finset.sum_eq_single α]
          · rw [if_pos rfl]
          · intro β _ hβα; rw [if_neg (fun h => hβα (hflip_inj h).symm)]
          · intro h; exact absurd (Finset.mem_univ α) h
        rw [hsum1, hsum2, Complex.normSq_ofReal, sq]
      · push Not at hex
        have hsum1 : ∑ β : Fin m, (if isBlockFlip P β x (fun _ => false) then (g : ℂ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro β _; rw [if_neg (fun h => hex β ((hflip_iff β x).1 h))]
        have hsum2 : ∑ β : Fin m, (if x = flipState β then g ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro β _; rw [if_neg (hex β)]
        rw [hsum1, hsum2, map_zero]
    simp_rw [hval_x]
    rw [Finset.sum_comm]
    calc ∑ α : Fin m, ∑ x : QubitBasis N, (if x = flipState α then g ^ 2 else 0)
        = ∑ _α : Fin m, g ^ 2 := by
            apply Finset.sum_congr rfl; intro α _; simp
      _ = (m : ℝ) * g ^ 2 := by simp
  -- Deduce Δ H = g √m, τ_MT / T = 1 / √m, and τ_ML / T ≤ 1 / √m (by o13_global_conjecture!)
  have hSD_eq : energySD H (allDown N) = g * Real.sqrt m := by
    unfold energySD energyVar
    rw [hnorm_H_down, hexp0, zero_pow (by norm_num), sub_zero,
      Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (le_of_lt hg_pos), mul_comm]
  have hMT_eq : (Real.pi / (2 * energySD H (allDown N))) / T = 1 / Real.sqrt m := by
    rw [hSD_eq]
    have hsqrt_ne : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.2 hm_pos))
    dsimp only [g]
    field_simp
  -- By o13_global_conjecture, max(τ_MT, τ_ML) / T ≤ 1 / √m, while τ_MT / T = 1 / √m!
  obtain ⟨_, hη_le, _, _⟩ := o13_global_conjecture hN hk H hH hT hfinal hdepth
  have hη_ge : 1 / Real.sqrt m ≤
      max (Real.pi / (2 * energySD H (allDown N)))
          (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) / T := by
    rw [← hMT_eq]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hT)
  exact ⟨H, hH, -(m : ℝ) * Real.pi / 2, hfinal, hdepth, le_antisymm hη_le hη_ge⟩

end O13Battery

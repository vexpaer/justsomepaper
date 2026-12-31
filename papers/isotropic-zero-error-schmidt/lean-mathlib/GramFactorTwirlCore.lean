import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost

/-!
# Reusable Gram-Factor Twirling, Neumann Perturbation, Walsh Lipschitz & Parity Obstruction Core

Shared Lean 4.36.0 + Mathlib infrastructure for the remaining rank-5 Gram-factor,
heterogeneous-box, and Bernstein-curve sub-papers of
`papers/isotropic-zero-error-schmidt`:

1. `neumann_inv_perturbation`: certified Neumann-series linear solver — if
   `‖I - V C‖_∞ ≤ 1/2` and `‖V‖_∞ ≤ K_V`, then `C` is invertible and
   `C δ = r` has a unique solution with `‖δ‖_∞ ≤ 2 K_V ‖r‖_∞`.
2. `cube_walsh_lipschitz`: `|∏_{i ∈ U} (2 F_i - 1) - (2 f - 1)^|U|| ≤ 2 n ε`
   whenever `|F_i - f| ≤ ε` and `[f - ε, f + ε] ⊆ [0, 1]`.
3. `gramFactor_mixture_isSchmidtNumberLe_five` (+ `gramFactor_perm_walshMoment`):
   exact `12^n`-unitary single-qubit Clifford-Pauli product twirl mapping any
   nonnegative mixture of rank-5 real Gram factors `P_k = X_k X_kᵀ` matching all
   Walsh moments `∏_{i ∈ U} (2 F_i - 1)` identically to
   `prodIsoState (fun _ : Fin n => 2) F`, unconditionally certifying
   `IsSchmidtNumberLe 5`.
4. `coherenceKernel_fw_gt_five_of_parity` (+ `coherenceKernel_dephasing_mono_fw`):
   unconditional factor-width `> 5` obstruction for binary coherence kernels
   via the exact AM-GM tangent line on the `(2, 3)` parity boundary, together
   with single-site dephasing monotonicity of `HasFactorWidthLe`.
-/

namespace IsotropicZeroErrorSchmidt.GramFactorTwirlCore

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost

/-! ### Part 1: Certified Neumann-Series Linear Solver -/

/-- If `‖I - V C‖_∞ ≤ 1/2` and `‖V‖_∞ ≤ K_V`, then for every `r` with `‖r‖_∞ ≤ M_r`,
there exists `δ` such that `C *ᵥ δ = r` and `‖δ‖_∞ ≤ 2 K_V M_r`. -/
theorem neumann_inv_perturbation {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (C V : Matrix α α ℝ) (K_V M_r : ℝ)
    (_hK_V : 0 ≤ K_V) (hM_r : 0 ≤ M_r)
    (h_err : ∀ i : α, ∑ j : α, |(1 - V * C) i j| ≤ 1 / 2)
    (h_V : ∀ i : α, ∑ j : α, |V i j| ≤ K_V)
    (r : α → ℝ) (hr : ∀ i : α, |r i| ≤ M_r) :
    ∃ δ : α → ℝ, C.mulVec δ = r ∧ ∀ i : α, |δ i| ≤ 2 * K_V * M_r := by
  have hnorm_bound : ∀ x : α → ℝ,
      ∀ i : α, |x i| ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun k => |(V.mulVec (C.mulVec x)) k|) := by
    intro x
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k => |x k|)
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k => |(V.mulVec (C.mulVec x)) k|)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨k₀⟩ := ‹Nonempty α›
      exact le_trans (abs_nonneg (x k₀))
        (Finset.le_sup' (f := fun k => |x k|) (Finset.mem_univ k₀))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => |x k|)
    have hdecomp : x i₀ = (V.mulVec (C.mulVec x)) i₀ + ((1 - V * C).mulVec x) i₀ := by
      have h1 : ((1 - V * C).mulVec x) i₀ = x i₀ - ((V * C).mulVec x) i₀ := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [h1, Matrix.mulVec_mulVec]
      ring
    have herr_i0 : |((1 - V * C).mulVec x) i₀| ≤ (1 / 2) * M := by
      calc |((1 - V * C).mulVec x) i₀|
          = |∑ j : α, (1 - V * C) i₀ j * x j| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : α, |(1 - V * C) i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : α, |(1 - V * C) i₀ j| * |x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : α, |(1 - V * C) i₀ j| * M := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := fun k => |x k|) (Finset.mem_univ j))
                (abs_nonneg _)
        _ = (∑ j : α, |(1 - V * C) i₀ j|) * M := by rw [← Finset.sum_mul]
        _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right (h_err i₀) hM_nonneg
    have hM_le : M ≤ 2 * R := by
      have hR_i0 : |(V.mulVec (C.mulVec x)) i₀| ≤ R :=
        Finset.le_sup' (f := fun k => |(V.mulVec (C.mulVec x)) k|) (Finset.mem_univ i₀)
      have htri : M ≤ |(V.mulVec (C.mulVec x)) i₀| + |((1 - V * C).mulVec x) i₀| := by
        dsimp only [M]
        rw [hi₀, hdecomp]
        exact abs_add_le _ _
      linarith
    intro i
    exact le_trans (Finset.le_sup' (f := fun k => |x k|) (Finset.mem_univ i)) hM_le
  have hinj : Function.Injective C.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    have h0 : C.mulVec x = 0 := hx
    have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun k => |(V.mulVec (C.mulVec x)) k|) = 0 := by
      simp [h0]
    have hle := hnorm_bound x i
    rw [hsup0, mul_zero] at hle
    exact abs_le.mp hle |>.1 |> fun h1 => le_antisymm (abs_le.mp hle).2 (by linarith)
  have hsurj : Function.Surjective C.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨δ, hδ⟩ := hsurj r
  refine ⟨δ, hδ, fun i => ?_⟩
  have hVr : ∀ k : α, |(V.mulVec (C.mulVec δ)) k| ≤ K_V * M_r := fun k => by
    rw [show C.mulVec δ = r from hδ]
    calc |(V.mulVec r) k|
        = |∑ j : α, V k j * r j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : α, |V k j * r j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : α, |V k j| * |r j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : α, |V k j| * M_r :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
      _ = (∑ j : α, |V k j|) * M_r := by rw [← Finset.sum_mul]
      _ ≤ K_V * M_r := mul_le_mul_of_nonneg_right (h_V k) hM_r
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun k => |(V.mulVec (C.mulVec δ)) k|) ≤ K_V * M_r :=
    Finset.sup'_le _ _ fun k _ => hVr k
  have hbound := hnorm_bound δ i
  linarith

/-! ### Part 2: Walsh-Moment Cube Lipschitz Bound -/

/-- Multilinear Lipschitz bound for Walsh moments on an `ℓ_∞` fidelity cube
`[f - ε, f + ε]^n ⊆ [0, 1]^n`. -/
theorem cube_walsh_lipschitz {n : ℕ} (F : Fin n → ℝ) (f ε : ℝ)
    (hε : 0 ≤ ε) (hf_lo : 0 ≤ f - ε) (hf_hi : f + ε ≤ 1)
    (hF : ∀ i : Fin n, |F i - f| ≤ ε) (U : Finset (Fin n)) :
    |(∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card| ≤ 2 * (n : ℝ) * ε := by
  have hf_abs : |2 * f - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hFi_abs : ∀ i : Fin n, |2 * F i - 1| ≤ 1 := fun i => by
    have hi := abs_le.mp (hF i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstep : ∀ S : Finset (Fin n),
      |(∏ i ∈ S, (2 * F i - 1)) - (2 * f - 1) ^ S.card| ≤ 2 * (S.card : ℝ) * ε := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', Nat.cast_add,
        Nat.cast_one]
      have hsplit :
          (2 * F a - 1) * (∏ i ∈ s, (2 * F i - 1)) - (2 * f - 1) * (2 * f - 1) ^ s.card =
          (2 * F a - 1) * ((∏ i ∈ s, (2 * F i - 1)) - (2 * f - 1) ^ s.card) +
          ((2 * F a - 1) - (2 * f - 1)) * (2 * f - 1) ^ s.card := by ring
      rw [hsplit]
      have h1 : |(2 * F a - 1) * ((∏ i ∈ s, (2 * F i - 1)) - (2 * f - 1) ^ s.card)| ≤
          2 * (s.card : ℝ) * ε := by
        rw [abs_mul]
        calc |2 * F a - 1| * |(∏ i ∈ s, (2 * F i - 1)) - (2 * f - 1) ^ s.card|
            ≤ 1 * (2 * (s.card : ℝ) * ε) :=
              mul_le_mul (hFi_abs a) ih (abs_nonneg _) zero_le_one
          _ = 2 * (s.card : ℝ) * ε := one_mul _
      have h2 : |((2 * F a - 1) - (2 * f - 1)) * (2 * f - 1) ^ s.card| ≤ 2 * ε := by
        rw [abs_mul, abs_pow]
        have hdiff : |(2 * F a - 1) - (2 * f - 1)| ≤ 2 * ε := by
          have : (2 * F a - 1) - (2 * f - 1) = 2 * (F a - f) := by ring
          rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hF a]
        have hpow : |2 * f - 1| ^ s.card ≤ 1 := pow_le_one₀ (abs_nonneg _) hf_abs
        calc |(2 * F a - 1) - (2 * f - 1)| * |2 * f - 1| ^ s.card
            ≤ (2 * ε) * 1 := mul_le_mul hdiff hpow (pow_nonneg (abs_nonneg _) _) (by linarith)
          _ = 2 * ε := mul_one _
      have htri := abs_add_le
        ((2 * F a - 1) * ((∏ i ∈ s, (2 * F i - 1)) - (2 * f - 1) ^ s.card))
        (((2 * F a - 1) - (2 * f - 1)) * (2 * f - 1) ^ s.card)
      linarith
  have hcard : (U.card : ℝ) ≤ (n : ℝ) := by
    have hle : U.card ≤ Fintype.card (Fin n) := Finset.card_le_univ U
    rw [Fintype.card_fin] at hle
    exact_mod_cast hle
  calc |(∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card|
      ≤ 2 * (U.card : ℝ) * ε := hstep U
    _ ≤ 2 * (n : ℝ) * ε := by nlinarith

/-! ### Part 3: Exact `12^n`-Unitary Clifford-Pauli Product Twirl & Rank-5 Gram Factors -/

/-- Binary product group `(ZMod 2)^n`. -/
abbrev G2 (n : ℕ) := ProdGroup (fun _ : Fin n => 2)

/-- Single-qubit Pauli matrix over `ℚ` indexed by `(x, z) ∈ (ZMod 2)^2`. -/
def pauli1Q (x z : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℚ :=
  fun a b => if a = b + x then (if z = 0 ∨ b = 0 then 1 else -1) else 0

/-- Single-qubit Pauli matrix over `ℂ`. -/
def pauli1 (x z : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => (pauli1Q x z a b : ℂ)

/-- Single-qubit Bell projector `Π_{u,v} = (1/2) |vec(P_{u,v})⟩⟨vec(P_{u,v})|` over `ℚ`. -/
def bellProj1Q (u v : ZMod 2) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℚ :=
  fun p q => (1 / 2 : ℚ) * pauli1Q u v p.1 p.2 * pauli1Q u v q.1 q.2

/-- Single-qubit Bell projector over `ℂ`. -/
def bellProj1 (u v : ZMod 2) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  fun p q => (bellProj1Q u v p q : ℂ)

/-- Single-qubit isotropic basis `E0 = Π_{0,0}` and `E1 = (1/3)(Π_{1,0} + Π_{0,1} + Π_{1,1})`. -/
def isoBasisE (flag : Bool) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  if flag then
    fun p q => ((1 / 3 : ℚ) : ℂ) *
      (bellProj1 1 0 p q + bellProj1 0 1 p q + bellProj1 1 1 p q)
  else
    bellProj1 0 0

/-- `1 / √2` in `ℂ`. -/
private noncomputable def invSqrt2C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma invSqrt2C_conj : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by
  simp [invSqrt2C]

private lemma invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (2 : ℂ)⁻¹ := by
  unfold invSqrt2C
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma invSqrt2C_sq : invSqrt2C ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrt2C_mul_self]

/-- Single-qubit 3-cycle Clifford unitary `C = (1/√2) [[1, -i], [1, i]]` cycling `Z → X → Y → Z`. -/
private noncomputable def cliffC : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b =>
    if a = 0 then
      if b = 0 then invSqrt2C else -Complex.I * invSqrt2C
    else
      if b = 0 then invSqrt2C else Complex.I * invSqrt2C

/-- Powers `C^m` for `m : Fin 3`. -/
private noncomputable def cliffPow : Fin 3 → Matrix (ZMod 2) (ZMod 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => cliffC
  | ⟨2, _⟩ => cliffC * cliffC

/-- The 12-element single-qubit Clifford-Pauli unitary ensemble `{C^m P_{x,z}}`. -/
private noncomputable def unitary12 (g : Fin 3 × ZMod 2 × ZMod 2) :
    Matrix (ZMod 2) (ZMod 2) ℂ :=
  cliffPow g.1 * pauli1 g.2.1 g.2.2

/-- Exhaustive case split on `ZMod 2` into literal `0` and `1`. -/
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

/-- Sum over `ZMod 2` equals `f 0 + f 1`. -/
private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private def pauli1Z (x z a b : ZMod 2) : ℤ :=
  if a = b + x then (if z = 0 ∨ b = 0 then 1 else -1) else 0

private lemma pauli1Q_eq_intCast (x z a b : ZMod 2) :
    pauli1Q x z a b = (pauli1Z x z a b : ℚ) := by
  unfold pauli1Q pauli1Z; split_ifs <;> norm_num

private lemma pauli_twirl_entry_Z :
    ∀ p q a b : ZMod 2 × ZMod 2,
      ∑ x : ZMod 2, ∑ z : ZMod 2,
        (pauli1Z x z p.1 a.1 * pauli1Z x z p.2 a.2) *
        (pauli1Z x z q.1 b.1 * pauli1Z x z q.2 b.2) =
      ∑ u : ZMod 2, ∑ v : ZMod 2,
        (pauli1Z u v p.1 p.2 * pauli1Z u v q.1 q.2) *
        (pauli1Z u v a.1 a.2 * pauli1Z u v b.1 b.2) := by
  decide

private lemma pauli_twirl_entry_Q (p q a b : ZMod 2 × ZMod 2) :
    (1 / 4 : ℚ) * ∑ x : ZMod 2, ∑ z : ZMod 2,
      (pauli1Q x z p.1 a.1 * pauli1Q x z p.2 a.2) *
      (pauli1Q x z q.1 b.1 * pauli1Q x z q.2 b.2) =
    ∑ u : ZMod 2, ∑ v : ZMod 2, bellProj1Q u v p q * bellProj1Q u v a b := by
  have hZ := congr_arg (Int.cast (R := ℚ)) (pauli_twirl_entry_Z p q a b)
  have hL : ∑ x : ZMod 2, ∑ z : ZMod 2,
      (pauli1Q x z p.1 a.1 * pauli1Q x z p.2 a.2) *
      (pauli1Q x z q.1 b.1 * pauli1Q x z q.2 b.2) =
      ((∑ x : ZMod 2, ∑ z : ZMod 2,
        (pauli1Z x z p.1 a.1 * pauli1Z x z p.2 a.2) *
        (pauli1Z x z q.1 b.1 * pauli1Z x z q.2 b.2) : ℤ) : ℚ) := by
    simp [pauli1Q_eq_intCast]
  have hR : ∑ u : ZMod 2, ∑ v : ZMod 2, bellProj1Q u v p q * bellProj1Q u v a b =
      (1 / 4 : ℚ) * ((∑ u : ZMod 2, ∑ v : ZMod 2,
        (pauli1Z u v p.1 p.2 * pauli1Z u v q.1 q.2) *
        (pauli1Z u v a.1 a.2 * pauli1Z u v b.1 b.2) : ℤ) : ℚ) := by
    simp only [bellProj1Q, pauli1Q_eq_intCast, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hL, hR, hZ]

private lemma bellProj1Z_sum_one (p q : ZMod 2 × ZMod 2) :
    pauli1Z 0 0 p.1 p.2 * pauli1Z 0 0 q.1 q.2 +
    pauli1Z 1 0 p.1 p.2 * pauli1Z 1 0 q.1 q.2 +
    pauli1Z 0 1 p.1 p.2 * pauli1Z 0 1 q.1 q.2 +
    pauli1Z 1 1 p.1 p.2 * pauli1Z 1 1 q.1 q.2 =
    if p = q then 2 else 0 := by
  decide +revert

private lemma bellProj1Q_sum_one (p q : ZMod 2 × ZMod 2) :
    bellProj1Q 0 0 p q + bellProj1Q 1 0 p q + bellProj1Q 0 1 p q + bellProj1Q 1 1 p q =
    if p = q then 1 else 0 := by
  have hZ := congr_arg (Int.cast (R := ℚ)) (bellProj1Z_sum_one p q)
  have hL : bellProj1Q 0 0 p q + bellProj1Q 1 0 p q + bellProj1Q 0 1 p q + bellProj1Q 1 1 p q =
      (1 / 2 : ℚ) * ((pauli1Z 0 0 p.1 p.2 * pauli1Z 0 0 q.1 q.2 +
        pauli1Z 1 0 p.1 p.2 * pauli1Z 1 0 q.1 q.2 +
        pauli1Z 0 1 p.1 p.2 * pauli1Z 0 1 q.1 q.2 +
        pauli1Z 1 1 p.1 p.2 * pauli1Z 1 1 q.1 q.2 : ℤ) : ℚ) := by
    simp only [bellProj1Q, pauli1Q_eq_intCast, Int.cast_add, Int.cast_mul]
    ring
  rw [hL, hZ]
  split_ifs <;> norm_num

private lemma pauli_twirl_entry (p q a b : ZMod 2 × ZMod 2) :
    (1 / 4 : ℂ) * ∑ x : ZMod 2, ∑ z : ZMod 2,
      (pauli1 x z p.1 a.1 * star (pauli1 x z p.2 a.2)) *
      star (pauli1 x z q.1 b.1 * star (pauli1 x z q.2 b.2)) =
    ∑ u : ZMod 2, ∑ v : ZMod 2, bellProj1 u v p q * bellProj1 u v a b := by
  have hQ := congr_arg (Rat.cast (K := ℂ)) (pauli_twirl_entry_Q p q a b)
  simpa [pauli1, bellProj1, Complex.star_def, Complex.conj_ofReal] using hQ

private lemma bellProj1_eq_smul_pureState (u v : ZMod 2) :
    bellProj1 u v = ((1 / 2 : ℚ) : ℂ) • pureState (vecOfMat (pauli1 u v)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [bellProj1, bellProj1Q, Matrix.smul_apply, pureState, vecOfMat, pauli1, smul_eq_mul,
    Complex.star_def, Rat.cast_mul, mul_assoc]
  have hconj : (starRingEnd ℂ) (pauli1Q u v q1 q2 : ℂ) = (pauli1Q u v q1 q2 : ℂ) := by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  rw [hconj]

private lemma cliffC_conj_pauli1_00 : cliffC * pauli1 0 0 * cliffCᴴ = pauli1 0 0 := by
  ext a b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_zmod2, cliffC, pauli1, pauli1Q,
      invSqrt2C_conj]
     ring_nf; simp [invSqrt2C_sq]; first | done | ring)

private lemma cliffC_conj_pauli1_01 : cliffC * pauli1 0 1 * cliffCᴴ = pauli1 1 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext a b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_zmod2, cliffC, pauli1, pauli1Q,
      invSqrt2C_conj, h11]
     ring_nf; simp [invSqrt2C_sq]; first | done | ring)

private lemma cliffC_conj_pauli1_10 : cliffC * pauli1 1 0 * cliffCᴴ = Complex.I • pauli1 1 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext a b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      sum_zmod2, cliffC, pauli1, pauli1Q, invSqrt2C_conj, h11]
     ring_nf; first | done | (simp [invSqrt2C_sq]; first | done | ring))

private lemma cliffC_conj_pauli1_11 : cliffC * pauli1 1 1 * cliffCᴴ = (-Complex.I) • pauli1 0 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext a b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      sum_zmod2, cliffC, pauli1, pauli1Q, invSqrt2C_conj, h11]
     ring_nf; first | done | (simp [invSqrt2C_sq]; first | done | ring))

private lemma pureState_vecOfMat_smul_unit (c : ℂ) (hc : c * star c = 1)
    (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    pureState (vecOfMat (c • M)) = pureState (vecOfMat M) := by
  ext p q
  simp only [pureState, vecOfMat, Matrix.smul_apply, smul_eq_mul, star_mul]
  rw [show c * M p.1 p.2 * (star (M q.1 q.2) * star c) =
      (c * star c) * (M p.1 p.2 * star (M q.1 q.2)) by ring, hc, one_mul]

private lemma cliffC_conj_bellProj1_of_pauli (u v u' v' : ZMod 2) (c : ℂ) (hc : c * star c = 1)
    (h : cliffC * pauli1 u v * cliffCᴴ = c • pauli1 u' v') :
    kronOp cliffC (cliffC.map star) * bellProj1 u v * (kronOp cliffC (cliffC.map star))ᴴ =
      bellProj1 u' v' := by
  rw [bellProj1_eq_smul_pureState, bellProj1_eq_smul_pureState, Matrix.mul_smul, Matrix.smul_mul,
    kronOp_pureState_conj]
  have hT : (cliffC.map star)ᵀ = cliffCᴴ := rfl
  rw [hT, h, pureState_vecOfMat_smul_unit c hc]

private lemma cliffPow_twirl_bellProj1 (u v : ZMod 2) :
    ((1 / 3 : ℚ) : ℂ) • ∑ m : Fin 3,
      kronOp (cliffPow m) ((cliffPow m).map star) * bellProj1 u v *
      (kronOp (cliffPow m) ((cliffPow m).map star))ᴴ =
    isoBasisE (decide (u ≠ 0 ∨ v ≠ 0)) := by
  have h0 : kronOp (cliffPow 0) ((cliffPow 0).map star) * bellProj1 u v *
      (kronOp (cliffPow 0) ((cliffPow 0).map star))ᴴ = bellProj1 u v := by
    have hm : (1 : Matrix (ZMod 2) (ZMod 2) ℂ).map star = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    change kronOp (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ((1 : Matrix (ZMod 2) (ZMod 2) ℂ).map star) *
        bellProj1 u v *
        (kronOp (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ((1 : Matrix (ZMod 2) (ZMod 2) ℂ).map star))ᴴ =
        bellProj1 u v
    rw [hm, kronOp_one]
    simp
  have h1 : cliffPow 1 = cliffC := rfl
  have h2 : kronOp (cliffPow 2) ((cliffPow 2).map star) * bellProj1 u v *
      (kronOp (cliffPow 2) ((cliffPow 2).map star))ᴴ =
      kronOp cliffC (cliffC.map star) *
        (kronOp cliffC (cliffC.map star) * bellProj1 u v * (kronOp cliffC (cliffC.map star))ᴴ) *
        (kronOp cliffC (cliffC.map star))ᴴ := by
    have hm : (cliffC * cliffC).map star = cliffC.map star * cliffC.map star := by
      ext i j
      simp [Matrix.mul_apply, Matrix.map_apply]
    have hk : kronOp (cliffC * cliffC) ((cliffC * cliffC).map star) =
        kronOp cliffC (cliffC.map star) * kronOp cliffC (cliffC.map star) := by
      rw [hm, kronOp_mul]
    change kronOp (cliffC * cliffC) ((cliffC * cliffC).map star) * bellProj1 u v *
        (kronOp (cliffC * cliffC) ((cliffC * cliffC).map star))ᴴ = _
    rw [hk, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [Fin.sum_univ_three, h0, h1, h2]
  have hc00 : kronOp cliffC (cliffC.map star) * bellProj1 0 0 * (kronOp cliffC (cliffC.map star))ᴴ =
      bellProj1 0 0 :=
    cliffC_conj_bellProj1_of_pauli 0 0 0 0 1 (by simp) (by simpa using cliffC_conj_pauli1_00)
  have hc01 : kronOp cliffC (cliffC.map star) * bellProj1 0 1 * (kronOp cliffC (cliffC.map star))ᴴ =
      bellProj1 1 0 :=
    cliffC_conj_bellProj1_of_pauli 0 1 1 0 1 (by simp) (by simpa using cliffC_conj_pauli1_01)
  have hc10 : kronOp cliffC (cliffC.map star) * bellProj1 1 0 * (kronOp cliffC (cliffC.map star))ᴴ =
      bellProj1 1 1 :=
    cliffC_conj_bellProj1_of_pauli 1 0 1 1 Complex.I (by simp) cliffC_conj_pauli1_10
  have hc11 : kronOp cliffC (cliffC.map star) * bellProj1 1 1 * (kronOp cliffC (cliffC.map star))ᴴ =
      bellProj1 0 1 :=
    cliffC_conj_bellProj1_of_pauli 1 1 0 1 (-Complex.I) (by simp) cliffC_conj_pauli1_11
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> rcases zmod2_eq_zero_or_one v with rfl | rfl
  · rw [hc00, hc00]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, isoBasisE, ne_eq,
      not_true_eq_false, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
    push_cast; ring
  · rw [hc01, hc10]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, isoBasisE, ne_eq,
      one_ne_zero, not_false_eq_true, or_true, decide_true, ↓reduceIte]
    push_cast; ring
  · rw [hc10, hc11]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, isoBasisE, ne_eq,
      one_ne_zero, not_false_eq_true, true_or, decide_true, ↓reduceIte]
    push_cast; ring
  · rw [hc11, hc01]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, isoBasisE, ne_eq,
      one_ne_zero, not_false_eq_true, true_or, decide_true, ↓reduceIte]
    push_cast; ring

private lemma sum_comm_2x2 {α β γ δ M : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
    ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d)
      = ∑ ab : α × β, ∑ cd : γ × δ, f ab.1 ab.2 cd.1 cd.2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          (Fintype.sum_prod_type (fun cd : γ × δ => f a b cd.1 cd.2)).symm
    _ = ∑ cd : γ × δ, ∑ ab : α × β, f ab.1 ab.2 cd.1 cd.2 := Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Fintype.sum_prod_type (fun ab : α × β => f ab.1 ab.2 c d)

set_option maxHeartbeats 400000 in
private lemma singleQubitTwirl_step1_aux
    (K : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (p q a b : ZMod 2 × ZMod 2) :
    (1 / 4 : ℂ) * ∑ x : ZMod 2, ∑ z : ZMod 2,
      ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
        K p r * ((pauli1 x z r.1 a.1 * star (pauli1 x z r.2 a.2)) *
          star (pauli1 x z s.1 b.1 * star (pauli1 x z s.2 b.2))) * Kᴴ s q =
    ∑ u : ZMod 2, ∑ v : ZMod 2,
      (K * bellProj1 u v * Kᴴ) p q * bellProj1 u v a b := by
  have hcomm :
      (1 / 4 : ℂ) * ∑ x : ZMod 2, ∑ z : ZMod 2,
        ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
          K p r * ((pauli1 x z r.1 a.1 * star (pauli1 x z r.2 a.2)) *
            star (pauli1 x z s.1 b.1 * star (pauli1 x z s.2 b.2))) * Kᴴ s q =
      ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
        K p r * ((1 / 4 : ℂ) * ∑ x : ZMod 2, ∑ z : ZMod 2,
          (pauli1 x z r.1 a.1 * star (pauli1 x z r.2 a.2)) *
          star (pauli1 x z s.1 b.1 * star (pauli1 x z s.2 b.2))) * Kᴴ s q := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm_2x2 (fun x z r s => (1 / 4 : ℂ) * (K p r *
      ((pauli1 x z r.1 a.1 * star (pauli1 x z r.2 a.2)) *
        star (pauli1 x z s.1 b.1 * star (pauli1 x z s.2 b.2))) * Kᴴ s q))]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hcomm]
  simp_rw [pauli_twirl_entry]
  have hrhs : ∀ u v : ZMod 2,
      (K * bellProj1 u v * Kᴴ) p q * bellProj1 u v a b =
      ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
        K p r * (bellProj1 u v r s * bellProj1 u v a b) * Kᴴ s q := by
    intro u v
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hrhs]
  have hdist : ∀ r s : ZMod 2 × ZMod 2,
      K p r * (∑ u : ZMod 2, ∑ v : ZMod 2, bellProj1 u v r s * bellProj1 u v a b) * Kᴴ s q =
      ∑ u : ZMod 2, ∑ v : ZMod 2, K p r * (bellProj1 u v r s * bellProj1 u v a b) * Kᴴ s q := by
    intro r s
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hdist]
  exact sum_comm_2x2 (fun r s u v => K p r * (bellProj1 u v r s * bellProj1 u v a b) * Kᴴ s q)

set_option maxHeartbeats 600000 in
private lemma singleQubitTwirl_entry (p q a b : ZMod 2 × ZMod 2) :
    ((1 / 12 : ℚ) : ℂ) * ∑ g : Fin 3 × ZMod 2 × ZMod 2,
      (unitary12 g p.1 a.1 * star (unitary12 g p.2 a.2)) *
      star (unitary12 g q.1 b.1 * star (unitary12 g q.2 b.2)) =
    ∑ u : ZMod 2, ∑ v : ZMod 2,
      isoBasisE (decide (u ≠ 0 ∨ v ≠ 0)) p q * bellProj1 u v a b := by
  let K : Fin 3 → Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
    fun m => kronOp (cliffPow m) ((cliffPow m).map star)
  have hpair : ∀ (m : Fin 3) (x z : ZMod 2) (c d : ZMod 2 × ZMod 2),
      unitary12 (m, x, z) c.1 d.1 * star (unitary12 (m, x, z) c.2 d.2) =
      ∑ r : ZMod 2 × ZMod 2,
        K m c r * (pauli1 x z r.1 d.1 * star (pauli1 x z r.2 d.2)) := by
    intro m x z c d
    simp only [unitary12, Matrix.mul_apply, star_sum, star_mul, Fintype.sum_prod_type,
      K, kronOp, Matrix.map_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring
  have hfactor : ∀ (m : Fin 3) (x z : ZMod 2),
      (unitary12 (m, x, z) p.1 a.1 * star (unitary12 (m, x, z) p.2 a.2)) *
      star (unitary12 (m, x, z) q.1 b.1 * star (unitary12 (m, x, z) q.2 b.2)) =
      ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
        K m p r *
        ((pauli1 x z r.1 a.1 * star (pauli1 x z r.2 a.2)) *
          star (pauli1 x z s.1 b.1 * star (pauli1 x z s.2 b.2))) *
        (K m)ᴴ s q := by
    intro m x z
    rw [hpair m x z p a, hpair m x z q b, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.conjTranspose_apply, star_mul]
    ring
  have h12 : ((1 / 12 : ℚ) : ℂ) = ((1 / 3 : ℚ) : ℂ) * (1 / 4 : ℂ) := by norm_num
  rw [Fintype.sum_prod_type, h12, mul_assoc, Finset.mul_sum]
  have hinner : ∀ m : Fin 3,
      (1 / 4 : ℂ) * ∑ xz : ZMod 2 × ZMod 2,
        (unitary12 (m, xz) p.1 a.1 * star (unitary12 (m, xz) p.2 a.2)) *
        star (unitary12 (m, xz) q.1 b.1 * star (unitary12 (m, xz) q.2 b.2)) =
      ∑ u : ZMod 2, ∑ v : ZMod 2,
        (K m * bellProj1 u v * (K m)ᴴ) p q * bellProj1 u v a b := by
    intro m
    rw [Fintype.sum_prod_type]
    simp_rw [hfactor m]
    exact singleQubitTwirl_step1_aux (K m) p q a b
  simp_rw [hinner]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
  congr 1
  have h := congr_fun (congr_fun (cliffPow_twirl_bellProj1 u v) p) q
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
  exact h

private lemma bellProj1Q_00 (p q : ZMod 2 × ZMod 2) :
    bellProj1Q 0 0 p q = if p.1 = p.2 ∧ q.1 = q.2 then (1 / 2 : ℚ) else 0 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  rcases zmod2_eq_zero_or_one p1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one p2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q2 with rfl | rfl <;>
    norm_num [bellProj1Q, pauli1Q]

private lemma isoStateZ_two_eq (F : ℝ) (p q : ZMod 2 × ZMod 2) :
    isoStateZ 2 F p q =
      (F : ℂ) * isoBasisE false p q + ((1 - F : ℝ) : ℂ) * isoBasisE true p q := by
  have hsum := congr_arg (Rat.cast (K := ℂ)) (bellProj1Q_sum_one p q)
  have h10 : bellProj1 1 0 p q + bellProj1 0 1 p q + bellProj1 1 1 p q =
      (if p = q then (1 : ℂ) else 0) - bellProj1 0 0 p q := by
    have hsum' : bellProj1 0 0 p q + bellProj1 1 0 p q + bellProj1 0 1 p q + bellProj1 1 1 p q =
        if p = q then (1 : ℂ) else 0 := by
      by_cases hpq : p = q
      · simp only [hpq, ↓reduceIte] at hsum ⊢
        simpa [bellProj1] using hsum
      · simp only [hpq, ↓reduceIte] at hsum ⊢
        simpa [bellProj1] using hsum
    linear_combination hsum'
  have h00 : bellProj1 0 0 p q = (1 / 2 : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) := by
    have hQ := congr_arg (Rat.cast (K := ℂ)) (bellProj1Q_00 p q)
    by_cases h : p.1 = p.2 ∧ q.1 = q.2
    · simp only [h] at hQ ⊢
      simpa [bellProj1] using hQ
    · simp only [h] at hQ ⊢
      simpa [bellProj1] using hQ
  simp only [isoStateZ, isoBasisE, h10, h00, Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

/-- Product Bell-support basis operator `⨂_{i ∈ T} E_1 ⊗ ⨂_{i ∉ T} E_0`. -/
def bellSupportOp {n : ℕ} (T : Finset (Fin n)) :
    Matrix (G2 n × G2 n) (G2 n × G2 n) ℂ :=
  fun p q => ∏ i : Fin n, isoBasisE (decide (i ∈ T)) (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- Support of a multi-qubit Pauli index `(x, z) ∈ G2 n × G2 n`. -/
def pauliSupp {n : ℕ} (x z : G2 n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0

/-- Real Pauli sign `(-1)^{a · z}` for `a, z ∈ G2 n`. -/
def pauliSign {n : ℕ} (a z : G2 n) : ℝ :=
  ∏ i : Fin n, if z i = 0 ∨ a i = 0 then (1 : ℝ) else -1

/-- Real Pauli-diagonal weight `p_T(P)` of a real matrix `P : Matrix (G2 n) (G2 n) ℝ`. -/
noncomputable def gramSupportWeight {n : ℕ} (P : Matrix (G2 n) (G2 n) ℝ) (T : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : G2 n, ∑ z : G2 n,
      if pauliSupp x z = T then
        (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2
      else 0

/-- Normalized Walsh moment `R_U(P)` of a real matrix `P : Matrix (G2 n) (G2 n) ℝ`. -/
noncomputable def gramWalshMoment {n : ℕ} (P : Matrix (G2 n) (G2 n) ℝ) (U : Finset (Fin n)) : ℝ :=
  (∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ *
    (((2 : ℝ) ^ n)⁻¹ *
      ∑ x : G2 n, ∑ z : G2 n,
        ((-1 : ℝ) ^ (U ∩ pauliSupp x z).card) *
        (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2)

/-- Permuted Gram factor `X_σ (a, j) = X (a ∘ σ, j)`. -/
def permFactor {n k : ℕ} (σ : Equiv.Perm (Fin n)) (X : Matrix (G2 n) (Fin k) ℝ) :
    Matrix (G2 n) (Fin k) ℝ :=
  fun a j => X (fun i => a (σ i)) j

/-- Site permutation shifts Walsh moments by `σ⁻¹` on subsets:
`R_U((permFactor σ X) (permFactor σ X)ᵀ) = R_{U.map σ.symm.toEmbedding}(X Xᵀ)`. -/
theorem gramFactor_perm_walshMoment {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (G2 n) (Fin k) ℝ) (U : Finset (Fin n)) :
    gramWalshMoment (permFactor σ X * (permFactor σ X)ᵀ) U =
      gramWalshMoment (X * Xᵀ) (U.map σ.symm.toEmbedding) := by
  let eG : G2 n ≃ G2 n :=
    { toFun := fun a i => a (σ i)
      invFun := fun a i => a (σ.symm i)
      left_inv := fun a => by ext i; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun a => by ext i; dsimp only; rw [Equiv.symm_apply_apply] }
  have hP : ∀ a b : G2 n,
      (permFactor σ X * (permFactor σ X)ᵀ) a b = (X * Xᵀ) (eG a) (eG b) := fun a b => by
    simp [Matrix.mul_apply, permFactor, eG]
  have hnorm :
      (∑ a : G2 n, ∑ b : G2 n, (permFactor σ X * (permFactor σ X)ᵀ) a b ^ 2) =
      (∑ a : G2 n, ∑ b : G2 n, (X * Xᵀ) a b ^ 2) := by
    simp_rw [hP]
    rw [Fintype.sum_equiv eG _ (fun a => ∑ b : G2 n, (X * Xᵀ) a (eG b) ^ 2) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun a _ =>
      Fintype.sum_equiv eG _ (fun b => (X * Xᵀ) a b ^ 2) (fun _ => rfl)
  have hsign : ∀ a z : G2 n, pauliSign a z = pauliSign (eG a) (eG z) := fun a z => by
    unfold pauliSign
    exact (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
  have hsupp_card : ∀ x z : G2 n,
      (U ∩ pauliSupp x z).card =
      (U.map σ.symm.toEmbedding ∩ pauliSupp (eG x) (eG z)).card := fun x z => by
    have hmap : (U ∩ pauliSupp x z).map σ.symm.toEmbedding =
        U.map σ.symm.toEmbedding ∩ pauliSupp (eG x) (eG z) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_inter, pauliSupp, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.coe_toEmbedding, eG, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨j, ⟨hjU, hjS⟩, rfl⟩
        refine ⟨⟨j, hjU, rfl⟩, ?_⟩
        rw [Equiv.apply_symm_apply]; exact hjS
      · rintro ⟨⟨j, hjU, rfl⟩, hiS⟩
        refine ⟨j, ⟨hjU, ?_⟩, rfl⟩
        rw [Equiv.apply_symm_apply] at hiS; exact hiS
    rw [← hmap, Finset.card_map]
  unfold gramWalshMoment
  rw [hnorm]
  congr 2
  rw [Fintype.sum_equiv eG _ (fun x => ∑ z : G2 n,
      ((-1 : ℝ) ^ (U.map σ.symm.toEmbedding ∩ pauliSupp x (eG z)).card) *
      (∑ a : G2 n, pauliSign (eG a) (eG z) * (X * Xᵀ) (eG a + x) (eG a)) ^ 2) (fun x => by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hsupp_card x z]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsign a z, hP (a + x) a]
    rfl)]
  refine Finset.sum_congr rfl fun x _ =>
    Fintype.sum_equiv eG _ (fun z =>
      ((-1 : ℝ) ^ (U.map σ.symm.toEmbedding ∩ pauliSupp x z).card) *
      (∑ a : G2 n, pauliSign a z * (X * Xᵀ) (a + x) a) ^ 2) (fun z => by
      congr 2
      exact Fintype.sum_equiv eG _ (fun a => pauliSign a (eG z) * (X * Xᵀ) (a + x) a)
        (fun _ => rfl))

private lemma walsh_inversion {n : ℕ} (p q : Finset (Fin n) → ℝ)
    (h : ∀ U : Finset (Fin n),
      ∑ T : Finset (Fin n), (-1 : ℝ) ^ (U ∩ T).card * p T =
      ∑ T : Finset (Fin n), (-1 : ℝ) ^ (U ∩ T).card * q T) :
    p = q := by
  ext S
  have hsum : ∑ U : Finset (Fin n), (-1 : ℝ) ^ (U ∩ S).card *
      (∑ T : Finset (Fin n), (-1 : ℝ) ^ (U ∩ T).card * p T) =
      ∑ U : Finset (Fin n), (-1 : ℝ) ^ (U ∩ S).card *
      (∑ T : Finset (Fin n), (-1 : ℝ) ^ (U ∩ T).card * q T) :=
    Finset.sum_congr rfl fun U _ => by rw [h U]
  have horth : ∀ f : Finset (Fin n) → ℝ,
      ∑ U : Finset (Fin n), (-1 : ℝ) ^ (U ∩ S).card *
        (∑ T : Finset (Fin n), (-1 : ℝ) ^ (U ∩ T).card * f T) =
      (2 : ℝ) ^ n * f S := by
    intro f
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ T : Finset (Fin n),
        ∑ U : Finset (Fin n), (-1 : ℝ) ^ (U ∩ S).card * ((-1 : ℝ) ^ (U ∩ T).card * f T) =
        (if T = S then (2 : ℝ) ^ n else 0) * f T := by
      intro T
      have hfactor : ∀ U : Finset (Fin n),
          (-1 : ℝ) ^ (U ∩ S).card * ((-1 : ℝ) ^ (U ∩ T).card * f T) =
          (∏ i ∈ U, (if (i ∈ S) ↔ (i ∈ T) then (1 : ℝ) else -1)) * f T := by
        intro U
        rw [← mul_assoc]
        congr 1
        rw [← pow_add]
        have h1 : (-1 : ℝ) ^ (U ∩ S).card = ∏ i ∈ U, (if i ∈ S then (-1 : ℝ) else 1) := by
          have hcap : U.filter (· ∈ S) = U ∩ S := by ext i; simp
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcap]
        have h2 : (-1 : ℝ) ^ (U ∩ T).card = ∏ i ∈ U, (if i ∈ T then (-1 : ℝ) else 1) := by
          have hcap : U.filter (· ∈ T) = U ∩ T := by ext i; simp
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcap]
        rw [pow_add, h1, h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by
          by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
      simp_rw [hfactor, ← Finset.sum_mul]
      congr 1
      have hpow : ∑ U : Finset (Fin n),
          ∏ i ∈ U, (if (i ∈ S) ↔ (i ∈ T) then (1 : ℝ) else -1) =
          ∏ i : Fin n, (1 + if (i ∈ S) ↔ (i ∈ T) then (1 : ℝ) else -1) := by
        have := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => if (i ∈ S) ↔ (i ∈ T) then (1 : ℝ) else -1)
        simpa [Finset.powerset_univ] using this.symm
      rw [hpow]
      by_cases hTS : T = S
      · subst hTS
        simp; norm_num
      · simp only [hTS, ↓reduceIte]
        have hex : ∃ i : Fin n, ¬((i ∈ S) ↔ (i ∈ T)) := by
          by_contra hall; push Not at hall
          exact hTS (Finset.ext fun i => (hall i).symm)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hinner]
    simp
  rw [horth p, horth q] at hsum
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_left_cancel₀ h2n hsum

private lemma prodIsoState_eq_bellSupportOp {n : ℕ} (F : Fin n → ℝ) :
    prodIsoState (fun _ : Fin n => 2) F =
      ∑ T : Finset (Fin n),
        (((∏ i ∈ T, (1 - F i)) * (∏ i ∈ Tᶜ, F i) : ℝ) : ℂ) • bellSupportOp T := by
  ext p q
  simp only [prodIsoState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bellSupportOp]
  have hsite : ∀ i : Fin n,
      isoStateZ 2 (F i) (p.1 i, p.2 i) (q.1 i, q.2 i) =
      (((1 - F i : ℝ) : ℂ) * isoBasisE true (p.1 i, p.2 i) (q.1 i, q.2 i)) +
      ((F i : ℂ) * isoBasisE false (p.1 i, p.2 i) (q.1 i, q.2 i)) :=
    fun i => by rw [isoStateZ_two_eq (F i) _ _, add_comm]
  simp_rw [hsite]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hcompl : Finset.univ \ T = Tᶜ := rfl
  rw [hcompl]
  have hE : ∏ i : Fin n, isoBasisE (decide (i ∈ T)) (p.1 i, p.2 i) (q.1 i, q.2 i) =
      (∏ i ∈ T, isoBasisE true (p.1 i, p.2 i) (q.1 i, q.2 i)) *
      (∏ i ∈ Tᶜ, isoBasisE false (p.1 i, p.2 i) (q.1 i, q.2 i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i => i ∈ T)]
    congr 1
    · refine Finset.prod_congr (by ext i; simp) fun i hi => by
        have h : i ∈ T := by simpa using hi
        simp [h]
    · refine Finset.prod_congr (by ext i; simp) fun i hi => by
        have h : i ∉ T := by simpa using hi
        simp [h]
  rw [hE, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  simp only [Finset.prod_mul_distrib]
  ring

private lemma prodIsoState_walsh_moment {n : ℕ} (F : Fin n → ℝ) (U : Finset (Fin n)) :
    ∑ T : Finset (Fin n),
      (-1 : ℝ) ^ (U ∩ T).card * ((∏ i ∈ T, (1 - F i)) * (∏ i ∈ Tᶜ, F i)) =
    ∏ i ∈ U, (2 * F i - 1) := by
  have hterm : ∀ T : Finset (Fin n),
      (-1 : ℝ) ^ (U ∩ T).card * ((∏ i ∈ T, (1 - F i)) * (∏ i ∈ Tᶜ, F i)) =
      (∏ i ∈ T, (if i ∈ U then -(1 - F i) else (1 - F i))) * (∏ i ∈ Tᶜ, F i) := by
    intro T
    have h1 : (-1 : ℝ) ^ (U ∩ T).card = ∏ i ∈ T, (if i ∈ U then (-1 : ℝ) else 1) := by
      have hcap : T.filter (· ∈ U) = U ∩ T := by ext i; simp [and_comm]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcap]
    rw [← mul_assoc, h1, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  simp_rw [hterm]
  have hadd := Finset.prod_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => if i ∈ U then -(1 - F i) else (1 - F i)) (g := F)
  have hcompl : ∀ T : Finset (Fin n), Finset.univ \ T = Tᶜ := fun _ => rfl
  simp_rw [hcompl, Finset.powerset_univ] at hadd
  rw [← hadd]
  have hval : ∀ i : Fin n,
      (if i ∈ U then -(1 - F i) else (1 - F i)) + F i =
      if i ∈ U then (2 * F i - 1) else 1 := fun i => by split_ifs <;> ring
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (· ∈ U) = U := by ext i; simp
  rw [hfilt]

private lemma gramSupportWeight_walsh {n : ℕ} (P : Matrix (G2 n) (G2 n) ℝ)
    (hD : ∑ a : G2 n, ∑ b : G2 n, P a b ^ 2 ≠ 0) (U : Finset (Fin n)) :
    ∑ T : Finset (Fin n),
      (-1 : ℝ) ^ (U ∩ T).card *
        ((∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ * gramSupportWeight P T) =
    gramWalshMoment P U := by
  unfold gramSupportWeight gramWalshMoment
  have hswap :
      ∑ T : Finset (Fin n),
        ((-1 : ℝ) ^ (U ∩ T).card * (∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        ∑ x : G2 n, ∑ z : G2 n,
          (if pauliSupp x z = T then (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2 else 0) =
      (∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ x : G2 n, ∑ z : G2 n,
          (-1 : ℝ) ^ (U ∩ pauliSupp x z).card *
          (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hite : ∀ T : Finset (Fin n),
        ((-1 : ℝ) ^ (U ∩ T).card * (∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        (if pauliSupp x z = T then (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2 else 0) =
        if pauliSupp x z = T then
          (∑ a : G2 n, ∑ b : G2 n, P a b ^ 2)⁻¹ *
            (((2 : ℝ) ^ n)⁻¹ *
              ((-1 : ℝ) ^ (U ∩ pauliSupp x z).card *
                (∑ a : G2 n, pauliSign a z * P (a + x) a) ^ 2))
        else 0 := fun T => by
          by_cases h : pauliSupp x z = T
          · simp only [h, ↓reduceIte]; ring
          · simp only [h, ↓reduceIte, mul_zero]
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have _ := hD
  rw [← hswap]
  refine Finset.sum_congr rfl fun T _ => by ring

private lemma isSchmidtNumberLe_smul {nA nB : Type*} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (nA × nB) (nA × nB) ℂ} (hρ : IsSchmidtNumberLe k ρ) :
    IsSchmidtNumberLe k ((c : ℂ) • ρ) := by
  have h := isSchmidtNumberLe_convex hc (le_refl 0) hρ hρ
  simpa using h

private lemma isSchmidtNumberLe_finset_sum {ι nA nB : Type*} {k : ℕ}
    (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix (nA × nB) (nA × nB) ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hρ : ∀ j ∈ s, IsSchmidtNumberLe k (ρ j)) :
    IsSchmidtNumberLe k (∑ j ∈ s, ((w j : ℝ) : ℂ) • ρ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : IsSchmidtNumberLe k (((w a : ℝ) : ℂ) • ρ a) :=
      isSchmidtNumberLe_smul (hw a (Finset.mem_insert_self a t))
        (hρ a (Finset.mem_insert_self a t))
    have h2 : IsSchmidtNumberLe k (∑ j ∈ t, ((w j : ℝ) : ℂ) • ρ j) :=
      ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
        (fun j hj => hρ j (Finset.mem_insert_of_mem hj))
    have hsum := isSchmidtNumberLe_convex zero_le_one zero_le_one h1 h2
    simpa using hsum

set_option maxHeartbeats 800000 in
private lemma productTwirl_pureState_gram {n k : ℕ} (X : Matrix (G2 n) (Fin k) ℝ) :
    IsSchmidtNumberLe k
      (∑ T : Finset (Fin n), ((gramSupportWeight (X * Xᵀ) T : ℝ) : ℂ) • bellSupportOp T) := by
  let P : Matrix (G2 n) (G2 n) ℝ := X * Xᵀ
  let PC : Matrix (G2 n) (G2 n) ℂ := fun a b => (P a b : ℂ)
  have hrank : HasSchmidtRankLe k PC := by
    let XA : Matrix (G2 n) (Fin k) ℂ := fun a j => (X a j : ℂ)
    let XB : Matrix (Fin k) (G2 n) ℂ := fun j b => (X b j : ℂ)
    refine ⟨XA, XB, ?_⟩
    ext a b
    rw [Matrix.mul_apply]
    simp [PC, P, XA, XB, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hpure : IsSchmidtNumberLe k (pureState (vecOfMat PC)) :=
    isSchmidtNumberLe_pure hrank
  let G := Fin n → (Fin 3 × ZMod 2 × ZMod 2)
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let c : ℂ := ((Real.sqrt (((12 : ℝ) ^ n)⁻¹) : ℝ) : ℂ)
  let U : G → Matrix (G2 n) (G2 n) ℂ := fun g a b =>
    ∏ i : Fin n, unitary12 (g i) (a i) (b i)
  let A : Fin (Fintype.card G) → Matrix (G2 n) (G2 n) ℂ := fun idx => c • U (eG idx)
  let B : Fin (Fintype.card G) → Matrix (G2 n) (G2 n) ℂ := fun idx => (U (eG idx)).map star
  have hsch := isSchmidtNumberLe_sep_kraus A B hpure
  suffices heq :
      krausMap (fun idx => kronOp (A idx) (B idx)) (pureState (vecOfMat PC)) =
      ∑ T : Finset (Fin n), ((gramSupportWeight P T : ℝ) : ℂ) • bellSupportOp T by
    rwa [← heq]
  have hc_sq : c * star c = (((12 : ℝ) ^ n)⁻¹ : ℂ) := by
    unfold c
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr (pow_nonneg (by norm_num) n))]
    push_cast; rfl
  ext p q
  unfold krausMap
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kronOp,
    pureState, vecOfMat, Matrix.smul_apply, smul_eq_mul, A, B, Matrix.map_apply]
  rw [Fintype.sum_equiv eG _ (fun g : G =>
    ∑ y : G2 n × G2 n,
      (∑ x : G2 n × G2 n,
        c * U g p.1 x.1 * star (U g p.2 x.2) * (PC x.1 x.2 * star (PC y.1 y.2))) *
      star (c * U g q.1 y.1 * star (U g q.2 y.2))) (fun _ => rfl)]
  have hrearr :
      ∑ g : G, ∑ y : G2 n × G2 n,
        (∑ x : G2 n × G2 n,
          c * U g p.1 x.1 * star (U g p.2 x.2) * (PC x.1 x.2 * star (PC y.1 y.2))) *
        star (c * U g q.1 y.1 * star (U g q.2 y.2)) =
      ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
        (PC x.1 x.2 * star (PC y.1 y.2)) *
        (∏ i : Fin n,
          (((1 / 12 : ℚ) : ℂ) * ∑ gi : Fin 3 × ZMod 2 × ZMod 2,
            (unitary12 gi (p.1 i) (x.1 i) * star (unitary12 gi (p.2 i) (x.2 i))) *
            star (unitary12 gi (q.1 i) (y.1 i) * star (unitary12 gi (q.2 i) (y.2 i))))) := by
    have hprod_g : ∀ x y : G2 n × G2 n,
        (((12 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ g : G, (U g p.1 x.1 * star (U g p.2 x.2)) * star (U g q.1 y.1 * star (U g q.2 y.2)) =
        ∏ i : Fin n,
          (((1 / 12 : ℚ) : ℂ) * ∑ gi : Fin 3 × ZMod 2 × ZMod 2,
            (unitary12 gi (p.1 i) (x.1 i) * star (unitary12 gi (p.2 i) (x.2 i))) *
            star (unitary12 gi (q.1 i) (y.1 i) * star (unitary12 gi (q.2 i) (y.2 i)))) := by
      intro x y
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h12 : (((12 : ℝ) ^ n)⁻¹ : ℂ) = ((1 / 12 : ℚ) : ℂ) ^ n := by
        push_cast; rw [one_div, inv_pow]
      rw [h12]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [U, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [← hprod_g]
    have hinner : ∀ g : G,
        ∑ y : G2 n × G2 n,
          (∑ x : G2 n × G2 n,
            c * U g p.1 x.1 * star (U g p.2 x.2) * (PC x.1 x.2 * star (PC y.1 y.2))) *
          star (c * U g q.1 y.1 * star (U g q.2 y.2)) =
        ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
          (PC x.1 x.2 * star (PC y.1 y.2)) *
          ((((12 : ℝ) ^ n)⁻¹ : ℂ) *
            ((U g p.1 x.1 * star (U g p.2 x.2)) * star (U g q.1 y.1 * star (U g q.2 y.2)))) := by
      intro g
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [show c * U g p.1 x.1 * star (U g p.2 x.2) * (PC x.1 x.2 * star (PC y.1 y.2)) *
            star (c * U g q.1 y.1 * star (U g q.2 y.2)) =
          (PC x.1 x.2 * star (PC y.1 y.2)) * ((c * star c) *
            ((U g p.1 x.1 * star (U g p.2 x.2)) * star (U g q.1 y.1 * star (U g q.2 y.2)))) by
        simp only [star_mul]; ring]
      rw [hc_sq]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [← Finset.mul_sum]
  rw [hrearr]
  have htwirl :
      ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
        (PC x.1 x.2 * star (PC y.1 y.2)) *
        (∏ i : Fin n,
          (((1 / 12 : ℚ) : ℂ) * ∑ gi : Fin 3 × ZMod 2 × ZMod 2,
            (unitary12 gi (p.1 i) (x.1 i) * star (unitary12 gi (p.2 i) (x.2 i))) *
            star (unitary12 gi (q.1 i) (y.1 i) * star (unitary12 gi (q.2 i) (y.2 i))))) =
      ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
        (PC x.1 x.2 * star (PC y.1 y.2)) *
        (∏ i : Fin n,
          (∑ u : ZMod 2, ∑ v : ZMod 2,
            isoBasisE (decide (u ≠ 0 ∨ v ≠ 0)) (p.1 i, p.2 i) (q.1 i, q.2 i) *
            bellProj1 u v (x.1 i, x.2 i) (y.1 i, y.2 i))) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ =>
      singleQubitTwirl_entry (p.1 i, p.2 i) (q.1 i, q.2 i) (x.1 i, x.2 i) (y.1 i, y.2 i)
  rw [htwirl]
  have hprod_uv : ∀ x y : G2 n × G2 n,
      ∏ i : Fin n,
        (∑ u : ZMod 2, ∑ v : ZMod 2,
          isoBasisE (decide (u ≠ 0 ∨ v ≠ 0)) (p.1 i, p.2 i) (q.1 i, q.2 i) *
          bellProj1 u v (x.1 i, x.2 i) (y.1 i, y.2 i)) =
      ∑ u : G2 n, ∑ v : G2 n,
        bellSupportOp (pauliSupp u v) p q *
        (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) *
        (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i)) := by
    intro x y
    have hsum_pair : ∀ i : Fin n,
        (∑ u : ZMod 2, ∑ v : ZMod 2,
          isoBasisE (decide (u ≠ 0 ∨ v ≠ 0)) (p.1 i, p.2 i) (q.1 i, q.2 i) *
          bellProj1 u v (x.1 i, x.2 i) (y.1 i, y.2 i)) =
        ∑ uv : ZMod 2 × ZMod 2,
          isoBasisE (decide (uv.1 ≠ 0 ∨ uv.2 ≠ 0)) (p.1 i, p.2 i) (q.1 i, q.2 i) *
          bellProj1 uv.1 uv.2 (x.1 i, x.2 i) (y.1 i, y.2 i) :=
      fun i => (Fintype.sum_prod_type (fun uv : ZMod 2 × ZMod 2 =>
        isoBasisE (decide (uv.1 ≠ 0 ∨ uv.2 ≠ 0)) (p.1 i, p.2 i) (q.1 i, q.2 i) *
        bellProj1 uv.1 uv.2 (x.1 i, x.2 i) (y.1 i, y.2 i))).symm
    simp_rw [hsum_pair]
    rw [Fintype.prod_sum]
    let eUV : (Fin n → ZMod 2 × ZMod 2) ≃ G2 n × G2 n :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun uv i => (uv.1 i, uv.2 i)
        left_inv := fun f => by ext i <;> rfl
        right_inv := fun uv => by ext i <;> rfl }
    rw [Fintype.sum_equiv eUV _ (fun uv : G2 n × G2 n =>
      bellSupportOp (pauliSupp uv.1 uv.2) p q *
      (((2 : ℝ) ^ n)⁻¹ : ℂ) *
      (∏ i : Fin n, pauli1 (uv.1 i) (uv.2 i) (x.1 i) (x.2 i)) *
      (∏ i : Fin n, pauli1 (uv.1 i) (uv.2 i) (y.1 i) (y.2 i))) (fun f => by
      have hmem : ∀ i : Fin n,
          decide ((f i).1 ≠ 0 ∨ (f i).2 ≠ 0) = decide (i ∈ pauliSupp (eUV f).1 (eUV f).2) :=
        fun i => by simp [pauliSupp, eUV]
      simp_rw [hmem]
      unfold bellSupportOp
      have hbp : ∀ i : Fin n,
          bellProj1 (f i).1 (f i).2 (x.1 i, x.2 i) (y.1 i, y.2 i) =
          (2 : ℂ)⁻¹ * pauli1 (f i).1 (f i).2 (x.1 i) (x.2 i) *
          pauli1 (f i).1 (f i).2 (y.1 i) (y.2 i) := fun i => by
        simp [bellProj1, bellProj1Q, pauli1]
      simp_rw [hbp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have h2n : ((2 : ℂ)⁻¹) ^ n = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
        push_cast; rw [inv_pow]
      rw [h2n]
      dsimp only [eUV, Equiv.coe_fn_mk]
      ring)]
    exact Fintype.sum_prod_type _
  simp_rw [hprod_uv]
  have htrace_uv : ∀ u v : G2 n,
      ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
        (PC x.1 x.2 * star (PC y.1 y.2)) *
        (bellSupportOp (pauliSupp u v) p q * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
          (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) *
          (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i))) =
      bellSupportOp (pauliSupp u v) p q *
        (((((2 : ℝ) ^ n)⁻¹ * (∑ a : G2 n, pauliSign a v * P (a + u) a) ^ 2 : ℝ)) : ℂ) := by
    intro u v
    have hsum_single :
        ∑ x : G2 n × G2 n,
          PC x.1 x.2 * (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) =
        ((∑ a : G2 n, pauliSign a v * P (a + u) a : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a + u)]
      · have hprod : ∏ i : Fin n, pauli1 (u i) (v i) ((a + u) i) (a i) =
            ((pauliSign a v : ℝ) : ℂ) := by
          unfold pauliSign
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [pauli1, pauli1Q, Pi.add_apply, ↓reduceIte]
          split_ifs <;> simp
        rw [hprod]
        simp only [PC, Complex.ofReal_mul]
        ring
      · intro b _ hne
        have hex : ∃ i : Fin n, b i ≠ a i + u i := by
          by_contra hall; push Not at hall
          exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : pauli1 (u i₀) (v i₀) (b i₀) (a i₀) = 0 := by
          simp [pauli1, pauli1Q, hi₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPC_real : ∀ y : G2 n × G2 n, star (PC y.1 y.2) = PC y.1 y.2 := fun y => by
      simp [PC]
    simp_rw [hPC_real]
    calc ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
          (PC x.1 x.2 * PC y.1 y.2) *
          (bellSupportOp (pauliSupp u v) p q * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
            (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) *
            (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i)))
        = bellSupportOp (pauliSupp u v) p q * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
          (∑ x : G2 n × G2 n, PC x.1 x.2 * (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i))) *
          (∑ y : G2 n × G2 n, PC y.1 y.2 * (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i))) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = bellSupportOp (pauliSupp u v) p q *
            (((((2 : ℝ) ^ n)⁻¹ * (∑ a : G2 n, pauliSign a v * P (a + u) a) ^ 2 : ℝ)) : ℂ) := by
          rw [hsum_single]
          push_cast
          ring
  have hgroup :
      ∑ x : G2 n × G2 n, ∑ y : G2 n × G2 n,
        (PC x.1 x.2 * star (PC y.1 y.2)) *
        (∑ u : G2 n, ∑ v : G2 n,
          bellSupportOp (pauliSupp u v) p q * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
          (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) *
          (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i))) =
      ∑ u : G2 n, ∑ v : G2 n,
        bellSupportOp (pauliSupp u v) p q *
        (((((2 : ℝ) ^ n)⁻¹ * (∑ a : G2 n, pauliSign a v * P (a + u) a) ^ 2 : ℝ)) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm_2x2 (fun (x y : G2 n × G2 n) (u v : G2 n) =>
      (PC x.1 x.2 * star (PC y.1 y.2)) *
      (bellSupportOp (pauliSupp u v) p q * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        (∏ i : Fin n, pauli1 (u i) (v i) (x.1 i) (x.2 i)) *
        (∏ i : Fin n, pauli1 (u i) (v i) (y.1 i) (y.2 i))))]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => htrace_uv u v
  rw [hgroup]
  unfold gramSupportWeight
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hite : ∀ T : Finset (Fin n),
      Complex.ofReal ((2 : ℝ) ^ n)⁻¹ *
        Complex.ofReal (if pauliSupp u v = T then (∑ a : G2 n, pauliSign a v * P (a + u) a) ^ 2 else 0) *
        bellSupportOp T p q =
      if pauliSupp u v = T then
        bellSupportOp (pauliSupp u v) p q *
          (Complex.ofReal ((2 : ℝ) ^ n)⁻¹ * Complex.ofReal ((∑ a : G2 n, pauliSign a v * P (a + u) a) ^ 2))
      else 0 := fun T => by
    split_ifs with h
    · rw [h]; ring
    · simp
  rw [Finset.sum_congr rfl (fun T _ => hite T), Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

/-- Master Gram-factor mixture theorem: any nonnegative mixture of normalized
rank-5 real Gram factors `P_j = X_j X_jᵀ` whose weighted Walsh moments match
`∏_{i ∈ U} (2 F_i - 1)` for all `U : Finset (Fin n)` unconditionally certifies
`IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F)`. -/
theorem gramFactor_mixture_isSchmidtNumberLe_five {n m : ℕ}
    (F : Fin n → ℝ)
    (w : Fin m → ℝ) (X : Fin m → Matrix (G2 n) (Fin 5) ℝ)
    (hw : ∀ j : Fin m, 0 ≤ w j)
    (hD : ∀ j : Fin m, 0 < ∑ a : G2 n, ∑ b : G2 n, (X j * (X j)ᵀ) a b ^ 2)
    (hwalsh : ∀ U : Finset (Fin n),
      ∑ j : Fin m, w j * gramWalshMoment (X j * (X j)ᵀ) U = ∏ i ∈ U, (2 * F i - 1)) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) := by
  let pMix : Finset (Fin n) → ℝ := fun T =>
    ∑ j : Fin m,
      (w j * (∑ a : G2 n, ∑ b : G2 n, (X j * (X j)ᵀ) a b ^ 2)⁻¹) *
        gramSupportWeight (X j * (X j)ᵀ) T
  let qIso : Finset (Fin n) → ℝ := fun T =>
    (∏ i ∈ T, (1 - F i)) * (∏ i ∈ Tᶜ, F i)
  have hpq : pMix = qIso := by
    apply walsh_inversion
    intro U
    rw [prodIsoState_walsh_moment F U, ← hwalsh U]
    simp only [pMix, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← gramSupportWeight_walsh (X j * (X j)ᵀ) (ne_of_gt (hD j)) U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  have hstate :
      prodIsoState (fun _ : Fin n => 2) F =
      ∑ j : Fin m,
        (((w j * (∑ a : G2 n, ∑ b : G2 n, (X j * (X j)ᵀ) a b ^ 2)⁻¹ : ℝ) : ℂ)) •
        (∑ T : Finset (Fin n),
          ((gramSupportWeight (X j * (X j)ᵀ) T : ℝ) : ℂ) • bellSupportOp T) := by
    rw [prodIsoState_eq_bellSupportOp F]
    have hq : ∀ T, (((∏ i ∈ T, (1 - F i)) * (∏ i ∈ Tᶜ, F i) : ℝ) : ℂ) = (pMix T : ℂ) :=
      fun T => by rw [hpq]
    simp_rw [hq, pMix, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => by rw [smul_smul]
  rw [hstate]
  refine isSchmidtNumberLe_finset_sum Finset.univ
    (fun j => w j * (∑ a : G2 n, ∑ b : G2 n, (X j * (X j)ᵀ) a b ^ 2)⁻¹)
    (fun j => ∑ T : Finset (Fin n),
      ((gramSupportWeight (X j * (X j)ᵀ) T : ℝ) : ℂ) • bellSupportOp T)
    (fun j _ => mul_nonneg (hw j) (inv_nonneg.mpr (le_of_lt (hD j))))
    (fun j _ => productTwirl_pureState_gram (X j))

/-! ### Part 4: Unconditional Factor-Width `> 5` Parity Obstruction & Dephasing Monotonicity -/

/-- Parity of a binary string `x : G2 n` as an element of `ZMod 2`. -/
def bitParity {n : ℕ} (x : G2 n) : ZMod 2 := ∑ i : Fin n, x i

private lemma sum_prod_r_parity {n : ℕ} (r : ℝ) :
    (∑ z : G2 n, if bitParity z = 0 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
      ((1 + r) ^ n + (1 - r) ^ n) / 2 ∧
    (∑ z : G2 n, if bitParity z = 1 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
      ((1 + r) ^ n - (1 - r) ^ n) / 2 := by
  have hplus : ∑ z : G2 n, ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) = (1 + r) ^ n := by
    have h := Fintype.prod_sum (fun (_ : Fin n) (b : ZMod 2) => if b = 0 then (1 : ℝ) else r)
    simpa [sum_zmod2] using h.symm
  have hminus : ∑ z : G2 n,
      (if bitParity z = 0 then (1 : ℝ) else -1) *
      ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) = (1 - r) ^ n := by
    have hsign : ∀ z : G2 n,
        (if bitParity z = 0 then (1 : ℝ) else -1) = ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else -1) := by
      intro z
      have : ∀ s : Finset (Fin n),
          (if (∑ i ∈ s, z i) = 0 then (1 : ℝ) else -1) =
          ∏ i ∈ s, (if z i = 0 then (1 : ℝ) else -1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rcases zmod2_eq_zero_or_one (z a) with hza | hza <;>
            rcases zmod2_eq_zero_or_one (∑ i ∈ t, z i) with hu | hu <;>
            simp [hza, hu, h11]
      exact this Finset.univ
    simp_rw [hsign, ← Finset.prod_mul_distrib]
    have hsite : ∀ (z : G2 n) (i : Fin n),
        (if z i = 0 then (1 : ℝ) else -1) * (if z i = 0 then (1 : ℝ) else r) =
        if z i = 0 then (1 : ℝ) else -r := fun z i => by split_ifs <;> ring
    simp_rw [hsite]
    have h := Fintype.prod_sum (fun (_ : Fin n) (b : ZMod 2) => if b = 0 then (1 : ℝ) else -r)
    have h1 : (1 + -r) = 1 - r := by ring
    simpa [sum_zmod2, h1] using h.symm
  have hsplit_p :
      (∑ z : G2 n, if bitParity z = 0 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) +
      (∑ z : G2 n, if bitParity z = 1 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
      (1 + r) ^ n := by
    rw [← Finset.sum_add_distrib, ← hplus]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases zmod2_eq_zero_or_one (bitParity z) with hz | hz <;> simp [hz]
  have hsplit_m :
      (∑ z : G2 n, if bitParity z = 0 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) -
      (∑ z : G2 n, if bitParity z = 1 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
      (1 - r) ^ n := by
    rw [← Finset.sum_sub_distrib, ← hminus]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases zmod2_eq_zero_or_one (bitParity z) with hz | hz <;> simp [hz]
  constructor <;> linarith

private lemma parity_tangent_poly (E : ℝ)
    (hE_lo : (3 : ℝ) / 2 < E) (hE_hi : E < (8 : ℝ) / 5)
    (a b : ℕ) (hab : a + b ≤ 5) :
    0 ≤ 144 * ((5 * E - 7) - (a : ℝ) * (2 * E - 3)) * ((5 * E - 7) - (b : ℝ) * (2 * E - 3)) -
      (a : ℝ) * (b : ℝ) * (24 * (2 - E) * (E - 1)) := by
  have ha5 : a ≤ 5 := by omega
  have hb5 : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> (try omega) <;> norm_num <;> nlinarith

/-- Unconditional factor-width `> 5` obstruction for binary coherence kernels
via the exact AM-GM tangent line on the `(2, 3)` parity boundary. -/
theorem coherenceKernel_fw_gt_five_of_parity {n : ℕ} (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hE_lo : (3 : ℝ) / 2 < ((1 + r) ^ n + (1 - r) ^ n) / 2 - 1)
    (hE_hi : ((1 + r) ^ n + (1 - r) ^ n) / 2 - 1 < (8 : ℝ) / 5)
    (hdisc : 24 * (2 - (((1 + r) ^ n + (1 - r) ^ n) / 2 - 1)) *
      ((((1 + r) ^ n + (1 - r) ^ n) / 2 - 1) - 1) <
      (((1 + r) ^ n - (1 - r) ^ n) / 2) ^ 2) :
    ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun _ => r)) := by
  intro hfw
  rcases hfw with ⟨m, w, v, hw, hsupp, hK⟩
  let E : ℝ := ((1 + r) ^ n + (1 - r) ^ n) / 2 - 1
  let O : ℝ := ((1 + r) ^ n - (1 - r) ^ n) / 2
  have hE_lo' : (3 : ℝ) / 2 < E := hE_lo
  have hE_hi' : E < (8 : ℝ) / 5 := hE_hi
  have hdisc' : 24 * (2 - E) * (E - 1) < O ^ 2 := hdisc
  have hO_nonneg : 0 ≤ O := by
    have h1 : (1 - r) ^ n ≤ (1 + r) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    dsimp only [O]; linarith
  have hS2_pos : 0 < 24 * (2 - E) * (E - 1) := by
    have : 0 < 2 - E := by linarith
    have : 0 < E - 1 := by linarith
    nlinarith
  let S : ℝ := Real.sqrt (24 * (2 - E) * (E - 1))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hS2_pos
  have hS_sq : S ^ 2 = 24 * (2 - E) * (E - 1) := Real.sq_sqrt (le_of_lt hS2_pos)
  let μ : ℝ := 12 * (2 * E - 3) / S
  let R : ℝ := 12 * (5 * E - 7) / S
  have hμ_pos : 0 < μ := div_pos (by linarith) hS_pos
  have hR_eq : R = S + μ * (1 + E) := by
    dsimp only [R, μ]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hS_ne]
    nlinarith [hS_sq]
  -- Define per-component norms and parity sums
  let N_j : Fin m → ℝ := fun j => ∑ x : G2 n, ‖v j x‖ ^ 2
  let a_j : Fin m → ℂ := fun j => ∑ x : G2 n, if bitParity x = 0 then v j x else 0
  let b_j : Fin m → ℂ := fun j => ∑ x : G2 n, if bitParity x = 1 then v j x else 0
  -- 1. Trace identity: ∑ w_j N_j = 1
  have hTr : ∑ j : Fin m, w j * N_j j = 1 := by
    have h1 : (∑ x : G2 n, coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x x).re = 1 := by
      simp only [coherenceKernel, prodDim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ↓reduceIte, one_pow, mul_one, Complex.re_sum]
      have hcard : (Fintype.card (G2 n) : ℝ) = (2 : ℝ) ^ n := by
        rw [Fintype.card_pi]; simp [ZMod.card]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have hre : (((((2 : ℕ) ^ n : ℕ) : ℝ) : ℂ)⁻¹).re = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]; norm_cast
      rw [hre]
      field_simp [h2n]
    rw [hK] at h1
    rw [← h1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureState, smul_eq_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [N_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnorm : (v j x * star (v j x)).re = ‖v j x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
  -- 2. Same-parity quadratic form: ∑ w_j (‖a_j‖^2 + ‖b_j‖^2) = 1 + E
  have hSame : ∑ j : Fin m, w j * (‖a_j j‖ ^ 2 + ‖b_j j‖ ^ 2) = 1 + E := by
    have hK_same : (∑ x : G2 n, ∑ y : G2 n,
        if bitParity x = bitParity y then
          coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y
        else 0).re = 1 + E := by
      simp only [Complex.re_sum]
      have hinner : ∀ x : G2 n,
          (∑ y : G2 n, (if bitParity x = bitParity y then
            coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y else 0).re) =
          ((2 : ℝ) ^ n)⁻¹ * (1 + E) := by
        intro x
        let eShift : G2 n ≃ G2 n := Equiv.subLeft x
        rw [Fintype.sum_equiv eShift _ (fun z =>
          (if bitParity z = 0 then
            (((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r))
          else 0)) (fun y => by
          have hpar : (bitParity x = bitParity y) ↔ bitParity (x - y) = 0 := by
            simp only [bitParity, Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero]
          have hprod : (coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y).re =
              ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if (x - y) i = 0 then (1 : ℝ) else r) := by
            unfold coherenceKernel prodDim
            have h1 : ∏ i : Fin n, (if x i = y i then (1 : ℂ) else (r : ℂ)) =
                ((∏ i : Fin n, (if (x - y) i = 0 then (1 : ℝ) else r) : ℝ) : ℂ) := by
              rw [Complex.ofReal_prod]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp only [Pi.sub_apply, sub_eq_zero]
              split_ifs <;> simp
            rw [h1]
            have h2 : ((((∏ _i : Fin n, 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
              simp
            rw [h2, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [eShift, Equiv.subLeft_apply]
          by_cases hc : bitParity x = bitParity y
          · simp only [hc, hpar.mp hc, ↓reduceIte, hprod]
          · simp only [hc, mt hpar.mpr hc, ↓reduceIte, Complex.zero_re])]
        have hpull : ∀ z : G2 n,
            (if bitParity z = 0 then ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
            ((2 : ℝ) ^ n)⁻¹ * (if bitParity z = 0 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) :=
          fun z => by split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        have := (sum_prod_r_parity (n := n) r).1
        dsimp only [E]
        rw [this]; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (G2 n) : ℝ) = (2 : ℝ) ^ n := by
        rw [Fintype.card_pi]; simp [ZMod.card]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      rw [hcard]; field_simp [h2n]
    rw [hK] at hK_same
    rw [← hK_same]
    have hrhs : ∀ j : Fin m,
        (∑ x : G2 n, ∑ y : G2 n,
          if bitParity x = bitParity y then pureState (v j) x y else 0).re =
        ‖a_j j‖ ^ 2 + ‖b_j j‖ ^ 2 := by
      intro j
      have hsplit :
          ∑ x : G2 n, ∑ y : G2 n,
            (if bitParity x = bitParity y then pureState (v j) x y else 0) =
          a_j j * star (a_j j) + b_j j * star (b_j j) := by
        simp only [a_j, b_j, pureState, star_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases zmod2_eq_zero_or_one (bitParity x) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (bitParity y) with hy | hy <;> simp [hx, hy]
      rw [hsplit, Complex.add_re, Complex.star_def,
        Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    simp_rw [← hrhs]
    have hmove :
        (∑ x : G2 n, ∑ y : G2 n,
          if bitParity x = bitParity y then
            (∑ j : Fin m, (w j : ℂ) • pureState (v j)) x y
          else 0).re =
        ∑ j : Fin m, w j *
          (∑ x : G2 n, ∑ y : G2 n,
            if bitParity x = bitParity y then pureState (v j) x y else 0).re := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
      have hite : ∀ x y : G2 n,
          (if bitParity x = bitParity y then ∑ j : Fin m, (w j : ℂ) * pureState (v j) x y else 0).re =
          ∑ j : Fin m, w j * (if bitParity x = bitParity y then pureState (v j) x y else 0).re := by
        intro x y
        by_cases hc : bitParity x = bitParity y
        · simp only [hc, ↓reduceIte, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        · simp [hc]
      simp_rw [hite]
      trans ∑ j : Fin m, ∑ x : G2 n, ∑ y : G2 n,
          w j * (if bitParity x = bitParity y then pureState (v j) x y else 0).re
      · rw [Finset.sum_comm]
        trans ∑ x : G2 n, ∑ j : Fin m, ∑ y : G2 n,
            w j * (if bitParity x = bitParity y then pureState (v j) x y else 0).re
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        exact Finset.sum_comm
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum]
    exact hmove.symm
  -- 3. Opposite-parity quadratic form: O ≤ ∑ w_j (2 ‖a_j‖ ‖b_j‖)
  have hOpp : O ≤ ∑ j : Fin m, w j * (2 * ‖a_j j‖ * ‖b_j j‖) := by
    have hK_opp : (∑ x : G2 n, ∑ y : G2 n,
        if bitParity x ≠ bitParity y then
          coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y
        else 0).re = O := by
      simp only [Complex.re_sum]
      have hinner : ∀ x : G2 n,
          (∑ y : G2 n, (if bitParity x ≠ bitParity y then
            coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y else 0).re) =
          ((2 : ℝ) ^ n)⁻¹ * O := by
        intro x
        let eShift : G2 n ≃ G2 n := Equiv.subLeft x
        rw [Fintype.sum_equiv eShift _ (fun z =>
          (if bitParity z = 1 then
            (((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r))
          else 0)) (fun y => by
          have hpar : (bitParity x ≠ bitParity y) ↔ bitParity (x - y) = 1 := by
            have hsub : bitParity (x - y) = bitParity x - bitParity y := by
              simp [bitParity, Pi.sub_apply, Finset.sum_sub_distrib]
            rw [hsub]
            rcases zmod2_eq_zero_or_one (bitParity x) with hx | hx <;>
              rcases zmod2_eq_zero_or_one (bitParity y) with hy | hy <;> simp [hx, hy]
          have hprod : (coherenceKernel (fun _ : Fin n => 2) (fun _ => r) x y).re =
              ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if (x - y) i = 0 then (1 : ℝ) else r) := by
            unfold coherenceKernel prodDim
            have h1 : ∏ i : Fin n, (if x i = y i then (1 : ℂ) else (r : ℂ)) =
                ((∏ i : Fin n, (if (x - y) i = 0 then (1 : ℝ) else r) : ℝ) : ℂ) := by
              rw [Complex.ofReal_prod]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp only [Pi.sub_apply, sub_eq_zero]
              split_ifs <;> simp
            rw [h1]
            have h2 : ((((∏ _i : Fin n, 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
              simp
            rw [h2, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [eShift, Equiv.subLeft_apply]
          by_cases hc : bitParity x = bitParity y
          · have h1 : bitParity (x - y) ≠ 1 := mt hpar.mpr (not_not.mpr hc)
            simp [hc, h1]
          · simp [hc, hpar.mp hc, hprod])]
        have hpull : ∀ z : G2 n,
            (if bitParity z = 1 then ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) =
            ((2 : ℝ) ^ n)⁻¹ * (if bitParity z = 1 then ∏ i : Fin n, (if z i = 0 then (1 : ℝ) else r) else 0) :=
          fun z => by split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        have := (sum_prod_r_parity (n := n) r).2
        dsimp only [O]
        rw [this]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (G2 n) : ℝ) = (2 : ℝ) ^ n := by
        rw [Fintype.card_pi]; simp [ZMod.card]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      rw [hcard]; field_simp [h2n]
    rw [hK] at hK_opp
    rw [← hK_opp]
    have hrhs_le : ∀ j : Fin m,
        (∑ x : G2 n, ∑ y : G2 n,
          if bitParity x ≠ bitParity y then pureState (v j) x y else 0).re ≤
        2 * ‖a_j j‖ * ‖b_j j‖ := by
      intro j
      have hsplit :
          ∑ x : G2 n, ∑ y : G2 n,
            (if bitParity x ≠ bitParity y then pureState (v j) x y else 0) =
          a_j j * star (b_j j) + b_j j * star (a_j j) := by
        simp only [a_j, b_j, pureState, star_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases zmod2_eq_zero_or_one (bitParity x) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (bitParity y) with hy | hy <;> simp [hx, hy]
      rw [hsplit, Complex.add_re]
      have h1 : (a_j j * star (b_j j)).re ≤ ‖a_j j‖ * ‖b_j j‖ := by
        calc (a_j j * star (b_j j)).re ≤ ‖a_j j * star (b_j j)‖ := Complex.re_le_norm _
          _ = ‖a_j j‖ * ‖b_j j‖ := by rw [norm_mul, norm_star]
      have h2 : (b_j j * star (a_j j)).re ≤ ‖a_j j‖ * ‖b_j j‖ := by
        calc (b_j j * star (a_j j)).re ≤ ‖b_j j * star (a_j j)‖ := Complex.re_le_norm _
          _ = ‖b_j j‖ * ‖a_j j‖ := by rw [norm_mul, norm_star]
          _ = ‖a_j j‖ * ‖b_j j‖ := mul_comm _ _
      linarith
    have hmove :
        (∑ x : G2 n, ∑ y : G2 n,
          if bitParity x ≠ bitParity y then
            (∑ j : Fin m, (w j : ℂ) • pureState (v j)) x y
          else 0).re =
        ∑ j : Fin m, w j *
          (∑ x : G2 n, ∑ y : G2 n,
            if bitParity x ≠ bitParity y then pureState (v j) x y else 0).re := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
      have hite : ∀ x y : G2 n,
          (if bitParity x ≠ bitParity y then ∑ j : Fin m, (w j : ℂ) * pureState (v j) x y else 0).re =
          ∑ j : Fin m, w j * (if bitParity x ≠ bitParity y then pureState (v j) x y else 0).re := by
        intro x y
        by_cases hc : bitParity x = bitParity y
        · simp [hc]
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [ite_eq_left_iff.mpr (fun h => absurd hc h), Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hite]
      trans ∑ j : Fin m, ∑ x : G2 n, ∑ y : G2 n,
          w j * (if bitParity x ≠ bitParity y then pureState (v j) x y else 0).re
      · rw [Finset.sum_comm]
        trans ∑ x : G2 n, ∑ j : Fin m, ∑ y : G2 n,
            w j * (if bitParity x ≠ bitParity y then pureState (v j) x y else 0).re
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        exact Finset.sum_comm
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum]
    rw [hmove]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrhs_le j) (hw j)
  -- 4. Per-component AM-GM tangent inequality for support size ≤ 5
  have hcomp : ∀ j : Fin m,
      2 * ‖a_j j‖ * ‖b_j j‖ + μ * (‖a_j j‖ ^ 2 + ‖b_j j‖ ^ 2) ≤ R * N_j j := by
    intro j
    rcases hsupp j with ⟨s, hs_card, hs_zero⟩
    let s_e : Finset (G2 n) := s.filter fun x => bitParity x = 0
    let s_o : Finset (G2 n) := s.filter fun x => bitParity x = 1
    have hke_ko : s_e.card + s_o.card ≤ 5 := by
      have hdisj : Disjoint s_e s_o :=
        Finset.disjoint_filter.mpr fun x _ h0 h1 => by rw [h0] at h1; exact zero_ne_one h1
      have hunion : s_e ∪ s_o ⊆ s := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_card hunion) hs_card
    let E_j : ℝ := ∑ x ∈ s_e, ‖v j x‖ ^ 2
    let O_j : ℝ := ∑ x ∈ s_o, ‖v j x‖ ^ 2
    have hE_nonneg : 0 ≤ E_j := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hO_nonneg : 0 ≤ O_j := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hEO_le : E_j + O_j ≤ N_j j := by
      have hdisj : Disjoint s_e s_o :=
        Finset.disjoint_filter.mpr fun x _ h0 h1 => by rw [h0] at h1; exact zero_ne_one h1
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    have ha_cs : ‖a_j j‖ ^ 2 ≤ (s_e.card : ℝ) * E_j := by
      have ha_eq : a_j j = ∑ x ∈ s_e, v j x := by
        unfold a_j
        rw [← Finset.sum_subset (Finset.subset_univ s_e)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
        · intro x _ hx
          by_cases hp : bitParity x = 0
          · have hns : x ∉ s := fun h => hx (Finset.mem_filter.mpr ⟨h, hp⟩)
            simp [hp, hs_zero x hns]
          · simp [hp]
      rw [ha_eq]
      calc ‖∑ x ∈ s_e, v j x‖ ^ 2
          ≤ (∑ x ∈ s_e, ‖v j x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ _x ∈ s_e, (1 : ℝ) ^ 2) * (∑ x ∈ s_e, ‖v j x‖ ^ 2) := by
            have h := Finset.sum_mul_sq_le_sq_mul_sq s_e (fun _ => (1 : ℝ)) (fun x => ‖v j x‖)
            simpa using h
        _ = (s_e.card : ℝ) * E_j := by simp [E_j]
    have hb_cs : ‖b_j j‖ ^ 2 ≤ (s_o.card : ℝ) * O_j := by
      have hb_eq : b_j j = ∑ x ∈ s_o, v j x := by
        unfold b_j
        rw [← Finset.sum_subset (Finset.subset_univ s_o)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
        · intro x _ hx
          by_cases hp : bitParity x = 1
          · have hns : x ∉ s := fun h => hx (Finset.mem_filter.mpr ⟨h, hp⟩)
            simp [hp, hs_zero x hns]
          · simp [hp]
      rw [hb_eq]
      calc ‖∑ x ∈ s_o, v j x‖ ^ 2
          ≤ (∑ x ∈ s_o, ‖v j x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ _x ∈ s_o, (1 : ℝ) ^ 2) * (∑ x ∈ s_o, ‖v j x‖ ^ 2) := by
            have h := Finset.sum_mul_sq_le_sq_mul_sq s_o (fun _ => (1 : ℝ)) (fun x => ‖v j x‖)
            simpa using h
        _ = (s_o.card : ℝ) * O_j := by simp [O_j]
    let ke : ℕ := s_e.card
    let ko : ℕ := s_o.card
    have hR_ge : ∀ k : ℕ, k ≤ 5 → 0 ≤ R - μ * (k : ℝ) := fun k hk => by
      have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast hk
      have h5 : 0 < R - 5 * μ := by
        dsimp only [R, μ]
        rw [show 12 * (5 * E - 7) / S - 5 * (12 * (2 * E - 3) / S) = 12 * (8 - 5 * E) / S by ring]
        exact div_pos (by linarith) hS_pos
      nlinarith
    have hprod_ge : (ke : ℝ) * (ko : ℝ) ≤ (R - μ * (ke : ℝ)) * (R - μ * (ko : ℝ)) := by
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      have hstep_ab :
          (R - μ * (ke : ℝ)) * (R - μ * (ko : ℝ)) - (ke : ℝ) * (ko : ℝ) =
          (144 * ((5 * E - 7) - (ke : ℝ) * (2 * E - 3)) * ((5 * E - 7) - (ko : ℝ) * (2 * E - 3)) -
            (ke : ℝ) * (ko : ℝ) * (24 * (2 - E) * (E - 1))) / S ^ 2 := by
        dsimp only [R, μ]
        rw [← hS_sq]
        field_simp [hS_ne]
        ring
      rw [sub_nonneg.symm, hstep_ab]
      exact div_nonneg (parity_tangent_poly E hE_lo' hE_hi' ke ko hke_ko) (sq_nonneg S)
    have hce : 0 ≤ R - μ * (ke : ℝ) := hR_ge ke (by omega)
    have hco : 0 ≤ R - μ * (ko : ℝ) := hR_ge ko (by omega)
    have hcross : 2 * ‖a_j j‖ * ‖b_j j‖ ≤ (R - μ * (ke : ℝ)) * E_j + (R - μ * (ko : ℝ)) * O_j := by
      have hsq : (2 * ‖a_j j‖ * ‖b_j j‖) ^ 2 ≤
          ((R - μ * (ke : ℝ)) * E_j + (R - μ * (ko : ℝ)) * O_j) ^ 2 := by
        have h1 : (2 * ‖a_j j‖ * ‖b_j j‖) ^ 2 = 4 * ‖a_j j‖ ^ 2 * ‖b_j j‖ ^ 2 := by ring
        rw [h1]
        have h2 : 4 * ‖a_j j‖ ^ 2 * ‖b_j j‖ ^ 2 ≤ 4 * ((ke : ℝ) * E_j) * ((ko : ℝ) * O_j) := by
          have := mul_le_mul ha_cs hb_cs (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hE_nonneg)
          linarith
        have h3 : 4 * ((ke : ℝ) * E_j) * ((ko : ℝ) * O_j) ≤
            4 * ((R - μ * (ke : ℝ)) * E_j) * ((R - μ * (ko : ℝ)) * O_j) := by
          have hEO_nn : 0 ≤ E_j * O_j := mul_nonneg hE_nonneg hO_nonneg
          nlinarith only [hprod_ge, hEO_nn]
        have h4 : 0 ≤ ((R - μ * (ke : ℝ)) * E_j - (R - μ * (ko : ℝ)) * O_j) ^ 2 := sq_nonneg _
        nlinarith only [h2, h3, h4]
      have hlhs_nn : 0 ≤ 2 * ‖a_j j‖ * ‖b_j j‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
      have hrhs_nn : 0 ≤ (R - μ * (ke : ℝ)) * E_j + (R - μ * (ko : ℝ)) * O_j :=
        add_nonneg (mul_nonneg hce hE_nonneg) (mul_nonneg hco hO_nonneg)
      exact (sq_le_sq₀ hlhs_nn hrhs_nn).mp hsq
    have hR_pos : 0 < R := div_pos (by linarith [hE_lo']) hS_pos
    nlinarith only [hcross, ha_cs, hb_cs, hμ_pos, hEO_le, hR_pos]
  -- 5. Combine weighted sum to reach `O ≤ S`, contradicting `S^2 < O^2`
  have hsum_le : O + μ * (1 + E) ≤ R := by
    calc O + μ * (1 + E)
        ≤ (∑ j : Fin m, w j * (2 * ‖a_j j‖ * ‖b_j j‖)) +
          μ * (∑ j : Fin m, w j * (‖a_j j‖ ^ 2 + ‖b_j j‖ ^ 2)) := by
          rw [hSame]; linarith [hOpp]
      _ = ∑ j : Fin m, w j * (2 * ‖a_j j‖ * ‖b_j j‖ + μ * (‖a_j j‖ ^ 2 + ‖b_j j‖ ^ 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : Fin m, w j * (R * N_j j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcomp j) (hw j)
      _ = R * ∑ j : Fin m, w j * N_j j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = R := by rw [hTr, mul_one]
  have hO_le_S : O ≤ S := by linarith [hR_eq]
  have hO2_le_S2 : O ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hO_nonneg hO_le_S 2
  rw [hS_sq] at hO2_le_S2
  linarith

/-- Single-site dephasing monotonicity of `HasFactorWidthLe` for binary coherence kernels:
if `0 ≤ r₁ i ≤ r₂ i ≤ 1` for every site `i`, then `fw(K_{r₂}) ≤ k → fw(K_{r₁}) ≤ k`. -/
theorem coherenceKernel_dephasing_mono_fw {n k : ℕ} (r₁ r₂ : Fin n → ℝ)
    (h1 : ∀ i, 0 ≤ r₁ i) (hle : ∀ i, r₁ i ≤ r₂ i)
    (hfw : HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => 2) r₂)) :
    HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => 2) r₁) := by
  have hsingle : ∀ (r : Fin n → ℝ) (i₀ : Fin n) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => 2) r) →
      HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => 2) (Function.update r i₀ (t * r i₀))) := by
    intro r i₀ t ht0 ht1 hK
    rcases hK with ⟨m, w, v, hw, hsupp, hsum⟩
    let v0 : Fin m → G2 n → ℂ := fun j x => if x i₀ = 0 then v j x else 0
    let v1 : Fin m → G2 n → ℂ := fun j x => if x i₀ = 1 then v j x else 0
    let K_pinch : Matrix (G2 n) (G2 n) ℂ :=
      ∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v0 j) +
      ∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v1 j)
    have hK_pinch_eq : K_pinch = fun x y =>
        if x i₀ = y i₀ then coherenceKernel (fun _ : Fin n => 2) r x y else 0 := by
      ext x y
      simp only [K_pinch, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, pureState,
        smul_eq_mul, v0, v1]
      rw [hsum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, pureState, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      rcases zmod2_eq_zero_or_one (x i₀) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y i₀) with hy | hy <;> simp [hx, hy]
    have hupdate_eq :
        coherenceKernel (fun _ : Fin n => 2) (Function.update r i₀ (t * r i₀)) =
        ((t : ℝ) : ℂ) • coherenceKernel (fun _ : Fin n => 2) r +
        (((1 - t : ℝ) : ℂ)) • K_pinch := by
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hK_pinch_eq]
      dsimp only
      simp only [coherenceKernel]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          ∏ i ∈ Finset.univ.erase i₀, (if x i = y i then (1 : ℂ) else (Function.update r i₀ (t * r i₀) i : ℂ)) =
          ∏ i ∈ Finset.univ.erase i₀, (if x i = y i then (1 : ℂ) else (r i : ℂ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, Function.update_self]
      by_cases hxy : x i₀ = y i₀
      · simp only [hxy, ↓reduceIte]; push_cast; ring
      · simp only [hxy, ↓reduceIte]; push_cast; ring
    have hfw_smul : ∀ {c : ℝ} {M : Matrix (G2 n) (G2 n) ℂ},
        0 ≤ c → HasFactorWidthLe k M → HasFactorWidthLe k ((c : ℂ) • M) := by
      intro c M hc ⟨m', w', v', hw', hs', hM⟩
      refine ⟨m', fun j => c * w' j, v', fun j => mul_nonneg hc (hw' j), hs', ?_⟩
      rw [hM, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; push_cast; rfl
    have hfw_add : ∀ {M₁ M₂ : Matrix (G2 n) (G2 n) ℂ},
        HasFactorWidthLe k M₁ → HasFactorWidthLe k M₂ → HasFactorWidthLe k (M₁ + M₂) := by
      intro M₁ M₂ ⟨m₁, w₁, v₁, hw₁, hs₁, hM₁⟩ ⟨m₂, w₂, v₂, hw₂, hs₂, hM₂⟩
      refine ⟨m₁ + m₂, Fin.addCases w₁ w₂, Fin.addCases v₁ v₂, ?_, ?_, ?_⟩
      · intro j; refine Fin.addCases (fun a => by simpa using hw₁ a) (fun b => by simpa using hw₂ b) j
      · intro j; refine Fin.addCases (fun a => by simpa using hs₁ a) (fun b => by simpa using hs₂ b) j
      · rw [hM₁, hM₂, Fin.sum_univ_add]; simp
    have hfw_v0 : HasFactorWidthLe k (∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v0 j)) := by
      refine ⟨m, w, v0, hw, fun j => ?_, rfl⟩
      rcases hsupp j with ⟨s, hs, hv⟩
      exact ⟨s, hs, fun x hx => by simp [v0, hv x hx]⟩
    have hfw_v1 : HasFactorWidthLe k (∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v1 j)) := by
      refine ⟨m, w, v1, hw, fun j => ?_, rfl⟩
      rcases hsupp j with ⟨s, hs, hv⟩
      exact ⟨s, hs, fun x hx => by simp [v1, hv x hx]⟩
    rw [hupdate_eq]
    exact hfw_add
      (hfw_smul ht0 ⟨m, w, v, hw, hsupp, hsum⟩)
      (hfw_smul (by linarith) (hfw_add hfw_v0 hfw_v1))
  suffices hstep : ∀ S : Finset (Fin n),
      HasFactorWidthLe k (coherenceKernel (fun _ : Fin n => 2) (fun i => if i ∈ S then r₁ i else r₂ i)) by
    simpa using hstep Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hfw
  | @insert i₀ T hi₀ ih =>
    have hupd : (fun i => if i ∈ insert i₀ T then r₁ i else r₂ i) =
        Function.update (fun i => if i ∈ T then r₁ i else r₂ i) i₀ (r₁ i₀) := by
      ext i
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
    rw [hupd]
    by_cases hr2_zero : r₂ i₀ = 0
    · have hr1_zero : r₁ i₀ = 0 := le_antisymm (hr2_zero ▸ hle i₀) (h1 i₀)
      have heq : Function.update (fun i => if i ∈ T then r₁ i else r₂ i) i₀ (r₁ i₀) =
          (fun i => if i ∈ T then r₁ i else r₂ i) := by
        ext i; by_cases h : i = i₀
        · subst h; simp [hi₀, hr1_zero, hr2_zero]
        · simp [h]
      rwa [heq]
    · have hr2_pos : 0 < r₂ i₀ := lt_of_le_of_ne (le_trans (h1 i₀) (hle i₀)) (Ne.symm hr2_zero)
      let t : ℝ := r₁ i₀ / r₂ i₀
      have ht0 : 0 ≤ t := div_nonneg (h1 i₀) (le_of_lt hr2_pos)
      have ht1 : t ≤ 1 := (div_le_one hr2_pos).mpr (hle i₀)
      have hmul : t * (if i₀ ∈ T then r₁ i₀ else r₂ i₀) = r₁ i₀ := by
        simp only [hi₀, ↓reduceIte, t]; field_simp [hr2_zero]
      rw [← hmul]
      exact hsingle _ i₀ t ht0 ht1 ih

end IsotropicZeroErrorSchmidt.GramFactorTwirlCore

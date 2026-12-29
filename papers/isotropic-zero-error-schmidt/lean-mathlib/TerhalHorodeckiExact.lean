import Mathlib
import IsotropicCost
import KrausChannel
import Twirling
import BellOverlap
import LOCCSchmidt
import LOCCOperationalBridge

/-!
# Unconditional Terhal–Horodecki Exact Characterization & 1-Way LOCC Achievability

Lean 4.36.0 + Mathlib module closing the single-copy operational achievability and
exact equivalence for `papers/isotropic-zero-error-schmidt` (§1, Theorem 1):

1. Elementary finite-group averaging over `Equiv.Perm (Fin d)` (2-transitivity via
   `Equiv.swap`) and 4th-root phase vectors `s : Fin d → Fin 4` (`phase4_quad_sum`).
2. Explicit rank-`k` DFT seed `dftSeed d k` (`1 ≤ k ≤ d`) with constant diagonal
   `√k / d`, unit Frobenius norm, and explicit `d × k` isometry factorization.
3. Constructive 1-way LOCC preparation from `bellProj k` of:
   - `isoState d 0` (via paired anti-correlated product states and off-diagonal
     basis states, embedded into `d × k` isometries for every `1 ≤ k ≤ d`),
   - `rhoSub d k` (uniform permutation average of `k`-subset maximally entangled
     pure states),
   - `rhoDFT d k` (uniform permutation + 4-phase average of the rank-`k` DFT seed).
4. Exact finite convex identity
   `isoState d (k / d) = (d / (d + 1)) • rhoDFT d k + (1 / (d + 1)) • rhoSub d k`
   for all `2 ≤ d` and `1 ≤ k ≤ d`.
5. Unconditional Terhal–Horodecki (2000) equivalence and exact single-copy
   operational entanglement cost: for all `2 ≤ d`, `F ∈ [0, 1]`, and `1 ≤ k ≤ d`,
   `IsOneWayLOCCPreparable k (isoState d F) ↔ IsSepPreparable k (isoState d F)
      ↔ IsSchmidtNumberLe k (isoState d F) ↔ d * F ≤ k`.
-/

namespace IsotropicZeroErrorSchmidt.TerhalHorodeckiExact

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib
  IsotropicZeroErrorSchmidt.KrausChannel IsotropicZeroErrorSchmidt.Twirling
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge

/-- Operational 1-way LOCC preparability from `bellProj k`. -/
def IsOneWayLOCCPreparable {dA dB : ℕ} (k : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (m : ℕ) (M : Fin m → Matrix (Fin dA) (Fin k) ℂ) (W : Fin m → Matrix (Fin dB) (Fin k) ℂ),
    IsOneWayLOCC M W ∧ rectKrausMap (fun a => rectKronOp (M a) (W a)) (bellProj k) = ρ

/-- Operational separable-channel preparability from `bellProj k`. -/
def IsSepPreparable {dA dB : ℕ} (k : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Matrix (Fin dA) (Fin k) ℂ) (B : Fin m → Matrix (Fin dB) (Fin k) ℂ),
    rectKrausMap (fun a => rectKronOp (A a) (B a)) (bellProj k) = ρ

/-- Fourth-root phase `I ^ c` for `c : Fin 4`. -/
def phase4 (c : Fin 4) : ℂ := Complex.I ^ (c : ℕ)

private lemma phase4_mul_star (c : Fin 4) : phase4 c * star (phase4 c) = 1 := by
  fin_cases c <;> simp [phase4]

private lemma star_mul_phase4 (c : Fin 4) : star (phase4 c) * phase4 c = 1 := by
  rw [mul_comm, phase4_mul_star]

private lemma phase4_add_one (c : Fin 4) : phase4 (c + 1) = Complex.I * phase4 c := by
  fin_cases c <;> simp [phase4, pow_succ]

private lemma star_phase4_add_one (c : Fin 4) :
    star (phase4 (c + 1)) = (-Complex.I) * star (phase4 c) := by
  rw [phase4_add_one, star_mul, mul_comm, Complex.star_def, Complex.conj_I]

private lemma sum_fin_eq_add_zero_one {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℂ)
    (hf : ∀ x : Fin d, x.1 ≠ 0 → x.1 ≠ 1 → f x = 0) :
    ∑ x : Fin d, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  rw [Finset.sum_eq_add i0 i1 hi01]
  · intro x _ hx
    exact hf x (fun h => hx.1 (Fin.ext h)) (fun h => hx.2 (Fin.ext h))
  · intro h; exact absurd (Finset.mem_univ i0) h
  · intro h; exact absurd (Finset.mem_univ i1) h

/-- 1. Two-transitivity of `Equiv.Perm (Fin d)`: any ordered distinct pair can be
mapped to any other ordered distinct pair. -/
theorem perm_two_transitive {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ τ : Equiv.Perm (Fin d), τ i₁ = i₂ ∧ τ j₁ = j₂ := by
  let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i₁ i₂
  have hj1_ne : τ₁ j₁ ≠ i₂ := by
    intro h
    have : τ₁ j₁ = τ₁ i₁ := by rw [h]; exact (Equiv.swap_apply_left i₁ i₂).symm
    exact h₁ (τ₁.injective this).symm
  let τ₂ : Equiv.Perm (Fin d) := Equiv.swap (τ₁ j₁) j₂
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₁, τ₂, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hj1_ne.symm h₂
  · simp only [Equiv.trans_apply, τ₂, Equiv.swap_apply_left]

/-- 2. Uniform permutation average of a single-index function. -/
theorem perm_avg_single {d : ℕ} (hd : 0 < d) (g : Fin d → ℂ) (i : Fin d) :
    (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℝ) : ℂ)) *
      ∑ π : Equiv.Perm (Fin d), g (π.symm i) =
    ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ a : Fin d, g a := by
  have hconst : ∀ j : Fin d,
      ∑ π : Equiv.Perm (Fin d), g (π.symm j) = ∑ π : Equiv.Perm (Fin d), g (π.symm i) := by
    intro j
    let σ : Equiv.Perm (Fin d) := Equiv.swap i j
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
    have hact : (σ * π).symm i = π.symm j := by
      apply (σ * π).injective
      rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      exact (Equiv.swap_apply_right i j).symm
    change g (π.symm j) = g ((σ * π).symm i)
    rw [hact]
  have hsum : (d : ℂ) * ∑ π : Equiv.Perm (Fin d), g (π.symm i) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℂ) * ∑ a : Fin d, g a := by
    calc
      (d : ℂ) * ∑ π : Equiv.Perm (Fin d), g (π.symm i)
          = ∑ _j : Fin d, ∑ π : Equiv.Perm (Fin d), g (π.symm i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin d, ∑ π : Equiv.Perm (Fin d), g (π.symm j) :=
            Finset.sum_congr rfl fun j _ => (hconst j).symm
      _ = ∑ π : Equiv.Perm (Fin d), ∑ j : Fin d, g (π.symm j) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin d), ∑ a : Fin d, g a :=
            Finset.sum_congr rfl fun π _ => Fintype.sum_equiv π.symm _ _ fun _ => rfl
      _ = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) * ∑ a : Fin d, g a := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin d)) := Fintype.card_pos
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  push_cast
  rw [one_div, one_div]
  apply mul_left_cancel₀ hcard_ne
  apply mul_left_cancel₀ hd_ne
  calc
    (d : ℂ) * ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
        ((Fintype.card (Equiv.Perm (Fin d)) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin d), g (π.symm i)))
        = (d : ℂ) * ∑ π : Equiv.Perm (Fin d), g (π.symm i) := by
          rw [← mul_assoc (Fintype.card (Equiv.Perm (Fin d)) : ℂ), mul_inv_cancel₀ hcard_ne,
            one_mul]
    _ = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) * ∑ a : Fin d, g a := hsum
    _ = (d : ℂ) * ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) * ((d : ℂ)⁻¹ * ∑ a : Fin d, g a)) := by
          rw [mul_left_comm (d : ℂ), ← mul_assoc (d : ℂ), mul_inv_cancel₀ hd_ne, one_mul]

/-- 3. Uniform permutation average of an off-diagonal pair function (`2 ≤ d`, `i ≠ j`). -/
theorem perm_avg_pair {d : ℕ} (hd : 2 ≤ d) (f : Fin d → Fin d → ℂ)
    {i j : Fin d} (hij : i ≠ j) :
    (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℝ) : ℂ)) *
      ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) =
    ((1 / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ) *
      ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := by
  have hconst : ∀ i' j' : Fin d, i' ≠ j' →
      ∑ π : Equiv.Perm (Fin d), f (π.symm i') (π.symm j') =
      ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) := by
    intro i' j' hij'
    rcases perm_two_transitive hij hij' with ⟨τ, hτi, hτj⟩
    refine Fintype.sum_equiv (Equiv.mulLeft τ.symm) _ _ fun π => ?_
    have hi' : (τ.symm * π).symm i = π.symm i' := by
      apply (τ.symm * π).injective
      rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, ← hτi,
        Equiv.symm_apply_apply]
    have hj' : (τ.symm * π).symm j = π.symm j' := by
      apply (τ.symm * π).injective
      rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, ← hτj,
        Equiv.symm_apply_apply]
    change f (π.symm i') (π.symm j') = f ((τ.symm * π).symm i) ((τ.symm * π).symm j)
    rw [hi', hj']
  have hcount :
      ∑ a : Fin d, ∑ b : Fin d, (if a ≠ b then (1 : ℂ) else 0) =
      (d : ℂ) * ((d : ℂ) - 1) := by
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, (if a ≠ b then (1 : ℂ) else 0) = (d : ℂ) - 1 := by
      intro a
      have hsplit :
          ∑ b : Fin d, (if a ≠ b then (1 : ℂ) else 0) +
          ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = (d : ℂ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ b : Fin d,
            (if a ≠ b then (1 : ℂ) else 0) + (if a = b then (1 : ℂ) else 0) = 1 := fun b => by
          by_cases hab : a = b <;> simp [hab]
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have heq1 : ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = 1 := by simp
      rw [heq1] at hsplit
      exact eq_sub_of_add_eq hsplit
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum :
      ((d : ℂ) * ((d : ℂ) - 1)) * ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
        ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := by
    calc
      ((d : ℂ) * ((d : ℂ) - 1)) * ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j)
          = (∑ a : Fin d, ∑ b : Fin d, if a ≠ b then (1 : ℂ) else 0) *
              ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) := by rw [hcount]
      _ = ∑ a : Fin d, ∑ b : Fin d,
            if a ≠ b then ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) else 0 := by
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
      _ = ∑ a : Fin d, ∑ b : Fin d,
            if a ≠ b then ∑ π : Equiv.Perm (Fin d), f (π.symm a) (π.symm b) else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hab
            · exact (hconst a b hab).symm
            · rfl
      _ = ∑ a : Fin d, ∑ b : Fin d,
            ∑ π : Equiv.Perm (Fin d), if a ≠ b then f (π.symm a) (π.symm b) else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
      _ = ∑ a : Fin d, ∑ π : Equiv.Perm (Fin d),
            ∑ b : Fin d, if a ≠ b then f (π.symm a) (π.symm b) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin d),
            ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f (π.symm a) (π.symm b) else 0 :=
            Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin d),
            ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [Fintype.sum_equiv π.symm _ (fun a => ∑ b : Fin d, if a ≠ b then f a b else 0)]
            intro a
            rw [Fintype.sum_equiv π.symm _ (fun b => if π.symm a ≠ b then f (π.symm a) b else 0)]
            intro b
            simp [π.symm.injective.ne_iff]
      _ = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
            ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd_ne : (d : ℂ) * ((d : ℂ) - 1) ≠ 0 := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hR : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
    exact_mod_cast hR
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin d)) := Fintype.card_pos
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  push_cast
  rw [one_div, one_div]
  apply mul_left_cancel₀ hcard_ne
  apply mul_left_cancel₀ hd_ne
  calc
    ((d : ℂ) * ((d : ℂ) - 1)) * ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
        ((Fintype.card (Equiv.Perm (Fin d)) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j)))
        = ((d : ℂ) * ((d : ℂ) - 1)) *
            ∑ π : Equiv.Perm (Fin d), f (π.symm i) (π.symm j) := by
          rw [← mul_assoc (Fintype.card (Equiv.Perm (Fin d)) : ℂ), mul_inv_cancel₀ hcard_ne,
            one_mul]
    _ = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := hsum
    _ = ((d : ℂ) * ((d : ℂ) - 1)) * ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) *
          (((d : ℂ) * ((d : ℂ) - 1))⁻¹ *
            ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0)) := by
          rw [mul_left_comm ((d : ℂ) * ((d : ℂ) - 1)), ← mul_assoc ((d : ℂ) * ((d : ℂ) - 1)),
            mul_inv_cancel₀ hd_ne, one_mul]

/-- Helper: coordinate shift bijection on `Fin d → Fin 4`. -/
private def shiftCoord {d : ℕ} (a : Fin d) : (Fin d → Fin 4) ≃ (Fin d → Fin 4) where
  toFun s := Function.update s a (s a + 1)
  invFun s := Function.update s a (s a + 3)
  left_inv s := by
    ext x
    by_cases hx : x = a
    · subst hx; simp [add_assoc]
    · simp [hx]
  right_inv s := by
    ext x
    by_cases hx : x = a
    · subst hx; simp [add_assoc]
    · simp [hx]

/-- 4. Exact 4-phase fourth-moment sum over `s : Fin d → Fin 4`. -/
theorem phase4_quad_sum {d : ℕ} (i j i' j' : Fin d) :
    ∑ s : Fin d → Fin 4,
      phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i')) * phase4 (s j') =
    if (i = j ∧ i' = j') ∨ (i = i' ∧ j = j') then ((4 : ℂ) ^ d) else 0 := by
  split_ifs with hmatch
  · have hterm : ∀ s : Fin d → Fin 4,
        phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i')) * phase4 (s j') = 1 := by
      intro s
      rcases hmatch with ⟨hij, hij'⟩ | ⟨hii', hjj'⟩
      · subst hij; subst hij'
        rw [phase4_mul_star, one_mul, star_mul_phase4]
      · subst hii'; subst hjj'
        calc
          phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i)) * phase4 (s j)
              = (phase4 (s i) * star (phase4 (s i))) * (star (phase4 (s j)) * phase4 (s j)) := by
                ring
          _ = 1 * 1 := by rw [phase4_mul_star, star_mul_phase4]
          _ = 1 := one_mul 1
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · have hshift : ∀ a : Fin d,
        let f : (Fin d → Fin 4) → ℂ := fun s =>
          phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i')) * phase4 (s j')
        let lam : ℂ :=
          (if i = a then Complex.I else 1) *
          (if j = a then -Complex.I else 1) *
          (if i' = a then -Complex.I else 1) *
          (if j' = a then Complex.I else 1)
        (∑ s : Fin d → Fin 4, f s) = lam * (∑ s : Fin d → Fin 4, f s) := by
      intro a f lam
      have hpoint : ∀ s : Fin d → Fin 4, f (shiftCoord a s) = lam * f s := by
        intro s
        dsimp only [f, lam, shiftCoord, Equiv.coe_fn_mk]
        have hp : ∀ x : Fin d,
            phase4 (Function.update s a (s a + 1) x) =
              (if x = a then Complex.I else 1) * phase4 (s x) := fun x => by
          by_cases hx : x = a
          · subst hx; simp [phase4_add_one]
          · simp [hx]
        have hsp : ∀ x : Fin d,
            star (phase4 (Function.update s a (s a + 1) x)) =
              (if x = a then -Complex.I else 1) * star (phase4 (s x)) := fun x => by
          by_cases hx : x = a
          · subst hx; simp [star_phase4_add_one]
          · simp [hx]
        rw [hp i, hsp j, hsp i', hp j']
        ring
      calc
        ∑ s : Fin d → Fin 4, f s
            = ∑ s : Fin d → Fin 4, f (shiftCoord a s) :=
              (Fintype.sum_equiv (shiftCoord a) _ _ fun _ => rfl).symm
        _ = ∑ s : Fin d → Fin 4, lam * f s := Finset.sum_congr rfl fun s _ => hpoint s
        _ = lam * ∑ s : Fin d → Fin 4, f s := (Finset.mul_sum _ _ _).symm
    have hkill : ∀ a : Fin d,
        (if i = a then Complex.I else 1) *
        (if j = a then -Complex.I else 1) *
        (if i' = a then -Complex.I else 1) *
        (if j' = a then Complex.I else 1) ≠ 1 →
        ∑ s : Fin d → Fin 4,
          phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i')) * phase4 (s j') = 0 := by
      intro a hne
      have heq := hshift a
      dsimp only at heq
      have hsub : (1 - (if i = a then Complex.I else 1) *
          (if j = a then -Complex.I else 1) *
          (if i' = a then -Complex.I else 1) *
          (if j' = a then Complex.I else 1)) *
          ∑ s : Fin d → Fin 4,
            phase4 (s i) * star (phase4 (s j)) * star (phase4 (s i')) * phase4 (s j') = 0 := by
        linear_combination heq
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exfalso; exact hne (sub_eq_zero.mp h1).symm
      · exact h2
    have hI1 : Complex.I ≠ 1 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have hmI1 : -Complex.I ≠ 1 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
    by_cases hij : i = j
    · subst hij
      have hne' : i' ≠ j' := fun h => hmatch (Or.inl ⟨rfl, h⟩)
      apply hkill i'
      by_cases hii' : i = i'
      · subst hii'
        simp [hne'.symm, hmI1]
      · simp [hii', hne'.symm, hmI1]
    · by_cases hii' : i = i'
      · subst hii'
        have hne' : j ≠ j' := fun h => hmatch (Or.inr ⟨rfl, h⟩)
        apply hkill j
        by_cases hji : j = i
        · exact absurd hji.symm hij
        · simp [hij, hne'.symm, hmI1]
      · apply hkill i
        by_cases hij' : i = j'
        · subst hij'
          have h1 : j ≠ i := Ne.symm hij
          have h2 : i' ≠ i := Ne.symm hii'
          simp [h1, h2, hm1]
        · have h1 : j ≠ i := Ne.symm hij
          have h2 : i' ≠ i := Ne.symm hii'
          have h3 : j' ≠ i := Ne.symm hij'
          simp [h1, h2, h3, hI1]

/-- Primitive `d`-th root of unity `exp(2πi / d)`. -/
noncomputable def omega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

private lemma omega_pow_eq (d n : ℕ) :
    omega d ^ n = Complex.exp ((2 * Real.pi * (n : ℝ) / (d : ℝ) : ℝ) * Complex.I) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma star_omega_pow (d n : ℕ) :
    star (omega d ^ n) = Complex.exp (-((2 * Real.pi * (n : ℝ) / (d : ℝ) : ℝ) * Complex.I)) := by
  rw [omega_pow_eq, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma star_omega_mul_omega (d n : ℕ) :
    star (omega d ^ n) * omega d ^ n = 1 := by
  rw [star_omega_pow, omega_pow_eq, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma omega_pow_sub (d r₁ r₂ a : ℕ) (h : r₁ ≤ r₂) :
    star (omega d ^ (r₁ * a)) * omega d ^ (r₂ * a) = (omega d ^ (r₂ - r₁)) ^ a := by
  rw [star_omega_pow, omega_pow_eq, ← Complex.exp_add, ← pow_mul, omega_pow_eq]
  congr 1
  have hcast : ((r₂ - r₁ : ℕ) : ℝ) = (r₂ : ℝ) - (r₁ : ℝ) := Nat.cast_sub h
  push_cast [hcast]
  ring

private lemma omega_pow_ne_one {d m : ℕ} (hm_pos : 0 < m) (hm_lt : m < d) :
    omega d ^ m ≠ 1 := by
  rw [omega_pow_eq]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨z, hz⟩
  have hre : (2 * Real.pi * (m : ℝ) / (d : ℝ)) = (z : ℝ) * (2 * Real.pi) := by
    have him := congr_arg Complex.im hz
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
    linarith
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hfrac : (m : ℝ) / (d : ℝ) = (z : ℝ) := by
    apply mul_left_cancel₀ hpi
    have : 2 * Real.pi * ((m : ℝ) / (d : ℝ)) = 2 * Real.pi * (m : ℝ) / (d : ℝ) := by ring
    rw [this, hre]; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_trans hm_pos hm_lt)
  have hpos : (0 : ℝ) < (z : ℝ) := by
    rw [← hfrac]; exact div_pos (by exact_mod_cast hm_pos) hd_pos
  have hlt1 : (z : ℝ) < 1 := by
    rw [← hfrac]; exact (div_lt_one hd_pos).mpr (by exact_mod_cast hm_lt)
  have hz1 : (1 : ℤ) ≤ z := Int.cast_pos.mp hpos
  have hz0 : z < 1 := Int.cast_lt.mp hlt1
  omega

private lemma omega_pow_d_eq_one {d m : ℕ} (hd : 0 < d) :
    (omega d ^ m) ^ d = 1 := by
  rw [← pow_mul, omega_pow_eq]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg :
      ((2 * Real.pi * ((m * d : ℕ) : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hd_ne]
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I m

private lemma dft_orthogonality {d k : ℕ} (hk_le : k ≤ d) (r₁ r₂ : Fin k) :
    ∑ a : Fin d, star (omega d ^ (r₁.1 * a.1)) * omega d ^ (r₂.1 * a.1) =
    if r₁ = r₂ then (d : ℂ) else 0 := by
  by_cases heq : r₁ = r₂
  · subst heq
    simp only [↓reduceIte, star_omega_mul_omega, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [heq, ↓reduceIte]
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.zero_lt_of_lt r₁.2) hk_le
    have hlt_case : ∀ u v : Fin k, u.1 < v.1 →
        ∑ a : Fin d, star (omega d ^ (u.1 * a.1)) * omega d ^ (v.1 * a.1) = 0 := by
      intro u v huv
      have hterm : ∀ a : Fin d,
          star (omega d ^ (u.1 * a.1)) * omega d ^ (v.1 * a.1) =
          (omega d ^ (v.1 - u.1)) ^ a.1 := fun a => omega_pow_sub d u.1 v.1 a.1 huv.le
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun a => (omega d ^ (v.1 - u.1)) ^ a) d]
      have hm_pos : 0 < v.1 - u.1 := Nat.sub_pos_of_lt huv
      have hm_lt : v.1 - u.1 < d := by have := v.2; omega
      have hne1 : omega d ^ (v.1 - u.1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (omega_pow_ne_one hm_pos hm_lt)
      have hgeom := geom_sum_mul (omega d ^ (v.1 - u.1)) d
      rw [omega_pow_d_eq_one hd_pos, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right hne1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
    · exact hlt_case r₁ r₂ hlt
    · have h0 := hlt_case r₂ r₁ hgt
      have hconj := congr_arg star h0
      simp only [star_sum, star_mul', star_star, star_zero] at hconj
      simpa only [mul_comm] using hconj

/-- Normalized DFT left isometry `U_DFT(d, k)` (`d × k`). -/
noncomputable def dftIsoA (d k : ℕ) : Matrix (Fin d) (Fin k) ℂ :=
  fun a r => ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * omega d ^ (r.1 * a.1)

/-- Normalized conjugate DFT right isometry `U_DFT*(d, k)` (`d × k`). -/
noncomputable def dftIsoB (d k : ℕ) : Matrix (Fin d) (Fin k) ℂ :=
  fun b r => ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * star (omega d ^ (r.1 * b.1))

/-- Rank-`k` DFT seed matrix `X_0(d, k) = (1/(d√k)) ∑_{r < k} ω^{r(a-b)}`. -/
noncomputable def dftSeed (d k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  dftIsoA d k * Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ)) *
    (dftIsoB d k)ᵀ

/-- 5. Properties of the rank-`k` DFT seed (`1 ≤ k ≤ d`): `d × k` isometry factors,
Schmidt rank `≤ k`, constant diagonal `√k / d`, and unit Frobenius norm. -/
theorem dftSeed_properties {d k : ℕ} (hk : 0 < k) (hk_le : k ≤ d) :
    (dftIsoA d k)ᴴ * dftIsoA d k = 1 ∧
    (dftIsoB d k)ᴴ * dftIsoB d k = 1 ∧
    HasSchmidtRankLe k (dftSeed d k) ∧
    (∀ a : Fin d, dftSeed d k a a = ((Real.sqrt (k : ℝ) / (d : ℝ) : ℝ) : ℂ)) ∧
    ∑ a : Fin d, ∑ b : Fin d, ‖dftSeed d k a b‖ ^ 2 = 1 := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk hk_le
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsqrt_sq : ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) =
      ((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt hdR_pos.le]
  have hIsoA : (dftIsoA d k)ᴴ * dftIsoA d k = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ a : Fin d,
        (dftIsoA d k)ᴴ r₁ a * dftIsoA d k a r₂ =
        ((1 / (d : ℝ) : ℝ) : ℂ) * (star (omega d ^ (r₁.1 * a.1)) * omega d ^ (r₂.1 * a.1)) := by
      intro a
      rw [Matrix.conjTranspose_apply]
      dsimp only [dftIsoA]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      calc
        star (omega d ^ (r₁.1 * a.1)) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * omega d ^ (r₂.1 * a.1))
            = (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) *
              (star (omega d ^ (r₁.1 * a.1)) * omega d ^ (r₂.1 * a.1)) := by ring
        _ = _ := by rw [hsqrt_sq]
    simp_rw [hterm]
    rw [← Finset.mul_sum, dft_orthogonality hk_le r₁ r₂]
    split_ifs
    · push_cast; field_simp [hd_ne]
    · simp
  have hIsoB : (dftIsoB d k)ᴴ * dftIsoB d k = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ b : Fin d,
        (dftIsoB d k)ᴴ r₁ b * dftIsoB d k b r₂ =
        ((1 / (d : ℝ) : ℝ) : ℂ) * (star (omega d ^ (r₂.1 * b.1)) * omega d ^ (r₁.1 * b.1)) := by
      intro b
      rw [Matrix.conjTranspose_apply]
      dsimp only [dftIsoB]
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      calc
        omega d ^ (r₁.1 * b.1) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * star (omega d ^ (r₂.1 * b.1)))
            = (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) *
              (star (omega d ^ (r₂.1 * b.1)) * omega d ^ (r₁.1 * b.1)) := by ring
        _ = _ := by rw [hsqrt_sq, Complex.star_def]
    simp_rw [hterm]
    rw [← Finset.mul_sum, dft_orthogonality hk_le r₂ r₁]
    by_cases h12 : r₁ = r₂
    · subst h12; simp only [↓reduceIte]; push_cast; field_simp [hd_ne]
    · have h21 : r₂ ≠ r₁ := Ne.symm h12
      simp [h12, h21]
  have hrank : HasSchmidtRankLe k (dftSeed d k) :=
    ⟨dftIsoA d k * Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ)),
      (dftIsoB d k)ᵀ, rfl⟩
  have hdiag : ∀ a : Fin d, dftSeed d k a a = ((Real.sqrt (k : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
    intro a
    unfold dftSeed
    rw [Matrix.mul_apply]
    have hterm : ∀ r : Fin k,
        (dftIsoA d k * Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ))) a r *
          (dftIsoB d k)ᵀ r a =
        ((Real.sqrt (1 / (k : ℝ)) / (d : ℝ) : ℝ) : ℂ) := by
      intro r
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      dsimp only [dftIsoA, dftIsoB]
      calc
        ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * omega d ^ (r.1 * a.1) *
            ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) *
            (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * star (omega d ^ (r.1 * a.1)))
            = (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) *
              ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) *
              (star (omega d ^ (r.1 * a.1)) * omega d ^ (r.1 * a.1)) := by ring
        _ = ((1 / (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) * 1 := by
              rw [hsqrt_sq, star_omega_mul_omega]
        _ = ((Real.sqrt (1 / (k : ℝ)) / (d : ℝ) : ℝ) : ℂ) := by
              rw [mul_one, ← Complex.ofReal_mul]; congr 1; ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hksq : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR_pos).ne'
    have hmul : (k : ℝ) * (1 / Real.sqrt (k : ℝ)) = Real.sqrt (k : ℝ) := by
      field_simp [hksq]
      exact (Real.sq_sqrt hkR_pos.le).symm
    calc
      (k : ℝ) * (1 / Real.sqrt (k : ℝ) / (d : ℝ))
          = ((k : ℝ) * (1 / Real.sqrt (k : ℝ))) / (d : ℝ) := by ring
      _ = Real.sqrt (k : ℝ) / (d : ℝ) := by rw [hmul]
  have hfrob : ∑ a : Fin d, ∑ b : Fin d, ‖dftSeed d k a b‖ ^ 2 = 1 := by
    have htr : Matrix.trace ((dftSeed d k)ᴴ * dftSeed d k) = 1 := by
      unfold dftSeed
      let Dk : Matrix (Fin k) (Fin k) ℂ :=
        Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ))
      have h1 : (dftIsoA d k * Dk * (dftIsoB d k)ᵀ)ᴴ * (dftIsoA d k * Dk * (dftIsoB d k)ᵀ) =
          ((dftIsoB d k)ᵀ)ᴴ * (Dkᴴ * ((dftIsoA d k)ᴴ * dftIsoA d k) * Dk) * (dftIsoB d k)ᵀ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hIsoA, Matrix.mul_one]
      have hDsq : Dkᴴ * Dk = ((1 / (k : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
        ext r₁ r₂
        simp only [Dk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h12 : r₁ = r₂
        · subst h12
          rw [Finset.sum_eq_single r₁]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (div_nonneg zero_le_one hkR_pos.le), mul_one]
          · intro x _ hx; simp [hx]
          · intro hx; exact absurd (Finset.mem_univ r₁) hx
        · simp only [h12, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x = r₁
          · subst hx; simp [h12]
          · simp [hx]
      rw [hDsq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_mul_comm]
      have hBt : (dftIsoB d k)ᵀ * ((dftIsoB d k)ᵀ)ᴴ = ((dftIsoB d k)ᴴ * dftIsoB d k)ᵀ := by
        ext r₁ r₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hBt, hIsoB, Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast; field_simp [hk_ne]
    have htr_re : (Matrix.trace ((dftSeed d k)ᴴ * dftSeed d k)).re =
        ∑ a : Fin d, ∑ b : Fin d, ‖dftSeed d k a b‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [← htr_re, htr, Complex.one_re]
  exact ⟨hIsoA, hIsoB, hrank, hdiag, hfrob⟩

/-- 6. Convexity of 1-way LOCC preparability from `bellProj k`. -/
theorem oneWayLOCC_convex {dA dB k : ℕ}
    {ρ₁ ρ₂ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (h₁ : IsOneWayLOCCPreparable k ρ₁) (h₂ : IsOneWayLOCCPreparable k ρ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOneWayLOCCPreparable k (((1 - t : ℝ) : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  rcases h₁ with ⟨m₁, M₁, W₁, hL₁, hP₁⟩
  rcases h₂ with ⟨m₂, M₂, W₂, hL₂, hP₂⟩
  let e : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
  let M : Fin (m₁ + m₂) → Matrix (Fin dA) (Fin k) ℂ := fun idx =>
    match e idx with
    | Sum.inl i => ((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i
    | Sum.inr j => ((Real.sqrt t : ℝ) : ℂ) • M₂ j
  let W : Fin (m₁ + m₂) → Matrix (Fin dB) (Fin k) ℂ := fun idx =>
    match e idx with
    | Sum.inl i => W₁ i
    | Sum.inr j => W₂ j
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨m₁ + m₂, M, W, ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.sum_equiv e _ (fun s : Fin m₁ ⊕ Fin m₂ =>
        match s with
        | Sum.inl i => (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i)ᴴ *
            (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i)
        | Sum.inr j => (((Real.sqrt t : ℝ) : ℂ) • M₂ j)ᴴ *
            (((Real.sqrt t : ℝ) : ℂ) • M₂ j)) (fun idx => by dsimp only [M]; cases e idx <;> rfl)]
    rw [Fintype.sum_sum_type]
    have hA1 : ∀ i : Fin m₁,
        (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i)ᴴ * (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i) =
        ((1 - t : ℝ) : ℂ) • ((M₁ i)ᴴ * M₁ i) := fun i => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt h1t]
    have hA2 : ∀ j : Fin m₂,
        (((Real.sqrt t : ℝ) : ℂ) • M₂ j)ᴴ * (((Real.sqrt t : ℝ) : ℂ) • M₂ j) =
        (t : ℂ) • ((M₂ j)ᴴ * M₂ j) := fun j => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ht0]
    simp_rw [hA1, hA2]
    rw [← Finset.smul_sum, ← Finset.smul_sum, hL₁.1, hL₂.1, ← add_smul]
    have hsum1 : ((1 - t : ℝ) : ℂ) + (t : ℂ) = 1 := by
      rw [← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
    rw [hsum1, one_smul]
  · intro idx
    dsimp only [W]
    cases e idx with
    | inl i => exact hL₁.2 i
    | inr j => exact hL₂.2 j
  · unfold rectKrausMap
    rw [Fintype.sum_equiv e _ (fun s : Fin m₁ ⊕ Fin m₂ =>
        match s with
        | Sum.inl i => rectKronOp (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i) (W₁ i) *
            bellProj k * (rectKronOp (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i) (W₁ i))ᴴ
        | Sum.inr j => rectKronOp (((Real.sqrt t : ℝ) : ℂ) • M₂ j) (W₂ j) *
            bellProj k * (rectKronOp (((Real.sqrt t : ℝ) : ℂ) • M₂ j) (W₂ j))ᴴ)
        (fun idx => by dsimp only [M, W]; cases e idx <;> rfl)]
    rw [Fintype.sum_sum_type]
    have hsmul_kron : ∀ (c : ℂ) (A : Matrix (Fin dA) (Fin k) ℂ) (B : Matrix (Fin dB) (Fin k) ℂ),
        rectKronOp (c • A) B = c • rectKronOp A B := fun c A B => by
      ext p q; simp [rectKronOp, mul_assoc]
    have hK1 : ∀ i : Fin m₁,
        rectKronOp (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i) (W₁ i) * bellProj k *
          (rectKronOp (((Real.sqrt (1 - t) : ℝ) : ℂ) • M₁ i) (W₁ i))ᴴ =
        ((1 - t : ℝ) : ℂ) • (rectKronOp (M₁ i) (W₁ i) * bellProj k *
          (rectKronOp (M₁ i) (W₁ i))ᴴ) := fun i => by
      rw [hsmul_kron, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt h1t]
    have hK2 : ∀ j : Fin m₂,
        rectKronOp (((Real.sqrt t : ℝ) : ℂ) • M₂ j) (W₂ j) * bellProj k *
          (rectKronOp (((Real.sqrt t : ℝ) : ℂ) • M₂ j) (W₂ j))ᴴ =
        (t : ℂ) • (rectKronOp (M₂ j) (W₂ j) * bellProj k *
          (rectKronOp (M₂ j) (W₂ j))ᴴ) := fun j => by
      rw [hsmul_kron, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ht0]
    simp_rw [hK1, hK2]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← hP₁, ← hP₂]
    rfl

/-- Helper: standard `d × d` unitary whose column 0 is `(e_0 + ζ e_1)/√2` and column 1 is
`(e_0 - ζ e_1)/√2` (for `2 ≤ d`, `ζ` with `star ζ * ζ = 1`). -/
private noncomputable def pairUnitary (d : ℕ) (ζ : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i r =>
    if r.1 = 0 then
      if i.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if i.1 = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ
      else 0
    else if r.1 = 1 then
      if i.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if i.1 = 1 then -(((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ)
      else 0
    else
      if i = r then 1 else 0

private lemma pairUnitary_isometry {d : ℕ} (hd : 2 ≤ d) (ζ : ℂ)
    (hζ : star ζ * ζ = 1) :
    (pairUnitary d ζ)ᴴ * pairUnitary d ζ = 1 := by
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hr10 : r₁.1 = 0
  · by_cases hr20 : r₂.1 = 0
    · have heq : r₁ = r₂ := Fin.ext (hr10.trans hr20.symm)
      simp only [heq, ↓reduceIte]
      rw [sum_fin_eq_add_zero_one hd _ fun x hx0 hx1 => by
        simp [Matrix.conjTranspose_apply, pairUnitary, hr20, hx0, hx1]]
      simp only [Matrix.conjTranspose_apply, pairUnitary, hr20, ↓reduceIte,
        Nat.one_ne_zero, star_mul, Complex.star_def, Complex.conj_ofReal]
      calc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            (starRingEnd ℂ) ζ * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ)
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (1 + star ζ * ζ) := by rw [Complex.star_def]; ring
        _ = ((1 / 2 : ℝ) : ℂ) * (1 + 1) := by rw [h2, hζ]
        _ = 1 := by norm_num
    · have hne : r₁ ≠ r₂ := fun h => hr20 (h ▸ hr10)
      simp only [hne, ↓reduceIte]
      by_cases hr21 : r₂.1 = 1
      · rw [sum_fin_eq_add_zero_one hd _ fun x hx0 hx1 => by
          simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hx0, hx1]]
        simp only [Matrix.conjTranspose_apply, pairUnitary, hr10, hr21, ↓reduceIte,
          Nat.one_ne_zero, star_mul, Complex.star_def, Complex.conj_ofReal]
        calc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
              (starRingEnd ℂ) ζ * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                -(((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ)
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (1 - star ζ * ζ) := by rw [Complex.star_def]; ring
          _ = 0 := by rw [hζ]; ring
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx2 : x = r₂
        · subst hx2
          simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr20, hr21]
        · simp [Matrix.conjTranspose_apply, pairUnitary, hr20, hr21, hx2]
  · by_cases hr11 : r₁.1 = 1
    · by_cases hr20 : r₂.1 = 0
      · have hne : r₁ ≠ r₂ := fun h => hr10 (h.symm ▸ hr20)
        simp only [hne, ↓reduceIte]
        rw [sum_fin_eq_add_zero_one hd _ fun x hx0 hx1 => by
          simp [Matrix.conjTranspose_apply, pairUnitary, hr20, hx0, hx1]]
        simp only [Matrix.conjTranspose_apply, pairUnitary, hr11, hr20, ↓reduceIte,
          Nat.one_ne_zero, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
        calc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
              -((starRingEnd ℂ) ζ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ)
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (1 - star ζ * ζ) := by rw [Complex.star_def]; ring
          _ = 0 := by rw [hζ]; ring
      · by_cases hr21 : r₂.1 = 1
        · have heq : r₁ = r₂ := Fin.ext (hr11.trans hr21.symm)
          simp only [heq, ↓reduceIte]
          rw [sum_fin_eq_add_zero_one hd _ fun x hx0 hx1 => by
            simp [Matrix.conjTranspose_apply, pairUnitary, hr21, hx0, hx1]]
          simp only [Matrix.conjTranspose_apply, pairUnitary, hr21, ↓reduceIte,
            Nat.one_ne_zero, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
          calc
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
                -((starRingEnd ℂ) ζ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  -(((1 / Real.sqrt 2 : ℝ) : ℂ) * ζ)
                = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                    (1 + star ζ * ζ) := by rw [Complex.star_def]; ring
            _ = ((1 / 2 : ℝ) : ℂ) * (1 + 1) := by rw [h2, hζ]
            _ = 1 := by norm_num
        · have hne : r₁ ≠ r₂ := fun h => hr21 (h ▸ hr11)
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx2 : x = r₂
          · subst hx2
            simp [Matrix.conjTranspose_apply, pairUnitary, hr11, hr20, hr21]
          · simp [Matrix.conjTranspose_apply, pairUnitary, hr20, hr21, hx2]
    · by_cases hr20 : r₂.1 = 0
      · have hne : r₁ ≠ r₂ := fun h => hr10 (h.symm ▸ hr20)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx1 : x = r₁
        · subst hx1
          simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hr20]
        · simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hx1]
      · by_cases hr21 : r₂.1 = 1
        · have hne : r₁ ≠ r₂ := fun h => hr11 (h.symm ▸ hr21)
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx1 : x = r₁
          · subst hx1
            simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hr21]
          · simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hx1]
        · rw [Finset.sum_eq_single r₁]
          · simp only [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hr20, hr21,
              ↓reduceIte, star_one, one_mul]
          · intro x _ hx
            simp [Matrix.conjTranspose_apply, pairUnitary, hr10, hr11, hx]
          · intro hx; exact absurd (Finset.mem_univ r₁) hx

/-- Non-deprecated helper for rewriting a true `if`-condition without rewriting equalities. -/
private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

/-- Non-deprecated helper for rewriting a false `if`-condition without rewriting equalities. -/
private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by simp [h]

/-- Helper: 4-phase average of the anti-correlated pair product state. -/
private lemma pairUnitary_phase4_sum {d : ℕ} (hd_pos : 0 < d) (a b a' b' : Fin d) :
    (∑ c : Fin 4,
      (pairUnitary d (phase4 c) a ⟨0, hd_pos⟩ *
        pairUnitary d (-star (phase4 c)) b ⟨0, hd_pos⟩) *
      star (pairUnitary d (phase4 c) a' ⟨0, hd_pos⟩ *
        pairUnitary d (-star (phase4 c)) b' ⟨0, hd_pos⟩)) =
    if a.1 = 0 ∧ b.1 = 0 ∧ a'.1 = 0 ∧ b'.1 = 0 then 1
    else if a.1 = 1 ∧ b.1 = 1 ∧ a'.1 = 1 ∧ b'.1 = 1 then 1
    else if a.1 = 0 ∧ b.1 = 0 ∧ a'.1 = 1 ∧ b'.1 = 1 then -1
    else if a.1 = 1 ∧ b.1 = 1 ∧ a'.1 = 0 ∧ b'.1 = 0 then -1
    else if a.1 = 0 ∧ b.1 = 1 ∧ a'.1 = 0 ∧ b'.1 = 1 then 1
    else if a.1 = 1 ∧ b.1 = 0 ∧ a'.1 = 1 ∧ b'.1 = 0 then 1
    else 0 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (1 / 4 : ℂ) := by
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_num
    calc
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℂ) ^ 2 := by rw [h2]
      _ = (1 / 4 : ℂ) := by norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  by_cases ha0 : a.1 = 0 <;> by_cases ha1 : a.1 = 1 <;>
    by_cases hb0 : b.1 = 0 <;> by_cases hb1 : b.1 = 1 <;>
    by_cases ha'0 : a'.1 = 0 <;> by_cases ha'1 : a'.1 = 1 <;>
    by_cases hb'0 : b'.1 = 0 <;> by_cases hb'1 : b'.1 = 1 <;>
    (try omega) <;>
    simp only [ha0, ha1, hb0, hb1, ha'0, ha'1, hb'0, hb'1, pairUnitary,
      Nat.one_ne_zero, Nat.zero_ne_one,
      ↓reduceIte, and_true, and_false, mul_zero, zero_mul,
      star_zero, Finset.sum_const_zero]
  all_goals
    rw [Fin.sum_univ_four]
    simp [phase4, hI2, hI3] <;> ring_nf <;> (try rw [hI4]) <;> (try rw [hI2]) <;> (try rw [hsq]) <;> ring

/-- 7. Constructive 1-way LOCC preparation of `isoState d 0` from `bellProj k`
for all `2 ≤ d` and `1 ≤ k ≤ d`. -/
theorem oneWayLOCC_prepares_isoState_zero {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d) :
    IsOneWayLOCCPreparable k (isoState d 0) := by
  have hd_pos : 0 < d := by omega
  have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Part A: off-diagonal computational basis mixture `σ_off = (1/(d(d-1))) ∑_{a≠b} |a,b⟩⟨a,b|`
  let idxOff := {p : Fin d × Fin d // p.1 ≠ p.2}
  let mOff := Fintype.card idxOff
  let eOff : Fin mOff ≃ idxOff := (Fintype.equivFin idxOff).symm
  have hmOff_eq : mOff = d * (d - 1) := by
    have h1 : Fintype.card idxOff + d = d * d := by
      have hdisj : Fintype.card idxOff + Fintype.card {p : Fin d × Fin d // p.1 = p.2} =
          Fintype.card (Fin d × Fin d) := by
        have hcomp := Fintype.card_subtype_compl (fun p : Fin d × Fin d => p.1 = p.2)
        have hle := Fintype.card_subtype_le (fun p : Fin d × Fin d => p.1 = p.2)
        change Fintype.card {p : Fin d × Fin d // ¬ p.1 = p.2} +
            Fintype.card {p : Fin d × Fin d // p.1 = p.2} = Fintype.card (Fin d × Fin d)
        omega
      have hdiag : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
        trans Fintype.card (Fin d)
        · refine Fintype.card_congr ⟨fun x => x.1.1, fun i => ⟨(i, i), rfl⟩, ?_, ?_⟩
          · intro ⟨⟨a, b⟩, h⟩; dsimp only at h ⊢; subst h; rfl
          · intro i; rfl
        · exact Fintype.card_fin d
      rw [hdiag, Fintype.card_prod, Fintype.card_fin] at hdisj
      exact hdisj
    have hdd : d * (d - 1) + d = d * d := by
      cases d with
      | zero => omega
      | succ n => simp [Nat.mul_succ, add_comm]
    omega
  have hmOff_pos : 0 < mOff := by rw [hmOff_eq]; exact Nat.mul_pos hd_pos (by omega)
  let σOff : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun p q => if p = q ∧ p.1 ≠ p.2 then ((1 / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ) else 0
  have hσOff : IsOneWayLOCCPreparable k σOff := by
    let shiftMat : Fin d → Matrix (Fin d) (Fin k) ℂ := fun x a r =>
      if a.1 = (x.1 + r.1) % d then 1 else 0
    let UA : Fin mOff → Matrix (Fin d) (Fin k) ℂ := fun j => shiftMat (eOff j).1.1
    let UB : Fin mOff → Matrix (Fin d) (Fin k) ℂ := fun j => shiftMat (eOff j).1.2
    let lam : Fin mOff → Fin k → ℝ := fun _ r => if r.1 = 0 then 1 else 0
    have hIsoShift : ∀ x : Fin d, (shiftMat x)ᴴ * shiftMat x = 1 := by
      intro x
      ext r₁ r₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      let a0 : Fin d := ⟨(x.1 + r₁.1) % d, Nat.mod_lt _ hd_pos⟩
      rw [Finset.sum_eq_single a0]
      · rw [Matrix.conjTranspose_apply]
        dsimp only [shiftMat, a0]
        simp only [↓reduceIte, star_one, one_mul]
        by_cases h12 : r₁ = r₂
        · subst h12; simp
        · simp only [h12, ↓reduceIte]
          have hne : (x.1 + r₁.1) % d ≠ (x.1 + r₂.1) % d := by
            intro hmod
            apply h12
            apply Fin.ext
            have hr1 : r₁.1 < d := lt_of_lt_of_le r₁.2 hk_le
            have hr2 : r₂.1 < d := lt_of_lt_of_le r₂.2 hk_le
            have hmod1 : (x.1 + r₁.1) % d = if x.1 + r₁.1 < d then x.1 + r₁.1 else x.1 + r₁.1 - d := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (x.1 + r₂.1) % d = if x.1 + r₂.1 < d then x.1 + r₂.1 else x.1 + r₂.1 - d := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod1, hmod2] at hmod
            split_ifs at hmod <;> omega
          simp [hne]
      · intro a _ ha
        have ha' : a.1 ≠ (x.1 + r₁.1) % d := fun h => ha (Fin.ext h)
        rw [Matrix.conjTranspose_apply]
        dsimp only [shiftMat]
        simp [ha']
      · intro ha; exact absurd (Finset.mem_univ a0) ha
    have hmix := oneWayLOCC_prepares_schmidt_mixed hk
      (fun _ : Fin mOff => (1 / (mOff : ℝ)))
      (fun _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm_ne : (mOff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmOff_pos.ne'
        field_simp [hm_ne])
      UA UB (fun j => hIsoShift (eOff j).1.1) (fun j => hIsoShift (eOff j).1.2)
      lam (fun _ r => by dsimp only [lam]; split_ifs <;> norm_num)
      (fun _ => by
        let r0 : Fin k := ⟨0, hk⟩
        rw [Finset.sum_eq_single r0]
        · simp [lam, r0]
        · intro r _ hr
          have hr' : r.1 ≠ 0 := fun h => hr (Fin.ext h)
          simp [lam, hr']
        · intro hr; exact absurd (Finset.mem_univ r0) hr)
    refine ⟨mOff * k, _, _, hmix.1, ?_⟩
    rw [hmix.2]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, vecOfMat]
    have hmat : ∀ j : Fin mOff, ∀ a b : Fin d,
        (UA j * Matrix.diagonal (fun r => ((Real.sqrt (lam j r) : ℝ) : ℂ)) * (UB j)ᵀ) a b =
        if a = (eOff j).1.1 ∧ b = (eOff j).1.2 then 1 else 0 := by
      intro j a b
      rw [Matrix.mul_apply]
      let r0 : Fin k := ⟨0, hk⟩
      rw [Finset.sum_eq_single r0]
      · rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        simp only [UA, UB, shiftMat, lam, r0, ↓reduceIte, Real.sqrt_one, Complex.ofReal_one, mul_one,
          add_zero, Nat.mod_eq_of_lt (eOff j).1.1.2, Nat.mod_eq_of_lt (eOff j).1.2.2]
        by_cases ha : a = (eOff j).1.1
        · subst ha
          by_cases hb : b = (eOff j).1.2
          · subst hb; simp
          · have hb' : b.1 ≠ (eOff j).1.2.1 := fun h => hb (Fin.ext h)
            simp [hb, hb']
        · have ha' : a.1 ≠ (eOff j).1.1.1 := fun h => ha (Fin.ext h)
          simp [ha, ha']
      · intro r _ hr
        have hr' : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        rw [Matrix.mul_diagonal]
        simp [lam, hr']
      · intro hr; exact absurd (Finset.mem_univ r0) hr
    simp_rw [hmat]
    rw [Fintype.sum_equiv eOff _ (fun s : idxOff =>
        ((1 / (mOff : ℝ) : ℝ) : ℂ) *
          ((if p.1 = s.1.1 ∧ p.2 = s.1.2 then (1 : ℂ) else 0) *
            star (if q.1 = s.1.1 ∧ q.2 = s.1.2 then (1 : ℂ) else 0))) (fun _ => rfl)]
    dsimp only [σOff]
    have hmOffR : (mOff : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      rw [hmOff_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    by_cases hpq : p = q ∧ p.1 ≠ p.2
    · rcases hpq with ⟨rfl, hpne⟩
      rw [ite_true_of ⟨rfl, hpne⟩]
      let s0 : idxOff := ⟨p, hpne⟩
      rw [Finset.sum_eq_single s0]
      · simp [s0, hmOffR]
      · intro s _ hs
        have hne : ¬(p.1 = s.1.1 ∧ p.2 = s.1.2) := fun ⟨h1, h2⟩ =>
          hs (Subtype.ext (Prod.ext h1.symm h2.symm))
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ s0) hs
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : p.1 = s.1.1 ∧ p.2 = s.1.2
      · by_cases h2 : q.1 = s.1.1 ∧ q.2 = s.1.2
        · exfalso; apply hpq
          refine ⟨Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm), ?_⟩
          rw [h1.1, h1.2]; exact s.2
        · simp [h2]
      · simp [h1]
  -- Part B: paired anti-correlated product mixture `ρ_pair`
  let idxPair := Equiv.Perm (Fin d) × Fin 4
  let mPair := Fintype.card idxPair
  let ePair : Fin mPair ≃ idxPair := (Fintype.equivFin idxPair).symm
  have hmPair_pos : 0 < mPair := Fintype.card_pos
  let ρPair : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun p q =>
      if p.1 = p.2 ∧ q.1 = q.2 then
        if p.1 = q.1 then ((1 / (2 * (d : ℝ)) : ℝ) : ℂ)
        else -(((1 / (2 * (d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ))
      else if p = q ∧ p.1 ≠ p.2 then
        ((1 / (2 * (d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ)
      else 0
  have hρPair : IsOneWayLOCCPreparable k ρPair := by
    let incl : Fin k → Fin d := fun r => ⟨r.1, lt_of_lt_of_le r.2 hk_le⟩
    let permPairMat : Equiv.Perm (Fin d) → ℂ → Matrix (Fin d) (Fin k) ℂ := fun π ζ a r =>
      pairUnitary d ζ (π.symm a) (incl r)
    let UA : Fin mPair → Matrix (Fin d) (Fin k) ℂ := fun j =>
      permPairMat (ePair j).1 (phase4 (ePair j).2)
    let UB : Fin mPair → Matrix (Fin d) (Fin k) ℂ := fun j =>
      permPairMat (ePair j).1 (-star (phase4 (ePair j).2))
    let lam : Fin mPair → Fin k → ℝ := fun _ r => if r.1 = 0 then 1 else 0
    have hIsoPerm : ∀ (π : Equiv.Perm (Fin d)) (ζ : ℂ), star ζ * ζ = 1 →
        (permPairMat π ζ)ᴴ * permPairMat π ζ = 1 := by
      intro π ζ hζ
      have hU := pairUnitary_isometry hd ζ hζ
      ext r₁ r₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum :
          ∑ a : Fin d, (permPairMat π ζ)ᴴ r₁ a * permPairMat π ζ a r₂ =
          ((pairUnitary d ζ)ᴴ * pairUnitary d ζ) (incl r₁) (incl r₂) := by
        rw [Matrix.mul_apply]
        exact Fintype.sum_equiv π.symm _ _ fun _ => rfl
      rw [hsum, hU, Matrix.one_apply]
      have hinj : incl r₁ = incl r₂ ↔ r₁ = r₂ := by
        constructor
        · intro h; exact Fin.ext (congr_arg (Fin.val : Fin d → ℕ) h)
        · intro h; rw [h]
      simp [hinj]
    have hmix := oneWayLOCC_prepares_schmidt_mixed hk
      (fun _ : Fin mPair => (1 / (mPair : ℝ)))
      (fun _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm_ne : (mPair : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmPair_pos.ne'
        field_simp [hm_ne])
      UA UB
      (fun j => hIsoPerm (ePair j).1 (phase4 (ePair j).2) (star_mul_phase4 _))
      (fun j => hIsoPerm (ePair j).1 (-star (phase4 (ePair j).2)) (by
        rw [star_neg, star_star, neg_mul_neg, phase4_mul_star]))
      lam (fun _ r => by dsimp only [lam]; split_ifs <;> norm_num)
      (fun _ => by
        let r0 : Fin k := ⟨0, hk⟩
        rw [Finset.sum_eq_single r0]
        · simp [lam, r0]
        · intro r _ hr
          have hr' : r.1 ≠ 0 := fun h => hr (Fin.ext h)
          simp [lam, hr']
        · intro hr; exact absurd (Finset.mem_univ r0) hr)
    refine ⟨mPair * k, _, _, hmix.1, ?_⟩
    rw [hmix.2]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, vecOfMat]
    have hmat : ∀ j : Fin mPair, ∀ a b : Fin d,
        (UA j * Matrix.diagonal (fun r => ((Real.sqrt (lam j r) : ℝ) : ℂ)) * (UB j)ᵀ) a b =
        pairUnitary d (phase4 (ePair j).2) ((ePair j).1.symm a) ⟨0, hd_pos⟩ *
          pairUnitary d (-star (phase4 (ePair j).2)) ((ePair j).1.symm b) ⟨0, hd_pos⟩ := by
      intro j a b
      rw [Matrix.mul_apply]
      let r0 : Fin k := ⟨0, hk⟩
      rw [Finset.sum_eq_single r0]
      · rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        simp [UA, UB, permPairMat, lam, r0, incl]
      · intro r _ hr
        have hr' : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        rw [Matrix.mul_diagonal]
        simp [lam, hr']
      · intro hr; exact absurd (Finset.mem_univ r0) hr
    simp_rw [hmat]
    rw [Fintype.sum_equiv ePair _ (fun s : Equiv.Perm (Fin d) × Fin 4 =>
        ((1 / (mPair : ℝ) : ℝ) : ℂ) *
          ((pairUnitary d (phase4 s.2) (s.1.symm p.1) ⟨0, hd_pos⟩ *
              pairUnitary d (-star (phase4 s.2)) (s.1.symm p.2) ⟨0, hd_pos⟩) *
            star (pairUnitary d (phase4 s.2) (s.1.symm q.1) ⟨0, hd_pos⟩ *
              pairUnitary d (-star (phase4 s.2)) (s.1.symm q.2) ⟨0, hd_pos⟩)))
        (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have h4sum := pairUnitary_phase4_sum hd_pos
    have hmPair_card : (mPair : ℝ) = (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * 4 := by
      dsimp only [mPair, idxPair]
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      norm_num
    have hpull :
        ∑ π : Equiv.Perm (Fin d), ∑ c : Fin 4,
          ((1 / (mPair : ℝ) : ℝ) : ℂ) *
            ((pairUnitary d (phase4 c) (π.symm p.1) ⟨0, hd_pos⟩ *
                pairUnitary d (-star (phase4 c)) (π.symm p.2) ⟨0, hd_pos⟩) *
              star (pairUnitary d (phase4 c) (π.symm q.1) ⟨0, hd_pos⟩ *
                pairUnitary d (-star (phase4 c)) (π.symm q.2) ⟨0, hd_pos⟩)) =
        ((1 / 4 : ℝ) : ℂ) *
          (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℝ) : ℂ) *
            ∑ π : Equiv.Perm (Fin d),
              ∑ c : Fin 4,
                (pairUnitary d (phase4 c) (π.symm p.1) ⟨0, hd_pos⟩ *
                  pairUnitary d (-star (phase4 c)) (π.symm p.2) ⟨0, hd_pos⟩) *
                star (pairUnitary d (phase4 c) (π.symm q.1) ⟨0, hd_pos⟩ *
                  pairUnitary d (-star (phase4 c)) (π.symm q.2) ⟨0, hd_pos⟩)) := by
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [hmPair_card]
      ring
    rw [hpull]
    simp_rw [h4sum]
    dsimp only [ρPair]
    by_cases hp12 : p.1 = p.2
    · by_cases hq12 : q.1 = q.2
      · by_cases hpq1 : p.1 = q.1
        · rw [ite_true_of ⟨hp12, hq12⟩, ite_true_of hpq1]
          have hsimp : ∀ π : Equiv.Perm (Fin d),
              (if (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 then (1 : ℂ)
               else if (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 then 1
               else if (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 then -1
               else if (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 then -1
               else if (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 1 then 1
               else if (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 0 then 1
               else 0) =
              (if (π.symm q.1).1 = 0 ∨ (π.symm q.1).1 = 1 then (1 : ℂ) else 0) := fun π => by
            by_cases h0 : (π.symm q.1).1 = 0 <;> by_cases h1 : (π.symm q.1).1 = 1 <;>
              (try omega) <;> simp [h0, h1]
          simp only [← hp12, ← hq12, hpq1]
          simp_rw [hsimp]
          rw [perm_avg_single hd_pos (fun a : Fin d => if a.1 = 0 ∨ a.1 = 1 then (1 : ℂ) else 0)]
          rw [sum_fin_eq_add_zero_one hd _ fun x hx0 hx1 => by simp [hx0, hx1]]
          simp only [true_or, or_true, ↓reduceIte]
          push_cast
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          field_simp [hd_ne]; ring
        · rw [ite_true_of ⟨hp12, hq12⟩, ite_false_of hpq1]
          have hsimp : ∀ π : Equiv.Perm (Fin d),
              (if (π.symm p.1).1 = 0 ∧ (π.symm p.1).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 then (1 : ℂ)
               else if (π.symm p.1).1 = 1 ∧ (π.symm p.1).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 then 1
               else if (π.symm p.1).1 = 0 ∧ (π.symm p.1).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 1 then -1
               else if (π.symm p.1).1 = 1 ∧ (π.symm p.1).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 0 then -1
               else if (π.symm p.1).1 = 0 ∧ (π.symm p.1).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.1).1 = 1 then 1
               else if (π.symm p.1).1 = 1 ∧ (π.symm p.1).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.1).1 = 0 then 1
               else 0) =
              (if ((π.symm p.1).1 = 0 ∧ (π.symm q.1).1 = 1) ∨
                  ((π.symm p.1).1 = 1 ∧ (π.symm q.1).1 = 0) then (-1 : ℂ) else 0) := fun π => by
            have hne : π.symm p.1 ≠ π.symm q.1 := π.symm.injective.ne hpq1
            have hne' : (π.symm p.1).1 ≠ (π.symm q.1).1 := Fin.val_ne_of_ne hne
            by_cases ha0 : (π.symm p.1).1 = 0 <;> by_cases ha1 : (π.symm p.1).1 = 1 <;>
              by_cases hb0 : (π.symm q.1).1 = 0 <;> by_cases hb1 : (π.symm q.1).1 = 1 <;>
              (try omega) <;> simp [ha0, ha1, hb0, hb1]
          simp only [← hp12, ← hq12]
          simp_rw [hsimp]
          rw [perm_avg_pair hd
            (fun a b : Fin d => if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) then (-1 : ℂ) else 0)
            hpq1]
          let i0 : Fin d := ⟨0, by omega⟩
          let i1 : Fin d := ⟨1, by omega⟩
          have hi01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
          have hdouble :
              ∑ a : Fin d, ∑ b : Fin d,
                (if a ≠ b then
                  if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) then (-1 : ℂ) else 0
                else 0) = -2 := by
            rw [sum_fin_eq_add_zero_one hd _ fun a ha0 ha1 =>
              Finset.sum_eq_zero fun b _ => by simp [ha0, ha1]]
            rw [Finset.sum_eq_single i1, Finset.sum_eq_single i0]
            · simp [i0, i1, hi01, hi01.symm]; ring
            · intro b _ hb
              have hb' : b.1 ≠ 0 := fun h => hb (Fin.ext h)
              simp [hb']
            · intro h; exact absurd (Finset.mem_univ i0) h
            · intro b _ hb
              have hb' : b.1 ≠ 1 := fun h => hb (Fin.ext h)
              simp [hb']
            · intro h; exact absurd (Finset.mem_univ i1) h
          rw [hdouble]
          have hd_ne : (d : ℂ) * ((d : ℂ) - 1) ≠ 0 := by
            have hR : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
            exact_mod_cast hR
          push_cast
          field_simp [hd_ne]; ring
      · rw [ite_false_of (fun h => hq12 h.2), ite_false_of (fun h => h.2 hp12)]
        have hzero : ∀ π : Equiv.Perm (Fin d),
            (if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 0 then (1 : ℂ)
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 1 then 1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 1 then -1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 0 then -1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 1 then 1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 0 then 1
             else 0) = 0 := fun π => by
          have hqne : (π.symm q.1).1 ≠ (π.symm q.2).1 :=
            Fin.val_ne_of_ne (π.symm.injective.ne hq12)
          rw [← hp12]
          by_cases ha0 : (π.symm p.1).1 = 0 <;> by_cases ha1 : (π.symm p.1).1 = 1 <;>
            by_cases hc0 : (π.symm q.1).1 = 0 <;> by_cases hc1 : (π.symm q.1).1 = 1 <;>
            by_cases hd0 : (π.symm q.2).1 = 0 <;> by_cases hd1 : (π.symm q.2).1 = 1 <;>
            (try omega) <;> simp [ha0, ha1, hc0, hc1, hd0, hd1]
        simp_rw [hzero]
        simp
    · by_cases hpq : p = q
      · subst hpq
        rw [ite_false_of (fun h => hp12 h.1), ite_true_of ⟨rfl, hp12⟩]
        have hsimp : ∀ π : Equiv.Perm (Fin d),
            (if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 then (1 : ℂ)
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 then 1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 then -1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 then -1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 1 ∧ (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 1 then 1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 0 ∧ (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 0 then 1
             else 0) =
            (if ((π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 1) ∨
                ((π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 0) then (1 : ℂ) else 0) := fun π => by
          have hpne : (π.symm p.1).1 ≠ (π.symm p.2).1 :=
            Fin.val_ne_of_ne (π.symm.injective.ne hp12)
          by_cases ha0 : (π.symm p.1).1 = 0 <;> by_cases ha1 : (π.symm p.1).1 = 1 <;>
            by_cases hb0 : (π.symm p.2).1 = 0 <;> by_cases hb1 : (π.symm p.2).1 = 1 <;>
            (try omega) <;> simp [ha0, ha1, hb0, hb1]
        simp_rw [hsimp]
        rw [perm_avg_pair hd
          (fun a b : Fin d => if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) then (1 : ℂ) else 0)
          hp12]
        let i0 : Fin d := ⟨0, by omega⟩
        let i1 : Fin d := ⟨1, by omega⟩
        have hi01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
        have hdouble :
            ∑ a : Fin d, ∑ b : Fin d,
              (if a ≠ b then
                if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) then (1 : ℂ) else 0
              else 0) = 2 := by
          rw [sum_fin_eq_add_zero_one hd _ fun a ha0 ha1 =>
            Finset.sum_eq_zero fun b _ => by simp [ha0, ha1]]
          rw [Finset.sum_eq_single i1, Finset.sum_eq_single i0]
          · simp [i0, i1, hi01, hi01.symm]; ring
          · intro b _ hb
            have hb' : b.1 ≠ 0 := fun h => hb (Fin.ext h)
            simp [hb']
          · intro h; exact absurd (Finset.mem_univ i0) h
          · intro b _ hb
            have hb' : b.1 ≠ 1 := fun h => hb (Fin.ext h)
            simp [hb']
          · intro h; exact absurd (Finset.mem_univ i1) h
        rw [hdouble]
        have hd_ne : (d : ℂ) * ((d : ℂ) - 1) ≠ 0 := by
          have hR : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
          exact_mod_cast hR
        push_cast
        field_simp [hd_ne]; ring
      · rw [ite_false_of (fun h => hp12 h.1), ite_false_of (fun h => hpq h.1)]
        have hzero : ∀ π : Equiv.Perm (Fin d),
            (if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 0 then (1 : ℂ)
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 1 then 1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 1 then -1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 0 then -1
             else if (π.symm p.1).1 = 0 ∧ (π.symm p.2).1 = 1 ∧ (π.symm q.1).1 = 0 ∧ (π.symm q.2).1 = 1 then 1
             else if (π.symm p.1).1 = 1 ∧ (π.symm p.2).1 = 0 ∧ (π.symm q.1).1 = 1 ∧ (π.symm q.2).1 = 0 then 1
             else 0) = 0 := fun π => by
          have hpne : (π.symm p.1).1 ≠ (π.symm p.2).1 :=
            Fin.val_ne_of_ne (π.symm.injective.ne hp12)
          have hne_pair : ¬((π.symm p.1).1 = (π.symm q.1).1 ∧ (π.symm p.2).1 = (π.symm q.2).1) := by
            intro ⟨h1, h2⟩
            apply hpq
            exact Prod.ext (π.symm.injective (Fin.ext h1)) (π.symm.injective (Fin.ext h2))
          by_cases ha0 : (π.symm p.1).1 = 0 <;> by_cases ha1 : (π.symm p.1).1 = 1 <;>
            by_cases hb0 : (π.symm p.2).1 = 0 <;> by_cases hb1 : (π.symm p.2).1 = 1 <;>
            by_cases hc0 : (π.symm q.1).1 = 0 <;> by_cases hc1 : (π.symm q.1).1 = 1 <;>
            by_cases hd0 : (π.symm q.2).1 = 0 <;> by_cases hd1 : (π.symm q.2).1 = 1 <;>
            (try omega) <;>
            simp [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
        simp_rw [hzero]
        simp
  -- Part C: Combine `isoState d 0 = (2/(d+1)) • ρPair + ((d-1)/(d+1)) • σOff`
  have ht0 : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
  have ht1 : ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hconv := oneWayLOCC_convex hρPair hσOff ht0 ht1
  have heq :
      ((1 - ((d : ℝ) - 1) / ((d : ℝ) + 1) : ℝ) : ℂ) • ρPair +
        ((((d : ℝ) - 1) / ((d : ℝ) + 1) : ℝ) : ℂ) • σOff =
      isoState d 0 := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hdp1 : (d : ℂ) + 1 ≠ 0 := by
      have : (d : ℝ) + 1 ≠ 0 := by linarith
      exact_mod_cast this
    have hdm1 : (d : ℂ) - 1 ≠ 0 := by
      have : (d : ℝ) - 1 ≠ 0 := by linarith
      exact_mod_cast this
    have hd2m1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
      have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      exact_mod_cast this
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, isoState, bellProj, bellVec,
      Matrix.sub_apply, Matrix.one_apply]
    dsimp only [ρPair, σOff]
    by_cases hp12 : p.1 = p.2
    · by_cases hq12 : q.1 = q.2
      · by_cases hpq : p = q
        · subst hpq
          rw [ite_true_of ⟨hp12, hp12⟩, ite_true_of rfl, ite_false_of (fun h => h.2 hp12),
            ite_true_of rfl, ite_true_of hp12]
          simp only [star_one]
          push_cast; field_simp [hd_ne, hdp1, hd2m1]; ring
        · have hpq1 : p.1 ≠ q.1 := fun h =>
            hpq (Prod.ext h (hp12.symm.trans (h.trans hq12)))
          rw [ite_true_of ⟨hp12, hq12⟩, ite_false_of hpq1, ite_false_of (fun h => hpq h.1),
            ite_false_of hpq, ite_true_of hp12, ite_true_of hq12]
          simp only [star_one]
          push_cast; field_simp [hd_ne, hdp1, hdm1, hd2m1]; ring
      · have hpq : p ≠ q := fun h => hq12 (h ▸ hp12)
        rw [ite_false_of (fun h => hq12 h.2), ite_false_of (fun h => hpq h.1),
          ite_false_of (fun h => hpq h.1), ite_false_of hpq, ite_true_of hp12, ite_false_of hq12]
        simp
    · by_cases hpq : p = q
      · subst hpq
        rw [ite_false_of (fun h => hp12 h.1), ite_true_of ⟨rfl, hp12⟩, ite_true_of ⟨rfl, hp12⟩,
          ite_true_of rfl, ite_false_of hp12]
        push_cast; field_simp [hd_ne, hdp1, hdm1, hd2m1]; ring
      · rw [ite_false_of (fun h => hp12 h.1), ite_false_of (fun h => hpq h.1),
          ite_false_of (fun h => hpq h.1), ite_false_of hpq, ite_false_of hp12]
        simp
  rwa [heq] at hconv

/-- Exact uniform permutation average of `k`-subset maximally entangled pure states `ρ_sub(d, k)`. -/
noncomputable def rhoSub (d k : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then
      if p.1 = q.1 then ((1 / (d : ℝ) : ℝ) : ℂ)
      else (((k : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ)
    else 0

/-- 8. Constructive 1-way LOCC preparation of `rhoSub d k` from `bellProj k`
for all `2 ≤ d` and `1 ≤ k ≤ d`. -/
theorem oneWayLOCC_prepares_rhoSub {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d) :
    IsOneWayLOCCPreparable k (rhoSub d k) := by
  have hd_pos : 0 < d := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let m := Fintype.card (Equiv.Perm (Fin d))
  let e : Fin m ≃ Equiv.Perm (Fin d) := (Fintype.equivFin (Equiv.Perm (Fin d))).symm
  have hm_pos : 0 < m := Fintype.card_pos
  let incl : Fin k → Fin d := fun r => ⟨r.1, lt_of_lt_of_le r.2 hk_le⟩
  let UA : Fin m → Matrix (Fin d) (Fin k) ℂ := fun j a r =>
    if a = (e j) (incl r) then 1 else 0
  let lam : Fin m → Fin k → ℝ := fun _ _ => 1 / (k : ℝ)
  have hIso : ∀ j : Fin m, (UA j)ᴴ * UA j = 1 := by
    intro j
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((e j) (incl r₁))]
    · rw [Matrix.conjTranspose_apply]
      dsimp only [UA]
      have hinj : (e j) (incl r₁) = (e j) (incl r₂) ↔ r₁ = r₂ := by
        constructor
        · intro h
          have h' : (incl r₁).1 = (incl r₂).1 := congr_arg Fin.val ((e j).injective h)
          exact Fin.ext h'
        · intro h; rw [h]
      simp [hinj]
    · intro a _ ha
      rw [Matrix.conjTranspose_apply]
      dsimp only [UA]
      simp [ha]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hmix := oneWayLOCC_prepares_schmidt_mixed hk
    (fun _ : Fin m => (1 / (m : ℝ)))
    (fun _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne])
    UA UA hIso hIso lam (fun _ _ => by positivity)
    (by
      intro _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_ne : (k : ℝ) ≠ 0 := hkR_pos.ne'
      field_simp [hk_ne])
  refine ⟨m * k, _, _, hmix.1, ?_⟩
  rw [hmix.2]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, vecOfMat]
  have hmat : ∀ j : Fin m, ∀ a b : Fin d,
      (UA j * Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ)) * (UA j)ᵀ) a b =
      if a = b ∧ ((e j).symm a).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0 := by
    intro j a b
    rw [Matrix.mul_apply]
    by_cases hlt : ((e j).symm a).1 < k
    · let r0 : Fin k := ⟨((e j).symm a).1, hlt⟩
      have hr0_eq : (e j) (incl r0) = a := by
        have : incl r0 = (e j).symm a := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single r0]
      · rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        simp only [UA, hr0_eq, ↓reduceIte, one_mul, hlt, and_true]
        by_cases hab : a = b
        · subst hab; simp
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
      · intro r _ hr
        have hne : a ≠ (e j) (incl r) := by
          intro h
          apply hr
          apply Fin.ext
          have h1 : (e j).symm a = incl r := by
            rw [h, Equiv.symm_apply_apply]
          have h2 : ((e j).symm a).1 = (incl r).1 := congr_arg Fin.val h1
          exact h2.symm
        rw [Matrix.mul_diagonal]
        simp [UA, hne]
      · intro hr; exact absurd (Finset.mem_univ r0) hr
    · simp only [hlt, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : a ≠ (e j) (incl r) := by
        intro h
        apply hlt
        have h1 : (e j).symm a = incl r := by rw [h, Equiv.symm_apply_apply]
        rw [h1]
        exact r.2
      rw [Matrix.mul_diagonal]
      simp [UA, hne]
  dsimp only [lam]
  simp_rw [hmat]
  rw [Fintype.sum_equiv e _ (fun π : Equiv.Perm (Fin d) =>
      ((1 / (m : ℝ) : ℝ) : ℂ) *
        ((if p.1 = p.2 ∧ (π.symm p.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) *
          star (if q.1 = q.2 ∧ (π.symm q.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0)))
      (fun _ => rfl)]
  rw [← Finset.mul_sum]
  dsimp only [rhoSub]
  have hsq : ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) * star ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) =
      ((1 / (k : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg zero_le_one hkR_pos.le)]
  by_cases hdiag : p.1 = p.2 ∧ q.1 = q.2
  · by_cases hpq1 : p.1 = q.1
    · rw [ite_true_of hdiag, ite_true_of hpq1]
      have hterm : ∀ π : Equiv.Perm (Fin d),
          (if p.1 = p.2 ∧ (π.symm p.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) *
            star (if q.1 = q.2 ∧ (π.symm q.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) =
          if (π.symm q.1).1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := fun π => by
        by_cases hlt : (π.symm q.1).1 < k
        · have hlt' : (π.symm p.1).1 < k := by rwa [hpq1]
          rw [ite_true_of ⟨hdiag.1, hlt'⟩, ite_true_of ⟨hdiag.2, hlt⟩, ite_true_of hlt]
          exact hsq
        · have hlt' : ¬(π.symm p.1).1 < k := by rwa [hpq1]
          rw [ite_false_of (fun h => hlt' h.2), ite_false_of (fun h => hlt h.2), ite_false_of hlt]
          simp
      simp_rw [hterm]
      rw [perm_avg_single hd_pos (fun a : Fin d => if a.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0)]
      have hsumk : ∑ a : Fin d, (if a.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => if n < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) d]
        have hsub : (Finset.range d).filter (· < k) = Finset.range k := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        push_cast; field_simp [hk_ne]
      rw [hsumk, mul_one]
    · rw [ite_true_of hdiag, ite_false_of hpq1]
      have hterm : ∀ π : Equiv.Perm (Fin d),
          (if p.1 = p.2 ∧ (π.symm p.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) *
            star (if q.1 = q.2 ∧ (π.symm q.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) =
          if (π.symm p.1).1 < k ∧ (π.symm q.1).1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := fun π => by
        by_cases hp : (π.symm p.1).1 < k
        · by_cases hq : (π.symm q.1).1 < k
          · rw [ite_true_of ⟨hdiag.1, hp⟩, ite_true_of ⟨hdiag.2, hq⟩, ite_true_of ⟨hp, hq⟩]
            exact hsq
          · rw [ite_true_of ⟨hdiag.1, hp⟩, ite_false_of (fun h => hq h.2),
              ite_false_of (fun h => hq h.2)]
            simp
        · rw [ite_false_of (fun h => hp h.2), zero_mul, ite_false_of (fun h => hp h.1)]
      simp_rw [hterm]
      rw [perm_avg_pair hd
        (fun a b : Fin d => if a.1 < k ∧ b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0)
        hpq1]
      have hdouble :
          ∑ a : Fin d, ∑ b : Fin d,
            (if a ≠ b then if a.1 < k ∧ b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) =
          ((k : ℂ) - 1) := by
        have hinner : ∀ a : Fin d,
            ∑ b : Fin d,
              (if a ≠ b then if a.1 < k ∧ b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) =
            if a.1 < k then ((k : ℂ) - 1) * ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := by
          intro a
          by_cases ha : a.1 < k
          · simp only [ha, true_and, ↓reduceIte]
            have hsum_all : ∑ b : Fin d, (if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) =
                (k : ℂ) * ((1 / (k : ℝ) : ℝ) : ℂ) := by
              rw [Fin.sum_univ_eq_sum_range (fun n => if n < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) d]
              have hsub : (Finset.range d).filter (· < k) = Finset.range k := by
                ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hsplit :
                ∑ b : Fin d, (if a ≠ b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) +
                ((1 / (k : ℝ) : ℝ) : ℂ) =
                ∑ b : Fin d, (if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) := by
              have hdiag_term : ∑ b : Fin d, (if a = b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) =
                  ((1 / (k : ℝ) : ℝ) : ℂ) := by
                rw [Finset.sum_eq_single a]
                · simp [ha]
                · intro b _ hb; simp [hb.symm]
                · intro h; exact absurd (Finset.mem_univ a) h
              calc
                ∑ b : Fin d, (if a ≠ b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) +
                    ((1 / (k : ℝ) : ℝ) : ℂ)
                    = ∑ b : Fin d, (if a ≠ b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) +
                      ∑ b : Fin d, (if a = b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) := by
                        rw [hdiag_term]
                _ = ∑ b : Fin d,
                      ((if a ≠ b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0) +
                       (if a = b then if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 else 0)) :=
                      Finset.sum_add_distrib.symm
                _ = ∑ b : Fin d, (if b.1 < k then ((1 / (k : ℝ) : ℝ) : ℂ) else 0) := by
                      refine Finset.sum_congr rfl fun b _ => ?_
                      by_cases hab : a = b
                      · rw [ite_false_of (not_not.mpr hab), ite_true_of hab, zero_add]
                      · rw [ite_true_of hab, ite_false_of hab, add_zero]
            rw [hsum_all] at hsplit
            linear_combination hsplit
          · simp only [ha, false_and, ↓reduceIte, ite_self, Finset.sum_const_zero]
        simp_rw [hinner]
        rw [Fin.sum_univ_eq_sum_range
          (fun n => if n < k then ((k : ℂ) - 1) * ((1 / (k : ℝ) : ℝ) : ℂ) else 0) d]
        have hsub : (Finset.range d).filter (· < k) = Finset.range k := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        push_cast; field_simp [hk_ne]
      rw [hdouble]
      have hd_ne : (d : ℂ) * ((d : ℂ) - 1) ≠ 0 := by
        have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hR : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
        exact_mod_cast hR
      push_cast; field_simp [hd_ne]
  · simp only [hdiag, ↓reduceIte]
    have hzero : ∀ π : Equiv.Perm (Fin d),
        (if p.1 = p.2 ∧ (π.symm p.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) *
          star (if q.1 = q.2 ∧ (π.symm q.1).1 < k then ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ) else 0) = 0 := by
      intro π
      by_cases hp : p.1 = p.2
      · have hq : q.1 ≠ q.2 := fun h => hdiag ⟨hp, h⟩
        simp [hq]
      · simp [hp]
    simp_rw [hzero]
    simp

/-- Exact uniform permutation + 4-phase average of the rank-`k` DFT seed `ρ_DFT(d, k)`. -/
noncomputable def rhoDFT (d k : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then
      (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ)
    else if p = q ∧ p.1 ≠ p.2 then
      ((((d : ℝ) - (k : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) : ℝ) : ℂ)
    else 0

/-- 9. Constructive 1-way LOCC preparation of `rhoDFT d k` from `bellProj k`
for all `2 ≤ d` and `1 ≤ k ≤ d`. -/
theorem oneWayLOCC_prepares_rhoDFT {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d) :
    IsOneWayLOCCPreparable k (rhoDFT d k) := by
  have hd_pos : 0 < d := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hseed := dftSeed_properties hk hk_le
  let idx := Equiv.Perm (Fin d) × (Fin d → Fin 4)
  let m := Fintype.card idx
  let e : Fin m ≃ idx := (Fintype.equivFin idx).symm
  have hm_pos : 0 < m := Fintype.card_pos
  let UA : Fin m → Matrix (Fin d) (Fin k) ℂ := fun j a r =>
    phase4 ((e j).2 a) * dftIsoA d k ((e j).1.symm a) r
  let UB : Fin m → Matrix (Fin d) (Fin k) ℂ := fun j b r =>
    star (phase4 ((e j).2 b)) * dftIsoB d k ((e j).1.symm b) r
  let lam : Fin m → Fin k → ℝ := fun _ _ => 1 / (k : ℝ)
  have hIsoA : ∀ j : Fin m, (UA j)ᴴ * UA j = 1 := by
    intro j
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ a : Fin d,
        (UA j)ᴴ r₁ a * UA j a r₂ =
        (dftIsoA d k)ᴴ r₁ ((e j).1.symm a) * dftIsoA d k ((e j).1.symm a) r₂ := fun a => by
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      dsimp only [UA]
      rw [star_mul]
      calc
        star (dftIsoA d k ((e j).1.symm a) r₁) * star (phase4 ((e j).2 a)) *
            (phase4 ((e j).2 a) * dftIsoA d k ((e j).1.symm a) r₂)
            = star (dftIsoA d k ((e j).1.symm a) r₁) *
              (star (phase4 ((e j).2 a)) * phase4 ((e j).2 a)) *
              dftIsoA d k ((e j).1.symm a) r₂ := by ring
        _ = _ := by rw [star_mul_phase4, mul_one]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (e j).1.symm _
      (fun a => (dftIsoA d k)ᴴ r₁ a * dftIsoA d k a r₂) (fun _ => rfl)]
    rw [← Matrix.mul_apply, hseed.1, Matrix.one_apply]
  have hIsoB : ∀ j : Fin m, (UB j)ᴴ * UB j = 1 := by
    intro j
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ b : Fin d,
        (UB j)ᴴ r₁ b * UB j b r₂ =
        (dftIsoB d k)ᴴ r₁ ((e j).1.symm b) * dftIsoB d k ((e j).1.symm b) r₂ := fun b => by
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      dsimp only [UB]
      rw [star_mul, star_star]
      calc
        star (dftIsoB d k ((e j).1.symm b) r₁) * phase4 ((e j).2 b) *
            (star (phase4 ((e j).2 b)) * dftIsoB d k ((e j).1.symm b) r₂)
            = star (dftIsoB d k ((e j).1.symm b) r₁) *
              (phase4 ((e j).2 b) * star (phase4 ((e j).2 b))) *
              dftIsoB d k ((e j).1.symm b) r₂ := by ring
        _ = _ := by rw [phase4_mul_star, mul_one]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (e j).1.symm _
      (fun b => (dftIsoB d k)ᴴ r₁ b * dftIsoB d k b r₂) (fun _ => rfl)]
    rw [← Matrix.mul_apply, hseed.2.1, Matrix.one_apply]
  have hmix := oneWayLOCC_prepares_schmidt_mixed hk
    (fun _ : Fin m => (1 / (m : ℝ)))
    (fun _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne])
    UA UB hIsoA hIsoB lam (fun _ _ => by positivity)
    (by
      intro _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_ne : (k : ℝ) ≠ 0 := hkR_pos.ne'
      field_simp [hk_ne])
  refine ⟨m * k, _, _, hmix.1, ?_⟩
  rw [hmix.2]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, vecOfMat]
  have hmat : ∀ j : Fin m, ∀ a b : Fin d,
      (UA j * Matrix.diagonal (fun _ : Fin k => ((Real.sqrt (1 / (k : ℝ)) : ℝ) : ℂ)) * (UB j)ᵀ) a b =
      phase4 ((e j).2 a) * star (phase4 ((e j).2 b)) *
        dftSeed d k ((e j).1.symm a) ((e j).1.symm b) := by
    intro j a b
    unfold dftSeed
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.transpose_apply]
    dsimp only [UA, UB]
    ring
  dsimp only [lam]
  simp_rw [hmat]
  rw [Fintype.sum_equiv e _ (fun x : Equiv.Perm (Fin d) × (Fin d → Fin 4) =>
      ((1 / (m : ℝ) : ℝ) : ℂ) *
        ((phase4 (x.2 p.1) * star (phase4 (x.2 p.2)) *
            dftSeed d k (x.1.symm p.1) (x.1.symm p.2)) *
          star (phase4 (x.2 q.1) * star (phase4 (x.2 q.2)) *
            dftSeed d k (x.1.symm q.1) (x.1.symm q.2)))) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hsplit_inner : ∀ π : Equiv.Perm (Fin d),
      ∑ s : Fin d → Fin 4,
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          ((phase4 (s p.1) * star (phase4 (s p.2)) *
              dftSeed d k (π.symm p.1) (π.symm p.2)) *
            star (phase4 (s q.1) * star (phase4 (s q.2)) *
              dftSeed d k (π.symm q.1) (π.symm q.2))) =
      ((1 / (m : ℝ) : ℝ) : ℂ) *
        (dftSeed d k (π.symm p.1) (π.symm p.2) *
          star (dftSeed d k (π.symm q.1) (π.symm q.2))) *
        (∑ s : Fin d → Fin 4,
          phase4 (s p.1) * star (phase4 (s p.2)) *
            star (phase4 (s q.1)) * phase4 (s q.2)) := by
    intro π
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [star_mul, star_star]
    ring
  simp_rw [hsplit_inner, phase4_quad_sum]
  have hm_card : (m : ℂ) = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) * (4 : ℂ) ^ d := by
    dsimp only [m, idx]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have h4ne : ((4 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  dsimp only [rhoDFT]
  by_cases hdiag : p.1 = p.2 ∧ q.1 = q.2
  · have h4 : (if (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) then (4 : ℂ) ^ d else 0) =
        (4 : ℂ) ^ d := by simp [hdiag]
    have hrhs : (if p.1 = p.2 ∧ q.1 = q.2 then (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ)
        else if p = q ∧ p.1 ≠ p.2 then ((((d : ℝ) - (k : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) : ℝ) : ℂ)
        else 0) = (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by simp [hdiag]
    rw [h4, hrhs]
    have hcoeff : ∀ π : Equiv.Perm (Fin d),
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          (dftSeed d k (π.symm p.1) (π.symm p.2) *
            star (dftSeed d k (π.symm q.1) (π.symm q.2))) * (4 : ℂ) ^ d =
        (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℝ) : ℂ)) *
          (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
      intro π
      rw [← hdiag.1, ← hdiag.2, hseed.2.2.2.1, hseed.2.2.2.1]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (k : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (k : ℝ) / (d : ℝ) : ℝ) : ℂ) = (((k : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [div_mul_div_comm, Real.mul_self_sqrt hkR_pos.le, sq]
      rw [hsq]
      push_cast
      rw [hm_card]
      field_simp [h4ne, hcard_ne]
    simp_rw [hcoeff]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; field_simp [hcard_ne]
  · by_cases hpq : p = q ∧ p.1 ≠ p.2
    · rcases hpq with ⟨rfl, hpne⟩
      have h4 : (if (p.1 = p.2 ∧ p.1 = p.2) ∨ (p.1 = p.1 ∧ p.2 = p.2) then (4 : ℂ) ^ d else 0) =
          (4 : ℂ) ^ d := by simp
      have hrhs : (if p.1 = p.2 ∧ p.1 = p.2 then (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ)
          else if p = p ∧ p.1 ≠ p.2 then ((((d : ℝ) - (k : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) : ℝ) : ℂ)
          else 0) = ((((d : ℝ) - (k : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) : ℝ) : ℂ) := by
        simp [hpne]
      rw [h4, hrhs]
      have hpull :
          ∑ π : Equiv.Perm (Fin d),
            ((1 / (m : ℝ) : ℝ) : ℂ) *
              (dftSeed d k (π.symm p.1) (π.symm p.2) *
                star (dftSeed d k (π.symm p.1) (π.symm p.2))) * (4 : ℂ) ^ d =
          (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℝ) : ℂ)) *
            ∑ π : Equiv.Perm (Fin d),
              ((‖dftSeed d k (π.symm p.1) (π.symm p.2)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        have hnorm : dftSeed d k (π.symm p.1) (π.symm p.2) *
            star (dftSeed d k (π.symm p.1) (π.symm p.2)) =
            ((‖dftSeed d k (π.symm p.1) (π.symm p.2)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hnorm]
        push_cast
        rw [hm_card]
        field_simp [h4ne, hcard_ne]
      rw [hpull, perm_avg_pair hd (fun a b : Fin d => ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ)) hpne]
      have hoff_sum :
          ∑ a : Fin d, ∑ b : Fin d,
            (if a ≠ b then ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) else 0) =
          (((1 - (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
        have hsplit :
            ∑ a : Fin d, ∑ b : Fin d,
              (if a ≠ b then ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) else 0) +
            ∑ a : Fin d, ∑ b : Fin d,
              (if a = b then ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) else 0) =
            ∑ a : Fin d, ∑ b : Fin d, ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b <;> simp [hab]
        have htot : ∑ a : Fin d, ∑ b : Fin d, ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
          exact_mod_cast hseed.2.2.2.2
        have hdiag_sum :
            ∑ a : Fin d, ∑ b : Fin d,
              (if a = b then ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) else 0) =
            (((k : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
          have hinner : ∀ a : Fin d,
              ∑ b : Fin d, (if a = b then ((‖dftSeed d k a b‖ ^ 2 : ℝ) : ℂ) else 0) =
              (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := fun a => by
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, hseed.2.2.2.1, Complex.norm_real, Real.norm_eq_abs,
                sq_abs, div_pow, Real.sq_sqrt hkR_pos.le]
            · intro b _ hb; simp [hb.symm]
            · intro h; exact absurd (Finset.mem_univ a) h
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          push_cast; field_simp [hd_ne]
        rw [htot, hdiag_sum] at hsplit
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination hsplit
      rw [hoff_sum]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hdm1 : (d : ℂ) - 1 ≠ 0 := by
        have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have : (d : ℝ) - 1 ≠ 0 := by linarith
        exact_mod_cast this
      push_cast; field_simp [hd_ne, hdm1]
    · have hcond : ¬(p.1 = q.1 ∧ p.2 = q.2) := by
        intro ⟨h1, h2⟩
        have hpq_eq : p = q := Prod.ext h1 h2
        subst hpq_eq
        by_cases hp12 : p.1 = p.2
        · exact hdiag ⟨hp12, hp12⟩
        · exact hpq ⟨rfl, hp12⟩
      have h4 : (if (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) then (4 : ℂ) ^ d else 0) =
          0 := by simp [hdiag, hcond]
      have hrhs : (if p.1 = p.2 ∧ q.1 = q.2 then (((k : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ)
          else if p = q ∧ p.1 ≠ p.2 then ((((d : ℝ) - (k : ℝ)) / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) : ℝ) : ℂ)
          else 0) = 0 := by simp [hdiag, hpq]
      rw [h4, hrhs]
      simp

/-- 10. Exact convex decomposition of grid isotropic states `isoState d (k / d)`
into `rhoDFT d k` and `rhoSub d k` for all `2 ≤ d` and `1 ≤ k ≤ d`. -/
theorem isoState_grid_eq_convex {d k : ℕ} (hd : 2 ≤ d) :
    (((d : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ) • rhoDFT d k +
      ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) • rhoSub d k =
    isoState d ((k : ℝ) / (d : ℝ)) := by
  have hd_pos : 0 < d := by omega
  have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdp1 : (d : ℂ) + 1 ≠ 0 := by
    have : (d : ℝ) + 1 ≠ 0 := by linarith
    exact_mod_cast this
  have hdm1 : (d : ℂ) - 1 ≠ 0 := by
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast this
  have hd2m1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast this
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    isoState, bellProj, bellVec, Matrix.sub_apply, Matrix.one_apply]
  dsimp only [rhoDFT, rhoSub]
  by_cases hp12 : p.1 = p.2
  · by_cases hq12 : q.1 = q.2
    · by_cases hpq : p = q
      · subst hpq
        rw [ite_true_of ⟨hp12, hp12⟩, ite_true_of ⟨hp12, hp12⟩, ite_true_of rfl, ite_true_of rfl,
          ite_true_of hp12]
        simp only [star_one]
        push_cast; field_simp [hd_ne, hdp1, hd2m1]; ring
      · have hpq1 : p.1 ≠ q.1 := fun h =>
          hpq (Prod.ext h (hp12.symm.trans (h.trans hq12)))
        rw [ite_true_of ⟨hp12, hq12⟩, ite_true_of ⟨hp12, hq12⟩, ite_false_of hpq1,
          ite_false_of hpq, ite_true_of hp12, ite_true_of hq12]
        simp only [star_one]
        push_cast; field_simp [hd_ne, hdp1, hdm1, hd2m1]; ring
    · have hpq : p ≠ q := fun h => hq12 (h ▸ hp12)
      rw [ite_false_of (fun h => hq12 h.2), ite_false_of (fun h => hpq h.1),
        ite_false_of (fun h => hq12 h.2), ite_false_of hpq, ite_true_of hp12, ite_false_of hq12]
      simp
  · by_cases hpq : p = q
    · subst hpq
      rw [ite_false_of (fun h => hp12 h.1), ite_true_of ⟨rfl, hp12⟩,
        ite_false_of (fun h => hp12 h.1), ite_true_of rfl, ite_false_of hp12]
      push_cast; field_simp [hd_ne, hdp1, hdm1, hd2m1]; ring
    · rw [ite_false_of (fun h => hp12 h.1), ite_false_of (fun h => hpq h.1),
        ite_false_of (fun h => hp12 h.1), ite_false_of hpq, ite_false_of hp12]
      simp

/-- 11. Constructive 1-way LOCC preparation of grid isotropic states `isoState d (k / d)`
from `bellProj k` for all `2 ≤ d` and `1 ≤ k ≤ d`. -/
theorem oneWayLOCC_prepares_isoState_grid {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d) :
    IsOneWayLOCCPreparable k (isoState d ((k : ℝ) / (d : ℝ))) := by
  have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht0 : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
  have ht1 : 1 / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hconv := oneWayLOCC_convex
    (oneWayLOCC_prepares_rhoDFT hd hk hk_le)
    (oneWayLOCC_prepares_rhoSub hd hk hk_le) ht0 ht1
  have h1mt : (1 - 1 / ((d : ℝ) + 1) : ℝ) = (d : ℝ) / ((d : ℝ) + 1) := by
    have hdp1 : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hdp1]; ring
  rw [h1mt, isoState_grid_eq_convex hd] at hconv
  exact hconv

/-- Helper: `isoState d` is affine in `F`. -/
private lemma isoState_affine (d : ℕ) (F₁ F₂ t : ℝ) :
    ((1 - t : ℝ) : ℂ) • isoState d F₁ + (t : ℂ) • isoState d F₂ =
    isoState d ((1 - t) * F₁ + t * F₂) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, isoState, Matrix.sub_apply]
  push_cast; ring

/-- 12. Unconditional 1-way LOCC achievability for ALL isotropic states:
for `2 ≤ d`, `0 ≤ F`, `1 ≤ k ≤ d`, if `d * F ≤ k`, then `isoState d F` is
preparable from `bellProj k` by an explicit 1-way LOCC protocol. -/
theorem oneWayLOCC_prepares_isoState {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d)
    {F : ℝ} (hF0 : 0 ≤ F) (hF_le : (d : ℝ) * F ≤ (k : ℝ)) :
    IsOneWayLOCCPreparable k (isoState d F) := by
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let t : ℝ := (d : ℝ) * F / (k : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hdR_pos.le hF0) hkR_pos.le
  have ht1 : t ≤ 1 := (div_le_one hkR_pos).mpr hF_le
  have hconv := oneWayLOCC_convex
    (oneWayLOCC_prepares_isoState_zero hd hk hk_le)
    (oneWayLOCC_prepares_isoState_grid hd hk hk_le) ht0 ht1
  rw [isoState_affine] at hconv
  have hF_eq : (1 - t) * 0 + t * ((k : ℝ) / (d : ℝ)) = F := by
    dsimp only [t]
    field_simp [hdR_pos.ne', hkR_pos.ne']; ring
  rwa [hF_eq] at hconv

/-- 13. Unconditional isotropic Schmidt-number achievability:
for `2 ≤ d`, `0 ≤ F`, `1 ≤ k ≤ d`, if `d * F ≤ k`, then `IsSchmidtNumberLe k (isoState d F)`. -/
theorem isoState_isSchmidtNumberLe_of_le {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d)
    {F : ℝ} (hF0 : 0 ≤ F) (hF_le : (d : ℝ) * F ≤ (k : ℝ)) :
    IsSchmidtNumberLe k (isoState d F) := by
  rcases oneWayLOCC_prepares_isoState hd hk hk_le hF0 hF_le with ⟨m, M, W, _, hprep⟩
  rw [← hprep]
  exact isSchmidtNumberLe_rect_sep_kraus M W (bellProj_isSchmidtNumberLe k hk)

/-- 14. Unconditional Terhal–Horodecki (2000) Theorem:
for all `2 ≤ d`, `0 ≤ F`, and `1 ≤ k ≤ d`,
`IsSchmidtNumberLe k (isoState d F) ↔ d * F ≤ k`. -/
theorem terhal_horodecki_exact_iff {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d)
    {F : ℝ} (hF0 : 0 ≤ F) :
    IsSchmidtNumberLe k (isoState d F) ↔ (d : ℝ) * F ≤ (k : ℝ) :=
  ⟨unconditional_isoState_schmidt_lower_bound d k hd F,
    isoState_isSchmidtNumberLe_of_le hd hk hk_le hF0⟩

/-- 15. Unconditional single-copy operational equivalence (Main Paper Theorem 1):
for all `2 ≤ d`, `0 ≤ F`, and `1 ≤ k ≤ d`, 1-way LOCC preparability from `bellProj k`,
separable-channel preparability from `bellProj k`, Schmidt number `≤ k`, and the
algebraic threshold `d * F ≤ k` are all unconditionally equivalent. -/
theorem exact_one_shot_isotropic_entanglement_cost_iff {d k : ℕ}
    (hd : 2 ≤ d) (hk : 0 < k) (hk_le : k ≤ d) {F : ℝ} (hF0 : 0 ≤ F) :
    (IsOneWayLOCCPreparable k (isoState d F) ↔ (d : ℝ) * F ≤ (k : ℝ)) ∧
    (IsSepPreparable k (isoState d F) ↔ (d : ℝ) * F ≤ (k : ℝ)) ∧
    (IsOneWayLOCCPreparable k (isoState d F) ↔ IsSchmidtNumberLe k (isoState d F)) := by
  have h1 : IsOneWayLOCCPreparable k (isoState d F) ↔ (d : ℝ) * F ≤ (k : ℝ) :=
    ⟨fun ⟨_, M, W, _, hprep⟩ => unconditional_locc_isoState_converse d k hd hk F M W hprep,
      oneWayLOCC_prepares_isoState hd hk hk_le hF0⟩
  have h2 : IsSepPreparable k (isoState d F) ↔ (d : ℝ) * F ≤ (k : ℝ) :=
    ⟨fun ⟨_, A, B, hprep⟩ => unconditional_locc_isoState_converse d k hd hk F A B hprep,
      fun hle => by
        rcases oneWayLOCC_prepares_isoState hd hk hk_le hF0 hle with ⟨m, M, W, _, hprep⟩
        exact ⟨m, M, W, hprep⟩⟩
  have h3 : IsOneWayLOCCPreparable k (isoState d F) ↔ IsSchmidtNumberLe k (isoState d F) :=
    h1.trans (terhal_horodecki_exact_iff hd hk hk_le hF0).symm
  exact ⟨h1, h2, h3⟩

end IsotropicZeroErrorSchmidt.TerhalHorodeckiExact

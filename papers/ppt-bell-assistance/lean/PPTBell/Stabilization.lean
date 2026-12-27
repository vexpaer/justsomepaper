/-
  PPTBell/Stabilization.lean

  Formalizes the algebraic and convex-duality core of Theorems 2 (`thm:stab`) and 3
  (`thm:quadratic`) of "The exact effect of a Bell ancilla on PPT relative entropy":
  1. `BipartiteInnerProductSpace K H` extending `BipartiteOperatorSpace K H` with a
     symmetric `pt`-self-adjoint inner product `ip` and identity `idOp`.
  2. Dual support inequality for `K_ε`: for `(P, Q, C) ∈ D`,
     `ip G X ≤ Tr(S) - ip C S ≤ 1 - ε · ip C X` (`dual_support_bound`).
  3. Exact Rains stabilization criterion (`rains_stabilization_iff`) and strict
     monotonicity mixture feasibility (`strict_monotonicity_mixture_feasible`).
  4. Theorem 3 algebraic core:
     - 3×3 block kernel-cancellation construction `Y^Γ` from `W = V^Γ` (`block3_kernel_cancellation`),
     - Frobenius defect bound `d_+^2 + d_-^2 + 2(2 + Δ)Δ ≤ 7Δ` for `0 ≤ Δ ≤ 1` (`frobenius_defect_bound`),
     - Quadratic lower scaling bound `Θ(d^{-2})` (`quadratic_lower_scaling`).
-/

import PPTBell.SingleSystemReduction

namespace PPTBell

open OrderedField BipartiteOperatorSpace

/-! ## Inner-Product Duality Structure & Theorem 2 -/

/-- Bipartite operator space with Hilbert–Schmidt inner product `ip` and identity `idOp`. -/
class BipartiteInnerProductSpace (K : outParam Type) [OrderedField K] (H : Type)
    extends BipartiteOperatorSpace K H where
  idOp : H
  ip : H → H → K
  ip_comm : ∀ A B, ip A B = ip B A
  ip_add_left : ∀ A B C, ip (add A B) C = ip A C + ip B C
  ip_smul_left : ∀ (a : K) A B, ip (smul a A) B = a * ip A B
  ip_pt : ∀ A B, ip (pt A) (pt B) = ip A B
  ip_psd : ∀ {A B}, psd A → psd B → (0 : K) ≤ ip A B
  ip_id_left : ∀ A, ip idOp A = tr A

namespace BipartiteInnerProductSpace

variable {K : Type} [OrderedField K] {H : Type} [BipartiteInnerProductSpace K H]

theorem ip_add_right (A B C : H) : ip A (add B C) = ip A B + ip A C := by
  rw [ip_comm, ip_add_left, ip_comm B A, ip_comm C A]

theorem ip_smul_right (a : K) (A B : H) : ip A (smul a B) = a * ip A B := by
  rw [ip_comm, ip_smul_left, ip_comm B A]

theorem ip_neg_left (A B : H) : ip (neg A) B = -ip A B := by
  rw [← neg_one_smul, ip_smul_left, neg_mul, one_mul']

theorem ip_neg_right (A B : H) : ip A (neg B) = -ip A B := by
  rw [ip_comm, ip_neg_left, ip_comm]

theorem ip_sub_left (A B C : H) : ip (sub A B) C = ip A C - ip B C := by
  unfold sub; rw [ip_add_left, ip_neg_left, sub_eq_add_neg]

theorem ip_sub_right (A B C : H) : ip A (sub B C) = ip A B - ip A C := by
  unfold sub; rw [ip_add_right, ip_neg_right, sub_eq_add_neg]

theorem ip_zero_left (B : H) : ip (zero : H) B = 0 := by
  rw [← zero_smul (zero : H), ip_smul_left, zero_mul]

theorem ip_mono_right {C A B : H} (hC : psd C) (hAB : leOp A B) : ip C A ≤ ip C B := by
  have h0 : (0 : K) ≤ ip C (sub B A) := ip_psd hC hAB
  rw [ip_sub_right] at h0
  exact sub_nonneg.mp h0

/-- Dual certificate triple `(P, Q, C)` for `G` (Theorem 2):
    `P, Q, C ⪰ 0`, `(P - Q)^Γ = G`, `(P + Q)^Γ + C = I`. -/
def IsDualTriple (G P Q C : H) : Prop :=
  psd P ∧ psd Q ∧ psd C ∧
  pt (sub P Q) = G ∧
  add (pt (add P Q)) C = idOp

/-- **Theorem 2 Dual Support Inequality**:
    For any `(X, S)` feasible for `K_ε` (`ε ≥ 0`) and any dual triple `(P, Q, C)` for `G`,
    `⟨G, X⟩ ≤ Tr(S) - ⟨C, S⟩ ≤ 1 - ε ⟨C, X⟩`. -/
theorem dual_support_bound {eps : K} {X S G P Q C : H}
    (hX : IsKappaFeasible eps X S)
    (hD : IsDualTriple G P Q C) :
    ip G X ≤ tr S - ip C S ∧ ip G X ≤ 1 - eps * ip C X := by
  rcases hX with ⟨_, htrS, hS_ge, hpt1, hpt2⟩
  rcases hD with ⟨hP, hQ, hC, hG, hI⟩
  have hid : tr S - ip C S - ip G X =
      ip P (sub (pt S) (pt X)) + ip Q (add (pt S) (pt X)) := by
    have htr_sub : tr S - ip C S = ip (pt (add P Q)) S := by
      rw [← ip_id_left S, ← hI, ip_add_left, add_sub_cancel]
    have h1 : ip (pt (add P Q)) S = ip (add P Q) (pt S) := by
      rw [← ip_pt (pt (add P Q)) S, pt_pt]
    have h2 : ip G X = ip (sub P Q) (pt X) := by
      rw [← hG, ← ip_pt (pt (sub P Q)) X, pt_pt]
    rw [htr_sub, h1, h2, ip_add_left, ip_sub_left, ip_sub_right, ip_add_right]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hnonneg : (0 : K) ≤ tr S - ip C S - ip G X := by
    rw [hid]
    have h1 : (0 : K) ≤ ip P (sub (pt S) (pt X)) := ip_psd hP hpt1
    have h2 : (0 : K) ≤ ip Q (add (pt S) (pt X)) := by
      unfold leOp sub at hpt2
      rw [neg_neg_op] at hpt2
      exact ip_psd hQ hpt2
    exact add_nonneg h1 h2
  have hfirst : ip G X ≤ tr S - ip C S := sub_nonneg.mp hnonneg
  have hCS : eps * ip C X ≤ ip C S := by
    have := ip_mono_right hC hS_ge
    rwa [ip_smul_right] at this
  have hsecond : tr S - ip C S ≤ 1 - eps * ip C X := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add htrS (neg_le_neg hCS)
  exact ⟨hfirst, le_trans hfirst hsecond⟩

/-- **Theorem 2 Rains Dual Case (`C = 0`)**:
    When `C = 0`, `⟨G, X⟩ ≤ 1` for every `(X, S)` feasible for `K_0`. -/
theorem dual_rains_case {X S G P Q : H}
    (hX : IsKappaFeasible (0 : K) X S)
    (hD : IsDualTriple G P Q zero) :
    ip G X ≤ 1 := by
  have h := (dual_support_bound hX hD).2
  rwa [zero_mul, sub_zero] at h

/-- **Theorem 2 Exact Rains Stabilization Criterion**:
    Given a Rains minimizer `τ ⪰ 0` and its operator `B_0 = |τ^Γ|^Γ` satisfying
    `Tr(B_0) = 1` and `B_0^Γ ⪰ ± τ^Γ`, `(τ, B_0)` is feasible for `K_{1/d}`
    if and only if `B_0 ⪰ (1/d) τ`. -/
theorem rains_stabilization_iff {d : K} {tau B0 : H}
    (htau : psd tau) (htrB : tr B0 ≤ 1)
    (hpt1 : leOp (pt tau) (pt B0)) (hpt2 : leOp (neg (pt tau)) (pt B0)) :
    IsKappaFeasible (1 / d) tau B0 ↔ leOp (smul (1 / d) tau) B0 := by
  constructor
  · intro h; exact h.2.2.1
  · intro hle; exact ⟨htau, htrB, hle, hpt1, hpt2⟩

/-- **Theorem 2 Strict Monotonicity Mixture Lemma**:
    Suppose `0 < d₁ < d₂`, `(X₁, S₁)` is feasible for `K_{1/d₁}`, `(X₀, S₀)` is feasible
    for `K_0`, and `X₀ ⪯ c X₁` for some `c > 0`. Then for any `t ∈ (0, 1]` with
    `t * (c * d₁ + d₂ - d₁) ≤ d₂ - d₁`, the convex mixture
    `X_t = (1 - t) X₁ + t X₀`, `S_t = (1 - t) S₁ + t S₀` is feasible for `K_{1/d₂}`. -/
theorem strict_monotonicity_mixture_feasible {d1 d2 c t : K}
    (hd1 : (0 : K) < d1) (hd12 : d1 < d2) (_hc : (0 : K) < c)
    (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1)
    (ht_bound : t * (c * d1 + (d2 - d1)) ≤ d2 - d1)
    {X1 S1 X0 S0 : H}
    (h1 : IsKappaFeasible (1 / d1) X1 S1)
    (h0 : IsKappaFeasible (0 : K) X0 S0)
    (hdom : leOp X0 (smul c X1)) :
    IsKappaFeasible (1 / d2)
      (add (smul (1 - t) X1) (smul t X0))
      (add (smul (1 - t) S1) (smul t S0)) := by
  have hd2 : (0 : K) < d2 := lt_trans hd1 hd12
  have h1mt : (0 : K) ≤ 1 - t := sub_nonneg.mpr ht1
  have hS0 : psd S0 := kappa_feasible_psd_S (le_refl (0 : K)) h0
  refine ⟨psd_add (psd_smul h1mt h1.1) (psd_smul ht0 h0.1), ?_, ?_, ?_, ?_⟩
  · -- Tr((1-t) S1 + t S0) ≤ (1-t) + t = 1
    rw [tr_add, tr_smul, tr_smul]
    calc (1 - t) * tr S1 + t * tr S0
        ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2.1 h1mt)
                     (mul_le_mul_of_nonneg_left h0.2.1 ht0)
      _ = 1 := by rw [mul_one, mul_one, sub_add_cancel]
  · -- S_t - (1/d2) X_t ⪰ 0
    have halpha_nn : (0 : K) ≤ (1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2 := by
      rw [sub_nonneg]
      have hd1d2 : (0 : K) < d1 * d2 := mul_pos hd1 hd2
      have hmul : (t * c) / d2 * (d1 * d2) ≤ (1 - t) * (1 / d1 - 1 / d2) * (d1 * d2) := by
        have hlhs : (t * c) / d2 * (d1 * d2) = t * (c * d1) := by
          calc (t * c) / d2 * (d1 * d2)
              = ((t * c) / d2 * d2) * d1 := by ac_rfl
            _ = (t * c) * d1 := by rw [div_mul_cancel (ne_of_gt hd2)]
            _ = t * (c * d1) := mul_assoc _ _ _
        have hrhs : (1 - t) * (1 / d1 - 1 / d2) * (d1 * d2) = (1 - t) * (d2 - d1) := by
          have hdiff : (1 / d1 - 1 / d2) * (d1 * d2) = d2 - d1 := by
            rw [sub_mul]
            have ha : (1 / d1) * (d1 * d2) = d2 := by
              rw [← mul_assoc, div_mul_cancel (ne_of_gt hd1), one_mul']
            have hb : (1 / d2) * (d1 * d2) = d1 := by
              rw [mul_comm d1 d2, ← mul_assoc, div_mul_cancel (ne_of_gt hd2), one_mul']
            rw [ha, hb]
          rw [mul_assoc, hdiff]
        rw [hlhs, hrhs]
        have hstep : t * (c * d1) + t * (d2 - d1) ≤ d2 - d1 := by
          rwa [← left_distrib]
        have hstep2 := add_le_add_right (-(t * (d2 - d1))) hstep
        rw [OrderedField.add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at hstep2
        have hrhs2 : (d2 - d1) - t * (d2 - d1) = (1 - t) * (d2 - d1) := by
          rw [sub_mul, one_mul']
        rwa [hrhs2] at hstep2
      have hdiv := div_le_div_of_nonneg_right hmul hd1d2
      rwa [mul_div_cancel (ne_of_gt hd1d2), mul_div_cancel (ne_of_gt hd1d2)] at hdiv
    have hterm1 : psd (smul (1 - t) (sub S1 (smul (1 / d1) X1))) := psd_smul h1mt h1.2.2.1
    have hterm2 : psd (smul t S0) := psd_smul ht0 hS0
    have hterm3 : psd (smul (t / d2) (sub (smul c X1) X0)) :=
      psd_smul (div_nonneg ht0 hd2) hdom
    have hterm4 : psd (smul ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2) X1) :=
      psd_smul halpha_nn h1.1
    have hsum_psd := psd_add (psd_add hterm1 hterm2) (psd_add hterm3 hterm4)
    unfold leOp
    have hdecomp :
        sub (add (smul (1 - t) S1) (smul t S0))
            (smul (1 / d2) (add (smul (1 - t) X1) (smul t X0))) =
        add (add (smul (1 - t) (sub S1 (smul (1 / d1) X1))) (smul t S0))
            (add (smul (t / d2) (sub (smul c X1) X0))
                 (smul ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2) X1)) := by
      have hc1 : -((1 - t) * (1 / d1)) + ((t / d2) * c + ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2)) =
          -((1 / d2) * (1 - t)) := by
        have htc : (t / d2) * c = (t * c) / d2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
        rw [htc, mul_sub, mul_comm (1 - t) (1 / d2)]
        have hsub1 : (1 - t) * (1 / d1) - (1 / d2) * (1 - t) - t * c / d2 = (1 - t) * (1 / d1) + -((1 / d2) * (1 - t)) + -(t * c / d2) := by rw [sub_eq_add_neg, sub_eq_add_neg]
        rw [hsub1]
        calc -((1 - t) * (1 / d1)) + ((t * c) / d2 + ((1 - t) * (1 / d1) + -((1 / d2) * (1 - t)) + -((t * c) / d2)))
            = (-((1 - t) * (1 / d1)) + (1 - t) * (1 / d1)) +
              ((t * c) / d2 + -((t * c) / d2)) + -((1 / d2) * (1 - t)) := by ac_rfl
          _ = -((1 / d2) * (1 - t)) := by rw [neg_add_cancel, add_neg_cancel', add_zero, zero_add']
      have hc2 : (1 / d2) * t = t / d2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', mul_comm]
      rw [smul_add, ← mul_smul, ← mul_smul, hc2, smul_sub, ← mul_smul, smul_sub, ← mul_smul]
      unfold sub
      rw [neg_add_op]
      calc add (add (smul (1 - t) S1) (smul t S0))
               (add (neg (smul ((1 / d2) * (1 - t)) X1)) (neg (smul (t / d2) X0)))
          = add (add (smul (1 - t) S1) (smul t S0))
                (add (smul (-((1 / d2) * (1 - t))) X1) (neg (smul (t / d2) X0))) := by
              rw [neg_smul]
        _ = add (add (smul (1 - t) S1) (smul t S0))
                (add (smul (-((1 - t) * (1 / d1)) + ((t / d2) * c + ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2))) X1)
                     (neg (smul (t / d2) X0))) := by rw [← hc1]
        _ = add (add (smul (1 - t) S1) (smul t S0))
                (add (add (neg (smul ((1 - t) * (1 / d1)) X1))
                          (add (smul ((t / d2) * c) X1)
                               (smul ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2) X1)))
                     (neg (smul (t / d2) X0))) := by
              rw [add_smul, add_smul, neg_smul]
        _ = add (add (add (smul (1 - t) S1) (neg (smul ((1 - t) * (1 / d1)) X1))) (smul t S0))
                (add (add (smul ((t / d2) * c) X1) (neg (smul (t / d2) X0)))
                     (smul ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2) X1)) := by
              let A := smul (1 - t) S1
              let B := smul t S0
              let C1 := neg (smul ((1 - t) * (1 / d1)) X1)
              let C2 := smul ((t / d2) * c) X1
              let C3 := smul ((1 - t) * (1 / d1 - 1 / d2) - (t * c) / d2) X1
              let D := neg (smul (t / d2) X0)
              change add (add A B) (add (add C1 (add C2 C3)) D) =
                     add (add (add A C1) B) (add (add C2 D) C3)
              have hL : add (add A B) (add (add C1 (add C2 C3)) D) =
                  add A (add B (add C1 (add C2 (add C3 D)))) := by
                rw [BipartiteOperatorSpace.add_assoc, BipartiteOperatorSpace.add_assoc, BipartiteOperatorSpace.add_assoc]
              have hR : add (add (add A C1) B) (add (add C2 D) C3) =
                  add A (add B (add C1 (add C2 (add C3 D)))) := by
                rw [BipartiteOperatorSpace.add_assoc A C1 B, BipartiteOperatorSpace.add_comm C1 B, BipartiteOperatorSpace.add_assoc A, BipartiteOperatorSpace.add_assoc B, BipartiteOperatorSpace.add_assoc C2 D C3, BipartiteOperatorSpace.add_comm D C3]
              rw [hL, hR]
    rw [hdecomp]
    exact hsum_psd
  · -- S_t^Γ - X_t^Γ = (1-t)(S1^Γ - X1^Γ) + t (S0^Γ - X0^Γ) ⪰ 0
    unfold leOp
    rw [pt_add, pt_add, pt_smul, pt_smul, pt_smul, pt_smul]
    have heq : sub (add (smul (1 - t) (pt S1)) (smul t (pt S0)))
                   (add (smul (1 - t) (pt X1)) (smul t (pt X0))) =
               add (smul (1 - t) (sub (pt S1) (pt X1)))
                   (smul t (sub (pt S0) (pt X0))) := by
      rw [smul_sub, smul_sub]
      unfold sub
      rw [neg_add_op]
      let A := smul (1 - t) (pt S1)
      let B := smul t (pt S0)
      let C := neg (smul (1 - t) (pt X1))
      let D := neg (smul t (pt X0))
      change add (add A B) (add C D) = add (add A C) (add B D)
      rw [add_assoc A B, ← add_assoc B C D, add_comm B C, add_assoc C B D, ← add_assoc A C]
    rw [heq]
    exact psd_add (psd_smul h1mt h1.2.2.2.1) (psd_smul ht0 h0.2.2.2.1)
  · -- S_t^Γ + X_t^Γ = (1-t)(S1^Γ + X1^Γ) + t (S0^Γ + X0^Γ) ⪰ 0
    unfold leOp
    rw [pt_add, pt_add, pt_smul, pt_smul, pt_smul, pt_smul]
    unfold sub
    rw [neg_neg_op]
    have heq : add (add (smul (1 - t) (pt S1)) (smul t (pt S0)))
                   (add (smul (1 - t) (pt X1)) (smul t (pt X0))) =
               add (smul (1 - t) (sub (pt S1) (neg (pt X1))))
                   (smul t (sub (pt S0) (neg (pt X0)))) := by
      unfold sub
      rw [neg_neg_op, neg_neg_op, smul_add, smul_add]
      let A := smul (1 - t) (pt S1)
      let B := smul t (pt S0)
      let C := smul (1 - t) (pt X1)
      let D := smul t (pt X0)
      change add (add A B) (add C D) = add (add A C) (add B D)
      rw [add_assoc A B, ← add_assoc B C D, add_comm B C, add_assoc C B D, ← add_assoc A C]
    rw [heq]
    exact psd_add (psd_smul h1mt h1.2.2.2.2) (psd_smul ht0 h0.2.2.2.2)

end BipartiteInnerProductSpace

/-! ## Theorem 3 (`thm:quadratic`) Algebraic Core -/

section Theorem3Core

variable {K : Type} [OrderedField K]

/-- 3×3 block representation of a Hermitian matrix partitioned along `(+, -, 0)` eigenspaces
    of `τ^Γ` (Theorem 3, Step 2). -/
structure Block3 (K : Type) where
  pp : K
  mm : K
  zz : K
  pm : K
  pz : K
  mz : K

/-- Theorem 3 block construction of `Y^Γ` from `W = V^Γ`:
    `Y_{++} = W_{++}`, `Y_{--} = -W_{--}`, `Y_{+0} = W_{+0}`, `Y_{-0} = -W_{-0}`,
    `Y_{00} = 0`, `Y_{+-} = 0`. -/
def block3Y (W : Block3 K) : Block3 K :=
  { pp := W.pp, mm := -W.mm, zz := 0, pm := 0, pz := W.pz, mz := -W.mz }

def block3Add (A B : Block3 K) : Block3 K :=
  { pp := A.pp + B.pp, mm := A.mm + B.mm, zz := A.zz + B.zz,
    pm := A.pm + B.pm, pz := A.pz + B.pz, mz := A.mz + B.mz }

def block3Sub (A B : Block3 K) : Block3 K :=
  { pp := A.pp - B.pp, mm := A.mm - B.mm, zz := A.zz - B.zz,
    pm := A.pm - B.pm, pz := A.pz - B.pz, mz := A.mz - B.mz }

/-- **Theorem 3 Block Cancellation Lemma**:
    The constructed `Y = block3Y W` kills the `(--)` and `(-0)` blocks of `W + Y`,
    kills the `(++)` and `(+0)` blocks of `W - Y`, preserves `W_{00}` on both,
    and satisfies `⟨sgn(τ^Γ), Y⟩ = W_{++} + W_{--}` (which equals `Tr(W)` when `W_{00} = 0`). -/
theorem block3_kernel_cancellation (W : Block3 K) :
    (block3Add W (block3Y W)).mm = 0 ∧
    (block3Add W (block3Y W)).mz = 0 ∧
    (block3Add W (block3Y W)).zz = W.zz ∧
    (block3Sub W (block3Y W)).pp = 0 ∧
    (block3Sub W (block3Y W)).pz = 0 ∧
    (block3Sub W (block3Y W)).zz = W.zz ∧
    ((block3Y W).pp - (block3Y W).mm = W.pp + W.mm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_neg_cancel' W.mm
  · exact add_neg_cancel' W.mz
  · exact add_zero W.zz
  · exact sub_self W.pp
  · exact sub_self W.pz
  · exact sub_zero W.zz
  · change W.pp - (-W.mm) = W.pp + W.mm
    rw [sub_eq_add_neg, neg_neg]

/-- **Theorem 3 Frobenius Defect Inequality**:
    For `0 ≤ Δ ≤ 1` and `d_+ ≥ 0, d_- ≥ 0` with `d_+ + d_- = Δ`,
    `d_+^2 + d_-^2 + 2(2 + Δ)Δ ≤ 7Δ`. -/
theorem frobenius_defect_bound {d_pos d_neg Delta : K}
    (hdp : (0 : K) ≤ d_pos) (hdn : (0 : K) ≤ d_neg)
    (hsum : d_pos + d_neg = Delta) (hD1 : Delta ≤ 1) :
    d_pos * d_pos + d_neg * d_neg + ofNat K 2 * (ofNat K 2 + Delta) * Delta ≤
    ofNat K 7 * Delta := by
  have hD0 : (0 : K) ≤ Delta := by rw [← hsum]; exact add_nonneg hdp hdn
  have hsq : d_pos * d_pos + d_neg * d_neg ≤ Delta * Delta := by
    have hcross : (0 : K) ≤ d_pos * d_neg + d_neg * d_pos :=
      add_nonneg (mul_nonneg hdp hdn) (mul_nonneg hdn hdp)
    have hexp : Delta * Delta =
        (d_pos * d_pos + d_neg * d_neg) + (d_pos * d_neg + d_neg * d_pos) := by
      rw [← hsum, left_distrib, right_distrib, right_distrib]
      ac_rfl
    rw [hexp]
    have h := add_le_add_left (d_pos * d_pos + d_neg * d_neg) hcross
    rwa [add_zero] at h
  have hDD : Delta * Delta ≤ Delta := by
    have := mul_le_mul_of_nonneg_left hD1 hD0
    rwa [mul_one] at this
  have h2_2 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by
    rw [← ofNat_mul]
  have h4_3 : ofNat K 4 + ofNat K 3 = ofNat K 7 := by
    rw [← ofNat_add]
  have h1_2 : (1 : K) + ofNat K 2 = ofNat K 3 := by
    rw [← ofNat_one, ← ofNat_add]
  calc d_pos * d_pos + d_neg * d_neg + ofNat K 2 * (ofNat K 2 + Delta) * Delta
      ≤ Delta * Delta + ofNat K 2 * (ofNat K 2 + Delta) * Delta :=
        add_le_add_right _ hsq
    _ = ofNat K 4 * Delta + ofNat K 3 * (Delta * Delta) := by
        rw [left_distrib, right_distrib, h2_2, mul_assoc (ofNat K 2) Delta Delta]
        have hgroup : Delta * Delta + ofNat K 2 * (Delta * Delta) =
            ofNat K 3 * (Delta * Delta) := by
          conv => lhs; lhs; rw [← one_mul' (Delta * Delta)]
          rw [← right_distrib, h1_2]
        rw [← hgroup]; ac_rfl
    _ ≤ ofNat K 4 * Delta + ofNat K 3 * Delta :=
        add_le_add_left _ (mul_le_mul_of_nonneg_left hDD (ofNat_nonneg 3))
    _ = ofNat K 7 * Delta := by
        rw [← right_distrib, h4_3]

/-- **Theorem 3 Quadratic Lower-Bound Scaling**:
    If `c_1 / d ≤ Δ` and `c_2 Δ^2 ≤ gap`, then `c_2 c_1^2 / d^2 ≤ gap`. -/
theorem quadratic_lower_scaling {d c1 c2 Delta gap : K}
    (hd : (0 : K) < d) (hc1 : (0 : K) ≤ c1) (hc2 : (0 : K) ≤ c2)
    (hDelta : c1 / d ≤ Delta) (hgap : c2 * (Delta * Delta) ≤ gap) :
    (c2 * (c1 * c1)) / (d * d) ≤ gap := by
  have hc1d_nn : (0 : K) ≤ c1 / d := div_nonneg hc1 hd
  have hsq : (c1 / d) * (c1 / d) ≤ Delta * Delta :=
    le_trans (mul_le_mul_of_nonneg_left hDelta hc1d_nn) (mul_le_mul_of_nonneg_right hDelta (le_trans hc1d_nn hDelta))
  have heq : (c2 * (c1 * c1)) / (d * d) = c2 * ((c1 / d) * (c1 / d)) := by
    rw [div_mul_div _ _ _ _ (ne_of_gt hd) (ne_of_gt hd),
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [heq]
  exact le_trans (mul_le_mul_of_nonneg_left hsq hc2) hgap

end Theorem3Core

end PPTBell

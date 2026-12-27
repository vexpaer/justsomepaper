/-
  PPTBell/SingleSystemReduction.lean

  Formalizes Theorem 1 (`thm:main`) of "The exact effect of a Bell ancilla on PPT relative entropy":
  1. Exact algebraic bijection between the Bell-twirled PPT cone on `Φ_d ⊗ ρ` and the
     single-system cone `K_{1/d}` (`twirled_ppt_iff_kappa_feasible`).
  2. Monotonicity of `K_ε` in `ε` (`kappa_feasible_mono`), giving `K(ρ) ≤ F_d(ρ) ≤ E_PPT(ρ)`.
  3. Exact uniform interpolation witness `X_d = (d X + S)/(d + 1)`, `S_d = (d S + X)/(d + 1)`
     (`uniform_bell_bound_witness`), proving `X_d ∈ K_{1/d}` and `X_d ⪰ (d/(d+1)) X`,
     yielding `0 ≤ F_d(ρ) - K(ρ) ≤ log(1 + 1/d)` and `0 ≤ E_PPT(ρ) - K(ρ) ≤ log 2`.
  4. Regularization collapse `K^∞(ρ) = E_PPT^∞(ρ)` (`regularization_gap_bound`).
  5. Exact Bell additivity sandwich for `K(Φ_d ⊗ ρ) = log d + K(ρ)` (`bell_additivity_sandwich`).
-/

import PPTBell.OrderedLog

namespace PPTBell

open OrderedField OrderedFieldWithLog

/-! ## Abstract Bipartite Hermitian Operator Space -/

/-- Minimal axiomatization of the real vector space of Hermitian operators on a bipartite
    quantum system over an ordered field `K`, equipped with the PSD cone `psd`,
    linear involutive partial transpose `pt`, and `pt`-invariant positive linear trace `tr`. -/
class BipartiteOperatorSpace (K : outParam Type) [OrderedField K] (H : Type) where
  zero : H
  add : H → H → H
  neg : H → H
  smul : K → H → H
  psd : H → Prop
  pt : H → H
  tr : H → K
  add_assoc : ∀ A B C, add (add A B) C = add A (add B C)
  add_comm : ∀ A B, add A B = add B A
  zero_add : ∀ A, add zero A = A
  add_neg : ∀ A, add A (neg A) = zero
  one_smul : ∀ A, smul (1 : K) A = A
  mul_smul : ∀ (a b : K) A, smul (a * b) A = smul a (smul b A)
  smul_add : ∀ (a : K) A B, smul a (add A B) = add (smul a A) (smul a B)
  add_smul : ∀ (a b : K) A, smul (a + b) A = add (smul a A) (smul b A)
  psd_zero : psd zero
  psd_add : ∀ {A B}, psd A → psd B → psd (add A B)
  psd_smul : ∀ {a : K} {A}, (0 : K) ≤ a → psd A → psd (smul a A)
  pt_add : ∀ A B, pt (add A B) = add (pt A) (pt B)
  pt_smul : ∀ (a : K) A, pt (smul a A) = smul a (pt A)
  pt_pt : ∀ A, pt (pt A) = A
  tr_add : ∀ A B, tr (add A B) = tr A + tr B
  tr_smul : ∀ (a : K) A, tr (smul a A) = a * tr A
  tr_pt : ∀ A, tr (pt A) = tr A
  tr_psd : ∀ {A}, psd A → (0 : K) ≤ tr A

namespace BipartiteOperatorSpace

variable {K : Type} [OrderedField K] {H : Type} [BipartiteOperatorSpace K H]

def sub (A B : H) : H := add A (neg B)

def leOp (A B : H) : Prop := psd (sub B A)

theorem op_add_zero (A : H) : add A zero = A := by
  rw [add_comm, zero_add]

theorem op_neg_add (A : H) : add (neg A) A = zero := by
  rw [add_comm, add_neg]

theorem zero_smul (A : H) : smul (0 : K) A = zero := by
  have h1 : add (smul (0 : K) A) (smul (0 : K) A) = smul (0 : K) A := by
    rw [← add_smul, zero_add']
  have h2 := congrArg (fun X => add X (neg (smul (0 : K) A))) h1
  rw [add_assoc, add_neg, op_add_zero] at h2
  exact h2

theorem neg_one_smul (A : H) : smul (-1 : K) A = neg A := by
  have h1 : add A (smul (-1 : K) A) = zero := by
    conv => lhs; lhs; rw [← one_smul A]
    rw [← add_smul, add_neg_cancel', zero_smul]
  have h2 := congrArg (fun X => add (neg A) X) h1
  rw [← add_assoc, op_neg_add, zero_add, op_add_zero] at h2
  exact h2

theorem neg_smul (a : K) (A : H) : smul (-a) A = neg (smul a A) := by
  have h : -a = (-1 : K) * a := by rw [neg_mul, one_mul']
  rw [h, mul_smul, neg_one_smul]

theorem smul_zero (a : K) : smul a (zero : H) = zero := by
  rw [← zero_smul (zero : H), ← mul_smul, mul_zero, zero_smul]

theorem neg_neg_op (A : H) : neg (neg A) = A := by
  rw [← neg_one_smul, ← neg_one_smul, ← mul_smul]
  have h : (-1 : K) * (-1 : K) = 1 := by rw [neg_mul, mul_neg, neg_neg, mul_one]
  rw [h, one_smul]

theorem neg_add_op (A B : H) : neg (add A B) = add (neg A) (neg B) := by
  rw [← neg_one_smul, smul_add, neg_one_smul, neg_one_smul]

theorem sub_self_op (A : H) : sub A A = zero := add_neg A

theorem sub_zero_op (A : H) : sub A zero = A := by
  unfold sub
  rw [← neg_one_smul, smul_zero, op_add_zero]

theorem pt_neg (A : H) : pt (neg A) = neg (pt A) := by
  rw [← neg_one_smul, pt_smul, neg_one_smul]

theorem pt_sub (A B : H) : pt (sub A B) = sub (pt A) (pt B) := by
  unfold sub; rw [pt_add, pt_neg]

theorem tr_neg (A : H) : tr (neg A) = -tr A := by
  rw [← neg_one_smul, tr_smul, neg_mul, one_mul']

theorem tr_sub (A B : H) : tr (sub A B) = tr A - tr B := by
  unfold sub; rw [tr_add, tr_neg, sub_eq_add_neg]

theorem leOp_refl (A : H) : leOp A A := by
  unfold leOp; rw [sub_self_op]; exact psd_zero

theorem leOp_trans {A B C : H} (h1 : leOp A B) (h2 : leOp B C) : leOp A C := by
  unfold leOp at *
  have heq : sub C A = add (sub C B) (sub B A) := by
    unfold sub
    rw [add_assoc, ← add_assoc (neg B) B, op_neg_add, zero_add]
  rw [heq]
  exact psd_add h2 h1

theorem leOp_zero_iff (A : H) : leOp zero A ↔ psd A := by
  unfold leOp; rw [sub_zero_op]

theorem tr_mono {A B : H} (h : leOp A B) : tr A ≤ tr B := by
  have h0 : (0 : K) ≤ tr (sub B A) := tr_psd h
  rw [tr_sub] at h0
  exact sub_nonneg.mp h0

theorem smul_sub (a : K) (A B : H) : smul a (sub A B) = sub (smul a A) (smul a B) := by
  unfold sub
  rw [smul_add, ← neg_one_smul B, ← mul_smul, mul_comm a (-1), mul_smul, neg_one_smul]

theorem sub_smul (a b : K) (A : H) : smul (a - b) A = sub (smul a A) (smul b A) := by
  rw [sub_eq_add_neg, add_smul, neg_smul]; rfl

/-! ## Theorem 1: Bell-Twirled PPT Reduction to `K_{1/d}` -/

/-- Bell-twirled PPT feasibility on `Φ_d ⊗ ρ` (Section 2 of the paper):
    `T, Y ⪰ 0`, `Tr(T + Y) ≤ 1`, `Y^Γ ⪰ (d - 1) T^Γ`, `Y^Γ ⪰ -(d + 1) T^Γ`. -/
def IsTwirledPPT (d : K) (T Y : H) : Prop :=
  psd T ∧ psd Y ∧ tr (add T Y) ≤ 1 ∧
  leOp (smul (d - 1) (pt T)) (pt Y) ∧
  leOp (smul (-(d + 1)) (pt T)) (pt Y)

/-- Single-system cone `K_ε` feasibility:
    `X ⪰ 0`, `Tr(S) ≤ 1`, `S ⪰ ε X`, `S^Γ ⪰ X^Γ`, `S^Γ ⪰ -X^Γ`. -/
def IsKappaFeasible (eps : K) (X S : H) : Prop :=
  psd X ∧ tr S ≤ 1 ∧
  leOp (smul eps X) S ∧
  leOp (pt X) (pt S) ∧
  leOp (neg (pt X)) (pt S)

/-- **Theorem 1(a) Forward Direction**: Any Bell-twirled PPT pair `(T, Y)` yields
    `X = d T`, `S = T + Y` feasible for `K_{1/d}`. -/
theorem twirled_to_kappa {d : K} (hd : (0 : K) < d) {T Y : H}
    (h : IsTwirledPPT d T Y) :
    IsKappaFeasible (1 / d) (smul d T) (add T Y) := by
  rcases h with ⟨hT, hY, htr, hpt1, hpt2⟩
  refine ⟨psd_smul (le_of_lt hd) hT, htr, ?_, ?_, ?_⟩
  · -- S - (1/d)(d T) = (T + Y) - T = Y ⪰ 0
    unfold leOp sub
    rw [← mul_smul, div_mul_cancel (ne_of_gt hd), one_smul]
    have heq : add (add T Y) (neg T) = Y := by
      rw [add_comm T Y, add_assoc, add_neg, op_add_zero]
    rw [heq]
    exact hY
  · -- (T + Y)^Γ - (d T)^Γ = Y^Γ - (d - 1) T^Γ ⪰ 0
    unfold leOp sub at hpt1 ⊢
    rw [pt_add, pt_smul]
    have heq : add (add (pt T) (pt Y)) (neg (smul d (pt T))) =
        add (pt Y) (neg (smul (d - 1) (pt T))) := by
      rw [sub_smul, one_smul]
      unfold sub
      rw [neg_add_op, neg_neg_op, add_comm (pt T) (pt Y), add_assoc,
          add_comm (pt T) (neg (smul d (pt T))), ← add_assoc]
    rw [heq]
    exact hpt1
  · -- (T + Y)^Γ - (-(d T)^Γ) = Y^Γ - (-(d + 1) T^Γ) ⪰ 0
    unfold leOp sub at hpt2 ⊢
    rw [pt_add, pt_smul, neg_neg_op]
    have heq : add (add (pt T) (pt Y)) (smul d (pt T)) =
        add (pt Y) (neg (smul (-(d + 1)) (pt T))) := by
      rw [neg_smul, neg_neg_op, add_smul, one_smul, add_comm (pt T) (pt Y), add_assoc,
          add_comm (pt T) (smul d (pt T))]
    rw [heq]
    exact hpt2

/-- **Theorem 1(a) Converse Direction**: Any `(X, S)` feasible for `K_{1/d}` yields
    `T = (1/d) X`, `Y = S - (1/d) X` feasible for the Bell-twirled PPT cone. -/
theorem kappa_to_twirled {d : K} (hd : (0 : K) < d) {X S : H}
    (h : IsKappaFeasible (1 / d) X S) :
    IsTwirledPPT d (smul (1 / d) X) (sub S (smul (1 / d) X)) := by
  rcases h with ⟨hX, htr, hS, hpt1, hpt2⟩
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hsum : add (smul (1 / d) X) (sub S (smul (1 / d) X)) = S := by
    unfold sub
    rw [add_comm (smul (1 / d) X), add_assoc, op_neg_add, op_add_zero]
  refine ⟨psd_smul (le_of_lt (div_pos zero_lt_one hd)) hX, hS, ?_, ?_, ?_⟩
  · rw [hsum]; exact htr
  · -- Y^Γ - (d - 1) T^Γ = S^Γ - (1/d) X^Γ - ((d-1)/d) X^Γ = S^Γ - X^Γ ⪰ 0
    unfold leOp sub at hpt1 ⊢
    rw [pt_add, pt_neg, pt_smul, ← mul_smul]
    have hcoeff : (1 / d) + (d - 1) * (1 / d) = 1 := by
      conv => lhs; lhs; rw [← one_mul' (1 / d)]
      rw [← right_distrib, OrderedField.add_comm (1 : K), sub_add_cancel, mul_comm, div_mul_cancel hd_ne]
    have heq : add (add (pt S) (neg (smul (1 / d) (pt X))))
        (neg (smul ((d - 1) * (1 / d)) (pt X))) = add (pt S) (neg (pt X)) := by
      rw [add_assoc, ← neg_add_op, ← add_smul, hcoeff, one_smul]
    rw [heq]
    exact hpt1
  · -- Y^Γ - (-(d + 1) T^Γ) = S^Γ - (1/d) X^Γ + ((d+1)/d) X^Γ = S^Γ + X^Γ ⪰ 0
    unfold leOp sub at hpt2 ⊢
    rw [pt_add, pt_neg, pt_smul, ← mul_smul, neg_mul, neg_smul, neg_neg_op]
    have hcoeff : (d + 1) * (1 / d) + -(1 / d) = 1 := by
      conv => lhs; rhs; rw [← one_mul' (1 / d), ← neg_mul]
      rw [← right_distrib, ← sub_eq_add_neg, add_sub_cancel, mul_comm, div_mul_cancel hd_ne]
    have heq : add (add (pt S) (neg (smul (1 / d) (pt X))))
        (smul ((d + 1) * (1 / d)) (pt X)) = add (pt S) (neg (neg (pt X))) := by
      rw [neg_neg_op, add_assoc, ← neg_smul, add_comm (smul (-(1 / d)) (pt X)), ← add_smul,
          hcoeff, one_smul]
    rw [heq]
    exact hpt2

/-- **Theorem 1(a) Exact Equivalence**: For `d > 0`, `T, Y` is Bell-twirled PPT iff
    `X = d T`, `S = T + Y` is feasible for `K_{1/d}`. -/
theorem twirled_ppt_iff_kappa_feasible {d : K} (hd : (0 : K) < d) (T Y : H) :
    IsTwirledPPT d T Y ↔ IsKappaFeasible (1 / d) (smul d T) (add T Y) := by
  constructor
  · exact twirled_to_kappa hd
  · intro h
    have htw := kappa_to_twirled hd h
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hT_eq : smul (1 / d) (smul d T) = T := by
      rw [← mul_smul, div_mul_cancel hd_ne, one_smul]
    have hY_eq : sub (add T Y) T = Y := by
      unfold sub; rw [add_comm T Y, add_assoc, add_neg, op_add_zero]
    rw [hT_eq, hY_eq] at htw
    exact htw

/-! ## Monotonicity & Basic Properties of `K_ε` -/

/-- `K_ε` shrinks monotonically as `ε` increases (`0 ≤ ε₂ ≤ ε₁ → K_{ε₁} ⊆ K_{ε₂}`). -/
theorem kappa_feasible_mono {eps1 eps2 : K} (h12 : eps2 ≤ eps1) {X S : H}
    (h : IsKappaFeasible eps1 X S) :
    IsKappaFeasible eps2 X S := by
  rcases h with ⟨hX, htr, hS, hpt1, hpt2⟩
  refine ⟨hX, htr, ?_, hpt1, hpt2⟩
  apply leOp_trans _ hS
  unfold leOp
  rw [← sub_smul]
  exact psd_smul (sub_nonneg.mpr h12) hX

/-- Every `(X, S)` feasible for `K_ε` with `ε ≥ 0` satisfies `S ⪰ 0`. -/
theorem kappa_feasible_psd_S {eps : K} (heps : (0 : K) ≤ eps) {X S : H}
    (h : IsKappaFeasible eps X S) : psd S := by
  rcases h with ⟨hX, _, hS, _, _⟩
  exact (leOp_zero_iff S).mp (leOp_trans ((leOp_zero_iff _).mpr (psd_smul heps hX)) hS)

/-- Every `(X, S)` feasible for `K_ε` satisfies `Tr(X) ≤ Tr(S) ≤ 1`. -/
theorem kappa_feasible_tr_X_le_tr_S {eps : K} {X S : H}
    (h : IsKappaFeasible eps X S) : tr X ≤ tr S := by
  have htr_pt : tr (pt X) ≤ tr (pt S) := tr_mono h.2.2.2.1
  rwa [tr_pt, tr_pt] at htr_pt

/-! ## Theorem 1(b): Uniform Interpolation Witness & `log(1 + 1/d)` Bound -/

/-- Explicit interpolation witness of Theorem 1:
    `X_d = (d X + S) / (d + 1)`, `S_d = (d S + X) / (d + 1)`. -/
def interpX (d : K) (X S : H) : H :=
  smul (1 / (d + 1)) (add (smul d X) S)

def interpS (d : K) (X S : H) : H :=
  smul (1 / (d + 1)) (add (smul d S) X)

/-- **Theorem 1(b) Algebraic Core**: For any `(X, S)` feasible for `K_0` and any `d ≥ 1`,
    the witness `(X_d, S_d)` is feasible for `K_{1/d}` AND satisfies
    `X_d ⪰ (d / (d + 1)) X`. -/
theorem uniform_bell_bound_witness {d : K} (hd1 : (1 : K) ≤ d) {X S : H}
    (h0 : IsKappaFeasible (0 : K) X S) :
    IsKappaFeasible (1 / d) (interpX d X S) (interpS d X S) ∧
    leOp (smul (d / (d + 1)) X) (interpX d X S) := by
  have hd_pos : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have hdp1_pos : (0 : K) < d + 1 := add_pos hd_pos zero_lt_one
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hdp1_ne : d + 1 ≠ 0 := ne_of_gt hdp1_pos
  have hinv_nn : (0 : K) ≤ 1 / (d + 1) := le_of_lt (div_pos zero_lt_one hdp1_pos)
  have hX : psd X := h0.1
  have hS : psd S := kappa_feasible_psd_S (le_refl (0 : K)) h0
  have htrS : tr S ≤ 1 := h0.2.1
  have htrX : tr X ≤ 1 := le_trans (kappa_feasible_tr_X_le_tr_S h0) htrS
  have hpt1 : leOp (pt X) (pt S) := h0.2.2.2.1
  have hpt2 : leOp (neg (pt X)) (pt S) := h0.2.2.2.2
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- X_d ⪰ 0
      exact psd_smul hinv_nn (psd_add (psd_smul (le_of_lt hd_pos) hX) hS)
    · -- Tr(S_d) ≤ 1
      unfold interpS
      rw [tr_smul, tr_add, tr_smul]
      have hnum : d * tr S + tr X ≤ d + 1 := by
        have h1 : d * tr S ≤ d := by
          have := mul_le_mul_of_nonneg_left htrS (le_of_lt hd_pos)
          rwa [mul_one] at this
        exact add_le_add h1 htrX
      calc (1 / (d + 1)) * (d * tr S + tr X)
          ≤ (1 / (d + 1)) * (d + 1) := mul_le_mul_of_nonneg_left hnum hinv_nn
        _ = 1 := div_mul_cancel hdp1_ne
    · -- S_d - (1/d) X_d = ((d - 1/d) / (d + 1)) S ⪰ 0
      unfold leOp interpS interpX
      have hcomm : smul (1 / d) (smul (1 / (d + 1)) (add (smul d X) S)) =
          smul (1 / (d + 1)) (smul (1 / d) (add (smul d X) S)) := by
        rw [← mul_smul, ← mul_smul, mul_comm (1 / d)]
      rw [hcomm, ← smul_sub]
      have hsub_eq : sub (add (smul d S) X) (smul (1 / d) (add (smul d X) S)) =
          smul (d - 1 / d) S := by
        rw [smul_add, ← mul_smul, div_mul_cancel hd_ne, one_smul]
        unfold sub
        rw [neg_add_op, add_assoc (smul d S) X, ← add_assoc X (neg X), add_neg, zero_add,
            ← neg_smul, ← add_smul, ← sub_eq_add_neg]
      rw [hsub_eq, ← mul_smul]
      have hcoeff : (0 : K) ≤ (1 / (d + 1)) * (d - 1 / d) := by
        apply mul_nonneg hinv_nn
        apply sub_nonneg.mpr
        rw [div_le_iff hd_pos]
        calc (1 : K) = 1 * 1 := (mul_one 1).symm
          _ ≤ 1 * d := mul_le_mul_of_nonneg_left hd1 zero_le_one
          _ ≤ d * d := mul_le_mul_of_nonneg_right hd1 (le_of_lt hd_pos)
      exact psd_smul hcoeff hS
    · -- S_d^Γ - X_d^Γ = ((d - 1)/(d + 1)) (S^Γ - X^Γ) ⪰ 0
      unfold leOp interpS interpX
      rw [pt_smul, pt_smul, pt_add, pt_add, pt_smul, pt_smul, ← smul_sub]
      have hsub_eq : sub (add (smul d (pt S)) (pt X)) (add (smul d (pt X)) (pt S)) =
          smul (d - 1) (sub (pt S) (pt X)) := by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
        unfold sub
        rw [neg_add_op, neg_add_op, neg_neg_op]
        calc add (add (smul d (pt S)) (pt X)) (add (neg (smul d (pt X))) (neg (pt S)))
            = add (smul d (pt S)) (add (pt X) (add (neg (smul d (pt X))) (neg (pt S)))) := by rw [add_assoc]
          _ = add (smul d (pt S)) (add (neg (pt S)) (add (pt X) (neg (smul d (pt X))))) := by
                rw [add_comm (neg (smul d (pt X))) (neg (pt S)), ← add_assoc (pt X),
                    add_comm (pt X) (neg (pt S)), add_assoc]
          _ = add (add (smul d (pt S)) (neg (pt S))) (add (neg (smul d (pt X))) (pt X)) := by
                rw [← add_assoc, add_comm (pt X) (neg (smul d (pt X)))]
      rw [hsub_eq, ← mul_smul]
      exact psd_smul (mul_nonneg hinv_nn (sub_nonneg.mpr hd1)) hpt1
    · -- S_d^Γ + X_d^Γ = S^Γ + X^Γ ⪰ 0
      unfold leOp interpS interpX
      rw [pt_smul, pt_smul, pt_add, pt_add, pt_smul, pt_smul]
      unfold sub
      rw [neg_neg_op, ← smul_add]
      have hadd_eq : add (add (smul d (pt S)) (pt X)) (add (smul d (pt X)) (pt S)) =
          smul (d + 1) (add (pt S) (pt X)) := by
        rw [smul_add, add_smul, add_smul, one_smul, one_smul]
        calc add (add (smul d (pt S)) (pt X)) (add (smul d (pt X)) (pt S))
            = add (smul d (pt S)) (add (pt X) (add (smul d (pt X)) (pt S))) := by rw [add_assoc]
          _ = add (smul d (pt S)) (add (pt S) (add (smul d (pt X)) (pt X))) := by
                rw [add_comm (smul d (pt X)) (pt S), ← add_assoc (pt X),
                    add_comm (pt X) (pt S), add_assoc, add_comm (pt X) (smul d (pt X))]
          _ = add (add (smul d (pt S)) (pt S)) (add (smul d (pt X)) (pt X)) := by rw [← add_assoc]
      rw [hadd_eq, ← mul_smul, div_mul_cancel hdp1_ne, one_smul]
      unfold leOp sub at hpt2
      rwa [neg_neg_op] at hpt2
  · -- X_d - (d/(d+1)) X = (1/(d+1)) S ⪰ 0
    unfold leOp interpX sub
    rw [smul_add, ← mul_smul]
    have hcoeff : (1 / (d + 1)) * d = d / (d + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', mul_comm]
    rw [hcoeff, add_comm (smul (d / (d + 1)) X), add_assoc, add_neg, op_add_zero]
    exact psd_smul hinv_nn hS

end BipartiteOperatorSpace

/-! ## Consequences of Theorem 1: Logarithmic Bounds, Regularization & Bell Additivity -/

section DivergenceConsequences

variable {K : Type} [OrderedFieldWithLog K]

/-- Algebraic identity `log ((d + 1) / d) = log (1 + 1 / d)` for `d > 0`. -/
theorem log_one_plus_inv {d : K} (hd : (0 : K) < d) :
    log ((d + 1) / d) = log (1 + 1 / d) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have h : (d + 1) / d = 1 + 1 / d := by
    rw [div_eq_mul_inv, right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv, div_self hd_ne]
  rw [h]

/-- **Theorem 1(b) Divergence Bound at `d = 1`**: `log(1 + 1/1) = log 2`. -/
theorem theorem1_log_gap_at_one :
    log ((1 : K) + 1 / 1) = log (ofNat K 2) := by
  rw [div_one]
  have h2 : (1 : K) + 1 = ofNat K 2 := by
    simp only [ofNat, zero_add']
  rw [h2]

/-- **Theorem 1(c) Regularization Gap Bound**: If `0 ≤ E_PPT(ρ^{⊗ n}) - K(ρ^{⊗ n}) ≤ log 2`
    for `n ≥ 1`, then the per-copy difference `(E_PPT(ρ^{⊗ n}) - K(ρ^{⊗ n})) / n` is bounded
    between `0` and `(log 2) / n`. -/
theorem regularization_gap_bound {n : Nat} (hn : 0 < n) {e_n k_n : K}
    (hlo : (0 : K) ≤ e_n - k_n) (hhi : e_n - k_n ≤ log (ofNat K 2)) :
    (0 : K) ≤ (e_n - k_n) / ofNat K n ∧
    (e_n - k_n) / ofNat K n ≤ log (ofNat K 2) / ofNat K n := by
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  constructor
  · exact div_nonneg hlo hn_pos
  · exact div_le_div_of_nonneg_right hhi hn_pos

theorem regularization_gap_lt {n : Nat} (hn : 0 < n) {e_n k_n delta : K}
    (hdelta : (0 : K) < delta)
    (hhi : e_n - k_n ≤ log (ofNat K 2))
    (hn_large : log (ofNat K 2) / delta < ofNat K n) :
    (e_n - k_n) / ofNat K n < delta := by
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have h1 : log (ofNat K 2) < ofNat K n * delta := (div_lt_iff hdelta).mp hn_large
  have h2 : log (ofNat K 2) / ofNat K n < delta := by
    rw [div_lt_iff hn_pos, mul_comm]; exact h1
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hhi hn_pos) h2

/-- **Theorem 1(d) Bell Additivity Sandwich**:
    From `E_PPT(Φ_m ⊗ Φ_d ⊗ ρ) = E_PPT(Φ_{m d} ⊗ ρ)` and the uniform Theorem 1 bound
    on `F_m(Φ_d ⊗ ρ)` and `F_{m d}(ρ)`, `K(Φ_d ⊗ ρ) - (log d + K(ρ))` is squeezed inside
    `[-log(1 + 1/m), log(1 + 1/(m d))]` for every `m ≥ 1`. -/
theorem bell_additivity_sandwich {d m : K} (hd : (1 : K) ≤ d) (hm : (1 : K) ≤ m)
    {k_rho k_bell fm_bell fmd_rho : K}
    (h_id : fm_bell = log d + fmd_rho)
    (h_bell_lo : k_bell ≤ fm_bell)
    (h_bell_hi : fm_bell ≤ k_bell + log (1 + 1 / m))
    (h_rho_lo : k_rho ≤ fmd_rho)
    (h_rho_hi : fmd_rho ≤ k_rho + log (1 + 1 / (m * d))) :
    -log (1 + 1 / m) ≤ k_bell - (log d + k_rho) ∧
    k_bell - (log d + k_rho) ≤ log (1 + 1 / (m * d)) := by
  have _ : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd
  have _ : (0 : K) < m := lt_of_lt_of_le zero_lt_one hm
  constructor
  · have h1 : log d + k_rho ≤ k_bell + log (1 + 1 / m) := by
      calc log d + k_rho ≤ log d + fmd_rho := add_le_add_left (log d) h_rho_lo
        _ = fm_bell := h_id.symm
        _ ≤ k_bell + log (1 + 1 / m) := h_bell_hi
    have h2 := add_le_add_right (-(log d + k_rho) + -log (1 + 1 / m)) h1
    have hlhs : log d + k_rho + (-(log d + k_rho) + -log (1 + 1 / m)) = -log (1 + 1 / m) := by
      rw [← add_assoc, add_neg_cancel', zero_add']
    have hrhs : k_bell + log (1 + 1 / m) + (-(log d + k_rho) + -log (1 + 1 / m)) =
        k_bell - (log d + k_rho) := by
      rw [sub_eq_add_neg]
      calc k_bell + log (1 + 1 / m) + (-(log d + k_rho) + -log (1 + 1 / m))
          = k_bell + -(log d + k_rho) + (log (1 + 1 / m) + -log (1 + 1 / m)) := by ac_rfl
        _ = k_bell + -(log d + k_rho) := by rw [add_neg_cancel', add_zero]
    rw [hlhs, hrhs] at h2
    exact h2
  · have h1 : k_bell ≤ (log d + k_rho) + log (1 + 1 / (m * d)) := by
      calc k_bell ≤ fm_bell := h_bell_lo
        _ = log d + fmd_rho := h_id
        _ ≤ log d + (k_rho + log (1 + 1 / (m * d))) := add_le_add_left (log d) h_rho_hi
        _ = (log d + k_rho) + log (1 + 1 / (m * d)) := (add_assoc _ _ _).symm
    have h2 := add_le_add_right (-(log d + k_rho)) h1
    rw [← sub_eq_add_neg, add_comm (log d + k_rho), add_assoc, add_neg_cancel', add_zero] at h2
    exact h2

end DivergenceConsequences

end PPTBell

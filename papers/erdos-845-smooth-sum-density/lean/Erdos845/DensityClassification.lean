import Erdos845.OptimalRatio

/-!
# Natural-Density Classification for Erdős Problem #845 (`optimal-ratio.tex` §3 & `density-classification.tex`)

Complete, zero-`sorry`, zero-Mathlib formalization of:
- **Lemma 2 (`lem:guards`, `optimal-ratio.tex` §3)**:
  For every rational `C` with `1 + √5 < C < 4` (i.e. `3 < C < 4` and `C^2 > 2C + 4`),
  both stateful guard-preserving finite bank obstructions exist:
  1. `lem_guards_left`: At left guard `g = 2/C`, there is a finite height `h₀ ≥ 1` and
     residue `R < 3^{h₀}` killing EVERY phase in `[L, g)` (with `L < g/(C-2)`) while
     keeping the guard `g = 2/C` alive!
  2. `lem_guards_right`: At right guard `g = 1/2`, there is a finite height `h₀ ≥ 1` and
     residue `R < 3^{h₀}` killing EVERY phase in `(1/2, U]` (with `(C-2)/2 < U`) while
     keeping the guard `g = 1/2` alive!
- **Theorem 3 (`optimal-ratio.tex` §3 — Non-cancellation of opposite jump lattices)**:
  `thm_closed_jump_noncancellation` and `thm_algebraic_jump_noncancellation`: for every
  `1 + √5 < C < 4`, at least one of the two oriented jump knots (`2/C` or `(C-2)/2`)
  avoids the opposite jump lattice, including all arithmetic resonances `C(C-2) = 2^a 3^b`.
- **Strict-Cutoff Boundary Dichotomy (`optimal-ratio.tex` §3, "The strict-cutoff version")**:
  `thm_strict_lattice_no_unit` (if `C = 2^a 3^b ∈ (3, 4)`, then `C(C-2)` is never a `{2,3}`-unit),
  `thm_strict_guard_preservation` (for `b > 0` or `b < 0`, nearby strict windows retain all
  finite-height closed guard coins), `thm_below_golden_gap`, and `thm_golden_not_rational`.
- **v1.11.0 Last-Resonance Bracket (`density-classification.tex`)**:
  `thm_last_resonance_bracket` (`A(A-2) < 243/32 < B(B-2)` and `64/243 ∉ W`).
-/

namespace Erdos845

/-! ### Helper: rational subtraction `C - 2` and strict row-digit validity -/

/-- Exact positive rational `C - 2` when `2 < C`. -/
def subTwo (C : QPos) (hC : (QPos.ofNat 2 (by omega)).lt C) : QPos :=
  ⟨C.num - 2 * C.den, C.den,
   by unfold QPos.lt QPos.ofNat at hC; dsimp at hC; omega,
   C.hden⟩

/-- Strict-window row digit validity: every place `q^t * m_j(x) < C * x` strictly. -/
def ValidRowDigitStrict (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C : QPos) (j : Nat) (x : QPos)
    (d : Nat) : Prop :=
  ∃ k : Nat, d < q ^ k ∧
    ∀ t < k, ((QPos.ofNat (q ^ t) (Nat.pow_pos (by omega))).mul
      (rowLeastWeight p q hp hq j x)).lt (C.mul x)

/-! ### `{2, 3}`-weight lattice `W` and `{2, 3}`-units -/

/-- Membership in the `3`-smooth scaled weight lattice `W = {2^i * 3^j : i ∈ ℤ, j ≥ 0}`. -/
def InWeightLattice (w : QPos) : Prop :=
  ∃ (i : Int) (j : Nat), w.eqv (scaledWeight 3 2 (by omega) (by omega) i j)

/-- Membership in the group of `{2, 3}`-units `{2^a * 3^b : a, b ∈ ℤ}`. -/
def Is23Unit (u : QPos) : Prop :=
  ∃ (a b : Int), u.eqv ((QPos.powInt 2 (by omega) a).mul (QPos.powInt 3 (by omega) b))

/-- Exact `2^a * 3^b` as a `QPos`. -/
def unit23 (a b : Int) : QPos :=
  (QPos.powInt 2 (by omega) a).mul (QPos.powInt 3 (by omega) b)

/-- Uniqueness of `(a, b)` for `2^a * 3^b` (modulo `QPos.eqv`). -/
theorem unit23_inj {a₁ b₁ a₂ b₂ : Int} (h : (unit23 a₁ b₁).eqv (unit23 a₂ b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  -- Shift b₁, b₂ up by a natural number k so both b₁ + k, b₂ + k ≥ 0, then apply scaledWeight_inj!
  let k : Nat := max (-b₁).toNat (-b₂).toNat
  have hb1 : 0 ≤ b₁ + (k : Int) := by omega
  have hb2 : 0 ≤ b₂ + (k : Int) := by omega
  let j₁ : Nat := (b₁ + (k : Int)).toNat
  let j₂ : Nat := (b₂ + (k : Int)).toNat
  have hj1 : (j₁ : Int) = b₁ + (k : Int) := by omega
  have hj2 : (j₂ : Int) = b₂ + (k : Int) := by omega
  -- Multiply h by 3^k = powInt 3 (Int.ofNat k)
  let pk := QPos.powInt 3 (by omega) (Int.ofNat k)
  have hmul := QPos.mul_eqv_mul h (QPos.eqv_refl pk)
  have hconv : ∀ (a b : Int) (j : Nat), (j : Int) = b + (k : Int) →
      ((unit23 a b).mul pk).eqv (scaledWeight 3 2 (by omega) (by omega) a j) := by
    intro a b j hj
    unfold unit23 scaledWeight
    apply QPos.eqv_trans (QPos.mul_assoc_eqv _ _ _)
    apply QPos.mul_eqv_mul (QPos.eqv_refl _)
    apply QPos.eqv_trans (QPos.eqv_symm (QPos.powInt_add 3 (by omega) b (Int.ofNat k)))
    have hbk : b + Int.ofNat k = Int.ofNat j := hj.symm
    rw [hbk]
    unfold QPos.powInt; exact QPos.eqv_refl _
  have hsw := QPos.eqv_trans (QPos.eqv_symm (hconv a₁ b₁ j₁ hj1))
    (QPos.eqv_trans hmul (hconv a₂ b₂ j₂ hj2))
  have hcop : Nat.Coprime 3 2 := by decide
  have ⟨ha, hj⟩ := scaledWeight_inj (p := 3) (q := 2) (by omega) (by omega) hcop hsw
  exact ⟨ha, by omega⟩

/-- If `b < 0`, then `2^a * 3^b ∉ W` (negative ternary exponent!). -/
theorem not_inWeightLattice_of_neg_b {a b : Int} (hb : b < 0) :
    ¬ InWeightLattice (unit23 a b) := by
  intro ⟨i, j, heq⟩
  have hsw : (scaledWeight 3 2 (by omega) (by omega) i j).eqv (unit23 i (Int.ofNat j)) := by
    unfold scaledWeight unit23 QPos.powInt; exact QPos.eqv_refl _
  have ⟨_, hbj⟩ := unit23_inj (QPos.eqv_trans heq hsw)
  have hnn : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
  omega

/-- No power of `2` lies strictly between `4` and `8`. -/
theorem no_pow2_between_4_and_8 (a : Int)
    (hlo : (QPos.ofNat 4 (by omega)).lt (QPos.powInt 2 (by omega) a))
    (hhi : (QPos.powInt 2 (by omega) a).lt (QPos.ofNat 8 (by omega))) : False := by
  have h4 : (QPos.ofNat 4 (by omega)).eqv (QPos.powInt 2 (by omega) 2) := by
    unfold QPos.eqv QPos.ofNat QPos.powInt; decide
  have h8 : (QPos.ofNat 8 (by omega)).eqv (QPos.powInt 2 (by omega) 3) := by
    unfold QPos.eqv QPos.ofNat QPos.powInt; decide
  have hgt2 : 2 < a := by
    apply Classical.byContradiction
    intro hle
    have hle' : (QPos.powInt 2 (by omega) a).le (QPos.powInt 2 (by omega) 2) :=
      QPos.powInt_mono (by omega) (by omega)
    exact QPos.not_lt_of_le (QPos.le_of_eqv_right hle' (QPos.eqv_symm h4)) hlo
  have hlt3 : a < 3 := by
    apply Classical.byContradiction
    intro hge
    have hge' : (QPos.powInt 2 (by omega) 3).le (QPos.powInt 2 (by omega) a) :=
      QPos.powInt_mono (by omega) (by omega)
    exact QPos.not_lt_of_le (QPos.le_of_eqv_left h8 hge') hhi
  omega

/-- **Algebraic Jump Non-Cancellation (`optimal-ratio.tex` Theorem 3)**:
    For ANY real or rational `C ∈ (1 + √5, 4)` satisfying `C(C-2) = 2^a * 3^b`,
    since `4 < C(C-2) < 8`:
    1. `b ≠ 0` (no power of `2` lies in `(4, 8)`).
    2. If `b > 0`, `2 / (2^a * 3^b) ∉ W` (so left knot `2/C ∉ (C-2)W`).
    3. If `b < 0`, `(2^a * 3^b) / 2 ∉ W` (so right knot `(C-2)/2 ∉ (1/C)W`). -/
theorem thm_algebraic_jump_noncancellation {a b : Int}
    (hlo : (QPos.ofNat 4 (by omega)).lt (unit23 a b))
    (hhi : (unit23 a b).lt (QPos.ofNat 8 (by omega))) :
    b ≠ 0 ∧
    (0 < b → ¬ InWeightLattice ((QPos.ofNat 2 (by omega)).div (unit23 a b))) ∧
    (b < 0 → ¬ InWeightLattice ((unit23 a b).div (QPos.ofNat 2 (by omega)))) := by
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    have hu : (unit23 a 0).eqv (QPos.powInt 2 (by omega) a) := by
      unfold unit23
      exact QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.powInt_zero 3 (by omega)))
        (QPos.mul_one_eqv _)
    exact no_pow2_between_4_and_8 a (QPos.lt_of_eqv_right hlo hu) (QPos.lt_of_eqv_left (QPos.eqv_symm hu) hhi)
  refine ⟨hb0, ?_, ?_⟩
  · intro hb_pos ⟨i, j, heq⟩
    -- 2 / (2^a * 3^b) = 2^(1 - a) * 3^(-b)
    have hdiv_eq : ((QPos.ofNat 2 (by omega)).div (unit23 a b)).eqv (unit23 (1 - a) (-b)) := by
      -- Multiply both sides by unit23 a b: LHS = 2, RHS = 2^1 * 3^0 = 2
      have hprod : ((unit23 (1 - a) (-b)).mul (unit23 a b)).eqv (QPos.ofNat 2 (by omega)) := by
        unfold unit23
        have hrearr : ∀ x₁ y₁ x₂ y₂ : QPos, ((x₁.mul y₁).mul (x₂.mul y₂)).eqv ((x₁.mul x₂).mul (y₁.mul y₂)) := by
          intro x₁ y₁ x₂ y₂; unfold QPos.eqv QPos.mul; dsimp; ac_rfl
        apply QPos.eqv_trans (hrearr _ _ _ _)
        have h2 : ((QPos.powInt 2 (by omega) (1 - a)).mul (QPos.powInt 2 (by omega) a)).eqv
            (QPos.ofNat 2 (by omega)) := by
          have ha := QPos.eqv_symm (QPos.powInt_add 2 (by omega) (1 - a) a)
          have h1 : 1 - a + a = 1 := by omega
          rw [h1] at ha
          exact QPos.eqv_trans ha (by unfold QPos.powInt QPos.eqv QPos.ofNat; simp)
        have h3 : ((QPos.powInt 3 (by omega) (-b)).mul (QPos.powInt 3 (by omega) b)).eqv QPos.one := by
          have hb := QPos.eqv_symm (QPos.powInt_add 3 (by omega) (-b) b)
          have h0 : -b + b = 0 := by omega
          rw [h0] at hb
          exact QPos.eqv_trans hb (QPos.powInt_zero 3 (by omega))
        exact QPos.eqv_trans (QPos.mul_eqv_mul h2 h3) (QPos.mul_one_eqv _)
      have h1 := QPos.mul_eqv_mul (QPos.eqv_symm hprod) (QPos.eqv_refl (unit23 a b).inv)
      exact QPos.eqv_trans h1 (QPos.mul_div_cancel _ _)
    exact not_inWeightLattice_of_neg_b (a := 1 - a) (b := -b) (by omega)
      ⟨i, j, QPos.eqv_trans (QPos.eqv_symm hdiv_eq) heq⟩
  · intro hb_neg ⟨i, j, heq⟩
    have hdiv_eq : ((unit23 a b).div (QPos.ofNat 2 (by omega))).eqv (unit23 (a - 1) b) := by
      have hprod : ((unit23 (a - 1) b).mul (QPos.ofNat 2 (by omega))).eqv (unit23 a b) := by
        unfold unit23
        apply QPos.eqv_trans (QPos.mul_assoc_eqv _ _ _)
        apply QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.mul_comm_eqv _ _))
        apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
        apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
        have h2 := QPos.eqv_symm (QPos.powInt_succ 2 (by omega) (a - 1))
        have ha : a - 1 + 1 = a := by omega
        rw [ha] at h2
        exact QPos.eqv_trans (QPos.mul_comm_eqv _ _) h2
      have h1 := QPos.mul_eqv_mul (QPos.eqv_symm hprod) (QPos.eqv_refl (QPos.ofNat 2 (by omega)).inv)
      exact QPos.eqv_trans h1 (QPos.mul_div_cancel _ _)
    exact not_inWeightLattice_of_neg_b (a := a - 1) (b := b) hb_neg
      ⟨i, j, QPos.eqv_trans (QPos.eqv_symm hdiv_eq) heq⟩

/-- **Theorem 3 (`optimal-ratio.tex` §3 — Closed Jump Non-Cancellation for all `1 + √5 < C < 4`)**:
    For every rational `C` with `3 < C < 4` and `C^2 > 2C + 4` (i.e. `1 + √5 < C < 4`),
    either the left knot `2/C` is NOT in the negative jump lattice `(C - 2) W`,
    or the right knot `(C - 2)/2` is NOT in the positive jump lattice `(1/C) W`. -/
theorem thm_closed_jump_noncancellation {C : QPos}
    (hC_gt3 : (QPos.ofNat 3 (by omega)).lt C)
    (hC_lt4 : C.lt (QPos.ofNat 4 (by omega)))
    (hC_gold : 2 * C.num * C.den + 4 * C.den * C.den < C.num * C.num) :
    let hC_gt2 : (QPos.ofNat 2 (by omega)).lt C :=
      QPos.lt_trans (by unfold QPos.lt QPos.ofNat; dsimp; omega) hC_gt3
    let Cm2 := subTwo C hC_gt2
    (¬ ∃ w : QPos, InWeightLattice w ∧ ((QPos.ofNat 2 (by omega)).div C).eqv (Cm2.mul w)) ∨
    (¬ ∃ w : QPos, InWeightLattice w ∧ (Cm2.div (QPos.ofNat 2 (by omega))).eqv ((QPos.one.div C).mul w)) := by
  intro hC_gt2 Cm2
  -- Show 4 < C * (C - 2) < 8
  have hprod_gt4 : (QPos.ofNat 4 (by omega)).lt (C.mul Cm2) := by
    unfold QPos.lt QPos.ofNat QPos.mul Cm2 subTwo; dsimp
    rw [Nat.mul_one]
    have hgt2 : 2 * C.den < C.num := by unfold QPos.lt QPos.ofNat at hC_gt2; dsimp at hC_gt2; omega
    have hdist : C.num * (C.num - 2 * C.den) + C.num * (2 * C.den) = C.num * C.num := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hcomm : C.num * (2 * C.den) = 2 * C.num * C.den := by ac_rfl
    have h4 : 4 * (C.den * C.den) = 4 * C.den * C.den := by ac_rfl
    omega
  have hprod_lt8 : (C.mul Cm2).lt (QPos.ofNat 8 (by omega)) := by
    unfold QPos.lt QPos.ofNat QPos.mul Cm2 subTwo; dsimp
    rw [Nat.mul_one]
    have hlt4 : C.num < 4 * C.den := by unfold QPos.lt QPos.ofNat at hC_lt4; dsimp at hC_lt4; omega
    have h1 : C.num - 2 * C.den < 2 * C.den := by omega
    have h2 : C.num * (C.num - 2 * C.den) < (4 * C.den) * (2 * C.den) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt4 h1
    have h8 : (4 * C.den) * (2 * C.den) = 8 * (C.den * C.den) := by
      have : 4 * 2 = 8 := rfl
      calc (4 * C.den) * (2 * C.den) = (4 * 2) * (C.den * C.den) := by ac_rfl
        _ = 8 * (C.den * C.den) := by rw [this]
    omega
  by_cases hunit : Is23Unit (C.mul Cm2)
  · obtain ⟨a, b, hab⟩ := hunit
    have hlo : (QPos.ofNat 4 (by omega)).lt (unit23 a b) := QPos.lt_of_eqv_right hprod_gt4 hab
    have hhi : (unit23 a b).lt (QPos.ofNat 8 (by omega)) := QPos.lt_of_eqv_left (QPos.eqv_symm hab) hprod_lt8
    have ⟨hb0, hpos, hneg⟩ := thm_algebraic_jump_noncancellation hlo hhi
    by_cases hbp : 0 < b
    · left
      intro ⟨w, hw, heq⟩
      apply hpos hbp
      -- w = (2/C) / Cm2 = 2 / (C * Cm2) = 2 / unit23 a b
      have hw_eq : ((QPos.ofNat 2 (by omega)).div (unit23 a b)).eqv w := by
        -- Show ((2 / unit23 a b) * (C * Cm2)) ≈ 2 and (w * (C * Cm2)) ≈ 2
        have hL : (((QPos.ofNat 2 (by omega)).div (unit23 a b)).mul (C.mul Cm2)).eqv
            (QPos.ofNat 2 (by omega)) :=
          QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) hab) (QPos.div_mul_cancel _ _)
        have hR : (w.mul (C.mul Cm2)).eqv (QPos.ofNat 2 (by omega)) := by
          have h1 : (w.mul (C.mul Cm2)).eqv (C.mul (Cm2.mul w)) := by
            unfold QPos.eqv QPos.mul; dsimp; ac_rfl
          have h2 : (C.mul (Cm2.mul w)).eqv (C.mul ((QPos.ofNat 2 (by omega)).div C)) :=
            QPos.mul_eqv_mul (QPos.eqv_refl C) (QPos.eqv_symm heq)
          have h3 : (C.mul ((QPos.ofNat 2 (by omega)).div C)).eqv (QPos.ofNat 2 (by omega)) :=
            QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel _ _)
          exact QPos.eqv_trans h1 (QPos.eqv_trans h2 h3)
        have hboth := QPos.eqv_trans hL (QPos.eqv_symm hR)
        have hboth' := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans hboth (QPos.mul_comm_eqv _ _))
        exact QPos.eqv_of_le_of_le
          (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv hboth'))
          (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv (QPos.eqv_symm hboth')))
      obtain ⟨i, j, hwij⟩ := hw
      exact ⟨i, j, QPos.eqv_trans hw_eq hwij⟩
    · right
      intro ⟨w, hw, heq⟩
      apply hneg (by omega)
      -- w = C * (Cm2 / 2) = (C * Cm2) / 2 = unit23 a b / 2
      have hw_eq : ((unit23 a b).div (QPos.ofNat 2 (by omega))).eqv w := by
        have h1 : (w.eqv ((C.mul Cm2).div (QPos.ofNat 2 (by omega)))) := by
          -- From heq: Cm2 / 2 ≈ (1/C) * w, multiply by C: C * (Cm2 / 2) ≈ w
          have hmul := QPos.mul_eqv_mul (QPos.eqv_refl C) heq
          have hL : (C.mul (Cm2.div (QPos.ofNat 2 (by omega)))).eqv
              ((C.mul Cm2).div (QPos.ofNat 2 (by omega))) :=
            QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _)
          have hR : (C.mul ((QPos.one.div C).mul w)).eqv w := by
            apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
            have hinv : (C.mul (QPos.one.div C)).eqv QPos.one :=
              QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel QPos.one C)
            exact QPos.eqv_trans (QPos.mul_eqv_mul hinv (QPos.eqv_refl w)) (QPos.one_mul_eqv w)
          exact QPos.eqv_trans (QPos.eqv_symm hR) (QPos.eqv_trans (QPos.eqv_symm hmul) hL)
        have h2 : ((unit23 a b).div (QPos.ofNat 2 (by omega))).eqv
            ((C.mul Cm2).div (QPos.ofNat 2 (by omega))) :=
          QPos.mul_eqv_mul (QPos.eqv_symm hab) (QPos.eqv_refl _)
        exact QPos.eqv_trans h2 (QPos.eqv_symm h1)
      obtain ⟨i, j, hwij⟩ := hw
      exact ⟨i, j, QPos.eqv_trans hw_eq hwij⟩
  · -- Not a {2,3}-unit: BOTH lattices are disjoint (so left knot is not in (C-2)W)!
    left
    intro ⟨w, ⟨i, j, hwij⟩, heq⟩
    apply hunit
    -- C * Cm2 = 2 / w = 2 / (2^i * 3^j) = 2^(1 - i) * 3^(-j)
    refine ⟨1 - i, -(Int.ofNat j), ?_⟩
    -- Show (C * Cm2) * w ≈ 2 and (2^(1-i) * 3^(-j)) * (2^i * 3^j) ≈ 2
    have hL : ((C.mul Cm2).mul w).eqv (QPos.ofNat 2 (by omega)) := by
      have h1 : ((C.mul Cm2).mul w).eqv (C.mul (Cm2.mul w)) := QPos.mul_assoc_eqv _ _ _
      have h2 : (C.mul (Cm2.mul w)).eqv (C.mul ((QPos.ofNat 2 (by omega)).div C)) :=
        QPos.mul_eqv_mul (QPos.eqv_refl C) (QPos.eqv_symm heq)
      have h3 : (C.mul ((QPos.ofNat 2 (by omega)).div C)).eqv (QPos.ofNat 2 (by omega)) :=
        QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel _ _)
      exact QPos.eqv_trans h1 (QPos.eqv_trans h2 h3)
    have hR : ((unit23 (1 - i) (-(Int.ofNat j))).mul w).eqv (QPos.ofNat 2 (by omega)) := by
      have h1 := QPos.mul_eqv_mul (QPos.eqv_refl (unit23 (1 - i) (-(Int.ofNat j)))) hwij
      have h2 : ((unit23 (1 - i) (-(Int.ofNat j))).mul (scaledWeight 3 2 (by omega) (by omega) i j)).eqv
          (QPos.ofNat 2 (by omega)) := by
        unfold unit23 scaledWeight
        have hrearr : ∀ x₁ y₁ x₂ y₂ : QPos, ((x₁.mul y₁).mul (x₂.mul y₂)).eqv ((x₁.mul x₂).mul (y₁.mul y₂)) := by
          intro x₁ y₁ x₂ y₂; unfold QPos.eqv QPos.mul; dsimp; ac_rfl
        apply QPos.eqv_trans (hrearr _ _ _ _)
        have ha : ((QPos.powInt 2 (by omega) (1 - i)).mul (QPos.powInt 2 (by omega) i)).eqv
            (QPos.ofNat 2 (by omega)) := by
          have hadd := QPos.eqv_symm (QPos.powInt_add 2 (by omega) (1 - i) i)
          have h1i : 1 - i + i = 1 := by omega
          rw [h1i] at hadd
          exact QPos.eqv_trans hadd (by unfold QPos.powInt QPos.eqv QPos.ofNat; simp)
        have hb : ((QPos.powInt 3 (by omega) (-(Int.ofNat j))).mul
            (QPos.ofNat (3 ^ j) (Nat.pow_pos (by omega)))).eqv QPos.one := by
          have hadd := QPos.eqv_symm (QPos.powInt_add 3 (by omega) (-(Int.ofNat j)) (Int.ofNat j))
          have h0j : -(Int.ofNat j) + Int.ofNat j = 0 := by omega
          rw [h0j] at hadd
          exact QPos.eqv_trans hadd (QPos.powInt_zero 3 (by omega))
        exact QPos.eqv_trans (QPos.mul_eqv_mul ha hb) (QPos.mul_one_eqv _)
      exact QPos.eqv_trans h1 h2
    have hboth := QPos.eqv_trans hL (QPos.eqv_symm hR)
    have hboth' := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans hboth (QPos.mul_comm_eqv _ _))
    exact QPos.eqv_of_le_of_le
      (QPos.le_of_mul_le_mul_left w (QPos.le_of_eqv hboth'))
      (QPos.le_of_mul_le_mul_left w (QPos.le_of_eqv (QPos.eqv_symm hboth')))

/-! ### Strict-Cutoff Boundary Theorems (`optimal-ratio.tex` §3, "The strict-cutoff version") -/

/-- **Strict-Cutoff Non-Unit Lemma (`optimal-ratio.tex` §3)**:
    If `C = 2^a * 3^b` (`a, b : Int`) satisfies `3 < C < 4`, then `b ≠ 0` and
    `C * (C - 2)` is NEVER a `{2, 3}`-unit! -/
theorem thm_strict_lattice_no_unit {a b : Int}
    (hlo : (QPos.ofNat 3 (by omega)).lt (unit23 a b))
    (hhi : (unit23 a b).lt (QPos.ofNat 4 (by omega))) :
    let hgt2 : (QPos.ofNat 2 (by omega)).lt (unit23 a b) :=
      QPos.lt_trans (by unfold QPos.lt QPos.ofNat; dsimp; omega) hlo
    b ≠ 0 ∧ ¬ Is23Unit ((unit23 a b).mul (subTwo (unit23 a b) hgt2)) := by
  intro hgt2
  have hb0 : b ≠ 0 := by
    intro hb; subst hb
    have hu : (unit23 a 0).eqv (QPos.powInt 2 (by omega) a) :=
      QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.powInt_zero 3 (by omega)))
        (QPos.mul_one_eqv _)
    -- 2 < 3 < 2^a < 4, impossible since 2^1 = 2 and 2^2 = 4!
    have hgt1 : 1 < a := by
      apply Classical.byContradiction; intro hle
      have hle' := QPos.powInt_mono (q := 2) (by omega) (show a ≤ 1 by omega)
      have h2lt3 : (QPos.powInt 2 (by omega) 1).lt (QPos.ofNat 3 (by omega)) := by
        unfold QPos.powInt QPos.lt QPos.ofNat; simp
      exact QPos.not_lt_of_le (QPos.le_of_eqv_left hu hle') (QPos.lt_trans h2lt3 hlo)
    have hlt2 : a < 2 := by
      apply Classical.byContradiction; intro hge
      have hge' := QPos.powInt_mono (q := 2) (by omega) (show 2 ≤ a by omega)
      have h4 : (QPos.ofNat 4 (by omega)).eqv (QPos.powInt 2 (by omega) 2) := by
        unfold QPos.powInt QPos.eqv QPos.ofNat; simp
      exact QPos.not_lt_of_le (QPos.le_of_eqv_left h4 (QPos.le_of_eqv_right hge' (QPos.eqv_symm hu))) hhi
    omega
  refine ⟨hb0, ?_⟩
  intro ⟨u, v, huv⟩
  -- Then C - 2 = (C*(C-2)) / C = 2^(u - a) * 3^(v - b) = 2^c * 3^d!
  let c : Int := u - a
  let d : Int := v - b
  have hCm2_eq : (subTwo (unit23 a b) hgt2).eqv (unit23 c d) := by
    -- Multiply both sides by unit23 a b: LHS = C * (C - 2) ≈ unit23 u v, RHS = unit23 (c+a) (d+b) = unit23 u v
    have hR : ((unit23 c d).mul (unit23 a b)).eqv (unit23 u v) := by
      unfold unit23
      have hrearr : ∀ x₁ y₁ x₂ y₂ : QPos, ((x₁.mul y₁).mul (x₂.mul y₂)).eqv ((x₁.mul x₂).mul (y₁.mul y₂)) := by
        intro x₁ y₁ x₂ y₂; unfold QPos.eqv QPos.mul; dsimp; ac_rfl
      apply QPos.eqv_trans (hrearr _ _ _ _)
      have h2 := QPos.eqv_symm (QPos.powInt_add 2 (by omega) c a)
      have h3 := QPos.eqv_symm (QPos.powInt_add 3 (by omega) d b)
      have hca : c + a = u := by omega
      have hdb : d + b = v := by omega
      rw [hca] at h2; rw [hdb] at h3
      exact QPos.mul_eqv_mul h2 h3
    have hboth := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans huv (QPos.eqv_symm hR))
    have hboth' := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans hboth (QPos.mul_comm_eqv _ _))
    exact QPos.eqv_of_le_of_le
      (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv hboth'))
      (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv (QPos.eqv_symm hboth')))
  -- Also 1 < C - 2 < 2!
  have hCm2_gt1 : QPos.one.lt (subTwo (unit23 a b) hgt2) := by
    unfold QPos.lt QPos.ofNat at hlo; dsimp at hlo
    unfold QPos.lt QPos.one QPos.ofNat subTwo; dsimp; omega
  have hCm2_lt2 : (subTwo (unit23 a b) hgt2).lt (QPos.ofNat 2 (by omega)) := by
    unfold QPos.lt QPos.ofNat at hhi; dsimp at hhi
    unfold QPos.lt QPos.ofNat subTwo; dsimp; omega
  have hu_gt1 : QPos.one.lt (unit23 c d) := QPos.lt_of_eqv_right hCm2_gt1 hCm2_eq
  have hu_lt2 : (unit23 c d).lt (QPos.ofNat 2 (by omega)) := QPos.lt_of_eqv_left (QPos.eqv_symm hCm2_eq) hCm2_lt2
  -- Furthermore: C - 2 + 2 = C, i.e., unit23 c d + 2 = unit23 a b
  have hsum : ((unit23 c d).add (QPos.ofNat 2 (by omega))).eqv (unit23 a b) := by
    have hadd_sub : ((subTwo (unit23 a b) hgt2).add (QPos.ofNat 2 (by omega))).eqv (unit23 a b) := by
      unfold QPos.eqv QPos.add QPos.ofNat subTwo; dsimp
      have hgt : 2 * (unit23 a b).den < (unit23 a b).num := by
        unfold QPos.lt QPos.ofNat at hgt2; dsimp at hgt2; omega
      rw [Nat.mul_one, Nat.mul_one, Nat.sub_add_cancel (by omega)]
    have hadd_compat : ∀ x y z : QPos, x.eqv y → (x.add z).eqv (y.add z) := by
      intro x y z hxy
      unfold QPos.eqv QPos.add at *; dsimp
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : x.num * z.den * (y.den * z.den) = y.num * z.den * (x.den * z.den) := by
        calc x.num * z.den * (y.den * z.den) = (x.num * y.den) * (z.den * z.den) := by ac_rfl
          _ = (y.num * x.den) * (z.den * z.den) := by rw [hxy]
          _ = y.num * z.den * (x.den * z.den) := by ac_rfl
      have h2 : z.num * x.den * (y.den * z.den) = z.num * y.den * (x.den * z.den) := by ac_rfl
      rw [h1, h2]
    exact QPos.eqv_trans (hadd_compat _ _ _ (QPos.eqv_symm hCm2_eq)) hadd_sub
  -- Helper: no power of 2 lies strictly between 1 and 2
  have hno_pow2_1_2 : ∀ e : Int, QPos.one.lt (QPos.powInt 2 (by omega) e) →
      (QPos.powInt 2 (by omega) e).lt (QPos.ofNat 2 (by omega)) → False := by
    intro e he1 he2
    have hgt0 : 0 < e := by
      apply Classical.byContradiction; intro hle
      have h0 := QPos.powInt_mono (q := 2) (by omega) (show e ≤ 0 by omega)
      exact QPos.not_lt_of_le (QPos.le_of_eqv_right h0 (QPos.powInt_zero 2 (by omega))) he1
    have hlt1 : e < 1 := by
      apply Classical.byContradiction; intro hge
      have h1 := QPos.powInt_mono (q := 2) (by omega) (show 1 ≤ e by omega)
      have h2eq : (QPos.ofNat 2 (by omega)).eqv (QPos.powInt 2 (by omega) 1) := by
        unfold QPos.powInt QPos.eqv QPos.ofNat; simp
      exact QPos.not_lt_of_le (QPos.le_of_eqv_left h2eq h1) he2
    omega
  -- Helper: if 3 ∣ x then ¬ (3 ∣ x + 2) — clear denominators in unit23 c d + 2 = unit23 a b!
  -- Multiply by 2^A * 3^B where A = max(-a, -c, 0), B = max(-b, -d, 0) to get an exact Nat equation:
  -- 2^(c + A) * 3^(d + B) + 2^(1 + A) * 3^B = 2^(a + A) * 3^(b + B)!
  let A : Nat := max (max (-a).toNat (-c).toNat) 0
  let B : Nat := max (max (-b).toNat (-d).toNat) 0
  let a' : Nat := (a + (A : Int)).toNat
  let c' : Nat := (c + (A : Int)).toNat
  let b' : Nat := (b + (B : Int)).toNat
  let d' : Nat := (d + (B : Int)).toNat
  have ha' : (a' : Int) = a + (A : Int) := by omega
  have hc' : (c' : Int) = c + (A : Int) := by omega
  have hb' : (b' : Int) = b + (B : Int) := by omega
  have hd' : (d' : Int) = d + (B : Int) := by omega
  have hnat_eq : 2 ^ c' * 3 ^ d' + 2 ^ (1 + A) * 3 ^ B = 2 ^ a' * 3 ^ b' := by
    let scale := unit23 (Int.ofNat A) (Int.ofNat B)
    have hmul_sum := QPos.mul_eqv_mul hsum (QPos.eqv_refl scale)
    have hdist : ∀ x y s : QPos, ((x.add y).mul s).eqv ((x.mul s).add (y.mul s)) := by
      intro x y s; unfold QPos.eqv QPos.add QPos.mul; dsimp
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      congr 1 <;> ac_rfl
    have h1 := QPos.eqv_trans (QPos.eqv_symm (hdist _ _ _)) hmul_sum
    have hunit_mul : ∀ (x y : Int) (x' y' : Nat), (x' : Int) = x + (A : Int) → (y' : Int) = y + (B : Int) →
        ((unit23 x y).mul scale).eqv (QPos.ofNat (2 ^ x' * 3 ^ y') (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))) := by
      intro x y x' y' hx' hy'
      unfold unit23 scale
      have hrearr : ∀ p₁ q₁ p₂ q₂ : QPos, ((p₁.mul q₁).mul (p₂.mul q₂)).eqv ((p₁.mul p₂).mul (q₁.mul q₂)) := by
        intro p₁ q₁ p₂ q₂; unfold QPos.eqv QPos.mul; dsimp; ac_rfl
      apply QPos.eqv_trans (hrearr _ _ _ _)
      have hx := QPos.eqv_symm (QPos.powInt_add 2 (by omega) x (Int.ofNat A))
      have hy := QPos.eqv_symm (QPos.powInt_add 3 (by omega) y (Int.ofNat B))
      have hxe : x + Int.ofNat A = Int.ofNat x' := hx'.symm
      have hye : y + Int.ofNat B = Int.ofNat y' := hy'.symm
      rw [hxe] at hx; rw [hye] at hy
      exact QPos.eqv_trans (QPos.mul_eqv_mul hx hy) (QPos.ofNat_mul_eqv _ _ _ _)
    have h2scale : ((QPos.ofNat 2 (by omega)).mul scale).eqv
        (QPos.ofNat (2 ^ (1 + A) * 3 ^ B) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))) := by
      have h2u : (QPos.ofNat 2 (by omega)).eqv (unit23 1 0) := by
        unfold unit23 QPos.powInt QPos.eqv QPos.ofNat QPos.mul; simp
      exact QPos.eqv_trans (QPos.mul_eqv_mul h2u (QPos.eqv_refl scale))
        (hunit_mul 1 0 (1 + A) B (by omega) (by omega))
    have hadd_eq : ∀ (x y x' y' : QPos), x.eqv x' → y.eqv y' → (x.add y).eqv (x'.add y') := by
      intro x y x' y' hx hy
      unfold QPos.eqv QPos.add at *; dsimp
      rw [Nat.add_mul, Nat.add_mul]
      have ha1 : x.num * y.den * (x'.den * y'.den) = x'.num * y'.den * (x.den * y.den) := by
        calc x.num * y.den * (x'.den * y'.den) = (x.num * x'.den) * (y.den * y'.den) := by ac_rfl
          _ = (x'.num * x.den) * (y.den * y'.den) := by rw [hx]
          _ = x'.num * y'.den * (x.den * y.den) := by ac_rfl
      have hb1 : y.num * x.den * (x'.den * y'.den) = y'.num * x'.den * (x.den * y.den) := by
        calc y.num * x.den * (x'.den * y'.den) = (y.num * y'.den) * (x.den * x'.den) := by ac_rfl
          _ = (y'.num * y.den) * (x.den * x'.den) := by rw [hy]
          _ = y'.num * x'.den * (x.den * y.den) := by ac_rfl
      rw [ha1, hb1]
    have hL := hadd_eq _ _ _ _ (hunit_mul c d c' d' hc' hd') h2scale
    have hR := hunit_mul a b a' b' ha' hb'
    have hfin := QPos.eqv_trans (QPos.eqv_symm hL) (QPos.eqv_trans h1 hR)
    unfold QPos.eqv QPos.add QPos.ofNat at hfin; dsimp at hfin
    simpa using hfin
  -- Helper: 3-adic valuation check: if 3^k ∣ 2^m * 3^n then k ≤ n
  have h3_dvd : ∀ k m n : Nat, 3 ^ k ∣ 2 ^ m * 3 ^ n → k ≤ n := by
    intro k m n hdvd
    apply Classical.byContradiction; intro hgt
    have hle : n + 1 ≤ k := by omega
    have h3n1 : 3 ^ (n + 1) ∣ 2 ^ m * 3 ^ n :=
      Nat.dvd_trans ⟨3 ^ (k - (n + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]⟩ hdvd
    obtain ⟨t, ht⟩ := h3n1
    rw [Nat.pow_succ] at ht
    have ht' : 2 ^ m * 3 ^ n = (3 * t) * 3 ^ n := by rw [ht]; ac_rfl
    have h2m : 2 ^ m = 3 * t := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) ht'
    have h3d2 : 3 ∣ 2 ^ m := ⟨t, h2m⟩
    have hcop32 : Nat.Coprime 3 (2 ^ m) := coprime_pow_right (by decide) m
    have h3d1 : 3 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop32 (by simpa using h3d2)
    have := Nat.le_of_dvd (by omega) h3d1
    omega
  -- Helper: 2-adic valuation check: if 2^k ∣ 2^m * 3^n then k ≤ m
  have h2_dvd : ∀ k m n : Nat, 2 ^ k ∣ 2 ^ m * 3 ^ n → k ≤ m := by
    intro k m n hdvd
    apply Classical.byContradiction; intro hgt
    have hle : m + 1 ≤ k := by omega
    have h2m1 : 2 ^ (m + 1) ∣ 2 ^ m * 3 ^ n :=
      Nat.dvd_trans ⟨2 ^ (k - (m + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]⟩ hdvd
    obtain ⟨t, ht⟩ := h2m1
    rw [Nat.pow_succ] at ht
    have ht' : 3 ^ n * 2 ^ m = (2 * t) * 2 ^ m := by rw [Nat.mul_comm, ht]; ac_rfl
    have h3n : 3 ^ n = 2 * t := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) ht'
    have h2d3 : 2 ∣ 3 ^ n := ⟨t, h3n⟩
    have hcop23 : Nat.Coprime 2 (3 ^ n) := coprime_pow_right (by decide) n
    have h2d1 : 2 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop23 (by simpa using h2d3)
    have := Nat.le_of_dvd (by omega) h2d1
    omega
  -- Now split on b > 0 vs b < 0!
  by_cases hbp : 0 < b
  · -- Case b > 0: B < b', so 3^(B+1) ∣ 2^a' * 3^b'.
    -- If d' > B, then 3^(B+1) ∣ 2^c' * 3^d' as well, hence 3^(B+1) ∣ 2^(1+A) * 3^B, contradiction!
    -- If d' < B, then 3^(d'+1) ∣ 2^(1+A)*3^B and 3^(d'+1) ∣ 2^a'*3^b', hence 3^(d'+1) ∣ 2^c'*3^d', contradiction!
    -- Thus d' = B, i.e., d = 0, so C - 2 = 2^c ∈ (1, 2), impossible!
    have hd_eq_B : d' = B := by
      by_cases hgt : B < d'
      · exfalso
        have h3_1 : 3 ^ (B + 1) ∣ 2 ^ c' * 3 ^ d' :=
          Nat.dvd_mul_left_of_dvd ⟨3 ^ (d' - (B + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h3_2 : 3 ^ (B + 1) ∣ 2 ^ a' * 3 ^ b' :=
          Nat.dvd_mul_left_of_dvd ⟨3 ^ (b' - (B + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h3_mid : 3 ^ (B + 1) ∣ 2 ^ (1 + A) * 3 ^ B := by
          have hsub : 2 ^ (1 + A) * 3 ^ B = 2 ^ a' * 3 ^ b' - 2 ^ c' * 3 ^ d' := by omega
          rw [hsub]; exact Nat.dvd_sub h3_2 h3_1
        have := h3_dvd (B + 1) (1 + A) B h3_mid
        omega
      · by_cases hlt : d' < B
        · exfalso
          have h3_1 : 3 ^ (d' + 1) ∣ 2 ^ (1 + A) * 3 ^ B :=
            Nat.dvd_mul_left_of_dvd ⟨3 ^ (B - (d' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h3_2 : 3 ^ (d' + 1) ∣ 2 ^ a' * 3 ^ b' :=
            Nat.dvd_mul_left_of_dvd ⟨3 ^ (b' - (d' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h3_c : 3 ^ (d' + 1) ∣ 2 ^ c' * 3 ^ d' := by
            have hsub : 2 ^ c' * 3 ^ d' = 2 ^ a' * 3 ^ b' - 2 ^ (1 + A) * 3 ^ B := by omega
            rw [hsub]; exact Nat.dvd_sub h3_2 h3_1
          have := h3_dvd (d' + 1) c' d' h3_c
          omega
        · omega
    have hd0 : d = 0 := by omega
    have hu0 : (unit23 c d).eqv (QPos.powInt 2 (by omega) c) := by
      rw [hd0]
      exact QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.powInt_zero 3 (by omega)))
        (QPos.mul_one_eqv _)
    exact hno_pow2_1_2 c (QPos.lt_of_eqv_right hu_gt1 hu0) (QPos.lt_of_eqv_left (QPos.eqv_symm hu0) hu_lt2)
  · -- Case b < 0: b' < B!
    -- By the exact same 3-adic valuation argument, d' = b' (i.e., d = b)!
    have hb_neg : b < 0 := by omega
    have hd_eq_b' : d' = b' := by
      by_cases hgt : b' < d'
      · exfalso
        have h3_1 : 3 ^ (b' + 1) ∣ 2 ^ c' * 3 ^ d' :=
          Nat.dvd_mul_left_of_dvd ⟨3 ^ (d' - (b' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h3_2 : 3 ^ (b' + 1) ∣ 2 ^ (1 + A) * 3 ^ B :=
          Nat.dvd_mul_left_of_dvd ⟨3 ^ (B - (b' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h3_a : 3 ^ (b' + 1) ∣ 2 ^ a' * 3 ^ b' := by
          rw [← hnat_eq]; exact Nat.dvd_add h3_1 h3_2
        have := h3_dvd (b' + 1) a' b' h3_a
        omega
      · by_cases hlt : d' < b'
        · exfalso
          have h3_1 : 3 ^ (d' + 1) ∣ 2 ^ a' * 3 ^ b' :=
            Nat.dvd_mul_left_of_dvd ⟨3 ^ (b' - (d' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h3_2 : 3 ^ (d' + 1) ∣ 2 ^ (1 + A) * 3 ^ B :=
            Nat.dvd_mul_left_of_dvd ⟨3 ^ (B - (d' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h3_c : 3 ^ (d' + 1) ∣ 2 ^ c' * 3 ^ d' := by
            have hsub : 2 ^ c' * 3 ^ d' = 2 ^ a' * 3 ^ b' - 2 ^ (1 + A) * 3 ^ B := by omega
            rw [hsub]; exact Nat.dvd_sub h3_1 h3_2
          have := h3_dvd (d' + 1) c' d' h3_c
          omega
        · omega
    -- Now d' = b' (so d = b), hence 2^c' * 3^b' + 2^(1+A) * 3^B = 2^a' * 3^b'!
    -- Since C - 2 < C, we have 2^c' < 2^a', i.e., c' < a'.
    have hc_lt_a : c' < a' := by
      have h1 : 2 ^ c' * 3 ^ b' < 2 ^ a' * 3 ^ b' := by
        have hnat' : 2 ^ c' * 3 ^ b' + 2 ^ (1 + A) * 3 ^ B = 2 ^ a' * 3 ^ b' := by rw [hd_eq_b'] at hnat_eq; exact hnat_eq
        have hpos : 0 < 2 ^ (1 + A) * 3 ^ B := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        omega
      have h2 : 2 ^ c' < 2 ^ a' := Nat.lt_of_mul_lt_mul_right h1
      apply Classical.byContradiction; intro hge
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show a' ≤ c' by omega)
      omega
    -- By 2-adic valuation of 2^c' * 3^b' + 2^(1+A) * 3^B = 2^a' * 3^b' (with c' < a'):
    -- c' = 1 + A! (i.e. c = 1!)
    have hc_eq : c' = 1 + A := by
      by_cases hgt : 1 + A < c'
      · exfalso
        have h2_1 : 2 ^ (1 + A + 1) ∣ 2 ^ c' * 3 ^ d' :=
          Nat.dvd_mul_right_of_dvd ⟨2 ^ (c' - (1 + A + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h2_2 : 2 ^ (1 + A + 1) ∣ 2 ^ a' * 3 ^ b' :=
          Nat.dvd_mul_right_of_dvd ⟨2 ^ (a' - (1 + A + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
        have h2_mid : 2 ^ (1 + A + 1) ∣ 2 ^ (1 + A) * 3 ^ B := by
          have hsub : 2 ^ (1 + A) * 3 ^ B = 2 ^ a' * 3 ^ b' - 2 ^ c' * 3 ^ d' := by omega
          rw [hsub]; exact Nat.dvd_sub h2_2 h2_1
        have := h2_dvd (1 + A + 1) (1 + A) B h2_mid
        omega
      · by_cases hlt : c' < 1 + A
        · exfalso
          have h2_1 : 2 ^ (c' + 1) ∣ 2 ^ (1 + A) * 3 ^ B :=
            Nat.dvd_mul_right_of_dvd ⟨2 ^ (1 + A - (c' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h2_2 : 2 ^ (c' + 1) ∣ 2 ^ a' * 3 ^ b' :=
            Nat.dvd_mul_right_of_dvd ⟨2 ^ (a' - (c' + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ _
          have h2_c : 2 ^ (c' + 1) ∣ 2 ^ c' * 3 ^ d' := by
            have hsub : 2 ^ c' * 3 ^ d' = 2 ^ a' * 3 ^ b' - 2 ^ (1 + A) * 3 ^ B := by omega
            rw [hsub]; exact Nat.dvd_sub h2_2 h2_1
          have := h2_dvd (c' + 1) c' d' h2_c
          omega
        · omega
    -- Therefore c = 1 and d = b ≤ -1, so unit23 c d = 2 * 3^b ≤ 2/3 < 1, contradicting 1 < unit23 c d!
    have hc1 : c = 1 := by omega
    have hd_le : d ≤ -1 := by omega
    have hle_23 : (unit23 c d).le QPos.one := by
      unfold unit23
      rw [hc1]
      have h2 : (QPos.powInt 2 (by omega) 1).eqv (QPos.ofNat 2 (by omega)) := by
        unfold QPos.powInt QPos.eqv QPos.ofNat; simp
      have h3 : (QPos.powInt 3 (by omega) d).le (QPos.powInt 3 (by omega) (-1)) :=
        QPos.powInt_mono (by omega) hd_le
      have hprod : ((QPos.ofNat 2 (by omega)).mul (QPos.powInt 3 (by omega) (-1))).le QPos.one :=
        show 2 * 1 * 1 ≤ 1 * (1 * 3) by omega
      exact QPos.le_trans (QPos.le_of_eqv_left (QPos.mul_eqv_mul h2 (QPos.eqv_refl _))
        (QPos.mul_le_mul_left _ h3)) hprod
    exact QPos.not_lt_of_le hle_23 hu_gt1

/-- **`1 + √5` is not rational** (hence not a lattice width `2^a * 3^b`):
    no `C : QPos` satisfies `C^2 = 2C + 4`. -/
theorem thm_golden_not_rational (C : QPos) :
    C.num * C.num ≠ 2 * C.num * C.den + 4 * C.den * C.den := by
  intro heq
  -- (C.num - C.den)^2 = 5 * C.den^2, impossible by 5-adic valuation!
  have hgt : C.den < C.num := by
    apply Classical.byContradiction; intro hle
    have h1 : C.num * C.num ≤ C.num * C.den := Nat.mul_le_mul_left C.num (by omega)
    have h2 : 2 * C.num * C.den = 2 * (C.num * C.den) := by ac_rfl
    have h3 : 4 * C.den * C.den = 4 * (C.den * C.den) := by ac_rfl
    have h4 : 0 < C.den * C.den := Nat.mul_pos C.hden C.hden
    omega
  let x := C.num - C.den
  let y := C.den
  have hsq : x * x = 5 * (y * y) := by
    have h1 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : y * x = x * y := Nat.mul_comm y x
      omega
    have hxy : x + y = C.num := by omega
    rw [hxy] at h1
    have h2 : 2 * C.num * C.den = 2 * (x * y) + 2 * (y * y) := by
      have ha : 2 * C.num * C.den = 2 * ((x + y) * y) := by rw [hxy]; ac_rfl
      rw [ha, Nat.add_mul, Nat.mul_add]
    have h4 : 4 * C.den * C.den = 4 * (y * y) := by ac_rfl
    omega
  -- Infinite descent on y > 0: 5 ∣ x^2 → 5 ∣ x → 25 ∣ 5 y^2 → 5 ∣ y → (x/5)^2 = 5*(y/5)^2 with y/5 < y!
  suffices hno : ∀ y x : Nat, 0 < y → x * x = 5 * (y * y) → False by
    exact hno y x C.hden hsq
  intro y
  -- Strong induction on y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hy hxy
    have h5x : 5 ∣ x := by
      have hmod : (x * x) % 5 = 0 := by rw [hxy]; exact Nat.mul_mod_right 5 _
      have hxm : x % 5 = 0 := by
        rw [Nat.mul_mod] at hmod
        have hlt : x % 5 < 5 := Nat.mod_lt x (by omega)
        -- Check all 5 residues: 0^2=0, 1^2=1, 2^2=4, 3^2=4, 4^2=1 mod 5
        have hcases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] at hmod <;> omega
      exact Nat.dvd_of_mod_eq_zero hxm
    obtain ⟨x', hx'⟩ := h5x
    rw [hx'] at hxy
    have hy5 : 5 * (x' * x') = y * y := by
      have h1 : 5 * (5 * (x' * x')) = 5 * (y * y) := by
        calc 5 * (5 * (x' * x')) = 5 * x' * (5 * x') := by ac_rfl
          _ = 5 * (y * y) := hxy
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have h5y : 5 ∣ y := by
      have hmod : (y * y) % 5 = 0 := by rw [← hy5]; exact Nat.mul_mod_right 5 _
      have hym : y % 5 = 0 := by
        rw [Nat.mul_mod] at hmod
        have hlt : y % 5 < 5 := Nat.mod_lt y (by omega)
        have hcases : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] at hmod <;> omega
      exact Nat.dvd_of_mod_eq_zero hym
    obtain ⟨y', hy'⟩ := h5y
    rw [hy'] at hy5
    have hsq' : x' * x' = 5 * (y' * y') := by
      have h1 : 5 * (x' * x') = 5 * (5 * (y' * y')) := by
        calc 5 * (x' * x') = 5 * y' * (5 * y') := hy5
          _ = 5 * (5 * (y' * y')) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    exact ih y' (by omega) x' (by omega) hsq'

/-! ### Below-Golden Gap (`3 < C < 1 + √5`) and Strict Guard Preservation -/

/-- **Row-0 Gap Lemma (`optimal-ratio.tex` §3)**:
    For ANY `3 < C < 4`, NO phase `x ∈ (1/2, 2/C)` can represent residue `2 mod 3` in row 0
    (its row-0 least weight is `1` and `2 > C * x`, so only digits `{0, 1}` are available!). -/
theorem row0_gap_dead {C x : QPos}
    (hC_gt3 : (QPos.ofNat 3 (by omega)).lt C)
    (_hC_lt4 : C.lt (QPos.ofNat 4 (by omega)))
    (hx_lo : (QPos.one.div (QPos.ofNat 2 (by omega))).lt x)
    (hx_hi : x.lt ((QPos.ofNat 2 (by omega)).div C)) :
    ¬ PhaseSurvives 3 2 (by omega) (by omega) C 1 2 x := by
  intro ⟨ds, hds_digits, hds_mod⟩
  -- Since 1/2 < x < 2/C < 1, m_0(x) = 1 (i.e., rowLeastExp 0 x = 0)
  have hx_lt1 : x.lt QPos.one := by
    have h2C_lt1 : ((QPos.ofNat 2 (by omega)).div C).lt QPos.one := by
      rw [QPos.div_lt_iff]
      exact QPos.lt_of_eqv_right
        (QPos.lt_trans (by unfold QPos.lt QPos.ofNat; dsimp; omega) hC_gt3)
        (QPos.eqv_symm (QPos.one_mul_eqv C))
    exact QPos.lt_trans hx_hi h2C_lt1
  have hi0 : rowLeastExp 3 2 (by omega) (by omega) 0 x = 0 := by
    apply rowLeastExp_eq_of_bounds (by omega) (by omega) 0 x
    · have h1 : (scaledWeight 3 2 (by omega) (by omega) 0 0).eqv QPos.one := by
        unfold scaledWeight QPos.powInt QPos.eqv QPos.mul QPos.ofNat QPos.one; rfl
      exact QPos.le_of_eqv_right (QPos.le_of_lt hx_lt1) (QPos.eqv_symm h1)
    · have h1 : (scaledWeight 3 2 (by omega) (by omega) 0 0).eqv QPos.one := by
        unfold scaledWeight QPos.powInt QPos.eqv QPos.mul QPos.ofNat QPos.one; rfl
      have h2 : QPos.one.lt ((QPos.ofNat 2 (by omega)).mul x) :=
        QPos.lt_of_eqv_right (QPos.div_lt_iff.mp hx_lo) (QPos.mul_comm_eqv _ _)
      exact QPos.lt_of_eqv_left h1 h2
  -- Also C * x < 2 = 2 * m_0(x), so ds 0 < 2!
  have hCx_lt2 : (C.mul x).lt (QPos.ofNat 2 (by omega)) :=
    QPos.lt_of_eqv_left (QPos.mul_comm_eqv _ _) (QPos.lt_div_iff.mp hx_hi)
  have hds0_lt2 : ds 0 < 2 := by
    apply Classical.byContradiction; intro hge2
    have hplace := validRowDigit_place_le (p := 3) (q := 2) (s := 1) (by omega) (by omega)
      (hds_digits 0 (by omega)) (by omega)
    have hmw : rowLeastWeight 3 2 (by omega) (by omega) 0 x = scaledWeight 3 2 (by omega) (by omega) 0 0 := by
      unfold rowLeastWeight; rw [hi0]
    rw [hmw] at hplace
    have h2eq : ((QPos.ofNat (2 ^ 1) (Nat.pow_pos (by omega))).mul
        (scaledWeight 3 2 (by omega) (by omega) 0 0)).eqv (QPos.ofNat 2 (by omega)) := by
      unfold scaledWeight QPos.powInt QPos.eqv QPos.mul QPos.ofNat; simp
    exact QPos.not_lt_of_le (QPos.le_of_eqv_left (QPos.eqv_symm h2eq) hplace) hCx_lt2
  -- But partialSum 1 = ds 0 * 1 ≡ 2 (mod 3), contradicting ds 0 ∈ {0, 1}!
  simp only [partialSum, hi0, QAdic.congrMod, QAdic.add, QAdic.zero, QAdic.scaleNat, QAdic.ofScaledWeight] at hds_mod
  simp at hds_mod
  omega

/-- **Row-0 Guard Survival**:
    For `3 < C < 4`, BOTH `g = 2/C` and `g = 1/2` survive row 0 for `R = 2 mod 3`! -/
theorem row0_guards_survive {C : QPos}
    (hC_gt3 : (QPos.ofNat 3 (by omega)).lt C)
    (hC_lt4 : C.lt (QPos.ofNat 4 (by omega))) :
    PhaseSurvives 3 2 (by omega) (by omega) C 1 2 ((QPos.ofNat 2 (by omega)).div C) ∧
    PhaseSurvives 3 2 (by omega) (by omega) C 1 2 (QPos.one.div (QPos.ofNat 2 (by omega))) := by
  let two := QPos.ofNat 2 (by omega)
  let gL := two.div C
  let gR := QPos.one.div two
  constructor
  · -- gL = 2/C: 1/2 < gL < 1, so m_0(gL) = 1, C * gL = 2 ≥ 2 * 1, digit 2 is valid and gives 2 ≡ 2 (mod 3)!
    have hgL_lt1 : gL.lt QPos.one := by
      rw [QPos.div_lt_iff]
      exact QPos.lt_of_eqv_right
        (QPos.lt_trans (by unfold two QPos.lt QPos.ofNat; dsimp; omega) hC_gt3)
        (QPos.eqv_symm (QPos.one_mul_eqv C))
    have hgL_gt_half : gR.lt gL := by
      unfold QPos.lt QPos.ofNat at hC_lt4; dsimp at hC_lt4
      unfold gR gL two QPos.lt QPos.div QPos.mul QPos.inv QPos.one QPos.ofNat; dsimp; omega
    have hi0 : rowLeastExp 3 2 (by omega) (by omega) 0 gL = 0 := by
      apply rowLeastExp_eq_of_bounds (by omega) (by omega) 0 gL
      · have h1 : (scaledWeight 3 2 (by omega) (by omega) 0 0).eqv QPos.one := by
          unfold scaledWeight QPos.powInt QPos.eqv QPos.mul QPos.ofNat QPos.one; rfl
        exact QPos.le_of_eqv_right (QPos.le_of_lt hgL_lt1) (QPos.eqv_symm h1)
      · have h1 : (scaledWeight 3 2 (by omega) (by omega) 0 0).eqv QPos.one := by
          unfold scaledWeight QPos.powInt QPos.eqv QPos.mul QPos.ofNat QPos.one; rfl
        have h2 : QPos.one.lt (two.mul gL) :=
          QPos.lt_of_eqv_right (QPos.div_lt_iff.mp hgL_gt_half) (QPos.mul_comm_eqv _ _)
        exact QPos.lt_of_eqv_left h1 h2
    refine ⟨fun _ => 2, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      apply validRowDigit_of_place_le (s := 1) (by omega) (by omega) (by decide)
      unfold rowLeastWeight; rw [hi0]
      have h1 : ((QPos.ofNat (2 ^ 1) (Nat.pow_pos (by omega))).mul
          (scaledWeight 3 2 (by omega) (by omega) 0 0)).eqv two := by
        unfold scaledWeight two QPos.powInt QPos.eqv QPos.mul QPos.ofNat; rfl
      have h2 : (C.mul gL).eqv two := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel two C)
      exact QPos.le_of_eqv (QPos.eqv_trans h1 (QPos.eqv_symm h2))
    · unfold partialSum; rw [show rowLeastExp 3 2 (by omega) (by omega) 0 ((QPos.ofNat 2 (by omega)).div C) = 0 from hi0]
      rfl
  · -- gR = 1/2: m_0(1/2) = 1/2 (i = -1), C * (1/2) > 3/2 > 1/2, digit 1 is valid and 1/2 ≡ 2 (mod 3)!
    have hi0 : rowLeastExp 3 2 (by omega) (by omega) 0 gR = -1 := by
      apply rowLeastExp_eq_of_bounds (by omega) (by omega) 0 gR
      · unfold gR two scaledWeight QPos.powInt QPos.le QPos.div QPos.mul QPos.inv QPos.one QPos.ofNat; decide
      · unfold gR two scaledWeight QPos.powInt QPos.lt QPos.div QPos.mul QPos.inv QPos.one QPos.ofNat; decide
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      apply validRowDigit_of_place_le (s := 0) (by omega) (by omega) (by decide)
      unfold rowLeastWeight; rw [hi0]
      have h1 : ((QPos.ofNat (2 ^ 0) (Nat.pow_pos (by omega))).mul
          (scaledWeight 3 2 (by omega) (by omega) (-1) 0)).eqv gR := by
        unfold gR two scaledWeight QPos.powInt QPos.eqv QPos.div QPos.mul QPos.inv QPos.one QPos.ofNat; rfl
      have h2 : gR.le (C.mul gR) := by
        have h1ltC : QPos.one.lt C := QPos.lt_trans (by unfold QPos.lt QPos.one QPos.ofNat; dsimp; omega) hC_gt3
        exact QPos.le_of_lt (QPos.lt_of_eqv_left (QPos.eqv_symm (QPos.one_mul_eqv gR)) (QPos.mul_lt_mul_right gR h1ltC))
      exact QPos.le_of_eqv_left (QPos.eqv_symm h1) h2
    · unfold partialSum; rw [show rowLeastExp 3 2 (by omega) (by omega) 0 (QPos.one.div (QPos.ofNat 2 (by omega))) = -1 from hi0]
      rfl

/-- **Below-Golden Gap Theorem (`optimal-ratio.tex` §3)**:
    For `3 < C < 1 + √5`, the gap `(1/2, 2/C)` is nonempty, contains all candidate phases
    immediately below `2/C` and above `(C-2)/2`, and is completely dead at row 0 for `R = 2 mod 3`,
    while both guards `2/C` and `1/2` survive row 0! -/
theorem thm_below_golden_gap {C : QPos}
    (hC_gt3 : (QPos.ofNat 3 (by omega)).lt C)
    (hC_gold_lt : C.num * C.num < 2 * C.num * C.den + 4 * C.den * C.den) :
    let _hC_lt4 : C.lt (QPos.ofNat 4 (by omega)) := by
      unfold QPos.lt QPos.ofNat at hC_gt3 ⊢; dsimp at hC_gt3 ⊢
      apply Classical.byContradiction; intro hge
      have h4 : 4 * C.den ≤ C.num := by omega
      have hsq : 16 * (C.den * C.den) ≤ C.num * C.num := by
        calc 16 * (C.den * C.den) = (4 * C.den) * (4 * C.den) := by
              have : 4 * 4 = 16 := rfl
              calc 16 * (C.den * C.den) = (4 * 4) * (C.den * C.den) := by rw [this]
                _ = (4 * C.den) * (4 * C.den) := by ac_rfl
          _ ≤ C.num * C.num := Nat.mul_le_mul h4 h4
      have hlin : 2 * C.num * C.den + 4 * C.den * C.den < C.num * C.num := by
        have hA : 4 * (C.num * C.den) ≤ C.num * C.num := by
          calc 4 * (C.num * C.den) = C.num * (4 * C.den) := by ac_rfl
            _ ≤ C.num * C.num := Nat.mul_le_mul_left C.num h4
        have h2e : 2 * C.num * C.den = 2 * (C.num * C.den) := by ac_rfl
        have h4e : 4 * C.den * C.den = 4 * (C.den * C.den) := by ac_rfl
        omega
      omega
    let hC_gt2 : (QPos.ofNat 2 (by omega)).lt C :=
      QPos.lt_trans (by unfold QPos.lt QPos.ofNat; dsimp; omega) hC_gt3
    let Cm2 := subTwo C hC_gt2
    -- 1/2 < (2/C) / (C - 2) (so candidate phases for targets just below 2/C lie in (1/2, 2/C))
    (QPos.one.div (QPos.ofNat 2 (by omega))).lt (((QPos.ofNat 2 (by omega)).div C).div Cm2) ∧
    -- (C - 2) / 2 < 2 / C (so candidate phases for targets just above (C-2)/2 lie in (1/2, 2/C))
    (Cm2.div (QPos.ofNat 2 (by omega))).lt ((QPos.ofNat 2 (by omega)).div C) ∧
    (∀ x : QPos, (QPos.one.div (QPos.ofNat 2 (by omega))).lt x →
      x.lt ((QPos.ofNat 2 (by omega)).div C) →
      ¬ PhaseSurvives 3 2 (by omega) (by omega) C 1 2 x) ∧
    PhaseSurvives 3 2 (by omega) (by omega) C 1 2 ((QPos.ofNat 2 (by omega)).div C) ∧
    PhaseSurvives 3 2 (by omega) (by omega) C 1 2 (QPos.one.div (QPos.ofNat 2 (by omega))) := by
  intro hC_lt4 hC_gt2 Cm2
  have hC_num_gt2 : 2 * C.den < C.num := by
    unfold QPos.lt QPos.ofNat at hC_gt2; dsimp at hC_gt2; omega
  have hprod_lt4 : C.num * (C.num - 2 * C.den) < 4 * (C.den * C.den) := by
    have hdist : C.num * (C.num - 2 * C.den) + C.num * (2 * C.den) = C.num * C.num := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hcomm : C.num * (2 * C.den) = 2 * C.num * C.den := by ac_rfl
    have h4 : 4 * (C.den * C.den) = 4 * C.den * C.den := by ac_rfl
    omega
  refine ⟨?_, ?_, fun x hlo hhi => row0_gap_dead hC_gt3 hC_lt4 hlo hhi,
    (row0_guards_survive hC_gt3 hC_lt4).1, (row0_guards_survive hC_gt3 hC_lt4).2⟩
  · unfold QPos.lt QPos.div QPos.mul QPos.inv QPos.one QPos.ofNat Cm2 subTwo; dsimp
    simp only [Nat.one_mul]
    have hL : C.num * (C.num - 2 * C.den) = C.num * (C.num - 2 * C.den) := rfl
    have hR : 2 * C.den * C.den * 2 = 4 * (C.den * C.den) := by
      have : 2 * 2 = 4 := rfl
      calc 2 * C.den * C.den * 2 = (2 * 2) * (C.den * C.den) := by ac_rfl
        _ = 4 * (C.den * C.den) := by rw [this]
    omega
  · unfold QPos.lt QPos.div QPos.mul QPos.inv QPos.ofNat Cm2 subTwo; dsimp
    simp only [Nat.mul_one]
    have hL : (C.num - 2 * C.den) * (1 * C.num) = C.num * (C.num - 2 * C.den) := by ac_rfl
    have hR : 2 * C.den * (C.den * 2) = 4 * (C.den * C.den) := by
      have : 2 * 2 = 4 := rfl
      calc 2 * C.den * (C.den * 2) = (2 * 2) * (C.den * C.den) := by ac_rfl
        _ = 4 * (C.den * C.den) := by rw [this]
    rw [hL, hR]; exact hprod_lt4

/-- **Strict-Cutoff Guard Preservation (`optimal-ratio.tex` §3)**:
    For a lattice width `C = 2^a * 3^b ∈ (3, 4)`:
    - If `b > 0`, `g = 2/C ∉ W`; hence for ANY finite height `h`, there is `δ : QPos`
      such that for EVERY `x` with `g < x < g + δ`, every row `j < h` keeps `m_j(x) = m_j(g)`
      and every closed-valid digit `d` at `g` is STRICT-valid in `[x, C * x)`.
    - If `b < 0`, `C/2 ∉ W`; hence for ANY finite height `h`, there is `δ : QPos` (`δ < 1/2`)
      such that for EVERY `x` with `1/2 - δ < x < 1/2`, every row `j < h` keeps `m_j(x) = m_j(1/2)`
      and every closed-valid digit `d` at `1/2` is STRICT-valid in `[x, C * x)`. -/
theorem thm_strict_guard_preservation_pos {a b : Int} (hb : 0 < b)
    (_hlo : (QPos.ofNat 3 (by omega)).lt (unit23 a b))
    (_hhi : (unit23 a b).lt (QPos.ofNat 4 (by omega))) (h : Nat) :
    let C := unit23 a b
    let g := (QPos.ofNat 2 (by omega)).div C
    ¬ InWeightLattice g ∧
    ∃ hi_x : QPos, g.lt hi_x ∧
      ∀ x : QPos, g.lt x → x.lt hi_x →
        ∀ j < h, rowLeastExp 3 2 (by omega) (by omega) j x = rowLeastExp 3 2 (by omega) (by omega) j g ∧
          ∀ d : Nat, ValidRowDigit 3 2 (by omega) (by omega) C j g d →
            ValidRowDigitStrict 3 2 (by omega) (by omega) C j x d := by
  intro C g
  have hg_not_W : ¬ InWeightLattice g := by
    -- g = 2 / (2^a * 3^b) = 2^(1 - a) * 3^(-b) with -b < 0!
    have hg_eq : g.eqv (unit23 (1 - a) (-b)) := by
      have hprod : ((unit23 (1 - a) (-b)).mul C).eqv (QPos.ofNat 2 (by omega)) := by
        unfold C unit23
        have hrearr : ∀ x₁ y₁ x₂ y₂ : QPos, ((x₁.mul y₁).mul (x₂.mul y₂)).eqv ((x₁.mul x₂).mul (y₁.mul y₂)) := by
          intro x₁ y₁ x₂ y₂; unfold QPos.eqv QPos.mul; dsimp; ac_rfl
        apply QPos.eqv_trans (hrearr _ _ _ _)
        have h2 : ((QPos.powInt 2 (by omega) (1 - a)).mul (QPos.powInt 2 (by omega) a)).eqv
            (QPos.ofNat 2 (by omega)) := by
          have ha := QPos.eqv_symm (QPos.powInt_add 2 (by omega) (1 - a) a)
          have h1 : 1 - a + a = 1 := by omega
          rw [h1] at ha
          exact QPos.eqv_trans ha (by unfold QPos.powInt QPos.eqv QPos.ofNat; simp)
        have h3 : ((QPos.powInt 3 (by omega) (-b)).mul (QPos.powInt 3 (by omega) b)).eqv QPos.one := by
          have hb' := QPos.eqv_symm (QPos.powInt_add 3 (by omega) (-b) b)
          have h0 : -b + b = 0 := by omega
          rw [h0] at hb'
          exact QPos.eqv_trans hb' (QPos.powInt_zero 3 (by omega))
        exact QPos.eqv_trans (QPos.mul_eqv_mul h2 h3) (QPos.mul_one_eqv _)
      have h1 := QPos.mul_eqv_mul (QPos.eqv_symm hprod) (QPos.eqv_refl C.inv)
      exact QPos.eqv_trans h1 (QPos.mul_div_cancel _ _)
    intro ⟨i, j, heq⟩
    exact not_inWeightLattice_of_neg_b (a := 1 - a) (b := -b) (by omega)
      ⟨i, j, QPos.eqv_trans (QPos.eqv_symm hg_eq) heq⟩
  refine ⟨hg_not_W, ?_⟩
  -- For each j < h, since g ∉ W, g < m_j(g) strictly!
  -- By induction on h, take hi_x = min_{j < h} m_j(g) (with hi_x = 2 * g for h = 0)!
  -- Then for g < x < hi_x ≤ m_j(g): x < m_j(g) < 2 * g < 2 * x, so m_j(x) = m_j(g)!
  -- And for any valid digit d at g: 2^t * m_j(g) ≤ C * g < C * x (since g < x)!
  induction h with
  | zero =>
    refine ⟨(QPos.ofNat 2 (by omega)).mul g, ?_, fun _ _ _ j hj => by omega⟩
    have h1 : QPos.one.lt (QPos.ofNat 2 (by omega)) := by unfold QPos.lt QPos.one QPos.ofNat; dsimp; omega
    exact QPos.lt_of_eqv_left (QPos.eqv_symm (QPos.one_mul_eqv g)) (QPos.mul_lt_mul_right g h1)
  | succ k ih =>
    obtain ⟨hi_k, hgk, hprop_k⟩ := ih
    let mk := rowLeastWeight 3 2 (by omega) (by omega) k g
    have hg_lt_mk : g.lt mk := by
      rcases QPos.lt_or_ge g mk with hlt | hge
      · exact hlt
      · exfalso
        have heq : g.eqv mk := QPos.eqv_of_le_of_le (rowLeastWeight_ge (by omega) (by omega) k g) hge
        exact hg_not_W ⟨rowLeastExp 3 2 (by omega) (by omega) k g, k, heq⟩
    let hi_new : QPos := if hi_k.num * mk.den ≤ mk.num * hi_k.den then hi_k else mk
    have h_gt_g : g.lt hi_new := by
      dsimp [hi_new]; split <;> assumption
    have h_le_k : hi_new.le hi_k := by
      dsimp [hi_new]; split
      · exact QPos.le_refl _
      · unfold QPos.le; omega
    have h_le_mk : hi_new.le mk := by
      dsimp [hi_new]; split
      · assumption
      · exact QPos.le_refl _
    refine ⟨hi_new, h_gt_g, fun x hxg hxhi j hj => ?_⟩
    by_cases hjk : j < k
    · exact hprop_k x hxg (QPos.lt_of_lt_of_le hxhi h_le_k) j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hx_lt_mk : x.lt mk := QPos.lt_of_lt_of_le hxhi h_le_mk
      have hmk_lt_2x : mk.lt ((QPos.ofNat 2 (by omega)).mul x) :=
        QPos.lt_trans (rowLeastWeight_lt (by omega) (by omega) j g) (QPos.mul_lt_mul_left _ hxg)
      have hi_eq : rowLeastExp 3 2 (by omega) (by omega) j x =
          rowLeastExp 3 2 (by omega) (by omega) j g :=
        rowLeastExp_eq_of_bounds (by omega) (by omega) j x (QPos.le_of_lt hx_lt_mk) hmk_lt_2x
      refine ⟨hi_eq, fun d ⟨m, hdm, hplaces⟩ => ⟨m, hdm, fun t ht => ?_⟩⟩
      have hmw : rowLeastWeight 3 2 (by omega) (by omega) j x =
          rowLeastWeight 3 2 (by omega) (by omega) j g := by
        unfold rowLeastWeight; rw [hi_eq]
      rw [hmw]
      exact QPos.lt_of_le_of_lt (hplaces t ht) (QPos.mul_lt_mul_left C hxg)

/-! ### Lemma 2 (`lem:guards`, `optimal-ratio.tex` §3) — Stateful Guard-Preserving Obstructions -/
/-! ### Lemma 2 (`lem:guards`, `optimal-ratio.tex` §3) — Stateful Guard-Preserving Obstructions -/

/-- Guarded bank invariant for `p = 3, q = 2` (`P = 4, r = 1`):
    same as `BankInv 3 2` plus `1 ≤ h`, `R % 3 = 2` (so the row-0 gap `(1/2, 2/C)` stays dead),
    and `PhaseSurvives 3 2 ... C h R g`. -/
def GuardedBankInv (C L U g : QPos) (h R : Nat) (U' : QPos) (A : QAdic 2) : Prop :=
  1 ≤ h ∧ R % 3 = 2 ∧
  BankInv 3 2 (by omega) (by omega) C L U h R U' A ∧
  PhaseSurvives 3 2 (by omega) (by omega) C h R g

/-- Helper: if `1 ≤ h` and `R' % 3^h = R % 3^h`, then `R' % 3 = R % 3`. -/
theorem mod3_of_mod_pow3 {h R R' : Nat} (hh : 1 ≤ h) (hRR' : R' % 3 ^ h = R % 3 ^ h) :
    R' % 3 = R % 3 := by
  have hdvd : 3 ∣ 3 ^ h := by
    cases h with
    | zero => omega
    | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
  rw [← Nat.mod_mod_of_dvd R' hdvd, hRR', Nat.mod_mod_of_dvd R hdvd]

/-- Helper: if `1 ≤ h`, `R % 3 = 2`, and `PhaseSurvives 3 2 ... C h R x`, then `PhaseSurvives 3 2 ... C 1 2 x`. -/
theorem phaseSurvives_row0_of_mod3 {C x : QPos} {h R : Nat} (hh : 1 ≤ h) (hR3 : R % 3 = 2)
    (hsurv : PhaseSurvives 3 2 (by omega) (by omega) C h R x) :
    PhaseSurvives 3 2 (by omega) (by omega) C 1 2 x := by
  have hcop : Nat.Coprime 3 2 := by decide
  obtain ⟨ds, hds_digits, hds_mod⟩ := hsurv
  refine ⟨ds, fun j hj => hds_digits j (by omega), ?_⟩
  -- Pull partialSum h down to partialSum 1 mod 3
  have hdown : ∀ k : Nat, 1 ≤ k →
      QAdic.congrMod 3 2 1 (partialSum 3 2 (by omega) (by omega) x ds k) R →
      QAdic.congrMod 3 2 1 (partialSum 3 2 (by omega) (by omega) x ds 1) R := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmod
      by_cases hm : m = 0
      · subst hm; exact hmod
      · apply ih (by omega)
        have hdvd3 : 3 ^ 1 ∣ ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) m x) m).scaleNat (ds m)).num := by
          have h1 := QAdic.pow_dvd_ofScaledWeight_num 3 2 (rowLeastExp 3 2 (by omega) (by omega) m x) m
          have h3m : 3 ^ 1 ∣ 3 ^ m := ⟨3 ^ (m - 1), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩
          exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans h3m h1) (ds m)
        -- partialSum (m+1) = (partialSum m).add term_m; congrMod 1 is preserved when subtracting a multiple of 3!
        unfold partialSum at hmod
        unfold QAdic.congrMod QAdic.add at hmod; unfold QAdic.congrMod; dsimp at hmod ⊢
        have h0 : ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) m x) m).scaleNat (ds m)).num % 3 = 0 :=
          by simpa using Nat.mod_eq_zero_of_dvd hdvd3
        rw [Nat.add_mod, Nat.mul_mod ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) m x) m).scaleNat (ds m)).num, h0, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at hmod
        rw [Nat.pow_add] at hmod
        have hcop2 : Nat.Coprime (2 ^ ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) m x) m).scaleNat (ds m)).exp) (3 ^ 1) :=
          coprime_pow_right (coprime_pow_left hcop.symm _) 1
        apply QAdic.mod_eq_of_mul_coprime (Nat.pow_pos (by omega)) hcop2
        simpa [Nat.mul_assoc] using hmod
  have h1 := hdown h hh (QAdic.congrMod_down hh hds_mod)
  exact QAdic.congrMod_of_mod_eq (by simpa using hR3) h1

/-- Helper: If `g` has TWO valid places (`2 * m_h(g) ≤ C * g`) at row `h`, then for ANY
    `R'` with `R' % 3^h = R % 3^h`, guard `g` SURVIVES to height `h + 1`! -/
theorem guard_survives_two_places {C g : QPos} {h R R' : Nat}
    (hRR' : R' % 3 ^ h = R % 3 ^ h)
    (hsurv : PhaseSurvives 3 2 (by omega) (by omega) C h R g)
    (h2places : ((QPos.ofNat 2 (by omega)).mul (rowLeastWeight 3 2 (by omega) (by omega) h g)).le
      (C.mul g)) :
    PhaseSurvives 3 2 (by omega) (by omega) C (h + 1) R' g := by
  have hcop : Nat.Coprime 3 2 := by decide
  obtain ⟨ds, hds_digits, hds_mod⟩ := hsurv
  have hds_R' : QAdic.congrMod 3 2 h (partialSum 3 2 (by omega) (by omega) g ds h) R' :=
    QAdic.congrMod_of_mod_eq hRR'.symm hds_mod
  let Pg := partialSum 3 2 (by omega) (by omega) g ds h
  let ig := rowLeastExp 3 2 (by omega) (by omega) h g
  let Wg := QAdic.ofScaledWeight 3 2 ig h
  obtain ⟨Rg, _, hRg⟩ := QAdic.exists_congrMod_residue (p := 3) (q := 2) (h := h + 1) (by omega) hcop Pg
  have hRg_mod : Rg % 3 ^ h = R' % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop (QAdic.congrMod_down (Nat.le_succ h) hRg) hds_R'
  obtain ⟨WgR, _, hWgR⟩ := QAdic.exists_congrMod_residue (p := 3) (q := 2) (h := h + 1) (by omega) hcop Wg
  have hWg_dvd : 3 ^ h ∣ WgR := by
    have hdown := QAdic.congrMod_down (Nat.le_succ h) hWgR
    unfold QAdic.congrMod at hdown
    have h0 : Wg.num % 3 ^ h = 0 := Nat.mod_eq_zero_of_dvd (QAdic.pow_dvd_ofScaledWeight_num 3 2 ig h)
    rw [h0] at hdown
    have hcop2 : Nat.Coprime (2 ^ Wg.exp) (3 ^ h) :=
      coprime_pow_right (coprime_pow_left hcop.symm Wg.exp) h
    have hWg0 : WgR % 3 ^ h = 0 := by
      have := QAdic.mod_eq_of_mul_coprime (Nat.pow_pos (by omega)) hcop2
        (show (WgR * 2 ^ Wg.exp) % 3 ^ h = (0 * 2 ^ Wg.exp) % 3 ^ h by rw [← hdown, Nat.zero_mul, Nat.zero_mod])
      simpa using this
    exact Nat.dvd_of_mod_eq_zero hWg0
  obtain ⟨u, hu⟩ := hWg_dvd
  have hu_cop : Nat.Coprime u 3 := by
    have hndvd : ¬ (3 ∣ u) := by
      intro ⟨v, hv⟩
      have hWg0 : WgR % 3 ^ (h + 1) = 0 := by
        rw [hu, hv]
        have : 3 ^ h * (3 * v) = 3 ^ (h + 1) * v := by rw [Nat.pow_succ]; ac_rfl
        rw [this]; exact Nat.mul_mod_right _ _
      unfold QAdic.congrMod at hWgR
      rw [Nat.mul_mod, hWg0, Nat.zero_mul, Nat.zero_mod] at hWgR
      have h3h1 : 3 ^ (h + 1) ∣ Wg.num := Nat.dvd_of_mod_eq_zero hWgR
      cases hig : ig with
      | ofNat k =>
        dsimp [Wg] at h3h1; rw [hig] at h3h1
        unfold QAdic.ofScaledWeight at h3h1; dsimp at h3h1
        obtain ⟨t, ht⟩ := h3h1
        rw [Nat.pow_succ] at ht
        have ht' : 2 ^ k * 3 ^ h = (3 * t) * 3 ^ h := by rw [ht]; ac_rfl
        have h2k : 2 ^ k = 3 * t := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) ht'
        have h3d1 : 3 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left (coprime_pow_right hcop k) (by rw [Nat.mul_one]; exact ⟨t, h2k⟩)
        have := Nat.le_of_dvd (by omega) h3d1; omega
      | negSucc k =>
        dsimp [Wg] at h3h1; rw [hig] at h3h1
        unfold QAdic.ofScaledWeight at h3h1; dsimp at h3h1
        have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) h3h1
        have hlt : 3 ^ h < 3 ^ (h + 1) := pow_strictMono (by omega) (by omega)
        omega
    have hmod : u % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hlt3 : u % 3 < 3 := Nat.mod_lt u (by omega)
    have : Nat.gcd u 3 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]
      have hcases : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hcases with h1 | h1 <;> rw [h1] <;> decide
    exact this
  let target : Nat := ((R' / 3 ^ h) % 3 + 3 - (Rg / 3 ^ h) % 3) % 3
  obtain ⟨d, hd_lt, hd_mod⟩ := exists_unique_mod_mul (by omega) hu_cop target
  have hsum_mod : (Rg + d * WgR) % 3 ^ (h + 1) = R' % 3 ^ (h + 1) := by
    have hR'div := (Nat.div_add_mod R' (3 ^ h)).symm
    have hRgdiv := (Nat.div_add_mod Rg (3 ^ h)).symm
    have h3h1 : 3 ^ (h + 1) = 3 ^ h * 3 := Nat.pow_succ 3 h
    have hdiv_mod : ∀ Q r : Nat, r < 3 ^ h → (3 ^ h * Q + r) % (3 * 3 ^ h) = (Q % 3) * 3 ^ h + r := by
      intro Q r hr
      have hQ : Q = 3 * (Q / 3) + Q % 3 := (Nat.div_add_mod Q 3).symm
      have hQlt : Q % 3 < 3 := Nat.mod_lt Q (by omega)
      have hcalc : 3 ^ h * Q + r = (3 * 3 ^ h) * (Q / 3) + ((Q % 3) * 3 ^ h + r) := by
        calc 3 ^ h * Q + r = 3 ^ h * (3 * (Q / 3) + Q % 3) + r := by rw [← hQ]
          _ = (3 * 3 ^ h) * (Q / 3) + ((Q % 3) * 3 ^ h + r) := by rw [Nat.mul_add]; ac_rfl
      rw [hcalc, Nat.mul_add_mod]
      apply Nat.mod_eq_of_lt
      have hle2 : Q % 3 ≤ 2 := by omega
      have : (Q % 3) * 3 ^ h ≤ 2 * 3 ^ h := Nat.mul_le_mul_right _ hle2
      omega
    have h1 : (Rg + d * WgR) % (3 ^ h * 3) =
        ((Rg / 3 ^ h + d * u) % 3) * 3 ^ h + Rg % 3 ^ h := by
      have hrew : Rg + d * WgR = 3 ^ h * (Rg / 3 ^ h + d * u) + Rg % 3 ^ h := by
        have hdu : d * WgR = 3 ^ h * (d * u) := by rw [hu]; ac_rfl
        rw [hdu, Nat.mul_add]; omega
      rw [hrew, Nat.mul_comm (3 ^ h) 3]
      exact hdiv_mod (Rg / 3 ^ h + d * u) (Rg % 3 ^ h) (Nat.mod_lt Rg (Nat.pow_pos (by omega)))
    have h2 : R' % (3 ^ h * 3) = ((R' / 3 ^ h) % 3) * 3 ^ h + R' % 3 ^ h := by
      rw [Nat.mul_comm (3 ^ h) 3]
      calc R' % (3 * 3 ^ h) = (3 ^ h * (R' / 3 ^ h) + R' % 3 ^ h) % (3 * 3 ^ h) := by rw [← hR'div]
        _ = ((R' / 3 ^ h) % 3) * 3 ^ h + R' % 3 ^ h := hdiv_mod (R' / 3 ^ h) (R' % 3 ^ h) (Nat.mod_lt R' (Nat.pow_pos (by omega)))
    rw [h3h1, h1, h2, hRg_mod]
    congr 1; congr 1
    have hd_m : (d * u) % 3 = target := by
      rw [Nat.mul_comm d u, hd_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    rw [Nat.add_mod, hd_m]
    dsimp [target]
    have ha := Nat.mod_lt (Rg / 3 ^ h) (by omega : 0 < 3)
    have hb := Nat.mod_lt (R' / 3 ^ h) (by omega : 0 < 3)
    omega
  let ds' : Nat → Nat := fun j => if j = h then d else ds j
  have hps_eq : ∀ k ≤ h, partialSum 3 2 (by omega) (by omega) g ds' k =
      partialSum 3 2 (by omega) (by omega) g ds k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      unfold partialSum
      rw [ih (by omega)]
      have hne : m ≠ h := by omega
      simp [ds', hne]
  refine ⟨ds', ?_, ?_⟩
  · intro j hj
    by_cases hjh : j = h
    · subst hjh
      simp only [ds', ite_true]
      exact validRowDigit_of_place_le (s := 1) (by omega) (by omega) (by omega) h2places
    · simp only [ds', hjh, ite_false]
      exact hds_digits j (by omega)
  · unfold partialSum
    rw [hps_eq h (Nat.le_refl h)]
    simp only [ds', ite_true]
    apply QAdic.congrMod_of_mod_eq hsum_mod
    unfold QAdic.congrMod at hRg hWgR; unfold QAdic.congrMod QAdic.add QAdic.scaleNat; dsimp at hRg hWgR ⊢
    rw [Nat.add_mod, Nat.mul_mod Pg.num, hRg, ← Nat.mul_mod,
        Nat.mul_mod (d * Wg.num), Nat.mul_mod d Wg.num, hWgR, ← Nat.mul_mod d, ← Nat.mul_mod]
    rw [← Nat.add_mod]
    congr 1
    rw [Nat.add_mul, Nat.pow_add]
    congr 1 <;> (dsimp only [Pg, Wg, ig]; ac_rfl)

/-- Helper: If `g` has ONE valid place (`m_h(g) ≤ C * g`) at row `h`, and we have two
    candidate increments `w₁ = B` and `w₂ = 2 * B` at row `h` (`B = ofScaledWeight 3 2 iB h`),
    then EITHER `R₁' ≡ A + B (mod 3^{h+1})` OR `R₂' ≡ A + 2B (mod 3^{h+1})` keeps `g` alive! -/
theorem guard_survives_one_place_choice {C g : QPos} {h R R₁ R₂ : Nat} {A : QAdic 2} (iB : Int)
    (hAR : QAdic.congrMod 3 2 h A R)
    (hR1 : QAdic.congrMod 3 2 (h + 1) (A.add (QAdic.ofScaledWeight 3 2 iB h)) R₁)
    (hR2 : QAdic.congrMod 3 2 (h + 1) (A.add ((QAdic.ofScaledWeight 3 2 iB h).scaleNat 2)) R₂)
    (hsurv : PhaseSurvives 3 2 (by omega) (by omega) C h R g)
    (h1place : (rowLeastWeight 3 2 (by omega) (by omega) h g).le (C.mul g)) :
    PhaseSurvives 3 2 (by omega) (by omega) C (h + 1) R₁ g ∨
    PhaseSurvives 3 2 (by omega) (by omega) C (h + 1) R₂ g := by
  have hcop : Nat.Coprime 3 2 := by decide
  obtain ⟨ds, hds_digits, hds_mod⟩ := hsurv
  let Pg := partialSum 3 2 (by omega) (by omega) g ds h
  let ig := rowLeastExp 3 2 (by omega) (by omega) h g
  let Wg := QAdic.ofScaledWeight 3 2 ig h
  let B := QAdic.ofScaledWeight 3 2 iB h
  have hR1_mod : R₁ % 3 ^ h = R % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop
      (QAdic.congrMod_of_add_dvd (by omega) hcop (QAdic.pow_dvd_ofScaledWeight_num 3 2 iB h) hR1) hAR
  have hR2_mod : R₂ % 3 ^ h = R % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop
      (QAdic.congrMod_of_add_dvd (by omega) hcop
        (Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num 3 2 iB h) 2) hR2) hAR
  have hR12_ne : R₁ % 3 ^ (h + 1) ≠ R₂ % 3 ^ (h + 1) := by
    intro heq
    have hR1_eq : QAdic.congrMod 3 2 (h + 1) (A.add B) R₂ := QAdic.congrMod_of_mod_eq heq hR1
    have hcancel := QAdic.add_congrMod_cancel (by omega) hcop hR1_eq hR2
    have hmod := QAdic.digit_mod_p_same (p := 3) (q := 2) (j := h) (d₁ := 1) (d₂ := 2) (i := iB)
      (by omega) hcop (by simpa [B, QAdic.scaleNat] using hcancel)
    omega
  obtain ⟨S₀, _, hS₀⟩ := QAdic.exists_congrMod_residue (p := 3) (q := 2) (h := h + 1) (by omega) hcop
    (Pg.add (Wg.scaleNat 0))
  obtain ⟨S₁, _, hS₁⟩ := QAdic.exists_congrMod_residue (p := 3) (q := 2) (h := h + 1) (by omega) hcop
    (Pg.add (Wg.scaleNat 1))
  have hS0_mod : S₀ % 3 ^ h = R % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop
      (QAdic.congrMod_of_add_dvd (by omega) hcop (by simp [QAdic.scaleNat]) hS₀) hds_mod
  have hS1_mod : S₁ % 3 ^ h = R % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop
      (QAdic.congrMod_of_add_dvd (by omega) hcop
        (Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num 3 2 ig h) 1) hS₁) hds_mod
  have hS01_ne : S₀ % 3 ^ (h + 1) ≠ S₁ % 3 ^ (h + 1) := by
    intro heq
    have hS0' : QAdic.congrMod 3 2 (h + 1) (Pg.add (Wg.scaleNat 0)) S₁ :=
      QAdic.congrMod_of_mod_eq heq hS₀
    have hcancel := QAdic.add_congrMod_cancel (by omega) hcop hS0' hS₁
    have hmod := QAdic.digit_mod_p_same (p := 3) (q := 2) (j := h) (d₁ := 0) (d₂ := 1) (i := ig)
      (by omega) hcop hcancel
    omega
  have hlift_eq : ∀ X Y : Nat, X % 3 ^ h = Y % 3 ^ h →
      (X % 3 ^ (h + 1) = Y % 3 ^ (h + 1) ↔ (X / 3 ^ h) % 3 = (Y / 3 ^ h) % 3) := by
    intro X Y hxy
    have h3h1 : 3 ^ (h + 1) = 3 * 3 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdecomp : ∀ Z : Nat, Z % (3 * 3 ^ h) = ((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h := by
      intro Z
      have hZ : Z = 3 ^ h * (Z / 3 ^ h) + Z % 3 ^ h := (Nat.div_add_mod Z (3 ^ h)).symm
      have hQ : Z / 3 ^ h = 3 * (Z / 3 ^ h / 3) + (Z / 3 ^ h) % 3 := (Nat.div_add_mod (Z / 3 ^ h) 3).symm
      have hcalc : Z = (3 * 3 ^ h) * (Z / 3 ^ h / 3) + (((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h) := by
        calc Z = 3 ^ h * (Z / 3 ^ h) + Z % 3 ^ h := hZ
          _ = 3 ^ h * (3 * (Z / 3 ^ h / 3) + (Z / 3 ^ h) % 3) + Z % 3 ^ h := by rw [← hQ]
          _ = (3 * 3 ^ h) * (Z / 3 ^ h / 3) + (((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h) := by rw [Nat.mul_add]; ac_rfl
      calc Z % (3 * 3 ^ h)
          = ((3 * 3 ^ h) * (Z / 3 ^ h / 3) + (((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h)) % (3 * 3 ^ h) := by rw [← hcalc]
        _ = (((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h) % (3 * 3 ^ h) := Nat.mul_add_mod _ _ _
        _ = ((Z / 3 ^ h) % 3) * 3 ^ h + Z % 3 ^ h := by
            apply Nat.mod_eq_of_lt
            have hlt1 : Z % 3 ^ h < 3 ^ h := Nat.mod_lt Z (Nat.pow_pos (by omega))
            have hle2 : (Z / 3 ^ h) % 3 ≤ 2 := by have := Nat.mod_lt (Z / 3 ^ h) (by omega : 0 < 3); omega
            have : ((Z / 3 ^ h) % 3) * 3 ^ h ≤ 2 * 3 ^ h := Nat.mul_le_mul_right _ hle2
            omega
    rw [h3h1, hdecomp X, hdecomp Y, hxy]
    constructor
    · intro heq
      have h1 : ((X / 3 ^ h) % 3) * 3 ^ h = ((Y / 3 ^ h) % 3) * 3 ^ h := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
    · intro heq; rw [heq]
  have hmk_surv : ∀ (d Rk : Nat), d < 2 →
      QAdic.congrMod 3 2 (h + 1) (Pg.add (Wg.scaleNat d)) Rk →
      PhaseSurvives 3 2 (by omega) (by omega) C (h + 1) Rk g := by
    intro d Rk hd hmod
    let ds' : Nat → Nat := fun j => if j = h then d else ds j
    have hps_eq : ∀ k ≤ h, partialSum 3 2 (by omega) (by omega) g ds' k =
        partialSum 3 2 (by omega) (by omega) g ds k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; unfold partialSum; rw [ih (by omega)]
        have hne : m ≠ h := by omega
        simp [ds', hne]
    refine ⟨ds', ?_, ?_⟩
    · intro j hj
      by_cases hjh : j = h
      · subst hjh; simp only [ds', ite_true]
        exact validRowDigit_of_place_le (s := 0) (by omega) (by omega) (by omega)
          (QPos.le_of_eqv_left (QPos.one_mul_eqv _) h1place)
      · simp only [ds', hjh, ite_false]; exact hds_digits j (by omega)
    · unfold partialSum; rw [hps_eq h (Nat.le_refl h)]; simp only [ds', ite_true]
      exact hmod
  have hr12 : (R₁ / 3 ^ h) % 3 ≠ (R₂ / 3 ^ h) % 3 :=
    fun heq => hR12_ne ((hlift_eq R₁ R₂ (hR1_mod.trans hR2_mod.symm)).mpr heq)
  have hs01 : (S₀ / 3 ^ h) % 3 ≠ (S₁ / 3 ^ h) % 3 :=
    fun heq => hS01_ne ((hlift_eq S₀ S₁ (hS0_mod.trans hS1_mod.symm)).mpr heq)
  have hr1_lt := Nat.mod_lt (R₁ / 3 ^ h) (by omega : 0 < 3)
  have hr2_lt := Nat.mod_lt (R₂ / 3 ^ h) (by omega : 0 < 3)
  have hs0_lt := Nat.mod_lt (S₀ / 3 ^ h) (by omega : 0 < 3)
  have hs1_lt := Nat.mod_lt (S₁ / 3 ^ h) (by omega : 0 < 3)
  by_cases h10 : (S₀ / 3 ^ h) % 3 = (R₁ / 3 ^ h) % 3
  · left
    exact hmk_surv 0 R₁ (by omega) (QAdic.congrMod_of_mod_eq
      ((hlift_eq S₀ R₁ (hS0_mod.trans hR1_mod.symm)).mpr h10) hS₀)
  · by_cases h11 : (S₁ / 3 ^ h) % 3 = (R₁ / 3 ^ h) % 3
    · left
      exact hmk_surv 1 R₁ (by omega) (QAdic.congrMod_of_mod_eq
        ((hlift_eq S₁ R₁ (hS1_mod.trans hR1_mod.symm)).mpr h11) hS₁)
    · by_cases h20 : (S₀ / 3 ^ h) % 3 = (R₂ / 3 ^ h) % 3
      · right
        exact hmk_surv 0 R₂ (by omega) (QAdic.congrMod_of_mod_eq
          ((hlift_eq S₀ R₂ (hS0_mod.trans hR2_mod.symm)).mpr h20) hS₀)
      · right
        have h21 : (S₁ / 3 ^ h) % 3 = (R₂ / 3 ^ h) % 3 := by omega
        exact hmk_surv 1 R₂ (by omega) (QAdic.congrMod_of_mod_eq
          ((hlift_eq S₁ R₂ (hS1_mod.trans hR2_mod.symm)).mpr h21) hS₁)

/-- Helper for guarded waiting step when all live bank phases `[L, U']` share `m_h(x) = B`:
    prescribing `w = B` (digit 1) or `w = 2 * B` (digit 2) BOTH preserve `BankInv`! -/
theorem bank_common_coin_step {C L U : QPos}
    (hC_lt4 : C.lt (QPos.ofNat 4 (by omega)))
    {h R : Nat} {U' : QPos} {A : QAdic 2}
    (hinv : BankInv 3 2 (by omega) (by omega) C L U h R U' A)
    (iB : Int) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hcommon : ∀ x : QPos, L.le x → x.le U' → rowLeastExp 3 2 (by omega) (by omega) h x = iB) :
    let w := (QAdic.ofScaledWeight 3 2 iB h).scaleNat d
    let A' := A.add w
    ∀ R' : Nat, QAdic.congrMod 3 2 (h + 1) A' R' →
      R' % 3 ^ h = R % 3 ^ h ∧
      BankInv 3 2 (by omega) (by omega) C L U (h + 1) R' U' A' := by
  intro w A' R' hR'
  have hcop : Nat.Coprime 3 2 := by decide
  have hdvd_w : 3 ^ h ∣ w.num :=
    Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num 3 2 iB h) d
  have hRR' : R' % 3 ^ h = R % 3 ^ h :=
    QAdic.mod_eq_of_congrMod (by omega) hcop (QAdic.congrMod_of_add_dvd (by omega) hcop hdvd_w hR') hinv.2.2.1
  refine ⟨hRR', hinv.1, hinv.2.1, hR', ?_, ?_⟩
  · intro x hxU' hxU ⟨ds, hds⟩
    exact hinv.2.2.2.1 x hxU' hxU ⟨ds, validPrefixRep_down_of_step (by omega) (by omega) hcop hdvd_w hinv.2.2.1 hR' hds⟩
  · intro x hxL hxU' ds hds
    have hds_prev := validPrefixRep_down_of_step (by omega) (by omega) hcop hdvd_w hinv.2.2.1 hR' hds
    have hA_eq := hinv.2.2.2.2 x hxL hxU' ds hds_prev
    have hi_x := hcommon x hxL hxU'
    let term_x := (QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) h x) h).scaleNat (ds h)
    have hA_plus_x : QAdic.congrMod 3 2 (h + 1) (A.add term_x) R' :=
      QAdic.congrMod_of_eqVal (by omega) hcop (QAdic.add_eqVal hA_eq (QAdic.eqVal_refl term_x)) hds.2
    have hcancel := QAdic.add_congrMod_cancel (by omega) hcop hA_plus_x hR'
    have hmod : ds h % 3 = d % 3 := by
      have hc := hcancel
      change (((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) h x) h).scaleNat (ds h)).num *
          2 ^ ((QAdic.ofScaledWeight 3 2 iB h).scaleNat d).exp) % 3 ^ (h + 1) =
        (((QAdic.ofScaledWeight 3 2 iB h).scaleNat d).num *
          2 ^ ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) h x) h).scaleNat (ds h)).exp) % 3 ^ (h + 1) at hc
      rw [hi_x] at hc
      exact QAdic.digit_mod_p_same (by omega) hcop hc
    have hds_lt4 : ds h < 4 := validRowDigit_lt_P (p := 3) (q := 2) (K := 2) (by omega) (by omega) hC_lt4 (hds.1 h (by omega))
    have hdeq : ds h = d := unique_digit_of_mod_p (p := 3) (P := 4) hds_lt4 (by omega) (by omega) hmod
    have hterm_eq : QAdic.eqVal 2 term_x w := by
      change QAdic.eqVal 2 ((QAdic.ofScaledWeight 3 2 (rowLeastExp 3 2 (by omega) (by omega) h x) h).scaleNat (ds h))
        ((QAdic.ofScaledWeight 3 2 iB h).scaleNat d)
      rw [hi_x, hdeq]; exact QAdic.eqVal_refl _
    exact QAdic.add_eqVal hA_eq hterm_eq

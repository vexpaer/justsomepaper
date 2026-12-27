/-
  BorceaP1/MainTheorem.lean

  Section 5 Master Assembly of "An Explicit Asymptotic Resolution of Borcea's
  p = 1 Mean Deviation Conjecture":
  - Exact zero-gap 12-strip partition of `[0.0005, 40]` matching Table 1 of `paper.tex`
  - Exhaustive 4-regime partition of `r₁ > 0` for all `n ≥ 80` (in particular `n ≥ 10^3500`)
  - Structured certificate interface `RegimeCertificates` documenting the exact
    boundary between the Lean-verified algebraic core and the analytic / C99 `FE_UPWARD`
    interval-arithmetic certificates in `paper.tex` and `verify/`
  - `main_theorem_no_norm_config`: master refutation assembly
  - `corollary_p1_implies_p2_and_sendov`: unconditional `σ₁ ≤ σ₂ ≤ σ_∞` implication
    extending any Borcea `p = 1` bound to `p = 2` (variance) and `p = ∞` (Sendov)
-/

import BorceaP1.RegimeBounds

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

section TwelveStrips

variable {K : Type} [OrderedField K]

/-- The 13 exact rational endpoints of the 12 Table-1 strips covering `[0.0005, 40]`. -/
def stripEndpoint (K : Type) [OrderedField K] : Fin 13 → K
  | ⟨0, _⟩  => ofNat K 5 / ofNat K 10000    -- 0.0005
  | ⟨1, _⟩  => ofNat K 1 / ofNat K 1000     -- 0.001
  | ⟨2, _⟩  => ofNat K 3 / ofNat K 1000     -- 0.003
  | ⟨3, _⟩  => ofNat K 1 / ofNat K 100      -- 0.01
  | ⟨4, _⟩  => ofNat K 4 / ofNat K 100      -- 0.04
  | ⟨5, _⟩  => ofNat K 105 / ofNat K 100    -- 1.05
  | ⟨6, _⟩  => ofNat K 2                    -- 2
  | ⟨7, _⟩  => ofNat K 4                    -- 4
  | ⟨8, _⟩  => ofNat K 10                   -- 10
  | ⟨9, _⟩  => ofNat K 22                   -- 22
  | ⟨10, _⟩ => ofNat K 28                   -- 28
  | ⟨11, _⟩ => ofNat K 34                   -- 34
  | ⟨12, _⟩ => ofNat K 40                   -- 40

/-- Membership in the `k`-th closed Table-1 strip `[e_k, e_{k+1}]`. -/
def InStrip (k : Fin 12) (r : K) : Prop :=
  stripEndpoint K k.castSucc ≤ r ∧ r ≤ stripEndpoint K k.succ

private theorem nat_div_lt_nat_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    ofNat K a / ofNat K b < ofNat K c / ofNat K d := by
  have hb' : (0 : K) < ofNat K b := ofNat_pos hb
  have hd' : (0 : K) < ofNat K d := ofNat_pos hd
  rw [div_lt_iff hb', div_mul_eq_mul_div, lt_div_iff hd', ← ofNat_mul, ← ofNat_mul]
  exact ofNat_lt_ofNat h

private theorem nat_div_lt_nat {a b c : Nat} (hb : 0 < b) (h : a < c * b) :
    ofNat K a / ofNat K b < ofNat K c := by
  have hb' : (0 : K) < ofNat K b := ofNat_pos hb
  rw [div_lt_iff hb', ← ofNat_mul]
  exact ofNat_lt_ofNat h

/-- Every adjacent pair of Table-1 strip endpoints is strictly ordered: `e_k < e_{k+1}`. -/
theorem strip_endpoints_strictly_increasing (k : Fin 12) :
    stripEndpoint K k.castSucc < stripEndpoint K k.succ := by
  match k with
  | ⟨0, _⟩  => exact nat_div_lt_nat_div (by omega) (by omega) (by omega)
  | ⟨1, _⟩  => exact nat_div_lt_nat_div (by omega) (by omega) (by omega)
  | ⟨2, _⟩  => exact nat_div_lt_nat_div (by omega) (by omega) (by omega)
  | ⟨3, _⟩  => exact nat_div_lt_nat_div (by omega) (by omega) (by omega)
  | ⟨4, _⟩  => exact nat_div_lt_nat_div (by omega) (by omega) (by omega)
  | ⟨5, _⟩  => exact nat_div_lt_nat (by omega) (by omega)
  | ⟨6, _⟩  => exact ofNat_lt_ofNat (by omega)
  | ⟨7, _⟩  => exact ofNat_lt_ofNat (by omega)
  | ⟨8, _⟩  => exact ofNat_lt_ofNat (by omega)
  | ⟨9, _⟩  => exact ofNat_lt_ofNat (by omega)
  | ⟨10, _⟩ => exact ofNat_lt_ofNat (by omega)
  | ⟨11, _⟩ => exact ofNat_lt_ofNat (by omega)

/-- **Zero-Gap 12-Strip Cover Theorem**:
    Every `r ∈ [0.0005, 40]` belongs to at least one of the 12 closed Table-1 strips. -/
theorem twelve_strip_zero_gap_cover {r : K}
    (hlo : ofNat K 5 / ofNat K 10000 ≤ r) (hhi : r ≤ ofNat K 40) :
    ∃ k : Fin 12, InStrip k r := by
  have step : ∀ (j : Nat) (hj : j ≤ 12),
      stripEndpoint K ⟨j, by omega⟩ ≤ r → r ≤ stripEndpoint K ⟨12, by omega⟩ →
      ∃ k : Fin 12, InStrip k r := by
    intro j
    -- Reverse induction from j = 12 down to 0 via fuel = 12 - j
    have haux : ∀ (fuel : Nat) (idx : Nat) (hidx : idx + fuel = 12),
        stripEndpoint K ⟨idx, by omega⟩ ≤ r → r ≤ stripEndpoint K ⟨12, by omega⟩ →
        ∃ k : Fin 12, InStrip k r := by
      intro fuel
      induction fuel with
      | zero =>
          intro idx hidx hge hle
          have h12 : idx = 12 := by omega
          subst h12
          have heq : r = stripEndpoint K ⟨12, by omega⟩ := le_antisymm hle hge
          refine ⟨⟨11, by omega⟩, ?_, ?_⟩
          · rw [heq]; exact le_of_lt (strip_endpoints_strictly_increasing ⟨11, by omega⟩)
          · rw [heq]; exact le_refl _
      | succ f ih =>
          intro idx hidx hge hle
          by_cases hnext : r ≤ stripEndpoint K ⟨idx + 1, by omega⟩
          · exact ⟨⟨idx, by omega⟩, hge, hnext⟩
          · exact ih (idx + 1) (by omega) (le_of_lt (lt_of_not_le hnext)) hle
    intro hj hge hle
    exact haux (12 - j) j (by omega) hge hle
  exact step 0 (by omega) hlo hhi

/-- **Exhaustive 4-Regime Partition of `(0, ∞)`**:
    For every `nK ≥ 80` (so `40 ≤ nK / 2`, in particular for all `n ≥ 10^3500`)
    and every `r₁ > 0`, `r₁` lies in one of the four proof regimes. -/
theorem four_regime_exhaustive_partition {nK r1 : K}
    (_hn : ofNat K 80 ≤ nK) (_hr1 : (0 : K) < r1) :
    r1 ≤ ofNat K 5 / ofNat K 10000 ∨
    (∃ k : Fin 12, InStrip k r1) ∨
    (ofNat K 40 ≤ r1 ∧ r1 ≤ nK / ofNat K 2) ∨
    nK / ofNat K 2 < r1 := by
  by_cases h1 : r1 ≤ ofNat K 5 / ofNat K 10000
  · exact Or.inl h1
  · have h1' : ofNat K 5 / ofNat K 10000 ≤ r1 := le_of_lt (lt_of_not_le h1)
    by_cases h2 : r1 ≤ ofNat K 40
    · exact Or.inr (Or.inl (twelve_strip_zero_gap_cover h1' h2))
    · have h2' : ofNat K 40 ≤ r1 := le_of_lt (lt_of_not_le h2)
      by_cases h3 : r1 ≤ nK / ofNat K 2
      · exact Or.inr (Or.inr (Or.inl ⟨h2', h3⟩))
      · exact Or.inr (Or.inr (Or.inr (lt_of_not_le h3)))

end TwelveStrips

/-! ## Master Assembly & Unconditional `σ₁ ≤ σ₂ ≤ σ_∞` Corollaries -/

section MasterAssembly

variable {K : Type} [OrderedFieldWithSqrt K]

/-- Structured certificate bundle representing the four analytic / directed-rounding
    regime exclusions of Sections 4–5 of `paper.tex` (and `verify/`). -/
structure RegimeCertificates {m : Nat} (C : NormConfig K m) : Prop where
  refute_regime1 : C.r1 ≤ ofNat K 5 / ofNat K 10000 → False
  refute_regime2 : ∀ k : Fin 12, InStrip k C.r1 → False
  refute_regime3 : ofNat K 40 ≤ C.r1 → C.r1 ≤ C.nK / ofNat K 2 → False
  refute_regime4 : C.nK / ofNat K 2 < C.r1 → False

/-- **Master Assembly (Theorem 1 Skeleton)**:
    For every degree `n = m + 1 ≥ 80` (in particular all `n ≥ 10^3500`),
    no normalized Borcea `p = 1` counterexample `NormConfig K m` can survive the
    four regime exclusions. -/
theorem main_theorem_no_norm_config {m : Nat} (hm79 : 79 ≤ m)
    (C : NormConfig K m) (cert : RegimeCertificates C) : False := by
  have hn80 : ofNat K 80 ≤ C.nK := ofNat_le_ofNat (by omega)
  match four_regime_exhaustive_partition hn80 C.r1_pos with
  | Or.inl h1 => exact cert.refute_regime1 h1
  | Or.inr (Or.inl ⟨k, hk⟩) => exact cert.refute_regime2 k hk
  | Or.inr (Or.inr (Or.inl ⟨hlo, hhi⟩)) => exact cert.refute_regime3 hlo hhi
  | Or.inr (Or.inr (Or.inr h4)) => exact cert.refute_regime4 h4

/-- **Corollary (Borcea `p = 1` implies `p = 2` Variance Conjecture and Sendov's `p = ∞` Conjecture)**:
    In any `OrderedFieldWithSqrt K`, if a critical point `ζ` lies within the `L¹` mean
    deviation `σ₁(z; b)` of a root `a`, then it automatically lies within:
    1. the `L²` quadratic deviation `σ₂(z; b)`, and
    2. every `L^∞` radius `M` bounding `|z_j - b| ≤ M` (Sendov's conjecture). -/
theorem corollary_p1_implies_p2_and_sendov {n : Nat} (hn : 0 < n)
    (z : Fin n → Cx K) (a ζ b : Cx K) (M : K)
    (hM : ∀ j : Fin n, absC (z j - b) ≤ M)
    (hp1 : absC (a - ζ) ≤ fsum n (fun j => absC (z j - b)) / ofNat K n) :
    absC (a - ζ) ≤ sqrt (fsum n (fun j => normSq (z j - b)) / ofNat K n) ∧
    absC (a - ζ) ≤ M :=
  ⟨le_trans hp1 (mean_dev_le_quad_var hn z b),
   le_trans hp1 (mean_dev_le_max_dev hn z b M hM)⟩

end MasterAssembly

end BorceaP1

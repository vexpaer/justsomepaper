module
public import MO469031.IsbellCore
public import MO469031.MonoidRecovery
public import MO469031.SelfDualIdeals
public import MO469031.SemilatticeS2
public section

namespace MO469031
theorem mo_469031_pillar1_monoid_recovery (A : Type) [Monoid A] :
    IsIsbellSelfDual (terminalLeft A) ∧
    (IsIsbellSelfDual (initialLeft A) ↔ ∀ z : A, ¬ IsLeftZero z) ∧
    (IsTorsionless (trivialTwoLeft A) ↔
      ∃ r1 r2 : A, r1 ≠ r2 ∧ IsRightZero r1 ∧ IsRightZero r2) ∧
    (¬ IsIsbellSelfDual (initialLeft L2_1) ∧ IsIsbellSelfDual (initialLeft R2_1) ∧
     ¬ IsTorsionless (trivialTwoLeft L2_1) ∧ IsTorsionless (trivialTwoLeft R2_1)) :=
  ⟨terminal_isbellSelfDual A,
   initial_isbellSelfDual_iff_no_leftZero A,
   trivialTwo_torsionless_iff_two_rightZeros A,
   L2_R2_asymmetry⟩

theorem mo_469031_pillar2_selfDual_and_torsionless (A : Type) [Monoid A] (X : LeftAct A) :
    (IsTorsionless X ↔ ∃ (I : Type) (ι : LeftHom X (powerAct A I)),
      ∀ x1 x2 : X.X, ι.toFun x1 = ι.toFun x2 → x1 = x2) ∧
    (∀ e : A, Monoid.mul e e = e → IsIsbellSelfDual (principalLeftIdeal A e)) ∧
    (∀ m k : Nat, k ≤ m → IsIsbellSelfDual (nilpIdealAct m k)) ∧
    (∀ m : Nat, ∀ e : NilpMon m, Monoid.mul e e = e → e = none ∨ e = Monoid.one) ∧
    IsIsbellSelfDual C2Coprod :=
  ⟨torsionless_iff_embeds_power X,
   fun _ he => idempotent_ideal_isbellSelfDual he,
   nilpMon_ideal_isbellSelfDual,
   nilpMon_idempotents,
   C2_coprod_isbellSelfDual⟩

theorem mo_469031_pillar3_S2_complete_classification (X : LeftAct S2) :
    (IsTorsionless X ↔ ∀ x y : X.X, IsFix X x → IsFix X y → x = y) ∧
    (IsEtaSurj X ↔ Nonempty X.X ∧ ∀ a b : X.X, ¬ IsFix X a → ¬ IsFix X b → a = b) ∧
    (Nonempty (IsbellAlg X) ↔ ∃ I : Type, Nonempty (LeftIso X (powerAct S2 I))) ∧
    (Nonempty (IsbellAlg (powerAct S2 Bool)) ∧ ¬ IsIsbellSelfDual (powerAct S2 Bool)) ∧
    (IsTorsionless S2Pointed3 ∧ ¬ Nonempty (IsbellAlg S2Pointed3)) :=
  ⟨S2_torsionless_iff X,
   S2_etaSurj_iff X,
   S2_isbellAlg_iff_power X,
   S2_power2_alg_not_selfDual,
   S2_pointed3_torsionless_no_alg⟩
end MO469031

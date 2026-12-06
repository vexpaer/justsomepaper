module
public import MO514527.Basic
public import MO514527.IntConstruction
public import MO514527.NoShiftCounterexample

@[expose] public section

namespace MO514527

theorem mo514527_complete_resolution :
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am) ^ (ap + zm) = 1) ∧
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am + 1) ^ (ap + zm) = 1) ∧
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), 2 ^ ((ap + zm) * (zp + am)) = 1) ∧
    IsZero IntNoShiftCat zeroNoShiftObj ∧
    (¬ ∃ (P : IntNoShiftObj), Nonempty (IsBinaryProduct IntNoShiftCat witnessA witnessB P)) ∧
    (¬ ∃ (S : IntNoShiftObj),
      Nonempty (IsBinaryCoproduct IntNoShiftCat (witnessA.2, witnessA.1) (witnessB.2, witnessB.1) S)) :=
  ⟨non_absorbing_finset_no_terminal,
   non_absorbing_pfn_no_terminal,
   non_absorbing_rel_no_terminal,
   intNoShift_has_zero,
   noShift_int_no_binary_product,
   noShift_int_no_binary_coproduct⟩

end MO514527

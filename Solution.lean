module

public import WellIndumatchedGirth11.Proof

public section

namespace WellIndumatchedGirth11
namespace SimpleGraph

/-- The published Conjecture 4.1, with mathematical priority credited separately. -/
theorem cycle_unique {n : Nat} (G : SimpleGraph n)
    (hconn : Connected G) (hg : HasGirth11 G) (hwi : WellIndumatched G) :
    IsIsoToC11 G := by
  exact akbari_conjecture_4_1 G hconn hg hwi

/-- Complete equivalence, including that C11 itself has the stated properties. -/
theorem characterization {n : Nat} (G : SimpleGraph n) :
    (Connected G ∧ HasGirth11 G ∧ WellIndumatched G) ↔ IsIsoToC11 G := by
  exact akbari_conjecture_4_1_iff G

/-- On connected graphs of exact girth eleven, being well-indumatched is equivalent
to every maximal induced matching having the specific cardinality three. -/
theorem all_maximal_card_three {n : Nat} (G : SimpleGraph n)
    (hconn : Connected G) (hg : HasGirth11 G) :
    WellIndumatched G ↔
      ∀ M : List (Fin n × Fin n), IsMaximalIM G M → M.length = 3 := by
  constructor
  · intro hwi M hM
    exact maximal_length_of_iso G (akbari_conjecture_4_1 G hconn hg hwi) M hM
  · intro h M₁ M₂ h₁ h₂
    exact (h M₁ h₁).trans (h M₂ h₂).symm

end SimpleGraph
end WellIndumatchedGirth11

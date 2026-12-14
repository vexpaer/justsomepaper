import HararyESVM.Basic
import HararyESVM.Construction
import HararyESVM.Impossibility

namespace HararyESVM

/-- Zhang–Wang (2015), Conjecture 5.1: every single cubic Harary graph
    H_{3,8k+4} with k ≥ 1 admits an E-super vertex magic total labeling.
    Wang (2025), Conjecture 1 concerns the distinct multi-copy problem
    t H_{3,n} with t ≥ 2, which is not proved here. -/
theorem zhang_wang_2015_conjecture_5_1 (k : Nat) (hk : k ≥ 1) :
    IsESuperVertexMagicTotal (2 * k + 1) (by omega) :=
  harary_H3_4m_esvmt (2 * k + 1) (by omega)

/-- Complete characterization of H_{3,4m}: E-SVMT existence iff m ≥ 2. -/
theorem harary_H3_4m_iff (m : Nat) (hm : m ≥ 1) :
    IsESuperVertexMagicTotal m hm ↔ m ≥ 2 := by
  constructor
  · intro hesvmt
    by_cases h1 : m = 1
    · subst h1
      exact False.elim (not_esvmt_H3_4 hesvmt)
    · omega
  · intro hm2
    exact harary_H3_4m_esvmt m hm2

#print axioms harary_H3_4m_esvmt
#print axioms zhang_wang_2015_conjecture_5_1
#print axioms harary_H3_4m_iff

end HararyESVM

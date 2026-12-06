module
public import ZombiePendant.Counterexample

public section

namespace ZombiePendant

namespace FinGraph

variable {n : Nat}

theorem zombiesWin_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) (k : Nat)
    (hW : G.ZombiesWin k) : (G.addPendant v).ZombiesWin k := proved_zombiesWin_addPendant G hC v k hW

theorem zombiesWin_one_iff_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) :
    (G.addPendant v).ZombiesWin 1 ↔ G.ZombiesWin 1 := proved_zombiesWin_one_iff_addPendant G hC v

end FinGraph

namespace Counterexample

open FinGraph

theorem bartier_et_al_question_4_1_disproved :
    ∃ (n : Nat) (G : FinGraph n) (v : Fin n),
      G.Connected ∧
      (¬ G.ZombiesWin 2 ∧ G.ZombiesWin 3) ∧
      (¬ (G.addPendant v).ZombiesWin 1 ∧ (G.addPendant v).ZombiesWin 2) :=
  ⟨10, G10, anchor2, connected_G10, ⟨z10_gt_two, z10_le_three⟩, ⟨z11_gt_one, z11_le_two⟩⟩

end Counterexample

end ZombiePendant

module
public import Pseudograph.Lovasz
@[expose] public section

namespace Pseudograph
open Classical
noncomputable def pCompSize {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Nat :=
  countFin (fun w : Fin V => decide (PReachable G S T r w))

noncomputable def qOddCut {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isPRep G S T r ∧ eCT G S T r % 2 = 1))

noncomputable def qOddOrderCut {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isPRep G S T r ∧ (pCompSize G S T r + eCT G S T r) % 2 = 1))
end Pseudograph

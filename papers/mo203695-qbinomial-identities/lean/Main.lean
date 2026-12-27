import MO203695Lean.FieldBasic
import MO203695Lean.QBinomial
import MO203695Lean.Conjecture2
import MO203695Lean.QHypergeometric
import MO203695Lean.QHypergeometricAdv
import MO203695Lean.Conjecture1

namespace MO203695

open Conjecture1

section MainTheorems

variable {K : Type} [F : CommField K]

/--
Bundles the two MathOverflow 203695 conjectures and three companion identities.
Conjecture 2 uses the original q-Pochhammer right-hand side defined by rhs2
in Conjecture2.lean (including the separate k = 0 case).
The Cigler base identity is known prior work; the companion r-variant here
uses exponent 3 * binom(j, 2) and is derived in this development.
The companion involution cancellation is related to Prodinger (2020), §2.
-/
theorem mo_203695_main_theorem {q : K} (hq : isGenericQ q) (n k : Nat) (hkn : k ≤ n) :
    (lhs1 q n k = rhs1 q n k) ∧
    (lhs2 q n k = rhs2 q n k) ∧
    (ciglerC q n k = qBinom q n k) ∧
    (ciglerInvSum q n k = 0) ∧
    (ciglerR q n k = q ^ k * qBinom q n k) :=
  ⟨mo_203695_conjecture1 hq n k hkn,
   mo_203695_conjecture2 hq n k hkn,
   cigler_base_identity hq n k hkn,
   cigler_involution_zero hq n k,
   cigler_r_identity hq n k hkn⟩

end MainTheorems

end MO203695

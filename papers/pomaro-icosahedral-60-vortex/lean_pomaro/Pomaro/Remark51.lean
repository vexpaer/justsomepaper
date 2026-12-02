/-
  Pomaro/Remark51.lean
  Formal proof of Remark 5.1 edge monotonicity over any OrderedFieldSqrt5 F:
  all 6 stripped edge derivatives (ds12, dt12, ds13, dt13, ds23, dt23) and the
  E23 norm-squared polynomial D23 are strictly nonzero on their full intervals.
-/

import Pomaro.Certificates

namespace Pomaro

def ds12Red : List (Int × Int) := [(-1, -1), (0, 2)]
def dt12Red : List (Int × Int) := [(-12, -22), (-75, 19), (75, 75), (0, -50)]
def ds13Red : List (Int × Int) := [(5, 3), (0, -6)]
def dt13Red : List (Int × Int) := [(160, 86), (-25, -97), (25, -225), (0, 150)]
def ds23Red : List (Int × Int) := [(161, 72), (-284, -127), (161, 72), (-29, -13)]
def dt23Red : List (Int × Int) := [(196651, 87945), (-828215, -370389), (1515598, 677796), (-1564199, -699531), (983899, 440013), (-376880, -168546), (81142, 36288), (-7526, -3366)]
def d23Poly : List (Int × Int) := [(21, 9), (-28, -12), (12, 4)]

section Remark51Theorems
variable {F : Type} [OrderedFieldSqrt5 F]

theorem ds12Red_ne_zero (u : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ u) (hhi : u ≤ᶠ ofInt 13 /ᶠ ofInt 100) :
    evalPoly5 ds12Red u ≠ fzero :=
  mobius5_no_roots ds12Red 0 1 13 100 (by omega) (by omega) (by omega)
    (Or.inr (by decide)) (by decide) u hlo hhi

theorem dt12Red_ne_zero (u : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ u) (hhi : u ≤ᶠ ofInt 13 /ᶠ ofInt 100) :
    evalPoly5 dt12Red u ≠ fzero :=
  mobius5_no_roots dt12Red 0 1 13 100 (by omega) (by omega) (by omega)
    (Or.inr (by decide)) (by decide) u hlo hhi

theorem ds13Red_ne_zero (v : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ v) (hhi : v ≤ᶠ ofInt 7 /ᶠ ofInt 25) :
    evalPoly5 ds13Red v ≠ fzero :=
  mobius5_no_roots ds13Red 0 1 7 25 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) v hlo hhi

theorem dt13Red_ne_zero (v : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ v) (hhi : v ≤ᶠ ofInt 7 /ᶠ ofInt 25) :
    evalPoly5 dt13Red v ≠ fzero :=
  mobius5_no_roots dt13Red 0 1 7 25 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) v hlo hhi

theorem ds23Red_ne_zero (lam : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ lam) (hhi : lam ≤ᶠ ofInt 1 /ᶠ ofInt 1) :
    evalPoly5 ds23Red lam ≠ fzero :=
  mobius5_no_roots ds23Red 0 1 1 1 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) lam hlo hhi

theorem dt23Red_ne_zero (lam : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ lam) (hhi : lam ≤ᶠ ofInt 1 /ᶠ ofInt 1) :
    evalPoly5 dt23Red lam ≠ fzero :=
  mobius5_no_roots dt23Red 0 1 1 1 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) lam hlo hhi

theorem d23Poly_ne_zero (lam : F) (hlo : ofInt 0 /ᶠ ofInt 1 ≤ᶠ lam) (hhi : lam ≤ᶠ ofInt 1 /ᶠ ofInt 1) :
    evalPoly5 d23Poly lam ≠ fzero :=
  mobius5_no_roots d23Poly 0 1 1 1 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) lam hlo hhi

end Remark51Theorems
end Pomaro

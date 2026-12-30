import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import SpinFlipEnvelope
import SpinFlipRankClipping
import ShiftedSpinFlipThm1
import ShiftedSpinFlipCertificate
import CornerCompressionThm1

/-!
Rank-Five Corner Compression (Part 2/2):
Theorem 2 (Exact 907-node pure-integer dyadic certificate at `D = 1024, DY = 128` proving
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 3173/100`, unconditionally bridging Theorem 1 corner compression,
shifted spin-flip spectral clipping, and `BranchParityRigidity.thm1_sharper_universal_A4`)
and Section 3 (Improved uniform rank-five lower bound `m_* = -364442089/18607241600` and
strict mass lower bounds `> 0.1545`, `> 0.1843`, `> 0.1962` at `F = 0.7476, 0.74765, 0.74767`).

Corresponds to Sections 2–3 of
`papers/isotropic-zero-error-schmidt/rank-five-corner-compression/`
(`main 8f3d26c0ee1fed77846cab0cd19233a6f3ee672c`).
Note: `PC-91399` / `#13865` rank-five endpoint remains open (not claimed here).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip

namespace IsotropicZeroErrorSchmidt.CornerCompression

/-! ## Section 1: Pure-Integer Dyadic Certificate Tree (`D = 1024`, `DY = 128`, kernel `rfl`) -/

def cD : ℤ := 1024
def cD2 : ℤ := 1048576
def cDY : ℤ := 128
def cN : ℤ := 434515
def cM : ℤ := 388476
def cHN : ℤ := 3672157
def cHM : ℤ := 648000
def cTN : ℤ := 3173
def cTD : ℤ := 100

/-- Dyadic certificate tree for Theorem 2 (`D = 1024, DY = 128`, 907 nodes, 454 leaves). -/
inductive CertTree where
  | triv (q : ℤ)
  | proj (q0 e r_dist : ℤ) (steps : List (ℤ × ℤ))
  | shift (q0 Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8)
  | projShift (q0 e r_dist : ℤ) (steps : List (ℤ × ℤ)) (Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8)
  | split (ax : Fin 4) (mid : ℤ) (left right : CertTree)

def evalQuadZ (a b m : ℤ) : ℤ :=
  a * m * m + b * m

def pairMaxQuadZ (a b0 b1 l0 h0 l1 h1 : ℤ) : ℤ :=
  let yA := min h1 (8 * cD - l0)
  let mA := max (evalQuadZ a b0 l0 + evalQuadZ a b1 l1)
                (evalQuadZ a b0 l0 + evalQuadZ a b1 yA)
  let mB1 :=
    if l1 ≤ 8 * cD - h0 then
      let yB1 := min h1 (8 * cD - h0)
      max (evalQuadZ a b0 h0 + evalQuadZ a b1 l1)
          (evalQuadZ a b0 h0 + evalQuadZ a b1 yB1)
    else mA
  let mB2 :=
    if 8 * cD - h0 ≤ h1 then
      let yLo := max l1 (8 * cD - h0)
      let yHi := min h1 (8 * cD - l0)
      max (evalQuadZ a b0 (8 * cD - yLo) + evalQuadZ a b1 yLo)
          (evalQuadZ a b0 (8 * cD - yHi) + evalQuadZ a b1 yHi)
    else mA
  max mA (max mB1 mB2)

def pairMaxSqZ (l0 h0 l1 h1 : ℤ) : ℤ :=
  pairMaxQuadZ 1 0 0 l0 h0 l1 h1

def pairDistZ (l0 h0 l1 h1 : ℤ) : ℤ :=
  pairMaxQuadZ 1 (-8 * cD) (-8 * cD) l0 h0 l1 h1 + 32 * cD2

def signedSumY (Y0 Y1 Y2 Y3 : ℤ) (v : Fin 8) : ℤ :=
  match v.1 with
  | 0 => |Y0 + Y1 + Y2 + Y3|
  | 1 => |Y0 - Y1 + Y2 + Y3|
  | 2 => |Y0 + Y1 - Y2 + Y3|
  | 3 => |Y0 - Y1 - Y2 + Y3|
  | 4 => |Y0 + Y1 + Y2 - Y3|
  | 5 => |Y0 - Y1 + Y2 - Y3|
  | 6 => |Y0 + Y1 - Y2 - Y3|
  | _ => |Y0 - Y1 - Y2 - Y3|

def gTermY (Y0 Y1 Y2 Y3 : ℤ) (a b c v : Fin 8) : ℤ :=
  let e := signedSumY Y0 Y1 Y2 Y3 v
  if v == a || v == b || v == c then e * e
  else
    let d := max 0 (e - 8 * cDY)
    d * d

def gSumY (Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8) : ℤ :=
  gTermY Y0 Y1 Y2 Y3 a b c 0 + gTermY Y0 Y1 Y2 Y3 a b c 1 +
  gTermY Y0 Y1 Y2 Y3 a b c 2 + gTermY Y0 Y1 Y2 Y3 a b c 3 +
  gTermY Y0 Y1 Y2 Y3 a b c 4 + gTermY Y0 Y1 Y2 Y3 a b c 5 +
  gTermY Y0 Y1 Y2 Y3 a b c 6 + gTermY Y0 Y1 Y2 Y3 a b c 7

def minCheckOneY (Y0 Y1 Y2 Y3 : ℤ) (a b c v : Fin 8) : Bool :=
  if v == a || v == b || v == c then true
  else
    let ev := signedSumY Y0 Y1 Y2 Y3 v
    decide (signedSumY Y0 Y1 Y2 Y3 a ≤ ev) &&
    decide (signedSumY Y0 Y1 Y2 Y3 b ≤ ev) &&
    decide (signedSumY Y0 Y1 Y2 Y3 c ≤ ev)

def minCheckY (Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8) : Bool :=
  (a != b) && (a != c) && (b != c) &&
  minCheckOneY Y0 Y1 Y2 Y3 a b c 0 && minCheckOneY Y0 Y1 Y2 Y3 a b c 1 &&
  minCheckOneY Y0 Y1 Y2 Y3 a b c 2 && minCheckOneY Y0 Y1 Y2 Y3 a b c 3 &&
  minCheckOneY Y0 Y1 Y2 Y3 a b c 4 && minCheckOneY Y0 Y1 Y2 Y3 a b c 5 &&
  minCheckOneY Y0 Y1 Y2 Y3 a b c 6 && minCheckOneY Y0 Y1 Y2 Y3 a b c 7

def qCheckZ (q l0 l1 l2 l3 : ℤ) : Bool :=
  decide (0 ≤ q) &&
  decide (0 ≤ l0) && decide (0 ≤ l1) && decide (0 ≤ l2) && decide (0 ≤ l3) &&
  ((q == 0) ||
   decide (q ≤ l0 + l1 + l2 + l3 - 9 * cD) ||
   decide (856 * cD2 + 32 * cD * q + 18 * q * q ≤
           25 * (l0 * l0 + l1 * l1 + l2 * l2 + l3 * l3)))

def checkProjStepList (a_hi dist e r_dist : ℤ) : ℤ → List (ℤ × ℤ) → Option ℤ
  | q_cur, [] => some q_cur
  | q_cur, (r_odd, q_new) :: rest =>
    if decide (0 ≤ r_odd) && decide (0 ≤ q_new) &&
       decide (cM * (cTD * cHM * a_hi - cTN * cHM * cD2 - cTD * cHN * q_cur * q_cur) ≤
               cTD * cHM * cN * (r_odd * r_odd - dist)) then
      let u_o := min (8 * cD2) ((r_odd + e) * (r_odd + e))
      let u_1 := min (4 * cD2) (min u_o ((r_dist + e) * (r_dist + e)))
      if decide (2 * (q_new + e) * (q_new + e) ≤ max (2 * cD2) (18 * cD2 - 2 * u_1 - u_o)) then
        checkProjStepList a_hi dist e r_dist q_new rest
      else none
    else none

def checkProj (l0 l1 a_hi dist e r_dist q0 : ℤ) (steps : List (ℤ × ℤ)) : Option ℤ :=
  if decide (0 ≤ e) && decide (0 ≤ r_dist) &&
     decide (16 * max 0 (8 * cD - l0 - l1) * cD ≤ e * e) &&
     decide (dist ≤ r_dist * r_dist) then
    checkProjStepList a_hi dist e r_dist q0 steps
  else none

def shiftLeafCheck (l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8) : Bool :=
  minCheckY Y0 Y1 Y2 Y3 a b c &&
  let qa := (cM + cN) * cDY * cDY
  let b0 := -2 * cN * cD * cDY * Y0
  let b1 := -2 * cN * cD * cDY * Y1
  let b2 := -2 * cN * cD * cDY * Y2
  let b3 := -2 * cN * cD * cDY * Y3
  let pm := pairMaxQuadZ qa b0 b1 l0 h0 l1 h1
  let v2 := max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2)
  let v3 := max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3)
  let cub := pm + v2 + v3
  let ysq := Y0 * Y0 + Y1 * Y1 + Y2 * Y2 + Y3 * Y3
  let G := gSumY Y0 Y1 Y2 Y3 a b c
  decide (cTD * (cHM * (8 * cub + 8 * cN * cD2 * ysq - cN * cD2 * G) -
      8 * cM * cHN * cDY * cDY * qf * qf) ≤
    cTN * 8 * cM * cHM * cD2 * cDY * cDY)

def checkTree (tree : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ) : Bool :=
  let l3' := l3
  let l2' := max l2 l3
  let l1' := max l1 l2'
  let l0' := max l0 l1'
  let h0' := min h0 (8 * cD - l1')
  let h1' := min h1 (min h0' (8 * cD - l0'))
  let h2' := min h2 (min h1' (9 * cD - l0' - l1'))
  let h3' := min h3 h2'
  match tree with
  | .triv q0 =>
    qCheckZ q0 l0' l1' l2' l3' &&
    let a_hi := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
    decide (cTD * (cHM * a_hi - cHN * q0 * q0) ≤ cTN * cHM * cD2)
  | .proj q0 e r_dist steps =>
    qCheckZ q0 l0' l1' l2' l3' &&
    let a_hi := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
    let dist := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
    match checkProj l0' l1' a_hi dist e r_dist q0 steps with
    | some qf => decide (cTD * (cHM * a_hi - cHN * qf * qf) ≤ cTN * cHM * cD2)
    | none => false
  | .shift q0 Y0 Y1 Y2 Y3 a b c =>
    qCheckZ q0 l0' l1' l2' l3' &&
    shiftLeafCheck l0' l1' l2' l3' h0' h1' h2' h3' q0 Y0 Y1 Y2 Y3 a b c
  | .projShift q0 e r_dist steps Y0 Y1 Y2 Y3 a b c =>
    qCheckZ q0 l0' l1' l2' l3' &&
    let a_hi := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
    let dist := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
    match checkProj l0' l1' a_hi dist e r_dist q0 steps with
    | some qf => shiftLeafCheck l0' l1' l2' l3' h0' h1' h2' h3' qf Y0 Y1 Y2 Y3 a b c
    | none => false
  | .split ax mid L R =>
    match ax.1 with
    | 0 => checkTree L l0' l1' l2' l3' mid h1' h2' h3' &&
           checkTree R mid l1' l2' l3' h0' h1' h2' h3'
    | 1 => checkTree L l0' l1' l2' l3' h0' mid h2' h3' &&
           checkTree R l0' mid l2' l3' h0' h1' h2' h3'
    | 2 => checkTree L l0' l1' l2' l3' h0' h1' mid h3' &&
           checkTree R l0' l1' mid l3' h0' h1' h2' h3'
    | _ => checkTree L l0' l1' l2' l3' h0' h1' h2' mid &&
           checkTree R l0' l1' l2' mid h0' h1' h2' h3'

private abbrev T := CertTree.triv
private abbrev J := CertTree.proj
private abbrev S := CertTree.shift
private abbrev K := CertTree.projShift
private abbrev P := CertTree.split

def certTree : CertTree :=
  (P 0 2560 (T 0) (P 1 2560 (P 0 3840 (S 0 640 256 256 256 7 3 5) (P 1 1280 (T 0) (P 2 1280 
  (S 0 728 312 104 104 7 3 5) (P 3 1280 (S 0 896 384 384 128 7 3 5) (S 0 1008 432 432 432 7 3 5)
  )))) (P 2 2048 (P 0 3840 (P 2 1024 (T 0) (S 0 640 640 307 205 3 5 1)) (P 2 1024 (P 1 3456 
  (P 0 4480 (S 0 696 366 122 90 7 3 5) (P 2 512 (S 0 1080 677 58 58 7 3 5) (P 3 512 
  (S 0 1016 613 205 26 7 3 5) (P 1 3008 (S 0 1144 626 173 173 7 3 5) (P 0 4800 (P 2 768 
  (P 1 3232 (S 0 754 507 104 104 7 3 5) (P 0 4640 (S 0 962 688 144 144 7 3 5) (P 2 640 
  (P 1 3344 (S 0 1126 740 130 130 7 3 5) (P 0 4720 (P 2 576 (S 0 1117 701 58 122 7 5 3) 
  (P 3 576 (S 0 1117 669 137 26 7 3 5) (P 1 3400 (S 0 1000 674 122 122 7 3 5) (P 0 4680 
  (S 0 1017 675 137 137 7 3 5) (P 2 608 (S 16 1122 611 5 101 7 5 3) (S 48 850 491 140 137 7 3 5)
  ))))) (P 2 576 (S 0 1199 765 58 122 7 5 3) (P 3 576 (S 0 1199 765 137 26 7 3 5) (P 1 3400 
  (S 0 1135 695 73 137 7 5 3) (P 0 4756 (P 2 608 (S 56 1354 771 5 37 7 5 3) (P 3 608 
  (S 88 1242 763 148 5 7 3 5) (P 1 3428 (S 120 1130 768 140 140 7 3 5) 
  (J 148 850 1305 [(1832,433),(1587,657)])))) (J 92 768 1338 [(1897,532),(1486,875)]))))))) 
  (P 3 640 (P 1 3344 (S 0 1126 676 158 130 7 3 5) (P 0 4720 (P 2 704 (P 3 576 
  (S 0 1085 669 151 58 7 3 5) (P 1 3400 (S 0 1053 695 151 137 7 3 5) 
  (S 40 837 499 191 105 7 3 5))) (S 0 1053 701 230 66 7 3 5)) (P 2 704 (P 3 576 
  (S 0 1167 733 151 26 7 3 5) (P 1 3400 (S 64 1135 727 151 105 7 3 5) (P 0 4756 (P 2 672 
  (P 3 608 (S 120 1130 771 148 101 7 3 5) (S 152 1066 771 148 140 7 3 5)) 
  (S 152 1066 771 155 137 7 3 5)) (J 156 768 1369 [(1919,509),(1578,810)])))) 
  (S 64 1135 765 230 66 7 3 5)))) (P 1 3344 (S 0 1062 676 158 158 7 3 5) (P 0 4720 
  (S 48 829 573 190 190 7 3 5) (S 128 1083 765 170 166 7 3 5))))))) (S 0 852 727 394 173 3 5 7))
   (P 2 768 (P 1 3200 (S 0 1180 698 144 144 7 3 5) (P 2 640 (S 0 1166 742 130 130 7 3 5) 
  (P 3 640 (S 0 1166 742 158 66 7 3 5) (P 0 4896 (P 1 3296 (S 64 1155 731 158 158 7 3 5) 
  (S 160 1091 752 158 158 7 3 5)) (S 160 1112 731 158 158 7 3 5))))) (P 3 768 (P 1 3200 
  (S 0 1180 698 202 144 7 3 5) (P 2 896 (P 3 640 (S 64 1166 742 251 130 7 3 5) 
  (S 192 1102 742 187 158 7 3 5)) (S 192 1102 742 216 144 7 3 5))) (P 1 3200 
  (S 128 1180 698 202 202 7 3 5) (S 320 979 659 179 179 7 3 5))))))))) (P 2 512 (P 0 4288 
  (P 1 3872 (P 2 256 (P 0 4064 (T 0) (P 1 3664 (T 0) (P 2 128 (S 0 638 518 9 9 7 3 5) (P 3 128 
  (S 0 606 454 26 9 7 3 5) (P 0 4176 (T 0) (P 1 3768 (T 0) (P 2 192 (S 0 614 445 22 22 7 3 5) 
  (P 3 192 (P 0 4232 (T 0) (P 1 3820 (T 0) (J 0 1515 465 [(636,274)]))) (P 0 4232 (T 0) 
  (P 1 3820 (T 0) (J 0 1515 495 [(677,215)]))))))))))) (P 3 256 (P 0 4064 (T 0) (P 1 3664 (T 0) 
  (S 0 611 562 141 26 3 7 5))) (P 0 4064 (T 0) (P 1 3664 (T 0) (P 2 384 (P 0 4176 (T 0) 
  (S 0 661 659 120 120 3 5 7)) (S 0 876 848 165 86 3 5 7)))))) (P 2 256 (P 0 4080 (P 2 128 
  (P 0 3976 (T 0) (P 1 3976 (T 0) (P 2 64 (P 0 4028 (T 0) (J 0 1756 165 [(232,185)])) (P 3 64 
  (P 0 4028 (T 0) (J 0 1756 199 [(278,127)])) (P 0 4028 (T 0) 
  (J 0 1756 228 [(317,74),(270,101)])))))) (P 3 128 (S 0 547 547 90 9 3 5 1) 
  (S 0 547 547 58 58 3 5 1))) (P 2 128 (P 1 3992 (P 0 4184 (P 2 64 (P 1 3932 (T 0) 
  (J 0 1718 207 [(451,120),(361,171),(234,238)])) (P 3 64 (P 1 3932 (T 0) (P 0 4132 (T 0) 
  (J 0 1449 235 [(476,730)]))) (P 1 3932 (T 0) (P 0 4132 (T 0) (J 0 1449 260 [(500,699)]))))) 
  (J 0 1493 347 [(685,425)])) (J 0 1403 234 [(597,778)])) (P 3 128 (P 1 3992 (P 0 4184 (P 2 192 
  (P 3 64 (P 1 3932 (T 0) (P 0 4132 (T 0) (J 0 1449 275 [(515,680)]))) (P 1 3932 (T 0) 
  (P 0 4132 (T 0) (J 0 1449 297 [(537,652)])))) (P 3 64 (S 0 576 573 143 0 3 7 1) (P 1 3932 
  (T 0) (P 0 4132 (T 0) (J 0 1449 342 [(586,590)]))))) (J 0 1493 412 [(750,321)])) 
  (J 0 1403 322 [(671,673)])) (P 1 3992 (P 0 4184 (P 2 192 (P 1 3932 (T 0) (P 0 4132 (T 0) 
  (J 0 1449 330 [(572,607)]))) (P 3 192 (P 1 3932 (T 0) (P 0 4132 (T 0) 
  (J 0 1449 371 [(618,548)]))) (P 1 3932 (T 0) (P 0 4132 (T 0) (J 0 1449 408 [(660,491)]))))) 
  (J 0 1493 468 [(809,222),(637,329)])) (J 0 1403 391 [(737,579)]))))) (P 3 256 (P 0 4080 
  (S 0 895 895 150 29 3 5 1) (P 2 384 (P 3 128 (P 1 3992 (P 0 4184 (S 0 738 693 200 14 3 7 5) 
  (J 0 1493 501 [(847,157),(770,210),(703,253),(627,299),(514,363)])) (J 0 1403 431 [(778,519)])
  ) (P 1 3992 (P 0 4184 (S 0 886 885 208 43 3 5 7) (P 2 320 
  (J 0 1493 505 [(851,149),(783,196),(728,232),(672,268),(601,310)]) (S 0 889 885 207 43 3 5 7))
  ) (J 0 1403 485 [(836,431)]))) (S 0 941 898 165 29 3 7 5))) (P 0 4080 
  (S 0 895 895 150 86 3 5 1) (P 2 384 (P 1 3992 (P 0 4184 (S 0 642 629 136 72 3 5 7) (P 2 320 
  (P 1 3932 (P 0 4236 (J 0 1493 524 [(760,189),(629,272)]) (J 0 1174 541 [(892,914)])) 
  (J 0 1116 509 [(862,1084)])) (S 0 889 885 207 72 3 5 7))) (J 0 1403 563 [(924,289),(656,455)])
  ) (S 0 941 898 229 86 3 5 7)))))) (P 2 256 (P 0 4512 (P 1 3680 (S 0 1054 739 29 29 7 3 5) 
  (P 2 128 (P 0 4400 (P 1 3792 (S 0 1025 745 6 14 7 5 3) (J 0 1355 467 [(816,584)])) 
  (J 0 1355 616 [(986,321),(670,516)])) (P 3 128 (P 0 4400 (P 1 3792 (P 2 192 
  (S 0 1001 713 4 6 7 5 3) (P 3 64 (S 0 1013 713 0 1 5 7 1) (P 0 4344 (S 0 540 467 28 12 7 3 5) 
  (P 1 3736 (S 0 547 464 28 12 7 3 5) (J 0 1355 552 [(892,454)]))))) (J 0 1355 517 [(871,503)]))
   (J 0 1355 655 [(1032,241),(878,349),(669,474)])) (P 0 4400 (P 1 3792 (P 2 192 (P 0 4344 
  (S 0 540 467 20 20 7 3 5) (P 1 3736 (S 0 547 464 20 20 7 3 5) (J 0 1355 544 [(884,468)]))) 
  (P 3 192 (P 0 4344 (S 0 540 467 28 20 7 3 5) (P 1 3736 (S 0 601 510 31 22 7 3 5) 
  (J 0 1355 570 [(914,421)]))) (P 0 4344 (S 0 593 514 31 31 7 3 5) (P 1 3736 
  (S 0 665 510 31 31 7 3 5) (J 0 1355 595 [(943,375)]))))) (J 0 1355 563 [(923,423)])) 
  (K 0 1355 691 [(1076,160),(1014,208),(969,242),(928,271),(886,300),(838,332)] 557 467 24 24 7 3 5)
  )))) (S 0 1104 803 29 29 7 3 5)) (P 3 256 (P 0 4512 (P 1 3680 (P 2 384 
  (S 0 1022 643 8 13 7 5 3) (S 0 958 675 109 5 7 3 5)) (P 2 384 (P 3 128 (P 0 4400 (P 1 3792 
  (P 2 320 (P 3 64 (P 0 4344 (S 0 540 467 36 4 7 3 5) (P 1 3736 (S 0 547 464 36 4 7 3 5) 
  (J 0 1355 574 [(918,414)]))) (P 0 4344 (S 0 540 467 36 12 7 3 5) (P 1 3736 
  (S 0 601 510 40 13 7 3 5) (J 0 1355 584 [(931,395)])))) (P 3 64 (S 0 841 841 311 3 3 5 1) 
  (P 0 4344 (S 0 593 514 48 13 7 3 5) (P 1 3736 (S 0 601 510 48 13 7 3 5) 
  (J 0 1355 622 [(976,321),(655,518)]))))) (J 0 1355 591 [(956,371)])) 
  (K 0 1355 715 [(1105,133),(1063,167),(1039,186),(1022,199),(1010,209),(999,217)] 891 747 64 13 7 3 5)
  ) (P 0 4400 (P 1 3792 (P 2 320 (P 3 192 (P 0 4344 (S 0 593 514 40 22 7 3 5) (P 1 3736 
  (S 0 601 510 40 22 7 3 5) (J 0 1355 602 [(951,362)]))) (P 0 4344 (S 0 593 514 40 31 7 3 5) 
  (P 1 3736 (S 0 665 510 40 31 7 3 5) (J 0 1355 625 [(980,315),(676,503)])))) (P 3 192 
  (P 0 4344 (S 0 593 514 48 22 7 3 5) (P 1 3736 (S 0 665 510 48 22 7 3 5) 
  (J 0 1355 638 [(995,289),(753,445)]))) (P 0 4344 (S 0 657 514 48 31 7 3 5) (P 1 3736 
  (S 0 665 510 48 31 7 3 5) (J 0 1355 660 [(1022,242),(865,351)]))))) 
  (J 0 1355 631 [(1004,291),(760,449)])) (P 2 320 
  (K 0 1355 717 [(1108,131),(1068,164),(1045,182),(1030,193),(1019,202),(1010,209)] 1067 841 65 43 7 3 5)
   (P 3 192 
  (K 0 1355 729 [(1122,119),(1090,146),(1073,160),(1063,167),(1057,172),(1053,175)] 1035 841 111 4 7 3 5)
   (P 0 4456 
  (K 0 1355 719 [(1092,144),(1043,183),(1011,208),(986,227),(965,242),(946,256)] 775 654 62 39 7 3 5)
   (J 0 958 748 [(1146,1118)])))))) (P 3 128 (S 0 998 853 229 6 3 7 5) (P 0 4400 
  (S 0 913 853 293 43 3 7 5) (P 2 448 (P 3 192 (S 0 1011 841 210 0 3 7 1) (P 0 4456 
  (S 0 852 841 350 2 3 7 5) (J 0 958 783 [(1189,1067)]))) (S 0 971 841 268 11 3 7 5)))))) 
  (P 2 384 (S 0 1184 803 8 13 7 5 3) (S 0 1088 803 109 5 7 3 5))) (P 0 4512 (P 1 3680 (P 2 384 
  (P 0 4400 (T 0) (P 1 3568 (S 0 557 439 40 40 7 3 5) (P 2 320 (S 0 1067 687 1 1 7 3 5) 
  (P 3 320 (S 0 1035 623 1 1 7 3 5) (P 0 4456 (S 0 784 589 57 57 7 3 5) (P 1 3624 
  (S 0 849 629 62 62 7 3 5) (P 2 352 (S 0 1053 646 0 4 5 7 1) (P 3 352 (P 0 4484 
  (S 0 894 538 10 3 7 3 5) (J 0 1174 817 [(1214,445)])) (P 0 4484 (S 0 830 410 10 10 7 3 5) 
  (J 0 1174 832 [(1232,413)])))))))))) (P 3 384 (P 0 4400 (S 0 543 446 56 40 7 3 5) (P 1 3568 
  (S 0 557 439 56 40 7 3 5) (P 2 448 (P 3 320 (P 0 4456 (S 0 784 589 68 47 7 3 5) (P 1 3624 
  (S 0 849 629 73 50 7 3 5) (P 2 416 (P 3 288 
  (K 0 1355 808 [(1202,49),(1197,54),(1196,55),(1195,56)] 1057 734 90 1 7 3 5) (P 0 4484 
  (S 0 702 474 80 61 7 3 5) (J 0 1174 820 [(1217,439)]))) (P 3 288 (P 0 4484 
  (S 0 766 474 86 54 7 3 5) (J 0 1174 825 [(1223,428)])) (P 0 4484 (S 0 702 474 86 61 7 3 5) 
  (J 0 1174 837 [(1238,402),(845,657)])))))) (P 0 4456 (S 0 784 525 68 57 7 3 5) (P 1 3624 
  (S 0 849 629 73 62 7 3 5) (P 2 416 (P 3 352 (P 0 4484 (S 0 830 538 80 3 7 3 5) 
  (J 0 1174 833 [(1234,410)])) (P 0 4484 (S 0 702 410 80 10 7 3 5) 
  (J 0 1174 847 [(1252,378),(918,604)]))) (P 3 352 (P 0 4484 (S 0 830 474 86 3 7 3 5) 
  (J 0 1174 849 [(1255,373),(932,594)])) (P 0 4484 (S 0 734 506 150 10 7 3 5) 
  (J 0 1174 863 [(1272,341),(1015,526)]))))))) (S 0 755 695 364 0 3 7 1)))) (P 0 4400 
  (S 0 543 446 56 56 7 3 5) (P 1 3568 (S 0 613 483 62 62 7 3 5) (P 2 448 (P 0 4456 
  (S 0 775 570 73 73 7 3 5) (P 1 3624 (S 0 849 565 73 73 7 3 5) (P 2 416 (P 0 4484 
  (K 0 1355 849 [(1169,79),(1156,90),(1152,94),(1150,95)] 734 506 80 80 7 3 5) 
  (J 0 1174 862 [(1271,343),(1009,531)])) (P 3 416 (P 0 4484 
  (K 0 1355 865 [(1192,58),(1184,66),(1182,67)] 702 474 110 64 7 3 5) 
  (J 0 1174 878 [(1291,310),(1087,465)])) (P 0 4484 (P 1 3652 (S 0 846 573 76 76 7 3 5) 
  (J 0 1174 866 [(1203,391)])) (J 0 1174 893 [(1311,294),(1132,433)])))))) (P 3 448 (P 0 4456 
  (S 0 775 570 148 9 7 3 5) (P 1 3624 (S 0 841 610 90 78 7 3 5) (P 2 480 (P 3 416 (P 0 4484 
  (S 0 830 730 285 16 3 7 5) (J 0 1174 895 [(1313,292),(1137,429)])) (P 0 4484 
  (S 0 846 822 296 97 3 5 7) (J 0 1174 910 [(1333,275),(1180,398),(987,531)]))) 
  (S 0 881 822 304 94 3 5 7)))) (P 0 4456 (S 0 830 616 154 90 7 3 5) (P 1 3624 
  (S 0 841 546 90 90 7 3 5) (P 2 480 (P 0 4484 (S 0 846 822 296 104 3 5 7) 
  (J 0 1174 926 [(1354,256),(1225,363),(1079,470)])) (S 0 849 822 304 108 3 5 7)))))))))) 
  (P 2 384 (P 0 4400 (P 1 3792 (P 2 320 (P 0 4344 (S 0 657 514 40 40 7 3 5) (P 1 3736 
  (S 0 665 510 40 40 7 3 5) (J 0 1355 654 [(1015,255),(836,377)]))) (P 3 320 (P 0 4344 
  (S 0 657 514 48 40 7 3 5) (P 1 3736 (S 0 665 510 48 40 7 3 5) 
  (J 0 1355 687 [(1056,181),(974,243),(903,293),(824,345),(715,412)]))) (P 0 4344 
  (S 0 711 496 53 53 7 3 5) (P 1 3736 (S 0 720 556 53 53 7 3 5) 
  (K 0 1355 719 [(1095,142),(1048,179),(1019,202),(997,218),(979,232),(963,243)] 820 706 66 66 7 3 5)
  )))) 
  (K 0 1355 693 [(1078,156),(1020,201),(979,232),(943,258),(909,282),(872,307)] 652 577 48 48 7 3 5)
  ) (P 2 320 (P 0 4456 
  (K 0 1355 713 [(1085,150),(1031,193),(994,221),(964,243),(937,262),(910,281)] 664 560 43 43 7 3 5)
   (J 0 958 743 [(1139,1126)])) (P 3 320 (P 0 4456 (P 1 3736 
  (K 0 1355 744 [(1123,118),(1091,145),(1075,158),(1066,165),(1060,170),(1056,173)] 1028 738 79 1 7 3 5)
   (J 0 958 714 [(1104,1167)])) (J 0 958 772 [(1176,1083)])) (P 0 4456 (P 1 3736 (P 2 352 
  (P 0 4428 (J 0 1355 729 [(1008,210),(890,295),(758,380)]) (J 0 1174 742 [(1122,595)])) 
  (P 3 352 (P 0 4428 (J 0 1355 745 [(1030,193),(934,264),(841,327)]) (J 0 1174 758 [(1141,565)])
  ) (P 0 4428 (J 0 1355 761 [(1051,177),(973,236),(907,283),(836,331)]) 
  (J 0 1174 774 [(1161,533)])))) (J 0 958 745 [(1142,1123)])) (J 0 958 801 [(1212,1039)]))))) 
  (P 3 384 (P 0 4400 (S 0 865 853 293 72 3 5 7) (P 2 448 (P 3 320 (P 0 4456 
  (K 0 1355 779 [(1167,81),(1153,93),(1148,97),(1147,98),(1146,99)] 868 841 350 1 3 7 5) 
  (J 0 958 806 [(1218,1031)])) (P 0 4456 (P 1 3736 (P 2 416 (P 3 352 (P 0 4428 
  (J 0 1355 762 [(1053,175),(977,233),(913,279),(845,325)]) (J 0 1174 775 [(1162,531)])) 
  (P 0 4428 (S 0 723 710 336 10 3 7 5) (J 0 1174 790 [(1181,501)]))) (S 0 836 834 353 47 3 5 7))
   (J 0 958 780 [(1185,1071)])) (J 0 958 834 [(1253,986)]))) (S 0 875 841 428 8 3 7 5))) 
  (P 0 4400 (S 0 865 853 213 165 3 5 7) (P 2 448 (P 0 4456 (P 1 3736 (P 2 416 (P 0 4428 
  (S 0 675 598 168 104 3 5 7) (J 0 1174 806 [(1202,467)])) (P 3 416 (P 0 4428 
  (S 0 755 678 214 80 3 5 7) (J 0 1174 823 [(1223,431)])) (P 0 4428 (S 0 755 678 214 86 3 5 7) 
  (J 0 1174 840 [(1245,392),(878,635)])))) (J 0 958 813 [(1227,1020)])) 
  (J 0 958 865 [(1292,934)])) (P 3 448 (P 0 4456 (S 0 868 841 300 94 3 5 7) 
  (J 0 958 900 [(1337,872)])) (P 0 4456 (S 0 868 841 236 108 3 5 7) (J 0 958 933 [(1380,810)])))
  ))))) (P 2 384 (P 0 4624 (P 1 3568 (S 0 1092 726 72 72 7 3 5) (P 2 320 
  (S 0 1156 815 1 1 7 3 5) (P 3 320 (S 0 1164 751 1 1 7 3 5) (P 0 4568 (P 1 3624 
  (S 0 1150 745 15 15 7 3 5) (J 0 958 861 [(1287,941)])) (J 0 958 924 [(1367,828)]))))) 
  (S 0 1117 790 72 72 7 3 5)) (P 3 384 (P 0 4624 (P 1 3568 (S 0 1092 726 101 8 7 3 5) (P 2 448 
  (P 3 320 (P 0 4568 (P 1 3624 (S 0 1086 745 30 1 7 3 5) (J 0 958 866 [(1293,933)])) 
  (J 0 958 928 [(1373,820)])) (P 0 4568 (P 1 3624 (S 0 1062 617 6 15 7 5 3) 
  (J 0 958 891 [(1326,888)])) (J 0 958 952 [(1404,773)]))) (P 3 320 (S 0 1044 815 204 1 7 3 5) 
  (P 0 4568 (P 1 3624 (P 2 480 (P 3 352 (S 0 1070 729 104 12 7 3 5) (P 0 4540 
  (S 0 1018 665 104 3 7 3 5) (J 0 1174 938 [(1368,244),(1252,342),(1130,434),(957,550)]))) 
  (S 0 870 745 336 7 3 7 5)) (J 0 958 925 [(1369,826)])) (J 0 958 984 [(1444,709)]))))) 
  (S 0 1117 790 101 8 7 3 5)) (P 0 4624 (P 1 3568 (P 2 448 (S 0 1092 662 30 30 7 3 5) (P 3 448 
  (S 0 1060 566 12 30 7 5 3) (P 0 4568 (S 0 908 638 96 96 7 3 5) (P 1 3512 
  (S 0 983 633 96 96 7 3 5) (P 2 480 (S 0 1098 637 8 8 7 3 5) (P 3 480 (P 0 4596 
  (S 0 983 589 112 8 7 3 5) 
  (K 0 1174 1055 [(1519,97),(1503,114),(1497,120),(1494,123),(1493,124)] 1133 733 112 8 7 3 5)) 
  (P 0 4596 (S 0 775 509 112 112 7 3 5) (P 1 3540 (S 0 1101 633 16 48 7 5 3) 
  (J 0 958 1055 [(1528,556)]))))))))) (P 2 448 (P 0 4568 (P 1 3624 (P 2 416 
  (S 0 1070 649 10 10 7 3 5) (P 3 416 (P 0 4540 (S 0 1002 553 1 10 7 5 3) 
  (J 0 1174 936 [(1365,247),(1246,347),(1119,442)])) (P 0 4540 (S 0 890 425 1 1 7 3 5) 
  (J 0 1174 951 [(1384,229),(1284,316),(1187,393),(1064,480)])))) (J 0 958 921 [(1363,834)])) 
  (J 0 958 980 [(1439,717)])) (P 3 448 (P 0 4568 (P 1 3624 (P 2 480 (P 3 416 (P 0 4540 
  (S 0 858 521 104 26 7 3 5) (J 0 1174 952 [(1385,229),(1286,314),(1191,390),(1071,476)])) 
  (P 0 4540 (S 0 794 457 104 1 7 3 5) 
  (J 0 1174 966 [(1404,211),(1321,285),(1249,345),(1169,406),(1066,479)]))) (P 3 416 (P 0 4540 
  (S 0 858 553 112 26 7 3 5) 
  (J 0 1174 968 [(1407,208),(1326,281),(1256,339),(1182,396),(1088,464)])) (P 0 4540 
  (S 0 762 425 112 33 7 3 5) 
  (K 0 1174 983 [(1425,191),(1359,252),(1307,297),(1259,337),(1206,378),(1143,425)] 569 450 62 54 7 3 5)
  ))) (J 0 958 954 [(1405,771)])) (J 0 958 1011 [(1479,651)])) (P 0 4568 (P 1 3624 (P 2 480 
  (P 0 4540 (P 1 3596 (S 0 913 608 87 87 7 3 5) (J 0 1174 953 [(1321,285),(1155,416)])) 
  (K 0 1174 982 [(1424,192),(1357,254),(1304,299),(1255,340),(1201,382),(1135,431)] 569 450 58 58 7 3 5)
  ) (P 3 480 (P 0 4540 (S 0 734 561 190 96 3 7 5) 
  (K 0 1174 998 [(1445,172),(1392,222),(1356,255),(1326,281),(1299,304),(1272,326)] 683 539 74 70 7 3 5)
  ) (P 0 4540 (S 0 730 601 208 112 3 7 5) 
  (K 0 1174 1013 [(1465,152),(1425,191),(1401,214),(1384,229),(1372,240),(1362,249)] 854 674 93 93 7 3 5)
  ))) (J 0 958 985 [(1446,707)])) (J 0 958 1041 [(1518,583)]))))) (P 2 448 
  (S 0 1181 790 30 94 7 5 3) (P 3 448 (S 0 1277 790 12 30 7 5 3) (P 0 4680 (P 1 3512 
  (S 0 1111 656 44 108 7 5 3) (J 0 958 1099 [(1594,451),(1228,731)])) 
  (J 0 958 1160 [(1673,376),(1443,578)]))))))))))) (P 3 512 (P 0 4288 (S 0 850 871 237 58 5 3 1)
   (P 2 768 (P 3 256 (S 0 1015 828 304 13 3 7 5) (P 0 4512 (S 0 926 828 272 86 3 7 5) (P 2 640 
  (P 3 384 (S 0 1056 803 258 8 3 7 5) (P 0 4624 (P 1 3568 (P 2 576 (P 3 448 
  (S 0 1068 678 130 6 7 3 5) (P 0 4568 (S 0 908 574 109 96 7 3 5) (P 1 3512 
  (S 0 983 633 109 96 7 3 5) (P 2 544 (P 3 480 (P 0 4596 (S 0 967 573 119 8 7 3 5) (P 1 3540 
  (S 0 1101 697 119 8 7 3 5) (J 0 958 1056 [(1529,554)]))) (P 0 4596 (S 0 839 445 119 16 7 3 5) 
  (P 1 3540 (S 0 1037 537 23 16 7 3 5) (J 0 958 1071 [(1549,517)])))) (P 3 480 
  (S 0 906 701 334 8 3 7 5) (P 0 4596 (S 0 775 477 126 112 7 3 5) (P 1 3540 
  (S 0 973 569 126 16 7 3 5) (J 0 958 1088 [(1570,475),(1150,782)])))))))) 
  (S 0 964 790 329 37 3 7 5)) (P 2 576 (P 3 448 (P 0 4568 (S 0 958 815 346 30 3 7 5) 
  (J 0 958 1045 [(1523,574)])) (P 0 4568 (S 0 822 815 394 108 3 5 7) 
  (J 0 958 1074 [(1561,503),(1074,843)]))) (S 0 1028 815 329 37 3 7 5))) (P 2 576 (P 3 448 
  (S 0 1165 790 130 6 7 3 5) (P 0 4680 (P 1 3512 (S 0 1111 688 122 12 7 3 5) 
  (J 0 958 1130 [(1635,413),(1344,652)])) (J 0 958 1189 [(1712,337),(1535,503),(1284,694)]))) 
  (S 0 1069 790 297 5 3 7 5)))) (S 0 1040 803 286 22 3 7 5)))) (S 0 1015 828 266 58 3 7 5))) 
  (P 0 4288 (S 0 850 871 173 173 3 5 1) (P 2 768 (P 0 4512 (S 0 926 828 208 208 3 5 7) (P 2 640 
  (P 0 4624 (P 1 3568 (P 2 576 (P 0 4568 (S 0 844 574 109 109 7 3 5) (P 1 3512 
  (S 0 983 633 109 109 7 3 5) (P 2 544 (P 0 4596 (S 0 775 477 119 119 7 3 5) (P 1 3540 
  (S 0 813 505 119 119 7 3 5) (J 0 958 1087 [(1569,478),(1142,788)]))) (P 3 544 (P 0 4596 
  (S 0 775 509 158 119 7 3 5) (P 1 3540 (S 0 813 505 126 119 7 3 5) 
  (J 0 958 1103 [(1591,454),(1219,737)]))) (P 0 4596 (S 0 775 509 158 126 7 3 5) (P 1 3540 
  (S 0 813 505 126 126 7 3 5) (J 8 958 1119 [(1612,434),(1282,695)]))))))) 
  (S 0 836 790 393 130 3 5 7)) (P 2 576 (P 0 4568 (S 0 822 815 362 138 3 5 7) 
  (J 0 958 1106 [(1602,444),(1252,715)])) (S 0 900 815 329 130 3 5 7))) (P 2 576 (P 0 4680 
  (P 1 3512 (P 2 544 (S 0 1111 624 23 55 7 5 3) (P 3 544 (P 0 4652 (S 0 1028 608 126 7 7 3 5) 
  (P 1 3484 (S 0 1114 653 62 55 7 3 5) (J 0 958 1160 [(1664,385),(1421,595)]))) (P 0 4652 
  (S 0 852 528 126 126 7 3 5) (P 1 3484 (S 0 1114 621 30 62 7 5 3) 
  (J 8 958 1175 [(1684,365),(1470,557)]))))) (J 0 958 1161 [(1674,375),(1446,576)])) 
  (J 0 958 1218 [(1750,297),(1617,430),(1458,566)])) (P 3 576 (P 0 4680 (P 1 3512 (P 2 608 
  (P 3 544 (P 0 4652 (S 0 1012 592 133 23 7 3 5) (P 1 3484 (S 0 1114 685 133 23 7 3 5) 
  (J 8 958 1176 [(1685,364),(1473,554)]))) (P 0 4652 (S 0 852 528 133 126 7 3 5) (P 1 3484 
  (S 12 1018 589 133 30 7 3 5) (J 40 958 1191 [(1703,346),(1517,518),(1245,720)])))) 
  (S 0 919 752 396 26 3 7 5)) (J 8 958 1194 [(1718,331),(1548,492),(1313,674)])) 
  (J 8 958 1250 [(1792,250),(1701,348),(1612,434),(1502,530),(1337,657)])) (P 0 4680 (P 1 3512 
  (P 2 608 (P 0 4652 (S 16 788 528 133 133 7 3 5) (P 1 3484 (S 44 922 589 133 133 7 3 5) 
  (J 72 958 1207 [(1719,330),(1558,483),(1341,654)]))) (S 48 823 784 428 137 3 5 7)) 
  (J 72 958 1226 [(1753,294),(1631,417),(1489,541),(1271,702)])) 
  (K 72 958 1280 [(1825,212),(1769,276),(1724,325),(1680,369),(1633,415),(1576,467)] 647 479 84 84 7 3 5)
  )))) (P 3 640 (P 0 4624 (S 0 964 803 286 130 3 7 5) (P 2 704 (P 3 576 
  (S 16 1053 790 343 58 3 7 5) (P 0 4680 (S 80 1015 790 247 137 3 7 5) 
  (S 136 1059 784 215 137 7 3 5))) (S 80 1053 790 230 130 7 3 5))) (P 0 4624 
  (S 32 1028 803 222 222 7 3 5) (S 144 1053 790 222 158 7 3 5))))) (S 0 1015 828 330 173 3 7 5))
  )))) (P 3 1024 (P 1 3456 (S 0 1008 613 410 115 3 7 5) (S 0 965 878 395 115 3 5 7)) (P 1 3456 
  (S 0 1008 677 378 378 3 5 7) (S 128 965 878 331 331 3 5 7))))) (P 3 2048 
  (S 0 864 864 755 102 3 5 1) (P 0 3840 (P 2 2944 (P 0 3200 (S 0 540 540 468 468 3 5 6) 
  (S 640 792 720 562 562 3 5 6)) (T 1664)) (T 1280))))))

set_option maxHeartbeats 2400000 in
/-- Kernel-verified validity of the 907-node dyadic certificate tree at `D = 1024, DY = 128` (zero `native_decide`). -/
theorem certTree_valid : checkTree certTree 0 0 0 0 5120 5120 5120 5120 = true := by
  rfl

/-! ## Section 2: Soundness of `qCheckZ`, `pairMaxQuadZ`, `checkProj`, and `checkTree` -/

noncomputable section

private lemma pairMaxQuadZ_sound (a b0 b1 l0 h0 l1 h1 : ℤ) (x y : ℝ)
    (ha : 0 ≤ a)
    (hx0 : (l0 : ℝ) ≤ x) (hx1 : x ≤ (h0 : ℝ))
    (hy0 : (l1 : ℝ) ≤ y) (hy1 : y ≤ (h1 : ℝ))
    (hsum : x + y ≤ 8 * (cD : ℝ)) :
    ((a : ℝ) * x ^ 2 + (b0 : ℝ) * x) + ((a : ℝ) * y ^ 2 + (b1 : ℝ) * y) ≤
      (pairMaxQuadZ a b0 b1 l0 h0 l1 h1 : ℝ) := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcv := ShiftedSpinFlip.convex_quad_pair_vertex_bound
    (a : ℝ) (b0 : ℝ) (b1 : ℝ) (8 * (cD : ℝ))
    (l0 : ℝ) (h0 : ℝ) (l1 : ℝ) (h1 : ℝ) x y haR hx0 hx1 hy0 hy1 hsum
  have heval : ∀ (b m : ℤ), (a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) = (evalQuadZ a b m : ℝ) := by
    intro b m; unfold evalQuadZ; push_cast; ring
  have hpair_eq : (pairMaxQuadZ a b0 b1 l0 h0 l1 h1 : ℝ) =
      max
        (max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
             ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))
        (max
          (if (l1 : ℝ) ≤ 8 * (cD : ℝ) - (h0 : ℝ) then
            max ((evalQuadZ a b0 h0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 h0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - h0)) : ℝ))
           else
            max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))
          (if 8 * (cD : ℝ) - (h0 : ℝ) ≤ (h1 : ℝ) then
            max ((evalQuadZ a b0 (8 * cD - max l1 (8 * cD - h0)) : ℝ) +
                 (evalQuadZ a b1 (max l1 (8 * cD - h0)) : ℝ))
                ((evalQuadZ a b0 (8 * cD - min h1 (8 * cD - l0)) : ℝ) +
                 (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ))
           else
            max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))) := by
    unfold pairMaxQuadZ
    have hc1 : l1 ≤ 8 * cD - h0 ↔ (l1 : ℝ) ≤ 8 * (cD : ℝ) - (h0 : ℝ) := by exact_mod_cast Iff.rfl
    have hc2 : 8 * cD - h0 ≤ h1 ↔ 8 * (cD : ℝ) - (h0 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast Iff.rfl
    simp only [Int.cast_max, Int.cast_add]
    congr 1; congr 1
    · by_cases h : l1 ≤ 8 * cD - h0
      · simp only [h, hc1.mp h, ↓reduceIte, Int.cast_max, Int.cast_add]
      · simp only [h, mt hc1.mpr h, ↓reduceIte, Int.cast_max, Int.cast_add]
    · by_cases h : 8 * cD - h0 ≤ h1
      · simp only [h, hc2.mp h, ↓reduceIte, Int.cast_max, Int.cast_add]
      · simp only [h, mt hc2.mpr h, ↓reduceIte, Int.cast_max, Int.cast_add]
  rw [hpair_eq]
  rw [← heval b0 l0, ← heval b1 l1, ← heval b1 (min h1 (8 * cD - l0)),
      ← heval b0 h0, ← heval b1 (min h1 (8 * cD - h0)),
      ← heval b0 (8 * cD - max l1 (8 * cD - h0)), ← heval b1 (max l1 (8 * cD - h0)),
      ← heval b0 (8 * cD - min h1 (8 * cD - l0))]
  push_cast
  exact hcv

private lemma qCheckZ_sound (q_int l0 l1 l2 l3 : ℤ) (m0 m1 m2 m3 q : ℝ)
    (hq_nn : 0 ≤ q)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hchk : qCheckZ q_int l0 l1 l2 l3 = true) :
    0 ≤ (q_int : ℝ) ∧ (q_int : ℝ) ≤ 1024 * q := by
  unfold qCheckZ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq0, hl0_nn⟩, hl1_nn⟩, hl2_nn⟩, hl3_nn⟩, hcase⟩
  have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
  refine ⟨hqR, ?_⟩
  rcases hcase with (hqz | hlin) | hquad
  · subst hqz; simp; linarith
  · have hlinR : (q_int : ℝ) ≤ (l0 : ℝ) + (l1 : ℝ) + (l2 : ℝ) + (l3 : ℝ) - 9 * 1024 := by
      have : ((q_int : ℤ) : ℝ) ≤ ((l0 + l1 + l2 + l3 - 9 * cD : ℤ) : ℝ) := by exact_mod_cast hlin
      simp only [cD] at this; push_cast at this; linarith
    linarith
  · have hq_cast : 856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (q_int : ℝ) + 18 * (q_int : ℝ) ^ 2 ≤
        25 * ((l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2) := by
      have : ((856 * cD2 + 32 * cD * q_int + 18 * q_int * q_int : ℤ) : ℝ) ≤
          ((25 * (l0 * l0 + l1 * l1 + l2 * l2 + l3 * l3) : ℤ) : ℝ) := by exact_mod_cast hquad
      simp only [cD, cD2] at this; push_cast at this; nlinarith
    have hl0R : (0 : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hl0_nn
    have hl1R : (0 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1_nn
    have hl2R : (0 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl2_nn
    have hl3R : (0 : ℝ) ≤ (l3 : ℝ) := by exact_mod_cast hl3_nn
    have hl_sq : (l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2 ≤
        (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) := by nlinarith
    have hbp_sc : 25 * ((1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2)) ≤
        856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (1024 * q) + 18 * (1024 * q) ^ 2 := by nlinarith
    have hdiff : 32 * 1024 * (q_int : ℝ) + 18 * (q_int : ℝ) ^ 2 ≤
        32 * 1024 * (1024 * q) + 18 * (1024 * q) ^ 2 := by linarith
    have hfac : ((q_int : ℝ) - 1024 * q) * (32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q)) ≤ 0 := by
      nlinarith
    have hpos : 0 < 32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q) := by linarith
    nlinarith

set_option maxHeartbeats 600000 in
/-- **Soundness of witness-verified corner-compression projector steps**:
If `checkProjStepList a_hi dist e r_dist q_cur steps = some qf` and the point violates the
target bound `3173/100`, then every Theorem 1 step produces a valid lower bound `0 ≤ qf ≤ 1024 * q`. -/
theorem checkProjSteps_sound (a_hi dist e r_dist : ℤ) (steps : List (ℤ × ℤ)) (q_cur qf : ℤ)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ))
    (hdist : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ))
    (he_nn : 0 ≤ (e : ℝ)) (he_ge : 1024 * (4 * Real.sqrt (8 - (m0 + m1))) ≤ (e : ℝ))
    (hrd_nn : 0 ≤ (r_dist : ℝ)) (hrd_ge : (dist : ℝ) ≤ (r_dist : ℝ) ^ 2)
    (hT1 :
      let E : ℝ := 4 * Real.sqrt (8 - (m0 + m1))
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + E) ^ 2)
      let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ q)
    (hfail : 3173 / 100 < (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2)
    (hq_cur_nn : 0 ≤ (q_cur : ℝ)) (hq_cur_le : (q_cur : ℝ) ≤ 1024 * q)
    (hchk : checkProjStepList a_hi dist e r_dist q_cur steps = some qf) :
    0 ≤ (qf : ℝ) ∧ (qf : ℝ) ≤ 1024 * q := by
  induction steps generalizing q_cur with
  | nil =>
    simp only [checkProjStepList, Option.some.injEq] at hchk
    subst hchk
    exact ⟨hq_cur_nn, hq_cur_le⟩
  | cons st rest ih =>
    rcases st with ⟨r_odd, q_new⟩
    unfold checkProjStepList at hchk
    split at hchk
    · rename_i hcond1
      dsimp only at hchk
      split at hchk
      · rename_i hcond2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
        rcases hcond1 with ⟨⟨hro_nn, hqn_nn⟩, ha3_ineq⟩
        have hroR : (0 : ℝ) ≤ (r_odd : ℝ) := by exact_mod_cast hro_nn
        have hqnR : (0 : ℝ) ≤ (q_new : ℝ) := by exact_mod_cast hqn_nn
        -- From `hfail`, deduce `1024^2 * (z^2 + A3) ≤ r_odd^2`
        have ha3_cast : (388476 : ℝ) * (100 * 648000 * (a_hi : ℝ) - 3173 * 648000 * 1048576 -
            100 * 3672157 * (q_cur : ℝ) ^ 2) ≤
            100 * 648000 * 434515 * ((r_odd : ℝ) ^ 2 - (dist : ℝ)) := by
          have h' : ((cM * (cTD * cHM * a_hi - cTN * cHM * cD2 - cTD * cHN * q_cur * q_cur) : ℤ) : ℝ) ≤
              ((cTD * cHM * cN * (r_odd * r_odd - dist) : ℤ) : ℝ) := by exact_mod_cast ha3_ineq
          simp only [cM, cTD, cHM, cTN, cD2, cHN, cN] at h'
          push_cast at h'
          convert h' using 1 <;> ring
        have hqsq : (q_cur : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith
        have hA3_lt : (1024 : ℝ) ^ 2 * A3 ≤ (r_odd : ℝ) ^ 2 - (dist : ℝ) := by
          have hbet : betaVal = 434515 / 388476 := rfl
          have hgam : gammaVal = 3672157 / 648000 := rfl
          rw [hbet, hgam] at hfail
          nlinarith
        set E : ℝ := 4 * Real.sqrt (8 - (m0 + m1))
        set z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
        set U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + E) ^ 2)
        set U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
        have hz_sq : z ^ 2 = (m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hro_ge : 1024 * Real.sqrt (z ^ 2 + A3) ≤ (r_odd : ℝ) := by
          have h1 : (1024 * Real.sqrt (z ^ 2 + A3)) ^ 2 ≤ (r_odd : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), hz_sq]; linarith
          nlinarith [Real.sqrt_nonneg (z ^ 2 + A3)]
        have hrd_z : 1024 * z ≤ (r_dist : ℝ) := by
          have h1 : (1024 * z) ^ 2 ≤ (r_dist : ℝ) ^ 2 := by
            rw [mul_pow, hz_sq]; linarith
          nlinarith [Real.sqrt_nonneg ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)]
        set u_o : ℤ := min (8 * cD2) ((r_odd + e) * (r_odd + e))
        set u_1 : ℤ := min (4 * cD2) (min u_o ((r_dist + e) * (r_dist + e)))
        have hUo_le : (1024 : ℝ) ^ 2 * U_o ≤ (u_o : ℝ) := by
          simp only [u_o, cD2, Int.cast_min, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
          refine le_min ?_ ?_
          · have : U_o ≤ 8 := min_le_left _ _; linarith
          · have h1 : U_o ≤ (Real.sqrt (z ^ 2 + A3) + E) ^ 2 := min_le_right _ _
            have h2 : 1024 * (Real.sqrt (z ^ 2 + A3) + E) ≤ (r_odd : ℝ) + (e : ℝ) := by linarith
            have h3 : 0 ≤ Real.sqrt (z ^ 2 + A3) + E := by positivity
            nlinarith
        have hU1_le : (1024 : ℝ) ^ 2 * U_1 ≤ (u_1 : ℝ) := by
          simp only [u_1, cD2, Int.cast_min, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
          refine le_min ?_ (le_min ?_ ?_)
          · have : U_1 ≤ 4 := min_le_left _ _; linarith
          · have : U_1 ≤ U_o := le_trans (min_le_right _ _) (min_le_left _ _); linarith
          · have h1 : U_1 ≤ (z + E) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
            have h2 : 1024 * (z + E) ≤ (r_dist : ℝ) + (e : ℝ) := by linarith
            have h3 : 0 ≤ z + E := by positivity
            nlinarith
        have hqnew_cast : 2 * ((q_new : ℝ) + (e : ℝ)) ^ 2 ≤
            max (2 * (1024 : ℝ) ^ 2) (18 * (1024 : ℝ) ^ 2 - 2 * (u_1 : ℝ) - (u_o : ℝ)) := by
          have h' : ((2 * (q_new + e) * (q_new + e) : ℤ) : ℝ) ≤
              ((max (2 * cD2) (18 * cD2 - 2 * u_1 - u_o) : ℤ) : ℝ) := by exact_mod_cast hcond2
          simp only [cD2, Int.cast_max, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at h'
          convert h' using 1
          · ring
          · congr 1 <;> norm_num
        have hmax_le : max (2 * (1024 : ℝ) ^ 2) (18 * (1024 : ℝ) ^ 2 - 2 * (u_1 : ℝ) - (u_o : ℝ)) ≤
            2 * (1024 : ℝ) ^ 2 * max 1 (9 - U_1 - U_o / 2) := by
          refine max_le ?_ ?_
          · have : (1 : ℝ) ≤ max 1 (9 - U_1 - U_o / 2) := le_max_left _ _; linarith
          · have : 9 - U_1 - U_o / 2 ≤ max 1 (9 - U_1 - U_o / 2) := le_max_right _ _; linarith
        have hsq_le : ((q_new : ℝ) + (e : ℝ)) ^ 2 ≤
            (1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_trans (by norm_num) (le_max_left 1 _))]
          have ht := hqnew_cast.trans hmax_le
          rw [mul_assoc] at ht
          linarith only [ht]
        have hlin_le : (q_new : ℝ) + (e : ℝ) ≤ 1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2)) := by
          have hnn1 : 0 ≤ (q_new : ℝ) + (e : ℝ) := by linarith
          have hnn2 : 0 ≤ 1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2)) := by positivity
          nlinarith
        have hT1' : Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E ≤ q :=
          le_trans (le_max_right _ _) hT1
        have hqn_le : (q_new : ℝ) ≤ 1024 * q := by linarith
        exact ih q_new hqnR hqn_le hchk
      · simp at hchk
    · simp at hchk

private lemma checkProj_sound (l0 l1 a_hi dist e r_dist q0 qf : ℤ) (steps : List (ℤ × ℤ))
    (m0 m1 m2 m3 q A3 : ℝ)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ))
    (hdist : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ))
    (hT1 :
      let E : ℝ := 4 * Real.sqrt (8 - (m0 + m1))
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + E) ^ 2)
      let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ q)
    (hfail : 3173 / 100 < (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2)
    (hq0_nn : 0 ≤ (q0 : ℝ)) (hq0_le : (q0 : ℝ) ≤ 1024 * q)
    (hchk : checkProj l0 l1 a_hi dist e r_dist q0 steps = some qf) :
    0 ≤ (qf : ℝ) ∧ (qf : ℝ) ≤ 1024 * q := by
  unfold checkProj at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨he_nn, hrd_nn⟩, he_sq⟩, hrd_sq⟩
    have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_nn
    have hrdR : (0 : ℝ) ≤ (r_dist : ℝ) := by exact_mod_cast hrd_nn
    have hrd_ge : (dist : ℝ) ≤ (r_dist : ℝ) ^ 2 := by
      have h' : ((dist : ℤ) : ℝ) ≤ ((r_dist * r_dist : ℤ) : ℝ) := by exact_mod_cast hrd_sq
      push_cast at h'; nlinarith
    have he_ge : 1024 * (4 * Real.sqrt (8 - (m0 + m1))) ≤ (e : ℝ) := by
      have h1 : 16 * max 0 (8 * (1024 : ℝ) - (l0 : ℝ) - (l1 : ℝ)) * 1024 ≤ (e : ℝ) ^ 2 := by
        have h' : ((16 * max 0 (8 * cD - l0 - l1) * cD : ℤ) : ℝ) ≤ ((e * e : ℤ) : ℝ) := by
          exact_mod_cast he_sq
        simp only [cD, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_ofNat] at h'
        nlinarith
      by_cases hs : 8 - (m0 + m1) ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos hs]; linarith
      · push Not at hs
        have h2 : (1024 * (4 * Real.sqrt (8 - (m0 + m1)))) ^ 2 = 16 * (1024 : ℝ) ^ 2 * (8 - (m0 + m1)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hs)]; ring
        have h3 : 1024 * (8 - (m0 + m1)) ≤ max 0 (8 * (1024 : ℝ) - (l0 : ℝ) - (l1 : ℝ)) :=
          le_trans (by linarith) (le_max_right _ _)
        have h4 : (1024 * (4 * Real.sqrt (8 - (m0 + m1)))) ^ 2 ≤ (e : ℝ) ^ 2 := by nlinarith
        have hnn : 0 ≤ 1024 * (4 * Real.sqrt (8 - (m0 + m1))) := by positivity
        nlinarith
    exact checkProjSteps_sound a_hi dist e r_dist steps q0 qf m0 m1 m2 m3 q A3
      hq_nn hA3_nn hA1_hi hdist heR he_ge hrdR hrd_ge hT1 hfail hq0_nn hq0_le hchk
  · simp at hchk

set_option maxHeartbeats 800000 in
private lemma shiftLeafCheck_sound (l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hc2 : m0 + m1 ≤ 8)
    (hqf_nn : 0 ≤ (qf : ℝ)) (hqf_le : (qf : ℝ) ≤ 1024 * q)
    (hshift : ∀ (y : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) →
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 ≤
        (1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
        2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
        betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c))
    (hchk : shiftLeafCheck l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 a b c = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3173 / 100 := by
  unfold shiftLeafCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hminchk, hineq⟩
  let y : Fin 4 → ℝ := fun k =>
    match k.1 with
    | 0 => (Y0 : ℝ) / 128
    | 1 => (Y1 : ℝ) / 128
    | 2 => (Y2 : ℝ) / 128
    | _ => (Y3 : ℝ) / 128
  have hss : ∀ v : Fin 8, signedSum4 y v = (signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 := by
    intro v
    have hdiv : ∀ (u w : ℝ), u = w / 128 → |u| = |w| / 128 := fun u w h => by
      rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    fin_cases v <;>
      simp only [signedSum4, signedSumY, y, Fin.val_zero, Fin.val_one, Fin.val_two,
        Int.cast_abs, Int.cast_add, Int.cast_sub] <;>
      exact hdiv _ _ (by norm_num; ring)
  unfold minCheckY at hminchk
  simp only [Bool.and_eq_true, bne_iff_ne] at hminchk
  rcases hminchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hm0c⟩, hm1c⟩, hm2c⟩, hm3c⟩, hm4c⟩, hm5c⟩, hm6c⟩, hm7c⟩
  have hmin_all : ∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
      signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v := by
    intro v hva hvb hvc
    have hchk_v : minCheckOneY Y0 Y1 Y2 Y3 a b c v = true := by
      fin_cases v
      · exact hm0c
      · exact hm1c
      · exact hm2c
      · exact hm3c
      · exact hm4c
      · exact hm5c
      · exact hm6c
      · exact hm7c
    unfold minCheckOneY at hchk_v
    have hcond : (v == a || v == b || v == c) = false := by simp [hva, hvb, hvc]
    rw [hcond] at hchk_v
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk_v
    rcases hchk_v with ⟨⟨h1, h2⟩, h3⟩
    rw [hss a, hss b, hss c, hss v]
    have h1R : (signedSumY Y0 Y1 Y2 Y3 a : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h1
    have h2R : (signedSumY Y0 Y1 Y2 Y3 b : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h2
    have h3R : (signedSumY Y0 Y1 Y2 Y3 c : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h3
    exact ⟨div_le_div_of_nonneg_right h1R (by norm_num),
           div_le_div_of_nonneg_right h2R (by norm_num),
           div_le_div_of_nonneg_right h3R (by norm_num)⟩
  have hG_eq : 8 * (128 : ℝ) ^ 2 * G4_triple y a b c = (gSumY Y0 Y1 Y2 Y3 a b c : ℝ) := by
    unfold G4_triple
    let S : Finset (Fin 8) := {a, b, c}
    have hcomp : Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c) = Finset.univ \ S := by
      ext v; simp [S]
    rw [hcomp]
    have hcomb : (∑ v ∈ S, signedSum4 y v ^ 2) +
        (∑ v ∈ Finset.univ \ S, (max 0 (signedSum4 y v - 8)) ^ 2) =
        ∑ v : Fin 8, (if v ∈ S then signedSum4 y v ^ 2 else (max 0 (signedSum4 y v - 8)) ^ 2) := by
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [Finset.mem_sdiff]
    rw [hcomb, ← mul_assoc, show (8 * (128 : ℝ) ^ 2) * (1 / 8 : ℝ) = (128 : ℝ) ^ 2 by norm_num,
      Finset.mul_sum]
    have hpt : ∀ v : Fin 8,
        (128 : ℝ) ^ 2 * (if v ∈ S then signedSum4 y v ^ 2 else (max 0 (signedSum4 y v - 8)) ^ 2) =
        (gTermY Y0 Y1 Y2 Y3 a b c v : ℝ) := by
      intro v
      unfold gTermY
      have hmem : v ∈ S ↔ (v == a || v == b || v == c) = true := by simp [S, or_assoc]
      by_cases hv : v ∈ S
      · have hv' : (v == a || v == b || v == c) = true := hmem.mp hv
        simp only [hv, hv', ↓reduceIte]; rw [hss v]; push_cast; field_simp
      · have hv' : (v == a || v == b || v == c) = false := Bool.eq_false_iff.mpr (mt hmem.mpr hv)
        simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]; rw [hss v]
        have hscale : (128 : ℝ) * max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 - 8) =
            max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) - 8 * 128) := by
          rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 128)]
          congr 1 <;> ring
        have hsq' : (128 : ℝ) ^ 2 * (max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 - 8)) ^ 2 =
            (max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) - 8 * 128)) ^ 2 := by
          rw [← mul_pow, hscale]
        rw [hsq']
        simp only [cDY, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_ofNat]
        ring
    simp_rw [hpt, Fin.sum_univ_eight]
    unfold gSumY
    simp only [Int.cast_add]
  have hsh := hshift y a b c hab hac hbc hmin_all
  set qa : ℤ := (cM + cN) * cDY * cDY
  set b0 : ℤ := -2 * cN * cD * cDY * Y0
  set b1 : ℤ := -2 * cN * cD * cDY * Y1
  set b2 : ℤ := -2 * cN * cD * cDY * Y2
  set b3 : ℤ := -2 * cN * cD * cDY * Y3
  have hqa_nn : 0 ≤ qa := by unfold qa cM cN cDY; decide
  have hpair_le := pairMaxQuadZ_sound qa b0 b1 l0 h0 l1 h1 (1024 * m0) (1024 * m1)
    hqa_nn hl0 hh0 hl1 hh1 (by unfold cD; norm_num; linarith)
  have hv2_le : (qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2) ≤
      (max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (qa : ℝ) (b2 : ℝ) (l2 : ℝ) (h2 : ℝ)
      (1024 * m2) (by exact_mod_cast hqa_nn) hl2 hh2
    simp only [evalQuadZ]; push_cast
    convert h1 using 1; congr 1 <;> ring
  have hv3_le : (qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3) ≤
      (max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (qa : ℝ) (b3 : ℝ) (l3 : ℝ) (h3 : ℝ)
      (1024 * m3) (by exact_mod_cast hqa_nn) hl3 hh3
    simp only [evalQuadZ]; push_cast
    convert h1 using 1; congr 1 <;> ring
  have hcub_le :
      ((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
      ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
      ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
      ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3)) ≤
      ((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
        max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) := by
    push_cast; linarith
  have hineqR : (cTD : ℝ) * ((cHM : ℝ) * (8 * ((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
        max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) +
      8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
      (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
      8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) ≤
      (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
    have h' : ((cTD * (cHM * (8 * (pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
          max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
          max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3)) +
        8 * cN * cD2 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2 + Y3 * Y3) -
        cN * cD2 * gSumY Y0 Y1 Y2 Y3 a b c) -
        8 * cM * cHN * cDY * cDY * qf * qf) : ℤ) : ℝ) ≤
        ((cTN * 8 * cM * cHM * cD2 * cDY * cDY : ℤ) : ℝ) := by exact_mod_cast hineq
    push_cast at h' ⊢
    convert h' using 1 <;> ring
  have hysum : ∑ k : Fin 4, y k ^ 2 =
      ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [y, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  have hqsq : (qf : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith
  have hbet : betaVal = 434515 / 388476 := rfl
  have hgam : gammaVal = 3672157 / 648000 := rfl
  rw [hysum] at hsh
  have hsh_sc :
      (cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
      (cTD : ℝ) * ((cHM : ℝ) * (8 * (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
          ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
          ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
          ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
        8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
        (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
        8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) := by
    have hRHS_id :
        (cHM : ℝ) * (8 * (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
            ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
            ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
            ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
          8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
          (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) =
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 *
          ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
           2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
           betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
             G4_triple y a b c)) := by
      rw [← hG_eq, hbet]
      simp only [qa, b0, b1, b2, b3, cM, cN, cHM, cD, cD2, cDY, y, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast; norm_num; ring
    rw [hRHS_id]
    have hqterm : 8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2 ≤
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 * (gammaVal * q ^ 2) := by
      rw [hgam]; simp only [cM, cHN, cHM, cD2, cDY]; push_cast; linarith only [hqsq]
    have hpos1 : (0 : ℝ) < 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
      simp only [cM, cHM, cD2, cDY]; norm_num
    have hpos2 : (0 : ℝ) < (cTD : ℝ) := by simp only [cTD]; norm_num
    have h1 : (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3) ≤
        (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
         2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
         betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
           G4_triple y a b c)) :=
      mul_le_mul_of_nonneg_left hsh (le_of_lt hpos1)
    have h2 : (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
        (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
         2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
         betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
           G4_triple y a b c)) -
        8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2 := by
      linarith only [h1, hqterm]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt hpos2)
  have hcomb : (cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
      ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
      (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
    have hHM_nn : (0 : ℝ) ≤ (cHM : ℝ) := by simp only [cHM]; norm_num
    have hTD_nn : (0 : ℝ) ≤ (cTD : ℝ) := by simp only [cTD]; norm_num
    have hstep :
        (cTD : ℝ) * ((cHM : ℝ) * (8 * (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
            ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
            ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
            ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
          8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
          (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
          8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) ≤
        (cTD : ℝ) * ((cHM : ℝ) * (8 * ((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
            max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
            max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) +
          8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
          (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
          8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) := by
      have hdiff : 0 ≤ (cTD : ℝ) * (cHM : ℝ) * 8 *
          (((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
            max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
            max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) -
           (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
            ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
            ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
            ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3)))) :=
        mul_nonneg (mul_nonneg (mul_nonneg hTD_nn hHM_nn) (by norm_num)) (sub_nonneg.mpr hcub_le)
      linarith
    exact le_trans hsh_sc (le_trans hstep hineqR)
  simp only [cTD, cTN, cM, cHM, cD2, cDY] at hcomb
  push_cast at hcomb
  linarith

set_option maxHeartbeats 1200000 in
/-- **Soundness of `checkTree`**: If `checkTree tree l0 l1 l2 l3 h0 h1 h2 h3 = true`, then
every `(m0, m1, m2, m3, q, A3)` in the scaled box `[l_i/1024, h_i/1024]` satisfying the rank-five
prefix/parity bounds, `BranchParityRigidity` bound, Theorem 1 corner compression, and shifted
spectral bound obeys `m0² + m1² + m2² + m3² - β A₃ - γ q² ≤ 3173 / 100`. -/
theorem checkTree_sound (tree : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hm0 : m1 ≤ m0) (hm1 : m2 ≤ m1) (hm2 : m3 ≤ m2) (hm3 : 0 ≤ m3)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hc2 : m0 + m1 ≤ 8) (hc3 : m0 + m1 + m2 ≤ 9)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hA1_36 : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 36)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hT1 :
      let E : ℝ := 4 * Real.sqrt (8 - (m0 + m1))
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + E) ^ 2)
      let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ q)
    (hshift : ∀ (y : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) →
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 ≤
        (1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
        2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
        betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c))
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hchk : checkTree tree l0 l1 l2 l3 h0 h1 h2 h3 = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3173 / 100 := by
  induction tree generalizing l0 l1 l2 l3 h0 h1 h2 h3 with
  | triv q0 =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hqchk, hineq⟩
    have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
    have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
      (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith)
    have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤
        ((min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3') : ℤ) : ℝ) := by
      simp only [cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      refine le_min (by nlinarith) ?_
      change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
      have h2nn : 0 ≤ 1024 * m2 := by linarith
      have h3nn : 0 ≤ 1024 * m3 := by linarith
      simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
      nlinarith
    have hineqR : (100 : ℝ) * (648000 * ((min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3') : ℤ) : ℝ) -
        3672157 * (q0 : ℝ) ^ 2) ≤ 3173 * 648000 * 1048576 := by
      have h' : ((cTD * (cHM * min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3') -
          cHN * q0 * q0) : ℤ) : ℝ) ≤ ((cTN * cHM * cD2 : ℤ) : ℝ) := by exact_mod_cast hineq
      simp only [cTD, cHM, cHN, cTN, cD2] at h' ⊢; push_cast at h' ⊢
      convert h' using 1 <;> ring
    have hqsq : (q0 : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith
    have hbeta_nn : 0 ≤ betaVal * A3 := by unfold betaVal; positivity
    have hgam : gammaVal = 3672157 / 648000 := rfl
    rw [hgam]; nlinarith
  | proj q0 e r_dist steps =>
    by_cases hdone : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3173 / 100
    · exact hdone
    · push Not at hdone
      unfold checkTree at hchk; dsimp only at hchk
      set l3' : ℤ := l3
      set l2' : ℤ := max l2 l3
      set l1' : ℤ := max l1 l2'
      set l0' : ℤ := max l0 l1'
      set h0' : ℤ := min h0 (8 * cD - l1')
      set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
      set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
      set h3' : ℤ := min h3 h2'
      have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
      have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
      have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
      have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
        simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh0 (by linarith)
      have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
        simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh1 (le_min (by linarith) (by linarith))
      have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
        simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh2 (le_min (by linarith) (by linarith))
      have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hqchk, hprojchk⟩
      have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
        hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
      set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
      set dist : ℤ := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
      have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith)
      have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
        simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        refine le_min (by nlinarith) ?_
        change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        have hm2sq : (1024 * m2) ^ 2 ≤ (h2' : ℝ) * (h2' : ℝ) := by nlinarith only [h2nn, hh2']
        have hm3sq : (1024 * m3) ^ 2 ≤ (h3' : ℝ) * (h3' : ℝ) := by nlinarith only [h3nn, hh3']
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
        have hexp : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) =
            ((1024 * m0) ^ 2 + (1024 * m1) ^ 2) + (1024 * m2) ^ 2 + (1024 * m3) ^ 2 := by ring
        linarith only [hexp, hp01, hm2sq, hm3sq]
      have hpd01 := pairMaxQuadZ_sound 1 (-8 * cD) (-8 * cD) l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith)
      have hdist_le : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ) := by
        simp only [dist, pairDistZ, cD, cD2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        simp only [cD, Int.cast_one, one_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hpd01
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        have hm2sq : (1024 * m2) ^ 2 ≤ (h2' : ℝ) * (h2' : ℝ) := by nlinarith only [h2nn, hh2']
        have hm3sq : (1024 * m3) ^ 2 ≤ (h3' : ℝ) * (h3' : ℝ) := by nlinarith only [h3nn, hh3']
        have hexp : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) =
            ((1024 * m0) ^ 2 + -8 * 1024 * (1024 * m0) + ((1024 * m1) ^ 2 + -8 * 1024 * (1024 * m1))) +
            32 * 1048576 + (1024 * m2) ^ 2 + (1024 * m3) ^ 2 := by ring
        linarith only [hexp, hpd01, hm2sq, hm3sq]
      cases hcp : checkProj l0' l1' a_hi dist e r_dist q0 steps with
      | none => simp [hcp] at hprojchk
      | some qf =>
        simp only [hcp, decide_eq_true_eq] at hprojchk
        have ⟨hqf_nn, hqf_le⟩ := checkProj_sound l0' l1' a_hi dist e r_dist q0 qf steps
          m0 m1 m2 m3 q A3 hq_nn hA3_nn hl0' hl1' hA1_hi hdist_le hT1 hdone hq0_nn hq0_le hcp
        have hineqR : (100 : ℝ) * (648000 * (a_hi : ℝ) - 3672157 * (qf : ℝ) ^ 2) ≤ 3173 * 648000 * 1048576 := by
          have h' : ((cTD * (cHM * a_hi - cHN * qf * qf) : ℤ) : ℝ) ≤ ((cTN * cHM * cD2 : ℤ) : ℝ) := by
            exact_mod_cast hprojchk
          simp only [cTD, cHM, cHN, cTN, cD2] at h' ⊢; push_cast at h' ⊢
          convert h' using 1 <;> ring
        have hqsq : (qf : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith
        have hbeta_nn : 0 ≤ betaVal * A3 := by unfold betaVal; positivity
        have hgam : gammaVal = 3672157 / 648000 := rfl
        rw [hgam]; linarith
  | shift q0 Y0 Y1 Y2 Y3 a b c =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hqchk, hshchk⟩
    have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
    exact shiftLeafCheck_sound l0' l1' l2' l3' h0' h1' h2' h3' q0 Y0 Y1 Y2 Y3 a b c
      m0 m1 m2 m3 q A3 hl0' hl1' hl2' hl3 hh0' hh1' hh2' hh3' hc2 hq0_nn hq0_le hshift hshchk
  | projShift q0 e r_dist steps Y0 Y1 Y2 Y3 a b c =>
    by_cases hdone : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3173 / 100
    · exact hdone
    · push Not at hdone
      unfold checkTree at hchk; dsimp only at hchk
      set l3' : ℤ := l3
      set l2' : ℤ := max l2 l3
      set l1' : ℤ := max l1 l2'
      set l0' : ℤ := max l0 l1'
      set h0' : ℤ := min h0 (8 * cD - l1')
      set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
      set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
      set h3' : ℤ := min h3 h2'
      have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
      have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
      have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
      have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
        simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh0 (by linarith)
      have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
        simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh1 (le_min (by linarith) (by linarith))
      have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
        simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh2 (le_min (by linarith) (by linarith))
      have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hqchk, hprojchk⟩
      have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
        hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
      set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
      set dist : ℤ := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
      have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith)
      have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
        simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        refine le_min (by nlinarith only [hA1_36]) ?_
        change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        have hm2sq : (1024 * m2) ^ 2 ≤ (h2' : ℝ) * (h2' : ℝ) := by nlinarith only [h2nn, hh2']
        have hm3sq : (1024 * m3) ^ 2 ≤ (h3' : ℝ) * (h3' : ℝ) := by nlinarith only [h3nn, hh3']
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
        have hexp : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) =
            ((1024 * m0) ^ 2 + (1024 * m1) ^ 2) + (1024 * m2) ^ 2 + (1024 * m3) ^ 2 := by ring
        linarith only [hexp, hp01, hm2sq, hm3sq]
      have hpd01 := pairMaxQuadZ_sound 1 (-8 * cD) (-8 * cD) l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith)
      have hdist_le : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ) := by
        simp only [dist, pairDistZ, cD, cD2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        simp only [cD, Int.cast_one, one_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hpd01
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        have hm2sq : (1024 * m2) ^ 2 ≤ (h2' : ℝ) * (h2' : ℝ) := by nlinarith only [h2nn, hh2']
        have hm3sq : (1024 * m3) ^ 2 ≤ (h3' : ℝ) * (h3' : ℝ) := by nlinarith only [h3nn, hh3']
        have hexp : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) =
            ((1024 * m0) ^ 2 + -8 * 1024 * (1024 * m0) + ((1024 * m1) ^ 2 + -8 * 1024 * (1024 * m1))) +
            32 * 1048576 + (1024 * m2) ^ 2 + (1024 * m3) ^ 2 := by ring
        linarith only [hexp, hpd01, hm2sq, hm3sq]
      cases hcp : checkProj l0' l1' a_hi dist e r_dist q0 steps with
      | none => simp [hcp] at hprojchk
      | some qf =>
        simp only [hcp] at hprojchk
        have ⟨hqf_nn, hqf_le⟩ := checkProj_sound l0' l1' a_hi dist e r_dist q0 qf steps
          m0 m1 m2 m3 q A3 hq_nn hA3_nn hl0' hl1' hA1_hi hdist_le hT1 hdone hq0_nn hq0_le hcp
        exact shiftLeafCheck_sound l0' l1' l2' l3' h0' h1' h2' h3' qf Y0 Y1 Y2 Y3 a b c
          m0 m1 m2 m3 q A3 hl0' hl1' hl2' hl3 hh0' hh1' hh2' hh3' hc2 hqf_nn hqf_le hshift hprojchk
  | split ax mid L R ihL ihR =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    fin_cases ax
    · simp only [Fin.val_zero, Bool.and_eq_true] at hchk
      rcases le_total (1024 * m0) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' mid h1' h2' h3' hl0' hl1' hl2' hl3 hle hh1' hh2' hh3' hchk.1
      · exact ihR mid l1' l2' l3' h0' h1' h2' h3' hge hl1' hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Fin.val_one, Bool.and_eq_true] at hchk
      rcases le_total (1024 * m1) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' mid h2' h3' hl0' hl1' hl2' hl3 hh0' hle hh2' hh3' hchk.1
      · exact ihR l0' mid l2' l3' h0' h1' h2' h3' hl0' hge hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Fin.val_two, Bool.and_eq_true] at hchk
      rcases le_total (1024 * m2) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' mid h3' hl0' hl1' hl2' hl3 hh0' hh1' hle hh3' hchk.1
      · exact ihR l0' l1' mid l3' h0' h1' h2' h3' hl0' hl1' hge hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m3) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' h2' mid hl0' hl1' hl2' hl3 hh0' hh1' hh2' hle hchk.1
      · exact ihR l0' l1' l2' mid h0' h1' h2' h3' hl0' hl1' hl2' hge hh0' hh1' hh2' hh3' hchk.2

/-! ## Section 3: Theorem 2 (Certified Signed Profile Bound `≤ 31.73`) -/

/-- Signed-permutation equivalence on `Fin 8` (identical to `ShiftedSpinFlipCertificate`). -/
private lemma signedSum4_perm_equiv_local (π : Fin 4 ≃ Fin 4) (sgn : Fin 4 → ℝ)
    (hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1) (y_ord : Fin 4 → ℝ) :
    let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
    ∃ τ : Fin 8 ≃ Fin 8, ∀ v : Fin 8, signedSum4 y_orig (τ v) = signedSum4 y_ord v := by
  dsimp only
  let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
  let e8 : Fin 8 ≃ {x : Q4 // x 0 = false} :=
    { toFun := fun v => ⟨fun k => match k.1 with
        | 0 => false
        | 1 => decide (v.1 % 2 = 1)
        | 2 => decide ((v.1 / 2) % 2 = 1)
        | _ => decide ((v.1 / 4) % 2 = 1), rfl⟩
      invFun := fun x =>
        ⟨(if x.1 1 then 1 else 0) + (if x.1 2 then 2 else 0) + (if x.1 3 then 4 else 0), by
          cases x.1 1 <;> cases x.1 2 <;> cases x.1 3 <;> decide⟩
      left_inv := fun v => by fin_cases v <;> decide
      right_inv := fun x => by
        apply Subtype.ext; funext k
        have h0 : x.1 0 = false := x.2
        fin_cases k
        · exact h0.symm
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3]
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3]
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3] }
  have hss_eq : ∀ (y : Fin 4 → ℝ) (v : Fin 8),
      signedSum4 y v = |∑ k : Fin 4, y k * (if (e8 v).1 k then (-1 : ℝ) else 1)| := by
    intro y v
    fin_cases v <;>
      simp only [signedSum4, e8, Equiv.coe_fn_mk, Fin.sum_univ_four,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      norm_num
  let bSgn : Fin 4 → Bool := fun k => decide (sgn k = -1)
  let act : Q4 → Q4 := fun x j => xor (x (π.symm j)) (bSgn (π.symm j))
  let norm0 : Q4 → {x : Q4 // x 0 = false} := fun z =>
    if h : z 0 = false then ⟨z, h⟩ else ⟨fun j => !(z j), by
      have : z 0 = true := by cases hz : z 0 <;> simp_all
      simp [this]⟩
  let actInv : Q4 → Q4 := fun z k => xor (z (π k)) (bSgn k)
  let τFun : Fin 8 → Fin 8 := fun v => e8.symm (norm0 (act (e8 v).1))
  let τInv : Fin 8 → Fin 8 := fun w => e8.symm (norm0 (actInv (e8 w).1))
  have hact_inv : ∀ x : Q4, actInv (act x) = x := fun x => by
    funext k; simp only [actInv, act, Equiv.symm_apply_apply]; cases x k <;> cases bSgn k <;> rfl
  have hact_inv2 : ∀ z : Q4, act (actInv z) = z := fun z => by
    funext j; simp only [actInv, act, Equiv.apply_symm_apply]; cases z j <;> cases bSgn (π.symm j) <;> rfl
  have hnorm0_eq : ∀ z : Q4, (norm0 z).1 = z ∨ (norm0 z).1 = fun j => !(z j) := fun z => by
    dsimp only [norm0]; split_ifs with h
    · left; rfl
    · right; rfl
  have hact_neg : ∀ x : Q4, act (fun k => !(x k)) = fun j => !(act x j) := fun x => by
    funext j; simp only [act]; cases x (π.symm j) <;> cases bSgn (π.symm j) <;> rfl
  have hactInv_neg : ∀ z : Q4, actInv (fun j => !(z j)) = fun k => !(actInv z k) := fun z => by
    funext k; simp only [actInv]; cases z (π k) <;> cases bSgn k <;> rfl
  have hnorm0_self : ∀ x : {x : Q4 // x 0 = false}, norm0 x.1 = x := fun x => by
    dsimp only [norm0]; simp only [x.2, ↓reduceDIte]
  have hnorm0_neg : ∀ z : Q4, norm0 (fun j => !(z j)) = norm0 z := fun z => by
    dsimp only [norm0]
    by_cases hz : z 0 = false
    · simp only [hz, Bool.not_false, Bool.true_eq_false, ↓reduceDIte, Bool.not_not]
    · have hzt : z 0 = true := by cases h : z 0 <;> simp_all
      simp only [hzt, Bool.not_true, ↓reduceDIte, Bool.true_eq_false]
  let τ : Fin 8 ≃ Fin 8 :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun v => by
        dsimp only [τFun, τInv]
        rw [Equiv.apply_symm_apply]
        rcases hnorm0_eq (act (e8 v).1) with h | h
        · rw [h, hact_inv, hnorm0_self, Equiv.symm_apply_apply]
        · rw [h, hactInv_neg, hact_inv, hnorm0_neg, hnorm0_self, Equiv.symm_apply_apply]
      right_inv := fun w => by
        dsimp only [τFun, τInv]
        rw [Equiv.apply_symm_apply]
        rcases hnorm0_eq (actInv (e8 w).1) with h | h
        · rw [h, hact_inv2, hnorm0_self, Equiv.symm_apply_apply]
        · rw [h, hact_neg, hact_inv2, hnorm0_neg, hnorm0_self, Equiv.symm_apply_apply] }
  refine ⟨τ, fun v => ?_⟩
  rw [hss_eq y_orig (τ v), hss_eq y_ord v]
  dsimp only [τ, Equiv.coe_fn_mk, τFun]
  simp only [Equiv.apply_symm_apply]
  have hsum_act : ∀ z : Q4,
      |∑ j : Fin 4, y_orig j * (if (norm0 z).1 j then (-1 : ℝ) else 1)| =
      |∑ j : Fin 4, y_orig j * (if z j then (-1 : ℝ) else 1)| := fun z => by
    rcases hnorm0_eq z with h | h
    · rw [h]
    · rw [h]
      have hneg : ∑ j : Fin 4, y_orig j * (if !(z j) then (-1 : ℝ) else 1) =
          -(∑ j : Fin 4, y_orig j * (if z j then (-1 : ℝ) else 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases z j <;> norm_num
      rw [hneg, abs_neg]
  rw [hsum_act, ← Equiv.sum_comp π]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [y_orig, act, Equiv.symm_apply_apply]
  have hbSgn : sgn k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1) =
      (if (e8 v).1 k then (-1 : ℝ) else 1) := by
    rcases hsgn k with hk | hk
    · have hbf : bSgn k = false := by simp only [bSgn, hk, decide_eq_false_iff_not]; norm_num
      cases (e8 v).1 k <;> simp [hk, hbf]
    · cases (e8 v).1 k <;> simp [bSgn, hk]
  calc sgn k * y_ord k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)
      = y_ord k * (sgn k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)) := by ring
    _ = y_ord k * (if (e8 v).1 k then (-1 : ℝ) else 1) := by rw [hbSgn]

/-- **Theorem 2 (Paper Theorem 2, Eq. (3))**:
For every four-qubit rank-five locally `Z`-aligned Hermitian orthogonal projector `P : M4`
(unconditionally, with zero extra hypotheses), with `β = 434515/388476` and `γ = 3672157/648000`:
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 3173 / 100` (strictly sharpening `320001 / 10000`). -/
theorem thm2_corner_compressed_rank5_profile (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3173 / 100 := by
  let raw : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  let absRaw : Fin 4 → ℝ := fun k => |raw k|
  have hex_π : ∃ π : Fin 4 ≃ Fin 4, Antitone (fun k => absRaw (π k)) :=
    ⟨Fin.revPerm.trans (Tuple.sort absRaw), fun a b hab =>
      Tuple.monotone_sort absRaw (Fin.rev_le_rev.mpr hab)⟩
  obtain ⟨π, hm_anti⟩ := hex_π
  let m : Fin 4 → ℝ := fun k => absRaw (π k)
  let sgn : Fin 4 → ℝ := fun k => if 0 ≤ raw (π k) then 1 else -1
  have hsgn_pm : ∀ k : Fin 4, sgn k = 1 ∨ sgn k = -1 := fun k => by
    simp only [sgn]; split_ifs <;> simp
  have hm_sgn : ∀ k : Fin 4, m k = sgn k * ((P * pauliSiteN 4 (π k) 3).trace).re := fun k => by
    change absRaw (π k) = sgn k * raw (π k)
    simp only [absRaw, sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hm0 : m 1 ≤ m 0 := hm_anti (by decide : (0 : Fin 4) ≤ 1)
  have hm1 : m 2 ≤ m 1 := hm_anti (by decide : (1 : Fin 4) ≤ 2)
  have hm2 : m 3 ≤ m 2 := hm_anti (by decide : (2 : Fin 4) ≤ 3)
  have hm3 : 0 ≤ m 3 := abs_nonneg _
  have hperm : ∃ (e : Fin 4 ≃ Fin 4) (s : Fin 4 → ℝ),
      (∀ k, s k = 1 ∨ s k = -1) ∧
      m 0 = s 0 * ((P * pauliSiteN 4 (e 0) 3).trace).re ∧
      m 1 = s 1 * ((P * pauliSiteN 4 (e 1) 3).trace).re ∧
      m 2 = s 2 * ((P * pauliSiteN 4 (e 2) 3).trace).re ∧
      m 3 = s 3 * ((P * pauliSiteN 4 (e 3) 3).trace).re :=
    ⟨π, sgn, hsgn_pm, hm_sgn 0, hm_sgn 1, hm_sgn 2, hm_sgn 3⟩
  have hA1_eq : A_sec 1 P = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    have hA1N : A_sec 1 P = A_secN 4 1 P := by
      unfold A_sec A_secN
      refine Finset.sum_congr rfl fun w _ => by
        rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    rw [hA1N, A_secN_one_eq_sum_sq P hPH halign, ← Equiv.sum_comp π, Fin.sum_univ_four]
    have hsq : ∀ k : Fin 4, raw (π k) ^ 2 = m k ^ 2 := fun k => by simp [m, absRaw, sq_abs]
    simp only [raw] at hsq; simp_rw [hsq]
  have hA3_nn : 0 ≤ A_sec 3 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA4_nn : 0 ≤ A_sec 4 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpref := rank5_ordered_prefix_and_parity_bounds P hPH hP2 hPtr (m 0) (m 1) (m 2) (m 3) hperm
  have hA1_36 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤ 36 := by
    rw [← hA1_eq]; exact universal_rank5_A1_le_36.1 P hPH hP2 hPtr
  have hbp : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤
      856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * Real.sqrt (A_sec 4 P) ^ 2 := by
    rw [← hA1_eq, Real.sq_sqrt hA4_nn]
    exact m4_sharper_universal_A4_bound P hPH hP2 hPtr halign
  have hT1 :
      let E : ℝ := 4 * Real.sqrt (8 - (m 0 + m 1))
      let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + E) ^ 2)
      let U_1 : ℝ := min 4 (min U_o ((z + E) ^ 2))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E) ≤ Real.sqrt (A_sec 4 P) := by
    have h1 := (thm1_corner_compression_permuted P hPH hP2 hPtr halign π sgn hsgn_pm).2
    dsimp only at h1 ⊢
    rw [← hm_sgn 0, ← hm_sgn 1, ← hm_sgn 2, ← hm_sgn 3] at h1
    exact h1
  have hshift : ∀ (y_ord : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y_ord a ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord b ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord c ≤ signedSum4 y_ord v) →
      (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) - betaVal * A_sec 3 P ≤
        (1 + betaVal) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) -
        2 * betaVal * (m 0 * y_ord 0 + m 1 * y_ord 1 + m 2 * y_ord 2 + m 3 * y_ord 3) +
        betaVal * ((∑ k : Fin 4, y_ord k ^ 2) - G4_triple y_ord a b c) := by
    intro y_ord a b c hab hac hbc hmin_ord
    let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
    obtain ⟨τ, hτ⟩ := signedSum4_perm_equiv_local π sgn hsgn_pm y_ord
    have hab' : τ a ≠ τ b := fun h => hab (τ.injective h)
    have hac' : τ a ≠ τ c := fun h => hac (τ.injective h)
    have hbc' : τ b ≠ τ c := fun h => hbc (τ.injective h)
    have hmin_orig : ∀ v : Fin 8, v ≠ τ a → v ≠ τ b → v ≠ τ c →
        signedSum4 y_orig (τ a) ≤ signedSum4 y_orig v ∧
        signedSum4 y_orig (τ b) ≤ signedSum4 y_orig v ∧
        signedSum4 y_orig (τ c) ≤ signedSum4 y_orig v := by
      intro v hva hvb hvc
      have hne_a : τ.symm v ≠ a := fun h => hva (by rw [← h, τ.apply_symm_apply])
      have hne_b : τ.symm v ≠ b := fun h => hvb (by rw [← h, τ.apply_symm_apply])
      have hne_c : τ.symm v ≠ c := fun h => hvc (by rw [← h, τ.apply_symm_apply])
      have hord := hmin_ord (τ.symm v) hne_a hne_b hne_c
      have hv_eq : signedSum4 y_orig v = signedSum4 y_ord (τ.symm v) := by
        rw [← hτ (τ.symm v), τ.apply_symm_apply]
      rw [hτ a, hτ b, hτ c, hv_eq]
      exact hord
    have hcor := cor_four_qubit_shifted_quadratic_bound P hPH hP2 hPtr halign y_orig
      betaVal (by unfold betaVal; norm_num) (τ a) (τ b) (τ c) hab' hac' hbc' hmin_orig
    have hsum_raw_sq : ∑ k : Fin 4, ((P * pauliSiteN 4 k 3).trace).re ^ 2 =
        m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
      rw [← Equiv.sum_comp π, Fin.sum_univ_four]
      have hsq : ∀ k : Fin 4, raw (π k) ^ 2 = m k ^ 2 := fun k => by simp [m, absRaw, sq_abs]
      simp only [raw] at hsq; simp_rw [hsq]
    have hsum_dot : ∑ k : Fin 4, ((P * pauliSiteN 4 k 3).trace).re * y_orig k =
        m 0 * y_ord 0 + m 1 * y_ord 1 + m 2 * y_ord 2 + m 3 * y_ord 3 := by
      rw [← Equiv.sum_comp π, Fin.sum_univ_four]
      have hpt : ∀ k : Fin 4, raw (π k) * y_orig (π k) = m k * y_ord k := fun k => by
        simp only [y_orig, Equiv.symm_apply_apply]; rw [hm_sgn k]; ring
      simp only [raw] at hpt; simp_rw [hpt]
    have hsum_ysq : ∑ k : Fin 4, y_orig k ^ 2 = ∑ k : Fin 4, y_ord k ^ 2 := by
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [y_orig, Equiv.symm_apply_apply, mul_pow]
      rcases hsgn_pm k with h | h <;> rw [h] <;> norm_num
    have hG_eq : G4_triple y_orig (τ a) (τ b) (τ c) = G4_triple y_ord a b c := by
      unfold G4_triple
      congr 1
      have hS1 : ∑ v ∈ ({τ a, τ b, τ c} : Finset (Fin 8)), signedSum4 y_orig v ^ 2 =
          ∑ v ∈ ({a, b, c} : Finset (Fin 8)), signedSum4 y_ord v ^ 2 := by
        have him : ({τ a, τ b, τ c} : Finset (Fin 8)) = ({a, b, c} : Finset (Fin 8)).image τ := by
          ext v; simp
        rw [him, Finset.sum_image (fun x _ y _ h => τ.injective h)]
        refine Finset.sum_congr rfl fun v _ => by rw [hτ v]
      have hS2 : ∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ τ a ∧ v ≠ τ b ∧ v ≠ τ c),
            (max 0 (signedSum4 y_orig v - 8)) ^ 2 =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c),
            (max 0 (signedSum4 y_ord v - 8)) ^ 2 := by
        refine Finset.sum_bij (fun v _ => τ.symm v) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨fun h => hv.1 (by rw [← h, τ.apply_symm_apply]),
                 fun h => hv.2.1 (by rw [← h, τ.apply_symm_apply]),
                 fun h => hv.2.2 (by rw [← h, τ.apply_symm_apply])⟩
        · intro u _ v _ h; exact τ.symm.injective h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨τ v, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hv.1 (τ.injective h), fun h => hv.2.1 (τ.injective h), fun h => hv.2.2 (τ.injective h)⟩,
            τ.symm_apply_apply v⟩
        · intro v _
          have hv_eq : signedSum4 y_orig v = signedSum4 y_ord (τ.symm v) := by
            rw [← hτ (τ.symm v), τ.apply_symm_apply]
          rw [hv_eq]
      rw [hS1, hS2]
    dsimp only at hcor
    rw [hA1_eq, hsum_raw_sq, hsum_dot, hsum_ysq, hG_eq] at hcor
    exact hcor
  have hmain := checkTree_sound certTree 0 0 0 0 5120 5120 5120 5120
    (m 0) (m 1) (m 2) (m 3) (Real.sqrt (A_sec 4 P)) (A_sec 3 P)
    hm0 hm1 hm2 hm3 (Real.sqrt_nonneg _) hA3_nn
    hpref.2.1 hpref.2.2.1 hpref.2.2.2.2 hA1_36 hbp hT1 hshift
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    certTree_valid
  rw [← hA1_eq, Real.sq_sqrt hA4_nn] at hmain
  exact hmain

/-! ## Section 4: Paper Section 3 Witness Constants & Two-Sided Support Obstruction -/

def S_min_corner : ℝ := 3769740 / 4411843
def CVal_corner : ℝ := 55 / c1 - S_min_corner
def pVal_corner : ℝ := 55 / CVal_corner
def mStar_corner : ℝ := (5 / 16) * (121 / CVal_corner - dVal)

/-- **Section 3a (Exact rational constants of Section 3 and strict improvement over `ShiftedSpinFlip`)**:
1. `ell2 * (55 - 3173 / 100) = 3769740 / 4411843 = S_min_corner`.
2. `CVal_corner = 116295260 / 4411843`, `pVal_corner = 48530273 / 23259052`,
   `mStar_corner = -364442089 / 18607241600 < 0`.
3. Strictly sharper than `ShiftedSpinFlip`:
   `S_min_shift < S_min_corner`, `CVal_corner < CVal_shift`, and `mStar_shift < mStar_corner < 0`. -/
theorem section3_corner_constants_and_S_min :
    ell2 * (55 - 3173 / 100) = S_min_corner ∧
    CVal_corner = 116295260 / 4411843 ∧
    pVal_corner = 48530273 / 23259052 ∧
    mStar_corner = -364442089 / 18607241600 ∧
    mStar_corner < 0 ∧
    S_min_shift < S_min_corner ∧
    CVal_corner < CVal_shift ∧
    mStar_shift < mStar_corner := by
  simp only [ell2, S_min_corner, CVal_corner, pVal_corner, mStar_corner,
    S_min_shift, CVal_shift, mStar_shift, c0, c1, c2, dVal]
  norm_num

/-- **Section 3b (Strengthened uniform rank-five lower bound `q(L) ≥ m_* ‖L‖_HS²`)**:
For any complex matrix `L ∈ M₁₆(ℂ)` admitting a rank-five left or right support projection `P`
satisfying `A₁(P) - β A₃(P) - γ A₄(P) ≤ 3173 / 100`:
1. `S_prof P ≥ 3769740 / 4411843`;
2. `qWit L ≥ (-364442089 / 18607241600) * hsNormSq L`. -/
theorem corner_uniform_rank5_lower_bound (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hside : P * L = L ∨ L * P = L)
    (hprof : A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3173 / 100) :
    S_min_corner ≤ S_prof P ∧ mStar_corner * hsNormSq L ≤ qWit L := by
  have hc := section3_corner_constants_and_S_min
  have hc4 := section4_constants_and_S_min
  have hell2_pos : 0 < ell2 := witness_coeffs_and_threshold_identities.2.2.2.2.2.1
  have hc1_pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hsum55 : A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 55 := by
    have hpars := (pauli4_orthonormal_and_parseval P).2.2.1
    have hnormP : hsNormSq P = 5 := by
      have h : hsInner P P = (5 : ℂ) := by
        have htr : hsInner P P = (Pᴴ * P).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [htr, hPH, hP2, hPtr]
      have hself : hsInner P P = (hsNormSq P : ℂ) := by
        unfold hsInner hsNormSq
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hself] at h; exact_mod_cast h
    have hA0 : A_sec 0 P = 25 := by
      unfold A_sec
      have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        constructor
        · intro h; funext k; by_contra hne; exact h trivial hne
        · intro h k _; rw [h]; simp
      rw [hfilt, Finset.sum_singleton]
      have h01 : pauli4 (fun _ => 0) = (1 : M4) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; simp [pauli4, pauli1]
        · simp only [pauli4, Matrix.one_apply, hxy, ↓reduceIte]
          have hex : ∃ k : Fin 4, x k ≠ y k := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])
      rw [h01, Matrix.one_mul, hPtr]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hpars
    linarith
  have hS_ge : S_min_corner ≤ S_prof P := by
    have hS_id : S_prof P = ell2 * (55 - (A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P)) := by
      unfold S_prof
      have hb : ell2 * betaVal = ell3 - ell2 := by
        rw [hc4.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hg : ell2 * gammaVal = ell4 - ell2 := by
        rw [hc4.2.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hA2 : A_sec 2 P = 55 - A_sec 1 P - A_sec 3 P - A_sec 4 P := by linarith
      rw [hA2]
      linear_combination -A_sec 3 P * hb - A_sec 4 P * hg
    rw [hS_id, ← hc.1]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hell2_pos)
  have hleft : ∀ M : M4, P * M = M → mStar_corner * hsNormSq M ≤ qWit M := by
    intro M hPM
    have hCpos : 0 < CVal_corner := by rw [hc.2.1]; norm_num
    set p1 : ℝ := 55 / CVal_corner
    have hp1_pos : 0 < p1 := div_pos (by norm_num) hCpos
    have hPne : P ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
    obtain ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, _⟩, _⟩ :=
      lemma1_compression_bound_and_sharpness hp1_pos P hPH hP2 hPne
    obtain ⟨z, ⟨hQz, hQEz, _⟩, _⟩ :=
      lemma1_schur_complement_identity hp1_pos P X₀ hPH hP2 hPX₀ hPDX₀
    have hEq2 := (leakage_cauchy_schwarz_and_eigenvalue_bounds hp1_pos P X₀ z
      hPH hP2 hPtr hPX₀ hPDX₀ hQz hQEz).2.2
    have hminpos : 0 < min p1 c1 := lt_min hp1_pos hc1_pos
    have hleak_nn : 0 ≤ min p1 c1 * hsNormSq ((1 - P) * Ep p1 P) :=
      mul_nonneg (le_of_lt hminpos) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ha_ub : (hsInner P X₀).re ≤ (25 / p1 + CVal_corner) / 16 := by
      unfold CVal_corner
      linarith only [hEq2, hS_ge, hleak_nn]
    have hden_pos : 0 < (25 / p1 + CVal_corner) / 16 := by
      have : (25 / p1 + CVal_corner) / 16 = (16 / 11) * CVal_corner / 16 := by
        unfold p1; field_simp [ne_of_gt hCpos]; ring
      linarith [hCpos]
    have hinv_ge : ((25 / p1 + CVal_corner) / 16)⁻¹ ≤ (hsInner P X₀).re⁻¹ :=
      (inv_le_inv₀ hden_pos ha_pos).mpr ha_ub
    have hcoeff : ((25 / p1 + CVal_corner) / 16)⁻¹ - tVal p1 = (121 / CVal_corner - dVal) / 16 := by
      unfold p1 tVal
      field_simp [ne_of_gt hCpos]; ring
    have htr_le : ‖M.trace‖ ^ 2 ≤ 5 * hsNormSq M := by
      have hPM_inner : hsInner P M = M.trace := by
        have h1 : hsInner P M = (Pᴴ * M).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [h1, hPH, hPM]
      set α : ℂ := hsInner P M / 5
      have hnn : 0 ≤ ∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ((∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
          ((hsNormSq M - ‖hsInner P M‖ ^ 2 / 5 : ℝ) : ℂ) := by
        have hpt : ∀ x y : Q4, ((‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
            star (M x y) * M x y - α * (star (M x y) * P x y) -
            star α * (star (P x y) * M x y) + (star α * α) * (star (P x y) * P x y) := by
          intro x y
          rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
          simp only [star_sub, star_mul']; ring
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hMM : ∑ x : Q4, ∑ y : Q4, star (M x y) * M x y = (hsNormSq M : ℂ) := by
          unfold hsNormSq; rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hPP : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (5 : ℂ) := by
          have h1 : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (Pᴴ * P).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]
          rw [h1, hPH, hP2, hPtr]
        have hMP : ∑ x : Q4, ∑ y : Q4, star (M x y) * P x y = star (hsInner P M) := by
          unfold hsInner; simp only [star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
        have hPM' : ∑ x : Q4, ∑ y : Q4, star (P x y) * M x y = hsInner P M := by
          unfold hsInner; simp only [Complex.star_def]
        rw [hMM, hPP, hMP, hPM']
        have hnorm_sq : ((‖hsInner P M‖ ^ 2 : ℝ) : ℂ) = star (hsInner P M) * hsInner P M := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, hnorm_sq, α, Complex.ofReal_ofNat,
          star_div₀, star_ofNat]
        ring
      have hre := congrArg Complex.re hexp
      simp only [Complex.ofReal_re] at hre
      rw [← hPM_inner]; linarith
    have hneg_coeff : (121 / CVal_corner - dVal) / 16 < 0 := by
      have hm_neg : mStar_corner < 0 := hc.2.2.2.2.1
      unfold mStar_corner at hm_neg; linarith
    have hqM := hbound M hPM
    have hstep1 : ((121 / CVal_corner - dVal) / 16) * ‖M.trace‖ ^ 2 ≤
        ((hsInner P X₀).re⁻¹ - tVal p1) * ‖M.trace‖ ^ 2 := by
      rw [← hcoeff]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep2 : mStar_corner * hsNormSq M ≤ ((121 / CVal_corner - dVal) / 16) * ‖M.trace‖ ^ 2 := by
      unfold mStar_corner; nlinarith
    linarith
  refine ⟨hS_ge, ?_⟩
  rcases hside with hPL | hLP
  · exact hleft L hPL
  · rw [← (pauli4_orthonormal_and_parseval L).2.2.2.2]
    have hnorm : hsNormSq Lᴴ = hsNormSq L := by
      unfold hsNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp [Matrix.conjTranspose_apply]
    rw [← hnorm]
    have hPLh : P * Lᴴ = Lᴴ := by
      calc P * Lᴴ = Pᴴ * Lᴴ := by rw [hPH]
        _ = (L * P)ᴴ := (Matrix.conjTranspose_mul L P).symm
        _ = Lᴴ := by rw [hLP]
    exact hleft Lᴴ hPLh

/-- **Section 3c (Exact rational probability thresholds at `F = 0.7476, 0.74765, 0.74767`)**:
1. At `F₁ = 1869/2500 = 0.7476`: `g(F₁) / m_* > 1545 / 10000` (`0.1545`).
2. At `F₂ = 14953/20000 = 0.74765`: `g(F₂) / m_* > 1843 / 10000` (`0.1843`).
3. At `F₃ = 74767/100000 = 0.74767`: `g(F₃) / m_* > 1962 / 10000` (`0.1962`). -/
theorem corner_three_fidelity_probability_thresholds :
    gBernstein F1_thresh / mStar_corner = 687632907128445601013 / 4448755969238281250000 ∧
    (1545 : ℝ) / 10000 < gBernstein F1_thresh / mStar_corner ∧
    gBernstein F2_thresh / mStar_corner = 3358750551433966183164293 / 18222104450000000000000000 ∧
    (1843 : ℝ) / 10000 < gBernstein F2_thresh / mStar_corner ∧
    gBernstein F3_thresh / mStar_corner = 2234787885611500533780891813 / 11388815281250000000000000000 ∧
    (1962 : ℝ) / 10000 < gBernstein F3_thresh / mStar_corner := by
  have hm := section3_corner_constants_and_S_min.2.2.2.1
  rw [hm]
  simp only [gBernstein, F1_thresh, F2_thresh, F3_thresh, c0, c1, c2, c3, c4]
  norm_num

/-- **Section 3 Main Theorem (Corner-compressed two-sided support obstruction)**:
For any finite unit-norm ensemble `{(w_i, L_i)}_{i ∈ s}` with witness expectation `g(F)`
at `F ∈ [0.7476, 1]`, the sub-ensemble `Bad` of rank-five seeds whose both support projections
strictly fail the two-sided resolvent certificate satisfies:
1. `A₃(P) < 25/2` and `A₄(P) < 123/50` on both supports;
2. `∑_{i ∈ Bad} w_i ≥ g(F) / m_*`;
3. `0.1545 < ∑_{i ∈ Bad} w_i` (for all `F ≥ 0.7476`);
4. `F ≥ 0.74765 → 0.1843 < ∑_{i ∈ Bad} w_i`;
5. `F ≥ 0.74767 → 0.1962 < ∑_{i ∈ Bad} w_i`. -/
theorem thm_corner_two_sided_support_obstruction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (L : ι → M4) (isR5 : ι → Prop) [DecidablePred isR5]
    (P4 : ι → M4) (PL PR : ι → M4) (F : ℝ)
    (hF_lo : F1_thresh ≤ F) (hF_hi : F ≤ 1)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hL_unit : ∀ i ∈ s, hsNormSq (L i) = 1)
    (hR4 : ∀ i ∈ s, ¬ isR5 i →
      (P4 i)ᴴ = P4 i ∧ P4 i * P4 i = P4 i ∧ ((P4 i).trace).re ≤ 4 ∧ P4 i * L i = L i)
    (hR5 : ∀ i ∈ s, isR5 i →
      (PL i)ᴴ = PL i ∧ PL i * PL i = PL i ∧ (PL i).trace = 5 ∧ PL i * L i = L i ∧
      (PR i)ᴴ = PR i ∧ PR i * PR i = PR i ∧ (PR i).trace = 5 ∧ L i * PR i = L i ∧
      (∀ k : Fin 4, (PL i * pauliSiteN 4 k 1).trace = 0 ∧ (PL i * pauliSiteN 4 k 2).trace = 0))
    (hexp : ∑ i ∈ s, w i * qWit (L i) = gBernstein F) :
    let fail3 (P : M4) : Prop := S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
    let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
    (∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50) ∧
    gBernstein F / mStar_corner ≤ ∑ i ∈ Bad, w i ∧
    (1545 : ℝ) / 10000 < ∑ i ∈ Bad, w i ∧
    (F2_thresh ≤ F → (1843 : ℝ) / 10000 < ∑ i ∈ Bad, w i) ∧
    (F3_thresh ≤ F → (1962 : ℝ) / 10000 < ∑ i ∈ Bad, w i) := by
  classical
  dsimp only
  let fail3 : M4 → Prop := fun P => S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
  let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
  have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hBad_A34 : ∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50 := by
    intro i hi
    have his : i ∈ s := (Finset.mem_filter.mp hi).1
    rcases (Finset.mem_filter.mp hi).2 with ⟨hr5, hfailL, hfailR⟩
    rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, _, hPRH, hPR2, hPRtr, _, _⟩
    have hSL : S_prof (PL i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailL
    have hSR : S_prof (PR i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailR
    have hL34 := failed_certificate_A3_A4_bounds (PL i) hPLH hPL2 hPLtr hSL
    have hR34 := failed_certificate_A3_A4_bounds (PR i) hPRH hPR2 hPRtr hSR
    exact ⟨hL34.2.1, hL34.2.2, hR34.2.1, hR34.2.2⟩
  have hpt : ∀ i ∈ s, (if i ∈ Bad then mStar_corner * w i else 0) ≤ w i * qWit (L i) := by
    intro i his
    by_cases hiBad : i ∈ Bad
    · simp only [hiBad, ↓reduceIte]
      rcases (Finset.mem_filter.mp hiBad).2 with ⟨hr5, _, _⟩
      rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, _, _, _, _, halignL⟩
      have hprof := thm2_corner_compressed_rank5_profile (PL i) hPLH hPL2 hPLtr halignL
      have hlb := (corner_uniform_rank5_lower_bound (L i) (PL i) hPLH hPL2 hPLtr (Or.inl hPLL) hprof).2
      rw [hL_unit i his, mul_one] at hlb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlb (hw_nn i his)
    · simp only [hiBad, ↓reduceIte]
      have hq_nn : 0 ≤ qWit (L i) := by
        by_cases hr5 : isR5 i
        · rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, hPRH, hPR2, hPRtr, hLPR, _⟩
          have hnotboth : ¬ (fail3 (PL i) ∧ fail3 (PR i)) := fun h =>
            hiBad (Finset.mem_filter.mpr ⟨his, hr5, h⟩)
          have hcert : S_prof (PL i) + 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) ≥ T_cert ∨
              S_prof (PR i) + 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) ≥ T_cert := by
            by_contra h; push Not at h; exact hnotboth h
          exact two_sided_support_certificate_eq3 (L i) (PL i) (PR i)
            hPLH hPL2 hPLtr hPLL hPRH hPR2 hPRtr hLPR hcert
        · rcases hR4 i his hr5 with ⟨hP4H, hP42, hP4tr, hP4L⟩
          exact rank_le_four_witness_nonneg (L i) (P4 i) hP4H hP42 hP4tr hP4L
      exact mul_nonneg (hw_nn i his) hq_nn
  have hsum_le : mStar_corner * ∑ i ∈ Bad, w i ≤ gBernstein F := by
    have h1 := Finset.sum_le_sum hpt
    rw [hexp] at h1
    have hbad_sum : ∑ i ∈ s, (if i ∈ Bad then mStar_corner * w i else 0) =
        mStar_corner * ∑ i ∈ Bad, w i := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Bad]
    linarith only [h1, hbad_sum]
  have hm_neg : mStar_corner < 0 := section3_corner_constants_and_S_min.2.2.2.2.1
  have hF_ge : gBernstein F / mStar_corner ≤ ∑ i ∈ Bad, w i :=
    (div_le_iff_of_neg hm_neg).mpr (by linarith only [hsum_le])
  have hmono : ∀ F_ref : ℝ, 0 ≤ F_ref → F_ref ≤ F →
      gBernstein F_ref / mStar_corner ≤ gBernstein F / mStar_corner := by
    intro F_ref h0 hle
    have hg_le : gBernstein F ≤ gBernstein F_ref := by
      by_cases hEq : F_ref = F
      · rw [hEq]
      · exact le_of_lt (bernstein_mean_antitone_and_F0_ratio.1 F_ref F h0
          (lt_of_le_of_ne hle hEq) hF_hi)
    exact (div_le_iff_of_neg hm_neg).mpr (by
      rw [div_mul_cancel₀ _ (ne_of_lt hm_neg)]; exact hg_le)
  have hth := corner_three_fidelity_probability_thresholds
  refine ⟨hBad_A34, hF_ge, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hth.2.1
      (le_trans (hmono F1_thresh (by unfold F1_thresh; norm_num) hF_lo) hF_ge)
  · intro hF2
    exact lt_of_lt_of_le hth.2.2.2.1
      (le_trans (hmono F2_thresh (by unfold F2_thresh; norm_num) hF2) hF_ge)
  · intro hF3
    exact lt_of_lt_of_le hth.2.2.2.2.2
      (le_trans (hmono F3_thresh (by unfold F3_thresh; norm_num) hF3) hF_ge)

end

end IsotropicZeroErrorSchmidt.CornerCompression

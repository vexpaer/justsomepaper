import Mathlib
import ReweightedSymmetryGapCore

/-!
Module 2 (`ReweightedSymmetryGapTree`):
- Exact 508-leaf integer certificate tree for the Section 2 three-site scalar inequality
  `min(D_rw, B_rw, H_rw) ≤ 5582 / 5` (`Ψ ≤ 27.91 < M_rw = 57839 / 2072`) on
  `0 ≤ u ≤ x ≤ 1`, `0 ≤ v ≤ y ≤ 1`.
- Zero `sqrt` calls in the integer checker: `H_rw` uses exact AM-GM with integer divisors of `720`,
  and all 4D/2D quadratic bounds reduce to exact corner/edge evaluations.
- Public theorems: `certTree_valid`, `checkTree_sound`, `sec2_three_site_exact_certificate`.
-/

namespace IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

def S_rw : Int := 512
def SS_rw : Int := S_rw * S_rw
def BOUND_rw : Int := 5582 * SS_rw

inductive CertTree where
  | E : CertTree
  | D : Int → Int → CertTree
  | B : Int → Int → CertTree
  | H : Int → Int → Int → Int → CertTree
  | N : Nat → Int → CertTree → CertTree → CertTree
  deriving Repr

/-- Exact 1D quadratic upper bound on `a * t^2 + L * t` for `t ∈ [lo, hi]`. -/
def q1_ub (a L lo hi : Int) : Int :=
  let v1 := a * lo * lo + L * lo
  let v2 := a * hi * hi + L * hi
  let res := max v1 v2
  if a < 0 then
    let den := -2 * a
    if den * lo < L && L < den * hi then
      let v_vert := (L * L + 2 * den - 1) / (2 * den)
      max res v_vert
    else res
  else res

/-- Exact 2D quadratic upper bound on `A x^2 + B y^2 + C x y + Dx S x + Dy S y`
over `[xl, xh] × [yl, yh]` when `A + B + C ≥ 0`. -/
def quad2d_ub (A B C Dx Dy xl xh yl yh : Int) : Int :=
  let r1 := B * yl * yl + Dy * S_rw * yl + q1_ub A (C * yl + Dx * S_rw) xl xh
  let r2 := B * yh * yh + Dy * S_rw * yh + q1_ub A (C * yh + Dx * S_rw) xl xh
  let r3 := A * xl * xl + Dx * S_rw * xl + q1_ub B (C * xl + Dy * S_rw) yl yh
  let r4 := A * xh * xh + Dx * S_rw * xh + q1_ub B (C * xh + Dy * S_rw) yl yh
  max (max r1 r2) (max r3 r4)

def evalD_box (s1 s2 xl xh yl yh ul uh vl vh : Int) : Int :=
  let u_max := max ((320 + 400 * s1) * ul * ul - 800 * s1 * S_rw * ul)
                   ((320 + 400 * s1) * uh * uh - 800 * s1 * S_rw * uh)
  let v_max := max ((320 + 400 * s2) * vl * vl - 800 * s2 * S_rw * vl)
                   ((320 + 400 * s2) * vh * vh - 800 * s2 * S_rw * vh)
  let xy_max := quad2d_ub (-56 + 400 * s1) (-56 + 400 * s2) 2032 (-904) (-2296) xl xh yl yh
  1741 * SS_rw + xy_max + u_max + v_max

def evalB_uv (s1 s2 u v : Int) : Int :=
  (320 + 720 * s1) * u * u + (320 - 1440 * s1) * S_rw * u +
  (320 + 720 * s2) * v * v + (320 - 1440 * s2) * S_rw * v - 320 * u * v

def evalB_box (s1 s2 xl xh yl yh ul uh vl vh : Int) : Int :=
  let uv_max := max (max (evalB_uv s1 s2 ul vl) (evalB_uv s1 s2 ul vh))
                    (max (evalB_uv s1 s2 uh vl) (evalB_uv s1 s2 uh vh))
  let xy_max := quad2d_ub (-536 + 720 * s1) (-536 + 720 * s2) 1712 (-104) (-1496) xl xh yl yh
  1221 * SS_rw + xy_max + uv_max

def evalH_pt (s1 s2 alpha beta x y u v : Int) : Int :=
  1086 * SS_rw - 1004 * S_rw * x - 2396 * S_rw * y +
  (4 + 360 * s1) * x * x + (4 + 360 * s2) * y * y + 2072 * x * y +
  (320 + 360 * s1) * u * u + (680 - 720 * s1) * S_rw * u +
  (320 + 360 * s2) * v * v + (680 - 720 * s2) * S_rw * v - 680 * u * v +
  alpha * (S_rw - v) * (x - u) + beta * S_rw * (y - v)

def evalH_uv (s1 s2 alpha beta x y ul uh vl vh : Int) : Int :=
  max (max (evalH_pt s1 s2 alpha beta x y ul vl) (evalH_pt s1 s2 alpha beta x y ul vh))
      (max (evalH_pt s1 s2 alpha beta x y uh vl) (evalH_pt s1 s2 alpha beta x y uh vh))

def evalH_box (s1 s2 p q xl xh yl yh ul uh vl vh : Int) : Int :=
  let alpha := 720 + (720 / q) * p
  let beta := 720 + (720 / p) * q
  max (max (evalH_uv s1 s2 alpha beta xl yl ul uh vl vh)
           (evalH_uv s1 s2 alpha beta xl yh ul uh vl vh))
      (max (evalH_uv s1 s2 alpha beta xh yl ul uh vl vh)
           (evalH_uv s1 s2 alpha beta xh yh ul uh vl vh))

def checkTree : CertTree → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | t, xl, xh, yl, yh, ul, uh, vl, vh =>
    if ul > xh || vl > yh then true
    else
      let xl := max xl ul
      let yl := max yl vl
      let uh := min uh xh
      let vh := min vh yh
      match t with
      | .E => false
      | .D s1 s2 =>
        (s1 == 0 || s1 == 1) && (s2 == 0 || s2 == 1) &&
        5 * evalD_box s1 s2 xl xh yl yh ul uh vl vh ≤ BOUND_rw
      | .B s1 s2 =>
        (s1 == 0 || s1 == 1) && (s2 == 0 || s2 == 1) &&
        5 * evalB_box s1 s2 xl xh yl yh ul uh vl vh ≤ BOUND_rw
      | .H s1 s2 p q =>
        (s1 == 0 || s1 == 1) && (s2 == 0 || s2 == 1) &&
        0 < p && 0 < q && 720 % p == 0 && 720 % q == 0 &&
        5 * evalH_box s1 s2 p q xl xh yl yh ul uh vl vh ≤ BOUND_rw
      | .N ax mid l r =>
        if ax == 0 then
          checkTree l xl mid yl yh ul uh vl vh && checkTree r mid xh yl yh ul uh vl vh
        else if ax == 1 then
          checkTree l xl xh yl mid ul uh vl vh && checkTree r xl xh mid yh ul uh vl vh
        else if ax == 2 then
          checkTree l xl xh yl yh ul mid vl vh && checkTree r xl xh yl yh mid uh vl vh
        else if ax == 3 then
          checkTree l xl xh yl yh ul uh vl mid && checkTree r xl xh yl yh ul uh mid vh
        else false

open CertTree in
def certTree : CertTree :=
(N 0 256 (N 0 128 (N 1 256 (N 1 128 (N 1 64 (N 1 32 (N 1 16 (N 1 8 (N 1 4 (N 0 64 (N 0 32 (H 0 0 15 16) (N 1 2 (H 0 0 1 18) (H 0 0 4 15))) (N 1 2 (H 0 0 1 18) (H 0 0 1 5))) (N 2 64 (H 0 0 4 15) (B 1 1))) (N 2 64 (H 0 0 1 3) (B 1 1))) (N 2 64 (N 2 32 (N 1 24 (N 1 20 (H 0 0 2 5) (N 2 16 (N 1 22 (H 0 0 5 12) (N 1 23 (H 0 0 4 9) (N 2 8 (N 2 4 (N 2 2 (N 2 1 (N 0 64 (H 0 0 3 5) (N 3 12 (N 3 6 (N 0 96 (H 0 0 1 2) (N 0 112 (H 0 0 9 20) (N 0 120 (H 0 0 4 9) (N 0 124 (H 0 0 4 9) (N 0 126 (N 0 125 (H 0 0 5 12) (B 0 1)) (B 0 1)))))) (H 0 1 3 8)) (H 0 1 4 15))) (H 0 0 4 9)) (H 0 0 4 9)) (H 0 0 4 9)) (H 0 0 4 9)))) (H 0 0 9 20))) (N 2 16 (N 2 8 (N 1 28 (N 2 4 (N 1 26 (N 2 2 (N 1 25 (N 2 1 (N 0 64 (H 0 0 3 5) (N 3 12 (N 0 96 (H 0 0 1 2) (N 3 6 (N 0 112 (H 0 0 9 20) (N 0 120 (H 0 0 9 20) (N 0 124 (N 0 122 (H 0 0 4 9) (B 0 1)) (B 0 1)))) (B 0 1))) (B 0 1))) (N 0 64 (H 0 0 5 8) (N 3 12 (N 0 96 (H 0 0 1 2) (N 3 6 (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 9 20) (N 0 124 (H 0 0 4 9) (B 0 1)))) (B 0 1))) (B 0 1)))) (N 2 1 (N 0 64 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (N 0 116 (H 0 0 9 20) (N 0 118 (H 0 0 9 20) (B 0 1))) (B 0 1)))) (H 0 1 2 5)) (B 0 1))) (N 0 64 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 9 20) (B 0 1)))) (H 0 1 2 5)) (B 0 1))))) (N 1 25 (N 2 3 (N 0 65 (H 0 0 5 8) (N 3 12 (N 0 96 (H 0 0 1 2) (N 3 6 (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 9 20) (N 0 124 (H 0 0 4 9) (B 0 1)))) (H 0 1 2 5))) (B 0 1))) (H 0 0 4 9)) (N 2 3 (N 0 65 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 9 20) (B 0 1)))) (H 0 1 2 5)) (B 0 1))) (N 0 65 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 9 20) (N 0 124 (H 0 0 9 20) (B 0 1))))) (H 0 1 2 5)) (B 0 1)))))) (N 2 2 (N 1 27 (N 2 1 (N 0 64 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (N 0 116 (H 0 0 1 2) (B 0 1)) (B 0 1)))) (H 0 1 2 5)) (B 0 1))) (N 0 64 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (N 0 116 (H 0 0 1 2) (B 0 1)) (B 0 1)))) (H 0 1 5 12)) (B 0 1)))) (N 2 1 (N 0 64 (H 0 0 2 3) (N 3 14 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (B 0 1))) (B 0 1))) (N 0 64 (H 0 0 2 3) (N 3 14 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (B 0 1))) (B 0 1))))) (N 1 27 (N 2 3 (N 0 65 (H 0 0 5 8) (N 3 13 (N 3 6 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 1 2) (B 0 1)))) (H 0 1 5 12)) (B 0 1))) (N 0 65 (H 0 0 2 3) (N 3 13 (N 0 96 (H 0 0 8 15) (N 3 6 (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 1 2) (B 0 1))) (B 0 1))) (B 0 1)))) (N 2 3 (N 0 65 (H 0 0 2 3) (N 3 14 (N 0 96 (H 0 0 8 15) (N 0 112 (H 0 0 1 2) (B 0 1))) (B 0 1))) (N 3 14 (N 0 65 (H 0 0 4 5) (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 4 9) (B 0 1))))) (B 1 1)))))) (N 1 26 (H 0 0 9 20) (N 2 6 (N 1 27 (N 2 5 (N 0 66 (H 0 0 2 3) (N 3 13 (N 0 97 (H 0 0 8 15) (N 3 6 (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 1 2) (B 0 1))) (B 0 1))) (B 0 1))) (H 0 0 9 20)) (N 2 5 (N 3 14 (N 0 66 (H 0 0 4 5) (N 3 7 (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 1 2) (B 0 1)))) (H 0 1 5 12))) (B 1 1)) (N 0 66 (H 1 0 2 3) (N 3 14 (N 3 7 (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (N 0 120 (H 0 0 1 2) (B 0 1)))) (H 0 1 5 12)) (B 0 1))))) (H 0 0 1 2)))) (N 2 4 (N 2 2 (N 1 30 (N 2 1 (N 1 29 (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 4 9) (N 0 112 (N 3 14 (H 0 0 1 2) (B 0 1)) (B 0 1)))) (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 9 20) (N 0 112 (N 3 15 (H 0 0 1 2) (B 0 1)) (B 0 1))))) (N 1 29 (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 4 9) (N 0 112 (N 3 14 (H 0 0 1 2) (B 0 1)) (B 0 1)))) (N 3 15 (N 0 64 (H 0 0 4 5) (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 0 1)))) (N 2 1 (N 1 31 (N 3 15 (N 0 64 (H 0 0 4 5) (N 0 96 (H 0 0 5 9) (B 0 1))) (B 0 1)) (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (B 0 1)))) (N 1 31 (N 3 15 (N 0 64 (H 0 0 5 6) (N 0 96 (H 0 0 9 16) (B 0 1))) (B 0 1)) (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (B 0 1)))))) (N 1 30 (N 2 3 (N 1 29 (N 0 65 (H 0 0 2 3) (N 3 14 (N 3 7 (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1))) (H 0 1 5 12)) (B 0 1))) (N 3 15 (N 0 65 (H 0 0 4 5) (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 0 1))) (N 1 29 (N 0 65 (H 0 0 2 3) (N 3 14 (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1))) (B 0 1))) (N 3 15 (N 0 65 (H 0 0 4 5) (N 0 96 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 0 1)))) (N 2 3 (N 1 31 (N 3 15 (N 0 65 (H 0 0 5 6) (N 0 96 (H 0 0 9 16) (B 0 1))) (B 0 1)) (N 0 65 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (B 0 1)))) (N 1 31 (N 0 65 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (N 0 112 (N 0 104 (H 0 0 5 12) (B 0 1)) (B 0 1)))) (N 0 65 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (B 0 1))))))) (N 2 6 (N 1 30 (N 2 5 (N 1 29 (N 0 66 (H 0 0 2 3) (N 3 14 (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1))) (B 0 1))) (N 3 15 (N 0 66 (H 0 0 4 5) (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 1 1))) (N 1 29 (N 3 14 (N 0 66 (H 1 0 4 5) (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 1 1)) (N 3 15 (N 0 66 (H 1 0 5 6) (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 1 1)))) (N 2 5 (N 1 31 (N 0 66 (H 0 0 2 3) (N 0 97 (H 0 0 1 2) (N 0 112 (N 0 104 (H 0 0 5 12) (B 0 1)) (B 0 1)))) (N 0 66 (H 0 0 2 3) (N 0 97 (H 0 0 1 2) (B 0 1)))) (N 1 31 (N 0 66 (H 1 0 2 3) (N 0 97 (H 0 0 1 2) (N 0 112 (N 0 104 (H 0 0 5 12) (B 0 1)) (B 0 1)))) (N 0 66 (H 1 0 3 4) (N 0 97 (H 0 0 1 2) (B 0 1)))))) (N 1 30 (N 2 7 (N 1 29 (N 3 14 (N 0 67 (H 1 0 4 5) (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 1 2) (B 0 1)))) (B 1 1)) (N 3 15 (N 0 67 (H 1 0 5 6) (N 0 97 (H 0 0 5 9) (N 0 112 (H 0 0 8 15) (B 0 1)))) (B 1 1))) (H 0 0 1 2)) (N 2 7 (N 1 31 (N 0 67 (H 1 0 2 3) (N 3 15 (N 0 97 (H 0 0 9 16) (N 0 112 (H 0 0 8 15) (B 0 1))) (B 0 1))) (N 0 67 (H 1 0 3 4) (N 0 97 (H 0 0 1 2) (B 0 1)))) (N 1 31 (N 0 67 (H 1 0 2 3) (N 3 15 (N 0 97 (H 0 0 9 16) (N 0 112 (H 0 0 8 15) (B 0 1))) (B 0 1))) (N 0 67 (H 1 0 3 4) (N 0 97 (H 0 0 1 2) (N 0 112 (N 0 104 (H 0 0 4 9) (B 0 1)) (B 0 1)))))))))) (N 1 28 (H 0 0 1 2) (N 1 30 (H 0 0 1 2) (N 1 31 (H 0 0 1 2) (N 2 12 (N 2 10 (N 2 9 (N 0 68 (H 1 0 3 4) (N 3 16 (N 0 98 (H 0 0 3 5) (N 0 113 (H 0 0 8 15) (B 0 1))) (B 1 1))) (H 0 0 8 15)) (H 0 0 8 15)) (H 0 0 8 15)))))) (H 0 0 8 15))) (B 1 1)) (B 1 1))) (N 2 64 (N 2 32 (N 1 48 (N 1 40 (N 2 16 (N 2 8 (N 1 36 (N 2 4 (N 0 64 (H 0 0 2 3) (N 0 96 (H 0 0 1 2) (B 0 1))) (N 2 6 (N 2 5 (N 1 34 (N 1 33 (N 0 66 (H 0 0 3 4) (N 0 97 (H 0 0 1 2) (B 0 1))) (N 0 66 (H 0 0 3 4) (N 0 97 (H 0 0 1 2) (B 0 1)))) (N 0 66 (H 0 0 3 4) (N 0 97 (H 0 0 8 15) (B 0 1)))) (N 1 34 (N 1 33 (N 3 16 (N 0 66 (H 1 0 8 9) (N 0 97 (H 0 0 3 5) (B 0 1))) (B 1 1)) (N 0 66 (H 1 0 3 4) (N 0 97 (H 0 0 1 2) (B 0 1)))) (N 0 66 (B 1 1) (N 0 97 (H 0 0 8 15) (B 0 1))))) (N 2 7 (N 1 34 (N 1 33 (N 3 16 (N 0 67 (H 1 0 8 9) (N 0 97 (H 0 0 3 5) (B 0 1))) (B 1 1)) (N 0 67 (B 1 1) (N 0 97 (H 0 0 8 15) (B 0 1)))) (N 0 67 (B 1 1) (N 0 97 (H 0 0 8 15) (B 0 1)))) (N 1 34 (N 1 33 (N 3 16 (N 0 67 (H 1 0 8 9) (N 0 97 (H 0 0 3 5) (B 0 1))) (B 1 1)) (N 0 67 (B 1 1) (N 0 97 (H 0 0 8 15) (B 0 1)))) (N 1 35 (N 0 67 (B 1 1) (N 0 97 (B 1 1) (B 0 1))) (N 0 67 (B 1 1) (N 0 97 (B 1 1) (B 0 1)))))))) (N 0 64 (H 0 0 4 5) (B 0 1))) (N 1 36 (N 2 12 (N 2 10 (N 2 9 (N 1 34 (N 1 33 (N 0 68 (B 1 1) (N 0 98 (H 0 0 1 2) (B 0 1))) (N 3 17 (N 0 68 (B 1 1) (N 0 98 (B 1 1) (B 0 1))) (B 1 1))) (N 1 35 (N 0 68 (B 1 1) (N 0 98 (B 1 1) (B 0 1))) (N 0 68 (B 1 1) (N 0 98 (B 1 1) (B 0 1))))) (N 1 34 (N 1 33 (H 0 0 8 15) (N 3 17 (N 0 68 (B 1 1) (N 0 98 (B 1 1) (B 0 1))) (B 1 1))) (N 0 68 (B 1 1) (N 0 98 (B 1 1) (B 0 1))))) (N 1 34 (H 0 0 8 15) (B 1 1))) (B 1 1)) (B 1 1))) (B 1 1)) (N 2 16 (B 0 1) (B 1 1))) (B 0 1)) (B 1 1)) (B 1 1))) (B 1 1)) (B 1 1)) (D 0 1)) (N 1 256 (N 1 128 (N 2 128 (N 2 64 (N 2 32 (N 2 16 (N 1 64 (N 1 32 (N 3 16 (N 3 8 (N 1 16 (N 3 4 (N 1 8 (N 0 192 (H 0 0 1 8) (H 0 0 1 9)) (H 0 0 1 4)) (H 0 1 1 6)) (N 1 24 (N 0 192 (N 0 160 (N 3 4 (N 3 2 (N 1 20 (N 0 144 (H 0 0 3 8) (N 0 152 (H 0 0 3 8) (N 0 156 (H 0 0 3 8) (N 1 18 (H 0 0 1 3) (B 0 1))))) (N 0 144 (N 2 8 (N 0 136 (N 1 22 (H 0 0 2 5) (N 2 4 (N 2 2 (N 3 1 (N 0 132 (N 0 130 (N 1 23 (H 0 0 5 12) (B 0 0)) (B 0 0)) (B 0 0)) (B 0 1)) (N 1 23 (H 0 0 5 12) (B 0 0))) (H 0 0 5 12))) (N 1 22 (N 2 4 (N 1 21 (H 0 0 3 8) (B 0 1)) (H 0 0 2 5)) (B 0 0))) (H 0 0 5 12)) (N 2 8 (B 0 1) (N 1 22 (H 0 0 3 8) (B 0 0))))) (H 0 1 3 8)) (H 0 1 1 3)) (N 0 176 (N 0 168 (N 0 164 (N 0 162 (N 0 161 (N 1 20 (N 1 18 (H 0 0 5 16) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1))) (B 0 1)) (N 0 192 (N 0 160 (N 0 144 (N 1 28 (N 2 8 (N 0 136 (N 0 132 (N 0 130 (N 0 129 (N 1 26 (N 2 4 (B 0 1) (H 0 0 4 9)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (N 0 136 (N 1 26 (H 0 0 4 9) (N 0 132 (H 0 0 9 20) (B 0 1))) (N 2 12 (B 0 1) (N 0 140 (H 0 0 4 9) (B 0 1))))) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)))) (N 0 192 (H 0 1 1 4) (B 0 1))) (B 0 1)) (B 0 1)) (B 0 1)) (N 0 192 (N 0 160 (N 1 64 (N 1 32 (N 3 16 (N 3 8 (N 1 16 (N 3 4 (H 0 0 1 4) (H 0 1 1 5)) (N 1 24 (H 0 0 2 5) (N 1 28 (N 0 144 (H 0 0 9 20) (N 2 24 (N 2 20 (B 0 1) (N 0 152 (H 0 0 4 9) (B 0 1))) (B 1 1))) (N 0 144 (N 1 30 (H 0 0 1 2) (B 1 1)) (B 0 1))))) (H 0 1 5 18)) (B 1 1)) (B 1 1)) (B 0 1)) (N 1 64 (N 1 32 (N 3 16 (N 3 8 (N 1 16 (N 3 4 (H 0 0 5 24) (H 0 1 3 16)) (N 1 24 (N 0 176 (N 0 168 (H 0 0 3 8) (N 1 20 (H 0 0 1 3) (B 0 1))) (B 0 1)) (B 0 1))) (H 0 1 1 4)) (B 0 1)) (B 0 1)) (B 0 1))) (N 0 224 (N 0 208 (N 1 64 (N 1 32 (N 1 16 (N 3 8 (N 3 4 (H 0 0 1 5) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)) (B 0 1)))) (N 1 64 (N 1 32 (N 3 16 (N 3 8 (N 1 16 (N 3 4 (H 0 0 2 9) (H 0 1 3 16)) (N 1 24 (N 1 20 (H 0 0 3 10) (N 0 192 (B 1 1) (N 0 224 (B 1 1) (B 0 1)))) (N 0 192 (B 1 1) (B 0 1)))) (H 0 1 4 15)) (B 1 1)) (B 1 1)) (B 1 1))) (B 1 1)) (B 1 1)) (D 1 1)) (D 0 1))) (N 0 384 (N 2 192 (N 2 96 (B 0 1) (B 1 1)) (B 1 1)) (N 2 256 (D 0 1) (N 0 448 (D 1 1) (N 0 480 (D 1 1) (N 0 496 (D 1 1) (N 1 256 (D 1 1) (N 3 256 (D 0 0) (D 0 1)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Exact integer certificate validity** (508 leaves, zero `sqrt`s, checked by kernel `rfl`). -/
theorem certTree_valid :
    checkTree certTree 0 S_rw 0 S_rw 0 S_rw 0 S_rw = true := by
  rfl

/-! ## Soundness of `checkTree` -/

private lemma quad1d_convex_le (a b c lo hi t : ℝ) (ha : 0 ≤ a) (hlo : lo ≤ t) (hhi : t ≤ hi) :
    a * t ^ 2 + b * t + c ≤ max (a * lo ^ 2 + b * lo + c) (a * hi ^ 2 + b * hi + c) := by
  by_cases hEq : hi = lo
  · have ht : t = lo := by linarith
    subst ht; exact le_max_left _ _
  · have hlt : lo < hi := lt_of_le_of_ne (by linarith) (Ne.symm hEq)
    rcases le_total (a * lo ^ 2 + b * lo + c) (a * hi ^ 2 + b * hi + c) with h | h
    · rw [max_eq_right h]
      have h1 : 0 ≤ (hi - t) * ((a * hi ^ 2 + b * hi + c) - (a * lo ^ 2 + b * lo + c)) :=
        mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h)
      have h2 : 0 ≤ a * (hi - lo) * ((hi - t) * (t - lo)) :=
        mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hlt)))
          (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo))
      have hid : (hi - lo) * ((a * hi ^ 2 + b * hi + c) - (a * t ^ 2 + b * t + c)) =
          (hi - t) * ((a * hi ^ 2 + b * hi + c) - (a * lo ^ 2 + b * lo + c)) +
          a * (hi - lo) * ((hi - t) * (t - lo)) := by ring
      nlinarith
    · rw [max_eq_left h]
      have h1 : 0 ≤ (t - lo) * ((a * lo ^ 2 + b * lo + c) - (a * hi ^ 2 + b * hi + c)) :=
        mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h)
      have h2 : 0 ≤ a * (hi - lo) * ((hi - t) * (t - lo)) :=
        mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hlt)))
          (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo))
      have hid : (hi - lo) * ((a * lo ^ 2 + b * lo + c) - (a * t ^ 2 + b * t + c)) =
          (t - lo) * ((a * lo ^ 2 + b * lo + c) - (a * hi ^ 2 + b * hi + c)) +
          a * (hi - lo) * ((hi - t) * (t - lo)) := by ring
      nlinarith

private lemma int_ceil_div_mul_ge (n d : Int) (hd : 0 < d) :
    (n : ℝ) ≤ (((n + d - 1) / d : Int) : ℝ) * (d : ℝ) := by
  have h1 : n ≤ (n + d - 1) / d * d := by
    have hdiv := Int.mul_ediv_add_emod (n + d - 1) d
    have hcomm : d * ((n + d - 1) / d) = (n + d - 1) / d * d := Int.mul_comm _ _
    have hlt := Int.emod_lt_of_pos (n + d - 1) hd
    omega
  exact_mod_cast h1

private lemma q1_ub_sound (a L lo hi : Int) (t : ℝ) (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ)) :
    (a : ℝ) * t ^ 2 + (L : ℝ) * t ≤ (q1_ub a L lo hi : ℝ) := by
  unfold q1_ub
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte]
    have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    set den : Int := -2 * a
    have hden_pos : 0 < den := by omega
    have h2den_pos : 0 < 2 * den := by omega
    by_cases hmid : den * lo < L ∧ L < den * hi
    · have hb : (decide (den * lo < L) && decide (L < den * hi)) = true := by
        simp [hmid.1, hmid.2]
      simp only [hb, ↓reduceIte, Int.cast_max]
      refine le_trans ?_ (le_max_right _ _)
      have hceil := int_ceil_div_mul_ge (L * L) (2 * den) h2den_pos
      have h2denR : ((2 * den : Int) : ℝ) = -4 * (a : ℝ) := by
        simp only [den]; push_cast; ring
      rw [h2denR] at hceil
      have hLL : ((L * L : Int) : ℝ) = (L : ℝ) ^ 2 := by push_cast; ring
      rw [hLL] at hceil
      have hsq : 0 ≤ (2 * (a : ℝ) * t + (L : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    · have hb : (decide (den * lo < L) && decide (L < den * hi)) = false := by
        by_cases h1 : den * lo < L
        · have h2 : ¬ (L < den * hi) := fun h2 => hmid ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_max]
      by_cases h1 : L ≤ den * lo
      · refine le_trans ?_ (le_max_left _ _)
        have h1R : (L : ℝ) ≤ -2 * (a : ℝ) * (lo : ℝ) := by
          have : (L : ℝ) ≤ ((den * lo : Int) : ℝ) := by exact_mod_cast h1
          simp only [den] at this; push_cast at this; linarith
        have hprod : (t - (lo : ℝ)) * ((a : ℝ) * (t + (lo : ℝ)) + (L : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (by nlinarith)
        push_cast; nlinarith
      · have h2 : den * hi ≤ L := by omega
        refine le_trans ?_ (le_max_right _ _)
        have h2R : -2 * (a : ℝ) * (hi : ℝ) ≤ (L : ℝ) := by
          have : ((den * hi : Int) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
          simp only [den] at this; push_cast at this; linarith
        have hprod : ((hi : ℝ) - t) * ((a : ℝ) * (t + (hi : ℝ)) + (L : ℝ)) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr hhi) (by nlinarith)
        push_cast; nlinarith
  · simp only [ha, ↓reduceIte, Int.cast_max]
    have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (not_lt.mp ha)
    have h := quad1d_convex_le (a : ℝ) (L : ℝ) 0 (lo : ℝ) (hi : ℝ) t haR hlo hhi
    simp only [add_zero] at h
    have hlo_sq : (a : ℝ) * (lo : ℝ) ^ 2 = (a : ℝ) * (lo : ℝ) * (lo : ℝ) := by ring
    have hhi_sq : (a : ℝ) * (hi : ℝ) ^ 2 = (a : ℝ) * (hi : ℝ) * (hi : ℝ) := by ring
    rw [hlo_sq, hhi_sq] at h
    push_cast; exact h

private lemma quad2d_ub_sound (A B C Dx Dy xl xh yl yh : Int) (X Y : ℝ)
    (hABC : 0 ≤ A + B + C)
    (hxl : (xl : ℝ) ≤ X) (hxh : X ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ Y) (hyh : Y ≤ (yh : ℝ)) :
    (A : ℝ) * X ^ 2 + (B : ℝ) * Y ^ 2 + (C : ℝ) * X * Y +
      (Dx : ℝ) * (S_rw : ℝ) * X + (Dy : ℝ) * (S_rw : ℝ) * Y ≤
    (quad2d_ub A B C Dx Dy xl xh yl yh : ℝ) := by
  let Q : ℝ → ℝ → ℝ := fun x y =>
    (A : ℝ) * x ^ 2 + (B : ℝ) * y ^ 2 + (C : ℝ) * x * y +
      (Dx : ℝ) * (S_rw : ℝ) * x + (Dy : ℝ) * (S_rw : ℝ) * y
  have hQ_edge : ∀ x y : ℝ, (xl : ℝ) ≤ x → x ≤ (xh : ℝ) → (yl : ℝ) ≤ y → y ≤ (yh : ℝ) →
      (x = xl ∨ x = xh ∨ y = yl ∨ y = yh) →
      Q x y ≤ (quad2d_ub A B C Dx Dy xl xh yl yh : ℝ) := by
    intro x y hx1 hx2 hy1 hy2 hedge
    unfold quad2d_ub
    simp only [Int.cast_max]
    rcases hedge with rfl | rfl | rfl | rfl
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      have hq := q1_ub_sound B (C * xl + Dy * S_rw) yl yh y hy1 hy2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hq := q1_ub_sound B (C * xh + Dy * S_rw) yl yh y hy1 hy2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      have hq := q1_ub_sound A (C * yl + Dx * S_rw) xl xh x hx1 hx2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      have hq := q1_ub_sound A (C * yh + Dx * S_rw) xl xh x hx1 hx2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
  let s_neg : ℝ := max ((xl : ℝ) - X) ((yl : ℝ) - Y)
  let s_pos : ℝ := min ((xh : ℝ) - X) ((yh : ℝ) - Y)
  have hs_neg : s_neg ≤ 0 := max_le (by linarith) (by linarith)
  have hs_pos : 0 ≤ s_pos := le_min (by linarith) (by linarith)
  have hABC_R : (0 : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) := by exact_mod_cast hABC
  have hdiag : Q X Y ≤ max (Q (X + s_neg) (Y + s_neg)) (Q (X + s_pos) (Y + s_pos)) := by
    have h := quad1d_convex_le ((A : ℝ) + (B : ℝ) + (C : ℝ))
      (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) +
        (Dx : ℝ) * (S_rw : ℝ) + (Dy : ℝ) * (S_rw : ℝ))
      (Q X Y) s_neg s_pos 0 hABC_R hs_neg hs_pos
    have h0 : ((A : ℝ) + (B : ℝ) + (C : ℝ)) * 0 ^ 2 +
        (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) +
          (Dx : ℝ) * (S_rw : ℝ) + (Dy : ℝ) * (S_rw : ℝ)) * 0 + Q X Y = Q X Y := by ring
    have h1 : ∀ s : ℝ, ((A : ℝ) + (B : ℝ) + (C : ℝ)) * s ^ 2 +
        (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) +
          (Dx : ℝ) * (S_rw : ℝ) + (Dy : ℝ) * (S_rw : ℝ)) * s + Q X Y = Q (X + s) (Y + s) := by
      intro s; dsimp only [Q]; ring
    rw [h0, h1 s_neg, h1 s_pos] at h
    exact h
  have hneg_in : Q (X + s_neg) (Y + s_neg) ≤ (quad2d_ub A B C Dx Dy xl xh yl yh : ℝ) := by
    apply hQ_edge (X + s_neg) (Y + s_neg)
    · have := le_max_left ((xl : ℝ) - X) ((yl : ℝ) - Y); linarith
    · linarith
    · have := le_max_right ((xl : ℝ) - X) ((yl : ℝ) - Y); linarith
    · linarith
    · rcases le_total ((xl : ℝ) - X) ((yl : ℝ) - Y) with h | h
      · right; right; left; dsimp only [s_neg]; rw [max_eq_right h]; ring
      · left; dsimp only [s_neg]; rw [max_eq_left h]; ring
  have hpos_in : Q (X + s_pos) (Y + s_pos) ≤ (quad2d_ub A B C Dx Dy xl xh yl yh : ℝ) := by
    apply hQ_edge (X + s_pos) (Y + s_pos)
    · linarith
    · have := min_le_left ((xh : ℝ) - X) ((yh : ℝ) - Y); linarith
    · linarith
    · have := min_le_right ((xh : ℝ) - X) ((yh : ℝ) - Y); linarith
    · rcases le_total ((xh : ℝ) - X) ((yh : ℝ) - Y) with h | h
      · right; left; dsimp only [s_pos]; rw [min_eq_left h]; ring
      · right; right; right; dsimp only [s_pos]; rw [min_eq_right h]; ring
  exact le_trans hdiag (max_le hneg_in hpos_in)

private lemma g_rw_lower (s1 s2 : Int) (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (x y u v : ℝ) :
    (s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2) ≤ g_rw x y u v := by
  unfold g_rw
  have h1 : (s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) ≤ max 0 (2 * u - u ^ 2 - x ^ 2) := by
    rcases hs1 with rfl | rfl
    · simp
    · simp
  have h2 : (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2) ≤ max 0 (2 * v - v ^ 2 - y ^ 2) := by
    rcases hs2 with rfl | rfl
    · simp
    · simp
  linarith

private lemma evalD_box_sound (s1 s2 xl xh yl yh ul uh vl vh : Int)
    (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (x y u v : ℝ)
    (hxl : (xl : ℝ) ≤ (S_rw : ℝ) * x) (hxh : (S_rw : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_rw : ℝ) * y) (hyh : (S_rw : ℝ) * y ≤ (yh : ℝ))
    (hul : (ul : ℝ) ≤ (S_rw : ℝ) * u) (huh : (S_rw : ℝ) * u ≤ (uh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_rw : ℝ) * v) (hvh : (S_rw : ℝ) * v ≤ (vh : ℝ)) :
    (SS_rw : ℝ) * D_rw x y u v ≤ (evalD_box s1 s2 xl xh yl yh ul uh vl vh : ℝ) := by
  set X := (S_rw : ℝ) * x
  set Y := (S_rw : ℝ) * y
  set U := (S_rw : ℝ) * u
  set V := (S_rw : ℝ) * v
  have hg := g_rw_lower s1 s2 hs1 hs2 x y u v
  have hSS : (SS_rw : ℝ) = (S_rw : ℝ) ^ 2 := by unfold SS_rw; push_cast; ring
  have hD_le : (SS_rw : ℝ) * D_rw x y u v ≤
      1741 * (SS_rw : ℝ) +
      (((-56 + 400 * s1 : Int) : ℝ) * X ^ 2 + ((-56 + 400 * s2 : Int) : ℝ) * Y ^ 2 +
        (2032 : ℝ) * X * Y + (-904 : ℝ) * (S_rw : ℝ) * X + (-2296 : ℝ) * (S_rw : ℝ) * Y) +
      (((320 + 400 * s1 : Int) : ℝ) * U ^ 2 - 800 * (s1 : ℝ) * (S_rw : ℝ) * U) +
      (((320 + 400 * s2 : Int) : ℝ) * V ^ 2 - 800 * (s2 : ℝ) * (S_rw : ℝ) * V) := by
    have hSS_nn : (0 : ℝ) ≤ (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
    have h400 : 400 * (SS_rw : ℝ) * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) +
        (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2)) ≤ 400 * (SS_rw : ℝ) * g_rw x y u v :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    unfold D_rw
    push_cast
    dsimp only [X, Y, U, V]
    rw [hSS] at h400 ⊢
    linarith
  have hxy := quad2d_ub_sound (-56 + 400 * s1) (-56 + 400 * s2) 2032 (-904) (-2296)
    xl xh yl yh X Y (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    hxl hxh hyl hyh
  have hu := quad1d_convex_le ((320 + 400 * s1 : Int) : ℝ) (-800 * (s1 : ℝ) * (S_rw : ℝ)) 0
    (ul : ℝ) (uh : ℝ) U (by rcases hs1 with rfl | rfl <;> norm_num) hul huh
  have hv := quad1d_convex_le ((320 + 400 * s2 : Int) : ℝ) (-800 * (s2 : ℝ) * (S_rw : ℝ)) 0
    (vl : ℝ) (vh : ℝ) V (by rcases hs2 with rfl | rfl <;> norm_num) hvl hvh
  unfold evalD_box
  push_cast at hD_le hxy hu hv ⊢
  have hu' : ((320 : ℝ) + 400 * (s1 : ℝ)) * U ^ 2 - 800 * (s1 : ℝ) * (S_rw : ℝ) * U ≤
      max (((320 : ℝ) + 400 * (s1 : ℝ)) * (ul : ℝ) * (ul : ℝ) - 800 * (s1 : ℝ) * (S_rw : ℝ) * (ul : ℝ))
          (((320 : ℝ) + 400 * (s1 : ℝ)) * (uh : ℝ) * (uh : ℝ) - 800 * (s1 : ℝ) * (S_rw : ℝ) * (uh : ℝ)) := by
    have hU : ((320 : ℝ) + 400 * (s1 : ℝ)) * U ^ 2 - 800 * (s1 : ℝ) * (S_rw : ℝ) * U =
        ((320 : ℝ) + 400 * (s1 : ℝ)) * U ^ 2 + (-800 * (s1 : ℝ) * (S_rw : ℝ)) * U + 0 := by ring
    have hpt : ∀ t : ℝ, ((320 : ℝ) + 400 * (s1 : ℝ)) * t ^ 2 + (-800 * (s1 : ℝ) * (S_rw : ℝ)) * t + 0 =
        ((320 : ℝ) + 400 * (s1 : ℝ)) * t * t - 800 * (s1 : ℝ) * (S_rw : ℝ) * t := fun t => by ring
    rw [hU, ← hpt ul, ← hpt uh]; exact hu
  have hv' : ((320 : ℝ) + 400 * (s2 : ℝ)) * V ^ 2 - 800 * (s2 : ℝ) * (S_rw : ℝ) * V ≤
      max (((320 : ℝ) + 400 * (s2 : ℝ)) * (vl : ℝ) * (vl : ℝ) - 800 * (s2 : ℝ) * (S_rw : ℝ) * (vl : ℝ))
          (((320 : ℝ) + 400 * (s2 : ℝ)) * (vh : ℝ) * (vh : ℝ) - 800 * (s2 : ℝ) * (S_rw : ℝ) * (vh : ℝ)) := by
    have hV : ((320 : ℝ) + 400 * (s2 : ℝ)) * V ^ 2 - 800 * (s2 : ℝ) * (S_rw : ℝ) * V =
        ((320 : ℝ) + 400 * (s2 : ℝ)) * V ^ 2 + (-800 * (s2 : ℝ) * (S_rw : ℝ)) * V + 0 := by ring
    have hpt : ∀ t : ℝ, ((320 : ℝ) + 400 * (s2 : ℝ)) * t ^ 2 + (-800 * (s2 : ℝ) * (S_rw : ℝ)) * t + 0 =
        ((320 : ℝ) + 400 * (s2 : ℝ)) * t * t - 800 * (s2 : ℝ) * (S_rw : ℝ) * t := fun t => by ring
    rw [hV, ← hpt vl, ← hpt vh]; exact hv
  linarith

private lemma evalB_uv_sound (s1 s2 ul uh vl vh : Int)
    (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (U V : ℝ) (hul : (ul : ℝ) ≤ U) (huh : U ≤ (uh : ℝ))
    (hvl : (vl : ℝ) ≤ V) (hvh : V ≤ (vh : ℝ)) :
    ((320 + 720 * s1 : Int) : ℝ) * U ^ 2 + ((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
    ((320 + 720 * s2 : Int) : ℝ) * V ^ 2 + ((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
    320 * U * V ≤
    (max (max (evalB_uv s1 s2 ul vl) (evalB_uv s1 s2 ul vh))
         (max (evalB_uv s1 s2 uh vl) (evalB_uv s1 s2 uh vh)) : ℝ) := by
  let f : ℝ → ℝ → ℝ := fun u v =>
    ((320 + 720 * s1 : Int) : ℝ) * u ^ 2 + ((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) * u +
    ((320 + 720 * s2 : Int) : ℝ) * v ^ 2 + ((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) * v -
    320 * u * v
  have hf_u : f U V ≤ max (f ul V) (f uh V) := by
    have h := quad1d_convex_le ((320 + 720 * s1 : Int) : ℝ)
      (((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) - 320 * V)
      (((320 + 720 * s2 : Int) : ℝ) * V ^ 2 + ((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) * V)
      (ul : ℝ) (uh : ℝ) U (by rcases hs1 with rfl | rfl <;> norm_num) hul huh
    have heq : ∀ u : ℝ, ((320 + 720 * s1 : Int) : ℝ) * u ^ 2 +
        (((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) - 320 * V) * u +
        (((320 + 720 * s2 : Int) : ℝ) * V ^ 2 + ((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) * V) =
        f u V := fun u => by dsimp only [f]; ring
    rw [heq U, heq ul, heq uh] at h; exact h
  have hf_v : ∀ u : Int, f u V ≤ max (evalB_uv s1 s2 u vl : ℝ) (evalB_uv s1 s2 u vh : ℝ) := by
    intro u
    have h := quad1d_convex_le ((320 + 720 * s2 : Int) : ℝ)
      (((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) - 320 * (u : ℝ))
      (((320 + 720 * s1 : Int) : ℝ) * (u : ℝ) ^ 2 + ((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) * (u : ℝ))
      (vl : ℝ) (vh : ℝ) V (by rcases hs2 with rfl | rfl <;> norm_num) hvl hvh
    have heq : ∀ v : ℝ, ((320 + 720 * s2 : Int) : ℝ) * v ^ 2 +
        (((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) - 320 * (u : ℝ)) * v +
        (((320 + 720 * s1 : Int) : ℝ) * (u : ℝ) ^ 2 + ((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) * (u : ℝ)) =
        f u v := fun v => by dsimp only [f]; ring
    have hev : ∀ v : Int, f u v = (evalB_uv s1 s2 u v : ℝ) := fun v => by
      dsimp only [f]; unfold evalB_uv; push_cast; ring
    rw [heq V, heq vl, heq vh, hev vl, hev vh] at h; exact h
  exact le_trans hf_u (max_le (le_trans (hf_v ul) (le_max_left _ _))
    (le_trans (hf_v uh) (le_max_right _ _)))

private lemma evalB_box_sound (s1 s2 xl xh yl yh ul uh vl vh : Int)
    (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (x y u v : ℝ)
    (hxl : (xl : ℝ) ≤ (S_rw : ℝ) * x) (hxh : (S_rw : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_rw : ℝ) * y) (hyh : (S_rw : ℝ) * y ≤ (yh : ℝ))
    (hul : (ul : ℝ) ≤ (S_rw : ℝ) * u) (huh : (S_rw : ℝ) * u ≤ (uh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_rw : ℝ) * v) (hvh : (S_rw : ℝ) * v ≤ (vh : ℝ)) :
    (SS_rw : ℝ) * B_rw x y u v ≤ (evalB_box s1 s2 xl xh yl yh ul uh vl vh : ℝ) := by
  set X := (S_rw : ℝ) * x
  set Y := (S_rw : ℝ) * y
  set U := (S_rw : ℝ) * u
  set V := (S_rw : ℝ) * v
  have hg := g_rw_lower s1 s2 hs1 hs2 x y u v
  have hSS : (SS_rw : ℝ) = (S_rw : ℝ) ^ 2 := by unfold SS_rw; push_cast; ring
  have hB_le : (SS_rw : ℝ) * B_rw x y u v ≤
      1221 * (SS_rw : ℝ) +
      (((-536 + 720 * s1 : Int) : ℝ) * X ^ 2 + ((-536 + 720 * s2 : Int) : ℝ) * Y ^ 2 +
        (1712 : ℝ) * X * Y + (-104 : ℝ) * (S_rw : ℝ) * X + (-1496 : ℝ) * (S_rw : ℝ) * Y) +
      (((320 + 720 * s1 : Int) : ℝ) * U ^ 2 + ((320 - 1440 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        ((320 + 720 * s2 : Int) : ℝ) * V ^ 2 + ((320 - 1440 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
        320 * U * V) := by
    have hSS_nn : (0 : ℝ) ≤ (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
    have h720 : 720 * (SS_rw : ℝ) * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) +
        (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2)) ≤ 720 * (SS_rw : ℝ) * g_rw x y u v :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    unfold B_rw
    push_cast
    dsimp only [X, Y, U, V]
    rw [hSS] at h720 ⊢
    linarith
  have hxy := quad2d_ub_sound (-536 + 720 * s1) (-536 + 720 * s2) 1712 (-104) (-1496)
    xl xh yl yh X Y (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    hxl hxh hyl hyh
  have huv := evalB_uv_sound s1 s2 ul uh vl vh hs1 hs2 U V hul huh hvl hvh
  unfold evalB_box
  push_cast at hB_le hxy huv ⊢
  linarith

private lemma am_gm_h_rw (p q : Int) (hp : 0 < p) (hq : 0 < q)
    (hp720 : 720 % p = 0) (hq720 : 720 % q = 0)
    (x y u v : ℝ) (hu : u ≤ x) (hv : v ≤ y) (hv1 : v ≤ 1) :
    720 * h_rw x y u v ≤
      ((720 + (720 / q) * p : Int) : ℝ) * ((1 - v) * (x - u)) +
      ((720 + (720 / p) * q : Int) : ℝ) * (y - v) := by
  have hA : 0 ≤ (1 - v) * (x - u) := mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr hu)
  have hB : 0 ≤ y - v := sub_nonneg.mpr hv
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv_q : ((720 / q : Int) : ℝ) * (q : ℝ) = 720 := by
    have h : 720 / q * q = 720 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hq720)
    exact_mod_cast h
  have hdiv_p : ((720 / p : Int) : ℝ) * (p : ℝ) = 720 := by
    have h : 720 / p * p = 720 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hp720)
    exact_mod_cast h
  have hsq : 0 ≤ ((p : ℝ) * Real.sqrt ((1 - v) * (x - u)) - (q : ℝ) * Real.sqrt (y - v)) ^ 2 :=
    sq_nonneg _
  have hsA : Real.sqrt ((1 - v) * (x - u)) ^ 2 = (1 - v) * (x - u) := Real.sq_sqrt hA
  have hsB : Real.sqrt (y - v) ^ 2 = y - v := Real.sq_sqrt hB
  have h2ab : 2 * (p : ℝ) * (q : ℝ) * (Real.sqrt ((1 - v) * (x - u)) * Real.sqrt (y - v)) ≤
      (p : ℝ) ^ 2 * ((1 - v) * (x - u)) + (q : ℝ) ^ 2 * (y - v) := by
    nlinarith [hsq, hsA, hsB]
  have hmul : (p : ℝ) * (q : ℝ) * (720 * h_rw x y u v) ≤
      (p : ℝ) * (q : ℝ) * (((720 + (720 / q) * p : Int) : ℝ) * ((1 - v) * (x - u)) +
        ((720 + (720 / p) * q : Int) : ℝ) * (y - v)) := by
    unfold h_rw
    have hexp : (Real.sqrt ((1 - v) * (x - u)) + Real.sqrt (y - v)) ^ 2 =
        (1 - v) * (x - u) + (y - v) + 2 * (Real.sqrt ((1 - v) * (x - u)) * Real.sqrt (y - v)) := by
      nlinarith [hsA, hsB]
    rw [hexp]
    push_cast
    have ha : ((720 / q : Int) : ℝ) * (p : ℝ) * ((p : ℝ) * (q : ℝ)) = 720 * (p : ℝ) ^ 2 := by
      calc ((720 / q : Int) : ℝ) * (p : ℝ) * ((p : ℝ) * (q : ℝ))
          = (((720 / q : Int) : ℝ) * (q : ℝ)) * (p : ℝ) ^ 2 := by ring
        _ = 720 * (p : ℝ) ^ 2 := by rw [hdiv_q]
    have hb : ((720 / p : Int) : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ)) = 720 * (q : ℝ) ^ 2 := by
      calc ((720 / p : Int) : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ))
          = (((720 / p : Int) : ℝ) * (p : ℝ)) * (q : ℝ) ^ 2 := by ring
        _ = 720 * (q : ℝ) ^ 2 := by rw [hdiv_p]
    nlinarith [h2ab, ha, hb]
  have hpq : (0 : ℝ) < (p : ℝ) * (q : ℝ) := mul_pos hpR hqR
  nlinarith

private lemma evalH_box_sound (s1 s2 p q xl xh yl yh ul uh vl vh : Int)
    (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (hp : 0 < p) (hq : 0 < q) (hp720 : 720 % p = 0) (hq720 : 720 % q = 0)
    (x y u v : ℝ) (hu : u ≤ x) (hv : v ≤ y) (hv1 : v ≤ 1)
    (hxl : (xl : ℝ) ≤ (S_rw : ℝ) * x) (hxh : (S_rw : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_rw : ℝ) * y) (hyh : (S_rw : ℝ) * y ≤ (yh : ℝ))
    (hul : (ul : ℝ) ≤ (S_rw : ℝ) * u) (huh : (S_rw : ℝ) * u ≤ (uh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_rw : ℝ) * v) (hvh : (S_rw : ℝ) * v ≤ (vh : ℝ)) :
    (SS_rw : ℝ) * H_rw x y u v ≤ (evalH_box s1 s2 p q xl xh yl yh ul uh vl vh : ℝ) := by
  set alpha : Int := 720 + (720 / q) * p
  set beta : Int := 720 + (720 / p) * q
  let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y U V =>
    1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X - 2396 * (S_rw : ℝ) * Y +
    ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 + 2072 * X * Y +
    ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
    ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
    680 * U * V + (alpha : ℝ) * ((S_rw : ℝ) - V) * (X - U) + (beta : ℝ) * (S_rw : ℝ) * (Y - V)
  have hH_le : (SS_rw : ℝ) * H_rw x y u v ≤
      F ((S_rw : ℝ) * x) ((S_rw : ℝ) * y) ((S_rw : ℝ) * u) ((S_rw : ℝ) * v) := by
    have hg := g_rw_lower s1 s2 hs1 hs2 x y u v
    have hh := am_gm_h_rw p q hp hq hp720 hq720 x y u v hu hv hv1
    have hSS : (SS_rw : ℝ) = (S_rw : ℝ) ^ 2 := by unfold SS_rw; push_cast; ring
    have hSS_nn : (0 : ℝ) ≤ (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
    have h360 : 360 * (SS_rw : ℝ) * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) +
        (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2)) ≤ 360 * (SS_rw : ℝ) * g_rw x y u v :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    have h720 : (SS_rw : ℝ) * (720 * h_rw x y u v) ≤
        (SS_rw : ℝ) * ((alpha : ℝ) * ((1 - v) * (x - u)) + (beta : ℝ) * (y - v)) :=
      mul_le_mul_of_nonneg_left hh hSS_nn
    unfold H_rw; dsimp only [F]
    push_cast
    rw [hSS] at h360 h720 ⊢
    linarith
  have hF_x : ∀ X Y U V, (xl : ℝ) ≤ X → X ≤ (xh : ℝ) → F X Y U V ≤ max (F xl Y U V) (F xh Y U V) := by
    intro X Y U V hx1 hx2
    have h := quad1d_convex_le ((4 + 360 * s1 : Int) : ℝ)
      (-1004 * (S_rw : ℝ) + 2072 * Y + (alpha : ℝ) * ((S_rw : ℝ) - V))
      (1086 * (SS_rw : ℝ) - 2396 * (S_rw : ℝ) * Y + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
        680 * U * V - (alpha : ℝ) * ((S_rw : ℝ) - V) * U + (beta : ℝ) * (S_rw : ℝ) * (Y - V))
      (xl : ℝ) (xh : ℝ) X (by rcases hs1 with rfl | rfl <;> norm_num) hx1 hx2
    have heq : ∀ t : ℝ, ((4 + 360 * s1 : Int) : ℝ) * t ^ 2 +
        (-1004 * (S_rw : ℝ) + 2072 * Y + (alpha : ℝ) * ((S_rw : ℝ) - V)) * t +
        (1086 * (SS_rw : ℝ) - 2396 * (S_rw : ℝ) * Y + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
        680 * U * V - (alpha : ℝ) * ((S_rw : ℝ) - V) * U + (beta : ℝ) * (S_rw : ℝ) * (Y - V)) =
        F t Y U V := fun t => by dsimp only [F]; ring
    rw [heq X, heq xl, heq xh] at h; exact h
  have hF_y : ∀ X Y U V, (yl : ℝ) ≤ Y → Y ≤ (yh : ℝ) → F X Y U V ≤ max (F X yl U V) (F X yh U V) := by
    intro X Y U V hy1 hy2
    have h := quad1d_convex_le ((4 + 360 * s2 : Int) : ℝ)
      (-2396 * (S_rw : ℝ) + 2072 * X + (beta : ℝ) * (S_rw : ℝ))
      (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X + ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
        680 * U * V + (alpha : ℝ) * ((S_rw : ℝ) - V) * (X - U) - (beta : ℝ) * (S_rw : ℝ) * V)
      (yl : ℝ) (yh : ℝ) Y (by rcases hs2 with rfl | rfl <;> norm_num) hy1 hy2
    have heq : ∀ t : ℝ, ((4 + 360 * s2 : Int) : ℝ) * t ^ 2 +
        (-2396 * (S_rw : ℝ) + 2072 * X + (beta : ℝ) * (S_rw : ℝ)) * t +
        (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X + ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V -
        680 * U * V + (alpha : ℝ) * ((S_rw : ℝ) - V) * (X - U) - (beta : ℝ) * (S_rw : ℝ) * V) =
        F X t U V := fun t => by dsimp only [F]; ring
    rw [heq Y, heq yl, heq yh] at h; exact h
  have hF_u : ∀ X Y U V, (ul : ℝ) ≤ U → U ≤ (uh : ℝ) → F X Y U V ≤ max (F X Y ul V) (F X Y uh V) := by
    intro X Y U V hu1 hu2
    have h := quad1d_convex_le ((320 + 360 * s1 : Int) : ℝ)
      (((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) - 680 * V - (alpha : ℝ) * ((S_rw : ℝ) - V))
      (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X - 2396 * (S_rw : ℝ) * Y +
        ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 + 2072 * X * Y +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V +
        (alpha : ℝ) * ((S_rw : ℝ) - V) * X + (beta : ℝ) * (S_rw : ℝ) * (Y - V))
      (ul : ℝ) (uh : ℝ) U (by rcases hs1 with rfl | rfl <;> norm_num) hu1 hu2
    have heq : ∀ t : ℝ, ((320 + 360 * s1 : Int) : ℝ) * t ^ 2 +
        (((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) - 680 * V - (alpha : ℝ) * ((S_rw : ℝ) - V)) * t +
        (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X - 2396 * (S_rw : ℝ) * Y +
        ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 + 2072 * X * Y +
        ((320 + 360 * s2 : Int) : ℝ) * V ^ 2 + ((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) * V +
        (alpha : ℝ) * ((S_rw : ℝ) - V) * X + (beta : ℝ) * (S_rw : ℝ) * (Y - V)) =
        F X Y t V := fun t => by dsimp only [F]; ring
    rw [heq U, heq ul, heq uh] at h; exact h
  have hF_v : ∀ X Y U V, (vl : ℝ) ≤ V → V ≤ (vh : ℝ) → F X Y U V ≤ max (F X Y U vl) (F X Y U vh) := by
    intro X Y U V hv_lo hv_hi
    have h := quad1d_convex_le ((320 + 360 * s2 : Int) : ℝ)
      (((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) - 680 * U - (alpha : ℝ) * (X - U) - (beta : ℝ) * (S_rw : ℝ))
      (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X - 2396 * (S_rw : ℝ) * Y +
        ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 + 2072 * X * Y +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        (alpha : ℝ) * (S_rw : ℝ) * (X - U) + (beta : ℝ) * (S_rw : ℝ) * Y)
      (vl : ℝ) (vh : ℝ) V (by rcases hs2 with rfl | rfl <;> norm_num) hv_lo hv_hi
    have heq : ∀ t : ℝ, ((320 + 360 * s2 : Int) : ℝ) * t ^ 2 +
        (((680 - 720 * s2 : Int) : ℝ) * (S_rw : ℝ) - 680 * U - (alpha : ℝ) * (X - U) - (beta : ℝ) * (S_rw : ℝ)) * t +
        (1086 * (SS_rw : ℝ) - 1004 * (S_rw : ℝ) * X - 2396 * (S_rw : ℝ) * Y +
        ((4 + 360 * s1 : Int) : ℝ) * X ^ 2 + ((4 + 360 * s2 : Int) : ℝ) * Y ^ 2 + 2072 * X * Y +
        ((320 + 360 * s1 : Int) : ℝ) * U ^ 2 + ((680 - 720 * s1 : Int) : ℝ) * (S_rw : ℝ) * U +
        (alpha : ℝ) * (S_rw : ℝ) * (X - U) + (beta : ℝ) * (S_rw : ℝ) * Y) =
        F X Y U t := fun t => by dsimp only [F]; ring
    rw [heq V, heq vl, heq vh] at h; exact h
  have hF_pt : ∀ xi yi ui vi : Int,
      F xi yi ui vi = (evalH_pt s1 s2 alpha beta xi yi ui vi : ℝ) := fun xi yi ui vi => by
    dsimp only [F]; unfold evalH_pt; push_cast; ring
  have hF_uv : ∀ xi yi : Int,
      F xi yi ((S_rw : ℝ) * u) ((S_rw : ℝ) * v) ≤
        (evalH_uv s1 s2 alpha beta xi yi ul uh vl vh : ℝ) := fun xi yi => by
    unfold evalH_uv; simp only [Int.cast_max]
    refine le_trans (hF_u _ _ _ _ hul huh) (max_le ?_ ?_)
    · refine le_trans (hF_v _ _ _ _ hvl hvh) ?_
      rw [hF_pt, hF_pt]; exact le_max_left _ _
    · refine le_trans (hF_v _ _ _ _ hvl hvh) ?_
      rw [hF_pt, hF_pt]; exact le_max_right _ _
  unfold evalH_box
  change (SS_rw : ℝ) * H_rw x y u v ≤
    ((max (max (evalH_uv s1 s2 alpha beta xl yl ul uh vl vh)
               (evalH_uv s1 s2 alpha beta xl yh ul uh vl vh))
          (max (evalH_uv s1 s2 alpha beta xh yl ul uh vl vh)
               (evalH_uv s1 s2 alpha beta xh yh ul uh vl vh)) : Int) : ℝ)
  simp only [Int.cast_max]
  refine le_trans hH_le (le_trans (hF_x _ _ _ _ hxl hxh) (max_le ?_ ?_))
  · refine le_trans (hF_y _ _ _ _ hyl hyh) (le_trans (max_le (le_trans (hF_uv xl yl) (le_max_left _ _))
      (le_trans (hF_uv xl yh) (le_max_right _ _))) (le_max_left _ _))
  · refine le_trans (hF_y _ _ _ _ hyl hyh) (le_trans (max_le (le_trans (hF_uv xh yl) (le_max_left _ _))
      (le_trans (hF_uv xh yh) (le_max_right _ _))) (le_max_right _ _))

/-- **Soundness of `checkTree`**:
Any verified certificate tree `t` on an integer box `[xl, xh] × [yl, yh] × [ul, uh] × [vl, vh]`
proves `min(D_rw, min(B_rw, H_rw)) ≤ 5582 / 5` on all ordered real points in that box. -/
theorem checkTree_sound (t : CertTree) :
    ∀ (xl xh yl yh ul uh vl vh : Int),
      checkTree t xl xh yl yh ul uh vl vh = true →
      ∀ (x y u v : ℝ),
        u ≤ x → v ≤ y → v ≤ 1 →
        (xl : ℝ) ≤ (S_rw : ℝ) * x → (S_rw : ℝ) * x ≤ (xh : ℝ) →
        (yl : ℝ) ≤ (S_rw : ℝ) * y → (S_rw : ℝ) * y ≤ (yh : ℝ) →
        (ul : ℝ) ≤ (S_rw : ℝ) * u → (S_rw : ℝ) * u ≤ (uh : ℝ) →
        (vl : ℝ) ≤ (S_rw : ℝ) * v → (S_rw : ℝ) * v ≤ (vh : ℝ) →
        min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ 5582 / 5 := by
  induction t with
  | E =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy _ hxl hxh hyl hyh hul huh hvl hvh
    unfold checkTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp [hbf] at hchk
  | D s1 s2 =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy _ hxl hxh hyl hyh hul huh hvl hvh
    unfold checkTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hs1, hs2⟩, hbd⟩
      have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_rw : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_rw : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_rw : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_rw : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      have hD := evalD_box_sound s1 s2 (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh)
        hs1 hs2 x y u v hxl' hxh hyl' hyh hul huh' hvl hvh'
      have hbdR : (5 : ℝ) * (evalD_box s1 s2 (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh) : ℝ) ≤
          (BOUND_rw : ℝ) := by exact_mod_cast hbd
      have hB : (BOUND_rw : ℝ) = 5582 * (SS_rw : ℝ) := by unfold BOUND_rw; push_cast; ring
      have hSS_pos : (0 : ℝ) < (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
      refine le_trans (min_le_left _ _) ?_
      nlinarith
  | B s1 s2 =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy _ hxl hxh hyl hyh hul huh hvl hvh
    unfold checkTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hs1, hs2⟩, hbd⟩
      have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_rw : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_rw : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_rw : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_rw : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      have hB := evalB_box_sound s1 s2 (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh)
        hs1 hs2 x y u v hxl' hxh hyl' hyh hul huh' hvl hvh'
      have hbdR : (5 : ℝ) * (evalB_box s1 s2 (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh) : ℝ) ≤
          (BOUND_rw : ℝ) := by exact_mod_cast hbd
      have hBd : (BOUND_rw : ℝ) = 5582 * (SS_rw : ℝ) := by unfold BOUND_rw; push_cast; ring
      have hSS_pos : (0 : ℝ) < (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
      refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
      nlinarith
  | H s1 s2 p q =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy hv1 hxl hxh hyl hyh hul huh hvl hvh
    unfold checkTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hp⟩, hq⟩, hp720⟩, hq720⟩, hbd⟩
      have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_rw : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_rw : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_rw : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_rw : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      have hH := evalH_box_sound s1 s2 p q (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh)
        hs1 hs2 hp hq hp720 hq720 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul huh' hvl hvh'
      have hbdR : (5 : ℝ) * (evalH_box s1 s2 p q (max xl ul) xh (max yl vl) yh ul (min uh xh) vl (min vh yh) : ℝ) ≤
          (BOUND_rw : ℝ) := by exact_mod_cast hbd
      have hBd : (BOUND_rw : ℝ) = 5582 * (SS_rw : ℝ) := by unfold BOUND_rw; push_cast; ring
      have hSS_pos : (0 : ℝ) < (SS_rw : ℝ) := by unfold SS_rw S_rw; norm_num
      refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
      nlinarith
  | N ax mid l r ihl ihr =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy hv1 hxl hxh hyl hyh hul huh hvl hvh
    unfold checkTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk
      have hS : (0 : ℝ) < (S_rw : ℝ) := by unfold S_rw; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_rw : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_rw : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_rw : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_rw : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      by_cases h0 : ax = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases le_total ((S_rw : ℝ) * x) (mid : ℝ) with hm | hm
        · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hm hyl' hyh hul huh' hvl hvh'
        · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hm hxh hyl' hyh hul huh' hvl hvh'
      · by_cases h1 : ax = 1
        · subst h1
          simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte, Bool.and_eq_true] at hchk
          rcases le_total ((S_rw : ℝ) * y) (mid : ℝ) with hm | hm
          · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hm hul huh' hvl hvh'
          · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hm hyh hul huh' hvl hvh'
        · by_cases h2 : ax = 2
          · subst h2
            simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            rcases le_total ((S_rw : ℝ) * u) (mid : ℝ) with hm | hm
            · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul hm hvl hvh'
            · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hyl' hyh hm huh' hvl hvh'
          · by_cases h3 : ax = 3
            · subst h3
              simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
                ↓reduceIte, Bool.and_eq_true] at hchk
              rcases le_total ((S_rw : ℝ) * v) (mid : ℝ) with hm | hm
              · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul huh' hvl hm
              · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul huh' hm hvh'
            · have hb0 : (ax == 0) = false := beq_false_of_ne h0
              have hb1 : (ax == 1) = false := beq_false_of_ne h1
              have hb2 : (ax == 2) = false := beq_false_of_ne h2
              have hb3 : (ax == 3) = false := beq_false_of_ne h3
              simp [hb0, hb1, hb2, hb3] at hchk

/-- **Section 2 exact three-site certificate (unconditional over all reals)**:
For every `0 ≤ u ≤ x ≤ 1` and `0 ≤ v ≤ y ≤ 1`,
`min(D_rw x y u v, min(B_rw x y u v, H_rw x y u v)) ≤ 5582 / 5`,
hence `Ψ ≤ 2791 / 100 < M_rw = 57839 / 2072`. -/
theorem sec2_three_site_exact_certificate (x y u v : ℝ)
    (hu0 : 0 ≤ u) (hux : u ≤ x) (hx1 : x ≤ 1)
    (hv0 : 0 ≤ v) (hvy : v ≤ y) (hy1 : y ≤ 1) :
    min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ 5582 / 5 ∧
    (5582 : ℝ) / 200 < M_rw := by
  have hS : (0 : ℝ) ≤ (S_rw : ℝ) := by unfold S_rw; norm_num
  have h1 := checkTree_sound certTree 0 S_rw 0 S_rw 0 S_rw 0 S_rw certTree_valid x y u v
    hux hvy (le_trans hvy hy1)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
  exact ⟨h1, by unfold M_rw K_rw p_rw b_rw c_rw; norm_num⟩

end IsotropicZeroErrorSchmidt.ReweightedSymmetryGap

import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import SpinFlipEnvelope
import SpinFlipRankClipping
import ShiftedSpinFlipThm1

/-!
Shifted Spin-Flip Spectral Certificates (Part 2/2):
Theorem 2 (Exact 487-node pure-integer dyadic certificate at `D = 512` proving
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 320001/10000`, unconditionally without branch-parity
assumptions) and Section 3 (Improved uniform rank-five lower bound
`m_* = -3405654263/169220387200` and strict mass lower bounds `> 0.1504`, `> 0.1793`,
`> 0.1909` at `F = 0.7476, 0.74765, 0.74767`).

Corresponds to `papers/isotropic-zero-error-schmidt/shifted-spin-flip-spectral-certificates/`
(`main a59245473afd5e28b5e3bc90b2575a657a02c6e4`).
Note: `PC-91399` / `#13865` rank-five endpoint remains open (not claimed here).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip

namespace IsotropicZeroErrorSchmidt.ShiftedSpinFlip

/-! ## Section 1: Pure-Integer Dyadic Certificate Tree (`D = 512`, kernel `rfl`) -/

def certD : ℤ := 512
def certD2 : ℤ := 262144
def certN : ℤ := 434515
def certM : ℤ := 388476
def certHN : ℤ := 3672157
def certHM : ℤ := 648000
def certTN : ℤ := 320001
def certTD : ℤ := 10000

/-- Dyadic certificate tree for Theorem 2 (`D = 512`, 487 nodes, 244 leaves). -/
inductive CertTree where
  | triv (q : ℤ)
  | shift (t : ℤ) (q : ℤ) (a b c : Fin 8)
  | split (ax : Fin 4) (mid : ℤ) (left right : CertTree)

def evalValZ (m u t : ℤ) : ℤ :=
  (certM + certN) * 1600 * m * m - 80 * certN * m * t * u

def pairMaxZ (l0 h0 l1 h1 u0 u1 t : ℤ) : ℤ :=
  let yA := min h1 (8 * certD - l0)
  let mA := max (evalValZ l0 u0 t + evalValZ l1 u1 t)
                (evalValZ l0 u0 t + evalValZ yA u1 t)
  let mB1 :=
    if l1 ≤ 8 * certD - h0 then
      let yB1 := min h1 (8 * certD - h0)
      max (evalValZ h0 u0 t + evalValZ l1 u1 t)
          (evalValZ h0 u0 t + evalValZ yB1 u1 t)
    else mA
  let mB2 :=
    if 8 * certD - h0 ≤ h1 then
      let yLo := max l1 (8 * certD - h0)
      let yHi := min h1 (8 * certD - l0)
      max (evalValZ (8 * certD - yLo) u0 t + evalValZ yLo u1 t)
          (evalValZ (8 * certD - yHi) u0 t + evalValZ yHi u1 t)
    else mA
  max mA (max mB1 mB2)

def signedSumZ (u0 u1 u2 u3 : ℤ) (v : Fin 8) : ℤ :=
  match v.1 with
  | 0 => |u0 + u1 + u2 + u3|
  | 1 => |u0 - u1 + u2 + u3|
  | 2 => |u0 + u1 - u2 + u3|
  | 3 => |u0 - u1 - u2 + u3|
  | 4 => |u0 + u1 + u2 - u3|
  | 5 => |u0 - u1 + u2 - u3|
  | 6 => |u0 + u1 - u2 - u3|
  | _ => |u0 - u1 - u2 - u3|

def gTermZ (t : ℤ) (u0 u1 u2 u3 : ℤ) (a b c v : Fin 8) : ℤ :=
  let te := t * signedSumZ u0 u1 u2 u3 v
  if v == a || v == b || v == c then te * te
  else
    let d := max 0 (te - 320 * certD)
    d * d

def gSumZ (t u0 u1 u2 u3 : ℤ) (a b c : Fin 8) : ℤ :=
  gTermZ t u0 u1 u2 u3 a b c 0 + gTermZ t u0 u1 u2 u3 a b c 1 +
  gTermZ t u0 u1 u2 u3 a b c 2 + gTermZ t u0 u1 u2 u3 a b c 3 +
  gTermZ t u0 u1 u2 u3 a b c 4 + gTermZ t u0 u1 u2 u3 a b c 5 +
  gTermZ t u0 u1 u2 u3 a b c 6 + gTermZ t u0 u1 u2 u3 a b c 7

def minCheckOneZ (u0 u1 u2 u3 : ℤ) (a b c v : Fin 8) : Bool :=
  if v == a || v == b || v == c then true
  else
    let ev := signedSumZ u0 u1 u2 u3 v
    decide (signedSumZ u0 u1 u2 u3 a ≤ ev) &&
    decide (signedSumZ u0 u1 u2 u3 b ≤ ev) &&
    decide (signedSumZ u0 u1 u2 u3 c ≤ ev)

def minCheckZ (u0 u1 u2 u3 : ℤ) (a b c : Fin 8) : Bool :=
  (a != b) && (a != c) && (b != c) &&
  minCheckOneZ u0 u1 u2 u3 a b c 0 && minCheckOneZ u0 u1 u2 u3 a b c 1 &&
  minCheckOneZ u0 u1 u2 u3 a b c 2 && minCheckOneZ u0 u1 u2 u3 a b c 3 &&
  minCheckOneZ u0 u1 u2 u3 a b c 4 && minCheckOneZ u0 u1 u2 u3 a b c 5 &&
  minCheckOneZ u0 u1 u2 u3 a b c 6 && minCheckOneZ u0 u1 u2 u3 a b c 7

def qCheckZ (q l0 l1 l2 l3 : ℤ) : Bool :=
  decide (0 ≤ q) && ((q == 0) || decide (q ≤ l0 + l1 + l2 + l3 - 9 * certD))

def checkTree (tree : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ) : Bool :=
  let l3' := l3
  let l2' := max l2 l3
  let l1' := max l1 l2'
  let l0' := max l0 l1'
  let h0' := min h0 (8 * certD - l1')
  let h1' := min h1 (min h0' (8 * certD - l0'))
  let h2' := min h2 (min h1' (9 * certD - l0' - l1'))
  let h3' := min h3 h2'
  match tree with
  | .triv q =>
    qCheckZ q l0' l1' l2' l3' &&
    let sh2 := h0' * h0' + h1' * h1' + h2' * h2' + h3' * h3'
    decide (certTD * (certHM * min (36 * certD2) sh2 - certHN * q * q) ≤
      certTN * certHM * certD2)
  | .shift t q a b c =>
    decide (0 < t) &&
    qCheckZ q l0' l1' l2' l3' &&
    let u0 := l0' + h0'
    let u1 := l1' + h1'
    let u2 := l2' + h2'
    let u3 := l3' + h3'
    minCheckZ u0 u1 u2 u3 a b c &&
    let pm := pairMaxZ l0' h0' l1' h1' u0 u1 t
    let v2 := max (evalValZ l2' u2 t) (evalValZ h2' u2 t)
    let v3 := max (evalValZ l3' u3 t) (evalValZ h3' u3 t)
    let cub := pm + v2 + v3
    let ysq := (t * u0) * (t * u0) + (t * u1) * (t * u1) +
               (t * u2) * (t * u2) + (t * u3) * (t * u3)
    let G := gSumZ t u0 u1 u2 u3 a b c
    decide (certTD * (certHM * (8 * cub + 8 * certN * ysq - certN * G) -
        12800 * certM * certHN * q * q) ≤
      certTN * 12800 * certM * certHM * certD2)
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
private abbrev S := CertTree.shift
private abbrev P := CertTree.split

def certTree : CertTree :=
  P 0 1280 (T 0) (P 1 1280 (P 0 1920 (S 32 0 7 3 5) (P 1 640 (T 0) (P 2 640 (S 25 0 7 3 5)
  (P 3 640 (S 32 0 7 3 5) (S 35 0 7 3 5))))) (P 2 1024 (P 0 1920 (P 2 512 (T 0) (S 30 0 3 5 1))
  (P 2 512 (P 1 1728 (P 0 2240 (P 2 256 (T 0) (S 24 0 7 3 5)) (P 2 256 (S 32 0 7 3 5) (P 3 256
  (S 35 0 7 3 5) (P 1 1504 (S 35 0 7 3 5) (P 0 2400 (P 2 384 (S 35 0 7 3 5) (P 3 384 (S 35 0 7 3 5)
  (S 35 0 7 3 5))) (P 2 384 (S 35 0 7 3 5) (P 3 384 (S 35 0 7 3 5) (S 35 64 7 3 5)))))))) (P 2 256
  (P 0 2144 (P 1 1936 (P 2 128 (T 0) (P 3 128 (S 23 0 7 3 5) (S 30 0 7 3 5))) (P 2 128 (P 0 2040
  (T 0) (P 2 64 (P 1 1996 (P 0 2092 (T 0) (P 2 32 (S 32 0 7 3 5) (P 3 32 (S 35 0 7 3 5) (P 1 1966
  (S 35 0 7 3 5) (P 0 2111 (P 2 48 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 2 48 (S 35 0 7 3 5)
  (S 35 0 7 3 5))))))) (P 2 32 (P 0 2070 (P 1 2026 (P 2 16 (S 35 0 7 3 5) (P 3 16 (S 35 0 7 3 5)
  (P 0 2055 (T 0) (P 1 2011 (T 0) (P 2 24 (S 35 0 7 3 5) (P 3 24 (S 35 0 7 3 5) (S 35 0 7 3 5)))))))
  (P 2 16 (P 0 2055 (P 1 2040 (T 0) (P 2 8 (P 0 2047 (T 0) (P 1 2044 (P 0 2051 (T 0) (P 2 4
  (S 32 0 7 3 5) (P 3 4 (S 35 0 7 3 5) (P 0 2053 (S 35 0 7 3 5) (S 35 0 7 3 5))))) (P 2 4 (P 0 2049
  (P 1 2046 (T 0) (S 32 0 3 5 7)) (P 2 2 (S 28 0 7 3 5) (S 35 0 7 3 5))) (P 3 4 (S 35 0 3 7 5)
  (S 35 0 3 5 7))))) (P 3 8 (P 0 2047 (T 0) (P 1 2044 (P 0 2051 (T 0) (S 35 0 3 7 5))
  (S 35 0 3 5 7))) (P 0 2047 (T 0) (S 35 0 3 5 7))))) (P 2 8 (P 0 2062 (S 32 0 7 3 5) (S 32 0 7 3 5))
  (P 3 8 (P 0 2062 (P 1 2033 (T 0) (P 1 2037 (S 35 0 7 3 5) (P 2 12 (S 35 0 7 3 5) (S 35 0 7 3 5))))
  (S 35 0 7 3 5)) (P 0 2062 (P 1 2033 (T 0) (P 1 2037 (P 2 12 (S 35 0 7 3 5) (P 3 12 (S 35 0 7 3 5)
  (S 35 0 7 3 5))) (P 2 12 (P 0 2057 (S 35 0 7 3 5) (S 35 0 7 3 5)) (S 35 0 7 3 5)))) (P 0 2066
  (S 35 0 7 3 5) (S 35 0 7 3 5)))))) (P 3 16 (P 0 2055 (P 1 2040 (T 0) (S 35 0 3 5 1)) (P 2 24 (P 3 8
  (P 0 2062 (S 32 0 7 3 5) (S 35 0 7 3 5)) (P 0 2062 (P 1 2033 (T 0) (S 35 0 7 3 5)) (P 0 2066
  (S 35 0 7 3 5) (S 35 0 7 3 5)))) (P 3 8 (S 35 0 7 3 5) (P 0 2062 (S 32 0 3 7 5) (S 35 0 7 3 5)))))
  (P 0 2055 (S 35 0 3 5 7) (P 2 24 (P 0 2062 (S 35 0 7 3 5) (P 0 2066 (S 35 0 7 3 5) (P 2 20
  (S 35 0 7 3 5) (S 35 0 7 3 5)))) (P 3 24 (P 0 2062 (S 32 0 3 7 5) (S 35 0 7 3 5))
  (S 35 0 7 3 5))))))) (P 2 16 (S 35 0 7 3 5) (P 3 16 (P 0 2085 (S 32 0 7 3 5) (S 32 0 7 3 5))
  (P 0 2085 (P 1 2011 (S 35 0 7 3 5) (P 2 24 (P 0 2077 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 3 24
  (P 0 2077 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 0 2077 (S 35 0 7 3 5) (S 35 0 7 3 5)))))
  (S 35 0 7 3 5))))) (P 3 32 (P 0 2070 (P 1 2026 (P 2 48 (P 3 16 (S 30 0 7 3 5) (S 35 0 7 3 5))
  (S 32 0 3 7 5)) (P 2 48 (P 3 16 (S 35 0 3 7 5) (S 35 0 3 5 7)) (S 32 0 3 5 7))) (P 2 48 (P 3 16
  (P 0 2085 (S 32 0 7 3 5) (S 32 0 7 3 5)) (P 0 2085 (P 1 2011 (S 35 0 7 3 5) (P 2 40 (P 3 24
  (S 35 0 7 3 5) (P 0 2077 (S 35 0 7 3 5) (S 35 0 7 3 5))) (S 35 0 7 3 5))) (S 35 0 7 3 5))) (P 3 16
  (S 35 0 7 3 5) (P 0 2085 (S 32 0 7 3 5) (S 35 0 7 3 5))))) (P 0 2070 (P 1 2026 (S 35 0 3 5 7)
  (S 35 0 3 5 7)) (P 2 48 (P 0 2085 (P 1 2011 (S 35 0 7 3 5) (P 2 40 (P 0 2077 (S 35 0 7 3 5)
  (S 35 0 7 3 5)) (S 35 0 7 3 5))) (P 2 40 (S 35 0 7 3 5) (P 3 40 (S 35 0 7 3 5) (S 35 0 7 3 5))))
  (P 3 48 (P 0 2085 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 0 2085 (S 35 0 7 3 5) (S 35 0 7 3 5))))))))
  (P 3 64 (P 1 1996 (P 0 2092 (T 0) (P 2 96 (P 3 32 (S 35 0 7 3 5) (P 1 1966 (S 35 0 7 3 5) (P 0 2111
  (S 35 0 7 3 5) (S 35 0 7 3 5)))) (S 35 0 7 3 5))) (P 2 96 (P 3 32 (P 0 2070 (S 32 0 3 7 5)
  (S 35 0 3 7 5)) (P 0 2070 (S 32 0 3 5 7) (S 35 0 3 7 5))) (S 35 0 3 7 5))) (P 1 1996 (P 0 2092
  (S 21 0 7 3 5) (P 2 96 (P 1 1966 (P 0 2118 (T 0) (S 35 0 7 3 5)) (P 0 2111 (S 35 0 7 3 5) (P 2 80
  (S 35 0 7 3 5) (S 35 0 7 3 5)))) (P 3 96 (P 1 1966 (S 35 0 7 3 5) (S 35 0 7 3 5))
  (S 35 0 7 3 5)))) (S 35 0 3 5 7))))) (P 3 128 (P 0 2040 (S 21 0 3 5 1) (P 2 192 (P 3 64
  (S 35 0 3 7 5) (P 1 1996 (S 35 0 3 7 5) (S 32 0 3 5 7))) (S 32 0 3 7 5))) (S 35 0 3 5 1)))) (P 2 128
  (P 0 2256 (P 1 1840 (S 32 0 7 3 5) (P 2 64 (S 35 0 7 3 5) (P 3 64 (P 0 2200 (S 32 0 7 3 5)
  (S 32 0 7 3 5)) (P 0 2200 (P 1 1896 (S 35 0 7 3 5) (P 2 96 (P 0 2172 (S 35 0 7 3 5) (S 32 0 7 3 5))
  (P 3 96 (P 0 2172 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 0 2172 (S 35 0 7 3 5) (S 35 0 7 3 5)))))
  (S 35 0 7 3 5))))) (S 32 0 7 3 5)) (P 3 128 (P 0 2256 (P 1 1840 (S 35 0 7 3 5) (P 2 192 (P 3 64
  (S 35 0 7 3 5) (P 0 2200 (P 1 1896 (S 35 0 7 3 5) (P 2 160 (P 3 96 (S 35 0 7 3 5) (P 0 2172
  (S 35 0 7 3 5) (S 35 0 7 3 5))) (S 35 0 7 3 5))) (S 35 0 7 3 5))) (P 3 64 (S 35 0 7 3 5) (P 0 2200
  (S 32 0 7 3 5) (S 35 0 7 3 5))))) (S 35 0 7 3 5)) (P 0 2256 (P 1 1840 (P 2 192 (S 35 0 7 3 5)
  (P 3 192 (S 35 0 7 3 5) (S 35 0 7 3 5))) (P 2 192 (P 0 2200 (P 1 1896 (S 35 0 7 3 5) (P 2 160
  (P 0 2172 (S 35 0 7 3 5) (S 35 0 7 3 5)) (S 35 0 7 3 5))) (P 2 160 (S 35 0 7 3 5) (P 3 160
  (S 35 0 7 3 5) (S 35 0 7 3 5)))) (P 3 192 (P 0 2200 (S 35 0 7 3 5) (S 35 0 7 3 5)) (P 0 2200
  (S 35 0 7 3 5) (S 35 0 7 3 5))))) (P 2 192 (S 35 0 7 3 5) (P 3 192 (P 0 2312 (S 35 0 7 3 5)
  (S 35 0 7 3 5)) (P 0 2312 (S 35 0 7 3 5) (S 35 0 7 3 5)))))))) (P 3 256 (P 0 2144 (P 1 1936
  (S 32 0 3 7 5) (S 35 0 3 5 1)) (P 2 384 (P 3 128 (P 0 2256 (S 32 0 7 3 5) (S 35 0 7 3 5)) (P 0 2256
  (P 1 1840 (S 35 0 7 3 5) (S 35 0 3 7 5)) (P 2 320 (P 3 192 (S 35 0 7 3 5) (P 0 2312 (S 35 0 7 3 5)
  (S 35 0 7 3 5))) (S 35 0 7 3 5)))) (P 3 128 (S 35 0 3 7 5) (S 35 0 3 7 5)))) (P 0 2144
  (S 35 0 3 5 7) (P 2 384 (P 0 2256 (S 35 0 7 3 5) (P 2 320 (P 0 2312 (S 35 0 7 3 5) (S 35 0 7 3 5))
  (P 3 320 (S 35 0 7 3 5) (S 35 16 7 3 5)))) (P 3 384 (P 0 2256 (S 32 0 3 7 5) (S 35 16 7 3 5))
  (S 35 32 3 5 7))))))) (P 3 512 (P 1 1728 (P 0 2240 (S 30 0 3 7 5) (P 2 768 (P 3 256 (S 32 0 7 3 5)
  (P 1 1504 (S 35 0 7 3 5) (P 0 2400 (S 35 0 7 3 5) (S 35 64 7 3 5)))) (S 32 0 3 7 5))) (P 3 256
  (S 35 0 3 7 5) (S 35 0 3 5 7))) (P 1 1728 (P 0 2240 (S 32 0 3 5 7) (P 2 768 (S 35 0 7 3 5)
  (S 32 192 3 7 5))) (S 35 64 3 5 7))))) (P 3 1024 (P 0 1920 (S 35 0 3 5 6) (P 3 512 (S 32 0 3 7 5)
  (S 35 128 3 5 7))) (P 0 1920 (P 2 1472 (P 0 1600 (S 28 0 3 5 6) (S 35 320 3 5 6)) (T 832))
  (T 640)))))

set_option maxHeartbeats 1200000 in
/-- Kernel-verified validity of the 487-node dyadic certificate tree at `D = 512` (zero `native_decide`). -/
theorem certTree_valid : checkTree certTree 0 0 0 0 2560 2560 2560 2560 = true := by
  rfl

/-! ## Section 2: Convex Quadratic Vertex Bounds and Certificate Soundness -/

noncomputable section

/-- A 1D convex quadratic `a * x^2 + b * x` (`a ≥ 0`) on `[L, H]` attains its maximum at the endpoints. -/
theorem convex_quad_interval_bound (a b L H x : ℝ) (ha : 0 ≤ a) (hL : L ≤ x) (hH : x ≤ H) :
    a * x ^ 2 + b * x ≤ max (a * L ^ 2 + b * L) (a * H ^ 2 + b * H) := by
  by_cases hEq : L = H
  · subst hEq
    have hx : x = L := le_antisymm hH hL
    subst hx; exact le_max_left _ _
  · have hpos : 0 < H - L := lt_of_le_of_ne (by linarith) (fun h => hEq (by linarith))
    have hdiff : (H - L) * (a * x ^ 2 + b * x) ≤
        (H - x) * (a * L ^ 2 + b * L) + (x - L) * (a * H ^ 2 + b * H) := by
      have hid : (H - x) * (a * L ^ 2 + b * L) + (x - L) * (a * H ^ 2 + b * H) -
          (H - L) * (a * x ^ 2 + b * x) = a * (H - L) * (H - x) * (x - L) := by ring
      have hnn : 0 ≤ a * (H - L) * (H - x) * (x - L) := by
        have h1 : 0 ≤ H - x := by linarith
        have h2 : 0 ≤ x - L := by linarith
        positivity
      linarith
    have hM : (H - x) * (a * L ^ 2 + b * L) + (x - L) * (a * H ^ 2 + b * H) ≤
        (H - L) * max (a * L ^ 2 + b * L) (a * H ^ 2 + b * H) := by
      have h1 : 0 ≤ H - x := by linarith
      have h2 : 0 ≤ x - L := by linarith
      have hm1 := le_max_left (a * L ^ 2 + b * L) (a * H ^ 2 + b * H)
      have hm2 := le_max_right (a * L ^ 2 + b * L) (a * H ^ 2 + b * H)
      nlinarith
    nlinarith

/-- Separable convex quadratic `(a x₀² + b₀ x₀) + (a x₁² + b₁ x₁)` (`a ≥ 0`) on the clipped box
`([l0, h0] × [l1, h1]) ∩ {x₀ + x₁ ≤ S}` is bounded by `pairMaxZ` over the 1D-convexity endpoints. -/
theorem convex_quad_pair_vertex_bound (a b0 b1 S l0 h0 l1 h1 x0 x1 : ℝ)
    (ha : 0 ≤ a) (hl0 : l0 ≤ x0) (hh0 : x0 ≤ h0) (hl1 : l1 ≤ x1) (hh1 : x1 ≤ h1)
    (hsum : x0 + x1 ≤ S) :
    let f0 : ℝ → ℝ := fun z => a * z ^ 2 + b0 * z
    let f1 : ℝ → ℝ := fun z => a * z ^ 2 + b1 * z
    let yA := min h1 (S - l0)
    let mA := max (f0 l0 + f1 l1) (f0 l0 + f1 yA)
    let mB1 := if l1 ≤ S - h0 then max (f0 h0 + f1 l1) (f0 h0 + f1 (min h1 (S - h0))) else mA
    let mB2 := if S - h0 ≤ h1 then
      let yLo := max l1 (S - h0)
      let yHi := min h1 (S - l0)
      max (f0 (S - yLo) + f1 yLo) (f0 (S - yHi) + f1 yHi)
    else mA
    f0 x0 + f1 x1 ≤ max mA (max mB1 mB2) := by
  dsimp only
  set f0 : ℝ → ℝ := fun z => a * z ^ 2 + b0 * z
  set f1 : ℝ → ℝ := fun z => a * z ^ 2 + b1 * z
  set yA := min h1 (S - l0)
  set mA := max (f0 l0 + f1 l1) (f0 l0 + f1 yA)
  set mB1 := if l1 ≤ S - h0 then max (f0 h0 + f1 l1) (f0 h0 + f1 (min h1 (S - h0))) else mA
  set mB2 := if S - h0 ≤ h1 then
    let yLo := max l1 (S - h0)
    let yHi := min h1 (S - l0)
    max (f0 (S - yLo) + f1 yLo) (f0 (S - yHi) + f1 yHi)
  else mA
  have hx0_ub : x0 ≤ min h0 (S - x1) := le_min hh0 (by linarith)
  have hf0 := convex_quad_interval_bound a b0 l0 (min h0 (S - x1)) x0 ha hl0 hx0_ub
  rcases le_max_iff.mp hf0 with hA | hB
  · have hx1_ub : x1 ≤ yA := le_min hh1 (by linarith)
    have hf1 := convex_quad_interval_bound a b1 l1 yA x1 ha hl1 hx1_ub
    have hleA : f0 x0 + f1 x1 ≤ mA := by
      rcases le_max_iff.mp hf1 with h1 | h2
      · exact le_trans (add_le_add hA h1) (le_max_left _ _)
      · exact le_trans (add_le_add hA h2) (le_max_right _ _)
    exact le_trans hleA (le_max_left _ _)
  · by_cases hcase : h0 ≤ S - x1
    · rw [min_eq_left hcase] at hB
      have hl1_le : l1 ≤ S - h0 := by linarith
      have hx1_ub : x1 ≤ min h1 (S - h0) := le_min hh1 (by linarith)
      have hf1 := convex_quad_interval_bound a b1 l1 (min h1 (S - h0)) x1 ha hl1 hx1_ub
      have hleB1 : f0 x0 + f1 x1 ≤ mB1 := by
        simp only [mB1, hl1_le, ↓reduceIte]
        rcases le_max_iff.mp hf1 with h1 | h2
        · exact le_trans (add_le_add hB h1) (le_max_left _ _)
        · exact le_trans (add_le_add hB h2) (le_max_right _ _)
      exact le_trans hleB1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hlt : S - x1 ≤ h0 := le_of_not_ge hcase
      rw [min_eq_right hlt] at hB
      have hcond : S - h0 ≤ h1 := by linarith
      set yLo := max l1 (S - h0)
      set yHi := min h1 (S - l0)
      have hyLo : yLo ≤ x1 := max_le hl1 (by linarith)
      have hyHi : x1 ≤ yHi := le_min hh1 (by linarith)
      have hg_eq : ∀ z : ℝ, f0 (S - z) + f1 z =
          (2 * a * z ^ 2 + (b1 - b0 - 2 * a * S) * z) + (a * S ^ 2 + b0 * S) := by
        intro z; simp only [f0, f1]; ring
      have hg := convex_quad_interval_bound (2 * a) (b1 - b0 - 2 * a * S) yLo yHi x1
        (by linarith) hyLo hyHi
      have hleB2 : f0 x0 + f1 x1 ≤ mB2 := by
        simp only [mB2, hcond, ↓reduceIte]
        rcases le_max_iff.mp hg with h1 | h2
        · have h1' : f0 (S - x1) + f1 x1 ≤ f0 (S - yLo) + f1 yLo := by
            rw [hg_eq x1, hg_eq yLo]; linarith
          exact le_trans (by linarith) (le_max_left _ _)
        · have h2' : f0 (S - x1) + f1 x1 ≤ f0 (S - yHi) + f1 yHi := by
            rw [hg_eq x1, hg_eq yHi]; linarith
          exact le_trans (by linarith) (le_max_right _ _)
      exact le_trans hleB2 (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma qCheckZ_sound (q_int l0 l1 l2 l3 : ℤ)
    (m0 m1 m2 m3 q : ℝ)
    (hq_nn : 0 ≤ q)
    (hl0 : (l0 : ℝ) ≤ 512 * m0) (hl1 : (l1 : ℝ) ≤ 512 * m1)
    (hl2 : (l2 : ℝ) ≤ 512 * m2) (hl3 : (l3 : ℝ) ≤ 512 * m3)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hchk : qCheckZ q_int l0 l1 l2 l3 = true) :
    0 ≤ (q_int : ℝ) ∧ (q_int : ℝ) ≤ 512 * q := by
  unfold qCheckZ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hq_int_nn, rfl | hle⟩
  · simp only [Int.cast_zero]; exact ⟨le_rfl, by linarith⟩
  · have hqR_nn : 0 ≤ (q_int : ℝ) := by exact_mod_cast hq_int_nn
    have hleR : (q_int : ℝ) ≤ (l0 : ℝ) + (l1 : ℝ) + (l2 : ℝ) + (l3 : ℝ) - 9 * 512 := by
      have h' : (q_int : ℝ) ≤ ((l0 + l1 + l2 + l3 - 9 * certD : ℤ) : ℝ) := by exact_mod_cast hle
      simp only [certD] at h'; push_cast at h'; linarith
    exact ⟨hqR_nn, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- **Soundness of `checkTree`**: If `checkTree tree l0 l1 l2 l3 h0 h1 h2 h3 = true`, then
every `(m0, m1, m2, m3, q, A3)` in the scaled box `[l_i/512, h_i/512]` satisfying the rank-five
prefix/parity constraints, `A₁ ≤ 36`, and the shifted spectral bound Eq. (2) obeys
`m0² + m1² + m2² + m3² - β A₃ - γ q² ≤ 320001 / 10000`. -/
theorem checkTree_sound (tree : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hm0 : m1 ≤ m0) (hm1 : m2 ≤ m1) (hm2 : m3 ≤ m2) (hm3 : 0 ≤ m3)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hc2 : m0 + m1 ≤ 8) (hc3 : m0 + m1 + m2 ≤ 9)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hA1_36 : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 36)
    (hshift : ∀ (y : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) →
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 ≤
        (1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
        2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
        betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c))
    (hl0 : (l0 : ℝ) ≤ 512 * m0) (hl1 : (l1 : ℝ) ≤ 512 * m1)
    (hl2 : (l2 : ℝ) ≤ 512 * m2) (hl3 : (l3 : ℝ) ≤ 512 * m3)
    (hh0 : 512 * m0 ≤ (h0 : ℝ)) (hh1 : 512 * m1 ≤ (h1 : ℝ))
    (hh2 : 512 * m2 ≤ (h2 : ℝ)) (hh3 : 512 * m3 ≤ (h3 : ℝ))
    (hchk : checkTree tree l0 l1 l2 l3 h0 h1 h2 h3 = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 320001 / 10000 := by
  induction tree generalizing l0 l1 l2 l3 h0 h1 h2 h3 with
  | triv q_int =>
    unfold checkTree at hchk
    dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * certD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * certD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * certD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 512 * m2 := by
      simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 512 * m1 := by
      simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 512 * m0 := by
      simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 512 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 512 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 512 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 512 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hqchk, hineq⟩
    have ⟨hqR_nn, hqR_le⟩ := qCheckZ_sound q_int l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hqchk
    have hineqR : (10000 : ℝ) * (648000 * min (36 * 262144)
        ((h0' : ℝ) ^ 2 + (h1' : ℝ) ^ 2 + (h2' : ℝ) ^ 2 + (h3' : ℝ) ^ 2) -
        3672157 * (q_int : ℝ) ^ 2) ≤ 320001 * 648000 * 262144 := by
      have h' : ((certTD * (certHM * min (36 * certD2)
            (h0' * h0' + h1' * h1' + h2' * h2' + h3' * h3') - certHN * q_int * q_int) : ℤ) : ℝ) ≤
          ((certTN * certHM * certD2 : ℤ) : ℝ) := by exact_mod_cast hineq
      simp only [certTD, certHM, certD2, certHN, certTN] at h'
      push_cast at h'
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [mul_assoc, hsq] at h'
      norm_num at h' ⊢
      linarith
    have hsum_le : (512 * m0) ^ 2 + (512 * m1) ^ 2 + (512 * m2) ^ 2 + (512 * m3) ^ 2 ≤
        min (36 * 262144) ((h0' : ℝ) ^ 2 + (h1' : ℝ) ^ 2 + (h2' : ℝ) ^ 2 + (h3' : ℝ) ^ 2) := by
      refine le_min (by nlinarith) ?_
      have h0nn : 0 ≤ 512 * m0 := by linarith
      have h1nn : 0 ≤ 512 * m1 := by linarith
      have h2nn : 0 ≤ 512 * m2 := by linarith
      have h3nn : 0 ≤ 512 * m3 := by linarith
      nlinarith
    have hqsq : (q_int : ℝ) ^ 2 ≤ (512 * q) ^ 2 := by nlinarith
    have hbeta_nn : 0 ≤ betaVal * A3 := by
      unfold betaVal; positivity
    have hgam : gammaVal = 3672157 / 648000 := rfl
    rw [hgam]
    nlinarith
  | shift t q_int a b c =>
    unfold checkTree at hchk
    dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * certD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * certD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * certD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 512 * m2 := by
      simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 512 * m1 := by
      simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 512 * m0 := by
      simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 512 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 512 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 512 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 512 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨ht_pos, hqchk, hminchk, hineq⟩
    have htR_pos : (0 : ℝ) < (t : ℝ) := Int.cast_pos.mpr ht_pos
    have ⟨hqR_nn, hqR_le⟩ := qCheckZ_sound q_int l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hqchk
    set u0 : ℤ := l0' + h0'
    set u1 : ℤ := l1' + h1'
    set u2 : ℤ := l2' + h2'
    set u3 : ℤ := l3' + h3'
    let y : Fin 4 → ℝ := fun k =>
      match k.1 with
      | 0 => (t : ℝ) * (u0 : ℝ) / (40 * 512)
      | 1 => (t : ℝ) * (u1 : ℝ) / (40 * 512)
      | 2 => (t : ℝ) * (u2 : ℝ) / (40 * 512)
      | _ => (t : ℝ) * (u3 : ℝ) / (40 * 512)
    have hss : ∀ v : Fin 8,
        signedSum4 y v = ((t * signedSumZ u0 u1 u2 u3 v : ℤ) : ℝ) / (40 * 512) := by
      intro v
      have hdiv : ∀ (a b : ℝ), a = (t : ℝ) * b / (40 * 512) →
          |a| = (t : ℝ) * |b| / (40 * 512) := by
        intro a b hab
        rw [hab, abs_div, abs_mul, abs_of_pos htR_pos, abs_of_pos (by norm_num : (0 : ℝ) < 40 * 512)]
      fin_cases v <;>
        simp only [signedSum4, signedSumZ, y, Fin.val_zero, Fin.val_one, Fin.val_two,
          Int.cast_mul, Int.cast_abs, Int.cast_add, Int.cast_sub] <;>
        exact hdiv _ _ (by norm_num; ring)
    unfold minCheckZ at hminchk
    simp only [Bool.and_eq_true, bne_iff_ne] at hminchk
    rcases hminchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hm0c⟩, hm1c⟩, hm2c⟩, hm3c⟩, hm4c⟩, hm5c⟩, hm6c⟩, hm7c⟩
    have hmin_all : ∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v := by
      intro v hva hvb hvc
      have hchk_v : minCheckOneZ u0 u1 u2 u3 a b c v = true := by
        fin_cases v
        · exact hm0c
        · exact hm1c
        · exact hm2c
        · exact hm3c
        · exact hm4c
        · exact hm5c
        · exact hm6c
        · exact hm7c
      unfold minCheckOneZ at hchk_v
      have hcond : (v == a || v == b || v == c) = false := by
        simp [hva, hvb, hvc]
      rw [hcond] at hchk_v
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk_v
      rcases hchk_v with ⟨⟨h1, h2⟩, h3⟩
      rw [hss a, hss b, hss c, hss v]
      have h1R : (signedSumZ u0 u1 u2 u3 a : ℝ) ≤ (signedSumZ u0 u1 u2 u3 v : ℝ) := by exact_mod_cast h1
      have h2R : (signedSumZ u0 u1 u2 u3 b : ℝ) ≤ (signedSumZ u0 u1 u2 u3 v : ℝ) := by exact_mod_cast h2
      have h3R : (signedSumZ u0 u1 u2 u3 c : ℝ) ≤ (signedSumZ u0 u1 u2 u3 v : ℝ) := by exact_mod_cast h3
      push_cast
      refine ⟨?_, ?_, ?_⟩ <;>
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by assumption) (le_of_lt htR_pos)) (by norm_num)
    have hG_eq : 12800 * (512 : ℝ) ^ 2 * G4_triple y a b c =
        (gSumZ t u0 u1 u2 u3 a b c : ℝ) := by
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
      rw [hcomb, ← mul_assoc, show (12800 * (512 : ℝ) ^ 2) * (1 / 8 : ℝ) = (40 * 512 : ℝ) ^ 2 by norm_num,
        Finset.mul_sum]
      have hpt : ∀ v : Fin 8,
          (40 * 512 : ℝ) ^ 2 * (if v ∈ S then signedSum4 y v ^ 2 else (max 0 (signedSum4 y v - 8)) ^ 2) =
          (gTermZ t u0 u1 u2 u3 a b c v : ℝ) := by
        intro v
        unfold gTermZ
        have hmem : v ∈ S ↔ (v == a || v == b || v == c) = true := by
          simp [S, or_assoc]
        by_cases hv : v ∈ S
        · have hv' : (v == a || v == b || v == c) = true := hmem.mp hv
          simp only [hv, hv', ↓reduceIte]; rw [hss v]
          push_cast; field_simp
        · have hv' : (v == a || v == b || v == c) = false := Bool.eq_false_iff.mpr (mt hmem.mpr hv)
          simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]; rw [hss v]
          have hscale : (40 * 512 : ℝ) * max 0 (((t * signedSumZ u0 u1 u2 u3 v : ℤ) : ℝ) / (40 * 512) - 8) =
              max 0 (((t * signedSumZ u0 u1 u2 u3 v : ℤ) : ℝ) - 320 * 512) := by
            rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 40 * 512)]
            congr 1 <;> ring
          have hsq' : (40 * 512 : ℝ) ^ 2 *
              (max 0 (((t * signedSumZ u0 u1 u2 u3 v : ℤ) : ℝ) / (40 * 512) - 8)) ^ 2 =
              (max 0 (((t * signedSumZ u0 u1 u2 u3 v : ℤ) : ℝ) - 320 * 512)) ^ 2 := by
            rw [← mul_pow, hscale]
          rw [hsq']
          simp only [certD, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_ofNat]
          ring
      simp_rw [hpt, Fin.sum_univ_eight]
      unfold gSumZ
      simp only [Int.cast_add]
    have hsh := hshift y a b c hab hac hbc hmin_all
    have hpair_le :
        (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m0) ^ 2 - 80 * (certN : ℝ) * (512 * m0) * (t : ℝ) * (u0 : ℝ)) +
        (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m1) ^ 2 - 80 * (certN : ℝ) * (512 * m1) * (t : ℝ) * (u1 : ℝ)) ≤
        (pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) := by
      have hcv := convex_quad_pair_vertex_bound
        (((certM + certN : ℤ) : ℝ) * 1600)
        (-(80 * (certN : ℝ) * (t : ℝ) * (u0 : ℝ)))
        (-(80 * (certN : ℝ) * (t : ℝ) * (u1 : ℝ)))
        (8 * (certD : ℝ))
        (l0' : ℝ) (h0' : ℝ) (l1' : ℝ) (h1' : ℝ) (512 * m0) (512 * m1)
        (by unfold certM certN; norm_num) hl0' hh0' hl1' hh1' (by unfold certD; norm_num; linarith)
      have heval_cast : ∀ (m u : ℤ),
          (((certM + certN : ℤ) : ℝ) * 1600) * (m : ℝ) ^ 2 +
          (-(80 * (certN : ℝ) * (t : ℝ) * (u : ℝ))) * (m : ℝ) =
          (evalValZ m u t : ℝ) := by
        intro m u; unfold evalValZ; push_cast; ring
      have hpair_eq :
          (pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) =
          max
            (max ((evalValZ l0' u0 t : ℝ) + (evalValZ l1' u1 t : ℝ))
                 ((evalValZ l0' u0 t : ℝ) + (evalValZ (min h1' (8 * certD - l0')) u1 t : ℝ)))
            (max
              (if (l1' : ℝ) ≤ 8 * (certD : ℝ) - (h0' : ℝ) then
                max ((evalValZ h0' u0 t : ℝ) + (evalValZ l1' u1 t : ℝ))
                    ((evalValZ h0' u0 t : ℝ) + (evalValZ (min h1' (8 * certD - h0')) u1 t : ℝ))
               else
                max ((evalValZ l0' u0 t : ℝ) + (evalValZ l1' u1 t : ℝ))
                    ((evalValZ l0' u0 t : ℝ) + (evalValZ (min h1' (8 * certD - l0')) u1 t : ℝ)))
              (if 8 * (certD : ℝ) - (h0' : ℝ) ≤ (h1' : ℝ) then
                max ((evalValZ (8 * certD - max l1' (8 * certD - h0')) u0 t : ℝ) +
                     (evalValZ (max l1' (8 * certD - h0')) u1 t : ℝ))
                    ((evalValZ (8 * certD - min h1' (8 * certD - l0')) u0 t : ℝ) +
                     (evalValZ (min h1' (8 * certD - l0')) u1 t : ℝ))
               else
                max ((evalValZ l0' u0 t : ℝ) + (evalValZ l1' u1 t : ℝ))
                    ((evalValZ l0' u0 t : ℝ) + (evalValZ (min h1' (8 * certD - l0')) u1 t : ℝ)))) := by
        unfold pairMaxZ
        have hc1 : l1' ≤ 8 * certD - h0' ↔ (l1' : ℝ) ≤ 8 * (certD : ℝ) - (h0' : ℝ) := by
          exact_mod_cast Iff.rfl
        have hc2 : 8 * certD - h0' ≤ h1' ↔ 8 * (certD : ℝ) - (h0' : ℝ) ≤ (h1' : ℝ) := by
          exact_mod_cast Iff.rfl
        dsimp only
        simp only [Int.cast_max, Int.cast_add]
        congr 1; congr 1
        · by_cases h1 : l1' ≤ 8 * certD - h0'
          · have h1' := hc1.mp h1
            simp only [h1, h1', ↓reduceIte, Int.cast_max, Int.cast_add]
          · have h1' := mt hc1.mpr h1
            simp only [h1, h1', ↓reduceIte, Int.cast_max, Int.cast_add]
        · by_cases h2 : 8 * certD - h0' ≤ h1'
          · have h2' := hc2.mp h2
            simp only [h2, h2', ↓reduceIte, Int.cast_max, Int.cast_add]
          · have h2' := mt hc2.mpr h2
            simp only [h2, h2', ↓reduceIte, Int.cast_max, Int.cast_add]
      have hcast_min : ∀ (x y : ℤ), ((min x y : ℤ) : ℝ) = min (x : ℝ) (y : ℝ) := fun _ _ => Int.cast_min
      have hcast_max : ∀ (x y : ℤ), ((max x y : ℤ) : ℝ) = max (x : ℝ) (y : ℝ) := fun _ _ => Int.cast_max
      rw [hpair_eq]
      calc _ = ((((certM + certN : ℤ) : ℝ) * 1600) * (512 * m0) ^ 2 +
                  (-(80 * (certN : ℝ) * (t : ℝ) * (u0 : ℝ))) * (512 * m0)) +
               ((((certM + certN : ℤ) : ℝ) * 1600) * (512 * m1) ^ 2 +
                  (-(80 * (certN : ℝ) * (t : ℝ) * (u1 : ℝ))) * (512 * m1)) := by ring
        _ ≤ _ := by
          refine le_trans hcv ?_
          simp only [← heval_cast, hcast_min, hcast_max, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
          exact le_rfl
    have hv2_le :
        (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m2) ^ 2 - 80 * (certN : ℝ) * (512 * m2) * (t : ℝ) * (u2 : ℝ)) ≤
        (max (evalValZ l2' u2 t) (evalValZ h2' u2 t) : ℝ) := by
      have hcv := convex_quad_interval_bound
        (((certM + certN : ℤ) : ℝ) * 1600)
        (-(80 * (certN : ℝ) * (t : ℝ) * (u2 : ℝ)))
        (l2' : ℝ) (h2' : ℝ) (512 * m2)
        (by unfold certM certN; norm_num) hl2' hh2'
      have hl : (((certM + certN : ℤ) : ℝ) * 1600) * (l2' : ℝ) ^ 2 +
          (-(80 * (certN : ℝ) * (t : ℝ) * (u2 : ℝ))) * (l2' : ℝ) = (evalValZ l2' u2 t : ℝ) := by
        unfold evalValZ; push_cast; ring
      have hh : (((certM + certN : ℤ) : ℝ) * 1600) * (h2' : ℝ) ^ 2 +
          (-(80 * (certN : ℝ) * (t : ℝ) * (u2 : ℝ))) * (h2' : ℝ) = (evalValZ h2' u2 t : ℝ) := by
        unfold evalValZ; push_cast; ring
      rw [hl, hh] at hcv
      linarith
    have hv3_le :
        (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m3) ^ 2 - 80 * (certN : ℝ) * (512 * m3) * (t : ℝ) * (u3 : ℝ)) ≤
        (max (evalValZ l3' u3 t) (evalValZ h3' u3 t) : ℝ) := by
      have hcv := convex_quad_interval_bound
        (((certM + certN : ℤ) : ℝ) * 1600)
        (-(80 * (certN : ℝ) * (t : ℝ) * (u3 : ℝ)))
        (l3' : ℝ) (h3' : ℝ) (512 * m3)
        (by unfold certM certN; norm_num) hl3 hh3'
      have hl : (((certM + certN : ℤ) : ℝ) * 1600) * (l3' : ℝ) ^ 2 +
          (-(80 * (certN : ℝ) * (t : ℝ) * (u3 : ℝ))) * (l3' : ℝ) = (evalValZ l3' u3 t : ℝ) := by
        unfold evalValZ; push_cast; ring
      have hh : (((certM + certN : ℤ) : ℝ) * 1600) * (h3' : ℝ) ^ 2 +
          (-(80 * (certN : ℝ) * (t : ℝ) * (u3 : ℝ))) * (h3' : ℝ) = (evalValZ h3' u3 t : ℝ) := by
        unfold evalValZ; push_cast; ring
      rw [hl, hh] at hcv
      linarith
    have hysq_eq : ∑ k : Fin 4, y k ^ 2 =
        (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
          (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) / (40 * 512) ^ 2 := by
      rw [Fin.sum_univ_four]
      simp only [y, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast; ring
    have hqsq : (q_int : ℝ) ^ 2 ≤ (512 * q) ^ 2 := by nlinarith
    have hineqR :
        (certTD : ℝ) * ((certHM : ℝ) *
          (8 * ((pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) +
                (max (evalValZ l2' u2 t) (evalValZ h2' u2 t) : ℝ) +
                (max (evalValZ l3' u3 t) (evalValZ h3' u3 t) : ℝ)) +
           8 * (certN : ℝ) * (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                               (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) -
           (certN : ℝ) * (gSumZ t u0 u1 u2 u3 a b c : ℝ)) -
          12800 * (certM : ℝ) * (certHN : ℝ) * (q_int : ℝ) ^ 2) ≤
        (certTN : ℝ) * 12800 * (certM : ℝ) * (certHM : ℝ) * (certD2 : ℝ) := by
      have h' : ((certTD * (certHM * (8 * (pairMaxZ l0' h0' l1' h1' u0 u1 t +
            max (evalValZ l2' u2 t) (evalValZ h2' u2 t) +
            max (evalValZ l3' u3 t) (evalValZ h3' u3 t)) +
            8 * certN * ((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                         (t * u2) * (t * u2) + (t * u3) * (t * u3)) -
            certN * gSumZ t u0 u1 u2 u3 a b c) -
            12800 * certM * certHN * q_int * q_int) : ℤ) : ℝ) ≤
          ((certTN * 12800 * certM * certHM * certD2 : ℤ) : ℝ) := by exact_mod_cast hineq
      push_cast at h' ⊢
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [mul_assoc, hsq] at h' ⊢
      linarith
    have hbeta_eq : betaVal = (certN : ℝ) / (certM : ℝ) := by
      unfold betaVal certN certM; norm_num
    have hgam_eq : gammaVal = (certHN : ℝ) / (certHM : ℝ) := by
      unfold gammaVal certHN certHM; norm_num
    have hquad_id :
        12800 * (certM : ℝ) * (512 : ℝ) ^ 2 *
          ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
           2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
           betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c)) =
        8 * ((((certM + certN : ℤ) : ℝ) * 1600 * (512 * m0) ^ 2 - 80 * (certN : ℝ) * (512 * m0) * (t : ℝ) * (u0 : ℝ)) +
             (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m1) ^ 2 - 80 * (certN : ℝ) * (512 * m1) * (t : ℝ) * (u1 : ℝ)) +
             (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m2) ^ 2 - 80 * (certN : ℝ) * (512 * m2) * (t : ℝ) * (u2 : ℝ)) +
             (((certM + certN : ℤ) : ℝ) * 1600 * (512 * m3) ^ 2 - 80 * (certN : ℝ) * (512 * m3) * (t : ℝ) * (u3 : ℝ))) +
        8 * (certN : ℝ) * (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                            (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) -
        (certN : ℝ) * (gSumZ t u0 u1 u2 u3 a b c : ℝ) := by
      rw [hbeta_eq, hysq_eq, ← hG_eq]
      simp only [y, Fin.val_zero, Fin.val_one, Fin.val_two]
      have hMne : (certM : ℝ) ≠ 0 := by unfold certM; norm_num
      push_cast
      field_simp [hMne]
      ring
    have hRHS_bound :
        12800 * (certM : ℝ) * (512 : ℝ) ^ 2 *
          ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3) ≤
        8 * ((pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) +
             (max (evalValZ l2' u2 t) (evalValZ h2' u2 t) : ℝ) +
             (max (evalValZ l3' u3 t) (evalValZ h3' u3 t) : ℝ)) +
        8 * (certN : ℝ) * (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                            (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) -
        (certN : ℝ) * (gSumZ t u0 u1 u2 u3 a b c : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsh (by unfold certM; positivity : 0 ≤ 12800 * (certM : ℝ) * (512 : ℝ) ^ 2)
      rw [hquad_id] at hmul
      linarith
    have hHM_pos : (0 : ℝ) < (certHM : ℝ) := by unfold certHM; norm_num
    have hTD_pos : (0 : ℝ) < (certTD : ℝ) := by unfold certTD; norm_num
    have hM_pos : (0 : ℝ) < (certM : ℝ) := by unfold certM; norm_num
    have hHN_pos : (0 : ℝ) < (certHN : ℝ) := by unfold certHN; norm_num
    have hD2_eq : (certD2 : ℝ) = (512 : ℝ) ^ 2 := by unfold certD2; norm_num
    have hTN_eq : (certTN : ℝ) / (certTD : ℝ) = 320001 / 10000 := by unfold certTN certTD; norm_num
    rw [hgam_eq]
    have hfinal : (certTD : ℝ) * (12800 * (certM : ℝ) * (certHM : ℝ) * (512 : ℝ) ^ 2 *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - (certHN : ℝ) / (certHM : ℝ) * q ^ 2)) ≤
        (certTN : ℝ) * 12800 * (certM : ℝ) * (certHM : ℝ) * (512 : ℝ) ^ 2 := by
      have h1 : 12800 * (certM : ℝ) * (certHM : ℝ) * (512 : ℝ) ^ 2 *
          ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - (certHN : ℝ) / (certHM : ℝ) * q ^ 2) =
          (certHM : ℝ) * (12800 * (certM : ℝ) * (512 : ℝ) ^ 2 *
            ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3)) -
          12800 * (certM : ℝ) * (certHN : ℝ) * (512 * q) ^ 2 := by
        field_simp [ne_of_gt hHM_pos]
      rw [h1]
      rw [hD2_eq] at hineqR
      have hstep1 : (certHM : ℝ) * (12800 * (certM : ℝ) * (512 : ℝ) ^ 2 *
          ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3)) ≤
          (certHM : ℝ) * (8 * ((pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) +
               (max (evalValZ l2' u2 t) (evalValZ h2' u2 t) : ℝ) +
               (max (evalValZ l3' u3 t) (evalValZ h3' u3 t) : ℝ)) +
          8 * (certN : ℝ) * (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                              (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) -
          (certN : ℝ) * (gSumZ t u0 u1 u2 u3 a b c : ℝ)) :=
        mul_le_mul_of_nonneg_left hRHS_bound (le_of_lt hHM_pos)
      have hstep2 : 12800 * (certM : ℝ) * (certHN : ℝ) * (q_int : ℝ) ^ 2 ≤
          12800 * (certM : ℝ) * (certHN : ℝ) * (512 * q) ^ 2 :=
        mul_le_mul_of_nonneg_left hqsq (by positivity)
      have hstep3 : (certTD : ℝ) * ((certHM : ℝ) * (12800 * (certM : ℝ) * (512 : ℝ) ^ 2 *
          ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3)) -
          12800 * (certM : ℝ) * (certHN : ℝ) * (512 * q) ^ 2) ≤
          (certTD : ℝ) * ((certHM : ℝ) * (8 * ((pairMaxZ l0' h0' l1' h1' u0 u1 t : ℝ) +
               (max (evalValZ l2' u2 t) (evalValZ h2' u2 t) : ℝ) +
               (max (evalValZ l3' u3 t) (evalValZ h3' u3 t) : ℝ)) +
          8 * (certN : ℝ) * (((t * u0) * (t * u0) + (t * u1) * (t * u1) +
                              (t * u2) * (t * u2) + (t * u3) * (t * u3) : ℤ) : ℝ) -
          (certN : ℝ) * (gSumZ t u0 u1 u2 u3 a b c : ℝ)) -
          12800 * (certM : ℝ) * (certHN : ℝ) * (q_int : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hstep1 hstep2) (le_of_lt hTD_pos)
      exact le_trans hstep3 hineqR
    have hdiv_le : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - (certHN : ℝ) / (certHM : ℝ) * q ^ 2 ≤
        (certTN : ℝ) / (certTD : ℝ) := by
      rw [le_div_iff₀ hTD_pos]
      have h1' : ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - (certHN : ℝ) / (certHM : ℝ) * q ^ 2) *
          (certTD : ℝ) * (12800 * (certM : ℝ) * (certHM : ℝ) * (512 : ℝ) ^ 2) ≤
          (certTN : ℝ) * (12800 * (certM : ℝ) * (certHM : ℝ) * (512 : ℝ) ^ 2) := by
        convert hfinal using 1 <;> ring
      exact le_of_mul_le_mul_right h1' (by positivity)
    rw [hTN_eq] at hdiv_le
    exact hdiv_le
  | split ax mid L R ihL ihR =>
    unfold checkTree at hchk
    dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * certD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * certD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * certD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 512 * m2 := by
      simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith)
    have hl1' : (l1' : ℝ) ≤ 512 * m1 := by
      simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith)
    have hl0' : (l0' : ℝ) ≤ 512 * m0 := by
      simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith)
    have hh0' : 512 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith)
    have hh1' : 512 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith) (by linarith))
    have hh2' : 512 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', certD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith) (by linarith))
    have hh3' : 512 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith)
    fin_cases ax <;> simp only [Bool.and_eq_true] at hchk
    · rcases le_total (512 * m0) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' mid h1' h2' h3' hl0' hl1' hl2' hl3 hle hh1' hh2' hh3' hchk.1
      · exact ihR mid l1' l2' l3' h0' h1' h2' h3' hge hl1' hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · rcases le_total (512 * m1) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' mid h2' h3' hl0' hl1' hl2' hl3 hh0' hle hh2' hh3' hchk.1
      · exact ihR l0' mid l2' l3' h0' h1' h2' h3' hl0' hge hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · rcases le_total (512 * m2) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' mid h3' hl0' hl1' hl2' hl3 hh0' hh1' hle hh3' hchk.1
      · exact ihR l0' l1' mid l3' h0' h1' h2' h3' hl0' hl1' hge hl3 hh0' hh1' hh2' hh3' hchk.2
    · rcases le_total (512 * m3) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' h2' mid hl0' hl1' hl2' hl3 hh0' hh1' hh2' hle hchk.1
      · exact ihR l0' l1' l2' mid h0' h1' h2' h3' hl0' hl1' hl2' hge hh0' hh1' hh2' hh3' hchk.2

/-! ## Section 3: Theorem 2 (Eq. (3)) for Four-Qubit Rank-Five Orthoprojectors -/

private lemma signedSum4_perm_equiv (π : Fin 4 ≃ Fin 4) (sgn : Fin 4 → ℝ)
    (hsgn : ∀ k : Fin 4, sgn k = 1 ∨ sgn k = -1) (y_ord : Fin 4 → ℝ) :
    let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
    ∃ τ : Fin 8 ≃ Fin 8, ∀ v : Fin 8, signedSum4 y_orig (τ v) = signedSum4 y_ord v := by
  dsimp only
  set y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
  let e8 : Fin 8 ≃ { x : QN 4 // x 0 = false } :=
    { toFun := fun v =>
        ⟨fun k => match k with
          | ⟨0, _⟩ => false
          | ⟨1, _⟩ => decide (v.1 % 2 = 1)
          | ⟨2, _⟩ => decide ((v.1 / 2) % 2 = 1)
          | ⟨3, _⟩ => decide ((v.1 / 4) % 2 = 1), rfl⟩
      invFun := fun x =>
        ⟨(if x.1 1 then 1 else 0) + 2 * (if x.1 2 then 1 else 0) + 4 * (if x.1 3 then 1 else 0), by
          cases x.1 1 <;> cases x.1 2 <;> cases x.1 3 <;> decide⟩
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; ext k
        fin_cases k
        · exact hx.symm
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3]
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3]
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3] }
  have hss_e8 : ∀ (y : Fin 4 → ℝ) (v : Fin 8),
      |∑ k : Fin 4, y k * (if (e8 v).1 k then (-1 : ℝ) else 1)| = signedSum4 y v := by
    intro y v
    rw [Fin.sum_univ_four]
    unfold signedSum4
    fin_cases v <;>
      (apply congrArg abs; dsimp only [e8, Equiv.coe_fn_mk]; norm_num [sub_eq_add_neg])
  let bSgn : Fin 4 → Bool := fun k => decide (sgn k = -1)
  have hbSgn : ∀ (k : Fin 4) (b : Bool),
      sgn k * (if xor b (bSgn k) then (-1 : ℝ) else 1) = (if b then (-1 : ℝ) else 1) := by
    intro k b
    rcases hsgn k with h1 | hm1
    · have hf : bSgn k = false := by simp [bSgn, h1]; norm_num
      rw [h1, hf]; cases b <;> norm_num
    · have ht : bSgn k = true := by simp [bSgn, hm1]
      rw [hm1, ht]; cases b <;> norm_num
  let complQ : QN 4 → QN 4 := fun x k => !(x k)
  let actQ : QN 4 ≃ QN 4 :=
    { toFun := fun x j => xor (x (π.symm j)) (bSgn (π.symm j))
      invFun := fun x k => xor (x (π k)) (bSgn k)
      left_inv := fun x => by ext k; simp
      right_inv := fun x => by ext j; simp }
  have hact_compl : ∀ x : QN 4, actQ (complQ x) = complQ (actQ x) := by
    intro x; ext j; simp only [actQ, complQ, Equiv.coe_fn_mk]; cases x (π.symm j) <;> cases bSgn (π.symm j) <;> rfl
  let normH : QN 4 → { x : QN 4 // x 0 = false } := fun x =>
    if hx : x 0 = false then ⟨x, hx⟩ else ⟨complQ x, by simp [complQ, Bool.eq_true_of_not_eq_false hx]⟩
  have hnorm_sum : ∀ (y : Fin 4 → ℝ) (x : QN 4),
      |∑ k : Fin 4, y k * (if (normH x).1 k then (-1 : ℝ) else 1)| =
      |∑ k : Fin 4, y k * (if x k then (-1 : ℝ) else 1)| := by
    intro y x
    simp only [normH]
    split_ifs with hx
    · rfl
    · have hneg : ∑ k : Fin 4, y k * (if complQ x k then (-1 : ℝ) else 1) =
          -(∑ k : Fin 4, y k * (if x k then (-1 : ℝ) else 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [complQ]; by_cases hxk : x k = true <;> simp [hxk]
      rw [hneg, abs_neg]
  let actH : { x : QN 4 // x 0 = false } → { x : QN 4 // x 0 = false } := fun u => normH (actQ u.1)
  have hactH_inj : Function.Injective actH := by
    intro u₁ u₂ heq
    have h1 : actQ u₁.1 = actQ u₂.1 ∨ actQ u₁.1 = complQ (actQ u₂.1) := by
      have hv := congrArg Subtype.val heq
      simp only [actH, normH] at hv
      split_ifs at hv with h1 h2 h2
      all_goals dsimp only at hv
      · exact Or.inl hv
      · exact Or.inr hv
      · refine Or.inr ?_
        have hcc : ∀ z : QN 4, complQ (complQ z) = z := fun z => by ext k; simp [complQ]
        calc actQ u₁.1 = complQ (complQ (actQ u₁.1)) := (hcc _).symm
          _ = complQ (actQ u₂.1) := by rw [hv]
      · refine Or.inl ?_
        have hcc : ∀ z : QN 4, complQ (complQ z) = z := fun z => by ext k; simp [complQ]
        calc actQ u₁.1 = complQ (complQ (actQ u₁.1)) := (hcc _).symm
          _ = complQ (complQ (actQ u₂.1)) := by rw [hv]
          _ = actQ u₂.1 := hcc _
    rcases h1 with heq' | hcompl'
    · exact Subtype.ext (actQ.injective heq')
    · rw [← hact_compl] at hcompl'
      have hu := actQ.injective hcompl'
      have h0 := congr_fun hu 0
      simp only [u₁.2, complQ, u₂.2] at h0
      cases h0
  let eH : { x : QN 4 // x 0 = false } ≃ { x : QN 4 // x 0 = false } :=
    Equiv.ofBijective actH (Finite.injective_iff_bijective.mp hactH_inj)
  let τ : Fin 8 ≃ Fin 8 := (e8.trans eH).trans e8.symm
  refine ⟨τ, fun v => ?_⟩
  rw [← hss_e8 y_orig (τ v), ← hss_e8 y_ord v]
  have he8τ : e8 (τ v) = actH (e8 v) := by
    simp [τ, eH]
  rw [he8τ]
  dsimp only [actH]
  rw [hnorm_sum y_orig (actQ (e8 v).1)]
  congr 1
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [y_orig, actQ, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  calc sgn k * y_ord k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)
      = y_ord k * (sgn k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)) := by ring
    _ = y_ord k * (if (e8 v).1 k then (-1 : ℝ) else 1) := by rw [hbSgn]

/-- **Theorem 2 (Paper Theorem 2, Eq. (3))**:
For every four-qubit rank-five locally `Z`-aligned orthoprojector `P` (unconditionally,
with no branch-parity rigidity hypothesis needed), with `β = 434515/388476` and `γ = 3672157/648000`:
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 320001 / 10000` (strictly sharpening `3308 / 100`). -/
theorem thm2_shifted_four_qubit_rank5_profile (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 320001 / 10000 := by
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
    have hsq : ∀ k : Fin 4, raw (π k) ^ 2 = m k ^ 2 := fun k => by
      simp [m, absRaw, sq_abs]
    simp only [raw] at hsq; simp_rw [hsq]
  have hA3_nn : 0 ≤ A_sec 3 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA4_nn : 0 ≤ A_sec 4 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpref := rank5_ordered_prefix_and_parity_bounds P hPH hP2 hPtr (m 0) (m 1) (m 2) (m 3) hperm
  have hA1_36 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤ 36 := by
    rw [← hA1_eq]; exact universal_rank5_A1_le_36.1 P hPH hP2 hPtr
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
    obtain ⟨τ, hτ⟩ := signedSum4_perm_equiv π sgn hsgn_pm y_ord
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
        simp only [y_orig, Equiv.symm_apply_apply]
        rw [hm_sgn k]; ring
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
  have hmain := checkTree_sound certTree 0 0 0 0 2560 2560 2560 2560
    (m 0) (m 1) (m 2) (m 3) (Real.sqrt (A_sec 4 P)) (A_sec 3 P)
    hm0 hm1 hm2 hm3 (Real.sqrt_nonneg _) hA3_nn
    hpref.2.1 hpref.2.2.1 hpref.2.2.2.2 hA1_36 hshift
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    (by have := hpref.1; norm_num; linarith)
    certTree_valid
  rw [← hA1_eq, Real.sq_sqrt hA4_nn] at hmain
  exact hmain

/-! ## Section 4: Paper Section 3 Witness Constants & Two-Sided Support Obstruction -/

def S_min_shift : ℝ := 18629919 / 22059215
def CVal_shift : ℝ := 55 / c1 - S_min_shift
def pVal_shift : ℝ := 55 / CVal_shift
def mStar_shift : ℝ := (5 / 16) * (121 / CVal_shift - dVal)

/-- **Section 3a (Exact rational constants of Section 3 and strict improvement over `SpinFlipRankClipping`)**:
1. `ell2 * (55 - 320001 / 10000) = 18629919 / 22059215 = S_min_shift`.
2. `CVal_shift = 581695081 / 22059215`, `pVal_shift = 110296075 / 52881371`,
   `mStar_shift = -3405654263 / 169220387200 < 0`.
3. Strictly sharper than `SpinFlipRankClipping`:
   `S_min_new < S_min_shift`, `CVal_shift < CVal_new`, and `mStar_new < mStar_shift < 0`. -/
theorem section3_shifted_constants_and_S_min :
    ell2 * (55 - 320001 / 10000) = S_min_shift ∧
    CVal_shift = 581695081 / 22059215 ∧
    pVal_shift = 110296075 / 52881371 ∧
    mStar_shift = -3405654263 / 169220387200 ∧
    mStar_shift < 0 ∧
    S_min_new < S_min_shift ∧
    CVal_shift < CVal_new ∧
    mStar_new < mStar_shift := by
  simp only [ell2, S_min_shift, CVal_shift, pVal_shift, mStar_shift,
    S_min_new, CVal_new, mStar_new, c0, c1, c2, dVal]
  norm_num

/-- **Section 3b (Strengthened uniform rank-five lower bound `q(L) ≥ m_* ‖L‖_HS²`)**:
For any complex matrix `L ∈ M₁₆(ℂ)` admitting a rank-five left or right support projection `P`
satisfying `A₁(P) - β A₃(P) - γ A₄(P) ≤ 320001 / 10000`:
1. `S_prof P ≥ 18629919 / 22059215`;
2. `qWit L ≥ (-3405654263 / 169220387200) * hsNormSq L`. -/
theorem shifted_uniform_rank5_lower_bound (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hside : P * L = L ∨ L * P = L)
    (hprof : A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 320001 / 10000) :
    S_min_shift ≤ S_prof P ∧ mStar_shift * hsNormSq L ≤ qWit L := by
  have hc := section3_shifted_constants_and_S_min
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
  have hS_ge : S_min_shift ≤ S_prof P := by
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
  have hleft : ∀ M : M4, P * M = M → mStar_shift * hsNormSq M ≤ qWit M := by
    intro M hPM
    have hCpos : 0 < CVal_shift := by rw [hc.2.1]; norm_num
    set p1 : ℝ := 55 / CVal_shift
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
    have ha_ub : (hsInner P X₀).re ≤ (25 / p1 + CVal_shift) / 16 := by
      unfold CVal_shift
      linarith only [hEq2, hS_ge, hleak_nn]
    have hden_pos : 0 < (25 / p1 + CVal_shift) / 16 := by
      have : (25 / p1 + CVal_shift) / 16 = (16 / 11) * CVal_shift / 16 := by
        unfold p1; field_simp [ne_of_gt hCpos]; ring
      linarith [hCpos]
    have hinv_ge : ((25 / p1 + CVal_shift) / 16)⁻¹ ≤ (hsInner P X₀).re⁻¹ :=
      (inv_le_inv₀ hden_pos ha_pos).mpr ha_ub
    have hcoeff : ((25 / p1 + CVal_shift) / 16)⁻¹ - tVal p1 = (121 / CVal_shift - dVal) / 16 := by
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
    have hneg_coeff : (121 / CVal_shift - dVal) / 16 < 0 := by
      have hm_neg : mStar_shift < 0 := hc.2.2.2.2.1
      unfold mStar_shift at hm_neg; linarith
    have hqM := hbound M hPM
    have hstep1 : ((121 / CVal_shift - dVal) / 16) * ‖M.trace‖ ^ 2 ≤
        ((hsInner P X₀).re⁻¹ - tVal p1) * ‖M.trace‖ ^ 2 := by
      rw [← hcoeff]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep2 : mStar_shift * hsNormSq M ≤ ((121 / CVal_shift - dVal) / 16) * ‖M.trace‖ ^ 2 := by
      unfold mStar_shift; nlinarith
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
1. At `F₁ = 1869/2500 = 0.7476`: `g(F₁) / m_* > 1504 / 10000` (`0.1504`).
2. At `F₂ = 14953/20000 = 0.74765`: `g(F₂) / m_* > 1793 / 10000` (`0.1793`).
3. At `F₃ = 74767/100000 = 0.74767`: `g(F₃) / m_* > 1909 / 10000` (`0.1909`). -/
theorem shifted_three_fidelity_probability_thresholds :
    gBernstein F1_thresh / mStar_shift = 6253560269553183247621 / 41572928015136718750000 ∧
    (1504 : ℝ) / 10000 < gBernstein F1_thresh / mStar_shift ∧
    gBernstein F2_thresh / mStar_shift = 30545584404185372255647381 / 170282713150000000000000000 ∧
    (1793 : ℝ) / 10000 < gBernstein F2_thresh / mStar_shift ∧
    gBernstein F3_thresh / mStar_shift = 20323897514881917215467831221 / 106426695718750000000000000000 ∧
    (1909 : ℝ) / 10000 < gBernstein F3_thresh / mStar_shift := by
  have hm := section3_shifted_constants_and_S_min.2.2.2.1
  rw [hm]
  simp only [gBernstein, F1_thresh, F2_thresh, F3_thresh, c0, c1, c2, c3, c4]
  norm_num

/-- **Section 3 Main Theorem (Shifted two-sided support obstruction)**:
For any finite unit-norm ensemble `{(w_i, L_i)}_{i ∈ s}` with witness expectation `g(F)`
at `F ∈ [0.7476, 1]`, the sub-ensemble `Bad` of rank-five seeds whose both support projections
strictly fail the two-sided resolvent certificate satisfies:
1. `A₃(P) < 25/2` and `A₄(P) < 123/50` on both supports;
2. `∑_{i ∈ Bad} w_i ≥ g(F) / m_*`;
3. `0.1504 < ∑_{i ∈ Bad} w_i` (for all `F ≥ 0.7476`);
4. `F ≥ 0.74765 → 0.1793 < ∑_{i ∈ Bad} w_i`;
5. `F ≥ 0.74767 → 0.1909 < ∑_{i ∈ Bad} w_i`. -/
theorem thm_shifted_two_sided_support_obstruction {ι : Type*} [DecidableEq ι]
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
    gBernstein F / mStar_shift ≤ ∑ i ∈ Bad, w i ∧
    (1504 : ℝ) / 10000 < ∑ i ∈ Bad, w i ∧
    (F2_thresh ≤ F → (1793 : ℝ) / 10000 < ∑ i ∈ Bad, w i) ∧
    (F3_thresh ≤ F → (1909 : ℝ) / 10000 < ∑ i ∈ Bad, w i) := by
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
  have hpt : ∀ i ∈ s, (if i ∈ Bad then mStar_shift * w i else 0) ≤ w i * qWit (L i) := by
    intro i his
    by_cases hiBad : i ∈ Bad
    · simp only [hiBad, ↓reduceIte]
      rcases (Finset.mem_filter.mp hiBad).2 with ⟨hr5, _, _⟩
      rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, _, _, _, _, halignL⟩
      have hprof := thm2_shifted_four_qubit_rank5_profile (PL i) hPLH hPL2 hPLtr halignL
      have hlb := (shifted_uniform_rank5_lower_bound (L i) (PL i) hPLH hPL2 hPLtr (Or.inl hPLL) hprof).2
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
            by_contra h
            push Not at h
            exact hnotboth h
          exact two_sided_support_certificate_eq3 (L i) (PL i) (PR i)
            hPLH hPL2 hPLtr hPLL hPRH hPR2 hPRtr hLPR hcert
        · rcases hR4 i his hr5 with ⟨hP4H, hP42, hP4tr, hP4L⟩
          exact rank_le_four_witness_nonneg (L i) (P4 i) hP4H hP42 hP4tr hP4L
      exact mul_nonneg (hw_nn i his) hq_nn
  have hsum_le : mStar_shift * ∑ i ∈ Bad, w i ≤ gBernstein F := by
    have h1 := Finset.sum_le_sum hpt
    rw [hexp] at h1
    have hbad_sum : ∑ i ∈ s, (if i ∈ Bad then mStar_shift * w i else 0) =
        mStar_shift * ∑ i ∈ Bad, w i := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Bad]
    linarith only [h1, hbad_sum]
  have hm_neg : mStar_shift < 0 := section3_shifted_constants_and_S_min.2.2.2.2.1
  have hF_ge : gBernstein F / mStar_shift ≤ ∑ i ∈ Bad, w i :=
    (div_le_iff_of_neg hm_neg).mpr (by linarith only [hsum_le])
  have hmono : ∀ F_ref : ℝ, 0 ≤ F_ref → F_ref ≤ F →
      gBernstein F_ref / mStar_shift ≤ gBernstein F / mStar_shift := by
    intro F_ref h0 hle
    have hg_le : gBernstein F ≤ gBernstein F_ref := by
      by_cases hEq : F_ref = F
      · rw [hEq]
      · exact le_of_lt (bernstein_mean_antitone_and_F0_ratio.1 F_ref F h0
          (lt_of_le_of_ne hle hEq) hF_hi)
    exact (div_le_iff_of_neg hm_neg).mpr (by
      rw [div_mul_cancel₀ _ (ne_of_lt hm_neg)]; exact hg_le)
  have hth := shifted_three_fidelity_probability_thresholds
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

end IsotropicZeroErrorSchmidt.ShiftedSpinFlip

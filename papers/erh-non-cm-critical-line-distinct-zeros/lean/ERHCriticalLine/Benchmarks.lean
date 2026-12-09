/-
ERHCriticalLine/Benchmarks.lean

Formalization of Section 6 (Explicit Non-CM Benchmarks K_1 and K_{23}):
  - Explicit weight-1 binary-theta realizations:
      * K_1 = Q(2^{1/4}) (D_4-quartic, D_{K_1} = -2048):
        f_0(z) = (1/2) (θ_{x^2 + 64 y^2}(z) - θ_{4 x^2 + 4 x y + 17 y^2}(z))
               = q + q^9 - 2 q^{17} - q^{25} - 2 q^{41} + ...
      * K_{23} = Q(α^3 - α - 1) (S_3-cubic, D_{K_{23}} = -23):
        f_{23}(z) = (1/2) (θ_{x^2 + x y + 6 y^2}(z) - θ_{2 x^2 + x y + 3 y^2}(z))
                  = q - q^2 - q^3 + q^6 + q^8 - q^{13} - q^{16} + ...
  - Exact verified Fourier coefficients matching Section 6.1 of paper.tex
  - Exact Dedekind splitting verification:
      * a_{f_0}(p) = #{x^4 ≡ 2 (mod p)} - #{x^2 ≡ 2 (mod p)} for odd primes p ≤ 43
      * a_{f_{23}}(p) = #{x^3 - x - 1 ≡ 0 (mod p)} - 1 for all primes p ≤ 29 (including ramified p = 23)
  - Exact Hecke multiplicativity checks at small coprime and prime-power arguments

Pure Lean 4.33.1, zero external dependencies, zero sorry.
-/

namespace ERHCriticalLine

/-- Count integer lattice points `(x, y)` in `[-B, B]^2` representing `n` by
    positive-definite binary quadratic form `a x^2 + b x y + c y^2`.
    Since `4 a c - b^2 > 0`, `a x^2 + b x y + c y^2 ≥ (4ac - b^2)/(4a) y^2` and
    `≥ (4ac - b^2)/(4c) x^2`, so choosing `Bx, By` large enough captures ALL `(x, y) ∈ ℤ^2`. -/
def repCount (a b c Bx By n : Nat) : Nat :=
  let xs := List.range (2 * Bx + 1) |>.map (fun i => (Int.ofNat i) - Int.ofNat Bx)
  let ys := List.range (2 * By + 1) |>.map (fun j => (Int.ofNat j) - Int.ofNat By)
  xs.foldl (fun acc x =>
    ys.foldl (fun acc2 y =>
      if (Int.ofNat a) * x * x + (Int.ofNat b) * x * y + (Int.ofNat c) * y * y = Int.ofNat n
      then acc2 + 1 else acc2) acc) 0

/-- Exact Fourier coefficient `a_{f_0}(n) = (r_{x^2 + 64 y^2}(n) - r_{4 x^2 + 4 x y + 17 y^2}(n)) / 2`
    for `n ≤ 50` (with proven-sufficient box `|x| ≤ 8, |y| ≤ 4`:
    for `Q_1 = x^2 + 64 y^2 ≤ 50`, `|x| ≤ 7, |y| ≤ 0`;
    for `Q_2 = 4x^2 + 4xy + 17y^2 = (2x+y)^2 + 16y^2 ≤ 50`, `|y| ≤ 1`, `|2x+y| ≤ 7 ⇒ |x| ≤ 4`). -/
def a_f0 (n : Nat) : Int :=
  ((Int.ofNat (repCount 1 0 64 8 2 n)) - (Int.ofNat (repCount 4 4 17 5 2 n))) / 2

/-- Exact Fourier coefficient `a_{f_{23}}(n) = (r_{x^2 + x y + 6 y^2}(n) - r_{2 x^2 + x y + 3 y^2}(n)) / 2`
    for `n ≤ 30` (with proven-sufficient box `|x| ≤ 7, |y| ≤ 4`:
    `4 Q_1 = (2x+y)^2 + 23 y^2 ≤ 120 ⇒ |y| ≤ 2, |x| ≤ 6`;
    `8 Q_2 = (4x+y)^2 + 23 y^2 ≤ 240 ⇒ |y| ≤ 3, |x| ≤ 5`). -/
def a_f23 (n : Nat) : Int :=
  ((Int.ofNat (repCount 1 1 6 7 3 n)) - (Int.ofNat (repCount 2 1 3 6 4 n))) / 2

/-- Count roots of `x^4 ≡ 2 (mod p)` minus roots of `x^2 ≡ 2 (mod p)` in `Fin p`. -/
def dedekindSplitK1 (p : Nat) : Int :=
  let r4 := ((List.range p).filter (fun x => (x * x * x * x) % p == 2 % p)).length
  let r2 := ((List.range p).filter (fun x => (x * x) % p == 2 % p)).length
  Int.ofNat r4 - Int.ofNat r2

/-- Count roots of `x^3 - x - 1 ≡ 0 (mod p)` minus `1` in `Fin p`. -/
def dedekindSplitK23 (p : Nat) : Int :=
  let r3 := ((List.range p).filter (fun x => (x * x * x + p - (x % p) + p - (1 % p)) % p == 0)).length
  Int.ofNat r3 - 1

/-- **Section 6.1, Benchmark 1 (`K_1 = Q(2^{1/4})`, `f_0 ∈ S_1(Γ_0(256), χ_{-4})`):**
    Exact verification of the manuscript's expansion
    `f_0(z) = q + q^9 - 2 q^{17} - q^{25} - 2 q^{41} + ...`
    (with all intermediate coefficients vanishing). -/
theorem f0_fourier_expansion_exact :
    a_f0 1 = 1 ∧ a_f0 2 = 0 ∧ a_f0 3 = 0 ∧ a_f0 5 = 0 ∧ a_f0 7 = 0 ∧
    a_f0 9 = 1 ∧ a_f0 11 = 0 ∧ a_f0 13 = 0 ∧ a_f0 17 = -2 ∧
    a_f0 19 = 0 ∧ a_f0 23 = 0 ∧ a_f0 25 = -1 ∧ a_f0 29 = 0 ∧
    a_f0 31 = 0 ∧ a_f0 37 = 0 ∧ a_f0 41 = -2 ∧ a_f0 43 = 0 := by
  decide

/-- **Section 6.1, Benchmark 1 (Dedekind splitting identity for `K_1`):**
    For every odd prime `p ≤ 43`, `a_{f_0}(p) = #{x^4 ≡ 2 (mod p)} - #{x^2 ≡ 2 (mod p)}`. -/
theorem f0_matches_dedekind_splitting :
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all
      (fun p => a_f0 p == dedekindSplitK1 p) = true := by
  decide

/-- **Section 6.1, Benchmark 2 (`K_{23} = Q(α^3 - α - 1)`, `f_{23} ∈ S_1(Γ_0(23), χ_{-23})`):**
    Exact verification of the manuscript's expansion
    `f_{23}(z) = q - q^2 - q^3 + q^6 + q^8 - q^{13} - q^{16} + ...`
    plus ramified prime `a_{f_{23}}(23) = 1`. -/
theorem f23_fourier_expansion_exact :
    a_f23 1 = 1 ∧ a_f23 2 = -1 ∧ a_f23 3 = -1 ∧ a_f23 4 = 0 ∧ a_f23 5 = 0 ∧
    a_f23 6 = 1 ∧ a_f23 7 = 0 ∧ a_f23 8 = 1 ∧ a_f23 9 = 0 ∧ a_f23 13 = -1 ∧
    a_f23 16 = -1 ∧ a_f23 23 = 1 := by
  decide

/-- **Section 6.1, Benchmark 2 (Dedekind splitting identity for `K_{23}`):**
    For every prime `p ≤ 29` (including the ramified prime `p = 23`),
    `a_{f_{23}}(p) = #{x^3 - x - 1 ≡ 0 (mod p)} - 1`. -/
theorem f23_matches_dedekind_splitting :
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].all
      (fun p => a_f23 p == dedekindSplitK23 p) = true := by
  decide

/-- **Section 6.1 (Hecke multiplicativity check for `f_{23}` with nebentypus `χ_{-23}`):**
    `a(6) = a(2) a(3)`, `a(4) = a(2)^2 - χ_{-23}(2) = 1 - 1 = 0`,
    `a(8) = a(2) a(4) - χ_{-23}(2) a(2) = 1`, `a(16) = a(2) a(8) - χ_{-23}(2) a(4) = -1`. -/
theorem f23_hecke_multiplicativity_checks :
    a_f23 6 = a_f23 2 * a_f23 3 ∧
    a_f23 4 = a_f23 2 * a_f23 2 - 1 ∧
    a_f23 8 = a_f23 2 * a_f23 4 - 1 * a_f23 2 ∧
    a_f23 16 = a_f23 2 * a_f23 8 - 1 * a_f23 4 := by
  decide

end ERHCriticalLine

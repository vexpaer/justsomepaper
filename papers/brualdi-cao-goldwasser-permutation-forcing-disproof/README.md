# Disproof and Pure Lean 4 Formalization of Brualdi–Cao–Goldwasser Conjecture 3.1

**Author:** Ximing Wang.

## Problem & Source
- **Conjecture 3.1:** *"If $4 < k \le n$ and $A$ is an $n \times n$ $12\cdots k$-permutation forcing $(0,1)$-matrix with fewer than $g(n,k)$ $0$'s, then $A$ is partly decomposable."*
  where $g(n, k) := n(k - 2) - \lfloor (k^2 - 8)/4 \rfloor$ and $f(n, k) := n(k - 2) - k(k - 3)/2$.
- **Source:** Richard A. Brualdi, Lei Cao, and John L. Goldwasser, *"Permutation forcing $(0, 1)$-matrices"*, *Australasian Journal of Combinatorics*, Vol. 95(2), June 2026, pp. 201–213 ([landing page](https://ajc.maths.uq.edu.au/v95.p201), [PDF](https://ajc.maths.uq.edu.au/download/95/ajc_v95_p201.pdf)), Section 3 (Coda, p. 212).

## Main Results Proved & Formalized
1. **`PermutationForcingCounterexample.disproof_brualdi_cao_goldwasser_conjecture_3_1`**: For **every** pair of integers $(n, k)$ with $5 \le k$ and $k + 2 \le n$, there exists an explicit $n \times n$ $(0,1)$-matrix $M(n, k)$ that has nonzero permanent, is $12\cdots k$-permutation forcing, is **fully indecomposable**, and has exact zero count
   $$Z(n, k) = g(n, k) - \left\lfloor \frac{k - 3}{2} \right\rfloor < g(n, k).$$
2. **`PermutationForcingCounterexample.counterexample_k5_attains_fBound`**: For $k = 5$ and every $n \ge 7$, $M(n, 5)$ is fully indecomposable, $12345$-permutation forcing, and attains the exact Conjecture 1.2 bound $f(n, 5) = 3n - 5 < 3n - 4 = g(n, 5)$.

## Lean 4 Verification Details
- **Toolchain:** `leanprover/lean4:v4.36.0` (Lake `5.0.0-src+611c117`)
- **Dependencies:** **None** (100% pure core Lean 4; zero Mathlib dependency)
- **File:** `PermutationForcingCounterexample.lean` (1,380 lines)
- **Build Result:** `lake build` exits with code `0`, zero errors, zero warnings, zero `sorry`.
- **Axiom Audit (`#print axioms`):**
  - `disproof_brualdi_cao_goldwasser_conjecture_3_1`: `[propext, Classical.choice, Quot.sound]`
  - `counterexample_k5_attains_fBound`: `[propext, Classical.choice, Quot.sound]`
  - `counterexample_nonzero_permanent`: `[propext, Quot.sound]`
  - `counterexample_perm_forcing`, `counterexample_fully_indecomposable`, `counterexample_numZeros`: `[propext, Classical.choice, Quot.sound]`

## Reproducibility Instructions

### 1. Build and Audit the Lean 4 Formalization
```bash
lake build
```
To verify axioms:
```bash
lake env lean --stdin << 'EOF'
import PermutationForcingCounterexample
#print axioms PermutationForcingCounterexample.disproof_brualdi_cao_goldwasser_conjecture_3_1
#print axioms PermutationForcingCounterexample.counterexample_k5_attains_fBound
EOF
```

### 2. Run the Independent Python Verification Script
```bash
python3 verify_brualdi_conjecture31.py
```
Expected output (exit code 0):
```text
[PASS] Exhaustive M(7,5): zeros=16, f=16, g=17, gap=1, per=54, FID=True, 12..5-forcing=True
[PASS] Exhaustive M(8,5): zeros=19, f=19, g=20, gap=1, per=360, FID=True, 12..5-forcing=True
[PASS] Exhaustive M(8,6): zeros=24, f=23, g=25, gap=1, per=72, FID=True, 12..6-forcing=True
[PASS] Exhaustive M(9,5): zeros=22, f=22, g=23, gap=1, per=2520, FID=True, 12..5-forcing=True
[PASS] Exhaustive M(9,6): zeros=28, f=27, g=29, gap=1, per=480, FID=True, 12..6-forcing=True
[PASS] Exhaustive M(9,7): zeros=33, f=31, g=35, gap=2, per=96, FID=True, 12..7-forcing=True
[PASS] Formula & witness-permutation check across 559 pairs (5 <= k <= 30, k + 2 <= n <= 40): zeros == g(n,k) - floor((k-3)/2) < g(n,k)
ALL VERIFICATIONS PASSED.
```

## Contents of This Folder
- `Brualdi_Cao_Goldwasser_Conjecture_3_1_Disproof` (Google Doc) & `Brualdi_Cao_Goldwasser_Conjecture_3_1_Disproof.tex` — Synchronized rigorous English manuscript.
- `PermutationForcingCounterexample.lean`, `lakefile.toml`, `lean-toolchain` — Complete pure Lean 4.36.0 formalization.
- `verify_brualdi_conjecture31.py` — Independent Python 3 computational verification script.
- `README.md` — Project overview and reproduction instructions.
- `brualdi_conjecture_3_1_disproof_bundle.zip` — Self-contained reproducibility archive containing all of the above files.

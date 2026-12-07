# Linearly Dihedral-Magic Squares of Every Even Order $n \ge 4$

Complete resolution and strict strengthening of **Problems 1.3 and 1.4** of Sylwia Cichacz and Dalibor Froncek, *"Semi-magic dihedral squares"*, *Discrete Mathematics* 350(2) (2027), 115447 (DOI: `10.1016/j.disc.2026.115447`; arXiv:2602.20774v2), restated verbatim in Sylwia Cichacz, *"Note on a magic rectangle set on the dihedral group"*, *Utilitas Mathematica* 129 (2026), 481–491 (DOI: `10.61091/um129-22`, published online December 4, 2026; arXiv:2605.13393v1).

## Main Result

For every $n \ge 1$ and the dihedral group $D_l$ of order $2l = n^2$, the following are equivalent:
1. $n$ is even and $n \ge 4$;
2. there exists a $D_l$-semi-magic square $\mathrm{SMS}_{D_l}(n)$;
3. there exists a linearly $D_l$-semi-magic square $\mathrm{LSMS}_{D_l}(n)$;
4. there exists a $D_l$-magic square $\mathrm{MS}_{D_l}(n)$;
5. there exists a linearly $D_l$-magic square $\mathrm{LMS}_{D_l}(n)$ (with magic constant $\mu = r^0$).

This resolves both Problem 1.3 ($\mathrm{LSMS}$) and Problem 1.4 ($\mathrm{MS}$) for all even $n \ge 4$, closing the previously open congruence class $n \equiv 2 \pmod{4}$ and upgrading every even $n \ge 4$ (including $n \equiv 4 \pmod{8}$) to full linear magicness $\mathrm{LMS}_{D_{n^2/2}}(n)$.

## Contents

- `DihedralMagic/` — 100% pure Lean 4.36.0 (`leanprover/lean4:v4.36.0`) formalization (zero Mathlib, 4,268 lines, 160 theorems/lemmas, 0 `sorry`, 0 `native_decide`, 0 warnings, core axioms `[propext, Classical.choice, Quot.sound]` only):
  - `Group.lean` (335 lines, 24 theorems): $D_l$, multiplication, associativity, $\mathrm{SMS}/\mathrm{LSMS}/\mathrm{MS}/\mathrm{LMS}$
  - `Necessity.lean` (94 lines, 7 theorems): $D_2$ impossibility (`no_sms_two`) and `sms_necessity`
  - `Base4.lean` (53 lines, 7 theorems): explicit $4 \times 4$ $\mathrm{LMS}_{D_8}(4)$ (`base4`, `isLMS_base4`)
  - `Blocks.lean` (522 lines, 59 theorems): all 10 pure $2 \times 2$ block types, pair products, and bijections
  - `Core6.lean` (528 lines, 15 theorems): universal symbolic $6 \times 6$ core $C_6(h)$ for all $h \ge 9$
  - `Core8.lean` (825 lines, 15 theorems): universal symbolic $8 \times 8$ core $C_8(h)$ for all $h \ge 16$
  - `Bordering.lean` (1,387 lines, 21 theorems): concentric-ring bordering engine (`addRing` and `addRing_bij`)
  - `Main.lean` (516 lines, 12 theorems): `iterRings`, `lms_exists_of_even_ge_four`, `main_lms_iff`, `problem_1_3_lsms`, `problem_1_4_ms`, `main_hierarchy_iff`
- `verify_dihedral_magic.py` — Standalone zero-dependency Python 3 verification script checking $n = 2$ impossibility (all 24 bijections) and all 24 $\mathrm{LMS}_{D_{n^2/2}}(n)$ squares for $n = 4, 6, 8, \dots, 50$ (up to $|D_{1250}| = 2,500$).
- `manuscript.tex` / `manuscript.pdf` — Complete 7-page English research manuscript.

## Reproducing the Verification

```bash
# Pure Lean 4.36.0 build (20/20 jobs, 0 sorry, 0 warnings)
lake clean && lake build

# Independent Python 3 verification
python3 verify_dihedral_magic.py
```

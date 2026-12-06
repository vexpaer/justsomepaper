# Disproof of Booher et al. Conjecture 2: higher a-numbers in Zp-towers

**Author:** Ximing Wang.

**Status:** provisional first mathematical disproof; first located Lean formalization of the counterexample at the arithmetic lattice-count level. Original source files are preserved; read the errata below before citing the numerical table. 

For p=7, d=6, r0=4 and r1=36=(4+1)·7+1, the eventual remainder has least period 1 and 2, respectively. The exact formula extends to r_k=(16·7^k−4)/3, n≥k+1, with even-minus-odd jump (7^k−1)/6. The manuscript also gives a positive result when d=1 or 2.

## Priority and verification
See [PRIORITY.md](PRIORITY.md). Gemini reported Lean 4.36.0, 12/12 build jobs, zero sorry/admit/custom axioms. The submitted code proves the lattice-count formula and the period claims; the identification with geometric a-numbers uses the published lattice-count theorem, not a formalization of Cartier operators. Independent execution of the supplied Python verifier passed all checks on 2026-12-05.

## Errata in the original manuscript
The exact main formula agrees with the Python verifier; several entries in its numerical table do not. The following are corrected values (n−k parity determines the branch):
 
| k | n | a | nu |
|---|---|---|---|
| 1 | 2 | 865 | -135/32 |
| 1 | 3 | 42541 | -103/32 |
| 1 | 4 | 2084591 | -135/32 |
| 1 | 5 | 102145067 | -103/32 |
| 2 | 3 | 43866 | -921/32 |
| 2 | 4 | 2150752 | -665/32 |
| 3 | 4 | 2160029 | -6327/32 |
| 3 | 5 | 105850873 | -4503/32 |

The phrase “minimal counterexample” is not established by a search over all smaller parameters. The d≥3 discussion explains the exhibited failure mechanism, not a full classification for every d≥3. In the introductory summary, the recurrence closed form belongs to r_k, not r_{k+1}. The positive small-d result is stated using fractional parts, not the source paper's weighted correction notation.

## Reproduction
- [Original manuscript PDF](paper/paper.pdf) and [TeX](paper/paper.tex).
- [Original Lean source archive](lean/higher_a_numbers_lean4.zip).
- [Python verifier](code/verify_booher_conjecture2.py).

```sh
unzip lean/higher_a_numbers_lean4.zip
cd higher_a_numbers_lean4
lake build
cd ..
python3 code/verify_booher_conjecture2.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/booher-higher-a-numbers-disproof-lean.yml).

# White–Guy–Scheidler difference necklaces — independent Lean formalization

**Mathematical priority: prior. Lean priority: provisional first equivalent formalization (2026-12-06).**

Löwenstein, Rautenbach and Soták, [On Hamiltonian Paths and Cycles in Sufficiently Large Distance Graphs](https://doi.org/10.46298/dmtcs.1261), DMTCS 16(1), 7–30 (2014), Theorems 9 and 10, prove the asymptotic existence for all coprime positive distances, including the regime b < 2a. The 2020/2022 White–Guy–Scheidler [paper](https://arxiv.org/abs/2006.15250), [published version p. 4](https://cs.uwaterloo.ca/journals/JIS/VOL25/White/white2.pdf), poses a statement already implied by those theorems. The 2014 proof also uses merging cycles and coprime length generators. This package contains a different explicit construction and Frobenius threshold; improvement/priority of that quantitative bound is not established. The original manuscript is preserved verbatim and its claim of resolving an open conjecture is superseded by this attribution.

## Scope and verification

The Lean theorem `DifferenceNecklaces.white_guy_scheidler_conjecture` covers all coprime positive a < b < 2a, explicit thresholds in both parity cases and nonexistence for odd n when ab is odd. `HamCycle` specifies a length-n nodup list of vertices below n, with consecutive and closing edges. Gemini reports pure Lean 4.36.0, 4 modules, 2592 lines, 87 theorems, build 10/10, zero sorry and only standard axioms propext, Classical.choice, Quot.sound. Source was inspected without recompiling locally; CI independently replays and audits the headline theorem.

- [Original Lean source ZIP](difference_necklaces_lean4.zip)
- [Original manuscript PDF](paper/paper.pdf) and [TeX](paper/paper.tex)
- [Original Python verifier](verify.py)
- [Priority review](PRIORITY.md)
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/white-guy-scheidler-difference-necklaces-lean.yml)

```sh
unzip difference_necklaces_lean4.zip
cd difference_necklaces
lake build
```

# Maximum square PI index of bicyclic graphs

**Author:** Ximing Wang.

Provisional first complete resolution of Conjecture 4.1 of Alex–Gutman–Heidari–Rostami (2025). For every connected simple bicyclic graph of order n ≥ 5, SPI(G) ≤ n³ − n² − 16n + 58, with equality exactly for K₂,₃ with n−5 leaves attached to a single degree-two core vertex. The original conjecture asked for n ≥ 10.

- [Paper PDF](paper.pdf) · [TeX source](paper.tex) · [Priority and prior work](PRIORITY.md)
- [Lean 4 source archive](bicyclic_spi.zip) · [Python verifier](verify_bicyclic_spi.py)
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/alex-gutman-bicyclic-spi-lean.yml) · [Release (created after CI succeeds)](https://github.com/vexpaer/justsomepaper/releases/tag/alex-gutman-bicyclic-spi-v1.0.0)

Lean 4.36.0, no Mathlib. Gemini reports a clean 20/20 build and standard kernel axioms only. The archive contains nine Lean source files, including BicyclicSPI/Main.lean with the unconditional theorems `BicyclicSPI.bicyclic_spi_max_all_n_ge_5` and `BicyclicSPI.conjecture_4_1_alex_gutman_heidari_rostami`. Repository CI builds and audits these declarations; CI status is separate from the reported local build.

```sh
unzip bicyclic_spi.zip
cd bicyclic_spi
lake build
```

AI-assisted research by Vexpaer & many AI. See the original conjecture and prior work credited in PRIORITY.md.

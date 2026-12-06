# Dilcher–Ulas Conjecture 2 — complete Lean formalization

Vexpaer & many AI. **Mathematical result: prior direct consequence; Lean priority: provisional first.** See [priority audit](PRIORITY.md). This is distinct from Conjecture 1.

The two main declarations in `DilcherUlasC2/Main.lean` are `DilcherUlasC2.dilcher_ulas_conjecture_2` and `DilcherUlasC2.dilcher_ulas_conjecture_2_strict_mono`. The first proves positivity, adjacent strict increase and final equality for all natural k>=1 and nu>=0; the second proves strict increase for arbitrary pairs in the relevant subinterval. The imported project defines the integer binomial sum directly. Gemini reports Lean 4.36.0, no Mathlib, 14/14 build jobs, zero sorry and standard core axioms only. Repository CI replay is separate.

- [Original Lean ZIP](original.zip) (includes all sources, original README, PDF, TeX and verifier)
- [Original manuscript PDF](paper/manuscript.pdf) and [TeX](paper/manuscript.tex); historical manuscript is preserved, priority claims superseded by this audit.
- [Python verifier](verify.py)
- [CI and automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/dilcher-ulas-sparse-poly-conjecture2-lean.yml)

Build: extract original.zip in a clean directory, then run `lake build` using the included lean-toolchain. No Mathlib dependency.

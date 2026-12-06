# Claesson–Kitaev–de Mier Conjecture 13

**Author:** Ximing Wang.

Provisional first complete proof and first located Lean formalization of the fixed-point enumeration of the beta(0,1)-tree involution. For n ≥ 2 the count is 2^(m−1) C_m, m = floor(n/2).

- [Original manuscript TeX](manuscript.tex)
- [Unmodified source ZIP](beta01_fixed_points.zip) — includes manuscript PDF, TeX, all six Lean files, Lake configuration, original README and Python verifier.
- [Python verifier](verify.py)
- [Priority and attribution](PRIORITY.md)
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/claesson-kitaev-demier-beta01-fixed-points-lean.yml)

Source reports pure Lean 4.36.0, 7,901 lines, 219 theorems, zero sorry, core axioms only. The top-level theorem is `Beta01.claesson_kitaev_demier_conjecture_13`. CI independently builds and audits the exact ZIP.

Reproduce: unzip beta01_fixed_points.zip, cd beta01_fixed_points, lake build, python3 verify.py.

Source ZIP SHA-256: `af79df8d88ae03c73f2e39663d1a6c0463976ce45b51383f9821edb2463facbd`.

AI-assisted research. Mathematical priority is provisional. Original source attribution is preserved.

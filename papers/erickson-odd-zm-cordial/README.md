# The odd-modulus case of the Erickson et al. friendship-cordiality conjecture

**Status:** 🟡 Provisional first proof of the odd-modulus branch of Conjecture 7.2; 🟡 provisional first public Lean formalization.
**Scope:** for every odd integer m ≥ 1 and every n ≥ 1, the friendship graph F_n is Z_m-cordial. The even-modulus branch remains open.

## Main theorem

Every odd m ≥ 1 and every n ≥ 1 satisfy: F_n is Z_m-cordial.

The Lean theorem is `EricksonOdd.erickson_conjecture_7_2_odd`.

## Exact conjecture and prior work

Erickson et al., Conjecture 7.2, states that F_n is Z_m-cordial except when m,n are both even, m divides 3n, and 4 does not divide n. Equivalently, the obstruction has m = 3n/d for a positive odd divisor d of 3n.

The original paper already:
- proves the case of odd m with 3 dividing m;
- establishes a period-m reduction and covers the lower range 1 ≤ n ≤ floor(2m/3) − 1, apart from (m,n) = (11,4), which is supplied by a finite witness here;
- records known all-n results for m = 5 and m = 7;
- outlines an additional upper-range construction for m ≡ 1 (mod 8) in §13.

These cases are credited. The present work proves the full odd-modulus branch and gives uniform closed-form constructions for m = 6s + 1 (s ≥ 3) and m = 6s + 5 (s ≥ 8), together with finite witnesses for the remaining bounded parameters. The two families overlap the prior m ≡ 1 (mod 8) construction when s ≡ 0 (mod 4) and s ≡ 2 (mod 4), respectively; these overlaps are retained for uniformity and formal verification, not claimed as first proofs for those individual moduli. The finite witnesses for m = 5, 7, 17, and 41 likewise overlap prior results.

Gallian's 29th-edition Dynamic Survey of Graph Labeling (November 6, 2026, §3.7, p. 106) still records the general conjecture. A targeted literature and public GitHub search found no later complete odd-modulus proof or public Lean implementation. The priority assessment remains provisional.

## Lean and computational verification

- Lean 4.36.0, pure Init only; no Mathlib.
- 13 library modules plus the root aggregator; 15 .lean files including lakefile.lean.
- 6,631 Lean lines; 334 declarations.
- 0 sorry, 0 admit, 0 native_decide, 0 custom axiom declarations.
- Submitted lake build report: 30/30 jobs, 0 errors, 0 warnings. Repository CI replays the build and audits the main theorem's dependencies, allowing only [propext, Classical.choice, Quot.sound].
- The independent zero-dependency Python verifier was run and returned ALL_PASS across 5,886 instances.

## Reproduce locally

    unzip -q r114_lean_src.zip
    cp Audit.lean r114_lean/Audit.lean
    cd r114_lean
    lake build
    lake env lean Audit.lean
    cd ..
    python3 verify_erickson_odd.py

The GitHub Actions workflow repeats the Lean build, proof-hole scan, theorem axiom audit, Python checks, and LaTeX compilation. A v1.0.0 release is published only after the workflow passes on main; it includes the compiled PDF and a paper-only source ZIP.

## Sources

- Original paper: [arXiv:2211.10044](https://arxiv.org/abs/2211.10044), *Klein Cordial Trees and Odd Cyclic Cordial Friendship Graphs*, [DOI: 10.1016/j.disc.2023.113488](https://doi.org/10.1016/j.disc.2023.113488).
- Gallian, [*A Dynamic Survey of Graph Labeling*, 29th edition (2026), §3.7, p. 106](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
- Original archive: [Drive folder, Round 114](https://drive.google.com/drive/folders/1xlcd0X6CqRJa2geOGT7eza_HOw-eOFdm).

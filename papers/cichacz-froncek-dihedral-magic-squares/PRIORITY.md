# Priority audit (2026-12-07)

Proof: provisional first complete solution of Problems 1.3 and 1.4 and strengthening to identity-constant linear magic squares for all even n ≥ 4. Ordinary semi-magic existence is prior, as are the n ≡ 0 mod 4 cases. Sources: https://arxiv.org/abs/2602.20774 ; https://doi.org/10.61091/um128-13 ; https://arxiv.org/html/2605.13393v1 ; https://doi.org/10.61091/um129-22 .

Lean: provisional first formalization of the full results. GitHub searches for problem_1_3_lsms, DihedralMagic, 2602.20774, and 2605.13393 revealed no equivalent formalization. The formal-papers-2026 DihedralMagic module concerns panmagic permutations, not group-valued bijective squares. Supplied Lean build accepted (Lean 4.36.0, 20/20 jobs, 0 sorry, core axioms only); source inspected for actual theorem statements, no independent Lean rebuild performed during intake. Python verifier actually ran successfully for n=2 and all even n=4..50. See CI for repository replay.

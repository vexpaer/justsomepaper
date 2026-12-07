# MO 518117 — Parity codes and even-modulus collapse

## Priority (2026-12-08)
Mathematical priority: **not first** for the original question. [MO 518117](https://mathoverflow.net/questions/518117/minimum-distance-and-griesmer-bound-of-9-4-binary-linear-codes-from-x-t1), posted by Shahd Yousif, already contains Shahrooz Janbaz's parity-homomorphism observation. [siddsg7's proof, December 2, 2026](https://gist.github.com/siddsg7/90d0501cc82f577ba62b2cf7fbd87d60) gives the exact even-modulus distance (1 or 2), odd carry law, 9,960 optimal parity blocks and a stronger theorem: every sufficiently large odd modulus admits distance 4, via polynomial equidistribution. The supplied December 7 manuscript is not a first solution.

Lean priority: provisional first publicly located artifact of the **specific scope below**; exact MO number, title, GitHub code and Left to Solve repository searches found no earlier equivalent Lean artifact. This is independent formalization, not formalization of the entire December 2 proof.

## Scope
The supplied Lean 4.36.0 project defines the actual systematic code and modular recurrence. It proves the universal distance bound and exact criterion, exact even distances for both layouts, periodic obstruction and explicit short-period witnesses, reversibility, odd carry law, arithmetic scaling and infinite explicit odd families, and exhaustive exceptions 9, 15, 17, 25. Main declaration: MO518117.mo518117_complete_resolution; additional results in individual modules. The general eventual odd-modulus existence/equidistribution theorem is not formalized. The 9,960 count and broad finite experiment are in the Python verifier, not claimed Lean-verified. Finite orbit size alone does not prove failure or independence of parity windows; original manuscript heuristics are not theorems.

Gemini reports 16/16 jobs passed, 0 sorry, no Mathlib, standard core axioms. Accepted as reported; CI replay separately tracked.

## Reproduction
`unzip MO518117_Lean_Source.zip && cd mo518117 && lake build`
`python3 verify_mo518117.py` (run from this directory).

Original source archive retained unmodified. [Original research package](https://drive.google.com/drive/folders/1fYbms7TpOWvmQHJ9mxJiKyKZ3Bs8Gzi1). Prior mathematical proof credited above.

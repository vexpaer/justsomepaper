# MO 513798 — Line-arrangement parity (Lean-only)

Imported from the Left to Solve research package, round 69 (2026-12-08). Source problem: https://mathoverflow.net/questions/513798.

**Mathematical priority: no.** The November 16, 2026 ProofXiv paper [Simple polygons whose sides lie on n lines: a parity obstruction and constructions](https://proofxiv.org/papers/7ed7ffd5-e99a-4381-a4d8-df4feff145dd) proves the same general parity invariant and a stronger upper bound. Its signed Lean run certifies four finite existence constructions, not the general parity obstruction.

**Lean priority: provisional first for the scoped general parity theorem.** Targeted GitHub searches for MO 513798 and mo_513798_cycle_parity found no earlier equivalent general artifact. [Left to Solve](https://lefttosolve.com/p/mo-513798) reports a submitted statement, not an accepted general proof. The supplied Lean 4.36.0 project reports 24/24 jobs, 0 sorry, 434 declarations and 10,825 lines; repository CI will independently replay it.

## Scope

- `mo_513798_cycle_parity`: for every odd n and reduced word of the reverse permutation, directed orbit count modulo 4 equals m(m+1) modulo 4.
- `mo_513798_no_simple_gon_mod8`: orbitCount differs from 2 for n >= 7 congruent to 1 or 7 mod 8.
- `mo_513798_euclidean_no_simple_gon`: no SimplePolygon in the supplied ordered-field model, which assumes nonvertical lines with ordered distinct slopes and distinct intersection x-coordinates. Coordinate normalization from arbitrary real arrangements is not formalized here. The full maximum-size classification is not claimed.

Run `cd lean && lake build`. [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mo513798-line-arrangement-parity-lean.yml); release is gated on build and axiom audit.

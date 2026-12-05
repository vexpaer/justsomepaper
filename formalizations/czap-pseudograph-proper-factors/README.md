# Czap (2026) — proper even and odd factors of pseudographs

Independent Lean 4 formalization by Vexpaer & many AI (Gemini Research). **Mathematics: prior; Lean priority: provisional.** Czap's Problems 5.1–5.2 are direct specializations of the classical Lovász parity (g,f)-factor theorem. No first mathematical proof is claimed. See [PRIORITY.md](PRIORITY.md).

The source manuscript and verifier are retained as supplied. Their title and novelty wording are historical source wording, superseded by the priority assessment here. The main theorems quantify over arbitrary finite pseudographs, including loops and parallel edges. The formalized proof also includes Tutte's 1-factor theorem and the parity-factor equivalence, with no Mathlib dependency. Tutte's theorem already exists in Mathlib.

Gemini reports Lean 4.36.0, 4,415 lines, 99 theorems, 14/14 build jobs passing, zero sorry and only core axioms. The actual ZIP was inspected for the main theorem signatures; collection CI independently replays the package and audits the named results. Python checks are supplementary.

```sh
unzip czap_pseudograph_factors_lean4.zip
lake build
lake env lean Audit.lean
python3 verify_czap_factors.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/czap-pseudograph-proper-factors-lean.yml) · release tag `czap-pseudograph-proper-factors-v1.0.0` (published only after CI succeeds).

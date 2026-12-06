# Lucchini — Generalized generating graphs, Questions 4.3 and 5.1

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Provisional first complete affirmative answers to both questions in [Lucchini, Ars Combinatoria 169 (2026), 45–65](https://doi.org/10.61091/ars169-03), published November 28, 2026.

- Q4.3: for every prime p and positive t, an explicit class-two finite p-group has precisely t non-isolated connected components.
- Q5.1: for each positive t, an explicit finite 2-group has connected non-isolated graph of diameter exactly t (cyclic group for t=1).
- Mathematical and Lean priority are separately provisional; see [PRIORITY.md](PRIORITY.md).
- Full supplied manuscript (PDF and TeX), Python verifier and all Lean sources: [Lucchini_Generating_Graph_Complete.zip](Lucchini_Generating_Graph_Complete.zip).
- Lean toolchain: 4.36.0, no Mathlib. Gemini reports 14/14 build jobs, 0 sorry. CI will independently check the bundle.

## Reproduce

```sh
unzip Lucchini_Generating_Graph_Complete.zip -d /tmp/lucchini
cd /tmp/lucchini/lean_project
lake clean
lake build
```

Entry points: `LucchiniGenGraph/Main.lean`, `lucchini_question_4_3` and `lucchini_question_5_1`.
The ZIP is preserved byte-for-byte from the supplied Drive package. AI-assisted research by Vexpaer & many AI.

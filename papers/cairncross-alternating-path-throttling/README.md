# Alternating Path Throttling Conjecture (Cairncross et al., 2022)

**Author:** Ximing Wang.

Provisional first complete proof of Conjecture 4.11, strengthened to every fixed-time bound. The proof reverses forcing schedules on suffixes at through-vertices and inducts on the through-vertex count. Transpose invariance is prior work; see [PRIORITY.md](PRIORITY.md).

- [Manuscript PDF](manuscript.pdf), [TeX](manuscript.tex), [original Lean project ZIP](AlternatingPathThrottling_Lean4_v4.36.0.zip), [Python verifier](verify.py).
- Gemini reports 16/16 Lean 4.36.0 jobs, zero sorry/admit/custom axioms. Main theorems: `AlternatingPathThrottling.MainTheorem.alternating_path_conjecture` and `alternating_path_conjecture_fixed_time`.

Reproduce: unzip the original ZIP, enter its AlternatingPathThrottling directory, run `lake build`. [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/cairncross-alternating-path-throttling-lean.yml) builds and audits the headline theorems and publishes a release after success. Both priority assessments are provisional.

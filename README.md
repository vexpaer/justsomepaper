# Palomar snapshots for five OEIS formalizations

This isolated Apache-2.0 branch packages five separate results from the pinned [justsomepaper archive](https://github.com/vexpaer/justsomepaper/tree/6df23342c82bdd951b7aac47bfe9c5fc50e897bf). It does not relicense other projects or modify the research branch. Each project has its own independent Challenge, Solution, manifest, precise scope, attribution and comparator configuration.

Register the projects separately, using repository-relative project directories `oeis-326602`, `oeis-371798`, `oeis-375948`, `oeis-379458`, and `oeis-383410`. For each directory use its `comparator.json`. Local Lean 4.35 builds are distinct from Palomar's mandatory comparative preflight and are not registry acceptance. The guarded workflow runs a full pinned Palomar preflight only after the maintainer has authorized it.

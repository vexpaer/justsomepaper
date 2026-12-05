# MO 469031 — Isbell duality for monoids

Independent Lean 4 formalization by Vexpaer & many AI. **Mathematics: prior / scoped; Lean priority: provisional.** See [PRIORITY.md](PRIORITY.md). The source manuscript's complete-resolution and novelty language is superseded by the priority assessment. The general MO question is not claimed solved.

The source ZIP contains a pure Lean 4.36.0 project (six Lean files, 1,452 reported lines, 36 theorems), including monoid property recovery, self-dual ideals, torsionlessness and the S2 algebra classification. Gemini reports a clean build, zero sorry and only standard axioms. The collection CI independently builds and audits three master theorems.

```sh
unzip MO469031_Lean_Source.zip
cd mo469031
lake build
python3 verify_mo469031.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mo469031-isbell-duality-monoids-lean.yml) · Release tag `mo469031-isbell-duality-monoids-v1.0.0` (CI-triggered after verification).

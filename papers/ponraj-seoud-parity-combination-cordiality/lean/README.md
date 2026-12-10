# Lean 4 source package

The original source archive is `ParityCombCordial_Lean4.zip`. It contains the five-module Lean 4.36.0, Init-only project.

Build:

```bash
unzip -q ParityCombCordial_Lean4.zip -d src
cd src
lean --version
lake build
lake env lean ParityCombCordial.lean
```

The root module audits the axiom dependencies of the four main theorem statements. The supplied source README reports 12/12 successful build jobs, zero warnings, zero `sorry`, zero `native_decide`, and no custom axioms.

Scope: the formalization covers the two original conjectures. The supplementary exact maxima at the exceptional orders (n=3) and (n=7) are not separate Lean theorems.

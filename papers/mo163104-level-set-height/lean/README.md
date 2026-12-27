# Lean source archive

MO163104Lean.zip is the source archive supplied with the submission. It extracts to MO163104Lean/ and contains:

- lean-toolchain: leanprover/lean4:v4.36.0
- lakefile.toml and lake-manifest.json
- six core Lean modules plus the root module under MO163104Lean/
- the original project README and top-level axiom-audit module

Build and inspect:

~~~bash
unzip -q MO163104Lean.zip
cd MO163104Lean
lake build
lake env lean MO163104Lean/Main.lean
~~~

The formalization assumes an abstract ArchimedeanOrderedField and a supplied dominant eigenpair. It does not include a concrete real-number instance or formalize the real symmetric spectral theorem.

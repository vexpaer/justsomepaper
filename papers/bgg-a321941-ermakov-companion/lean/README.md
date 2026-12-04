# Lean source package

`source-package.zip` is the original supplied ZIP, preserved byte-for-byte. It contains the complete self-contained Lean 4.36.0 project (`BGG.lean`, seven `BGG/*.lean` modules, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`), the source manuscript, and the independent Python verifier.

The CI workflow extracts this archive into a clean runner, runs `lake clean && lake build`, audits the four main declaration axioms against Lean's core allowlist, and runs `python3 verify.py`.

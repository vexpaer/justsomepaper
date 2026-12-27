# Lean source archive

This directory preserves the supplied `txgraffiti_3_lean.tar.gz` byte-for-byte. Extract it and build the contained Lake project:

```bash
tar -xzf txgraffiti_3_lean.tar.gz
cd txgraffiti_3_lean
lake build
lake env lean TxGraffiti3/Main.lean
```

Toolchain: `leanprover/lean4:v4.36.0`. The project is Init-only and has no Mathlib dependency.

# Unbounded Roman domination gaps in generalized Blanuša snarks

**Author:** Ximing Wang.

For every odd i ≥ 3 and k ≥ 9, the independent [k]-Roman domination number of B_i^1 exceeds the unrestricted number by at least floor((k−7)/2). The earlier public disproof gives B_1^1, k=21 only; the family theorem and unbounded gap are the provisional novel contribution. Pereira's domination bound and Luiz–Vieira's lower-bound framework are credited.

## Priority and verification

[Priority review](PRIORITY.md) · [Revised manuscript](paper.tex) · [Original submitted ZIP](blanusa_roman_disproof.zip). Original ZIP is preserved byte-for-byte (including original manuscript, PDF, Lean source, verifier and README); the revised manuscript supersedes any original priority claim. Original SHA-256: `addeceebcaa7bdc44e0ec126cf5585b27ef133022920b91552e2c727bfdc2c32`.

Pure Lean 4.36.0, reported successful by the source package; CI independently builds and audits the strengthening. Python verifier independently passed before import. The release is gated on verification and includes the revised manuscript and original ZIP. The original manuscript's historical claims and finite computational observations are not independently certified by the main Lean theorem.

O.W.L.: 🐈 **P**, 46/100 (provisional, scoped to the strengthening).

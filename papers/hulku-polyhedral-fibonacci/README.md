# Complete Resolution and Lean 4 Formalization of Conjecture 2.9 of Hulku, Gulliver, and Deveci

**Author:** Ximing Wang (with AI assistance: Gemini, Lean 4.36.0, Python 3). Dated 2026-12-08.

## Result
For the complex reduced 3-Fibonacci sequences in the three polyhedral group families (n,2,2), (2,n,2), (2,2,n), all three parts of Conjecture 2.9 are addressed: prime-power period lifting, CRT/LCM decomposition, and divisibility by eight. Table 1's entry for (2,2,27) is corrected from 336 to 2592.

## Priority
Original paper: Sakine Hulku, T. Aaron Gulliver, Ömür Deveci, *Sequences from the reduced Fibonacci polynomials and their applications*, Utilitas Mathematica 129 (2026), 231–249, published online 2026-12-04. [DOI](https://doi.org/10.61091/um129-12) · [Original PDF](https://combinatorialpress.com/article/um/volume-129/sequences-from-the-reduced-fibonacci-polynomials-and-their-applications.pdf), pp. 243–244. The original states the three claims as Conjecture 2.9. Searches for the DOI, title, authors and PolyhedralFib in public literature and GitHub (including DeepMind formal-conjectures) found no earlier complete solution or Lean formalization as of 2026-12-09. Mathematical priority is provisional; Lean priority is first within the searched corpus.

## Artifacts and verification
- [Manuscript PDF](hulku_polyhedral_fibonacci_resolution.pdf)
- [Complete reproducibility ZIP](round95_hulku_polyhedral_fibonacci.zip): includes LaTeX source, PDF, standalone Python verifier, and complete Lean project (8 Lean files, 3177 lines).
- Top-level theorems: `PolyhedralFib.main_conjecture_2_9_i`, `PolyhedralFib.main_conjecture_2_9_ii`, `PolyhedralFib.main_conjecture_2_9_iii`.
- Gemini reports a successful end-to-end build in Lean 4.36.0, Init-only, without sorry/admit or non-core axioms; independent CI is configured. The supplied Python verifier was independently run and all five suites passed. These finite tests supplement the mathematical proofs.

```sh
unzip round95_hulku_polyhedral_fibonacci.zip
cd round95_hulku_polyhedral_fibonacci
lake build
lake env lean PolyhedralFib/MainTheorem.lean
cd ..
python3 output/verify_polyhedral_fib.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/hulku-polyhedral-fibonacci-lean.yml) · [Release v1.0.0 (after CI)](https://github.com/vexpaer/justsomepaper/releases/tag/hulku-polyhedral-fibonacci-v1.0.0)

# Francis–Rajendraprasad Cartesian product domatic conjectures

**Author:** Ximing Wang.

**Priority: provisional for the explicit infinite families; not novel for the base counterexample. Lean: provisional first formalization, build reported by Gemini (Lean 4.36.0).**

Original problem: Francis and Rajendraprasad, [arXiv:2103.10713](https://arxiv.org/abs/2103.10713), [published paper](https://doi.org/10.1007/s40840-023-01504-3), Conjectures 6.1, 6.2 and intermediate variant.

## Scope and priority

- The original preprint's Corollary 4.6 already gives d(K₃^□4)=9; d(K₃□K₃)=3 by elementary row/column domination. The r=1 disproof of 6.2 is therefore a direct consequence of prior work, not claimed as new.
- For G_r=(K₃□K₃)[K_r], d(G_r)=3r and d(G_r□G_r)=9r for r≥1. The upper bound follows from Francis–Rajendraprasad Theorem 3.1; the lower bound is the explicit lifted syndrome coloring.
- For H_r=G_r□K₂ and r≥4, d(H_r)=d_t(H_r)=3r and d_t(G_r□H_r)≥9r. This refutes all three proposed bounds, giving ratio **at least** 3 and additive gap **at least** 3r−1. Exact total domatic number of the product is not established. No earlier publication of these particular parameterized blow-up/prism families or Lean formalization was located in public literature and GitHub searches as of 2026-12-03. Priority remains provisional.
- The supplied manuscript and ZIP are preserved byte-for-byte. The original TeX has the correct syndrome increment and uses the published upper bound, unlike the online Google Doc. Wording of “exact ratio” for the prism product is stronger than the proof. Lean proves the factor bounds and existence of explicit colorings, not the matching upper bound on the self-product; this does not affect the conjecture refutations.
- Gemini reports lake build 8/8, zero sorry and standard axioms. Independent Python checks r=1,2,3,4 passed during intake; they check constructions and do not independently prove every extremal bound. CI audits the three disproof theorems.

## Reproduce

```sh
lake build
python3 verify.py
```

Original artifacts: [PDF](manuscript.pdf), [TeX](manuscript.tex), [complete original archive](CartesianDomaticDisproof_Lean4_v4.36.0.zip). Source files are also available unpacked. Release is gated on CI.

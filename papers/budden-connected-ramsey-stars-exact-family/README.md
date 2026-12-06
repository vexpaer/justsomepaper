# Exact connected Ramsey numbers for the star family (3,3,n)

**Author:** Ximing Wang.

**Novelty scope:** provisional first proof and Lean formalization of the exact all-n formula, not the first refutation of Budden et al. Conjecture 4.1. See [PRIORITY.md](PRIORITY.md) for the earlier stronger disproof and formalization.

For every integer n >= 4, r_c(K_{1,3},K_{1,3},K_{1,n}) = n+4 < n+5 = r(K_{1,3},K_{1,3},K_{1,n}). The new contribution is the matching uniform construction and exact value for the infinite family. The original manuscript is preserved with its original title; the novelty notice controls interpretation.

## Reproduce

```sh
python3 verify_connected_ramsey.py
unzip connected_ramsey_lean4.zip -d lean
cd lean
lake build
lake env lean ConnectedRamsey/Main.lean
```

Lean 4.36.0, no Mathlib; supplied build reported 18/18 jobs. The main exact-family theorem is `ConnectedRamsey.exact_connected_ramsey_3_3_n`. CI separately checks build and axioms.

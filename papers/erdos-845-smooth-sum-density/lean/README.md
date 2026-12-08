# Erdős Problem #845 — Lean 4 Formalization

Pure **Lean 4.33.1** formalization (zero external dependencies, zero `Mathlib`, zero `sorry`, zero `admit`, zero `native_decide`) of the arithmetic and combinatorial core of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds for Erdős Problem #845* (`papers/erdos-845-smooth-sum-density/paper.tex`).

## Theorem-to-Lean 1-to-1 Map

| Paper Result | Lean 4 Declaration | File |
|---|---|---|
| §2 Canonical least representative `m_x(r)` & `< p x` bound | `Erdos845.canonicalRep_valid`, `Erdos845.canonicalRep_mem_bounds` | `Erdos845/Canonical.lean` |
| §2 Minimality of `m_x(r)` in residue class `mod s_0` | `Erdos845.canonicalVal_le_of_comb` | `Erdos845/Canonical.lean` |
| §2 Exact representability criterion (`m_x(n) ≤ n`) | `Erdos845.exists_pqRep_ge_iff` | `Erdos845/Canonical.lean` |
| §2 Existence & characterization of `M_{p,q}(n)` | `Erdos845.maxLeastTerm`, `Erdos845.maxLeastTerm_spec` | `Erdos845/Canonical.lean` |
| **Theorem 2 (`thm:uniform`, §5)** — Uniform ratio `< P` for all coprime `p, q ≥ 2` | `Erdos845.thm_uniform` | `Erdos845/UniformBound.lean` |
| **Corollary 2a** — Universal strict ratio `< 4` for distinct `3`-smooth summands | `Erdos845.thm_uniform_3smooth` | `Erdos845/UniformBound.lean` |
| **Corollary 2b** — Universal strict ratio `< 2p` for distinct `2^i p^j` summands (odd `p ≥ 3`) | `Erdos845.thm_uniform_odd_p` | `Erdos845/UniformBound.lean` |
| §6 Finite seed certificates (kernel-verified `decide`, no `native_decide`) | `Erdos845.total_smooth_le_A_lt_n0`, `Erdos845.cutoff_sound`, `Erdos845.seed_ratio_sound`, `Erdos845.high_ratio_sound` | `Erdos845/SeedCert.lean` |
| **Theorem 3 (`thm:alex`, §6)** — Alexeev's infinite family exact ratio `59049 / 16384` & `M_{3,2}(n_t) = 2^t · 19683` for all `t : Nat` | `Erdos845.thm_alexeev_exact_ratio` (`alexeev_upper_rep`, `alexeev_maxLeastTerm`, `alexeev_no_smaller_ratio`) | `Erdos845/AlexeevFamily.lean` |

## Scope Boundary

This Lean 4 package completely formalizes **Section 2**, **Theorem 2 (`thm:uniform`)** (with both corollaries), and **Theorem 3 (`thm:alex`)** (the full infinite parity-descent proof for all $t \ge 0$, upgrading the earlier finite-window seed check `Snug845Seed.lean` into a complete end-to-end proof).

The analytic and probabilistic results — **Theorem 1 (`thm:transition`, density transition)** using Hoeffding/Azuma martingale concentration and irrational-rotation equidistribution, as well as the v1.2–v1.11 analytic supplements — remain outside this pure Lean 4 package.

## Build & Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

All modules build with **0 errors**, **0 warnings**, **0 `sorry`**, and `#print axioms` reports only standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or a subset thereof).

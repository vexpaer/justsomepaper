# Erdős Problem #845 — Lean 4 Formalization

Pure **Lean 4.33.1** formalization (zero external dependencies, zero `Mathlib`, zero `sorry`, zero `admit`, zero `native_decide`) of the arithmetic and combinatorial core of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds for Erdős Problem #845* (`papers/erdos-845-smooth-sum-density/paper.tex`), upgraded to include the complete infinite parity-descent proof of the **v1.3.0 extremal family** (`extremal.tex`, spread `8192 / 2187`) and the exact threshold-ordering / knot-disjointness core of **v1.5.0** (`stronger-density-obstruction.tex`).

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
| **v1.3.0 (`extremal.tex` §2)** — Kernel-verified finite seed certificates (5 conditions: sum `< n_0`, cutoff mod `2^64` in 119 nodes, 3-adic row-carry propagation `ucLoop` soundness `buildRows_sound`, 141 lower + 90 upper windows mod `3^40`) | `Erdos845.ext_total_smooth_le_A_lt_n0`, `Erdos845.ext_cutoff_sound`, `Erdos845.buildRows_sound`, `Erdos845.ext_lower_ratio_sound`, `Erdos845.ext_upper_ratio_sound` | `Erdos845/ExtremalSeedCert.lean` |
| **v1.3.0 (`extremal.tex` Theorem 1 / `thm:main`)** — Complete infinite parity-descent proof that `nSeqExt t` has exact optimal spread `8192 / 2187` and `M_{3,2}(nSeqExt t) ≤ 2^t · AExt` for ALL `t : Nat` | `Erdos845.thm_extremal_exact_ratio` (`extremal_upper_rep`, `extremal_maxLeastTerm_le`, `extremal_no_smaller_ratio`) | `Erdos845/ExtremalFamily.lean` |
| **v1.5.0 (`stronger-density-obstruction.tex`)** — Exact rational threshold ordering (`59049/16384 < 8192/2187 < 3^46/2^71 < 2^21/3^12 < 4`) and knot disjointness at `C = 18/5` (`25 w_1 ≠ 144 w_2`) | `Erdos845.thm_threshold_ordering`, `Erdos845.thm_knot_disjointness_18_5` | `Erdos845/ExtremalFamily.lean` |

## Scope Boundary

This Lean 4 package (7 library modules, 6,176 lines, 182 theorems/lemmas, 26 axiom-audited headline declarations) completely formalizes **Section 2**, **Theorem 2 (`thm:uniform`)** (with both corollaries), **Theorem 3 (`thm:alex`)**, **v1.3.0 `extremal.tex` Theorem 1 (`thm:main`)** (both the 5 finite seed conditions and the full infinite parity-descent proof for all $t \ge 0$), and the v1.5.0 exact threshold ordering and knot-disjointness core.

The analytic and probabilistic results — **Theorem 1 (`thm:transition`, density transition)** using Hoeffding/Azuma martingale concentration and irrational-rotation equidistribution, as well as the v1.2/v1.4–v1.12 analytic density-profile and large-modulus residue-cylinder replays — remain in the manuscript and Python verification suite.

## Build & Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

All 10 build jobs complete with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and `#print axioms` reports only standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or a subset thereof; `thm_threshold_ordering` is axiom-free).

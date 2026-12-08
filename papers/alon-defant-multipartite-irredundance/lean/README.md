# Lean 4 Formalization: Upper Irredundance in Products of Complete Multipartite Graphs

Pure Lean 4 (`v4.33.1`, zero external dependencies / zero Mathlib) formalization of the core irredundance theorems of **Alon–Defant Conjecture 1.2** for arbitrary finite direct products of complete multipartite graphs with arbitrary unequal positive part sizes.

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (`lakefile.toml`, zero external dependencies)
- **Build**: `lake clean && lake build` — **0 errors, 0 warnings, 0 `sorry`, 0 `admit`** (full log in [`lake_build.log`](lake_build.log))
- **Axiom Audit**: `lake env lean Audit.lean` — all main theorems and core lemmas depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (no custom axioms, no `native_decide`)
- **Scale**: 5,429 lines across 9 Lean files, 206 proved theorem declarations

## 1-to-1 Paper-to-Lean Theorem Map

| Paper Result (`paper.tex` / `proof.md`) | Lean 4 Declaration | Module | Status |
| --- | --- | --- | --- |
| **Theorem 1 (Part 1) / Alon–Defant Conjecture 1.2**: For every finite direct product $G = \prod_{i=1}^d K_{n_{i,1},\dots,n_{i,t_i}}$ (arbitrary unequal positive part sizes), $\mathrm{IR}(G) = \Gamma(G) = \alpha(G)$ (every irredundant set $S$ has $\|S\| \le \|I\|$ for some independent set $I$) | `AlonDefant.alon_defant_conjecture_1_2` | `AlonDefant/MainTheorem.lean` | Proved (0 `sorry`) |
| **Theorem 1 (Part 2) / Strict Replacement**: If $d \ge 3$ and every factor has $t_i \ge 3$ parts, every non-independent irredundant set $S$ satisfies $\|S\| < \|I\|$ for some independent set $I$ | `AlonDefant.strict_replacement` | `AlonDefant/MainTheorem.lean` | Proved (0 `sorry`) |
| **Section 7 / Vertex-Deletion Robustness**: If $d \ge 3$, every $t_i \ge 3$, and $\|Z\| \le 2^{\lceil d/2 \rceil} - 2$, then $\mathrm{IR}(G - Z) = \Gamma(G - Z) = \alpha(G - Z)$ | `AlonDefant.vertex_deletion_robustness` | `AlonDefant/MainTheorem.lean` | Proved (0 `sorry`) |
| **Section 2 / Orthogonality–Quotient Rank Bound**: $\|U\| + 2 \operatorname{rank}(L) \le 2^d$ over $\mathbb{Q}^{2^d}$ via the nondegenerate bilinear form $\prod_i (y_i - x_i)$ | `AlonDefant.orthogonality_quotient_bound` | `AlonDefant/TensorRank.lean` | Proved (0 `sorry`) |
| **Section 3 / Rank-Nonincreasing Coordinate Compression**: Compressing a $d$-tuple family along any coordinate $i$ preserves intersectingness, does not decrease total weight, and does not increase tensor rank | `AlonDefant.rank_compress_le` | `AlonDefant/FullCompression.lean` | Proved (0 `sorry`) |
| **Section 3 / Terminating Full Compression**: Iterated compression terminates at a coordinate downset $\mathcal{F}'$ with support downset $D \subseteq \{0,1\}^d$ complement-free and $\|D\| \le \operatorname{rank}(L)$ | `AlonDefant.exists_compressed_downset` | `AlonDefant/FullCompression.lean` | Proved (0 `sorry`) |
| **Section 4 / Complement-Free Downset Completion with Heavy Mask**: Any complement-free downset $D$ of size $< 2^{d-1}$ extends to a complement-free downset $D^*$ of size $2^{d-1}$ containing a new mask $m_h \notin D$ of popcount $\ge \lceil d/2 \rceil$ | `AlonDefant.exists_complete_downset_with_heavy` | `AlonDefant/Completion.lean` | Proved (0 `sorry`) |
| **Section 4 / $K_3 \times K_3$ Pure-Social Exclusion**: No irredundant set of size $\ge 4$ in $K_3 \times K_3$ has zero isolated vertices | `AlonDefant.k3_x_k3_no_4_social` | `AlonDefant/GraphProduct.lean` | Proved (kernel `decide`) |

## Scope Boundary

This Lean 4 package formally verifies the complete core irredundance theorem (Theorem 1, parts 1–2, for arbitrary unequal positive part sizes) and Section 7 vertex-deletion robustness. The exact value formula (§5), mixed open-neighborhood DP (§6 / `mixed-profile.md`), and companion sharp stability manuscript (`stability.tex`, v1.2.0) remain in the mathematical manuscripts and Python replay scripts outside this Lean package.

## Local Reproduction

```bash
lake build
lake env lean Audit.lean
```

# MO 516580 — Infinite vertex-transitive core graph of finite degree

Provisional first explicit finite-degree solution: the infinite connected triangle-free 10-regular Cayley graph on Z with step set {±3,±8,±9,±10,±14} has all endomorphisms of the form n ↦ k ± n. See [priority audit](PRIORITY.md).

- [Manuscript](MO516580_Infinite_VT_Core_Graph.pdf) and [TeX](MO516580_Infinite_VT_Core_Graph.tex)
- [Original Lean source ZIP](MO516580_Lean_Source.zip), including the original README and independent Python verifier.
- Gemini reports 49 theorems, 0 sorry, 15/15 build jobs on Lean 4.36.0, no Mathlib. CI replay configured; release is gated on successful CI.

To reproduce: unzip the archive, cd mo516580, run lake clean, lake build, .lake/build/bin/mo516580 and python3 verify_mo516580.py.

MathOverflow 516580: Infinite Vertex-Transitive Core Graphs of Finite Degree
Complete mathematical resolution and 100% verbatim pure Lean 4.36.0 formalization (zero Mathlib) of MathOverflow 516580 ("Infinite vertex-transitive core graphs of finite degree", asked by bof on October 31, 2026).
Main Results (Answer: YES)
Explicit 10-Regular Infinite Vertex-Transitive Core Graph $G_{10}$: The Cayley graph $$G_{10} := \operatorname{Cay}\bigl(\mathbb{Z},; {\pm 3, \pm 8, \pm 9, \pm 10, \pm 14}\bigr)$$ is an infinite, connected, $10$-regular, vertex-transitive, triangle-free core graph (almost rigid graph): every graph endomorphism $f : G_{10} \to G_{10}$ is a graph automorphism.
Exact Endomorphism Monoid $\operatorname{End}(G_{10}) = \operatorname{Aut}(G_{10}) \cong D_\infty$: Every endomorphism $f : \mathbb{Z} \to \mathbb{Z}$ of $G_{10}$ is an affine map $f(n) = k + \varepsilon n$ with $k \in \mathbb{Z}$ and $\varepsilon \in {+1, -1}$. The proof is completely elementary and self-contained:
Local $C_5$-Rigidity: $G_{10}$ is triangle-free and every ordered $2$-path $a - 0 - b$ ($a \neq b \in S_{10}$, all $90$ pairs) extends to a $5$-cycle, forcing every endomorphism $f$ to be locally injective (hence locally bijective) on every $1$-ball $N(v)$.
Exact $5$-Cycle Fiber-Count Invariance: Unique step-by-step lifting gives an injection of the $880$ rooted oriented $5$-cycles at $v$ into those at $f(v)$. By constructive finite-list fiber-count invariance, $f$ preserves the exact number of rooted oriented $5$-cycles starting with each directed edge. Since the five edge-orbits ${\pm 3}, {\pm 8}, {\pm 9}, {\pm 10}, {\pm 14}$ have pairwise distinct counts $(84, 90, 72, 124, 70)$, every step satisfies $f(v + s) - f(v) \in {+s, -s}$.
Three $5$-Cycle Sign Locks: The three $5$-cycles $R_5 = (8, 8, 8, -10, -14)$, $R_1 = (9, 9, 10, -14, -14)$, and $R_3 = (3, 8, 9, -10, -10)$ force all edge signs to coincide and be shift-invariant by $+9$ and $+10$ (hence by $+1 = 10 - 9$), yielding $f(n) = f(0) + \varepsilon n$.
Sharpness Contrasts & Countable Degree:
Necessity of connectedness: Any disconnected union of $\ge 2$ isomorphic copies is never a core (disconnected_copy_not_core).
Failure of local $C_5$-rigidity alone: $\operatorname{Cay}(\mathbb{Z}, {\pm 1, \pm 4})$ is infinite, connected, $4$-regular, vertex-transitive, triangle-free, and locally $C_5$-rigid, yet fails to be a core via $n \mapsto n \bmod 5$ (cayley_Z_1_4_not_core).
Countable degree: Also YES (e.g., the rational unit-distance graph $U(\mathbb{Q}^d)$ for $d \ge 5$, Tyszka 2000 / Zaks 2005).
Repository Structure
File
Lines
Theorems
Contents
MO516580/CoreGraph.lean
331
16
Exact definitions (SimpleGraph, IsEndo, IsAuto, IsCore, IsVertexTransitive, IsFiniteRegular, IsInfinite, IsConnected), sharpness contrasts, constructive fiber_count_invariant
MO516580/CayleyCore.lean
704
32
G10, G10_infinite, G10_connected, G10_regular_10, G10_vertexTransitive, G10_triangleFree, G10_endo_local_inj, countC5_vals, G10_endo_preserves_countC5, sign_lock_R5/R1/R3, G10_isCore, G10_endo_iff_dihedral
MO516580.lean & Main.lean
56
1
Combined mo516580_complete_resolution and #print axioms audit
verify_mo516580.py
—
—
Independent zero-dependency Python 3 verification (5/5 test suites)
Total (Lean)
1,091
49
0 sorry, 0 warnings, zero Mathlib, core axioms only
Verification Instructions
Pure Lean 4.36.0 Build & Axiom Audit
lake clean && lake build && .lake/build/bin/mo516580
Independent Python 3 Verification
python3 verify_mo516580.py


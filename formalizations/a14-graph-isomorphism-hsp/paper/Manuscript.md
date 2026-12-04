# Exact Wreath-Product Involution HSP Reduction, Universal Walk-Spectrum Invariance, and Minimal Obstruction Certificates for Graph Isomorphism

Target Problem: Open Quantum Problem A14 — Graph isomorphism in $\mathsf{BQP}$ (https://openquantumproblems.com/p/A14, status: Sharp · Open).
Scope Classification: Improved / Structural & Native-Discrete Formally Certified Progress (not a complete resolution of the full open problem A14).
Formal Verification: Standalone Init-only Lean 4.36.0 (A14_Graph_Isomorphism_HSP.lean, 674 lines, 39 public theorems, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide) + independent Python 3 verification (verify_A14_graph_isomorphism_hsp.py).

## 1. Problem Statement, Prior Art, and Honest Scope

Official Open Quantum Problem A14 (https://openquantumproblems.com/p/A14) asks:

Does Graph Isomorphism on $n$-vertex graphs admit a uniform polynomial-time bounded-error quantum algorithm ($\mathsf{GI} \in \mathsf{BQP}$)?

### Prior Art and Honest Scope Disclosure

- Classically, Babai (STOC 2016; arXiv:1512.03547) solved Graph Isomorphism in quasipolynomial time $2^{O((\log n)^c)}$.

- On the quantum side, Rigid Graph Isomorphism reduces to the Involution Hidden Subgroup Problem (HSP) over the wreath product $S_n \wr S_2 \le S_{2n}$, while Hallgren–Russell–Ta-Shma, Moore–Russell–Schulman, and Kempe–Shalev established strong Fourier-sampling obstructions for $S_n$; recent 2026 work includes non-abelian semidirect-product HSP algorithms (Morales 2026) and quantum state isomorphism reductions to Graph Isomorphism (Gheorghiu et al. 2026).

What this work establishes: Whether $\mathsf{GI} \in \mathsf{BQP}$ remains open, and we do not claim to resolve full A14. Instead, we provide a completely native-discrete (zero integer-vs-real gap, zero external libraries) standalone Lean 4.36.0 formalization of four foundational algebraic and combinatorial theorems governing the quantum HSP reduction and classical/spectral invariant obstructions for Graph Isomorphism:

- Finite-Graph Automorphism Group & Exact Isomorphism-Coset Bijection (Theorem 1).

- Wreath-Product Group $S_n \wr S_2$ & Exact Rigid-Graph Involution HSP Reduction (Theorem 2).

- Universal Permutation-Invariance of Vertex Degrees and All $k$-Step Walk Traces $\mathrm{Tr}(A_G^k)$ (Theorem 3).

- Minimal Non-Isomorphic Obstruction Certificates & Explicit Rigid 6-Vertex Involution HSP Instance (Theorem 4): (a) the 5-vertex cospectral non-isomorphic pair $C_4 \sqcup K_1$ vs. $K_{1,4}$, (b) the 6-vertex 2-regular 1-WL-blind pair $C_6$ vs. $K_3 \sqcup K_3$ separated by $\mathrm{Tr}(A^3)$, and (c) a purely deductive proof that the 6-vertex graph $R_6$ is strictly rigid ($|\mathrm{Aut}(R_6)| = 1$), instantiating an exact order-2 involution hidden subgroup in $S_6 \wr S_2$ for every $\sigma \in S_6$.

## 2. Theorem 1: Automorphism Subgroups and Exact Isomorphism-Coset Bijection

For any $n \ge 1$, let $\mathrm{Perm}(n) \cong S_n$ be the group of finite bijections on $\mathrm{Fin},n$, and let $\mathrm{Graph}(n)$ be the type of finite simple undirected graphs (adj : Fin n -> Fin n -> Bool, irreflexive and symmetric). Define the left group action $(\pi \cdot G).\mathrm{adj}(u, v) := G.\mathrm{adj}(\pi^{-1}(u), \pi^{-1}(v))$, isomorphism $\mathrm{IsIso}(G_1, G_2, \pi) :\iff \pi \cdot G_1 = G_2$, automorphism $\mathrm{IsAut}(G, \pi) :\iff \pi \cdot G = G$, and rigidity $\mathrm{IsRigid}(G) :\iff \forall \pi,; \mathrm{IsAut}(G, \pi) \to \pi = \mathrm{id}$.

Theorem 1 (Automorphism Subgroup, Coset Bijection, and Rigid Uniqueness). For all $n \ge 1$ and all $G, G_1, G_2 \in \mathrm{Graph}(n)$:

- $\mathrm{Aut}(G)$ is a subgroup of $S_n$ (contains $\mathrm{id}$, closed under composition and inversion).

- (Exact Left-Coset Bijection) If $\sigma \in S_n$ satisfies $\sigma \cdot G_1 = G_2$, then for every $\pi \in S_n$, $$\pi \cdot G_1 = G_2 \iff \sigma^{-1} \pi \in \mathrm{Aut}(G_1).$$

- (Unique Isomorphism for Rigid Graphs) If $G_1$ is rigid, then any two isomorphisms $\sigma, \pi : G_1 \to G_2$ are equal ($\pi = \sigma$).

Formalization: isAut_subgroup, iso_coset_bijection, and rigid_unique_iso in A14_Graph_Isomorphism_HSP.lean.

## 3. Theorem 2: Exact Rigid-Graph Involution HSP Reduction in $S_n \wr S_2$

Define the wreath product $\mathrm{Wreath}(n) = S_n \wr S_2$ as triples $(b, \pi_0, \pi_1) \in \mathrm{Bool} \times S_n \times S_n$ with group multiplication $$(b_1, \pi_0, \pi_1) \cdot (b_2, \sigma_0, \sigma_1) := \begin{cases} (b_2,; \pi_0 \sigma_0,; \pi_1 \sigma_1) & \text{if } b_1 = \mathrm{false}, \ (\neg b_2,; \pi_0 \sigma_1,; \pi_1 \sigma_0) & \text{if } b_1 = \mathrm{true}, \end{cases}$$ acting on graph pairs $(G_1, G_2)$ via $(b, \pi_0, \pi_1) \cdot (G_1, G_2) := (\pi_0 \cdot G_2, \pi_1 \cdot G_1)$ if $b = \mathrm{true}$, and $(\pi_0 \cdot G_1, \pi_1 \cdot G_2)$ if $b = \mathrm{false}$. Define the disjoint-union hiding oracle $f_{G_1, G_2}(w) := w \cdot (G_1, G_2)$ and stabilizer subgroup $H_{G_1, G_2} := {w \in S_n \wr S_2 : w \cdot (G_1, G_2) = (G_1, G_2)}$.

Theorem 2 (Exact Subgroup Hiding and Rigid-Graph Involution HSP Dichotomy). For all $n \ge 1$ and all $G_1, G_2 \in \mathrm{Graph}(n)$:

- $\mathrm{Wreath}(n)$ is a group acting on $\mathrm{Graph}(n) \times \mathrm{Graph}(n)$, and $f_{G_1, G_2}$ hides $H_{G_1, G_2}$: $$f_{G_1, G_2}(w_1) = f_{G_1, G_2}(w_2) \iff w_2^{-1} w_1 \in H_{G_1, G_2}.$$

- (Non-Isomorphic Rigid Case) If $G_1, G_2$ are rigid and $G_1 \not\cong G_2$, then $H_{G_1, G_2} = {1}$ (trivial subgroup).

- (Isomorphic Rigid Case) If $G_1, G_2$ are rigid and $\sigma : G_1 \to G_2$ is an isomorphism, then $$H_{G_1, G_2} = {1,; \tau_\sigma}, \qquad \tau_\sigma := (\mathrm{true},; \sigma^{-1},; \sigma), \qquad \tau_\sigma^2 = 1.$$

Formalization: Wreath.mul_assoc, hspOracle_hides_subgroup, swapInvolution_sq, rigid_hsp_noniso_trivial, and rigid_hsp_iso_involution in A14_Graph_Isomorphism_HSP.lean.

## 4. Theorems 3–4: Universal Walk-Spectrum Invariance and Minimal Certificates

Define vertex degree $\deg_G(u) := \sum_v \mathbf{1}[G.\mathrm{adj}(u, v)]$, the $k$-step walk matrix $\mathrm{walkMat}G(k, u, v) = (A_G^k){uv}$ inductively on $k \in \mathbb{N}$, and the $k$-th spectral moment $\mathrm{walkTrace}G(k) := \sum_u (A_G^k){uu} = \mathrm{Tr}(A_G^k)$.

Theorem 3 (Universal Degree and Spectral-Moment Invariance). For all $n \ge 1$, every graph isomorphism $\sigma : G_1 \to G_2$, and all $k \in \mathbb{N}$: $$\deg_{G_2}(\sigma(u)) = \deg_{G_1}(u), \qquad (A_{G_2}^k){\sigma(u), \sigma(v)} = (A{G_1}^k){u, v}, \qquad \mathrm{Tr}(A{G_2}^k) = \mathrm{Tr}(A_{G_1}^k).$$

Theorem 4 (Minimal Obstruction Certificates and Rigid $R_6$ Involution HSP).

- (Cospectral Non-Isomorphic 5-Vertex Pair) $C_4 \sqcup K_1$ and $K_{1,4}$ satisfy $\mathrm{Tr}(A^k) \in {0, 8, 0, 32, 0}$ identically for $k = 1, 2, 3, 4, 5$ (identical spectrum ${-2, 0, 0, 0, 2}$), yet $C_4 \sqcup K_1 \not\cong K_{1,4}$ (certified by $\deg_{K_{1,4}}(0) = 4$ vs. $\forall u,; \deg_{C_4 \sqcup K_1}(u) \neq 4$).

- (1-WL-Blind 2-Regular 6-Vertex Pair) $C_6$ and $K_3 \sqcup K_3$ both have constant degree $2$ at every vertex (indistinguishable by 1-WL color refinement), yet $C_6 \not\cong K_3 \sqcup K_3$ (certified by $\mathrm{Tr}(A_{C_6}^3) = 0 \neq 12 = \mathrm{Tr}(A_{K_3 \sqcup K_3}^3)$).

- (Deductive Rigidity of $R_6$ and Explicit $S_6 \wr S_2$ Involution HSP) The 6-vertex graph $R_6$ with edges ${(0,1), (1,2), (2,3), (3,4), (1,5), (2,5)}$ is strictly rigid ($\forall \pi \in S_6,; \mathrm{IsAut}(R_6, \pi) \to \pi = \mathrm{id}$). Consequently, for every $\sigma \in S_6$, the pair $(R_6, \sigma \cdot R_6)$ hides the exact order-2 involution subgroup ${1, \tau_\sigma}$ in $S_6 \wr S_2$.

Formalization: iso_preserves_deg, iso_preserves_walkMat, iso_preserves_walkTrace, cospectral_5v_identical_traces_and_noniso, regular_6v_1wl_blind_and_noniso, graphR6_is_rigid, and graphR6_wreath_involution_hsp in A14_Graph_Isomorphism_HSP.lean.

## 5. Verification Summary and Remaining Open Frontier

- Lean 4.36.0 (A14_Graph_Isomorphism_HSP.lean): standalone Init-only, 674 lines, 39 public theorems, exit code 0, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide; #print axioms confirms only standard Lean core axioms (propext, Quot.sound, and Classical.choice where decidable finite-sum lemmas are used). Every single theorem is native discrete with zero real/complex representation gaps.

- Python 3 (verify_A14_graph_isomorphism_hsp.py): independently confirms $|\mathrm{Aut}(R_6)| = 1$ exhaustively over all $6! = 720$ permutations, verifies the $S_6 \wr S_2$ involution action on $(R_6, \sigma \cdot R_6)$, and confirms all walk traces and non-isomorphism invariants for $C_4 \sqcup K_1$ vs. $K_{1,4}$ and $C_6$ vs. $K_3 \sqcup K_3$.

Remaining Open Problem (Official A14): Determining whether Graph Isomorphism on general $n$-vertex graphs admits a uniform polynomial-time bounded-error quantum algorithm ($\mathsf{GI} \in \mathsf{BQP}$) remains open.

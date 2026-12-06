# Shellability and h*-Polynomials of the LRL DKK-Triangulation of the Zigzag Flow Polytope

**Author:** Ximing Wang.

**Status (2026-12-02): provisional proof priority; provisional core Lean priority.** This is a proof candidate for Brunner–Hanusa Conjectures 29 and 31, not an independently refereed result.

Original sources: [Brunner–Hanusa, EJC 33(4), #P4.10](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p10), [arXiv v2, §4.1](https://arxiv.org/html/2406.20048v2), [MathDB #363740](https://mathdb.com/p/363740/shellability-conjecture-for-the-dkk-triangulation-of-the-flo). Earlier [open-math-agents PR #109424](https://github.com/lefttosolve2/open-math-agents/pull/109424), opened 2026-11-29, adds statements/arxiv-2406.20048.lean with an Ehrhart-series statement ending in sorry; no proof. Related earlier results: [Lam–Postnikov, Alcoved Polytopes I](https://arxiv.org/abs/math/0501246), [Benedetti–Velásquez, Knauer, Valencia, Proposition 2.5](https://www.ub.edu/comb/koljaknauer/Ehrhart_Theory_of_Lattice_Path_Matroid_Polytopes-2.pdf), [Coons–Sullivant swap statistic](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v30i2p44). These do not explicitly resolve the named LRL order/statistics.

## Mathematical scope and supplementary bridge

The manuscript uses separation-set monotonicity and facet flips. A detail in the last paragraph of its proof of Conjecture 29 needs explicit justification: positive elementary moves coincide with increasing separation size. In the original paper's Theorem 19, the exchange from a simplex to its positive neighbor is R = P i Q to R' = P' i Q', with P' preceding P and Q' following Q, and Q', Q starting with y_i, x_i respectively. In the reverse incoming framing, the last differing nonslack bit of the two prefixes is +1 for P' relative to P, at some a ≤ i−2 (the routes meet at i). Between a and i the bits agree. Consequently the interval sum over [a,i] in R' exceeds that in R by two. Adjacent alcoves have interval width at most one; the exchanged vertices lie on opposite sides of the unique common wall, so this is the positive crossing of an interior integer interval hyperplane, increasing the separation count by one. The all-zero shifted y-flow gives the base clique containing the all-slack route (at each internal vertex the right branch has one prefix and all prefixes continue along the slack branch); that clique has empty separation set. Connectedness of the dual graph then gives the coordinate-sum identity. This supplementary argument is part of the provisional audit; the original PDF and TeX are preserved unchanged.

## Lean scope

Gemini reports Lean 4.36.0 build success (12 jobs, zero sorry, zero warnings). The source archive was inspected. The actual theorems in Shelling.lean prove forward/reverse separation-size shellings for complete, pairwise-distinct lists of Alcove n, and HVector.lean proves countZS = countSZ under the ordered-list hypotheses. Routes.lean defines LRLCoherent through the binary negative-crossing criterion; the bridge from graph framing is mathematical. The Lean source does not establish the full flow/grove correspondence, original modified-lex coordinate-sum identity, or equality to the Ehrhart series. These are mathematical arguments, not machine-checked bridges. Thus this entry must not be cited as a fully formalized proof of the original conjectures.

The included Python checker was independently run and exited 0: route coherence through n=8; both shellings through n=7; statistics and swap polynomial through n=8.

## Artifacts

- paper.pdf and paper.tex: original manuscript
- ZigzagShellability_Lean4.zip: exact original archive, including the Lean project, original README, paper and Python checker
- verify_zigzag_shellability.py: independent finite verification

CI extracts the original archive, builds with the pinned toolchain, audits main theorem axioms, runs Python, and publishes the archived artifacts after successful verification.

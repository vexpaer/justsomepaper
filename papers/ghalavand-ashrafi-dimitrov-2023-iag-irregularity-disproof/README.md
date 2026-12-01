# Disproof of the Ghalavand–Ashrafi–Dimitrov (2023) conjecture on arithmetic–geometric mean irregularity

This directory contains a complete disproof of Conjecture 1 in Ali Ghalavand, Ali Reza Ashrafi, and Darko Dimitrov, “On the irregularity of graphs based on the arithmetic-geometric mean inequality”, *Mathematical Inequalities & Applications* 26 (2023), no. 1, 151–160, [DOI 10.7153/mia-2023-26-12](https://doi.org/10.7153/mia-2023-26-12), [PDF](https://files.ele-math.com/articles/mia-26-12.pdf), [journal page](https://mia.ele-math.com/26-12). The package also disproves the stronger general-$r$ version anticipated on p. 153.

For a simple graph $G$ of order $n$, size $m$, and degree sequence $(d_1,\dots,d_n)$, the arithmetic–geometric mean irregularity is

$$
I_{AG}^r(G)=1-\frac{n^n\prod_{i=1}^n(d_i+r)}{(2m+rn)^n}\qquad(r\ge 0).
$$

Conjecture 1 (p. 159) asserts that if $G$ maximizes $I_{AG}^0$ among all connected graphs of order $n$, then $G\cong S_n$.

## Main mathematical results

Let $P(n,k)$ be the pineapple (threshold) graph obtained from a $k$-clique by attaching $n-k$ pendant vertices to a single clique vertex, so that $S_n=P(n,2)$. The manuscript proves:

1. For every integer $n\ge 15$, $I_{AG}^0(P(n,8))>I_{AG}^0(S_n)$. Explicit 15-vertex witnesses include $P(15,8)$ (35 edges), where
   $$
   \frac{1-I_{AG}^0(P(15,8))}{1-I_{AG}^0(S_{15})}=\frac{7^7\cdot 2^{15}}{5^{15}}=\frac{26985857024}{30517578125}<1,
   $$
   and the sparser graph $P(15,7)$ (29 edges).
2. For every real $r\ge 0$, with $k=2^{\lceil r\rceil+4}+1$ and $N(r)=\lfloor(k-1)(k-2)/(r+2)\rfloor$, one has $I_{AG}^r(P(n,k))>I_{AG}^r(S_n)$ for all $n\ge N(r)$.
3. For every $r\ge 0$ and $n\ge 12$, the residual ratio of $P(n,\lfloor n/2\rfloor)$ to $S_n$ is smaller than $\bigl(12(r+2)/\sqrt{n}\bigr)^n$.
4. $S_n$ uniquely maximizes $I_{AG}^0$ for $n\in\{3,4\}$, and the pineapple counterexamples are consistent with Conjecture 2 of the same paper.

A ChatGPT Plus first-publication review (primary account, High model, 2026-12-01, [conversation](https://chatgpt.com/c/6b0deece-17d4-83ea-8675-93cb47efafae)) independently checked the two 15-vertex inequalities and judged the disproof of Conjecture 1, the $n\ge 15$ argument, and the general-$r$ extension mathematically correct and provisionally first in a public literature and code search. Related papers on other irregularity indices, including [Albertson-type measures (2023)](https://doi.org/10.1155/2023/4891183) and [degree-scaling irregularities (2025)](https://doi.org/10.1007/s12190-025-02405-3), were found to be distinct.

The same review noted two extras that are **not** part of this manuscript:

- By enumerating connected threshold graphs (using the original paper’s Theorem 4), the reviewer found no connected graph of order $3\le n\le 14$ with $I_{AG}^0$ strictly larger than that of $S_n$, and four such graphs at $n=15$. That exact-threshold claim was not independently formalized here.
- The introduction’s $O(n^{-n/2})$ shorthand is slightly looser than the explicit bound $O\bigl(C_r^n n^{-n/2}\bigr)$ actually proved.

## Files

- `Ghalavand_Ashrafi_Dimitrov_2023_IAG_Irregularity_Disproof.tex` — LaTeX manuscript
- `Ghalavand_Ashrafi_Dimitrov_2023_IAG_Irregularity_Disproof.lean` — Lean 4 / Mathlib draft over `SimpleGraph (Fin n)`, including the 15-vertex witnesses, the $n\ge 15$ disproof, the general-$r$ existence result, and the residual-separation bound
- `README.md` — this overview

Proof, manuscript, and Lean draft were produced with Gemini. A pinned Lean 4.33.1 / Mathlib CI workflow has now been added. The first independent builds fail at numerous proof obligations (including graph construction, finite-sum identities, and the all-n inequalities); the selected declarations therefore report `sorryAx` after Lean's error recovery. The source has no literal `sorry` or `admit`, but it is **not a kernel-checked formalization** and no main theorem is claimed Lean-verified. See the [current CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/ghalavand-ashrafi-dimitrov-2023-iag-irregularity-disproof-lean.yml).

Priority for the disproof of Conjecture 1 and of the general-$r$ strengthening is recorded as provisional.

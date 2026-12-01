# Disproof of You and Shen (2013) Conjecture 5.3 on sign pattern bases

This directory contains a complete disproof of Conjecture 5.3 in Lihua You and Jian Shen, “A survey on bases of sign pattern matrices”, *Linear Algebra and its Applications* 439 (2013), 346–357, [DOI 10.1016/j.laa.2013.03.020](https://doi.org/10.1016/j.laa.2013.03.020), [PDF](https://statics.scnu.edu.cn/pics/userfiles/2024/1211/20241211093944252.pdf).

For a primitive digraph $D$, $\exp_2(D)$ is the least length at which every ordered vertex pair admits two essentially different walks of that length, and $b(D)$ is the minimum base over non-powerful signings of $D$. You and Shen proved $\exp_2(D)\le b(D)$ (Proposition 5.2) and verified equality on two families, then conjectured equality for every primitive digraph (p. 355).

## Main mathematical results

Let $D_n$ ($n\ge 3$) be the directed $n$-cycle with a loop at every vertex. The manuscript proves that $D_n$ is primitive, $\exp(D_n)=n-1$, $\exp_2(D_n)=n$, and

$$
b(D_n)=
\begin{cases}
n+1 & \text{if }n\ge 3\text{ is odd},\\
n & \text{if }n\ge 4\text{ is even}.
\end{cases}
$$

In particular, for every odd $n\ge 3$, $b(D_n)=n+1>\exp_2(D_n)$, so Conjecture 5.3 is false. The smallest example in this family is $D_3$: $\exp_2(D_3)=3<4=b(D_3)$.

A ChatGPT Plus first-publication review (primary account, High model, 2026-12-01, [conversation](https://chatgpt.com/c/6b0dcc78-0ca8-83ea-ac12-ace211a7466e)) judged the disproof and the exact parity classification of $b(D_n)$ mathematically correct and provisionally first in a public literature and code search. Two priority caveats are recorded here:

- The underlying cycle-with-loops family itself is not new. Chen and You (2009), [《含非零主对角元的非 powerful 本原符号矩阵的基指数集》](https://statics.scnu.edu.cn/pics/userfiles/2024/1211/20241211095401620.pdf), already used related constructions. The review did not find a prior disproof of Conjecture 5.3, nor the exact min-base parity classification proved here.
- Proposition 5.2 is due to You and Shen (2013), not this package.

The same review also found, by independent finite enumeration, a 3-vertex 5-arc counterexample (the directed 3-cycle with only two loops; $\exp_2=4$, $b=5$) that is smaller in arc count than $D_3$. That example is not in the manuscript or the Lean file, and it was not separately priority-checked. $D_3$ remains a valid counterexample; it should not be described as minimal in the number of arcs.

## Files

- `You_Shen_2013_Conjecture_5_3_Disproof.tex` — mathematical manuscript
- `YouShen2013Conjecture53Disproof.lean` — Lean 4 formalization
- `Audit.lean` — axiom audit for the formalized declarations

## Lean verification

<badge>CI passed</badge>

The Lean 4.33.1 / Mathlib workflow now builds successfully. It verifies the general implication in Proposition 5.2 and the explicit counterexample on the three-vertex digraph (D_3).

The formalized results are:

- `proposition_5_2): (exp_2(D) le b(D))
- `isPrimitive_D3): (D_3) is primitive
- `exp2_D3): (exp_2(D_3)=3)
- `noSSSD_D3_3): no signing gives SSSD walks for every pair at length 3
- `hasSSSD_D3_4): an explicit signing gives SSSD walks for every pair at length 4
- `baseDigraph_D3): (b(D_3)=4)
- `D3_counterexample) and `disproof_YouShenConjecture53): the conjecture is false

The signing is encoded by a Boolean assignment to actual arcs, with the two Boolean values representing (+1) and (-1). The finite walk and signing checks use kernel-reduced `decide` proofs. The CI audit checks 13 declarations; their only axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom axioms, or native-evaluation axioms remain.

**Formalization scope:** the infinite family (D_n) and the exact odd/even formula for (b(D_n)) are proved in the manuscript, but are not claimed as Lean-formalized. The Lean file formally verifies the (D_3) counterexample that is sufficient to refute Conjecture 5.3.

[Successful GitHub Actions run](https://github.com/vexpaer/justsomepaper/actions/runs/46705125982).

Priority for the disproof of Conjecture 5.3 and the parity classification of (b(D_n)) remains provisional.

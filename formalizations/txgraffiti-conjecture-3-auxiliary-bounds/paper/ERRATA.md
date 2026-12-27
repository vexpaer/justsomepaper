# Priority and coverage errata

This note accompanies the preserved original manuscript. The PDF and TeX are retained byte-for-byte; the following statements supersede the manuscript's outdated priority description.

1. **Conjecture 3 is not open.** The claim that it remains open for general (r\geq3) is false. The public [Hirotada Iwane counterexample repository](https://github.com/HirotadaIwane/independent-domination-counterexample) records connected cubic counterexamples, including 50-vertex examples with (i(G)=16) and (\mu^*(G)=15). A Lean formal disproof was merged in [Left to Solve PR #1190](https://github.com/lefttosolve2/open-math-agents/pull/1190) on 2026-11-27.

2. **Theorem 2.1 is prior.** It is the (r)-regular specialization of the stronger degree-sensitive lower bound in Caro–Davila–Henning–Pepper, [arXiv:2104.01092](https://arxiv.org/abs/2104.01092), Theorem 9.

3. **Theorem 2.2 is not claimed as new mathematics.** It follows from (i(G)\leq\alpha(G)\leq n-\nu(G)\leq n-\mu^*(G)).

4. **The Lean coverage is narrower than some manuscript statements.** It proves the cycle inequality and disjoint-union closure, but not the decomposition of every 2-regular graph into cycles. It proves (i(C_m)\leq\lceil m/3\rceil), not equality; for Petersen it proves a size-three independent-dominating witness and (\mu^*(P)=3), not (i(P)=3).

Accordingly, this is archived as a **Lean-only scoped formalization with provisional formalization priority**, not as a new proof or a solution of TxGraffiti Conjecture 3.

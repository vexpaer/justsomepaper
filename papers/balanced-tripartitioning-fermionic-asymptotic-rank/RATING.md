# O.W.L. reassessment — 2026-12-16

**🐈 E / 75, provisional.** Scope: [revised proof](paper.tex) and [uniform-tree certificate](verify_tree_limit.py). Prior assessments: Pending in the [scope audit](../../docs/owl-rerating-2026-12-13.md); before that, O / 92 in [the original snapshot](https://github.com/vexpaer/justsomepaper/blob/b60e36a8a1ba1f7c804b40eb4677d824600dfaf5/ratings.json).

| Dimension | Score | Evidence |
|---|---:|---|
| Difficulty | 21 | Fixed tensor powers, entropy-maximizing exact types, leakage-free cyclic hash, and signed block isolation require a nontrivial proof chain. |
| Originality | 18 | Direct fixed-size bounds and adaptive block refinements for both signs, with explicit certificates for sizes two through eight; no first or best sequence-exponent credit. |
| Importance | 15 | Quantitative fixed-size ranks in a computationally relevant family; Liu already supplies a stronger asymptotic sequence exponent. |
| Reach | 11 | All sizes, both sign conventions, arbitrary fields with the stated exponent dependence, and an explicit computable tilted bound. |
| History and research attention | 6 | Pratt (STOC 2024) and BKKN (ICALP 2026) establish an active line of work; the full older conjecture's history is not assigned to this family. |
| Method innovation | 4 | Product-weight types and one joint cyclic isolation transfer to related block constructions, within established laser methods. |

**Gate:** E met. O not established: these are stronger bounds for two specified families, not a determination of their exact rank exponents, a general resolution of Strassen’s conjecture, or a permanent circuit lower bound. The numerical specialization depends on [OpenAI’s reported matrix multiplication exponent](https://github.com/openai/math/blob/main/history.md#november-24-2026).

[Pratt](https://arxiv.org/abs/2311.02774) gives a stronger conditional barrier via the Set Cover Conjecture; [BKKN](https://doi.org/10.4230/LIPIcs.ICALP.2026.36) gives scaling and algorithmic implications. Neither supplies the fixed-size proof or the new signed lower bound. Prior-art search is limited, not a certification of global priority. The independent exact script reproduces the stated rational constants and small cases, not a Lean proof.

December 16 reassessment: [Liu v2, Theorem 3.2](https://hexagonmath.org/2611.00994v2) supersedes the sequence-rate novelty. The remaining evidence is the direct field-parameterized finite-size certificate and the stronger explicit size-two lower bound. At that size Liu’s displayed unsigned lower bound lies below flattening. A subsequent triple-block refinement improves the pair bound for every fixed size $d\ge2$ at $\omega>2$ and certifies explicit size-three and size-four increases. The six components remain 21/18/15/11/6/4: the family, significance, difficulty bracket and methodology remain as previously assessed. The mixed quartet/triple revision further improves the uniform triple bound for $d\ge4$, with explicit size-four and size-five certificates. This expands the finite evidence but does not change its difficulty or impact bracket. Grades and project counts do not change. This update does not claim the strongest finite bound for every size.

The adaptive octet refinement gives a positive entropy term for each eligible merge, hence strictly improves the earlier uniform quartet/triple argument for every fixed size $d\ge4$. It improves the prior explicit size-five tilted certificate and supplies further fixed-size witnesses through $d=8$. These strengthen the finite bounds and extend their evidence without changing the contribution’s scope, significance bracket, or the prior-art comparison. Reassessed at the same six scores and provisional E / 75.

The conditional split revision proves a uniform strictly positive local gain in every even block size at least six and strengthens all four explicit octet witnesses for sizes five through eight. It uses the same fixed-tensor isolation and sign argument, with the conditional entropy cost now expressed exactly by relative entropy. The six components remain 21/18/15/11/6/4: this is a stronger constructive fixed-size result, not a new leading exponent or an exact asymptotic-rank computation. Reassessed at provisional E / 75.

The uniform wire-tree revision optimizes the specified binary stopping recursion at every size and confines its limiting reward to a certified interval of width below $10^{-13}$. This is a complete analysis of a constructive proof class, not an upper bound on actual tensor rank. Its new coefficient exceeds the earlier construction but is still weaker than Liu. The six components remain 21/18/15/11/6/4, provisional E / 75; inventory counts and gate unchanged.

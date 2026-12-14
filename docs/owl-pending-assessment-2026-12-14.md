# O.W.L. Pending Assessment — 2026-12-14

## Outcome

- Starting inventory: **34 Pending projects** in the root README.
- **25 projects scored** with provisional six-dimension assessments.
- **9 projects remain Pending** because a completed contribution cannot yet be assessed without resolving proof, scope, or priority blockers.
- The previous \`ratings.json\` omitted seven projects already indexed in the root README. Those seven records are now included, bringing the machine-readable inventory to **321 projects**.
- No project received O. The evidence supports several E/A results, but none meets the O.W.L. v1.3 independent breakthrough-impact gate.

Scores are open-ended points, not percentages. Vectors below are ordered **D/O/I/R/H/M**: difficulty, originality, importance, reach, history attention, method innovation. All ratings are **provisional** and based on the repository manuscripts, READMEs, scope/priority audits, and supplied verification artifacts. This pass did not perform fresh Lean builds or line-by-line proof verification.

## Scored projects

| Project | Grade / total | D/O/I/R/H/M | Assessment basis |
| --- | ---: | ---: | --- |
| [MO 203695 q-binomial identities](../papers/mo203695-qbinomial-identities/) | **P / 54** | 15/15/9/8/4/3 | Two specific q-binomial alternating-sum evaluations; Cigler's base identity and related involution are prior. |
| [Alternating cylinder vortices](../papers/cylinder-alternating-vortex-equilibria/) | **P / 53** | 15/14/9/8/4/3 | Credit only the six-vortex non-regular branch and supported algebraic certificates. The asymmetric four-vortex nonexistence claim conflicts with the broad MST (2003) existence statement and is excluded; the symmetric classification is prior. |
| [Cohn–Umans spectral barriers](../papers/cohn-umans-sdpp-stpp-euclidean-spectral-barriers/) | **P / 58** | 16/15/10/10/4/3 | No credit for refuting CKSU Conjecture 4.7: CKSU Theorem 4.4 already implies the cited exponent at \(\omega=9/4\). Credit the Fourier normalization, nonuniform STPP entropy formulation, all-prime-power USP crossover, and extraspecial-prime threshold. |
| [MO 38992 Coxeter identity](../papers/mo38992-coxeter-identity/) | **P / 56** | 16/16/9/8/4/3 | Case-free conceptual proof and componentwise identity; earlier Left to Solve Lean proof is prior, and the supplied formalization covers only the conditional algebraic core. |
| [Odd-cycle graph tensors](../papers/odd-cycle-graph-tensors-asymptotic-rank/) | **E / 75** | 20/20/14/13/4/4 | Exact exponents for \(C_{2k+1}\), \(k\ge3\), and a reusable two-Ptolemy argument; Anand's \(C_5\) result is prior. Conditional on the cited upstream spectral results. |
| [WOWII 384b Max-Cut bounds](../papers/wowii-graph-conjecture-384b-maxcut/) | **P / 51** | 14/14/9/8/3/3 | New Max-Cut 2-domination theorem and several proved parameter regimes; the full conjecture remains open. |
| [Gallian–Schoenhard star forests](../papers/gallian-schoenhard-strongly-even-harmonious-stars/) | **P / 62** | 17/17/11/9/5/3 | Universal quadratic excess inequality and an infinite refutation family; no classification of all star forests. |
| [Ichishima–Oshima deficiency](../papers/ichishima-oshima-mkst-deficiency/) | **P / 55** | 15/16/9/8/4/3 | Two infinite counterexample families; exact deficiencies for general parameters remain open. |
| [MO 133736 Brunault matrix patterns](../papers/mo133736-brunault-matrix/) | **P / 55** | 15/15/9/9/4/3 | Structural divisibility, p-adic stabilization, and zero criteria; no complete sign classification, and Lean coverage is partial. |
| [Hypergraph GHZ costs and Steiner triple systems](../papers/hypergraph-ghz-steiner-triple-systems-asymptotic-rank/) | **A / 74** | 19/19/14/13/5/4 | Exact asymptotic costs for broad STS/BIBD families, complete 3-uniform parity results, and higher-uniformity CAT(0) separation; asymptotic and unformalized. |
| [Quantum SLOCC entanglement routing](../papers/quantum-slocc-entanglement-routing-cat0-gaps/) | **A / 74** | 19/20/14/12/5/4 | Broad CAT(0)/Ptolemy hierarchy and strict asymptotic SLOCC advantage on \(K_{2,3}\), complete bipartite, and complete multipartite networks. |
| [Three-fermion SLOCC orbit classification](../papers/three-fermion-slocc-orbits-asymptotic-rank/) | **E / 80** | 21/21/15/13/6/4 | Strong-flattening lower bounds across the classical classification: all concise orbits through \(d\le7\), 11/13 at \(d=8\), and all non-nilpotent \(d=9\) families. |
| [Fermionic exterior and balanced tripartitioning tensors](../papers/fermionic-exterior-balanced-tripartitioning-asymptotic-rank/) | **A / 66** | 17/17/12/11/5/4 | Credit the exterior-multiplication extension and improved certified scaling exponent. The overlapping balanced-tripartitioning contribution is not counted twice against the earlier E-rated project. |
| [Hypergraph SLOCC irreversibility](../papers/hypergraph-slocc-irreversibility-cat0/) | **E / 76** | 20/20/14/13/5/4 | Universal strict reverse asymptotic irreversibility between weighted 3-uniform GHZ networks and bipartite shadows, with exact rainbow 3-colorable rate and global spectral optimum. |
| [Odd-order CAT(0)–SPN barrier](../papers/odd-order-asymptotic-rank-cat0-spn-barrier/) | **A / 73** | 19/19/14/13/4/4 | Sharp odd-order asymptotic-rank ceiling, exact geometric-median symmetrization, and a geodesic-hull SPN barrier; not a full asymptotic-rank resolution. |
| [LMR 2011 \(\ell=1\) vortex stability](../papers/lmr2011-cnv2p-stability/) | **A / 71** | 19/19/13/10/6/4 | Exact \(\ell=1\) slice reduction, analytic regimes, kite counterexample, and Arnold–Moser twist. Unqualified full-system Lyapunov stability is excluded. |
| [Two disjoint stars — Lean formalization](../formalizations/two-stars-super-edge-magic/) | **D / 41** | 12/10/7/6/4/2 | Mathematical characterization is prior (2002/2005); score is for the provisional first equivalent complete Lean formalization only. |
| [WOWII 434e partial Lean package](../formalizations/wowii-434e-partial-lean/) | **P / 45** | 12/12/8/7/4/2 | Scoped formalization of partial bounds only. The full conjecture remains open; an earlier full-proof preprint claim is unchecked. |
| [TxGraffiti 3 auxiliary Lean package](../formalizations/txgraffiti-conjecture-3-auxiliary-bounds/) | **D / 36** | 10/9/6/6/3/2 | Prior mathematics and an already-refuted parent conjecture; score is for the scoped auxiliary formalization only. |
| [Multiple-triangle super edge-magic deficiency](../papers/mc3-super-edge-magic-deficiency/) | **P / 58** | 16/16/10/9/4/3 | Variance-rigidity proof settles the residual \(m\equiv0\pmod4\) branch; the other parity branches are prior. |
| [Shiu–Lam odd wheels and fans](../papers/shiu-lam-odd-fans-wheels/) | **P / 60** | 16/17/10/10/4/3 | Uniform constructions resolve the residual odd-rim wheel and odd-path fan cases; known small obstructions are credited. |
| [Cubic Harary Möbius ladders](../papers/harary-h3n-esvmt/) | **P / 55** | 15/16/9/8/4/3 | Closed-form construction for the residual single-graph \(H_{3,4m}\) family; \(n=12\), \(n\equiv0\pmod8\), and the multi-copy problem are prior or still open. |
| [Composite-dimension qudit stabilizer rank](../papers/composite-qudit-exact-stabilizer-rank/) | **A / 71** | 18/19/13/13/4/4 | Extends stabilizer-rank lower bounds to arbitrary composite dimensions, including qutrit, ququart, and 6-dit product-state bounds; builds on prior prime-dimension and spectral results. |
| [MO 518328 structured D-stability](../papers/mo518328-bipartite-d-stability/) | **P / 58** | 16/16/10/9/4/3 | Exact rational 4×4 D-stable/non-Lyapunov-diagonally-stable witness in the specified incidence family and a scoped \(Y=I_2\) identity; Lean coverage is partial. |
| [MO 163104 level-set height](../papers/mo163104-level-set-height/) | **A / 67** | 17/17/12/12/5/4 | Quantitative level-set estimate improves the original \(10K^{10}\) target to \(9K^2\) while retaining a \(2/15\) norm lower bound; Tao's earlier hint is credited. Lean assumes a dominant eigenpair. |

## Retained Pending

| Project | Why it remains Pending |
| --- | --- |
| [Varying-moduli non-split semi-elliptic Schanuel](../papers/varying-moduli-non-split-semi-elliptic/) | The printed field bound fails on a half-period example; a corrected comparison after adjoining missing exponential factors is narrower and does not establish the advertised general theorem. |
| [General 1-motive Schanuel](../papers/general-1motive-schanuel/) | The varying-endpoint/theta claims overlap Long–Le Blanc; monodromy, Mumford–Tate, Kummer, and descent hypotheses need theorem-by-theorem verification. |
| [Varying-moduli elliptic Schanuel](../papers/varying-moduli-elliptic-schanuel/) | A same-day Goel preprint claims overlapping results; chronology and substantive method differences remain unresolved. |
| [Non-split semi-elliptic Schanuel](../papers/non-split-semi-elliptic-schanuel/) | Central descent and sigma-specific bounds still need a hypothesis audit; overlap with the parent 1-motive draft must be separated. |
| [Split semi-abelian Schanuel](../papers/split-semi-abelian-schanuel/) | A same-day Goel preprint claims an overlapping fixed algebraic abelian-variety result; method and priority comparison are unresolved. |
| [Elliptic Schanuel for algebraic curves](../papers/elliptic-schanuel-algebraic-curves/) | Overlaps the split semi-abelian draft and two same-day Goel preprints; incremental novelty and monodromy hypotheses remain to be audited. |
| [MO 475014 affine isotropic poset](../papers/mo475014-affine-isotropic-poset/) | The general RAO/shellability/homotopy proof is a manuscript-level candidate; the cyclic-subgroup theorem is stated without proof, and the \(n=2\) Loewy/end-ring claims are not reproduced by the supplied code or Lean. |
| [Toroidal, prism, and Möbius quantum networks](../papers/toroidal-prism-mobius-quantum-networks-asymptotic-rank/) | Cycles/prisms, toroidal grids, and Möbius ladders overlap with families already resolved in OpenAI Preprint 379. The genuinely new bipartite-product, antiprism, and icosahedron increments need a theorem-by-theorem prior-art audit. |
| [Asymmetric convex four-vortex stability](../papers/asymmetric-convex-four-vortex-stability/) | The concrete real/complex eigenvalue bridge, IVT step, and parameter-surjectivity proof are absent from the supplied Lean scope; the universal instability headline is not yet supported by a complete checked proof chain. |

## Assessment notes

1. The grade is the highest O.W.L. tier whose total and component gates are met. The three E scores meet \(D,O\ge17\) and \(I\ge12\); no O score was assigned.
2. Scores do not reward line count, CI status, or AI effort by themselves. Formalization-only entries are scored on formalization novelty and scope, with prior mathematics credited.
3. The Cohn–Umans and cylinder-vortex scores deliberately exclude their disputed headline claims. The toroidal-network entry remains Pending because the major graph families overlap with OpenAI Preprint 379.
4. All scores are provisional and should be revisited if proof gaps close, upstream preprints change, or a stronger prior result is located.

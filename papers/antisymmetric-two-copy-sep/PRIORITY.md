# Priority and scope check

Checked 2026-12-09, using primary literature, the problem source,
and the public repository. This is a provisional mathematical
priority judgment, not a claim to an exhaustive search. No Lean claim.

- [Werner (1989)](https://doi.org/10.1103/PhysRevA.40.4277) supplies
  the invariant state family. The matched-coordinate-pair filter
  to obtain a Bell state is prior. [Ishizaka and Plenio (2005)](https://arxiv.org/abs/quant-ph/0412193)
  compute single-copy CPP success probabilities, and give the
  Schmidt-rank obstruction above rank two under LOCC for one
  copy. Their map class, and the copy count in those formulas,
  differ from the two-copy separable optimization here.
- [Chitambar and Duan (2009)](https://arxiv.org/abs/0811.3739) establish
  a separation for exact single-copy mixed-to-pure distillation.
  The [companion manuscript](https://github.com/vexpaer/justsomepaper/releases/tag/antisymmetric-locc-fidelity-gap-v1.2.0)
  supplies the robust LOCC gap, the single-copy separable
  yield/comparator, and the multi-copy CPP tradeoff. Those
  statements are not new results of this paper.
- [Rains (2001)](https://arxiv.org/abs/quant-ph/0008047) evaluates
  unconditional PPT fidelity for the antisymmetric state.
  [Christandl, Schuch and Winter](https://arxiv.org/abs/0910.4151)
  analyze antisymmetric entanglement cost and related measures,
  rather than the exact output of a two-copy separable instrument.
- [Biswas et al. (2023)](https://arxiv.org/abs/2212.10664) develop
  other single-copy exact SEP/LOCC comparisons.
  [Rozpędek et al. (2018)](https://doi.org/10.1103/PhysRevA.97.062333)
  analyze two-copy practical distillation, including Bell-diagonal
  qubit inputs, not the dimension-d antisymmetric endpoint here.
  [Harremoës (2009)](https://www.kybernetika.cz/content/2009/6/901)
  supplies the neighboring-uniform entropy-pair background.
- [OQP E17](https://openquantumproblems.com/p/E17) asks for the
  asymptotic two-way LOCC distillation rate. [OQP E1](https://openquantumproblems.com/p/E1)
  asks about NPT bound entanglement, a different question.
  The two-copy SEP result neither proves two-way implementability
  nor evaluates an asymptotic rate.

Searches combined *two copies*, *antisymmetric Werner*,
*separable operations*, *pure targets*, *expected yield*, and
the characteristic rank-three and Bell probabilities. None
identified a prior exact two-copy SEP expected-yield formula,
the rank-two target curve, or the polarized-minor common-code
converse. The experimentally meaningful asymptotic distinction
and the closure gap belong to their respective earlier or
companion papers, not to the present novelty claim.

Version 1.1.0 also handles arbitrary unequal dimensions at least
three, including the two asymmetric small-dimension exceptions.
Searches did not identify a previous such two-input formula.

Version 1.2.0 gives a closed probability formula for every pure
rank-three or rank-four target at equal input dimensions, as well as
the exact expected yield when one input is a pure Bell pair. The
trace-rearrangement inequality used as a tool is standard; the
reciprocal-pair resource constraint and an attaining separable
instrument on its combined feasible region are the new application.

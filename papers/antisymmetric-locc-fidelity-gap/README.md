# A Single-Copy Fidelity Gap Between Separable Operations and the Closure of LOCC

Ximing Wang · December 2026 · analytic proof + standalone Lean 4.33.1 end-to-end formalization (10 modules, 224 theorems, 77 axiom-audited, 0 sorry)

Chitambar and Duan (2009) gave an exact mixed-to-pure conversion that
separable operations can perform and finite LOCC cannot. The paper
proves a positive fidelity gap for their original example, uniform in
the number of rounds, and a generalization to sources that dominate a
positive multiple of a centered antisymmetric subspace. The proof uses
a separately concave log-determinant barrier on normalized local
measurement effects.

For the full \(d\)-dimensional antisymmetric state, the exact separable
success probability for a rank-two pure target of concurrence \(c>0\)
is \(\min\{1,1/((d-1)c)\}\); one-way LOCC achieves exactly \(1/(d-1)\).
A two-way protocol improves on one-way for every nonmaximal rank-two
entangled target. Rank-three and higher pure targets have zero exact
separable success probability.

For completely PPT-preserving instruments, the manuscript also gives the
exact boundary of the region where the negativity bound is achieved,
for every tensor product of antisymmetric states, and the full two-copy
tradeoff. Allowing all pure targets and all flags, the optimal expected
entropy is exactly the linear interpolation of the logarithms of the
two ranks adjacent to the input partial-transpose trace norm. These
are heralded results, not unconditional fidelities.

The manuscript does not evaluate the regularized LOCC distillation
rate in [OQP E17](https://openquantumproblems.com/p/E17), nor the optimal
two-way success curve in all individual cases.

- [Manuscript source](paper.tex)
- [Priority and scope](PRIORITY.md)
- [Provisional O.W.L. assessment](RATING.md)
- [Exact arithmetic replay](verify.py): run python3 verify.py
- [Lean 4.33.1 formalization](lean/README.md): [![Lean](https://img.shields.io/github/actions/workflow/status/vexpaer/justsomepaper/antisymmetric-locc-fidelity-gap-lean.yml?branch=main&label=Lean)](https://github.com/vexpaer/justsomepaper/actions/workflows/antisymmetric-locc-fidelity-gap-lean.yml) standalone pure Lean 4.33.1 end-to-end formalization (10 modules, 6,481 lines, 224 theorems, 77 axiom-audited, 0 `sorry`, standard axioms only; `lake clean && lake build` + `Audit.lean` log in [`lean/lake_build.log`](lean/lake_build.log))
- [Versioned PDF and source bundle](https://github.com/vexpaer/justsomepaper/releases/tag/antisymmetric-locc-fidelity-gap-v1.2.0) · [Lean 4 v1.3.0 release](https://github.com/vexpaer/justsomepaper/releases/tag/antisymmetric-locc-fidelity-gap-lean-v1.3.0)

To compile locally, run pdflatex paper.tex twice.

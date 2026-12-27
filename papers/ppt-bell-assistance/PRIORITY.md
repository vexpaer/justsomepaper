# Priority and scope

**Provisional mathematical priority · 2026-12-09.**

The historical setting is the additivity problem for relative entropy of entanglement, posed in the existing [QIQCOP record](https://qiqc-op.com/problem/op_a381e2ccd80cec9c/). We do not claim the already-known failure of PPT additivity, an exact PPT operational cost formula, or a solution of the unrelated two-qubit forward closed-value problem.

- [Audenaert–De Moor–Vollbrecht–Werner (2002)](https://arxiv.org/abs/quant-ph/0204143) calculated **regularized** PPT relative entropy for orthogonally invariant states and connected its bound to binegativity. Their Werner asymptotic is credited; the present one-shot quantity uses **one** fixed mixed input and a variable-rank maximally entangled ancilla.
- [Wang–Wilde (2020)](https://arxiv.org/abs/2007.14270) introduced the kappa gauge and used related isotropic constraints for **operational state preparation**. We identify the kappa unit ball as the **relative-entropy comparator** for the large-Bell-ancilla limit. The gauge and isotropic twirl are not new. We do not use the subsequently withdrawn additivity claim for the gauge; see the [2024 erratum](https://doi.org/10.5281/zenodo.11061607).
- [Wang–Duan (2017)](https://arxiv.org/abs/1605.00348) proved ordinary PPT and Rains nonadditivity, and [Rubboli–Tomamichel (2024)](https://arxiv.org/abs/2211.12804) proved strong maximally-correlated additivity for **separable-reference** relative entropy. These do not give the finite-rank Bell-ancilla formula for PPT-relative entropy.
- [Wang–Jing–Zhu (2025)](https://doi.org/10.1103/PhysRevLett.134.190202) gave the recursive partial-transpose hierarchy. [Ao–Philip–Streltsov (2026)](https://arxiv.org/abs/2608.20063) addressed regularized PPT relative entropy and correlated-catalytic rates. Our comparator is the kappa unit ball with a **PPT** majorant, not the Rains first level or a new solution of the regularized additivity theorem.
- [Girard–Gour–Friedland (2014)](https://arxiv.org/abs/1402.0034) proved the qubit-side PPT/Rains equality, which is why a strict four-value ladder requires both partner local dimensions at least 3.
- The inspected literature, public catalogues and indexed source repositories did not reveal the exact finite-Bell-rank reference identity, its sharp dimension-free error, the stabilization and rate formulae, or the certified full-rank four-value ladder in this manuscript. This is a targeted check, not certification of global priority. No operational claim about returning an ancilla is made.

Verification: analytic proofs, with exact rational replay for the explicit separations. No Lean source or formalization priority claim.

**v1.1 proof refinement.** The quadratic regime requires no invertibility of the reference partial transpose: a tangent-space separation on its zero eigenspace supplies the required feasible second-order deformation. The shell of reference constraints and the exact examples are unchanged.

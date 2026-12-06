# Priority and scope

Assessment date: 2026-12-06. Mathematical priority: provisional first proof of these statements based on the public sources and targeted code searches listed below; not a claim of exhaustive worldwide priority. Lean: not formalized. No external review or endorsement is claimed.

1. Strong multiplicativity of complex separable overlap for every positive qubit–qudit operator, with no trace-preserving constraint, against every finite-dimensional positive partner. This covers completely positive maps with qubit input or output at the maximum output operator-norm endpoint.
2. The universal sharp factor 4/3 over positive factors and product testers whose smaller local Schmidt rank is three (and 1 when it is at most two). The upper bound is not restricted to identical factors or any invariant-state family.
3. The equality structure: two locally Werner–Holevo compressed operators with spectator identities and conjugation; a flat rank-three tester and triple repetition of the companion Schmidt amplitudes.

| Source | Known contribution and difference |
| --- | --- |
| [Werner and Holevo (2002)](https://arxiv.org/abs/quant-ph/0203003) | Original qutrit example demonstrates the 4/3 lower bound at infinity, credited in full. It does not give the universal upper bound and equality classification established here. |
| [King and Koldan (2006)](https://arxiv.org/abs/quant-ph/0512185) | Multiplicativity for trace-preserving positive qubit-to-qubit maps at p=2 and p≥4. Here there is no trace condition and the opposite dimension is arbitrary, but we only assert the endpoint. |
| [Fukuda (2010)](https://arxiv.org/abs/0906.3355) | The positive trace-preserving qutrit-to-qubit extension, not arbitrary completely positive qubit-side maps. |
| [Audenaert (2008)](https://arxiv.org/abs/0709.0855) | Recasts arbitrary-output qubit purity multiplicativity in block-matrix terms, with special cases and reductions. The endpoint proof here is different, not a claim about the finite-p inequalities there. |
| [Zhu–Chen–Hayashi (2010)](https://arxiv.org/abs/1002.2511) | Nonnegative-state multiplicativity and examples of nonadditivity. Our upper bound does not impose an entrywise sign condition. |
| [Dilley–Chang–Larson–Chitambar (2025), Section II and conclusion](https://arxiv.org/html/2503.23247v3) | Explicit arbitrary two-qubit question and qutrit nonmultiplicativity in invariant-state families. Their real-vector counterexample is outside our scope. |
| [Brauer channels, TQC 2026 programme](https://tqc-conference.org/2026/sessions/poster_monday/) | Nonmultiplicative region and output-norm formulas for an orthogonally covariant family, not an upper bound and inverse theorem for all positive pairs. |
| [Montanaro (2013)](https://arxiv.org/abs/1112.5271) | Weak multiplicativity for random quantum channels, distinct from sharp universal low-rank factors. |

Targeted public searches used the open-problem DOI and arXiv identifier, two-qubit geometric overlap multiplicativity, qubit input and maximum output infinity, separable overlap, product numerical radius, hSEP, and separate qutrit / Werner Holevo / 4/3 queries for the universal upper bound and equality structure. Code searches used these phrases, Lean and quantum open-problem collections. Newer work about Werner distillability, diamond norms, real-vector optimization, and restricted covariant families has different statements. No matching proof of points 1–3 was found.

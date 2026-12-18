# O.W.L. assessment — varying-moduli non-split semi-elliptic

**Pending**, policy v1.3, reviewed 2026-12-18. The [field audit](FIELD-AUDIT.md) still disproves the printed general numerical bound. The finite torsion-incidence theorem concerns functions on a moving algebraic Tate section, not numerical specialization.

| Dimension | Evidence and limitation |
| --- | --- |
| Difficulty | Residue-kernel completeness and preservation under sufficiently high algebraic section specialization. |
| Originality | Exact rational rank in the finite moving Tate model, including nonprimitive slopes. Classical distribution and zeta residues are not claimed as new; see [prior work](PRIORITY.md). |
| Importance | Gives a finite rank test for the functional comparison only; the numerical conjecture stays open. |
| Reach | Arbitrary finite nonzero moving indices and all horizontal translates in the specified vertical half range; optional stationary primitive factors and raw sigma directions. |
| History and attention | Fits the fixed-lattice and 1-motive literature, but does not resolve its arithmetic specialization problem. |
| Method | Rational incidence matrix of signed residues, normalized theta Fourier expansion, and a cusp-jet separation argument. |

No numerical grade or six point scores assigned. No Lean formalization. The [exact checks](verify_tate_incidence.py) independently compare residue and Fourier ranks.

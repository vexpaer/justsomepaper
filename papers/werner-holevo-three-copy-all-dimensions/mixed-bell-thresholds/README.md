# Exact Bell thresholds for heterogeneous Werner products

[Manuscript](werner-bell-thresholds.pdf) · [TeX source](werner-bell-thresholds.tex) · [Priority and scope](PRIORITY.md)

For Werner factors of dimensions at least three, the least ancillary maximally
entangled rank for exact attainment of regularized PPT relative entropy is
the ceiling of the product of the explicit one-site thresholds. The result
allows arbitrary antisymmetric weights, including the pure sectors and their
boundary cases. For antisymmetric factors the threshold is the product of
their local dimensions. A primitive six-sector computation is not needed:
the manuscript gives a formula in the full sector space for the phase below
saturation and shows when the phase remains optimal beyond its guaranteed range.

Separately, the sharp PPT/separable ratio for any six antisymmetric factors
other than the all-qubit profile is 27/25. Equality requires two qutrits and
four qubits. The same bound is sharp with any number of qubit factors when
there are at most six nonqubit factors and the total length is at least six.
The individual unrestricted separable optima are not asserted.

Replay: self-contained Python 3, standard library only.

    sha256sum -c SHA256SUMS
    python3 verify.py

The proof is analytic. The replay checks exact rational primal/dual examples
in the full sectors and all comparison constants in the six-factor proof.
It is not a Lean verification. This is an extension of the existing
Werner–Holevo project, not a separate OWL rating.

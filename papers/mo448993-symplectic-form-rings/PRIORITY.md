# Priority and scope audit — MO 448993

**Mathematical priority: 🟡 provisional first.** The checked MathOverflow question page has no public answer. Targeted searches for the exact question, the form-ring/matrix-algebra construction, and the characteristic-two obstruction did not locate an equivalent earlier solution. The Morita/Peirce decomposition of modules over a matrix ring is standard, as are Swan's UFD theorem for real affine spheres and the Hairy Ball Theorem. The provisional contribution is their application to this particular universal realization question, together with the characteristic-two nonsingular obstruction and the explicit positive lift when 2 is invertible.

**Lean priority: 🟡 provisional first scoped formalization.** Targeted searches of the user's repository and public GitHub did not find a prior Lean implementation of this question or the same theorem package. The supplied Lean 4.36.0 project formalizes:
- validity of the matrix form-ring setup and trace restriction;
- the Morita/Peirce decomposition $M\cong Me_{11}\oplus Me_{11}$;
- the rank-one integral-domain obstruction;
- the characteristic-two vanishing/hyperbolic obstruction;
- the explicit hyperbolic lift when 2 is invertible.

Gemini reports 16/16 build jobs green, 0 `sorry`, 0 warnings, and core axioms only; this is accepted under the requested criterion. The separate $TS^2$ obstruction and the direct-sum extension to arbitrary finite even dimension are not formalized. The Python script's 5/5 tests are finite/sample sanity checks and do not establish the general results.

**Correction made during audit.** The original Chern-class argument for the $TS^2$ obstruction mixed real and complex bundle characteristic classes. It is replaced by Swan's Theorem 5(2): the real coordinate ring of $S^2$ is a UFD, so every rank-one projective module is free. The Morita decomposition would then force the tangent module to be free, contradicting the Hairy Ball Theorem.

**Prior references**
- R. G. Swan, “Vector bundles and projective modules,” *Trans. Amer. Math. Soc.* 105 (1962), 264–277, [DOI](https://doi.org/10.1090/S0002-9947-1962-0143225-6).
- A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Springer, 1989, p. 205.
- [MathOverflow 448993](https://mathoverflow.net/questions/448993/are-the-following-two-characterisations-of-symplectic-modules-using-the-language-of-form-rings-the-same).

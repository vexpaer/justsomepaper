# Round 67 — Bellotti stable-mode extension

**Mathematics:** 🟡 provisional first, scoped to the conserved-density-normalized stable-mode representative.  
**Lean:** 🟡 partial first algebraic formalization.  
**O.W.L.:** 🐇 P (61).

## Result and scope

Thomas Bellotti's Section 5 conjecture asks whether failure of continuous extension of the stable mode can occur only when a relaxation parameter equals 2. We give a rational D1Q3 scheme with \(s_2=1\), \(s_3=9/5\), and \(C=-1/2\), for which the stable eigenvector normalized by its conserved-density component \(e_1^T\varphi_s(z)=1\) has a simple pole at \(z=-1\).

There is an important geometric distinction. The projective stable eigenline itself **does** extend continuously at this point: it has the finite representative \((0,3/5,1)^T\). The result is therefore a counterexample to componentwise extension in Bellotti's conserved-density normalization, not a counterexample to continuity of the projective line as a subspace. The manuscript states this distinction explicitly.

## Exact claims

- D1Q2 observable-kernel rigidity for all non-conserved relaxation parameters in \((0,2)\).
- Standard orthogonal-moment D1Q3 observable-kernel rigidity in the same strict relaxation range.
- A non-orthogonal rational D1Q3 counterexample with exact bulk characteristic polynomial and Schur–Cohn/SOS stability certificates.
- At \(z=-1\), the spatial roots are \(1/2\) and \(5\); the normalized stable eigenvector has residues \(-27/10\) and \(-9/2\).
- The projective eigenline has a finite analytic representative at the endpoint.
- The conserved-density Dirichlet functional retains the response pole, while the bounce-back row cancels it.
- A general W-orthogonality rigidity criterion and an interior-root amplification identity.

## Formalization status

The supplied Lean 4.36.0 package reports 22/22 successful build jobs, zero sorry/admit, and standard core axioms. Source inspection confirms that Lean formalizes the exact algebraic core: rigidity identities, matrices, determinant factorization, Schur–Cohn/SOS certificates, endpoint kernel vector, and rational tangent/residue identities.

Lean does **not** formalize the analytic implicit-function branch, the meromorphic limit/residue definition, projective-line topology, or the full Kreiss–Lopatinskii response argument. The Lean result is partial and is recorded as such. The independent SymPy verifier passes all 4 suites. Repository CI rebuilds the Lean package, audits axioms, replays SymPy, and compiles the manuscript.

## Reproducibility

The source archive is stored as ordered base64 parts in this directory. CI reconstructs and SHA-256 checks **source.tar.xz**, then extracts the paper, verifier, Lean project, and toolchain. The GitHub release attaches the compiled PDF and reconstructed source archive.

- CI: [bellotti-lbm-stable-mode.yml](../../.github/workflows/bellotti-lbm-stable-mode.yml).
- Primary source: [Bellotti, arXiv:2507.13108](https://arxiv.org/abs/2507.13108), Section 5; [journal version](https://doi.org/10.1051/m2an/2025098).

## Priority

Mathematical priority is 🟡 provisional first for the scoped normalized-mode counterexample. Lean priority is 🟡 partial first for the exact algebraic package. See [PRIORITY.md](PRIORITY.md) for the search scope and caveats.

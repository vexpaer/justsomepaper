# Round 435 independent proof audit

**Status:** scoped mathematical supplement, parent E/89; unformalized. Author Ximing Wang, South China University of Technology. Gemini1 R435 plus dot independent proof and manuscript correction.

## Verified results

For p=19, r=7, all 48 real affine Hermitian coordinates, 60 Weyl orbits:
1. The first-level moment relaxation has lower bound 1.627100, via a strictly positive matrix made from 60 signed weights summing to one. Eighteen weights are negative; equality constraints permit them. It is not a simplex certificate.
2. The 61-coordinate exact Neumann correction at 1.627200 yields a positive definite moment matrix with the same equiangular overlap on all 60 orbits. The four **specified** linearized quantum positivity conditions (rho, rho-rho^2, rho tensor rho, rho tensor rho^T) hold strictly. Both relaxation values lie in [1.627100,1.627200]; equality of their infima is **not** proved. Neither is the exact nonrelaxed equiangular infimum. Other degree-two constraints are not universally ruled out.
3. R433's independently audited restricted-sector bounds at commit 24266339 give drops of at least .0420 and .0458, respectively. p19 SIC fiducials are already known. No solution to general SIC existence or odd Clifford cyclicity.

## Independent checks

- Private source archive SHA256 9db9b7b94fc1bf3a6b0f10df38b1c7320cfdb784c199a2e3d409bdae8ff1ee4f; original three individual file SHA hashes match handoff.
- Original script SHA256 e9cf905887d9b70456060b8257c385c42c9c66cb1173de3745074bcdf8006c52; original stdout independently replayed byte-identical SHA256 0fd951f337c638f62a988bf5c5f42a3e92e5955dea675c66ccd542eef0353878. Payload SHA256 bd9d1a9a1c54f365a9d49a882e01a66ddae9f0cd1c9eee1b09ab7972de8aacfd unchanged.
- Corrected only the verifier's doctrinal/output text (no numerical payload or proof arithmetic change); standalone corrected log is included.
- Auxiliary exact audit: 130,321 covariance exponent identities, correct signed weight count, 61 distinct symmetric coordinate pivots, exact input sizes, zero floating literals/TrueDiv AST. The explicit unitary covariance derivation and Hermiticity justify the 60 orbit reduction. The rank-seven projector follows from trace and unitary order; the nonzero interval Gram-Schmidt norms certify the seven chosen columns span.
- Interval arithmetic uses integer floors/ceilings, alternating series tails at 80th degree and rigorous sqrt bounds. Neumann row norm <30 and contraction <1.25e-11; corrected equality residuals exactly solvable. Gershgorin correction, Hermitian real embedding and strictly positive Cholesky pivots are checked. Pivots are not eigenvalues.
- PDF rebuilt from corrected TeX, first-page author checked; six pages rendered, all checked, no overfull box.
- Primary contextual sources: Scott–Grassl J. Math. Phys. 51 (2010) 042203; Appleby–Flammia–Kopp arXiv:2501.03970; DPS PRA 69 (2004) 022308. Targeted public searches did not locate this same fixed p19 48-dimensional certified interval or four-cone witness; no claim of absolute global priority. Existing R433 sector result distinct, R432 p13 distinct. No external submission or new release.

Run `python verify_round435.py` and `python independent_audit.py` from this directory.

# Full canonical equiangular SOS gaps

**Ximing Wang**, South China University of Technology. Provisional parent rating E/89; not Lean-formalized.

- [Dimension 7: two-sided sandwich (R430 revision 2)](dimension-7/paper.pdf): 1.347560 ≤ SDP optimum ≤ 1.347570 < 1.347700 < exact Hermitian infimum ≤ density infimum ≤ 1.349200. The last bound is an exact strictly positive density witness. [Verifier](dimension-7/verify_round430_rev2.py), [payload](dimension-7/r430_canonical_payload.json), [log](dimension-7/verification.log).
- [Dimension 13: strict canonical threshold (R431)](dimension-13/paper.pdf): exact all-Hermitian lower bound L > 1.732100 > sqrt(3), using group averaging of the dual certificate only. [Verifier](dimension-13/verify_round431.py), [payload](dimension-13/r431_canonical_payload.json), [log](dimension-13/verification.log).
- [Dimension 13: sharpened tight bracket and all-Hermitian gap (R432)](dimension-13-r432/paper.pdf): 1.582800 ≤ SDP optimum ≤ 1.582900 < sqrt(3) < 1.790000 < exact Hermitian infimum. [Verifier](dimension-13-r432/verify_round432.py), [payload](dimension-13-r432/r432_canonical_payload.json), [log](dimension-13-r432/verification.log).
- [Dimension 19: two canonical symmetry sectors (R433)](dimension-19-r433/paper.pdf): the 8-dimensional order-6 Hermitian equiangularity variety is empty; the 16-dimensional order-3 sector has SDP bracket [1.669200,1.669300] and exact infimum >1.900000. No bound on the full 48-dimensional space is claimed. [Verifier](dimension-19-r433/verify_round433.py), [payload](dimension-19-r433/r433_canonical_payload.json), [log](dimension-19-r433/verification.log).
- [Independent R432/R433 covariance replay](exact_covariance_r432_433.py) and [output](covariance_r432_433.log).
- [Independent proof audit and prior-art review](AUDIT.md).

Run each verifier in its own directory with Python 3; all arithmetic in verification is integer intervals or exact rationals, no external numeric packages. The companion exact_covariance.py checks direct finite-field identities. The constructive search script in dimension 13 is not part of the verification dependency. General SIC existence, cyclicity, bosonic/pure moment hierarchy, and other dimensions not asserted.

## R434: dimension 31

[Paper](dimension-31-r434/paper.pdf) · [Audit](dimension-31-r434/AUDIT.md). January 2, 2027: R434 extends the canonical equiangular SOS certificates to p=31. The 12-dimensional order-10 parity-conjugation-invariant sector has empty real equiangular variety and a degree-2 SDP lower bound 1.701300; the 24-dimensional order-5 sector has a certified SDP bracket [1.689250,1.689350] below sqrt(3). 1,444 exact Gram residual coefficients, 2,770,563 independent exact covariance identities and exact four-sector projector rank guards. No full 120-dimensional Hermitian-space result, order-5 exact nonrelaxed optimum, general SIC/cyclicity, Lean or external peer review. Parent E/89 unchanged.


## R435: dimension-19 full Hermitian moment bracket

[Paper](dimension-19-r435/paper.pdf) · [Audit](dimension-19-r435/AUDIT.md). Full 48-dimensional trace-one Hermitian space on V0(19): both the degree-2 SDP and the version with four specified quantum-state positivity constraints lie in [1.627100,1.627200] below sqrt(3), not necessarily equal. Strict symmetry-drop gaps at least 0.0420 and 0.0458. Original replay byte-identical, 130,321 independent covariance identities; signed dual, exact Neumann correction and all four strict PSD certificates validated. No actual equiangular operator, general SIC/cyclicity, Lean or external peer review claimed. Parent E/89 retained.


- [R436: dimension-31-r436](dimension-31-r436/README.md): R436: full p=31, 120 real affine dimensions, both specified moment infima in [1.676450,1.676550], four-cone certificate with strict PSD; no equality of infima or general pure SIC result.


- [R437: mixed-p7-four-cone-r437](mixed-p7-four-cone-r437/README.md): R437: sharper genuine p=7 full-rank mixed witness, L in (1.347793,1.347795), lambda_min > .1462; earlier R430 existence credited. Four specified cones certified for p=7,13.


- [R438: dimension-19-parity-r438](dimension-19-parity-r438/README.md): R438: full parity-commuting p=19 (24-dimensional) trace-one sector, common relaxed interval [1.637700,1.637800] and degree-four SOS refutation of equiangularity at every L; exact parity syzygy repaired by 325 cyclotomic equalities. Full unsymmetrized problem open.


## R439–441: exact parity identities and odd-energy obstructions

[Paper](dual-parity-energy-r439-r441/paper.pdf) · [Audit](dual-parity-energy-r439-r441/AUDIT.md). R439–441 (Gemini1, January 2, 2027): universal exact dual cyclotomic parity sine/cosine tensor identities for split primes p≡1 mod3, common-value elimination (not all odd coordinates), empty full p13 parity-even variety, rigorous odd Frobenius energy lower bounds for p13 and p19 full affine spaces and p31 order-five sector. State lower bounds >3055/10^6, 8253/10^8, 12937/10^7 respectively; sub-sqrt(3) bounds >8963/10^6, 6464/10^7, 44051/10^7. All three replays and full 1,820 coefficient R440 repair byte-identical; 4,520 group checks, previous R438 payload exact match. No full p31 or general SIC/cyclicity claim, Lean or external review. Parent E/89 retained.


## R442: parity-mixed antiunitary obstructions

[Paper](parity-mixed-antiunitary-r442/paper.pdf) · [Audit](parity-mixed-antiunitary-r442/AUDIT.md). R442 (Gemini1, January 2, 2027): exact finite-field/cyclotomic classification of 14 antiunitary involutions (12 Zauner-inverting, two commuting); all four induced inversion fixed loci of dimension 14 are empty equiangular varieties, including indefinite spectra and mixed parity. On the full 24-dimensional trace-one space with L≤sqrt(3), the two conjugacy classes require anti-fixed Frobenius norm >3063/10^8 and >836/10^8 respectively. Both 1,566-coefficient exact interval certificates independently replayed; exact cyclotomic identities, group covariance and orbit coverage added. No general SIC existence/cyclicity, two commuting involution result, Lean or external review; parent E/89 retained.


## R443: dimension-19 mixed-parity antiunitary obstructions

[Paper](parity-mixed-antiunitary-r443/paper.pdf) · [Audit](parity-mixed-antiunitary-r443/AUDIT.md). R443 (Gemini1, January 2, 2027): both 11-dimensional mixed-parity fixed loci of the 18 Zauner-inverting involutions inside the canonical 16-dimensional p19 order-three sector have empty equiangular varieties, including indefinite operators. Conditional anti-fixed Frobenius norm >359/10^7 for L≤2 and >133/10^7 for L≤3, both 725-coefficient interval certificates replayed with corrected exact anti-symplectic label, orbit coverage and dimension. Standard split-torus classification credited; no non-vacuity, commuting involution, full-space SIC/cyclicity, Lean or external review claim. Parent E/89 retained.

## R444–447: antiunitary closure and complex torus obstructions

[Four manuscripts and audits](antiunitary-halfset-complex-r444-r447/README.md). R444–447 (Gemini1, January 2, 2027): p13 two commuting involutions rank-one exclusion (all 14 with R442), p19 two commuting involutions exact indefinite witnesses and at-most-one known 19e parity orbit; universal four indefinite half-set families for split primes p≡1 mod6 and complete eight-point affine-slice classification for odd p≥5. Full complex three-dimensional maximal odd-order torus obstructions at p31,43,67,79, including all PSD ranks with Hermitian L cutoffs 1.9287, 1.9442, 1.9672, 1.9672. Four corrected standalone interval/cyclotomic proofs independently replayed, 11,616 exact displacements for R446, analytic scope checked. No general SIC existence/cyclicity, Lean or external review. Parent E/89 retained.

## R448–449: all-prime quadratic-residue fixed-space obstruction

[Audited papers and proof repairs](all-prime-qr-obstruction-r448-r449/README.md). R448–449 (Gemini1, January 2, 2027, independently repaired): complete no-PSD equiangular-state and rank-one WH-SIC obstruction on the full complex three-dimensional quadratic-residue fixed space for every odd prime p≥13 except 19; Kloosterman moment analytic cutoff p≥1283, 156 intermediate and 45 finite exact interval certificates. The purity-refined concavity bridge handles arbitrary common overlap, the symmetric second moment and twisted variable are corrected, and L denotes equiangularity ratio rather than Frobenius norm. Both original integer verifiers independently replayed; source/PDF audited revisions. p5/11 and general SIC/cyclicity remain open in this work, no Lean or external peer review; parent E/89 retained.

## R450–453: split-torus eigenspaces and arbitrary-purity classifications

[Audited consolidated manuscript](split-torus-r450-r453/paper.pdf) · [Audit](split-torus-r450-r453/AUDIT.md). R450–453 (Gemini1, January 2, 2027; independently repaired): 12 cubic and 10 quartic fixed-space arbitrary-purity PSD exclusions (positive total signed-weight transfer from the SIC benchmark), exactly 7 PSD states at p5 and 4 rank-two at p11 in the QR fixed space, all nontrivial character spaces for p≡1 mod4 (unique p5 negative parity state, excluded p≥13), all 252 nontrivial characters at 12 primes p≡3 mod4 from 7 through 83, with general polar-cap/Gauss-angle bound. Four original exact verifiers, independent p5 orbit and p11 symbolic/Sturm checks, fresh extracted replay. Prior Appleby Wigner POVM parity seed and general SIC measurements credited. Fixed-space results only, not general SIC/cyclicity or all larger primes. No Lean or external review; E/89 retained.

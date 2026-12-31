# PC-90950 — consolidated review materials for issue #10114 (R289/R290)

Ximing Wang, South China University of Technology.

This is a **review snapshot, not a new mathematical result or a replacement paper**. It gathers the three already-public, previously submitted versions into one directory and one commit, with the exact original manuscript, verifier, and certificate bytes preserved. The source manifest records each original Git blob SHA-1 and SHA-256. The three original versions are:

1. [Universal three-cycle duals (R287)](cayley-weyl-three-cycle-duals/paper.pdf), source commit `8eb9b768faea4784f3ccdd97afda96e94dc6bb17`.
2. [Corrected multi-coset duals (R289)](multicoset-corrected-duals/paper.pdf), source commit `04c8655dd3ebb28838d5a4033d5e2acd3b602d0c`.
3. [Exact signed trace subtraction / five-cycle duals (R290)](exact-traceless-five-cycle-duals/paper.pdf), source commit `cb797e43aeff6b486ae7c6c09dc0c0efe523c1c5`.

## Claim-to-proof and verifier map

All statements are conditional on SIC existence and the stated prime-order local-kernel reduction, for odd dimension d=AQ, Q the full power of largest prime q, gcd(A,Q)=1, p_min(A)≥5, Q<A<4Q−5 and 3A≤10Q. Issue #10114's claimed full cyclicity windows and five R290 dimensions are restricted to dimensions with at least three distinct prime factors. The underlying R289 finite certificate also includes d=95749=23²·181 (A=529, Q=181), which has only two distinct prime factors and satisfies R289's own hypotheses; it is an additional finite local-dual verification, not one of the five R290 dimensions or a modification of the submitted claim. The claimed cyclicity is for every odd-order subgroup of the projective unitary Clifford stabilizer; it is not a solution of PC-90950 in full.

| Claim in #10114 | Proof in this snapshot | Verification |
|---|---|---|
| Prime-order local reduction; three-cycle finite dual test and asymptotic 2.83 sufficient ratio | R287 paper, local reduction and uniform/census sections | R287 `verify.py`: 3,110 out of 3,658 eligible dimensions d≤200000; 168,660 exact completion checks; eight literal histograms |
| Full cyclicity for A≥10^8, A/Q≤2.845 | R289 paper, Scope and local reduction; uniform cutoff theorem | R289 `verify.js`, `certificate.json`: explicit rational cutoffs, three Fourier grids, 18 finite tests |
| Full cyclicity for p_min(A)≥11, A≥10^12, A/Q≤2.950 | Same R289 cutoff theorem, stronger least-prime assumption | Same exact rational threshold certificate |
| Nonprincipal-only exclusion p_min(A)≥7: (A≥10^8, A/Q≤3.090), (A≥10^9, A/Q≤3.110), (A≥10^10, A/Q≤3.116) | R290 paper, Independent certificate theorem | R290 `verify.js`: 131072-node grid; three strict rational comparisons |
| Full cyclicity at d=6721,55759,47879,35207,30199 | R290 paper, finite table and exact signed trace subtraction, using earlier principal dual | R290 `verify.js`: all 30 comparisons including intentional negative controls; principal and new nonprincipal tests pass on precisely these five stated dimensions (no exhaustive census claim) |

R290's uniform bounds exclude only the two nonprincipal eigenspaces. They must not be promoted into full uniform cyclicity. The prior principal dual is needed for the five specified finite dimensions. Claim scope, priority notes and AI assistance disclosures in the manuscripts are preserved.

## Reproduction

From this directory (standard Python 3 and Node.js BigInt; no third-party packages):

```sh
(cd cayley-weyl-three-cycle-duals && python3 verify.py)
(cd multicoset-corrected-duals && node verify.js)
(cd exact-traceless-five-cycle-duals && node verify.js)
```

Fresh exact replay outputs are in `replay/`. Each of the three commands ran successfully on December 27, 2026 UTC. In R290, false individual comparisons are intentional controls and are not claimed as full certificates. No Lean verification or expert peer review is claimed. The original records and their licenses remain unchanged.

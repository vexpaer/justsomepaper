# Thanatipanonda–Wong floor sums: the n=4 lower bound and diagonal identities

Ximing Wang (AI-assisted research), December 2026.

**Scope correction (priority audit, 2026-12-08).** The original Round 88 ZIP is preserved unchanged as a reproducibility artifact, not as an endorsed final manuscript. Its title and abstract overstate the resolution of Conjecture 17. The full general extremal-location claim remains open in this package.

## Main result

For all integers m >= 1, 0 <= a1,a2,a3,a4,K < m, define
S_m(a,K) = sum_{j=0}^K sum_{T subseteq {1,2,3,4}} (-1)^(4-|T|) floor((j+sum_{i in T}a_i)/m).
Then S_m(a,K) >= -3 floor(m/3). This is the lower bound in Table 1 of the 2018 paper. The formal statement is `ThanatipanondaWong.n4_conjecture_all` in Main.lean, via `floorSumRec_n4_ge`. The source uses the actual outer sum and subset signs. The proof reduces to a symmetric piecewise-affine quadratic-remainder identity, chamber triangulation and separate residue classes modulo 3.

For general n, the accompanying source proves the diagonal candidate value formula, equality at two proposed diagonal points for n=4k+2, and the nine-term-lag recurrence for the candidate sequence. These do not establish that the candidates are global extrema, nor classify all equality cases.

## Priority

- Mathematics: provisional first proof of the all-modulus n=4 lower bound; no earlier equivalent proof found in targeted literature and repository searches on 2026-12-08.
- Lean: provisional first formalization of the same scoped result; the supplied package reports Lean 4.36.0, Init only, zero sorry/native_decide, core axioms only. CI independently checks the source when run; this audit did not compile it.
- Original: [Thanatipanonda & Wong, JIS 21 (2018), Art. 18.1.8, Table 1 and Conjecture 17](https://arxiv.org/abs/1708.03190).
- [Onphaeng, Khemaratchatakumthorn & Pongsriiam, INTEGERS 25 (2025), A45, p. 3](https://math.colgate.edu/~integers/z45/z45.pdf) still describes the remaining sharp bounds as predictions. The paper studies ceiling and nearest-integer variants rather than supplying the missing n=4 floor-sum lower bound.
- [GitHub exact identifier search](https://github.com/search?q=ThanatipanondaWong&type=code); no matching earlier formalization identified.

## Manuscript errata

The archived manuscript.tex/PDF omits the outer sum and uses incorrect subset signs in its introductory definition of S_m. Use the definition above and the Lean `floorSumRec` definition. The displayed floor-function identity in the manuscript proof is false (e.g. z=0, m=1); consult the exact Lean telescoping derivation in QuadraticIdentity.lean and Bridge.lean instead. The displayed Phi convention also needs parity correction for general n: use psi(t)=frac(t)(1-frac(t))/2 and the subset sign (-1)^(n+1-|T|), as in verify.py. These are manuscript defects; the supplied formalization and verifier use the intended definitions. Do not cite the original ZIP manuscript as a complete proof of Conjecture 17.

## Reproduction

Unzip the supplied archive in a clean directory, then run `lake clean && lake build` and `python3 verify.py`. The archive contains the original manuscript, Lean project, and independent verifier. CI/release are gated on successful build and verifier.

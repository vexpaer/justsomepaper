# Dot independent mathematical review, 2027-01-02

The Gemini1 R448 and R449 private ZIP originals had exact SHA-256
`369d89589c95ec425ef6a0e9f38c7b469d63fb78e26e5b872edff599b5881011`
and `a9480437f5e6eee8c66fa0b8f4db965ab4bc6bb5e36f84c1ed5a57b4666cbb3c`.
Both original standalone verifiers were independently replayed with Python -I;
their deterministic digests were respectively b52e499473de550176c9c96c66a12343a5d2f74060481721fbbca93f5a251189
and c651b0d702a8293b3cafcf4de4c02cc348c881cefc15244f1bcb7ef13bc82b59.
The unchanged scripts have zero float literals and true division operators.
R449's 45 records embedded in the script equal its external JSON exactly,
all listed displacement labels are nonzero. The directed rounding, cosine
Taylor and integer LDL factorization were checked. 156 intermediate and 45
small primes exhaust the finite range; the infinite threshold uses analytic
moment estimates. The published PDFs/TeX are corrected revisions, not the raw
private originals. The original certificate scripts and numerical records are unchanged.

## Mandatory mathematical repairs applied before publication

1. R449 initially defined “PSD equiangular” at the pure-state benchmark
   gamma=1/(p+1), which by Parseval forces rank one. For a common overlap gamma,
   set r=sqrt((p+1)gamma) in [0,1] and B=(p-1)/p. Purity is
   Tr rho² = 1-B(1-r²), so the localization argument gives
   ||rho-sigma||_F² <= 2 delta_p - B(1-r²).
   Parseval and the reverse triangle inequality yield E_p(r) <= this bound.
   F(r)=E_p(r)-2 delta_p+B(1-r²) is concave, since its quadratic coefficient
   is -2(p-1)/(p(p+1)). At r=0, F>= B-2 delta_p>0 for p>=211:
   delta_p < (15/196)(28/13). The verified benchmark inequality gives F(1)>0.
   Thus every r is excluded. This independently repairs the arbitrary-rank
   claim for BOTH analytic and intermediate ranges without changing numerical
   certificates. Finite B matrices already exclude arbitrary common overlaps.
2. Corrected symmetric Kloosterman second moment to p²-2p-1; the untwisted
   K(a,1) moment is p²-p-1. The larger number, because the quartic coefficient
   b is negative, still gives the original conservative numerical bound.
   Independent exact multiplicity checks at ten primes confirm the identity
   in addition to the elementary proof included in the manuscript.
3. Corrected twisted fourth moment variable: K(x)=Kl(x,1), with
   Kl(t,t)=K(t²); sum_t Kl(t,t)^4=sum_x(1+chi(x))K(x)^4.
   The R448 cohomological derivation and original verifier use this correct
   variable. The published R449 now spells it out, not the erroneous
   chi(t)Kl(t,t)^4 formula. R448 wording clarifies the compressed displacement
   matrix and the quadratic Gram rank at most two.
4. L=sqrt(3(p+1)gamma) is equiangularity ratio, not Frobenius norm.
   The positive signed-weight certificate B excludes L below its threshold;
   a Frobenius claim of the same numerical value does not follow.
   For p5,11 no higher-rank existence conclusion is made.

Rechecked closest prior work: Scott–Grassl arXiv:0910.5784, Appleby et al.
arXiv:2112.05552 and Appleby–Flammia–Kopp arXiv:2501.03970 for known fiducials
and symmetry; Fu–Wan arXiv:math/0409372, arXiv:0812.4994, Katz 1988 and Deligne
1980 for monodromy/moment tools. Targeted searches for maximal quadratic-residue
fixed-space Kloosterman obstructions found no equivalent all-primes statement.
No claim of exhaustive global priority. This is a fixed-space result only,
not a resolution of general SIC existence or full Clifford stabilizer cyclicity.
Parent E/89 retained; no Lean proof or external peer review.

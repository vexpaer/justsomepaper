# Independent audit of R450–453

Original private source archive SHA256 (exact bytes retrieved through authorized Drive; originals remain private):
- R450 0be0d1655d746ce4ea914d57e5311458a3ad3afd31bc9b8404aa9fbd5e706134
- R451 ac3b01c1c86662aa258a4c963dc97b2311d9ef060bf2e6bbfffc3ff06551c1a5
- R452 fbced2bf80c6ae9bee03200c07436cb29745f7953a70a2df76247fcfa00a9b2f
- R453 ae5943c82b95b3db0592c46afb5cbc1f75a19ca1bf0b679015383474c936f337

Each original standalone verifier replayed and reported its original exact digest. The supplementary checks verify embedded vs external weights, nonzero labels, sign/character counts, p5 orbit action and p11 symbolic factorizations. Repairs in the consolidated manuscript:
1. R450/451 matrices certify the benchmark; the positive sum of signed weights extends exclusion to every smaller common overlap, hence every PSD density state. No claim for indefinite Hermitian operators with larger gamma. Automatic purity only at SIC benchmark; mixed localization from rho²≤rho.
2. Corrected R450 erroneous low-prime parity claim: a prime p>3 cannot have pure parity-eigenvector SIC because the integer signed sum would equal (±p−1)√(p+1). The 7-dimensional QR eigenspace is not the cubic/parity one. The quartic non-Hermitian converse holds for every p≡5 mod 8 using the compressed shift on |0>. Cubic character substitution requires a≠0. LDL pivots distinguished from eigenvalues.
3. R452 checked all 4,096 sign patterns independently and all 120 symplectic transformations, plus exact symbolic autocorrelation branches, remaining real/imaginary equations and Sturm isolation. The equal d1,d2 and zero bottom minor describe B3 only; Fourier images have different diagonals but preserve rank and positivity. Appleby quant-ph/0611260 Section 7 establishes the Wigner POVM parity seed; Kalev–Gour 1305.6545 general arbitrary-rank measurements cited, not a new seed claim.
4. R453 corrected the angle derivation to sin²φ=1−x²/(x²+y²)≤1−x²≤8/(p+3), since Bloch norm≤1. All 126 conjugate pairs covered, no larger-prime or unrestricted SIC claim.

Fresh extraction and replay of all four original scripts and independent checks passed. The signed six-page PDF was rendered and all pages visually reviewed. No Lean, external review, or global priority assertion. Source scripts are exact, not proof of broader claims in their original docstrings.

Replay:
[CERTIFIED] R450_SHA256=85bb0222b617baa3886f69e7770e4962434494ffab5e3eadc2d52a304a723fe2
[CERTIFIED] R451_SHA256=225c10c4c6cd6cd3acc763770b7a9ee97a2f1e5df83922f55e4e5793afbbc891
  ALL ROUND 452 CHECKS PASSED.
  ALL ROUND 453 CHECKS PASSED.
<unknown>:13: SyntaxWarning: invalid escape sequence '\d'
<unknown>:13: SyntaxWarning: invalid escape sequence '\d'
450 12 prime certificates 670 nonzero displacement labels exact JSON equality
451 10 prime certificates 2025 nonzero displacement labels exact JSON equality
450 1ab676dccd72303cf98ced142fa3f35b0ea695c5b9c470a3f5689de47d3ce64a AST zero Float/TrueDiv
451 4153bb5ac3bbafd198ac38009b1ed0f2b931fc8b050f4a2aa8a16524b8ffa331 AST zero Float/TrueDiv
452 fb2adeddf36a5f8f6bba8ad7cdff2b6ace7eb96dfb1727b7658880c425c8aa50 AST zero Float/TrueDiv
453 9459e17ab1fa9c8dc8179a8758c26b9416dd954a5ce71b099295962d39ed01d0 AST zero Float/TrueDiv
p5 independent complete sign-vector census 4096; SL2 120; orbits [(2, 15), (4, 6), (6, 1)]
A [c*(2*Sa + 7*c), (Sa**2 + 4*Sa*c - Sb**2 + 32*c**2)/4, 2*(-Sa**2 - Sb**2 + 224*c**2 - 220*c + 50)]
B1/B4 (-Sd + 2*c)**2/2
B1/B4 (-Sd + 2*c)**2/2
B3 [(Sd**2 + 12*Sd*c + 16*c**2)/4, -(4*Db*s - Sd**2 + 4*Sd*c - 4*c**2 + 4*s**2)/2, -(-Db**2 - 4*Db*s - 2*Sd**2 - 8*Sd*c - 20*c**2 + 8*s**2)/4, -2*Db**2 + 117*Sd**2 - 220*Sd - 28*c**2 - 20*s**2 + 100]
B3 all imaginary equations and remaining real equations checked symbolically
B2 diagonal difference exact: 2*sqrt(11)*(Db + s)/11
Sturm root count in (0,1/12): 1
ALL FOUR SCOPED REPORTS REPRODUCED

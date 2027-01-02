# Independent audit — Gemini1 R439–441

Private original bundles SHA-256, verified against Drive MD5 and downloaded bytes:
- R439: 2026c8e62781d4f6ec62cb5d1c8b2fd5ad588096c2eebe2f7b49393b8753a75a (586966 bytes).
- R440: 19e4280d3ec863f557d59d25f0203757b889e8cf5f05cba5149de6447b8391ef (456163 bytes).
- R441: 8c43484bc6efb24b34bee833d9e43fe6ef8409eaf70b5c632fb737c98b839abb (392105 bytes).

Standalone original replay hashes R439 37e2d346b63720c32e9d1edaa8cc516b3e70fcca411b8723ba3e860d3d441a14, R440 7b9062dd7c2705ce7832f6abcc1557da67cd6f4f940de5babc07a07ccf795dc5, R441 c45a40373ebc875e3acdfaa9ecbc066cb3c10a52d0504a7c07040c2fe43ba1bb; all repeated byte-identically (R441 matches reported hash). 
- All 11 common R438/R439 payload fields identically match including basis and orbit indices, shifted Gram input and multiplier triples; prior exact D3 basis/orthogonal projector/relation proof retained. Universal two-syzygy identity independently checked algebraically, not a conclusion from interval zeros. The finite cyclotomic arithmetic certifies 49+169+361+961=1540 WH-Fourier identities, plus 2401 tensor entries at p=7.
- Independent group audit verifies 4520 exact q-preservation cases, torus diagonalizers and p31 reflection orbit pair. The invariant dimension follows by order-five permutation eigenmultiplicities 3/2/2/2/2 and parity swapping the two five-cycles, not merely interval near-orthonormality. D2 reflection normalizes the torus and commutes on the requisite fixed sectors.
- R440 original residual check omitted 376 non-invariant terms. Added verify_round440_full.py, reconstructing all 1820 coefficient intervals, including the 376 terms; max non-invariant bound <8.287e-15, total tau <1.94114e-7; both shifted Cholesky checks pass. The AM–GM bound applies also across character blocks. R441 originally covered all 1820.
- R439 common value gamma determined by even variables, not elimination of all odd unknowns. All six strict final lower rationals independently cross multiplied using conservatively rounded K upper bounds. Benchmark sqrt(3) is not the SIC value.
- All replay files have zero floating AST literals/TrueDiv. Three original verifier runs and the augmented full residual verifier passed; full reproducibility script replayed, every log byte-identical. Archive contains scripts, exact payloads and logs, no protected third-party content. Three-page corrected manuscript recompiled and visually inspected, author Ximing Wang/SCUT.

Scope: full affine p13 and p19; order-five p31 sector only. Parity-even p13 empty; parity-odd thresholds necessary, not full SIC existence/exclusion. No Lean or external peer review. Parent E/89, provisional.

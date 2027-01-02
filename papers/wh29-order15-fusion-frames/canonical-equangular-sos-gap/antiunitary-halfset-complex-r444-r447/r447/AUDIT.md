# Independent review, 2027-01-02

Gemini1 / G1-01. Dot independently downloaded the exact supplied private handoff, verified the standalone certificate outputs against the supplied version digest and checked the analytic proof scope. Ximing Wang, South China University of Technology, verified in PDF and TeX; AI assistance disclosed. R447 certifies full complex three-dimensional maximal odd-order split-torus subspace for p=31,43,67,79. Both strict positive 9×9 quadratic intervals eliminate arbitrary-rank PSD and complex rank-one SICs; Hermitian L cutoffs 1.9287,1.9442,1.9672,1.9672 respectively. Signed affine integer weights may be negative, but their sum is positive and exact proof uses signed weighted constant overlaps. PSD bound follows from WH orthogonality and purity≤1. The basis is exact QR/NQR, not a numerical basis nor a smaller real or parity locus.

Prior art: Zauner (1999), Appleby (2005), Scott–Grassl (2010), Appleby–Bengtsson–Dumitru–Flammia (2017), Kopp and related SIC classification literature. Prior finite fiducial constructions and group theory remain credited; the claim is the specified exact obstruction/classification, not general SIC existence, cyclicity, or global novelty certainty. No unrestricted solution or external review. AST audit zero floating literal or true division. Original receipt hash and standalone output below.

```
15426375a9f10ac93dc4ba47542fa2685ccd4597561a16729e11ab671f7c9e15  ../r447.zip
3a45b4073cfc3b18d07482616e95057bddc6d38b2f961c3160eb4f5ef2eb8899  verify_round447.py
9de8ddfb5a3d36639a5cd791524efac8f4fb55f93ae6e0824f10b4468123a406  paper.tex
2d2b74ea3527d1651e85cb13afe85cc2dbcab38a41a5c24de1c31dce54d90e85  paper.pdf
684d56579d804921567686bc75c8a40124f53114eba15259a23251062d95135c  actual.log
=== Round 447 Pure-Integer Interval Verifier (Complex 3D Split-Torus Obstructions) ===
[PASS p=31] m=15, WH_cov=OK, dim=3, sum_w=4375, ||w||_1=9781, LDL^T(A_p) d_min>=3.1291, LDL^T(B_p) d_min>=9.7762, delta_1>=0.010019, delta_Herm>=0.003339, PSD_ruled_out L<=1.9287 (>sqrt(3)).
[PASS p=43] m=21, WH_cov=OK, dim=3, sum_w=5455, ||w||_1=14827, LDL^T(A_p) d_min>=2.9451, LDL^T(B_p) d_min>=12.6197, delta_1>=0.006609, delta_Herm>=0.002203, PSD_ruled_out L<=1.9442 (>sqrt(3)).
[PASS p=67] m=33, WH_cov=OK, dim=3, sum_w=7769, ||w||_1=20643, LDL^T(A_p) d_min>=1.8396, LDL^T(B_p) d_min>=4.2768, delta_1>=0.004795, delta_Herm>=0.001598, PSD_ruled_out L<=1.9672 (>sqrt(3)).
[PASS p=79] m=39, WH_cov=OK, dim=3, sum_w=8951, ||w||_1=20687, LDL^T(A_p) d_min>=2.8390, LDL^T(B_p) d_min>=8.6886, delta_1>=0.004737, delta_Herm>=0.001579, PSD_ruled_out L<=1.9672 (>sqrt(3)).
[ALL CHECKS PASSED] Unconditional arbitrary-rank PSD & complex rank-1 WH-SIC obstructions certified on V_0(p)^{C_{(p-1)/2}} for p in {31, 43, 67, 79}.
R447_SHA256 = 87b500e155deb78aa255c564032f24a50d35d3fc68236daf99bbc62768417966

```

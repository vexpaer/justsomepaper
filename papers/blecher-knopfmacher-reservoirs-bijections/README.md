# Blecher–Knopfmacher Reservoir Bijections

**Author:** Ximing Wang.

**Date:** 2026-12-04 · **Mathematical priority:** 🟡 provisional first for both open questions · **Lean priority:** 🟡 provisional first.

## Source questions

Aubrey Blecher and Arnold Knopfmacher, “Reservoirs in Permutations,” *Discrete Mathematics Letters* 18 (2026), 28–33, [DOI 10.47443/dml.2026.111](https://doi.org/10.47443/dml.2026.111). Remark 2.2 (p. 30) asks for a direct relationship between reservoirs in \(S_{n+1}\) and total Quicksort comparisons over \(S_n\). Remark 3.1 (p. 31) asks for a direct proof that total reservoir width in \(S_{n+1}\) is twice the water capacity of the modified permutations in \(S_n\).

## Results

1. **Quicksort ↔ reservoirs.** A computable bijection \(\Psi_n:\mathcal Q_n\cong\mathcal R_{n+1}\) pairs ordered comparison objects for deterministic first-element-pivot Quicksort with reservoirs. It also sends comparison value-span \(d\) to the corresponding wall position \(d\). Hence
   \[
   R(n+1)=C(n)=2n!\big((n+1)H_n-2n\big).
   \]

2. **Water cells ↔ wet columns.** A computable bijection \(\Phi_n:\mathcal A_n\times\{L,R\}\cong\mathcal W_{n+1}\) pairs a unit water cell in the modified permutation \((n+1,\sigma_1,\ldots,\sigma_n)\), with a side bit, with a wet column. It preserves water-cell height as the wet-column position. Hence
   \[
   W(n+1)=2a(n)=(n+1)!\big(n+2-2H_{n+1}\big).
   \]

## Source correction

Remark 3.1's \(n=3\) numerical example gives 16 and 8. The paper's own formula and [OEIS A321853](https://oeis.org/A321853) give \(W(4)=20\) and \(a(3)=10\); 16 is \(R(4)\), the number of reservoirs, not their total width.

## Formalization and verification

The supplied standalone project is Lean 4.36.0, zero Mathlib, five Lean source modules, 1,689 lines and 120 top-level declarations. The build report supplied with the project records 12/12 successful Lake jobs. The source contains no \`sorry\`, \`admit\`, custom \`axiom\`, \`native_decide\`, \`unsafe\`, \`implemented_by\` or \`extern\`; headline theorem axioms are reported as \`propext\`, \`Classical.choice\` and \`Quot.sound\`. Under the intake rule, the reported Gemini build is accepted without a separate local Lean compilation.

The independent zero-dependency Python verifier was run and exhaustively checks both bijections, both refined statistics and recursive Quicksort counts for \(1\le n\le6\). The added CI reconstructs the original Lean ZIP byte-for-byte, runs \`lake clean && lake build\`, audits headline theorem axioms, runs Python checks and builds the manuscript PDF. A release is published only after the main-branch checks pass.

## Reproduction

\`\`\`bash
cat ReservoirsBijections_lean4.zip.b64.part1 ReservoirsBijections_lean4.zip.b64.part2 ReservoirsBijections_lean4.zip.b64.part3 ReservoirsBijections_lean4.zip.b64.part4 ReservoirsBijections_lean4.zip.b64.part5 | base64 -d > ReservoirsBijections_lean4.zip
unzip ReservoirsBijections_lean4.zip -d lean-src
cd lean-src
lean --version
lake clean
lake build
\`\`\`

The five base64 segments preserve the exact supplied ZIP bytes; the release contains the reconstructed ZIP and CI-built PDF.

## Source artifacts

- \`paper.tex\` — manuscript source.
- \`ReservoirsBijections_lean4.zip.b64.part1\` … \`part5\` — exact original Lean archive, segmented for text-safe Git transport.
- \`verify_reservoirs.py\` — exhaustive Python verifier.
- [Original manuscript Doc](https://docs.google.com/document/d/1hSds8M3RDJLAS9araSetdK2p4IQRhsOG9NFHh3d9Hl0/edit) · [Original PDF](https://drive.google.com/file/d/1OiYfDq4NmK-zqVyvyZKmdLbcLNpk40tK/view) · [Drive source folder](https://drive.google.com/drive/folders/1zRUncpTV0pAcLoZJ7LUCtXQkRsKASkYQ).

See [PRIORITY.md](PRIORITY.md) for separate proof and Lean firstness assessments. Scope is limited to the two cited remarks, the specified first-pivot Quicksort convention and the specified modified-permutation model.

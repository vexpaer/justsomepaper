# Bandwidth upper bound for threshold strong dimension and disproof of Benakli et al. Conjecture 3.7

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Priority (2026-12-03): provisional first mathematical disproof; provisional first Lean formalization.** AI-assisted research by Vexpaer & many AI.

Original problem: N. Benakli, N. H. Bong, S. Dueck (Gosselin), L. Eroh, B. Novick and O. R. Oellermann, *The threshold strong dimension of a graph*, Discrete Mathematics 344(7), 112402 (2021), Conjecture 3.7, [DOI](https://doi.org/10.1016/j.disc.2021.112402), [arXiv:2008.04282v1](https://arxiv.org/abs/2008.04282). The original authors state that τ(G_n)=2 and report τ_s(G_2)=4. Their conjecture concerns this specific chain family, not arbitrary graphs.

## Source and scope

- [Original ZIP](ThresholdStrongDim_Lean4_v4.36.0.zip) contains the synchronized manuscript PDF, TeX, four Lean modules (1,042 lines), lake configuration and verifier. The original binary is preserved byte-for-byte (Git blob SHA 5fd03058f5c02e56833a115626cea7cd5572c89e).
- The standalone Google Doc transcription has an erroneous coordinate table; the ZIP's manuscript.tex and Lean/Python coordinates agree. Use the ZIP as the authoritative artifact.
- The source proves the general statement that a finite graph admitting a bandwidth-B layout with 1 ≤ B ≤ N has threshold strong dimension at most B. For the path power, d(u,v)=ceil(|u-v|/B); choosing w=u mod B for u<v yields d(w,v)=d(w,u)+d(u,v).
- For the 21-periodic coordinate model, Lean proves τ_s≤5 and τ≥2 for every n≥1, hence gap ≤3. The model is checked against the manuscript construction; equivalence to the originally published Figure 1 is supplied by the manuscript rather than a separately formalized graph-isomorphism theorem. The independent verifier passes on G_1 through G_6 and checks the 23-vertex, 60-edge base graph and resolving witnesses.
- A direct, coordinate-free coarse bound also refutes the original conjecture: order each 23-vertex copy with its two left junction vertices first and its two right junction vertices last. Arrange the two outgoing connector endpoints just before the right junction, and the two incoming connector endpoints just after the left junction (these labels are distinct in the source). The copies occupy consecutive windows of 23 vertices with overlap of two. Every within-copy edge spans at most 22 positions; the two extra cross-copy edges span at most 5. Therefore bw(G_n)≤22 for all n≥1, τ_s(G_n)≤22, and the original statement τ(G_n)=2 implies gap ≤20. Taking k=21 refutes Conjecture 3.7 regardless of the sharper coordinate-model identification.

## Reproduction

```sh
unzip ThresholdStrongDim_Lean4_v4.36.0.zip
cd ThresholdStrongDim_Lean4_v4.36.0
lake clean && lake build
python3 verify.py
printf 'import ThresholdStrongDim\n#print axioms ThresholdStrongDim.disproof_benakli_conjecture_3_7\n' | lake env lean --stdin
```

Gemini reports Lean 4.36.0, 10/10 jobs, zero errors/warnings, no sorry/admit/native_decide or custom axioms. Independent source inspection confirms the quantified main theorem and standard shortest-walk and threshold definitions; Python verifier ran successfully on 2026-12-03. No local Lean replay was required by the import instructions. CI is configured to replay and audit the original source before publication.

## Priority search

As of 2026-12-03, searches for the original title, "Conjecture 3.7", threshold strong dimension and bandwidth, path powers, exact Lean theorem names, GitHub, Hexagon, and TruReTuring found no earlier equivalent disproof or formalization. Related sources: [2021 survey](https://doi.org/10.1007/978-3-030-77983-2_4), [threshold dimension paper](https://www.sciencedirect.com/science/article/pii/S0166218X20303735). Search coverage is not exhaustive; priority is provisional. No prior authorship is claimed for the original graph family, the threshold invariants, or the known τ(G_n)=2.

Release: CI-gated `benakli-threshold-strong-dimension-v1.0.0`.

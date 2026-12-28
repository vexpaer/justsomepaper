# Unweighted Joint Surjectivity of the Triangle and Quadrilateral Orbit Averages on Near-Circular Ellipses

For an ellipse with squared semiaxes 1+κ and 1−κ, 0<κ≤0.001, the simultaneous unweighted L² orbit-average projections onto the triangle and quadrilateral function-invariant ranges are onto their product. A bounded linear right inverse has norm ≤12/κ, while every bounded right inverse has norm ≥1/(2κ); this is the sharp order as κ→0. The key upgrade is an exact average of the degenerate weight over the order-three invariant dual subspace.

- [Paper (PDF)](paper.pdf) · [LaTeX](paper.tex)
- [Exact bounds verifier](verify_bounds.py) · [Output](VERIFY.txt)
- [Priority and scope audit](PRIORITY.md)

This is a scoped complete operator theorem on already-known ellipses, not a proof of nonlinear Birkhoff–Poritsky rigidity or persistence of rational caustics. It does not identify function-invariant and density-invariant subspaces or assert an inverse on unweighted commutator space. No Lean formalization has been performed.


## Weighted Sobolev and distributional joint surjectivity

[PDF](sobolev-weighted-resolvent/paper.pdf) · [TeX](sobolev-weighted-resolvent/paper.tex) · [exact verifier](sobolev-weighted-resolvent/verify_weighted.py). Gemini2 G2-04 follow-up independently corrected: for fixed finite integer s, degenerate weighted derivative norm admits zero-loss resolvent at 0<κ≤1/[2000(s+1)]; rotation-averaged weights give ordinary H^s adjoint coercivity and joint right inverse in H^{-s}. Explicit H^{-1} right inverse norm≤600/κ for κ≤1/2000. 22 rational inequalities and 101 exact integer-order coefficient checks pass. Prior L² identity and classical ellipse coordinates credited. No positive-regularity right inverse, nonlinear persistence, or full Birkhoff claim; weighted completion can contain poles. No Lean. Provisional A/68.


## Positive-order joint Sobolev surjectivity and finite-order reflection

For every fixed real s>1, simultaneous triangular and quadrilateral orbit-average surjectivity on ordinary H^s with bounded right inverse O_s(κ⁻¹), order-dependent κ interval. Signed negative-order energy, corrected low-frequency edges, Fourier second-variation control. For each fixed N,k and sufficiently small κ(N,k), genuinely nonelliptic normal graphs give simultaneous reflection defects O(ε^(N+1)) in C^(k−1). Cyclic mean-phase constraint ensures exact invariance of Taylor residuals. Prior individual-resonance work credited; no exact nonlinear caustics, fixed-κ all-order or s=1 claim. Independent exact checks pass; no Lean.

[PDF](positive-sobolev-signed-energy/paper.pdf) · [TeX](positive-sobolev-signed-energy/paper.tex) · [Verification files](positive-sobolev-signed-energy/)

## Repeller-weighted resolvent and improved Hardy conversion

[PDF](repeller-weighted-hardy-resolvent/paper.pdf) · [TeX](repeller-weighted-hardy-resolvent/paper.tex) · [Exact checks](repeller-weighted-hardy-resolvent/verify.js). Gemini2 G2-04 independently corrected: fixed real s≥1, κ≤1/[2000(s+1)], repeller-singular weighted single-transfer resolvent ≤10/(13κ). Sharp one-step Hardy identities yield stronger iterated vanishing-jet H^s→L² bound 20/[13κ√(2^(s−1)(s−1)!)]; iterated bound not claimed sharp. Exact jet resonance and corrected six-pole symmetrization obstruction at displaced-pole preimages. Existing A/74 retained, no common unweighted joint inverse, no ordinary s=1 surjectivity or nonlinear persistence, no Lean.

## December 26 — All distinct fixed-order pairs

[PDF](all-fixed-order-pairs/paper.pdf) · [TeX](all-fixed-order-pairs/paper.tex) · [Priority](all-fixed-order-pairs/PRIORITY.md) · [Verification](all-fixed-order-pairs/). Gemini2 G2-04 independently reconstructed and generalized: for every fixed distinct q,r≥3, actual near-circular ellipse joint (1/q,1/r) unweighted L² averages surject onto invariant product spaces for sufficiently small κ>0, with optimal right-inverse norm Θ_{q,r}(1/κ); explicit hexagon–quadrilateral pair 2/κ≤opt≤26/κ for κ≤.001. Exact confocal geometry, analytic IFT, nonzero anchored commutator and weighted-to-unweighted Riesz estimate; 45 rational inequalities verified. General pair L² only, not Sobolev tame inverse or nonlinear persistence. Provisional E/75 (19/18/12/15/6/5, reach +1 for all distinct fixed-order pairs; other axes unchanged); no Lean.

## Simultaneous N-group right-inverse lower bound — December 27, 2026

[Manuscript](simultaneous-ngroup-lower-bound/paper.pdf) · [TeX](simultaneous-ngroup-lower-bound/paper.tex) · [Scope and priority](simultaneous-ngroup-lower-bound/PRIORITY.md) · [Verification](simultaneous-ngroup-lower-bound/).

Any fixed N≥2 distinct reciprocal caustics q_i≥3, necessary inverse norm Ω(κ^{−(N−1)}) if inverse exists; triple (3,4,6) >4/(3κ²), κ≤.001. Conditional, no N≥3 surjectivity. Local A/68, parent E/75 retained. No Lean verification or general-conjecture claim.

## Higher harmonic three-order obstructions (N3 R7) — December 27, 2026

[PDF](three-order-higher-harmonic-obstructions/paper.pdf) · [TeX](three-order-higher-harmonic-obstructions/paper.tex) · [Scope and verification](three-order-higher-harmonic-obstructions/). Necessary inverse norms Ω(κ^-9) for (3,4,6), Ω(κ^-8) for (3,4,5); exact scaled determinants and repaired holomorphic Fourier tail, existential constants. No surjectivity, nonlinear persistence or general N claim. E/75 retained; no Lean.


## density supercritical nonsurjectivity — December 27, 2026

[PDF](density-supercritical-nonsurjectivity/paper.pdf) · [TeX](density-supercritical-nonsurjectivity/paper.tex) · [Verification and scope](density-supercritical-nonsurjectivity/). Actual fixed-ellipse nonsurjectivity for every fixed tuple with sum 1/(q/gcd(2,q))>1 at all sufficiently small positive κ. Fixed complex strip gives exponential adjoint cancellation as frequency cutoff tends to infinity; 8,668 integer/rational count checks. Not a nonlinear Birkhoff solution, no density/closed-range claim or Lean. E/78 (19/19/12/16/6/6).

## December 28 — Explicit finite-Sobolev-loss obstruction

[PDF](finite-sobolev-loss-obstruction/paper.pdf) · [TeX](finite-sobolev-loss-obstruction/paper.tex) · [Exact verification](finite-sobolev-loss-obstruction/). Gemini2 G2-04 R9–10 independently strengthened: if δ=Σ gcd(2,q)/q−1>0 and 0<κ≤min(1/100,δ/32), no uniform bound for selecting preimages between ANY finite Sobolev regularities, even nonlinear selection, for the full unweighted invariant product. E.g. (3,4,5) κ≤1/960. Exact complete 7 supercritical/2 critical triples and 19 critical quadruples; polynomial Sobolev weights cannot offset fixed-strip exponential cancellation. No critical-kernel or nonlinear Birkhoff claim, no Lean; parent E/78 retained.

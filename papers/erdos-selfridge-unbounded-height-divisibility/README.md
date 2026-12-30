# Unbounded-height small-prime divisibility constraints for odd distinct coverings

**Author:** Ximing Wang (SCUT). AI-assisted research (Gemini2 G2-02 Round 3; Dot independent extension and proof audit). December 25, 2026.

Erdős–Selfridge odd distinct covering (Erdős #7), Gemini2 G2-02 R3 independently extended: 27 divides the least common multiple Q whenever ω(Q)≤12; 25 divides Q whenever ω(Q)≤11; hence 675 divides Q for ω(Q)≤11. No bound on Q or other heights. Exact infinite-height scalar comparison by mean plus finite correction, five rational certificates, 5,475 product-state transitions and 20,844 independent recursive correction leaves. Dai et al. 45|Q, Fang finite-period result, Schroeder nine-prime result, and Eriksson's 7-absent branch credited. No full conjecture solution, no global priority, no Lean. P/59 provisional.

[PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [independent verifier](verify_independent.py) · [priority](PRIORITY.md) · [rating](RATING.md)

Run `python verify.py` then `python verify_independent.py`. All certificates use rational arithmetic; logs record exact fractions. No release or DOI.


## Forced primes and joint valuation constraints

For hypothetical odd distinct coverings with lcm Q, 7|Q when ω(Q)≤49, 11|Q when ω(Q)≤12, 13|Q when ω(Q)≤10. If ω(Q)≤10 and v₃(Q)=3, then 165375=27·125·49 divides Q. Additional joint valuation implications in the theorem. No numerical bound on Q or other heights. Prior Fang/Dai/Eriksson methods credited; independently corrected nonuniform two-tree four-branch bound and exact affine tails, all 67,116 scalar transitions, 195,328 branch integral comparisons and 21,504 tail checks pass. General conjecture open; no Lean.

[PDF](forced-primes-joint-valuations/paper.pdf) · [TeX](forced-primes-joint-valuations/paper.tex) · [Verification files](forced-primes-joint-valuations/)


## Fourth ternary level and rank-ten joint valuation obstructions

R6 independently reconstructed and strengthened: every hypothetical finite odd distinct cover with ω(Q)≤9 forces 81|Q, without bounding other heights; at ω(Q)≤10 and (v₃,v₅,v₇)=(3,3,2), both 11² and 13² divide Q. Consequently at rank≤10 with v₃=3 at least one of 826875, 1157625 or 3381753375 divides Q. Six exact branch certificates, 150,016 finite comparisons and 9,984 tail checks pass. New unbounded-height rank constraints justify difficulty +1 and originality +1 (A/65); Fang's stronger global period bound and prior branch comparison credited. No general resolution or Lean.

[PDF](rank-nine-fourth-ternary-level/paper.pdf) · [TeX](rank-nine-fourth-ternary-level/paper.tex) · [Verification](rank-nine-fourth-ternary-level/)


## December 26 — Fourth and fifth ternary joint valuations

Independent Gemini2 R7/R8 reconstruction: for an odd distinct cover with ω(Q)≤9, v3(Q)=4 or 5 forces 49|Q; if v3=4 and v5=2, 11² and 13² also divide Q (2,029,052,025|Q). Twenty exact BigInt branch certificates, no bound on other heights. Excludes unsupported v17 support compression and stronger v7≥3 claims; Fang's stronger global Q lower bound credited. No general Erdős–Selfridge solution or Lean. Provisional A/67 (difficulty and originality each +1).

[PDF](fourth-fifth-ternary-joint-valuations/paper.pdf) · [TeX](fourth-fifth-ternary-joint-valuations/paper.tex) · [Scope and priority](fourth-fifth-ternary-joint-valuations/PRIORITY.md) · [Verification](fourth-fifth-ternary-joint-valuations/)

## December 26 — Shifted prime support

[PDF](shifted-prime-support-divisibility/paper.pdf) · [Source](shifted-prime-support-divisibility/paper.tex) · [Priority](shifted-prime-support-divisibility/PRIORITY.md) · [Exact checks](shifted-prime-support-divisibility/verification.log). Independent Gemini2 R9/R10 reconstruction: for ω(Q)≤9, v3=4 forces 17|Q; if v5=2 also 19·23|Q, and v3=5,v5=2 forces 17·19|Q. Shifted actual support comparison without assuming a fixed first-nine-prime support, 28 exact rational BigInt certificates, worst upper bound .996282323. Higher exponent 7³/17² remain unproved; no general resolution, no novelty for global numerical Q floor, no Lean. A/69 (difficulty +1 and originality +1).

## December 26 — Further fourth-layer prime powers

[PDF](further-fourth-layer-prime-powers/paper.pdf) · [TeX](further-fourth-layer-prime-powers/paper.tex) · [Priority](further-fourth-layer-prime-powers/PRIORITY.md) · [Verification](further-fourth-layer-prime-powers/). Gemini2 R11 independently rebuilt: for ω(Q)≤9, v₃=4, v₅=2, both 7³ and 17² divide Q; combined exact divisor 1,793,785,471,753,275. Sixteen directed rational BigInt certificates, outward maxima .998110599/.999792589, comonotone branchwise 5-adic conditioning and exact affine tails. A/71 (difficulty +1, originality +1), no unrestricted conjecture or global numerical floor novelty; Lean pending.

## December 26 — Fifth-layer joint valuation obstructions

[PDF](fifth-layer-joint-valuation-obstructions/paper.pdf) · [TeX](fifth-layer-joint-valuation-obstructions/paper.tex) · [Priority](fifth-layer-joint-valuation-obstructions/PRIORITY.md) · [Verification](fifth-layer-joint-valuation-obstructions/). Gemini2 R12 independently extended: rank≤9, v3=5,v5=2 forces 11²·23, with eight joint low-valuation exclusions and four additional when 29 absent. v13=1 forces 7³·17²·19²; three joint low sets force 29². Conditional Q≥156,059,336,042,534,925 in this branch. 224 exact directed BigInt joint certificates (worst .999992435) and 96 mask checks, unbounded unrestricted heights. A/74 (difficulty, originality and reach +1); not a global Q bound or general conjecture solution, no Lean.

## December 26 — Uniform quinary-height divisibility

[PDF](uniform-quinary-height-divisibility/paper.pdf) · [TeX](uniform-quinary-height-divisibility/paper.tex) · [Priority](uniform-quinary-height-divisibility/PRIORITY.md) · [Verification](uniform-quinary-height-divisibility/). Gemini2 R13 independently reconstructed: at rank ω(Q)=9 and arbitrary finite v5≥2, v3=4 forces 19|Q and v3=5 forces 17|Q. Uniform infinite geometric quinary dominance, rigorous K5=4 tail, exact joint comparison. All 24 BigInt rational cases pass (max .996390393/.991025589); independent root replay byte-identical. A/74 retained; no global period floor, full solution or Lean.

## December 26 — Rank-nine fourth and sixth ternary heights

[PDF](ternary-sixth-layer-divisibility/paper.pdf) · [TeX](ternary-sixth-layer-divisibility/paper.tex) · [Priority](ternary-sixth-layer-divisibility/PRIORITY.md) · [Verification](ternary-sixth-layer-divisibility/). Gemini2 R14 independently reconstructed: for ω(Q)=9 and arbitrary finite v5≥2, v3=4 implies 121|Q or 23|Q; v3=6 implies 49·17|Q. 72 exact BigInt affine-tail comparisons (8+32+32), upward-rounded maxima .992932564,.993456913,.997180307. Retained A/74, no global period bound, no full solution or Lean.

## December 26 — Seven joint masks at ternary heights four, five and six

[PDF](three-layer-joint-valuation-masks/paper.pdf) · [TeX](three-layer-joint-valuation-masks/paper.tex) · [Exact checker](three-layer-joint-valuation-masks/verify.js) · [Exact fractions](three-layer-joint-valuation-masks/certificate.json). Gemini2 R15 independently verified: seven further necessary joint prime-divisibility disjunctions for ω(Q)=9 and arbitrary finite v5≥2, across v3=4,5,6. 96 exact BigInt affine-tail/cumulative-state computations, maximum loss 0.988310009<1. Prior rank/prerequisite and joint-comparison methods credited. No global Q bound or full solution, no Lean; A/74 retained.

## December 26 — Five further rank-nine valuation masks

[PDF](five-further-valuation-masks/paper.pdf) · [TeX](five-further-valuation-masks/paper.tex) · [Priority](five-further-valuation-masks/PRIORITY.md) · [Verification](five-further-valuation-masks/). Gemini2 R16 independently extended to all five masks, including the two incoming failed fifth-layer comparisons: at ternary height5, 7³|Q or 19|Q and 17²|Q or 19|Q. At height4 two further masks, height6 13²|Q or 19|Q. Rank exactly9, arbitrary finite v5≥2. All 80 exact affine-tail BigInt checks, repaired maxima 0.999982952 and 0.999816185. Existing comparison credited, no global numerical floor or full conjecture, no Lean; A/74 retained.

## December 26 — Rank-ten fourth-layer masks

[PDF](rank-ten-fourth-layer-masks/paper.pdf) · [TeX](rank-ten-fourth-layer-masks/paper.tex) · [Priority](rank-ten-fourth-layer-masks/PRIORITY.md) · [Verification](rank-ten-fourth-layer-masks/). Gemini2 R17 independently repaired and strengthened: ω(Q)=10, v3=4, every finite v5≥2. 17 absent forces 7³·11²·13²|Q; v7=1 forces 11²·13²·17²|Q. Six exact masks, 48/48 independent comparisons; two incoming rank-nine masks redundant and omitted. No global period or full conjecture, A/74 retained; no Lean.


## December 26 — Seventh ternary layer

[PDF](seventh-ternary-layer-divisibility/paper.pdf) · [TeX](seventh-ternary-layer-divisibility/paper.tex) · [Priority](seventh-ternary-layer-divisibility/PRIORITY.md) · [Verification](seventh-ternary-layer-divisibility/). Gemini2 R17 exploratory branch independently extended to all 64 exact cases: rank nine, v3=7, arbitrary finite v5≥2 implies 11²|Q or 17|Q, maximum 0.954744246. Prior infinite-height comparison credited. No global lower bound or full Erdős–Selfridge resolution; A/74 retained, no Lean.

## Rank-ten ternary layers (R18) — December 27, 2026

[Manuscript](rank-ten-ternary-layers/paper.pdf) · [TeX](rank-ten-ternary-layers/paper.tex) · [Scope and priority](rank-ten-ternary-layers/PRIORITY.md) · [Verification](rank-ten-ternary-layers/).

Eight new rank-ten exact masks (68 comparisons) and two redundant controls (12), all finite v5≥2; v3=3 forces 17·19 and 11² or 13², additional constraints at v3=4,5. A/74 retained. No Lean verification or general-conjecture claim.


## Rank-eleven and additional rank-ten masks (R19) — December 27, 2026

[PDF](rank-eleven-ternary-masks/paper.pdf) · [TeX](rank-eleven-ternary-masks/paper.tex) · [Scope and verification](rank-eleven-ternary-masks/). A/74 retained. Rank 11, finite v5≥2, heights 3/4 give six new nonredundant masks; rank 10, v3=3, v5≥2 four more masks, 56 exact comparisons (one redundant control). No global lower bound, general conjecture, or Lean.

## Rank-twelve ternary-layer divisibility (R20+) — December 27, 2026

[PDF](rank-twelve-third-ternary-layer/paper.pdf) · [TeX](rank-twelve-third-ternary-layer/paper.tex) · [Scope and verification](rank-twelve-third-ternary-layer/). ω(Q)=12, v3=3 ⇒25|Q,13|Q and (49|Q or121|Q), all finite remaining heights; original rank11 R20 redundant and omitted. Two independent 16/16 exact DP replays. No global period record or Lean; A/74 retained.


## rank thirteen fourth ternary layer — December 27, 2026

[PDF](rank-thirteen-fourth-ternary-layer/paper.pdf) · [TeX](rank-thirteen-fourth-ternary-layer/paper.tex) · [Verification and scope](rank-thirteen-fourth-ternary-layer/). Rank 13 v3=3 now forces 25,11,13 and 49 or17; rank12 v3=4 forces 13 and 49 or17 unconditionally, rank13 v3=4 forces 11, with additional v5=1 constraints. Dual exact DP/enumeration 88/88 and identical logs. No global lower-bound record or full conjecture; A/74 retained, no Lean.

## December 28 — Rank fifteen, fourth and fifth ternary-layer constraints

[PDF](rank-fifteen-ternary-layer/paper.pdf) · [TeX](rank-fifteen-ternary-layer/paper.tex) · [Exact verification](rank-fifteen-ternary-layer/). Gemini2 R22–23 independently replayed and strengthened: rank15 v3=3 forces 11 and (49 or17), arbitrary finite v5; v5=1 also 13. Rank14 v3=3 forces 11 and13, further 49 or17 and49 or19 when v5≥2; rank14 v3=4 forces11, plus rank13/12 fifth-layer restrictions. 21 masks, 172/172 original and 172/172 independent DP checks, improved near-threshold ceiling .998782588. No new global period record, general conjecture or Lean, parent A/74 retained.

## December 29 — Rank fifteen at quinary height two

[PDF](rank-fifteen-quinary-two/paper.pdf) · [TeX](rank-fifteen-quinary-two/paper.tex) · [Exact certificates and audit](rank-fifteen-quinary-two/). Gemini2 R26 independently replayed: rank≤15 and v5=2, v3=3 forces13 and v3=4 forces11; exact strict maxima .975725367/.976964842, all other heights arbitrary. Full-distribution FOSD and uniform omitted moment justify masks; original exact JSON reproduced bytewise, 12/12 masks, 156/156 stages and independent count-DP exact equality12/12. v5≥3 remains outside the proof; no global record or Lean. A/74 retained.

## December 29 — Rank fifteen, unbounded quinary height

[PDF](rank-fifteen-unbounded-quinary/paper.pdf) · [TeX](rank-fifteen-unbounded-quinary/paper.tex) · [Exact certificates and audit](rank-fifteen-unbounded-quinary/). Joint Gemini2 R26/dot continuation: for rank≤15 and every finite quinary height, v3=3 forces13 and v3=4 forces11. Full affine tail at U≥64 and exact rational caps close 4+8 infinite-envelope masks with maxima .997573893/.980946078. 12 extra height-one masks pass; prior 45|Q excludes height zero. Earlier v5=2 restrictions strictly generalized; no global period record or Lean. A/74 unchanged.

## December 29 — Higher-rank support exclusions at fixed quinary heights (R27)

[PDF](higher-rank-fixed-quinary-heights/paper.pdf) · [TeX](higher-rank-fixed-quinary-heights/paper.tex) · [Audit and certificates](higher-rank-fixed-quinary-heights/). Gemini2 R27 independently replayed all 72 masks and 1,080 exact dynamic-program stages: v5=1, v3=3 forces 11 at rank≤23 and 13 at rank≤21; v3=4 forces 11 at rank≤18 and 13 at rank≤17; v3=5 forces 11 and 13 at rank≤17. At v5=2,v3=5, rank≤14 forces11. All other finite heights unrestricted; A/74 retained, no Lean or global solution.

## December 29 — Septenary-height-one higher-rank restrictions (R28)

[PDF](septenary-height-one-support/paper.pdf) · [TeX](septenary-height-one-support/paper.tex) · [Exact certificates and audit](septenary-height-one-support/). Gemini2 R28 independently replayed: under v7=1, eight new conditional support constraints, including v3=3 and arbitrary finite v5≥2 forcing 11 at rank≤20 and 13 at rank≤17, and v5=1 forcing 11 at rank≤27. Exact 64/64 masks and 1,084/1,084 dynamic-program stages. Other heights unrestricted; A/74 retained, no global solution or Lean.

## December 30 — Septenary heights one and two (R29)

[PDF](septenary-heights-one-two-support/paper.pdf) · [TeX](septenary-heights-one-two-support/paper.tex) · [Exact certificates and audit](septenary-heights-one-two-support/). Gemini2 R29 independently audited: eight conditional prime-support implications, including v3=4 and arbitrary finite v5≥2, v7=1 forcing 13 at rank≤15, and v3=3, v5=1, v7=2 forcing 11 at rank≤24 and 13 at rank≤22. At v5=v7=1, v3=4 forces 11 at rank≤25 and 13 at rank≤23; v3=5 forces 11 at rank≤24 and 13 at rank≤22. Exact 80/80 masks and 1,488/1,488 independent DP stages; regenerated JSON byte-identical. A/74 retained, no general resolution, global period record, or Lean.


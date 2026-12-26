# Nested-lattice tensor gadgets for exact homocyclic Smith profiles

**Ximing Wang (South China University of Technology)** · December 26, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verification](verify.py) · [Pattern closure source](closure.cpp) · [Pattern certificate](exact_rankcode.py) · [Verification log](verify.log) · [Pattern log](rankcode.log) · [Priority](PRIORITY.md).

A new nonorthogonal triangular gadget criterion: signed d×d matrices Xᵢ,Yᵢ with XᵢYᵢ=sBᵢ unimodular after division, signed products above diagonal, and products divisible by s below diagonal, yield exact sᵗ-homocyclic rank m/(m+1) after blockwise tensor powers. If s=pᵃ and s>√d, a single finite gadget would give exact high-scale homocyclicity beyond 1/2 under grounded-cycle packing. No such witness is claimed.

The nested p-adic lattice length identity forces d≥(m+1)kₚ(d), where kₚ(d) is any modular-rank lower bound on nonsingular signed matrices. More generally ad≥(m+1)(a−u+1)ceil(log₃(2d+1)) when pᵘ≥3 and 1≤u≤a. All high-scale triangular gadgets with s=2 or s=3 are ruled out for every m≥2, not all possible signed matrix architectures. Exact rank-pattern enumeration over F₅ adds: mod-five rank≥4 for dimension≥7 and ≥5 for dimension≥12; hence s=5 high-scale gadget sizes d≤14 are ruled out and d≥5(m+1) in the remaining sizes 15–24.

A genuine d=4,s=2,m=2 triangular witness reaches scale 1/2, rank 2/3, via nested parity blocks; a dyadic hierarchy supplies arbitrary m at scale 1/m. These examples verify the mechanism, not a new high-scale range. The finite pattern certificate enumerates 97 closures (zero admissible 7×7 rectangles) and 631,516 closures (11,373 admissible 12×12-or-larger rectangles, max exact rational rank 4). Six signed gadget checks, five direct complete Smith forms, 47,744 product-entry checks, 960 CRT points/941 literal pivots/19 rows, 20 exact length checks all pass.

Reproduction:
- python3 verify.py (NumPy and SymPy)
- g++ -O3 closure.cpp -o closure
- python3 exact_rankcode.py (standard library; compile first as above)

No general numerical Schanuel claim, no new Lean, no release or DOI.

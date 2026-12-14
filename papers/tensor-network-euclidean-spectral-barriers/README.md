# Spectral Conversion Bounds on Triangulated Tensor Networks

**Author:** Ximing Wang. **O.W.L.:** 🦌 **A** / 72 (provisional; [assessment](RATING.md)). **Lean:** unformalized.

- **Closed surfaces:** Averaging the six merges of a proper four-coloring gives the necessary rate `log_D r ≥ 8 − 4√3`, improving the uniform equilateral bound (15/14). This is sharp for that family of merged three-block tests, not necessarily for unrestricted conversion.
- **Fixed tripartitions:** An exact scalar root optimizes the anisotropic certificate. The exhaustive icosahedron audit finds (81/74) as the best **three-block** certificate; the unrestricted threshold is open.
- **Local RVB plaquette:** $3=\widetilde Q(\lambda)<3\cdot2^{1/12}\le\widetilde R(\lambda)\le 2^{9/4}$. The lower bound uses independently verified balanced block extraction on the alternating tensor and a degeneration. It also applies generically to rank-one perturbations, with cancellation locus $1+\det[u\ v\ w]=0$ precisely excluded from the strict claim.
- **Finite folding bounds:** The outer Koszul map is injective on every grouped power, giving border rank at least $3^n+2$. The lattice folding statements concern finite and border obstructions, not the unrestricted asymptotic rate of the lattice itself.

The [manuscript](paper.tex) separates face-incidence EPR bonds from singly counted geometric edges and distinguishes local, fixed-network and lattice statements. Run `python3 verify_round14.py` (SymPy) and `python3 verify_rank_one.py` for the exact checks.

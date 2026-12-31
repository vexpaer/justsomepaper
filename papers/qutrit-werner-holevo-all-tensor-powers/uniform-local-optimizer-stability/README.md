# Uniform local stability and normal Hessians of qutrit Werner–Holevo Bell-product optimizers

Ximing Wang, South China University of Technology. January 1, 2027.

[Paper](paper.pdf) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Assessment](RATING.md).

For even copy count, δ is the infidelity to the nearest Bell product (or 1 minus maximum Bell-product population for mixed inputs). The normal Hessian spectra of the normalized diagonal determinant and maximum-output objective are explicit for every copy count. Local diagonal deficit ≥15δ/32 for δ≤1/16. Pure output norm ratio ≤(1−δ/4)^2 for δ≤1/256. Mixed input relative output deficit is between δ/3 and δ for δ≤1/1024, strengthened to 127δ/256 for δ≤1/4096. No requirement of a pure-state decomposition all near Bell products. Unrestricted triple deficit ≥ sum of individual closest shared-Bell infidelities /10 in the product-fidelity ≥8/9 neighborhood; odd encoded triple distances ≤50ε conditional on encoded-neighborhood membership. Distinct matching components have product overlap ≤1/3, more precisely 3^(cycles−m).

Replay `python3 verify.py`: 8,402 exact eigenspace/contraction/Hessian comparisons, 23 rational endpoint comparisons, 1,069 explicit matching overlaps. All copy-uniform neighborhood constants are proved analytically; no global uniform neighborhood-entry theorem, new Lean or new maximum norm value.

# Super-Flattening Asymptotic Rank of Balanced Tripartitioning and Fermionic Slater Tensors

- Author: Ximing Wang (AI assistance acknowledged in the manuscript).
- Status: revised mathematical draft, not Lean-formalized. O.W.L.: 🐈 E / 75 (provisional); see [the reassessment](RATING.md).

## Five separate improvements

1. **Every fixed size, both signs.** Put $D_d=\binom{3d}{d}$ and $b_d=\lfloor3d/2\rfloor$. Over a field with matrix multiplication exponent $\omega_\mathbb F$, the new direct argument gives
   $$\widetilde{\mathrm R}_{\mathbb F}(T_d)\ge D_d\,2^{(\omega_{\mathbb F}-2)2db_d/[3(3d-1)]},\quad T_d\in\{P_d,P_d^{\mathrm{skew}}\}.$$
   This proves strict super-flattening separately for every $d$ once $\omega_\mathbb F>2$, without BKKN scaling. A nested three-plus-three split improves the **fixed $d=2$** dimension exponent to **greater than 1.05809046** at $\omega_\mathbb F=9/4$, in both sign conventions. Partitioning into triples strengthens the closed pair bound for **all $d≥2$** when $ω_{\mathbb F}>2$. Exact tilted witnesses at $ω_{\mathbb F}=9/4$ give fixed-size exponents **greater than 1.05287667** for $d=3$ (dimension 84) and **1.05434296** for $d=4$ (dimension 495). Mixing quartets and triples improves the uniform triple bound for every $d≥4$ when $ω_{\mathbb F}>2$. Merging two quartets into an octet and retaining the full wire when one party is absent gives a further strict improvement for every $d≥4$ over the prior **uniform** quartet/triple proof. At $ω_{\mathbb F}=9/4$, rational octet witnesses yield fixed-size exponents **greater than 1.05189512, 1.05043629, 1.04879838 and 1.05086648** for $d=5,6,7,8$, respectively. The size-five witness strengthens the earlier explicit tilted value. Conditional product tilts then raise the same four certificates to **1.05201355, 1.05063393, 1.04896617 and 1.05108600**, respectively. A proved rare-label tilt strictly improves the uniform conditional split in every even block size at least six, with a rational gain certificate.
2. **Independent growing-family laser bound.** Hashing the three cyclic inner families jointly, rather than separately, raises the proved per-element coefficient from **0.9581840** to **0.95878206**, and the dimension exponent from **1.0434372** to **1.04408843**, by rational witnesses at $\omega_\mathbb F=9/4$. This applies to both sequences.

3. **Optimal uniform wire-stopping trees.** A dynamic program optimizes the finite bound over uniform binary trees with singleton leaves and full-wire stops when a party is absent. The limit of the normalized bonus is between **0.49972357002049** and **0.49972357002056**. At $\omega_{\mathbb F}=9/4$ this gives a lower asymptotic per-position coefficient **greater than 0.95993946488952** and a dimension exponent **greater than 1.0453488182028**, for both signs. At fixed $d=3$ it also raises the explicit bound from **1.05287667** to **greater than 1.05457674**. This beats our older cyclic construction, not Liu or the unknown true fixed-size rank.

4. **Exact rare-label conditional tilt.** For occupancy $(s-2,1,1)$, the best admissible tilt at any split with symmetric fixed child rates is obtained from a one-variable equation. For quartets, a $2+2$ split maximizes the bound and has a closed form. Applying rational quartet tilts inside a 64-position tree raises our per-position bound to **greater than 0.96011415937993** and the dimension exponent to **greater than 1.04553905590608** at $\omega_{\mathbb F}=9/4$, for both signs. The former exceeds the certified ceiling of the entire uniform stopping-tree proof class; it is still weaker than Liu.

5. **Non-product splits at fixed marginals.** A polynomial factorization classifies every split-marginal kernel; the first balanced symmetric ambiguity occurs at parent $(4,4,4)$ and the $6+6$ split. With the stated child trees, moving along that kernel pays a second-order entropy cost for a first-order improvement, for both signs and every $\omega_\mathbb F>2$. For the stated children this strictly outperforms even the optimized symmetric product class when $2<\omega_\mathbb F\le19/8$, by excluding all six boundary faces. For the same children the two optimized classes instead coincide once $\omega_\mathbb F\ge 2+3\tau_*$, where $0.166123<\tau_*<0.166124$: the entropy-plus-reward maximum lies on the product boundary and has zero compatibility penalty. The intermediate penalized comparison remains open. This does not optimize the tree or change the leading sequence exponent.

[Liu, Theorem 3.2](https://hexagonmath.org/2611.00994v2) already gives the exact unsigned sequence exponent $1/H(1/3)$ and a coefficient-one signed planar-price lower bound. Our growing-family laser bound does not improve those leading coefficients. The fixed-size bounds are separate results.

The numerical specialization uses the reported [OpenAI matrix multiplication exponent](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026); the proofs are given in terms of $\omega_\mathbb F$. [BKKN](https://doi.org/10.4230/LIPIcs.ICALP.2026.36) yields a separate transfer for the unsigned family as the fixed block size grows. Its sequence theorem does not give an infimum over every fixed block size, and none of these bounds is a general permanent circuit lower bound.

## Reproduction

- [Manuscript](paper.tex).
- [Exact rational and finite combinatorial checks](verify_fixed_and_cyclic.py), standard library only: `python3 verify_fixed_and_cyclic.py`.
- [Legacy numerical checks and sign tests](verify_bounds.py) reproduce the earlier bound and the sample sign computations: `python3 verify_bounds.py` (requires `mpmath`).
- [Exact uniform tree, limit and quartet-tilt verification](verify_tree_limit.py), standard library only: `python3 verify_tree_limit.py`.
- [Marginal-circuit and exact positive-gain checks](verify_marginal_circuits.py), standard library only: `python3 verify_marginal_circuits.py`.
- [Exact product-boundary certificate](verify_product_boundary.py), standard library only: `python3 verify_product_boundary.py`.
- [Rating scope](RATING.md).

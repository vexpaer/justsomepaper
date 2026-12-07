# MO 514865 — 3-dense induced cycles and paths in hypercubes

**Mathematical priority: prior (not a first solution). Lean priority: provisional first equivalent complete formalization, checked 2026-12-07.**

Original manuscript (2026-12-06) supplies an independent explicit Q4 construction. The MathOverflow question https://mathoverflow.net/questions/514865/snake-in-the-box-with-bounded-covering-radius asks for a uniform covering radius. Prior work implies even radius 3:

- Wojciechowski, *Covering the Hypercube with a Bounded Number of Disjoint Snakes*, Combinatorica 14 (1994), 491–496, Lemma 3 and proof of Theorem 1: https://math.wvu.edu/~jwojciec/research/10erdos.pdf . For n>=8 its Gray-layer cycle uses rotated copies of p=(000000,100000,110000,111000) and q=(111000,111100,111110,111111). Every p-layer has a neighboring q-layer at the tip join, and vice versa. Within a p-layer the distance to p is at most 4 (the three fixed zero bits plus at most 1 on the three varying bits). If distance is 4, the fixed bits are all one and the varying word is neither 000 nor 111, hence distance to 111111 in the adjacent q-layer is at most 2+1=3. Complementation gives the q-layer case. For 2<=n<=7 the cycle following a monotone path from all-zero to all-one and returning by flipping coordinates in the same order is induced and has covering radius at most floor(n/2)<=3. Thus the radius-3 cycle theorem follows from prior mathematics.
- Evdokimov, *Circuit codes and the Snake-in-the-Box Problem* (2014), pp. 58–59: https://www.mathnet.ru/php/archive.phtml?jrnid=uzku&option_lang=eng&paperid=1265&wshow=paper . His Gray-ordered Q4-layer path traverses a nonempty edge in each layer, which immediately bounds covering radius by 3.
- Taylor, arXiv:2609.27483 (2026-09-23), §§4.1–4.6: https://arxiv.org/html/2609.27483 ; earlier closely related Gray-layer and five-tip construction.
- Prior Lean artifact for a different result, coil length upper bound: https://lefttosolve.com/p/SnakeInBox.coil_upper_bound . Targeted GitHub searches for mo514865, IsDDense and hypercube covering radius located no equivalent formal proof. No absolute priority guarantee.

## Verification

The original README reports pure Lean 4.36.0, 6 modules, 2241 lines, 106 results, 16/16 jobs passing, zero sorry, only core axioms. No independent local compilation was required. The supplied Main.lean contains genuine all-n existential statements mo514865_induced_cycle, mo514865_induced_path, mo514865_universal_constant and mo514865_no_0_dense_cycle. CI independently replays and audits these statements before publication.

```sh
unzip original.zip -d lean
cd lean
lake build
python3 verify_mo514865.py
```

The original PDF and TeX are preserved as historical inputs; their first-resolution wording is superseded by this priority note. The Q4 construction may be a distinct proof; no original-theorem priority is claimed.

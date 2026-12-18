# The Varying-Moduli Non-Split Semi-Elliptic and Weierstrass Sigma Schanuel Problems

**Author:** Ximing Wang.

**Status: Pending; the displayed main bound needs correction.** [The field audit](FIELD-AUDIT.md) gives an explicit half-period counterexample: the bound counts three independent split logarithms while omitting them from the field. It also proves the exact Serre-to-sigma comparison after adjoining the missing exponentials and identifies a generating set for all integer-combination sigma values using Stange's elliptic nets. The audit also reduces every torsion-extension Serre factor to an algebraic term times an explicit exponential. This yields a joint Schanuel rank bound in the corrected field, not the proposed general period bound.

The source draft is kept for further mathematical repair. Its methods and symbolic checks below are research material, not proof of the full conjectures.

## Functional rank from one family of multisections

For every positive integer `n`, one algebraic Legendre family of `n` multisections yields **`n(n+1)` algebraically independent functions**: the `n` raw sigma values, all ordered off-diagonal Serre factors, and the `n` reversed-diagonal factors. Distinct marked smooth fibers separate the off-diagonal columns by their exponential principal parts; even and odd Tate vanishing orders separate the rest. This is a theorem about functions of the modulus, **not** about their numerical values or the pending pointwise bound. [Finite checks](verify_multipole_serre.py).
- **Exact rank on one moving point.** The raw Serre factors along multiples of one non-torsion Legendre multisection have infinite functional rank. In any finite selection, opposite signs count once and retaining any raw sigma multiple adds one. This is not numerical specialization. [Exact coefficient checks](verify_single_section_serre.py).
- **Any rational Tate slope, with simultaneous torsion translates.** The exact finite functional rank now counts Serre sign orbits (with one half-period exception) plus the rank of two explicit raw sigma coordinates. The proof separates the cusp-order classes even when a raw sigma linear character is present. [Exact checks](verify_torsion_grid.py).

- **Full horizontal grids at primitive slopes.** For each torsion order, one moving algebraic section gives jointly independent Serre functions across all horizontal phases and primitive vertical slopes (up to sign), plus the exact rank of three raw sigma coordinates. This is functional, not a numerical bound. [Exact checks](verify_primitive_horizontal_grid.py) · [O.W.L. assessment](RATING.md).

- **Exact rank at nonprimitive moving slopes.** For any finite set of nonzero moving indices in the vertical half range, a rational matrix of signed residues gives the exact functional rank on a sufficiently high algebraic Legendre section. Equal absolute moving indices give independence; the explicit five-column degree-two case has rank four. [Exact checks](verify_tate_incidence.py) · [O.W.L. assessment](RATING.md).

- **Complete stationary and moving Tate grids.** The finite rank formula now includes horizontal and half-period moving lifts and every stationary torsion label. At level `n`, the complete stationary span has one basis element per primitive torsion pair modulo sign. The result concerns functions, not numerical values. [Exact checks](verify_stationary_tate_grid.py).

## Fixed-curve result

For an elliptic curve over a number field and a fixed logarithm of a nonzero algebraic point, the paper proves exact multiplicative independence modulo algebraic numbers for all Serre factors in a suitable scalar orbit of growing prime-power torsion order. For almost every odd prime the two standard half periods give joint rank twice the orbit size. The rank grows without bound and can be checked against the [field audit](FIELD-AUDIT.md) and `python3 verify_torsion_serre.py`. This is not an unconditional algebraic-independence theorem or a solution of the general field bound.

## Joint CM specialization

Adjoining raw torsion sigma values to a torsion Serre collection of multiplicative rank D gives joint rank D+1 on square and hexagonal CM curves, and D+2 or D+3 on other CM curves. This bounds possible algebraic monomial relations, not transcendence degree, and does not solve the general field bound.

## Raw sigma ranks in a single CM tower

For m chosen levels of one good inert-prime cyclic isogeny tower, the three raw half-period sigma values on each level together have multiplicative rank 2m or 2m+1 modulo algebraic numbers. After discarding at most one level the upper rank is exact on every remaining finite set of levels. The increase is unconditional and does not rely on Serre factors; it does not assert polynomial independence.

## Many non-CM quotients at one isogeny depth

For every sufficiently large prime p and every a≥1 on a fixed non-CM algebraic curve, the three raw half-period sigma values on each of p^a finite-slope cyclic quotient lattices have joint multiplicative rank at least **3p^a−6** modulo algebraic numbers. A compatible selection through all depths has p^a quotients through depth a. Across these branching selections, one deletion set of at most six quotients gives full multiplicative independence on every remaining finite subset. This specialization uses Serre's open-image theorem and does not solve the general Schanuel bound or prove algebraic independence. See the [exact verifier](verify_branching_sigma.py).

## Dependency Boundary

- **Framework proposed in the draft:** OpenAI's fixed-point period orbit theorem applies at number-field points; the draft's extension to arbitrary transcendental fibers is not established. The corrected torsion-extension rank bound uses the classical Schanuel inequality explicitly.
- **Dependencies:** The branching-isogeny specialization uses Serre's open-image theorem over number fields. The varying-moduli argument does not assume it or OpenAI's `Mumford–Tate` preprint.

## Five Proposed Varying-Moduli Non-Split Mechanisms

1. **Exact varying-moduli Serre Maurer–Cartan cancellation along $d\lambda \neq 0$** on the universal Poincaré biextension over $Y(2)$: $\Omega_{3,1} = d\log R + d\log F_q(p;\lambda) - (d\ell_Q - A_{\mathrm{GM}}(\lambda)\ell_Q\,d\lambda)^T J \ell_P$ is algebraic at fixed modulus by the explicit formula in the audit; the horizontal algebraicity argument is not certified.
2. **Non-abelian $\mathrm{SL}_2$-invariant Lie subalgebra collapse** inside $\mathfrak{sl}_2 \ltimes \mathrm{Lie}(U_M)$: Manin Betti-monodromy injectivity forces surjection onto all of $V^m$, so $V^m \times \{0\} \subset \mathfrak{d}$ and $[V^m, V^m]$ detects every nonzero symmetric pairing matrix $H_\nu \in \mathrm{Sym}_m(\mathbb{Z})$, including indefinite hyperbolic matrices.
3. **Non-CM constant-fiber integer subscheme descent**: $j(E_{\lambda_0}) \notin \overline{\mathbb{Q}}$ forces $\mathrm{End}(E_{\lambda_0}) = \mathbb{Z}$, so every abelian subvariety $B_{\mathrm{ab}} = \ker(L)$ extends globally over $Y(2)$ and descent of $H_\nu$ requires the radical condition (including mixed pairings), not just vanishing on $B_{\mathrm{ab}}\times B_{\mathrm{ab}}$.
4. **Non-isotrivial $2$-adic Kummer openness in $\mathrm{GL}_2 \ltimes U_M$**: geometric monodromy alone has determinant one over the displayed base with algebraically closed constants; the claimed full arithmetic image and the later Kummer argument are not established.
5. **Proposed base-case reduction ($m=0$ or $N=0$)**: $N=0$ reduces to varying-moduli split elliptic Schanuel (`papers/varying-moduli-elliptic-schanuel/`); $m=0$ uses $(\mathrm{GL}_2 \ltimes \mathbb{G}_a^N)/(\mathrm{SL}_2 \times \{0\}) \cong \mathbb{G}_m \ltimes \mathbb{G}_a^N$ to reduce to classical Schanuel.

## Verification & Formalization Status

- **Lean 4 formalization:** 未形式化 (unformalized; no CI badge claimed).
- **Symbolic & numerical verification:** `python3 verify_varying_non_split_semi_elliptic.py` — **6/6 suites PASS** at 50-digit `mpmath` precision and exact `SymPy` algebra (`leg_err = 0.0`, `gm_err = 2.414e-33`, Suite 2 zero-monodromy `max_err = 1.352e-31`, Suite 3 `diag_err = 2.673e-51`, `weier_err = 0.0`). Note that the checks cover selected analytic and algebraic identities; they do not prove the arithmetic monodromy, descent, or final field bounds.
- **O.W.L. status:** `Pending` (awaiting independent O-gate audit under `RATING_POLICY.md` v1.3).

### Non-CM supersingular towers

For a fixed algebraic non-CM curve over a real number field, at a good supersingular prime outside a finite exceptional set, the three raw half-period sigma values per cyclic quotient level give joint multiplicative rank at least $3m+D-6$ modulo algebraic numbers, for $m$ levels and a fixed torsion Serre collection of rank $D$. Discarding at most six levels makes the rank exactly $3m+D$ in every remaining finite selection. This is unconditional multiplicative rank, not the general pointwise transcendence-degree conjecture. Replay with `python3 verify_noncm_tower.py`.

### Simultaneous towers on several curves

Disjoint good supersingular primes let us combine finitely many CM and non-CM towers without assuming the base curves are nonisogenous or their periods independent. For $u$ non-CM levels, $v$ CM levels, $h$ represented distinct CM fields, and base Serre rank $D$, the joint multiplicative rank is at least $D+3u+2v+h-(6r+s)$, where $r$ and $s$ count the fixed non-CM and CM base curves. Removing at most $6r+s$ levels globally yields exact maximal rank on every remaining finite selection. This is not a transcendence-degree claim.

### Joint unbounded sigma and Serre levels

One fixed deletion set of at most $6r+s$ sigma levels works simultaneously for every allowed Serre parameter of order prime to the sigma primes, not just one preselected finite collection. On disjoint supersingular Serre primes the horizontal parameters in distinct sufficiently deep levels contribute exactly $\sum_i d_i t_i$ to the Serre rank (fixed logarithm dimensions $d_i$, level counts $t_i$). This gives two independent unbounded multiplicative directions, not a numerical algebraic-independence theorem.

### Joint Serre and sigma values on the same branches

Each sufficiently large prime can now supply both directions on the *same* finite-slope cyclic isogeny family. For $N$ selected branches and $d$ fixed rationally independent elliptic logarithms, the Serre values alone have exact multiplicative rank $dN$, and adjoining the three half-period sigma values per quotient gives rank at least $(d+3)N-6, modulo algebraic numbers. Across the full through-depths selection, at most six sigma triples suffice to remove all relations; all Serre values may be retained. This uses Fourier nonvanishing on each primitive row and the local sign involution, not supersingular reduction, algebraic independence, or the general conjecture. Replay the finite identity checks with `python3 verify_joint_branching_serre.py`.

### Complete finite-slope trees

All finite-slope branches at all depths can now be retained on the Serre side. If $M$ counts all the selected branches, $H$ counts only the terminal rows, and $d$ is the number of fixed independent elliptic logarithms, the Serre rank is exactly $dM$. The joint rank with all sigma triples lies between $dM+3H-6$ and $dM+3H+3$. The earlier sigma rows are generated, at the exponent level, by the terminal rows and one common three-term base vector. These are multiplicative ranks modulo algebraic numbers, not algebraic independence. Replay with `python3 verify_full_serre_tree.py`.

### Horizontal generators at every depth

At each sufficiently large prime p, a block of order √(p/log p) horizontal generators per depth can be adjoined to the complete finite-slope Serre tree. For J additional generators the exact Serre rank rises by dJ, with unchanged sigma bounds relative to the Serre contribution. These generators at a given depth represent one cyclic subgroup, not additional quotient curves. The proof uses local Galois averaging and diagonal dominance of the completed zeta comparison matrix. Replay with `python3 verify_horizontal_serre_generators.py`.


### Full horizontal terminal rows

For every sufficiently large prime, all primitive horizontal generators up to sign can be added at the terminal depth alongside the complete finite-slope trees. Alternatively keep every depth, omitting one lift per parent up to sign. Both choices add exactly φ(p^a)/2 horizontal parameters per prime with terminal depth a. The Serre rank increases by d times their total count; the relative sigma bounds are unchanged. The proof uses odd Dirichlet character sums on the completed zeta row. See `python3 verify_horizontal_serre_characters.py` for finite checks.

### All primitive torsion parameters

At every sufficiently large prime, all points of exact order (p^a), modulo sign, give a Serre basis of size ((p^{2a}-p^{2a-2})/2). The completed-zeta trace expresses every earlier row in the terminal one, and alternatively allows one arbitrary omitted lift in each parent fiber to be recovered. Multiply the basis size by the fixed elliptic-logarithm rank (d) and sum over the selected primes. The original finite-slope sigma triples still contribute between (3H-6) and (3H+3) to the joint rank, with (H) the number of terminal finite-slope sigma quotients. This is a multiplicative-rank theorem, not algebraic independence. Replay with `python3 verify_primitive_serre_rows.py`.

### All cyclic sigma quotients

This comparison includes every cyclic quotient, not only the finite-slope ones. At each prime, retain all but one terminal quotient; the omitted and earlier triples add only one common base triple. Put $S=\sum_p(p^{a_p}+p^{a_p-1}-1)$ and let $r_0$ be the original sigma triple's multiplicative rank modulo algebraic numbers. For all sufficiently large primes, the joint rank with the complete primitive Serre family is **exactly $dN+3S+r_0$**, with no six-direction loss. The basis of algebraic logarithms is fixed before the primes are selected; local Galois actions separate the algebraic coordinates without acting on periods or logarithms. This neither determines $r_0$ nor proves polynomial independence or the general Schanuel bound. Replay the finite identities with `python3 verify_all_cyclic_sigma.py`.
### Full cyclic tails at prescribed primes, including two

Fix any finite set of primes and any finitely generated group of comparison values. At every sufficiently deep level $a$, **all** cyclic quotients contribute exactly $3(p^2-1)p^{a-2}$ relative multiplicative-rank directions at prime $p$, with one omitted child per parent. The base includes the original and shallow sigma triples. This includes fixed two and primes of bad reduction; it does not establish the analogous Serre rank, polynomial independence, or the general Schanuel bound. Theorem 2.29 strengthens the selected-chain result of Theorem 2.28. Replay the finite character arithmetic with `python3 verify_full_fixed_prime_sigma.py`.

### Joint Serre and σ tails at prescribed primes

Theorem 2.30 adds an exact Serre contribution to all cyclic σ tails at any fixed prime, including two and bad-reduction primes, from sufficiently deep levels onward. At level $a$, the selected grid has $(p^2-1)p^{a+\lfloor a/2\rfloor-2}$ torsion parameters; multiply by the rank $d$ of the fixed elliptic logarithms and add the exact σ increment. This is relative multiplicative rank for the selected grid, not a complete primitive Serre row, and not a proof of the Schanuel conjecture. Replay: `python3 verify_fixed_joint_serre_sigma.py`.

Theorem 2.31 enlarges the grid to a full scalar congruence class above each middle line. With fixed image level $b_p$, the exact selected Serre increment is $d(p^2-1)p^{2a-b_p-2}$ at depth $a$. Thus it has the full exponential growth rate even at a fixed exceptional prime, but the omitted scalar residue classes are not counted.

At two one uses the quotient's own lattice basis for its half-period triple, then changes rational quadratic coordinates back to the original lattice. Choose $b_2\ge2$ in Theorem 2.31. At depth $a$ the exact joint increment is $9\cdot2^{a-2}+3d\cdot2^{2a-b_2-2}$.

## Full-image primitive tails at fixed primes

Theorem 2.32 removes the large-prime restriction from the deep primitive Serre rows when the chosen local Galois image is full, including the prime 2. The exact relative increment is d(p²−1)²p^(2a−4)/2, with one omitted lift in each signed parent fiber. If the independent full factors remain available over the fixed Baker coordinate field, the joint increment adds 3(p²−1)p^(a−2) for the cyclic sigma tail. The result needs the extra full-image hypothesis, unlike the selected-grid theorem. No polynomial independence or repair of the original field inequality is claimed. [Exact finite checks](verify_fixed_full_image.py) test the sawtooth transform, Mackey ratios, and signed lift counts.

Theorem 2.33 gives the same exact deep ranks at odd primes if the local image only contains the determinant-square subgroup. The two nilpotent orbit projections split the imprimitive top space; in conductor p the coefficient projections are cyclotomically conjugate, so a rational relation cannot occupy only the untested summand. This weaker hypothesis must still hold over the fixed Baker field to add the sigma terms. [Finite orbit and coefficient checks](verify_square_determinant.py) are reproducible. The original general field inequality is still false as stated; this manuscript remains **Pending**.

Theorem 2.34 covers the remaining dyadic determinant-square case: an image containing the determinant-one-modulo-eight subgroup gives exact deep Serre rank 9d·2^(2a−5) per layer, with the same arbitrary one-child omission. The sigma increment is available only under the separate Baker-field image condition. The finite [dyadic orbit checks](verify_dyadic_square.py) verify the character counts and four-class splitting. This does not cover arbitrary smaller open images or establish the original field inequality.

## Composite cyclic isogeny quotients

Theorem 2.35 gives an exact *product*, rather than a sum, of the local rank increments for raw half-period sigma triples in a rectangular box of mixed-prime cyclic quotients. It works at any prescribed finite set of primes, including 2 and bad-reduction primes, above a fixed cutoff, relative to the shallow boundary and any fixed finitely generated multiplicative group. One child per parent can be omitted independently at each prime. [The mixed-prime verifier](verify_mixed_prime_sigma.py) checks the CRT Fourier factor and tensor child projections exactly, and independently checks the composite trace numerically. This is multiplicative rank, not algebraic independence or a repair of the main inequality.

### Mixed-prime Serre boxes

Theorem 2.37 gives the exact relative rank
`(d/2) × product over p of [(p²−1)(p^(2n_p−2)−p^(2A−4))]`
for complete composite-order primitive Serre rows in a deep rectangular box, under **independent full local Galois images** at the prescribed primes. The signed child omissions give an explicit basis. The alternating strip constants factor with their CRT phases: if the conductor is square-free, their combined magnitude is exactly `1/sqrt(f)` times the horizontal main term; otherwise they vanish. Under the stated separate Baker-field image hypothesis, this Serre rank adds to the mixed cyclic sigma rank. See [the finite verifier](verify_mixed_prime_serre.py). This is multiplicative independence, not polynomial independence or a repair of the original field inequality; the manuscript remains **Pending**.

### Composite Serre boxes with square determinants

Theorem 2.38 gives the same exact mixed-prime rank and signed omissions as Theorem 2.37 when independent local factors only contain the determinant-square groups, including determinant one modulo eight at two. The finite CRT product distinguishes the nonquadratic phases within a split summand; in the residual quadratic case, coefficient-Galois conjugacy transfers the nonvanishing test across the product of split orbit labels. Joint sigma requires the same independent product over the fixed Baker field. This handles determinant-class entanglement only when that whole product remains present, not arbitrary open images or the original field bound. [Exact finite checks](verify_mixed_square_serre.py). **Pending** remains.

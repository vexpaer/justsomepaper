# MO 50236: canonical bounded representatives when the algebra has no degrees above one

Ximing Wang — 2026-12-22. Supplement to [the original paper](../../papers/mo50236-dg-bounded-cohomology/).

## Strengthened theorem

Let A be any cohomologically graded unital DG algebra, possibly noncommutative and unbounded below, with A^i = 0 for i > 1. Let M be a left DG A-module strictly bounded above by b, with H^n(M) = 0 for n < a. For every integer p < a, M admits a bounded DG quotient N with N supported in [p,b], and the quotient map is a quasi-isomorphism. No condition on d_A(A^0) is needed; the product of two degree-one elements is automatically zero.

More precisely, K_p is the **smallest DG submodule containing all components M^n for n < p**. Its graded components are exactly

- M^n for n < p;
- B^p(M) + A^1 M^(p−1) for n = p;
- A^1 B^p(M) for n = p+1;
- 0 for n > p+1.

The kernels K_p form an increasing family. For p < a, K_p is acyclic; hence N = M/K_p has the asserted bounds and cohomology. This is a canonical quotient, not merely an existence proof depending on a splitting. We do not assert that N is free over a ground ring.

## Proof

Write B^n = d_M M^(n−1). All products of homogeneous degree one in A vanish and all their differentials vanish because A^2 = 0.

The key improvement is the identity a d_M u = d_M(a u) − (d_A a)u for a in A^0. Its correction term belongs to A^1 M^(n−1) if u has degree n−1, so A^0 B^n is contained in B^n + A^1 M^(n−1), even when d_A a is nonzero. The same containment handles A^(-1)(A^1 B^p) by associativity. Also A^0 preserves A^1 M and A^1 B; A^1 sends B^p to A^1 B^p and kills the degree-one image at either boundary degree. All other homogeneous action cases either land below p or vanish by support. Thus K_p is an A-submodule.

The differential from degree p−1 lands in B^p, from degree p lands in A^1 B^p by the signed Leibniz rule, and vanishes on A^1 B^p. Hence K_p is a DG-submodule. Every DG-submodule containing M below p contains B^p and A^1 M^(p−1), and therefore A^1 B^p; this proves minimality. If p ≤ q then K_q contains M below p, so K_p ⊆ K_q.

At every n ≤ p a K_p-cycle is a cycle in M, and its primitive from M^(n−1) already lies in K_p by n−1 < p. At degree p+1, any element of A^1 B^p is a sum of terms a d_M u; each equals −d_M(a u), with a u in A^1 M^(p−1) ⊆ K_p^p. Above p+1 the complex is zero. Thus K_p is acyclic. The inherited A-action on the quotient is well-defined because K_p is a DG-submodule. Lifting cycles and removing exact kernel terms proves injectivity and surjectivity on cohomology.

The improved hypothesis is nonvacuous: e.g. the truncated polynomial de Rham algebra over Q has A^0 = Q[x,y], A^1 = Q[x,y]dx ⊕ Q[x,y]dy, A^i = 0 otherwise, differential the usual polynomial gradient in degree zero and zero on degree one. For M=A, x·dy is not an exact one-form (the mixed partials would disagree), although dy is exact; thus degree-zero scalars need not preserve boundaries separately. The sum used above is essential.

## Relation to the problem and existing work

The original [MO question](https://mathoverflow.net/questions/50236) asks about arbitrary DG algebras and also freeness. The original paper's theorem assumed d_A(A^0)=0 and separately assumed (A^1)^2=0. The present theorem removes both restrictions. The nonpositive case is classical; [Yekutieli, Duality and Tilting for Commutative DG Rings](https://arxiv.org/abs/1312.6411), Section 1.4, is a relevant source. No global first-proof priority is asserted.

The unrestricted Left to Solve statement now has a distinct [merged degree-two counterexample](https://github.com/lefttosolve2/open-math-agents/pull/317592): a bounded free algebra over Q with square-zero generators of degrees 0 and 2, and a bounded-above free module with bounded cohomology but no bounded derived representative. Its platform novelty outcome is still pending. Combined with the positive theorem above, it shows the upper-support hypothesis cannot be raised uniformly from 1 to 2, regardless of the extra freeness question. We do not claim that counterexample as our own, nor duplicate the existing upstream submission.

## Lean checks and reproduction

The files extend the original pure-Init Lean project, not the upstream Mathlib statement. They use its degreewise abelian-group/DG-module interface (the module Leibniz rule allows an existential sign; usual DG modules satisfy this interface). No independent formal bridge to the complete upstream Mathlib category of DG modules or its localization is claimed.

- `DegreeOneGeneral.lean`: construction, differential/action closure including nonzero d(A^0), least kernel, monotonicity, acyclicity, bounded quotient and cohomology.
- `QuotientDG.lean`: actual quotient A-action, all DG-module interface laws, and the bounded DG representative theorem.
- `axioms.log`: independent kernel audit of nine declarations. Only propext and Quot.sound.
- `build.log`: strict build of both extension files and the unchanged original suite.

Pinned original input: `papers/mo50236-dg-bounded-cohomology/lean/MO50236Lean.zip` (SHA-256 `e8cdf0f269fd3418f952b348990cd8fce68589681527deb8d61eba17d8288e6c`) at main `d4e7acf0bb383827b55bb661009c2cef81462f69`. Extract the original ZIP; copy the two extension files into its `MO50236Lean/` library directory. Using Lean 4.36.0:

```sh
lake build MO50236Lean.QuotientDG
lake env lean MO50236Lean/DegreeOneGeneral.lean
lake env lean MO50236Lean/QuotientDG.lean
lake build
```

No changes to the original paper, release assets, or published rating are required for this standalone verified supplement.

## Stronger two-sided theorem: no strict boundedness of M needed

The same algebra-support hypothesis A^{>1}=0 suffices even when M is unbounded on both sides. Assume only H^n(M)=0 for n<a and n>b. Choose p<a and q>b. There is a canonical zigzag of quasi-isomorphisms
`M ← U_q(M) → U_q(M)/K_p(U_q(M))`,
where the representative on the right is supported in [p,q]. In particular one can take [a−1,b+1]. This does not require M to be strictly bounded above, free, or finite dimensional.

Define Ann₁(x) to mean A¹x=0, and define the upper DG submodule U_q by
- U_q^n = M^n for n<q−1;
- U_q^{q−1} = {x : A¹ d_M x=0};
- U_q^q = {x : d_M x=0 and A¹x=0};
- U_q^n = 0 for n>q.

For the action check, if a homogeneous a has degree 1, then any degree-one scalar kills a x and d_M(a x), as d_A a=0 and A¹A¹=0. For degree zero, applying a degree-one scalar to d_M(a x) kills the Leibniz correction, and the remaining coefficient is again in A¹. For negative degree only the boundary case a∈A^{-1}, x∈U_q^q matters; x is closed and annihilated by A¹, so b d_M(a x)=(b d_A a)x=0 for every b∈A¹. These cases show scalar stability. The differential preserves U_q by d²=0 and the defining conditions at the two boundary degrees. Any DG submodule vanishing above q must satisfy those conditions, proving that U_q is the greatest such submodule.

For degrees n<q, every M-cycle belongs to U_q (at q−1 its differential is zero). Above or at q all M-cycles are exact since q>b; the zero class therefore gives surjectivity there. For injectivity at n≤q−1, any primitive for a U_q-cycle belongs to U_q because its degree is below q−1. At n=q a primitive y in M satisfies d_My=x∈U_q^q, so A¹d_My=0 and y∈U_q^{q−1}. At n>q there is no nonzero U_q-cycle. Thus inclusion induces an isomorphism in every cohomology degree. Compose with the lower quotient theorem.

`UpperDegreeOne.lean` formalizes the upper construction, greatest and monotone submodule, both cohomology-map properties, and the full two-sided bounded-cohomology theorem `MO50236.DegreeOneGeneral.boundedDG_from_bounded_cohomology`. The inclusion and quotient are concrete DG-module maps on the degreewise interface. The project checks the extension with `lake build MO50236Lean.UpperDegreeOne` and `lake env lean MO50236Lean/UpperDegreeOne.lean`. Six additional declarations audited in `upper-axioms.log` depend only on propext and Quot.sound. This strengthens the theorem independently of the known unrestricted degree-two obstruction, with no claim of global first-proof priority or full upstream Mathlib bridge.

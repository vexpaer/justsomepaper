# Grinberg–Mao group necklaces

**Priority: provisional original results and provisional first Lean formalizations for the general K scope.** The identity-product bracelet count (K={1}) is prior work, not a first solution or first Lean proof. See [TrureTuring, December 4, 2026](https://github.com/the-omega-institute/trureturing/commit/601fcd5853768a331e9c4414c24027705cf37713) and [Lean source](https://github.com/the-omega-institute/trureturing/blob/b65007c10580e5cbb992dd82b4d426577ee2b167/D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.lean).

Target: Grinberg & Mao, [Necklaces over a Group with Identity Product](https://arxiv.org/abs/2405.08937), JIS 29 (2026), Article 26.4.6, pp. 21, 28, 29.

- Section 8: twisted homogeneous K-necklace quotient bijection and period preservation for conjugacy-invariant K.
- Section 11: structural dihedral quotient bijection and odd/even bracelet counts for conjugacy-invariant inverse-closed K; the K={1} specialization is known.
- Section 10: free diagonal G-action when gcd(|G|,n)=1; direct orbit-count explanation, explicit equivariant tuple bijection for abelian G. Numerical identity already in original paper.

The original Gemini report states Lean 4.36.0, 14/14 jobs, 0 sorry/admit/custom axiom, core axioms only. Source includes quotient-level bijections, finite-group counting and coprime theorem. CI independently builds and audits the supplied ZIP, then runs the independent Python verifier. No claim that all three problems were first solved here.

Editorial correction: TeX has R T R = T^{-1} exactly (not a k^{-1} translation); the corrected TeX is authoritative. The original Google Doc and README had erroneous I1/I2 formulas; the TeX and Lean use I1=|{u in K:u²=1}| and I2=|{(u,v):u²=v²=1,uv in K}|. Original PDF preserved as manuscript-original.pdf; CI builds corrected manuscript.pdf.

## Reproduce

```sh
unzip grinberg_mao_lean.zip
(cd grinberg_mao_lean && lake build)
python3 verify_grinberg_mao.py
```

# Priority assessment — MO 277284

## Mathematical result

**Status: 🟡 Provisional first proof of the necessity direction for Question 1.**

The theorem states that \(\operatorname{Mod}_R\) has enough ordinary injectives iff \(R\) is additively regular, equivalently iff
\[
\exists s\in R,\qquad 1_R+1_R+s=1_R.
\]

The witness equivalence is elementary: if \(1+1+s=1\), then \(r+r+sr=(1+1+s)r=r\) for every \(r\); conversely additive regularity applied to \(1\) supplies \(s\).

### Prior work

- **Katsov (1997)** proved the sufficiency direction in greater strength: every semimodule over an additively regular semiring has an injective envelope, hence enough injectives. Y. Katsov, *Tensor products and injective envelopes of semimodules over additively regular semirings*, Algebra Colloquium 4(2) (1997), 121–131. [Bibliographic record](https://www.mathnet.ru/links/7b535d0e65ca1b104f3dbc1ecc209bc7/into_410_refs_eng.pdf#page=2).
- **Il'in (2021)** proved that the stronger property “every semimodule has an injective envelope” forces additive regularity. S. N. Il'in, [Journal of Algebra and Its Applications 20(7) (2021), 2150130](https://doi.org/10.1142/S0219498821501309). Injective envelopes require essential embeddings; enough injectives alone does not impose essentiality.
- Golan's idempotent case and related specialized injective-semimodule literature are relevant special cases, but they do not provide the necessity result under the weaker enough-injectives hypothesis.

The 2017 MathOverflow edit proposes that if no uniform law \(nr=(n+1)r\) holds, enough injectives forces \(R\) to be a ring. The claim is false as stated: \(\mathbb Z\times\mathbb B\) is additively regular and has enough injectives by Katsov, but \((1,0)\) violates every such uniform law. This proposed argument is not counted as an earlier proof.

The new mathematical step is therefore the implication from **mere enough injectives** to additive regularity. Targeted literature searches found no earlier proof of this implication. The priority assessment remains provisional.

## Lean formalization

**Status: 🟡 Provisional first end-to-end formalization located.**

Targeted public GitHub searches for MO 277284, the exact criterion, additive regularity, and the main Lean declarations found no equivalent implementation. The supplied Lean 4.36.0 project formalizes both directions, the explicit injective cogenerators, joint cogeneration, and coinduction. It has 6 Lean files, 3,381 lines, 165 declarations, **Init**-only imports, **autoImplicit = false**, **warningAsError = true**, and zero **sorry**/**admit**/custom **axiom** declarations. Gemini reports **lake build** 14/14, zero warnings, and only **propext**, **Classical.choice**, **Quot.sound**; repository CI independently replays the build and audits principal theorem dependencies.

## Scope

- Ordinary injectivity is with respect to all monomorphisms.
- This paper answers MathOverflow Question 1 only; Questions 2–4 are not claimed.
- e-injective, i-injective, c-i-injective and regular-injective variants are not substituted for ordinary injectivity.
- Mathematical and Lean priority are both provisional pending wider independent review.

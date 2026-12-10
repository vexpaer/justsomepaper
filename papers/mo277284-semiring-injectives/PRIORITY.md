# Priority assessment — MO 277284

## Mathematical result

**Status: 🟡 Provisional first complete characterization for Question 1.**

The result characterizes exactly those unital, possibly noncommutative semirings \(R\) for which the category of left \(R\)-modules has enough ordinary injectives:
\[
\operatorname{Mod}_R\text{ has enough injectives}
\iff
\exists s\in R,\quad 1_R+1_R+s=1_R.
\]

The original [MathOverflow 277284 question](https://mathoverflow.net/questions/277284/which-semirings-have-enough-injectives-in-their-category-of-modules) was asked by Tim Campion on 2017-07-26. The public page still has no answer as of 2026-12-11. The post contains separate Questions 2–4 about subvarieties, congruence-modularity and residual smallness; this paper answers Question 1 only.

### Prior work credited

- **Rings:** every unital ring has enough injectives by the classical character-module construction using \(\mathbb Q/\mathbb Z\).
- **Campion's partial result:** the 2017 MathOverflow edit proves that if no uniform idempotency law $nr=(n+1)r$ holds for any $n$, then enough injectives forces $R$ to be a ring. This leaves the uniform-idempotency cases open.
- **Additively idempotent semirings:** Golan, *Semirings and Their Applications* (1999), Chapter 17, Corollary 17.34, establishes this special case. [DOI](https://doi.org/10.1007/978-94-015-9333-5_17).
- **Injective semimodules in specialized settings:** Di Nola, Lenzi, Nam and Vannucci, *Journal of Algebra* 538 (2019), 81–109, characterize injective semimodules over additively idempotent division semirings and chain MV-semirings. [DOI](https://doi.org/10.1016/j.jalgebra.2019.07.025).
- **e-/i-/c-i-injective notions:** Abuhlail–Noegraha, [arXiv:1904.07708 (2019)](https://arxiv.org/abs/1904.07708), and [Journal of Algebra and Its Applications (2022)](https://doi.org/10.1142/S0219498822502425), including the embedding of arbitrary semimodules into c-i-injective semimodules. These notions are not the ordinary injectivity considered here.

The criterion includes the classical ring and additively idempotent cases but also covers non-ring, non-idempotent examples, e.g. \(\mathbb N/(1=3)\) and \(\mathbb Z\times\mathbb B\), while excluding \(\mathbb N\) and \(\mathbb N/(2=3)\). Targeted literature searches found no earlier equivalent necessary-and-sufficient criterion. This is a search-based priority assessment, not a proof of global priority.

## Lean formalization

**Status: 🟡 Provisional first end-to-end formalization of the criterion.**

Targeted public GitHub searches for the MO identifier, exact theorem title, criterion \(1+1+s=1\), and the main Lean declaration found no equivalent implementation. Mathlib has a semimodule-category construction, but no matching enough-injectives classification was located.

The supplied Lean 4.36.0 project formalizes both directions, the explicit \(D_1,D_2\) injective cogenerators, their joint cogeneration, and the coinduction argument. It has 6 Lean files, 3,381 lines, 165 declarations, **Init**-only imports, **autoImplicit = false**, **warningAsError = true**, and zero **sorry**/**admit**/custom **axiom** declarations. Gemini reports **lake build** 14/14, zero warnings and only **propext**, **Classical.choice**, **Quot.sound**; the intake rule accepts that supplied result. The repository CI independently replays the build and audits the principal theorem dependencies.

## Scope

- Ordinary injectivity is with respect to all monomorphisms.
- This paper answers MathOverflow Question 1; Question 2 on arbitrary subvarieties is not claimed.
- e-injective, i-injective, c-i-injective and regular-injective variants are not substituted for ordinary injectivity.
- Mathematical and Lean priority are both provisional pending wider independent review.

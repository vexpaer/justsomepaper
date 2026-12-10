# MO 277284 — Which semirings have enough injectives?

**Author:** Ximing Wang  
**Status:** 🟡 Provisional first proof of the necessity direction; the sufficiency direction is prior work.  
**Original question:** [Tim Campion, MathOverflow 277284 (2017-07-26)](https://mathoverflow.net/questions/277284/which-semirings-have-enough-injectives-in-their-category-of-modules)

[PDF (release asset)](https://github.com/vexpaer/justsomepaper/releases/download/mo277284-semiring-injectives-v1.0.2/MO_277284_Semiring_Injectives.pdf) · [TeX](MO_277284_Semiring_Injectives.tex) · [Lean project](MO277284Lean.zip) · [Python verifier](verify_mo277284.py) · [Priority assessment](PRIORITY.md)

## Main theorem

For every unital semiring \(R\), not necessarily commutative, the category of left \(R\)-modules has enough **ordinary injective objects** iff
\[
\exists s\in R,\qquad 1_R+1_R+s=1_R.
\]

This condition is exactly **additive regularity**: a semiring is additively regular iff every \(r\in R\) admits \(t\in R\) with \(r+r+t=r\). If \(1+1+s=1\), take \(t=sr\); conversely take \(r=1\).

This answers Question 1 of MO 277284. Questions 2–4 about subvarieties, congruence-modularity and residual smallness are outside scope.

## Proof outline

- **Necessity (new step).** From an embedding of a carefully constructed quotient module into an injective module, derive \(1+1+s=1\). This uses only the existence of enough injectives, not an essential embedding or an injective envelope.
- **Sufficiency (known, with an explicit formalized proof here).** Additive regularity gives a universal action of \(S_0=\mathbb N[s]/(2+s=1)\). The supplied proof constructs two injective cogenerators:
  - \(D_1=(\mathbb Q/\mathbb Z)\sqcup\{\top\}\), with \(s(q)=-q\) and \(\top\) absorbing;
  - \(D_2=\mathbb N\cup\{\infty\}\), with addition \(\max\), \(\infty\) absorbing, and \(s(k+1)=k\).
  Coinduction \(\mathrm{Hom}_{S_0}(R,-)\), right adjoint to restriction, transfers injectivity and joint cogeneration to \(R\)-modules.

## Prior art and novelty

- **Katsov (1997)** proved that every semimodule over an additively regular semiring has an injective envelope, hence enough injectives. Y. Katsov, *Tensor products and injective envelopes of semimodules over additively regular semirings*, Algebra Colloquium 4(2) (1997), 121–131. [Bibliographic record](https://www.mathnet.ru/links/7b535d0e65ca1b104f3dbc1ecc209bc7/into_410_refs_eng.pdf#page=2).
- **Il'in (2021)** proved the converse for the stronger property that every semimodule has an injective envelope. S. N. Il'in, [*On semirings all of whose semimodules have injective envelopes*](https://doi.org/10.1142/S0219498821501309), Journal of Algebra and Its Applications 20(7) (2021), 2150130. An injective envelope is an essential embedding; this does not by itself establish that the weaker property of merely having enough injectives forces additive regularity.
- Golan, [*Semirings and Their Applications* (1999), Chapter 17](https://doi.org/10.1007/978-94-015-9333-5_17), Corollary 17.34, gives the additively idempotent case. Related specialized results include Di Nola et al. (2019) and Abuhlail–Noegraha (2019/2022), whose e-/i-/c-i-injective notions are distinct from ordinary injectivity.
- The 2017 MathOverflow edit suggests that without a uniform idempotency law \(nr=(n+1)r\), only rings can have enough injectives. This is false as stated: \(R=\mathbb Z\times\mathbb B\) is additively regular (for \((a,b)\), choose \((-a,0)\)), so Katsov's theorem gives enough injectives, while \((1,0)\) rules out every uniform law \(nr=(n+1)r\).
- Targeted literature searches found no prior proof of the implication from **mere enough injectives** to additive regularity, and public GitHub searches found no equivalent Lean implementation. The mathematical priority claim is therefore **provisional** and limited to this necessity direction.

## Lean and computational verification

The supplied Lean 4.36.0 project contains 6 Lean files, 3,381 lines and 165 declarations. It uses **Init** only, sets **autoImplicit = false** and **warningAsError = true**, and contains no **sorry**, **admit** or custom **axiom** declarations. Gemini's supplied build report is 14/14 jobs passed, zero warnings, with only the standard axioms **propext**, **Classical.choice** and **Quot.sound**; this report is accepted under the intake rule. The repository CI independently rebuilds and audits the main theorem, both injective cogenerators, joint cogeneration and the Python checks.

The Python verifier was run during intake: **4/4 test suites passed**.

## Reproduction

    unzip MO277284Lean.zip -d lean
    cd lean
    lake build
    cd ..
    python3 verify_mo277284.py

The GitHub Actions workflow compiles the TeX to a PDF release asset.

## Expository correction

The original Drive draft described the \(D_2\) extension as a supremum. The actual Lean construction **hittingMap** assigns the **least** \(k\in\mathbb N\) for which \(s^k(b)\in B_0\), or \(\infty\) if no such \(k\) exists. The repository TeX corrects this prose to match the formal construction.

## Version note

Version 1.0.2 supersedes v1.0.0 and v1.0.1, which predate the prior-art correction. Use v1.0.2 as the current version.

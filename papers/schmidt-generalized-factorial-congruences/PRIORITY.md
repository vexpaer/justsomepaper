# Priority review — Schmidt generalized-factorial congruences

**Assessment date:** 2026-12-05  
**Mathematical priority:** 🟡 provisional first proof of the conjectured congruence assertions (10b)–(10c).  
**Lean priority:** 🟡 provisional first formalization of these specific congruence results.

## Prior work that limits the novelty claim

Schmidt's 2017 *Journal of Integer Sequences* article, “Jacobi-Type Continued Fractions for the Ordinary Generating Functions of Generalized Factorial Functions” ([arXiv:1610.09691](https://arxiv.org/abs/1610.09691)), already establishes congruence representations for generalized products \(p_n(\alpha,R)\) modulo arbitrary fixed integers using rational convergent/partial-fraction expansions; see equations (18)–(19). Schmidt's 2018 paper explicitly acknowledges this earlier work in §2.3 and says it takes an alternate finite-difference route. The present priority claim is restricted to the specific finite binomial-sum formulas (10b)–(10c) posed as conjectures in 2018, not to the existence of congruences for \(p_n\) in general.

## Mathematical priority

Schmidt's *New Congruences and Finite Difference Equations for Generalized Factorial Functions*, *INTEGERS* 18 (2018), #A78, explicitly states Conjecture 1 and the stronger Remark 1 conjecture in §2.3, pp. 5–6. The supplied argument proves the congruence assertions for arbitrary integer \(\alpha,R\), all \(h\geq1\), and all \(t\geq0\), with the stronger moduli \(h\alpha\) and \(h\alpha^{t+1}\). The core lemma is an independent arithmetic proof based on Bézout and prime-power decomposition.

Targeted searches on 2026-12-05 used the exact paper title, the arXiv identifier, the phrases “Schmidt Conjecture 1,” “generalized factorial congruences,” and the strengthened modulus. No later proof of these conjectures was located. The original paper remains the identified source that explicitly records the questions as conjectures. Priority is provisional, not a certificate of worldwide absence.

## Lean priority

Targeted GitHub searches used the exact theorem identifier `k_dvd_pow_mul_pSeq`, `GeneralizedFactorial`, `1701.04741` with Lean, and the Schmidt/generalized-factorial terminology. No equivalent Lean implementation of the arithmetic lemma or the conjecture-specific congruences was located.

Mathlib already defines general rising/falling Pochhammer polynomials and proves basic identities: [Mathlib.RingTheory.Polynomial.Pochhammer](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Pochhammer.html). Those declarations are prior formalized infrastructure for factorial products; they do not provide the divisibility lemma or Schmidt congruences proved here. This project uses pure Lean 4.36.0 without Mathlib. The supplied Gemini clean-build report is accepted under the intake rule; repository CI adds an independent build and axiom audit.

## Exact scope

- The formalized exact expansion (10a) is its \(r=0\) specialization. Schmidt's general-\(r\) coefficient form is already represented by the numerator coefficient formula (7b); no new general-\(r\) formalization is claimed.
- The formalized Section 3.1 binomial-divisibility gap is the witness \(h=9,k=3\). The broader statement about every odd composite modulus is not separately formalized.
- For \(\alpha=0\), (10c) is handled as its integer-cleared polynomial extension.

## Evidence and source links

1. Schmidt, *INTEGERS* 18 (2018), #A78: https://math.colgate.edu/~integers/s78/s78.pdf
2. arXiv:1701.04741: https://arxiv.org/abs/1701.04741
3. Mathlib Pochhammer API: https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Pochhammer.html
4. GitHub code search for the exact Lean theorem name: https://github.com/search?q=%22k_dvd_pow_mul_pSeq%22&type=code
5. GitHub search for the source arXiv identifier and Lean: https://github.com/search?q=%221701.04741%22+Lean&type=code
6. Repository search: https://github.com/vexpaer/justsomepaper/search?q=GeneralizedFactorial&type=code

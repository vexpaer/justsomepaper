# OEIS A326602 — Lean 4 formalization

**Author:** Ximing Wang · 27 November 2026

[Manuscript PDF](paper/oeis_a326602_paper.pdf) · [LaTeX source](paper/oeis_a326602_paper.tex) · [Original source bundle](original/oeis-a326602-lean.zip)

## Result

Paul D. Hanna conjectured in 2019 that the coefficients of [OEIS A326602](https://oeis.org/A326602) are odd precisely at square indices. Let

$$A(x)=\sum_{n\ge0}\frac{(x^{2n}+x)^n}{(1+x^{2n+1})^{n+1}}\in\mathbb Z[[x]],\qquad a(n)=[x^{2n}]A(x).$$

The supplied proof establishes the signed multinomial triple-sum identity, evenness of the series, and `Odd (a n) ↔ ∃ b : ℕ, n = b ^ 2`. The argument pairs triples under the involution swapping the first and third coordinates; nonzero diagonal terms are even by the central binomial coefficient identity.

The supplied manuscript reports a successful Lean 4.33.1 build and standard axioms only. The original repository's CI completed successfully on the source snapshot `d6388d5bb3b87d44f44ea72e9f57fa4216677db0` (Lean build and nine-theorem axiom audit). The migrated files retain the original blob hashes; see [new CI runs](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml) and [migration provenance](MIGRATION.md). No claim of independently established priority or peer review is made. This work was developed with AI assistance.

## Reproduce

The original ZIP contains the exact 781-line source. The readable source at `FormalConjectures/OEIS/326602.lean` is a whitespace-normalized copy from the supplied Google Docs file. The verification script compares the two ignoring blank lines and surrounding whitespace and uses the exact ZIP source.

```sh
bash scripts/verify.sh
```

The script checks out Formal Conjectures at `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean 4.33.1), builds the module and prints the axioms of the five central theorems and four initial-value checks. No changes are pushed to upstream.

## Prior proof and attribution

The mathematical argument was publicly recorded on November 1, 2026 in [trureturing Issue #25051](https://github.com/the-omega-institute/trureturing/issues/25051), including the same multinomial expansion and involution. This project is a separately developed Lean formalization, with no mathematical or formalization priority claim. Generative AI was used substantially in proof development, Lean implementation, manuscript drafting and literature review. The original ZIP is retained as historical provenance; use the revised manuscript outside that ZIP for citation.

## Related work and citation

- [OEIS A326602](https://oeis.org/A326602), Hanna (2019).
- [OEIS A323557](https://oeis.org/A323557), a related series; [AlphaProof Nexus Lean proof](https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/OEIS/oeis_323557_conjecture_0.lean) for its distinct pronic-index parity implication uses a related involution argument.
- [Citation metadata](CITATION.cff). Cite the version-specific Zenodo DOI when available. The paper-specific release tag is `oeis-a326602-v1.0.0`.

## Palomar registration

**Palomar registration:** [`PALOMAR-2026-12-15-000031`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000031&version=1) (registered 2026-12-15, version 1; isolated snapshot commit `7b9ebdd76af2e155e94db8c11feafbc2a23fc5be`, project path `oeis-326602`). Verification status: mechanically verified by Palomar (Comparator and the independent checkers con-ron and nanoda; [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49032076520)); the automated editorial review recorded outcome `neutral` (no blocking problem, one non-blocking provenance warning). Registration records machine-checked verification, not endorsement or novelty.

## License

Lean source retains its Apache-2.0 notice; see [LICENSE](LICENSE). Original manuscript materials are available under [CC BY 4.0](LICENSE-PAPER). Third-party dependencies retain their own licenses.

## Independent audit (December 24, 2026)

Direct rational-summand expansion matched the first 301 published values, and all 300 odd-degree coefficients through degree 599 were zero. All 4,101 published b-file terms satisfy the square-parity condition. These are finite exact arithmetic checks, not proofs of the unbounded statements. Run the [independent checker](../verify_oeis_formalizations.py) from a temporary directory; it downloads only public OEIS data if not already present.

The [historical CI run](https://github.com/vexpaer/justsomepaper/actions/runs/49588283379) succeeded, including the named proof build and axiom-audit step. The Lean source at commit `979e602091c141d8323fa0c3136e0e52c18b0772` has the identical Git blob `630bac7e1a6ac4d44aef69d27e8aa0b18960ff3c` as this snapshot. This checks historical CI provenance, not a new local Lean build.

The equivalent Left to Solve proof [PR #30747](https://github.com/lefttosolve2/open-math-agents/pull/30747) is merged and its proof file is present on the platform's main branch. No duplicate submission or mathematical priority claim is warranted.

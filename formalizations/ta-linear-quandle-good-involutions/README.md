# Good involutions of finite linear quandles — Lean formalization

**Mathematical priority:** ❌ prior result. **Lean priority:** 🟡 provisional first complete formalization located (2026-12-05).

This is a formalization-only entry. It does not claim a first mathematical proof or a new resolution of Ta's conjecture.

## Prior mathematics and formalization gap

Lực Ta's [Conjecture 5.13](https://arxiv.org/abs/2508.16772) asks whether
\[
|\operatorname{Good}(\Lambda_{4n,2n-1})|=10
\]
for every odd integer \(n\ge 3\). The conjecture was already proved by Machina Mathematica / Korea Superintelligence Labs in *Good involutions of linear quandles: a conjecture of Ta, and a complete count when 4 ∤ N*, Ideosphere version 2 (source snapshot 2026-08-30): [paper and claim ledger](https://ideosphere.ai/papers/good-inv).

More importantly for priority, that earlier work already proves the same **complete two-case classification for every modulus** as its Theorem 9.1. Its PDF explicitly says this theorem is proved by ordinary mathematics but is the one result not machine-checked. The Ideosphere ledger records the complete classification as prose (GI-C) and the second branch (GI-10/GI-11) without a Lean-bound theorem. The earlier dossier contains substantial Lean work on the first branch and Ta's conjectured family, but it does not formalize the full two-case theorem. Therefore:

- **Proof first:** no. The complete mathematical result is prior.
- **Lean first:** provisionally yes for the complete two-case classification, especially the \(\gcd(d,q)=2\) branch.

The original [Ta repository](https://github.com/luc-ta/Symmetric-Linear-Quandles) is explicitly a GAP enumeration program; its root contains a README and GAP data, not a Lean implementation. Targeted public GitHub code searches for the topic, `IsGoodInvolution LinearQuandle`, and the theorem identifiers found no equivalent full Lean formalization. The Lean-priority assessment remains provisional rather than a claim of exhaustive worldwide priority.

## Formalized classification

For the standard linear/Alexander quandle \(\Lambda_{m,k}\) on \(\mathbb Z/m\mathbb Z\), with \(\gcd(k,m)=1\), define
\[
d=\gcd(|k-1|,m),\qquad q=m/d,
\]
and
\[
W(r,g)=\sum_{i=0}^{\lfloor r/2\rfloor}
\frac{r!}{(r-2i)!\,i!\,2^i}\,g^{r-i}.
\]

The formalized theorem proves:

1. If \(m\nmid(k^2-1)\), there are no good involutions.
2. If \(m\mid(k^2-1)\), then \(\gcd(d,q)\in\{1,2\}\), and
\[
|\operatorname{Good}(\Lambda_{m,k})|=
\begin{cases}
W(d,1),&\gcd(d,q)=1,\\
W(d/2,2)^2,&\gcd(d,q)=2.
\end{cases}
\]

The master theorem is `LinearQuandle.linear_quandle_good_involution_classification`. The package also formalizes:

- Ta's Conjecture 5.13: \(W(4,1)=10\) for every odd \(n\ge3\);
- the correction that the odd family has four connected components, the residue classes modulo 4, each of size \(n\);
- Ta's even-n remark (count 4), Theorem 5.11, Proposition 5.9, and the trivial-quandle count;
- the arithmetic dichotomy and explicit bijections reducing the count to weighted involutions.

**Domain clarification.** A standard Alexander quandle requires \(\gcd(k,m)=1\). The Lean development extends the affine-operation predicate to arbitrary integer \(k\); when \(m\mid(k^2-1)\), \(k\) is automatically a unit, while the non-kei branch has no good maps. Thus the zero branch for non-units is an auxiliary algebraic statement, not a claim that a non-unit affine operation is a quandle.

## Verification

The supplied source archive reports Lean 4.36.0, zero Mathlib dependencies, six Lean source files, 89 theorem/lemma declarations, zero `sorry`, and no custom axioms. Its README reports `lake clean && lake build` completed with 14/14 jobs, zero errors, and zero warnings. This repository adds a collection CI build and a named-theorem axiom audit.

The independent Python verifier was run during import; all six groups passed:

1. recurrence versus factorial-sum formula for \(W(r,g)\);
2. \(\gcd(d,q)\in\{1,2\}\) for all checked linear kei pairs up to modulus 200;
3. Ta's Conjecture 5.13, Remark 5.14, and the orbit correction;
4. direct raw-axiom enumeration for small moduli;
5. all 27 rows of Ta's Table 2;
6. explicit enumeration of the ten good involutions for \(\Lambda_{12,5}\).

Reproduce from this directory:

```bash
unzip -q linear_quandle_lean4.zip
cd LinearQuandle
lake clean && lake build
lake env lean ../Audit.lean
cd ..
python3 verify_linear_quandle.py
```

## Preserved source files

- `linear_quandle_lean4.zip` — original Lean archive, unchanged.
- `paper/paper.pdf` and `paper/paper.tex` — supplied manuscript, preserved unchanged.
- `verify_linear_quandle.py` — independent Python verifier, preserved unchanged.
- `Audit.lean` — collection axiom-audit entrypoint.

The separate Google Docs manuscript and README draft remain in the archived Drive folder. The Docs summary shortens the good-involution definition to \(\rho(x)\triangleright x=x\), which is insufficient by itself; the supplied TeX/PDF and formalization use the standard conditions \(\rho\circ s_y=s_y\circ\rho\) and \(s_{\rho(y)}=s_y^{-1}\). Use the TeX/PDF as the canonical manuscript pending correction of that Docs draft.

## Links

- [Original Ta preprint](https://arxiv.org/abs/2508.16772)
- [Prior complete classification, Ideosphere v2](https://ideosphere.ai/papers/good-inv)
- [Original GAP enumeration repository](https://github.com/luc-ta/Symmetric-Linear-Quandles)
- [Original Google Docs manuscript](https://docs.google.com/document/d/1NibNuLCUnXMlG2FXkN400BXdfnoySvYeawMgfJE3dVs/edit)
- [Original Drive archive](https://drive.google.com/drive/folders/1wW3VOeXZtH2eswSq-K-BCVjhtY2kJ9uD)

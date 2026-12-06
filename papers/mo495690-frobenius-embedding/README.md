# MathOverflow 495690 — Frobenius embedding obstruction

**Author:** Ximing Wang.

[MathOverflow Question 1](https://mathoverflow.net/questions/495690) · [Left to Solve](https://lefttosolve.com/p/mo-495690) · [Original Drive archive](https://drive.google.com/drive/folders/1kJBo5vhJLGftnWsYRczosFoYNAX7Xy_b)

**Result:** the current Hall-\(\pi\)-restricted version of Question 1 is false. For \(p=3\) and every prime \(q\equiv1\pmod3\) with \(m=(q-1)_{2'}>3\), the construction gives a Frobenius group \(G_q=K_q\rtimes C_3\) with a one-dimensional central chief factor, while every odd-order automorphism of \(K_q\) coprime to \(q\) has order dividing 3. Therefore \(K_q\) cannot admit a faithful action of the cyclic Hall subgroup \(C_m\), and the requested larger Frobenius group cannot exist.

## Main construction

- \(K_q\) has underlying set \((\mathbb Z/q^2\mathbb Z)^6\), order \(q^{12}\), nilpotency class 2 and exponent \(q^2\).
- Its multiplication is \(u\star v=u+v+qB(\bar u,\bar v)\), with \(B((u_1,u_2),(v_1,v_2))=(D(u_2\times v_2),u_1\times v_1)\) and \(D=J_3(1)\).
- A lifted primitive third root \(z_1\pmod{q^2}\), with \(z_2=z_1^2\), gives the fixed-point-free order-3 automorphism \(\sigma(u_1,u_2)=(z_1u_1,z_2u_2)\).
- \(A=\langle(0,0,0,q,0,0)\rangle\) is a central, \(\sigma\)-invariant chief factor of dimension 1. Thus the current Hall \(\pi\)-subgroup has order \((q-1)_{2'}\).
- The rank locus \(\{w:\operatorname{rank}(\operatorname{ad}_w)\le2\}=V_1\cup V_2\) forces every induced alternating-algebra automorphism to preserve or swap the two summands. The cofactor identity and the Jordan-block centralizer then bound its order by \(6q\); the exponent-\(q\) kernel of the automorphism map yields the order-dividing-3 conclusion for odd-order automorphisms coprime to \(q\).

Explicit examples include \(q=19,|C|=9\) and \(q=31,|C|=15\). The Python verifier also checks \(q=37,43,61\).

## Prior-work and priority check

The current MathOverflow page has no posted answers. It does contain earlier comments by Richard Lyons and Derek Holt (2025-06-04) about a \(7^{1+2}:3\) example with a complement of order 6. The question was edited on 2025-06-05 to impose the Hall-\(\pi\) restriction. For \(p=3,q=7\), the current restriction makes \(|C|=3\), not 6, so that pre-edit comment does not settle the current question. The present counterexamples begin at \(q=19\).

The Left to Solve catalogue still reports the problem as open, with no Lean statement and no activity. Targeted searches for the MathOverflow ID, title, construction, and theorem identifiers found no equivalent public proof or Lean implementation. The older fixed-point-free automorphism literature, including Gross (1968), is relevant background but does not contain this specific exponent-\(q^2\) automorphism-order obstruction. Mathematical priority is therefore **🟡 provisional first**.

## Lean coverage

The supplied standalone Lean 4.36.0 project contains 3,364 lines and 233 theorem declarations, no Mathlib dependency, no sorry/admit, and no custom axiom declarations. Gemini reports lake build passed. The main formal theorem proves the automorphism-order obstruction under an already supplied lifted third root; the project also verifies the fixed-point-free order-3 action, the invariant central embedding, and explicit cases \(q=19,31\).

The formalization does not state the general existence of the lifted root, the semidirect-product construction, or the final faithful-action/embedding reduction as standalone Lean theorems. Accordingly, Lean priority is **🟡 provisional for the core obstruction**, not a claim of complete end-to-end formalization of the original group-embedding statement.

## Erratum to the source table

The original table's lifted cube roots for three sample primes were incorrect. The corrected values are:

| \(q\) | Modulus \(q^2\) | Correct lift \(z_1\) |
| ---: | ---: | ---: |
| 37 | 1369 | 787 |
| 43 | 1849 | 1425 |
| 61 | 3721 | 1660 |

The repository TeX and Python verifier include these corrections. The original Drive archive is retained as the submitted source bundle.

## Files and reproduction

- MO495690_Frobenius_Embedding_Counterexample.tex — corrected manuscript source.
- MO495690_Lean_Source.zip — standalone Lean source.
- verify_mo495690.py — independent zero-dependency Python checks.
- The CI workflow builds Lean, audits the main declarations, runs Python checks, compiles the manuscript PDF with LuaLaTeX, and publishes the release.

```bash
unzip -q MO495690_Lean_Source.zip -d MO495690_Lean
cd MO495690_Lean
lake build
cd ..
python3 verify_mo495690.py
```

**O.W.L. research rating:** 🐈 **P** (60/100, provisional). Question 2 is not addressed.

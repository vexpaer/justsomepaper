# Complete Classification of Finite Groups of Cyclicality Index 3

**Author:** Ximing Wang.

**MathOverflow 343351** · Provisional first complete classification · Pure Lean 4.36.0 formalization

[Manuscript PDF](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Complete Lean bundle](MO343351_Cyclicality_Index_3_Bundle.zip) · [Original MathOverflow question](https://mathoverflow.net/questions/343351)

## Main results

For a finite group \(G\), define its cyclicality index recursively by
\[
\operatorname{CI}(G)=
\begin{cases}
1,&G\text{ is cyclic},\\
1+\max_{H<G}\operatorname{CI}(H),&G\text{ is non-cyclic}.
\end{cases}
\]

The manuscript proves:

1. **Solvability:** every finite group \(G\) with \(\operatorname{CI}(G)=3\) is solvable.
2. **Complete classification:** \(\operatorname{CI}(G)=3\) if and only if \(G\) belongs to one of 17 pairwise-disjoint structural families, represented by 19 explicit isomorphism constructors, arranged in four classes:
   - nilpotent \(p\)-groups;
   - composite nilpotent groups;
   - solvable non-nilpotent groups with three prime divisors;
   - solvable non-nilpotent groups with two prime divisors.
3. **CI=2 baseline:** a formalized Miller–Moreno classification of finite groups with cyclicality index 2.

## Formal verification

- Lean toolchain: `leanprover/lean4:v4.36.0`; zero Mathlib dependencies.
- The supplied bundle contains 20 Lean source files and 24,195 lines.
- The supplied verification report states that `lake clean && lake build` exits successfully with zero errors and warnings, zero `sorry`, zero `admit`, and zero custom `axiom`.
- The reported kernel axiom set for the classification theorem is `[propext, Classical.choice, Quot.sound]`.
- `verify_mo343351.py` independently constructs multiplication tables, enumerates subgroups, and checks 30 representatives from all 17 families plus 8 CI=2 / CI=4 controls. The script was run during intake; all 38 checks passed.

The repository CI workflow extracts the supplied Lean bundle, runs `lake build`, checks for placeholders, runs the Python verifier, and publishes the versioned release after successful verification.

## Reproduce

```bash
unzip -q MO343351_Cyclicality_Index_3_Bundle.zip -d /tmp/mo343351
cd /tmp/mo343351/25_MO343351_Cyclicality_Index_3
lake build
python3 verify_mo343351.py
```

## Priority status

Mathematical priority and Lean priority are assessed separately. Both are recorded as **provisional first** in [PRIORITY.md](PRIORITY.md); the original MathOverflow and Math.SE discussions, including the previously noted direct-product subcase, are credited there.

# Priority and Prior-Work Review — MO 434128

**Mathematics: 🟡 provisional first complete proof.**  
**Lean: 🟡 provisional first end-to-end formalization of the subgroup characterization.**

## Original problem status

[The MathOverflow question](https://mathoverflow.net/questions/434128/derived-subgroups-of-2-adic-congruence-subgroups-of-mathrmsl-2) asks for the exact derived subgroup of every principal congruence subgroup of \(\mathrm{SL}_2(\mathbb Z_2)\). The question-detail page checked on 2026-12-11 displays the original question and a 2025 comment asking for references, but no posted answer body. The group-theory tag listing had an inconsistent cached answer count; the direct question page was used for the status judgment.

The manuscript supplies the complete \(p=2\) classification for all \(r\ge1\), including the exceptional \(r=1\) subgroup \(K_1\), the \(r\ge2\) subgroup \(H_r\), and the corresponding indices and abelianization structures.

## Literature search

Targeted searches on 2026-12-11 included:

- "derived subgroup" "SL_2(Z_2)" congruence subgroup
- "commutator subgroup" "principal congruence subgroup" "SL_2(Z_p)" p=2
- "abelianization" "SL_2(Z_2)" principal congruence
- the exact \(H_r\) divisibility condition and the \(K_1\) congruence condition.

No prior publication or public note containing the same all-level \(p=2\) classification was found. This is a targeted search, not an exhaustive literature review.

A nearby question, [MathOverflow 434458](https://mathoverflow.net/questions/434458/generators-of-of-p-adic-congruence-subgroups-of-operatornamesl-2), concerns topological generators for odd \(p\). Its comments use the uniform pro-\(p\) / Frattini-quotient viewpoint; it does not determine the \(p=2\) derived subgroups.

## GitHub and Lean search

Global GitHub code searches for the exact package and theorem names returned no matching implementation:

- [MO434128Lean](https://github.com/search?q=%22MO434128Lean%22&type=code)
- [gamma_derived_iff_inHr](https://github.com/search?q=%22gamma_derived_iff_inHr%22&type=code)
- [inK1_inDerived_r1](https://github.com/search?q=%22inK1_inDerived_r1%22&type=code)

The submitted Lean package is therefore recorded as a provisional first end-to-end formalization of the two subgroup equalities and their unified characterization.

## Formalization boundary

Lean verifies the subgroup-characterization equivalences. The subgroup indices and abelianization isomorphisms are proved in the manuscript and independently checked by finite quotient computations; they are not formalized in Lean. The exact coverage is documented in SCOPE_AUDIT.md.

## Conclusion

- **Proof priority:** yes, provisionally first complete public solution to the unanswered MathOverflow problem.
- **Lean priority:** yes, provisionally first public end-to-end Lean formalization of the derived-subgroup characterization.
- The priority claims are limited to the searched public literature and GitHub sources; they are not claims of exhaustive coverage.

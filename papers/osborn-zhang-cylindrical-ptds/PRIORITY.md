# Priority Review — Osborn–Zhang 2026 Problem 2.8

Review date: 2026-12-04.

## Mathematical proof priority

**Status: 🟡 provisional first public resolution.**

The relevant open problem is stated in Sawyer Osborn and Ping Zhang, “From princes on chessboards to proper total domination in graphs,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 129 (2026), 33–48, [DOI 10.61091/jcmcc129-03](https://doi.org/10.61091/jcmcc129-03), Problem 2.8.

The same authors' “Proper Total Domination in Generalized Fans and Wheels,” *Symmetry* 18(7) (2026), 1092, published 27 June 2026, [DOI 10.3390/sym18071092](https://doi.org/10.3390/sym18071092), still says that a characterization for odd \(n\geq5\) was not known.

The supplied manuscript gives a complete classification for all odd \(n\geq5\), \(m\geq3\), including the exceptions \((5,6)\) and \((5,8)\), and the general \(m=4\) obstruction. Targeted literature searches on 2026-12-04 found no equivalent prior proof. Relevant entry points: [original Problem 2.8](https://combinatorialpress.com/jcmcc-articles/volume-129/from-princes-on-chessboards-to-proper-total-domination-in-graphs/), [June 2026 status paper](https://www.mdpi.com/2073-8994/18/7/1092), and [arXiv search](https://arxiv.org/search/?query=proper+total+domination+cylindrical&searchtype=all). Priority remains provisional because public searches cannot certify universal priority.

## Lean priority

**Status: 🟡 provisional first public formalization.**

The submitted Lean 4.36.0 bundle formalizes:
- CylindricalPTDS.odd_cylinder_ptds_iff;
- CylindricalPTDS.problem_2_8_classification;
- CylindricalPTDS.odd_P4_obstruction;
- the finite transition certificates, transfer-matrix exclusions, explicit templates, and infinite lifting arguments.

The bundle has no Mathlib dependency. Source inspection found no unfinished proof terms or custom axiom declarations; the supplied report states that the Lean build passed. Repository CI runs lake build, an axioms audit, and the independent Python verifier.

Exact-identifier public code-search entry points: [CylindricalPTDS](https://github.com/search?q=%22CylindricalPTDS%22&type=code), [odd_cylinder_ptds_iff](https://github.com/search?q=%22odd_cylinder_ptds_iff%22&type=code), and [problem_2_8_classification](https://github.com/search?q=%22problem_2_8_classification%22&type=code). No equivalent public Lean implementation was located. Lean priority remains provisional pending external confirmation.

## Scope distinctions

The earlier even-\(n\) results, the \(n=3\) classification, and the \(m\equiv3\pmod4\) odd-\(n\) constructions are credited to Osborn and Zhang. Novelty is claimed only for the new classification and its new proof/formalization scope.

# Arithmetic subderivatives: p-adic discontinuity (independent Lean formalization)

**Mathematical priority: prior. Lean priority: provisional first equivalent finite-set formalization (search 2026-12-07).**

Haukkanen, Merikoski and Tossavainen (2020), [JIS 20.7.3](https://cs.uwaterloo.ca/journals/JIS/VOL23/Merikoski/meri7.html), Conjectures 15 and 21 and Theorem 19 (53). The mathematical conclusions were already established by Brad Emmons and Xiao Xiao, [A generalization of arithmetic derivative to p-adic fields and number fields](https://doi.org/10.7546/nntdm.2024.30.2.357-382), Corollary 5.10 and Theorem 5.12, Remark 5.11; preprint [arXiv:2307.04912](https://arxiv.org/abs/2307.04912) (2023). Their result also covers infinite prime sets over Q. The supplied manuscript independently proves the finite-set restriction and gives an explicit counterexample to (53); its original novelty framing is superseded by this attribution. Original files are preserved unmodified.

## Scope

The pure Lean 4.36.0 project defines constructive rational numbers (QRat), prime valuations, finite-list arithmetic subderivatives and sequential p-adic continuity. The main theorem quantifies over nodup prime lists containing a prime q distinct from p and nonzero rational a. It proves discontinuity, including both conjectures and the explicit (p,S,a)=(2,{2,3},2) counterexample, and proves D_p is p-continuous everywhere. No claim is made for the infinite-set theorem or general number fields in Lean.

Gemini reported 12/12 build jobs, zero sorry, zero native_decide, standard core axioms only. Python verifier independently replayed successfully (220 + 198 triples, explicit counterexample and continuity checks). No separate local Lean compilation was performed. GitHub searches for SubderivativePadic, arithmetic subderivative, and Merikoski, including this repository, found no equivalent Lean proof; absence of indexed hits is not a global priority guarantee.

## Reproduce

Unzip `merikoski_subderivative_padic_lean4.zip` in a clean directory, then run:
```sh
lake build
lake env lean AxiomCheck.lean
python3 verify.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/hmt-subderivative-padic-lean.yml) checks compilation, axiom output and Python, then creates a release only after successful verification. [Original PDF](manuscript.pdf).

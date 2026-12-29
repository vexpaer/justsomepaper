# Four-copy rank-five heterogeneous preparation surfaces

Ximing Wang · South China University of Technology · 2026-12-29

For each pair (f, δ) in the table, all three nondistinguished fidelities F1,F2,F3 independently lie in [f−δ,f+δ]. Set P=(2f)^4. Schmidt number is at most five whenever 1/4≤F4≤P/(2∏_{i=1}³(2Fi)), and exactly five if additionally ∏_{i=1}⁴(2Fi)>4.

| f | δ | product surface P |
|---|---:|---:|
| .74735 | .0028 | 4.9913283225… |
| .74736 | .0015 | 4.9915954760… |
| .7473632 | .0005 | 4.9916809674… |

Equal-fidelity lower .7473632 improves .74736312; Bell bound 5^(1/4)/2 remains an upper bound, not a proved endpoint. The unequal region is a lower preparation surface, not an exact optimal threshold.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md). Run `python3 replay.py` for 79 exact full-column-rank Gram factors, independent Pauli/partial-trace moments, and 30 rational certificates covering all 81 tensor Bernstein coefficients. No new Lean or external acceptance.

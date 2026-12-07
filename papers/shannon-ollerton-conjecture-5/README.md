# Shannon–Ollerton Conjecture 5 (2021)

Provisional first explicit unconditional proof and first Lean 4 formalization of the Bernoulli recurrence for Ledin–Brousseau constants, for every integer k ≥ 2.

## Result and verification
The proof uses formal exponential generating functions: F(-x)(e^x G(x)+x)=G(x), then extracts coefficients. The submitted ZIP contains the original complete manuscript, Python checker, Lake configuration and Lean sources. The theorem `ShannonOllerton.shannon_ollerton_conjecture_5` states the full recurrence using explicitly defined Fibonacci, Stirling and Bernoulli numbers. The supplied report states Lean 4.36.0 built 12/12 jobs, no sorry or native_decide, axioms propext and Quot.sound only. Source statement inspected; Python checker independently passed. Repository CI status: [![Lean](https://img.shields.io/github/actions/workflow/status/vexpaer/justsomepaper/shannon-ollerton-conjecture-5-lean.yml?branch=main&label=Lean)](https://github.com/vexpaer/justsomepaper/actions/workflows/shannon-ollerton-conjecture-5-lean.yml).

## Priority (2026-12-07)
- Mathematics: 🟡 provisional first explicit complete proof. [Shannon–Ollerton (2021)](https://www.fq.math.ca/Papers/59-1/shannon04022020.pdf) posed Conjecture 5. [Dresden (2022), §5, pp. 15–16](https://math.colgate.edu/~integers/w105/w105.pdf) restated the exact recurrence and checked k ≤ 1000; he credits Kinlaw, Morris and Thiagarajan for the known EGF. [Hendel (2022), §4](https://www.fq.math.ca/Papers1/60-5/hendel.pdf) records that a direct proof of the Bernoulli conjectures eluded him. No earlier explicit proof found in targeted literature searches as of 2026-12-07.
- Lean: 🟡 provisional first full formalization. Exact theorem and Shannon–Ollerton/Ledin searches in public web and GitHub code indexes found no earlier formalization. No claim of worldwide priority certification.
- The known EGF is prior work; novelty is its application to the exact conjecture.

## Reproduce
Unzip `shannon_ollerton_conjecture5_lean4.zip` into a clean directory, then run `lake build` and `python3 verify.py`. The ZIP is the canonical original source bundle. [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/shannon-ollerton-conjecture-5-v1.0.0) is gated on CI.

# OEIS A277220 — Catalan–Fibonacci log-balancedness (Lean 4)

**Formalization:** Vexpaer, with substantial generative-AI assistance  
**Toolchain:** Lean 4.36.0  
**Upstream problem:** Kowitz–Zhao, *Journal of Integer Sequences* 29 (2026), Article 26.5.8, Conjecture 26  
**Sequence:** [OEIS A277220](https://oeis.org/A277220)

## Scope

For a_n = sum_{k=0}^n binom(n,k) C_{n-k} F_k, where C_n and F_n are the Catalan and Fibonacci numbers, the formalization proves for every n ≥ 2:

- a_n² ≤ a_{n−1} a_{n+1};
- a_{n−1} a_{n+1} ≤ ((n+1)/n) a_n²;
- a_n > 0 for n ≥ 1.

The top-level declaration is **FibCatalan.conjecture_26_log_balanced**, with type **IsLogBalanced FibCatalan.a 1**.

The project is self-contained and has no Mathlib dependency. The original ZIP contains six Lean modules (2,323 total lines including the root module) and pins Lean 4.36.0.

## Priority assessment — mathematics and Lean are separate

- **Mathematical proof: not first (❌).** Tencent-Hunyuan's public repository already contains a complete proof of the same inequalities in [HYM002/Solution.md](https://github.com/Tencent-Hunyuan/Hyra-results/blob/9d645385dc592bc1126739a579031fc542e59ab1/AI4Science/Results%20of%20benchmark%20HYM140/52%20open%20mathematical%20problems%20solved%20by%20Hy4/HYM002/Solution.md). The file was added in [commit 9d645385](https://github.com/Tencent-Hunyuan/Hyra-results/commit/9d645385dc592bc1126739a579031fc542e59ab1), dated 2026-12-01 09:40:09 UTC. It proves the same theorem using a generating function, differential equation, recurrence, and ratio enclosures. This project therefore makes no first-proof or new-conjecture-resolution claim.
- **Lean formalization: provisional first (✅/provisional).** Searches of public literature and GitHub for A277220, Kowitz–Zhao Conjecture 26, the exact theorem identifier, and the Catalan–Fibonacci log-balancedness statement found no equivalent Lean formalization. The prior HYM002 directory contains **Problem.md** and **Solution.md**, but no Lean source. This is a provisional priority assessment, not a claim that absence can be proved globally.

## Reproduce the verification

With elan and Python 3 installed:

    bash scripts/verify.sh

The script checks the archived ZIP and pinned toolchain, scans the Lean source for proof placeholders and custom axioms, builds the complete Lean project, audits the main theorem and supporting results with #print axioms, and runs the supplied exact-integer Python verifier.

The submitted artifact reports a successful Lean 4.36.0 build. The repository CI repeats the build and axiom audit on pushes and pull requests. Generated build.log, lean-axioms.txt, and toolchain details are retained as CI artifacts and attached to the release.

## Preserved source files

- **original/fib_catalan_log_balanced.zip** — original Lean project ZIP, preserved byte-for-byte. SHA-256: 3c99df5999836c3515f80ef7082dfca8968da274ef1fd2f35e6eb040d172d7dc.
- **paper/kowitz-zhao-catalan-fibonacci-log-balancedness.pdf** and **.tex** — submitted manuscript, retained as historical exposition; it is not presented as the first mathematical proof.
- **scripts/verify_fib_catalan_log_balanced.py** — supplied exact-integer verification script.

## References

- Kowitz–Zhao, [Journal of Integer Sequences 29 (2026), Article 26.5.8](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.html), Conjecture 26.
- Prior mathematical proof: [Tencent-Hunyuan/Hyra-results, HYM002](https://github.com/Tencent-Hunyuan/Hyra-results/tree/9d645385dc592bc1126739a579031fc542e59ab1/AI4Science/Results%20of%20benchmark%20HYM140/52%20open%20mathematical%20problems%20solved%20by%20Hy4/HYM002).

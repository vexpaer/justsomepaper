# Brietzke Catalan triangle: counterexample and corrected Conjecture 14; proof of Conjecture 15

See [PRIORITY.md](PRIORITY.md) for scope and priority. Original source package: [brietzke_catalan_conjectures_lean4.zip](brietzke_catalan_conjectures_lean4.zip) (includes manuscript PDF, TeX, Python and four Lean files). SHA-256: `43fffbc2f1e46a3b200061b324a615b313ac17bcc074fbcb60fb540cfa8cec53`.

- C14: ordinary truncated triangle is false at n=2. Full signed sum has a(0)=1; symmetric finite correction has a(0)=0, the five Fibonacci identities, and the stated generating function.
- C15: unconditional proof of the original statement.
- Lean: Gemini reports 10/10 build, 76 theorems, 0 sorry/native_decide. Independent Python verification passed all five suites. CI status is tracked by the workflow; release is gated on CI.

Reproduce: unzip the archive, enter `brietzke_catalan_conjectures`, run `lake build` and `python3 verify.py`.

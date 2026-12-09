# Exact Werner–Holevo norm for three unequal factors

Ximing Wang (with AI assistance) · 9 December 2026 · exact computer-assisted proof. This supplement is not Lean-formalized.

For any sorted local dimensions (a \ge b \ge c \ge 2), the separable support of the product of the three antisymmetric projectors is ((b-1)/(4b)). The maximum output operator norm of the three antisymmetric Werner–Holevo channels is **2/[b(a−1)(c−1)]**. The formula holds without any bound on the disparity between the dimensions. An exact two-chart formula for the PPT relaxation shows that it is strictly larger unless (a=b=c=2).

- [Proof PDF](mixed-three.pdf) · [LaTeX source](mixed-three.tex)
- [Priority audit](PRIORITY.md)
- Main project's [equal-dimension and higher-power results](../README.md)

Replay the complete rational certificate, without numerical optimizers:

```sh
python3 audit_tables.py
python3 verify_mixed_three.py
python3 -m pip install 'sympy==1.13.3'
python3 verify_mixed_ppt.py
```

The separable verifier uses Python's standard library only and checks a polynomial identity for all dimension parameters using exact interpolation. The two chart and five exceptional PPT cases are checked with SymPy. Do not disable assertions. These results do not prove higher mixed tensor powers, an unrestricted all-copy formula, or NPT distillability.

# Shiu–Lau Problem 5.2

**Author:** Ximing Wang.

Resolution and strict strengthening of the edge k-product cordial labeling problem for complete bipartite graphs. See [priority review](PRIORITY.md) and [manuscript](paper/paper.pdf).

- If a labeling exists, then k < r₁+r₂ or k > r₁r₂ (r₁=m mod k, r₂=n mod k).
- No labeling exists when both part sizes are at least k≥2.
- Explicit sharpness witnesses and an infinite star family are supplied.

Mathematical and Lean priority: provisional. Gemini reports a successful Lean 4.36.0 build (10/10 jobs, 0 sorry, 29 theorems); repository CI is the independent build check. The source archive contains the original Lean project, with no Mathlib dependency.

```sh
unzip shiu_lau_cordial_lean4.zip -d lean
cp Audit.lean lean/
cd lean
lake build
lake env lean Audit.lean
```

Run `python3 verify_shiu_lau_cordial.py` from this directory for the numerical checks.

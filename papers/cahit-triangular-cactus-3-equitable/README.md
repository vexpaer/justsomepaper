# Cahit (1990): 3-equitable triangular cactus conjecture

**Result:** a finite triangular cactus with n triangular blocks is 3-equitable if and only if n is even.

**Priority:** mathematical proof 🟡 provisional first; Lean formalization 🟡 provisional first.

## Main argument

- For odd n, every triangle contributes an even number of edges labeled 1. Since the 3n edge labels must be balanced, each label must occur exactly n times, contradicting oddness of e1.
- For even n, root the block-cutpoint tree and use branch attachment and root merge. A finite mod-6 residual invariant with 204 states closes under every transition and contains the three target residuals for n mod 6 equal to 0, 2, or 4.

## Artifacts

- Manuscript source: [paper.tex](paper.tex)
- Lean 4.36.0 source archive: [lean-source.zip](lean-source.zip)
- Python verifier: [verify_cahit_triangular_cactus.py](verify_cahit_triangular_cactus.py)
- Finite-state invariant: [core_invariant.json](core_invariant.json)
- Python verification certificate: [cahit_cert.json](cahit_cert.json)
- Published PDF: [paper.pdf](https://github.com/vexpaer/justsomepaper/releases/download/cahit-triangular-cactus-3-equitable-v1.0.0/paper.pdf)
- Lean / Python / manuscript CI: [workflow](../../.github/workflows/cahit-triangular-cactus-3-equitable.yml)

## Reproduce

    unzip -q lean-source.zip -d lean
    cd lean/CahitTriangularCactusLean
    lake clean
    lake build
    cd ../..
    python3 verify_cahit_triangular_cactus.py

The supplied Gemini report states Lean 4.36.0, Init-only, 18/18 build jobs, 0 errors, 0 warnings, 0 sorry, and 0 native_decide. The repository CI replays the build and audits the main theorem's axioms.

## Formalization scope

Lean formalizes the complete residual calculus and induction on the canonical recursive RootedCactus type. The manuscript proves the block-cutpoint-tree decomposition that represents every finite triangular cactus by this type. The graph-to-datatype correspondence is not itself a theorem over arbitrary finite graphs in Lean; the Lean priority is therefore recorded as provisional.

## Prior work

- I. Cahit, *On cordial and 3-equitable labelings of graphs*, Utilitas Mathematica 37 (1990), 189–198.
- J. A. Gallian, *A Dynamic Survey of Graph Labeling*, 29th ed. (2026), §3.9; the general triangular-cactus conjecture remains listed as open.
- D. E. Speyer and Z. Szaniszló, [*Every tree is 3-equitable*](https://doi.org/10.1016/S0012-365X(00)00033-9), Discrete Mathematics 220 (2000), 283–289. This is a theorem about trees, not triangular cacti.

See [PRIORITY.md](PRIORITY.md) for the separate proof and Lean priority assessments.

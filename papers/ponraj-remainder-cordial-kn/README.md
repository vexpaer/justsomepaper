# Complete Resolution of the Ponraj–Annathurai–Kala Conjecture on Remainder Cordiality of Complete Graphs

**Ximing Wang**, with AI assistance — December 10, 2026.

For every positive integer n, the complete graph K_n is remainder cordial iff n ≤ 3. The proof uses bijection invariance and exact row-sum formulas. Mathematical and Lean priority are separately **provisional**; see [PRIORITY.md](PRIORITY.md).

- [Manuscript source](paper/paper.tex); [original supplied PDF](https://drive.google.com/file/d/1YvIjgZDLHUjY7MddsegGYx4ATh7MdP1L/view).
- [Lean sources](lean/): original five modules, reported by Gemini to build in Lean 4.36.0 with zero sorry and warnings. Main theorem: `RemainderCordial.kn_remainder_cordial_iff`. The root module prints axioms for four central theorems.
- [Python verifier](verify_remainder_cordial_kn.py): independently executed successfully.
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/ponraj-remainder-cordial-kn-lean.yml) and [releases](https://github.com/vexpaer/justsomepaper/releases). CI rebuilds Lean and produces the manuscript PDF and source archive for v1.0.0.

Run `cd lean && lake build && lake env lean RemainderCordial.lean`.

## Independent Round 108 research package

The separately submitted [Round 108 proof and Lean archive](round108/) proves the same conjecture with a different Lean theorem `RemainderCordial.ponraj_annathurai_kala_conjecture`. The original PDF, exact source ZIP, verification script and separate Lean CI are retained there; both packages count as one conjecture resolution and priority is provisional.

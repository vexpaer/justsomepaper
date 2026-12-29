# Two strategy obstructions for Woodall dijoin packing

Ximing Wang (SCUT), AI assistance Gemini2 G2-03 R11/G2-05 R454 and dot. [PDF](paper.pdf), [TeX](paper.tex), [certificate](macro.json), [checker](verify.py).

- An explicit minimum-cut-valid coloring needs three free-arc changes to lower its deficit; also realized in a simple 30-vertex digraph.
- Two weighted bipartite witnesses with failed core and ceiling restrictions still pack optimally (5 and 8 dijoins).
- Exact enumeration of 256 free assignments and 1,106 macro color-cut checks. No general Woodall resolution or Lean; parent E/89 unchanged. The simple cluster lift does not carry additional internal structure assumptions.

Run `python verify.py`.

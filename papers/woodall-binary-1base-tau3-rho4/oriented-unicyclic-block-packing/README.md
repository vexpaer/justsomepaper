# Oriented unicyclic block packing (R366, corrected)

Ximing Wang (South China University of Technology), December 24, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [priority and limits](PRIORITY.md)

R366 corrected: all nonnegative integer weights on complete independent-block substitutions of oriented unicyclic skeletons with incoming trees at cycle sources and outgoing trees at cycle sinks admit weighted dijoin packing at the minimum dicut weight. Capped long-hop network and two-sided dual telescope validated; recursive closure requires a genuine sink/source twin-boundary separation order, including non-tight complete bipartite bridges. H1-only dummy augmentation is false (exact five-vertex example), corrected. Original 502 packings, 1,340 dijoins, 166 dual-level checks; independent 25,000 trial generator checked 12,841 full packings, with exhaustive cuts for small graphs. General Woodall remains open; not a solution of the false general weighted conjecture. Lean pending.

Run `python verify.py` for the frozen Gemini1 checks and `python audit.py` for the independent topology/weights replay plus exact H1-only counterexample. The latter may take several minutes. The manuscript replaces the initial base-case reversal, omitted flow conservation and overbroad gluing argument. Neither test suite constitutes a Lean proof. O.W.L. provisional E/86 for the parent project.

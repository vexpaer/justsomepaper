# Semiregular K4ext minor and unconditional zero-slack voltage lifts

**Ximing Wang · SCUT · December 30, 2026**

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact graph data](regularized-h24.json) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

Gemini2 joint R13/R13/R456, independently corrected and strengthened. Original H14 has degree-six sources and an inactive ground vertex, so it is **not** an ACZ (3,4) active-source realization. A three-clone regularization repairs both defects, with exact discrepancy rounding. New H24 has 24 active sources (each degree4),32 sinks (each degree3),96 arcs, three actual disjoint dijoins and a rank-four seven-element contraction-deletion minor with 31 bases and exactly the four nonbases 0145,0246,0123,0356. Independently tested all 16,777,214 actual proper source sets. The global blocker-deficiency bound w1+w2≥6(k−3)+2w4 holds when all triple overlaps contain no sink. 

Any finite-group zero-slack injective matching blow-up transfers **every** macro dijoin to an actual micro dijoin, without the earlier repeated-bundle hitting condition: a maximum bundle already supplies every group voltage, and any return path from its head to tail gives full access to the fiber. The specified U2 locked coloring can be rescued by either exact two-arc Kempe exchange, independently enumerated. General Woodall remains open, E/89 provisional unchanged, no Lean.

Reproduce: `python3 regularized.py; g++ -O3 verify_h24.cpp -o /tmp/verify_h24 && /tmp/verify_h24; python3 voltage.py`. The incoming three scripts are retained byte-identical and their logs separate from independent tests.

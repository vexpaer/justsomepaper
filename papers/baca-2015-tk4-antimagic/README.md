# Bača et al. (2015), Conjecture 21: antimagic labelings of $tK_4$

**Author:** Ximing Wang. AI assistance is disclosed in the manuscript. **O.W.L.: provisional P/60.**

A uniform affine-interval construction proves existence for every integer $t\ge2$, with initial vertex sum $7t+2$. The equivalent E-super vertex-magic total labeling has magic constant $17t+2$ and resolves Tao-Ming Wang's 2025 Conjecture 2. The impossibility at $t=1$ and the instances $2\le t\le9$ are already known; the new range is all $t\ge10$.

- [Paper PDF](paper.pdf) and [LaTeX source](paper.tex)
- [Mathematical and Lean priority assessment](PRIORITY.md)
- [Lean CI and release gate](https://github.com/vexpaer/justsomepaper/actions/workflows/baca-2015-tk4-antimagic-lean.yml); [release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/baca-2015-tk4-antimagic-v1.0.0) appears only after successful CI.
- Replay: `lake build` (Lean 4.36.0, Init only) and `python3 verify_tk4_vae.py`. Gemini reports 14/14 build jobs; GitHub CI independently replays the source and audits core axioms. The mathematical review checked the unrestricted construction separately from the finite replay.

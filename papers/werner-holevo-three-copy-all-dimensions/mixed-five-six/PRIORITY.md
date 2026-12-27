# Priority and scope (2026-12-09)

The contribution is the exact five-factor norm for dimension
profile $(a,b,b,b,d)$, and the exact six-factor norm for
$(a,b,b,b,d,e)$, throughout their indicated finite dimension ranges,
including the full optimizer structure. The unrestricted profile
with additional independent middle dimensions is not claimed.

- [Werner and Holevo (2002)](https://arxiv.org/abs/quant-ph/0203003)
  give the antisymmetric channel and its two-copy Bell witness.
  The pairing lower bound is a product of that construction.
- [Montanaro (2013)](https://arxiv.org/abs/1112.5271) reviews the
  canonical example and studies weak multiplicativity for random
  channels; it does not give the sharp heterogeneous profiles here.
- [Chitambar, George, Doolittle and Junge (2023), §VII C](https://arxiv.org/abs/2109.11144)
  provide a PPT relaxation via twirling and a linear program.
  The separable upper bound in this supplement does not follow from
  applying that PPT relaxation.
- The project's [homogeneous fifth and sixth formulae](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.18.0)
  are prior, as is the [equal-qutrit all-copy result](https://github.com/vexpaer/justsomepaper/tree/main/papers/qutrit-werner-holevo-all-tensor-powers).
- The [mixed triple, quadruple and rigidity notes](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.21.0)
  establish the local probes, the odd-to-even transfer, and a
  one-site equality method. This supplement reuses all three
  and adds a new polynomial proof for the five-factor envelope.
  The conditional spectral argument is needed to recover the
  second Bell pair in a mixed five-factor optimizer.

Searches combined *Werner–Holevo*, *five/six factors or copies*,
*unequal local dimensions*, *separable support*, *antisymmetric
projector*, and *maximum output operator norm*. The sources examined
did not give the same dimension profiles and equality statements.
Mathematical priority is provisional. No new Lean or external
validation is claimed. This is an extension of the existing O.W.L.
project, not a separate rating.

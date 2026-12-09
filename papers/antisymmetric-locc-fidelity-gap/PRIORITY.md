# Priority and scope check

Checked 2026-12-09 using primary papers, the OQP problem page, and the
public repository index. Mathematical priority is provisional;
this check is not a claim to have exhaustively searched every source.
No Lean claims.

- [Chitambar and Duan (2009), Theorem 2](https://arxiv.org/abs/0811.3739)
  contains the original exact finite-protocol no-go, and their separable
  achievability for the original rank-two symmetric star source and a
  target of concurrence 1/2. Neither assertion is claimed as new.
  Their proof follows a first finite-round dimension drop; the bound in
  this manuscript instead excludes even arbitrarily accurate
  approximation of that same output. The source is locally unitarily
  equivalent to the d=3 centered antisymmetric star.
- [Biswas, Bhunia, Chattopadhyay and Sarkar (2023)](https://arxiv.org/abs/2212.10664)
  continued the single-copy exact task, including explicit higher
  dimensional constructions. The distinction here is a uniform
  fidelity upper bound, not exact finite-round nonattainment.
- [Chitambar, Leung, Mančinska, Ozols and Winter (2014)](https://arxiv.org/abs/1210.4583)
  provide the LOCC topology framework. [Kleinmann, Kampermann and Bruß
  (2011)](https://arxiv.org/abs/1105.5132), [Chitambar and Hsieh (2014)](https://arxiv.org/abs/1311.1536),
  and [Cohen (2022)](https://arxiv.org/abs/1912.02330) treat
  asymptotic discrimination or approximation of a specified
  measurement. [Cohen (2017)](https://arxiv.org/abs/1606.00029)
  treats impossibility of implementing a specified channel. These are
  distinct from a lower bound holding for every possible channel that
  approximates a single specified output from a mixed input.
- [Liu, George and Chitambar (2023)](https://doi.org/10.22331/q-2023-09-07-1104)
  study a tripartite random-party entanglement distillation task;
  no novelty is claimed for the existence of operation-class gaps
  in such other tasks. [Song, Zong and Yang](https://arxiv.org/abs/2610.05234)
  classify two-qutrit reversible exact LOCC transformations,
  not the one-direction approximate question here.
- [Rains (2001), Corollary 5.6](https://arxiv.org/abs/quant-ph/0008047)
  evaluates unconditional PPT fidelity for antisymmetric inputs;
  that is not the exact heralded separable or one-way transformation.
  [OQP E17](https://openquantumproblems.com/p/E17) concerns the
  many-copy regularized LOCC rate and remains open here.
  The existing repository project on convergence of the rate scaled
  by the dimension is not reproduced by this manuscript.

Searches combining the original paper's title and DOI with *LOCC
closure*, *quantitative fidelity gap*, *mixed-to-pure distillation*,
and *Werner antisymmetric exact success* did not identify a prior
proof of the round-uniform bound for the original source, the star
criterion, or the exact separable curve for the full antisymmetric
family. The matched-plane construction at a Bell target is not
claimed new; the claim is optimality and the target-dependent
separation of operation classes. The general two-way curve,
the many-copy LOCC rate, and membership in any external problem
registry are not settled here.

Version 1.1.0 additionally verifies and credits
[Ishizaka and Plenio (2005)](https://arxiv.org/abs/quant-ph/0412193),
especially Eqs. (10) and (35). Their exact single-copy CPP curve,
pure-state rank amplification, and the LOCC impossibility above
Schmidt rank two from one antisymmetric input are prior. The new
CPP claims are the necessary and sufficient negativity-saturation
threshold for any tensor product (including unequal dimensions),
the entire exact/conditional two-copy tradeoff, and uniform
relative asymptotic achievability beyond the threshold. Rains's
deterministic SDP and threshold are prior. [Kondra et al.](https://arxiv.org/abs/2607.27195)
treat strong-converse irreversibility; an unconditional exponent
does not by itself identify the finite-block heralded saturation
threshold. Searches did not locate the same multi-copy formulas.

Version 1.2.0 further evaluates the optimal expected pure entanglement
over arbitrarily many outcomes and arbitrary pure outputs for these
tensor-product inputs. The adjacent-uniform structure of the Shannon
and Rényi entropy range is earlier work of
[Harremoës (2009)](https://www.kybernetika.cz/content/2009/6/901).
The manuscript derives the required supporting-line bound in the
unlogged Rényi variable and gives an exact two-rank CPP instrument
attaining it, even in the presence of Bell factors. The deterministic
Rains fidelity and the single fixed-target Ishizaka–Plenio probability
do not imply attainability of this mean under one common instrument.

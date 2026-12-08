# The exact density threshold for short smooth sums

**Ximing Wang**, with AI assistance · 2026-12-08

For distinct summands of the form \(2^i3^j\), constrain the largest-to-smallest ratio to at most \(C\). The representable integers have density **zero exactly for \(C\le3\)** and have positive lower natural density for every \(C>3\). At \(C=3\) the count is \(X(\log X)^{-1/2+o(1)}\). The same theorem holds for arbitrary coprime bases \(q,p\), allowing each denomination \(q^i p^j\) up to \(q-1\) times: the threshold is \(p\).

The universal strict bound for distinct \(3\)-smooth summands drops from \(6\) to \(4\); the corresponding bound is less than \(2p\) for every odd \(p\), settling the linear-order question in [van Doorn–Everts](https://arxiv.org/abs/2511.04585). In the other direction, [Alexeev's proposed infinite family](https://www.erdosproblems.com/forum/thread/845) needs exactly \(59049/16384\) at every index. The exact unrestricted eventual uniform ratio is different from the density threshold and remains open.

**v1.4.0 source:** the [scale-profile supplement](phase-jumps.tex) proves natural density does not exist for all but a specified countable set of ratios between \(3\) and \(1+\sqrt{593}/9\), including \(C=18/5\). The scale profile has a pure-jump derivative, logarithmic density exists, and near \(4\) the missed proportion is at most exponentially small in \(1/(4-C)\). The [optimal-spread law supplement](atoms.tex) gives two exact ratios of positive lower density, rules out a singular-continuous component of the limiting law, and proves that the closed density-one threshold is attained and is an increasing limit of finite algebraic thresholds. Neither exact threshold is determined. The finite atom checks are in [verify_atoms.py](verify_atoms.py).

**v1.3.0:** the [extremal-family supplement](extremal.tex) proves there are arbitrarily large integers whose exact optimal spread is \(8192/2187=3.745770\ldots\). This raises the eventual universal lower bound, not the almost-everywhere lower bound, which stays \(1+\sqrt{593}/9\). The new exact finite exclusions are replayed in two carry orientations; the infinite proof is on paper.

**v1.2.0:** the [radix-population supplement](populations.tex) gives an exact multiplicative limiting profile for every closed ratio above the threshold, improves the near-threshold lower density to \(\gg(C-p)^2\), and removes the log-log loss on the critical lower bound. For distinct \(3\)-smooth summands, every ratio below \(1+\sqrt{593}/9=3.705732\ldots\) misses a positive proportion. This disproves the proposed optimum \(59049/16384\); the new lower endpoint and optimal universal upper bound remain open. The modulo-\(3^{14}\) and modulo-\(3^{31}\) certificates are checked in Lean for the 37 and 97 finite windows, respectively; the analytic density theorems remain paper proofs.

**v1.1.0:** the [quantitative supplement](nearcritical.tex) gives a lower-density bound of order at least \(\delta^4/(\log(2/\delta))^{3/2}\), with \(\delta\) proportional to \(C-p\) near the threshold. The proof needs no Diophantine approximation estimate for the bases.

- [Manuscript source](paper.tex) · [Priority and scope](PRIORITY.md) · [Provisional O.W.L. rating](RATING.md)
- Run `python3 verify_phase.py` for the digit, martingale-transition, subset-sum and gap-ancestry replays. Run `python3 snug_boris_certificate.py` for the finite seed of the infinite lower bound.
- Run `python3 verify_lift.py` for the finite seed and modular exclusions of the stronger family.
- Run `python3 verify_populations.py` and `lean Snug845PopulationSeed.lean` for the new finite certificate.
- Run `lean Snug845Seed.lean` under Lean 4.36.0 to check the finite seed and its soundness lemmas, smooth enumeration, and the row interpolation lemma. The density theorems and infinite descent are paper proofs, not end-to-end Lean.
- Build the manuscript by running `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice. `snug_optimize.py` gives a polynomial-bit-time exact optimizer for fixed bases using the carry method; the other Python scripts reproduce the construction or optional finite counts.

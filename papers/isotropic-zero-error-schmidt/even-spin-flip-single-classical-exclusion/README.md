# Even–odd spin-flip cross geometry and single-classical-site exclusion

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

For all qubit counts and feasible flat projector spin-flip lists we obtain the exact separate even- and odd-sector cross inner-product ranges. At equal ranks the upper endpoints are simultaneous, yielding an exact half-plane of linear support functions; on odd qubit counts the entire odd interval occurs at maximal even overlap.

At the four-copy rank-five Bell endpoint the target mean of 20A1−24A3−107A4 exceeds 548. Every rank-five projector classical on any one site, in any local basis, has witness below 546. This excludes ensembles supported entirely on that class, implies >1/87 weight on projectors with no classical site, and gives mean single-site pinching coherence >1/1016 (aligned axes >1/856). It is not an unrestricted endpoint solution.

Replay `python3 verify.py` (NumPy) for 404,654 exact rational/Gaussian-integer assertions and canonical alignment checks. No new Lean, release or external review; parent provisional O/91 unchanged.

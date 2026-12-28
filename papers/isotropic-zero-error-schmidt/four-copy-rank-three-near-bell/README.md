# Four-qubit rank-three near-Bell threshold

Ximing Wang · 2026-12-28 · Research supplement on main (not a new release).

For four equal qubit isotropic copies, the unrestricted Schmidt-number-three cutoff lies in **[0.65803603703, 3^(1/4)/2]**, width less than 9.7×10⁻⁷. The lower endpoint and two unequal tuples (0.659, 0.657, 0.657, 0.657) and (0.660, 0.657, 0.657, 0.657) have explicit exact rank-three preparations; the unequal examples violate the diagonal factor-width-three witness. The latter is not an unrestricted converse. A fractional matching on odd masks gives a constructive test, with a rationally certified open box around the equal endpoint.

- [Proof](paper.pdf) and [LaTeX source](paper.tex).
- Run `python3 verify.py` (Python 3 and SymPy); [replay log](verify.log).
- [Scope and priority](PRIORITY.md).

No exact four-copy cutoff, global first-proof guarantee, new Lean verification, release, or Zenodo record is claimed. The parent project remains provisionally O/91. This supplement alone is a scoped improvement, not a separate O-grade result.

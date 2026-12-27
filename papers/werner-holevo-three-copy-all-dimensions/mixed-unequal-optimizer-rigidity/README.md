# Optimizer rigidity for unequal five- and six-site profiles

Ximing Wang, with AI assistance · 2026-12-09

[Manuscript](unequal-optimizer-rigidity.pdf). For either fourth local
dimension 3 or 4, every optimal five-site product test consists of
shared rank-b and rank-d Bell factors and an orthogonal singleton.
For six sites, identical testers have a third Bell factor of rank f,
and when f >= 3 every optimal tester pair is identical up to phase.
For f = 2 there is an exact singlet-slice criterion.

The new rectangular Bell-amplitude lemma forces an intermediate rank-two
conditional marginal, excluding a possible unequal-dimensional branch.
It is used together with an exact strict-margin audit of the certificates
for the optimum values in v1.24.0 and v1.25.0.

## Independent audit

The release archive includes the two corresponding proof replay directories,
and their shared exact local data. With Python 3.12, NumPy 2.3.5 and
python-flint 0.9.0, run `python3 verify_rigidity.py` from this directory.
It can be split as `python3 verify_rigidity.py D SHARD`, where D is 3 or 4
and SHARD is 0 through 7. Every combination is required. The audit checks
strict Gram/equality perturbation margins, all sixteen low-site polynomial
annihilations, and rank on the fixed direct anchors. It does not prove
the rigidity theorem by finite numerical inspection. No new Lean claim.

[Priority and scope](PRIORITY.md).

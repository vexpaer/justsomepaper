# Unequal Werner–Holevo five/six profiles and arbitrary-factor PPT overlap

Ximing Wang, with AI assistance · 2026-12-09

- [Exact unequal five- and six-factor profiles](unequal-five-six.pdf):
  for an admissible descending dimension profile, the five-factor
  product-vector overlap is `beta_b beta_d / 2`, and the six-factor
  overlap is `beta_b beta_d beta_f`, where `beta_j=(1-1/j)/2`.
  These finite formulas hold for `(b,d)=(4,3),(5,3),(9,3),(5,4),(6,4),(7,5)`,
  with the largest dimension unrestricted. There are fully unequal
  five- and six-factor examples. The matched limits as the three largest
  dimensions grow are exact when the fourth dimension is 3, 4, 5 or 6.
- [Uniform PPT overlap of heterogeneous Werner projectors](mixed-ppt-chambers.pdf):
  an all-factor, all-profile uniform relative estimate; a logistic
  joint scaling limit; three exact finite-dimensional chambers; and
  the sharp initial slope and breakpoint under a small negativity budget.
  The PPT value is not the separable value.

## Replay

Run from this directory with Python 3.12, NumPy 2.3.5, and python-flint 0.9.0:

```sh
python3 verify_ppt_chambers.py
PYTHONPATH=../mixed-three python3 verify_compact_5.py mixed5-compact-*.json.gz
```

The release archive includes the shared local matrix table under
`mixed-three/verify_mixed_three.py`. The numerical seed selection is not
part of either replay. The finite and limiting separable witnesses are
reconstructed over the rationals and checked against all 458 orbit
coordinates. A zero in a certificate filename means the increasing-dimension limit.
The PPT note is an analytic proof; its exact replay tests both sides on
many finite profiles.

No full finite five/six classification, unrestricted higher-copy
classification, or new Lean coverage is claimed.
[Priority and scope](PRIORITY.md).

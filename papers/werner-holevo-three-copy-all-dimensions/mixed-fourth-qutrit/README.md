# Exact mixed Werner–Holevo norms with a qutrit fourth site

Ximing Wang, with AI assistance · 2026-12-09

For all ordered dimensions `a >= b >= c >= 3 >= e >= f >= 2`, the
five-site product overlap on `(a,b,c,3,e)` is `(b-1)/(12b)`, and the
six-site one on `(a,b,c,3,e,f)` is `(b-1)(f-1)/(12bf)`.
The leading three dimensions need not be equal and have no upper bound.
The [paper](uniform-qutrit-fourth.pdf) also gives the channel norm
conversion and the exact gap versus PPT on the two-scale envelope.
Fourth dimension greater than three is not covered in general.

## Independent replay

Python 3.12, NumPy 2.3.5 and python-flint 0.9.0. Run from this directory:

```sh
PYTHONPATH=../mixed-three:../mixed-ppt-heterogeneous python3 verify_coverage.py
```

The named sibling folders are supplied by the release's source ZIP.
The verifier regenerates the polynomial probe tables from the local
congruences and the stored compression vectors. It checks the exact
selected/full-row relation, exact Gram margins, and every dimension
4 through 512, then certifies the interval y in [0,1/256], which covers
all b >= 513. The b=3 case is already in v1.22.0. The replay may be
split into shards numbered 0 through 7 by passing the shard number
as the only argument; every shard is required. An inverse candidate
never counts as a proof without its exact preconditioned bounds.
No new Lean coverage is claimed. [Priority and scope](PRIORITY.md).

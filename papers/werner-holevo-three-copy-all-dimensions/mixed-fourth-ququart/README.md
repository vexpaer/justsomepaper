# Exact mixed Werner–Holevo norms with a four-dimensional fourth site

Ximing Wang, with AI assistance · 2026-12-09

For every ordered profile `a >= b >= c >= 4 >= e >= f >= 2`,
the five-site product overlap on `(a,b,c,4,e)` is `3(b-1)/(32b)`, and the
six-site one on `(a,b,c,4,e,f)` is `3(b-1)(f-1)/(32bf)`.
The leading three dimensions are independent and unbounded. The
[paper](uniform-four-dimensional-fourth.pdf) also gives the exact
channel norm and the envelope's strict gap to the PPT relaxation.
The dimension-three fourth-site slice is separate, in v1.24.0.

## Independent replay

Python 3.12, NumPy 2.3.5, and python-flint 0.9.0. Run from this directory:

```sh
PYTHONPATH=../mixed-three:../mixed-ppt-heterogeneous python3 verify_coverage.py
```

The named siblings are included in the release source ZIP. The verifier
rebuilds the probe polynomials from exact local tables and polynomial
compression vectors. It checks every integer b from 5 through 512,
and independently certifies the rational interval covering b >= 513.
The boundary b=4 is already in v1.22.0. The proof optionally splits into
all eight shards 0 through 7; every shard is required. Preconditioner
choices are not assumed correct: the proof checks them exactly.

No general higher fourth-dimension result, optimizer classification,
or new Lean coverage is claimed. [Priority and scope](PRIORITY.md).

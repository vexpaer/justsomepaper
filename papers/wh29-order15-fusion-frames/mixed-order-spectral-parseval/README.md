# Multi-mode odd-order Weyl spectral witnesses (R417 + Dot)

Ximing Wang, South China University of Technology. January 1, 2027.

[Paper](paper.pdf) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Assessment](RATING.md).

R417 same-order squarefree weighted Parseval identity audited and proved directly using spectral projectors. Arbitrary local odd orders and every eigenphase handled by integer cyclic convolution. In the actual reduced-state eigenphase-support setting, a local prime order ≥5 gives M > sqrt(24/7)*sqrt(d+1), including mixed order-3 and trivial factors. Exact finite p11 exceptional seed from R416. No claim of general stabilizer reduction, odd-order cyclicity, SIC existence or Lean.

Replay `python3 verify_round417.py` (original byte-exact) and `python3 verify_spectral.py` (independent integer multiplicities, 364 local spectra, 190,097 phase entries and eight formula checks).

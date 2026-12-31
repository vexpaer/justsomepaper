# Independent audit — 2026-12-31

Pinned parent baseline afd0c2f2 and current main 4b986c58642d4073f8f8ab54969f4123865fdf39. Three original packages verified against supplied SHA-256: R411 4a21e3e9788436c6960dd8354d950b442607fae333f83a2d04769b4137bfb30b, R412 36938059770dc2b762f7c786a43ed4f640500179dedaef891459705bc930f7ae, R413 332b4c7aaba791438e16a1c410bb3851d5414b18d7b9c83596d80e6666c74cfc. All original standalone verifiers replayed (logs attached). Direct cyclotomic convolution checks both split eigenvalues and anisotropic covariance, norms, census and subset coverage: 21,644 exact assertions. The 21 R411 and 10 R412 rows are disjoint and match the exact residual list from the prior baseline. R413 70/70 strict witness tests passed. Seeds are proposed heuristically but certificates are deterministic, outward-rounded interval bounds.

Correction: the incoming R413 ancillary statement that the two line-shell span is invariant under the proposed projective-hyperbolic Möbius transformation is false as stated; for nonexceptional k the coefficient has an extra 2 ζ^(-μs)/p term. That statement and all sharp-optimality claims about 91 or other small bases are omitted and are not used in the verified projection proof or scripts. The validated direct split-shell convolution and projection give the necessary witness bounds without it. Coverage is a sufficient criterion only. No independent global priority certification or Lean.

Reproduce:
```sh
sha256sum -c SHA256SUMS
python verify_round411.py
python verify_round412.py
python verify_round413.py
python independent.py
```

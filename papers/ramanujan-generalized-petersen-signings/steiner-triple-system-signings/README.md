# Complete Ramanujan Steiner triple-system block graph signings

**Theorem.** Every unsigned Ramanujan Steiner triple-system block graph has a strict two-sided signing below its Ramanujan bound. This is the complete family, not one example per order. The eleven orders are 7, 9, 13, 15, 19, 21, 25, 27, 31, 33, 37. Eight are covered uniformly by the earlier local conference-matrix criterion; the unique systems at orders 7/9 and all 80 isomorphism classes at order 15 are independently verified exactly. Prior large-degree results cover every admissible order ≥43; an explicit non-Ramanujan Bose STS(39) graph also has signing norm <13, but the universal order-39 case remains open.

The new signed-incidence obstruction strengthens Round 14's trace argument: for point replication h≥4, every ±(WᵀW−3I) transfer has norm ≥h, hence cannot achieve the Ramanujan bound for h≥11. In particular this applies to five genuine Ramanujan orders 25, 27, 31, 33, 37. The exact 9×9 principal-matrix certificate considers all 46,656 admissible four-pair patterns, none with largest eigenvalue <3. It is an obstruction to the signed-incidence construction only, not to edge-level signing.

## Verification

Python 3 standard library only. Download the published small-system catalogue (not redistributed here):

```sh
curl -fLO https://pottonen.kapsi.fi/sts19/sts15.txt
python verify.py sts15.txt
```

Catalogue SHA-256: `dbd3d50d381b4d18ffdfc61e67af9f7c755d7d4baee3135fdcdb0e0e5a5c8122`. Exact pair coverage, signed support, integer Bareiss positive-definiteness, strict norm rational comparisons, 82 finite certificates, one Bose(39) witness, 46,656 Gram-pattern exclusions, eight local regimes and regression tests all PASS. No floating-point certificates. Author Ximing Wang (SCUT); unformalized. No general Bilu–Linial solution or external review claimed.

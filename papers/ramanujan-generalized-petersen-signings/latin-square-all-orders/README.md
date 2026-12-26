# Strict two-sided signings of every Latin-square graph

**Theorem.** For every Latin square of every order (r\ge2), its cell graph admits a signed adjacency matrix with operator norm strictly less than (2\sqrt{3r-4}). All square graphs of orders (2\le r\le16) are unsigned Ramanujan; the theorem covers these and also all larger, non-Ramanujan Latin-square graph orders. It is not the general Bilu–Linial theorem.

The new row–column Kronecker coordination bound is independent of the symbol assignment. It closes orders 5, 8, 11, 19 and 20 uniformly. The remaining small orders 2–4 use direct reduced-square enumeration, and all 147 order-seven main classes have exact strict norm certificates. An additional complete 564-isotopy-class replay passed. The previous local-clique estimate and explicit prime interval account for all other orders.

## Verification

Python 3 standard library only; no floating point. The primary published order-seven class catalogues are credited, not redistributed with this supplement. Obtain the exact public files:

```sh
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/latin_mc7.txt
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/latin_is7.txt
python verify.py latin_mc7.txt latin_is7.txt
```

The second catalogue is an optional redundant test. Expected SHA-256 hashes are pinned in the verifier. All tests passed: exact split certificates, ten local-norm orders, 868 large-order sieve rows, 153 finite main/reduced witnesses, 564 independent isotopy witnesses, and three exact elimination regression tests. The manuscript uses standard Bareiss/Sylvester positive-definiteness checks. Signed adjacency and unsigned graph support are checked exactly; the source of candidates is deterministic and is not evidence of positivity.

Author: Ximing Wang (South China University of Technology). Mathematics and exact computational certificates; not Lean-formalized. No new Release.

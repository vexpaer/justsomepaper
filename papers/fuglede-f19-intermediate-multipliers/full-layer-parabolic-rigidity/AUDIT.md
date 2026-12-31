# Audit, December 31, 2026

G1-02 private R3 fixed package manifest verified and all original scripts replayed. This supplement contains only independently reconstructed full-layer rigidity and the two-full-normal exclusion. Direct C++ enumeration of 137,541 normalized polynomial tuples and 27,132 six-subsets, each with 18 nonzero multipliers, agrees with the original independently replayed Python checks. In degree ten, y^10=±y on nonzero field elements, not ±1; the unique normal form has ten collinear points. Improved cancellation bound counts only residual edge-disjoint matchings, reducing k=6 zero count from 82 to 76. The same bound applies to k=8. The incoming pencil bounds and proposed global k6 exclusions still require separate proof/audit and are not adopted.

```sh
sha256sum -c SHA256SUMS
python verify_parabolic_rigidity_p19.py
python verify_k6_d10_f_le_1.py
g++ -O2 -std=c++17 independent.cpp -o /tmp/f19-independent
/tmp/f19-independent
```

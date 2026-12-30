# Exact verification

- `python -I -B verify_odd.py`: 3,489 complete supports; 18,240 endpoint/interior quadratic values; 4,368 cube supports, exact fractions for constants and three probability thresholds; PASS. The discrete face reduction is proved in the manuscript.
- `python -I -B verify_boxes.py`: 606,601 exact dyadic nodes, 302,292 spectral, 786 direct and 223 diagonal leaves. Integer comparisons and Fraction ordering; exact tangent completion included.
- `g++ -O3 -std=c++17 independent.cpp -o independent && ./independent`: independently implemented direct interval approach (no tangent completion), 3,801,087 nodes, 1,899,201 spectral, 414 diagonal, 927 direct, 2 empty leaves. All counts asserted or verified by full binary-tree relation; any unresolved interval fails. Signed 128-bit arithmetic with intermediates far below its maximum.

Both prove coverage of the same bounded ordered-bias domain; node totals are coverage counts, not independent numerical experiments. Paper's rank constraint and odd-diagonal optimization are analytic except the stated exact finite enumeration; no Lean. PDF 3 pages inspected, Ximing Wang SCUT. No external peer review.

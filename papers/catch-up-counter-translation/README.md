# Exact Counter-Translation Stability in Catch-Up

**Author:** Ximing Wang (South China University of Technology)

**Status:** Complete proof of a scoped theorem, with an exact integer verifier. **Not Lean-formalized.** The historical Catch-Up conjecture at initial interval `{1,...,N}` is still open in general.

For a finite nonempty offset set T and initial deficit d0, let j=floor((|T|-1)/2) and H(T) be the sum of the j largest offsets minus the sum of the j+1 smallest. When a is a positive integer with a≥d0+H(T), the translated-counter game tree on a+T and its optimal affine margin have an exact symbolic description. The slope is 0 for even cardinality and ±1 for odd. In particular, for length 2m the sufficient threshold is a≥m(m−1)+d0; lengths 8, 12 and 16 draw throughout a≥12, 30 and 56, respectively. The threshold is not claimed optimal.

Files: [paper.pdf](paper.pdf), [paper.tex](paper.tex), [verify.cpp](verify.cpp), [verification log](verify.log), [priority assessment](PRIORITY.md).

Reproduce: `g++ -O3 -std=c++17 verify.cpp -o verify && ./verify`. The verifier evaluates independent symbolic and concrete exact-integer recurrences; 4,800 threshold-or-larger cross-checks and 15,754,896 memoized recursive states passed.

This is a mathematical subcase/method result, not a full first solution. The four-counter case is credited to prior work. See PRIORITY.md for distinctions from prior score-shift invariance and geometric pair-family results.

A separate absolute-score minimax, [verify_independent.cpp](verify_independent.cpp), uses fixed first-player payoffs and explicit forced-sweep termination rather than the deficit/slope recurrence. Run `g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent`. It independently checks lengths 4 through 16 at both the threshold and threshold+1: [26 exact comparisons and 7,051,470 memoized states passed](verify_independent.log).

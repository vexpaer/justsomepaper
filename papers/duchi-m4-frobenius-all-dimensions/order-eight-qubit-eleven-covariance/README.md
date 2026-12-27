# Eleven-vector qubit covariance criterion

Ximing Wang · [PDF](paper.pdf) · [source](paper.tex) · [priority](PRIORITY.md)

Eleven-vector qubit eighth-order conditional theorem: F=tr(M²)≥2461/50 gives mean distinct eight-path bound 714651413/2268750<315. Five-degree directed triangle/reciprocity envelope verified with 324 exact maxima, 495 upper degree profiles, 337752680 canonical prefixes, 191118655242 partial paths, 1601565 independent DP checks, 824 Bernstein boxes and 3374344 exact dyadic boxes. Small-covariance n11 remains open; E/87, Lean pending.

Run `python3 upper5.py` to check the 324 explicit maximizing witnesses and construct the rigorous integer upper table. Then `python3 env11smaller.py`; compile `cert11smaller.cpp` with `c++ -O3 -std=c++17 -fopenmp` and run; finally `python3 global11.py`. `replay.sh` repeats the long exact maximum enumeration. `audit5.cpp` independently checks the enumeration's last-two-row optimization.

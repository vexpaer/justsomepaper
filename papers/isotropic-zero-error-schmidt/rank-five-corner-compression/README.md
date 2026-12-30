# Rank-four corner compression and rank-one residual constraints for isotropic rank-five support
Ximing Wang, South China University of Technology, December 30, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

For every actual four-qubit rank-five projector, compress to the joint ++ corner of the two largest local axes and a rank-one residual. Complementary pure-state purities give a new A4 lower bound. Combined with the prior shifted spectral bound, the rigorously certified signed profile upper bound improves from 32.0001 to 31.73. Necessary mass of simultaneous two-sided support-test failures >15.45%, >18.43%, >19.62% at F≥0.7476, 0.74765, 0.74767. The four-copy rank-five Bell endpoint remains open. Parent O/91 unchanged; no Lean, release or expert review.

Replay `python -B verify.py`, `g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all independent.cpp -o /tmp/corner-cert && /tmp/corner-cert`, and `python -B witness.py`.

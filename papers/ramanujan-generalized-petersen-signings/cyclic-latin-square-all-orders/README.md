# Cyclic Latin-square graph signings

All cyclic Latin-square graphs of order r >= 2 admit a signing of norm <= 2 sqrt(3r-4). The previous Krausz multiplicity-three maximum-degree theorem covers r>=21 and its local test covers ten smaller orders. R11 and independent exact integer checks fill eight remaining orders; K4 closes r=2. The same verification certifies three concrete cyclic STS block graphs. Only G_r for r<=16 are unsigned Ramanujan; the result is not all Latin squares or general Bilu–Linial. Signed author Ximing Wang (SCUT). Unformalized. Run OPENBLAS_NUM_THREADS=1 python verify.py (NumPy 2.3.5). Floating point only proposes matrices; exact residual diagonal dominance and actual integer overflow bound certify. No new release.


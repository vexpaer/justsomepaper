# Higher-rank support constraints at fixed quinary heights (R27)

Ximing Wang · South China University of Technology · 2026-12-29

Gemini2 G2-02 R27, independently audited by dot. Seven rank/valuation-scoped forced-prime results for the hypothetical lcm of an odd distinct covering: for v5=1, v3=3 forces 11 through rank 23 and 13 through rank 21; v3=4 forces 11 through rank 18 and 13 through rank 17; v3=5 forces 11 and 13 through rank 17. For v5=2, v3=5 forces 11 through rank 14. Other prime heights arbitrary. No general solution or global period lower-bound record.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md). A/74 retained, unformalized; no Lean badge.

Reproduce: `gzip -dk certificates_r27.json.gz`; `python3 replay_verify_r27.py certificates_r27.json`; `python3 independent_dp.py`; `python3 round27_certify_and_export.py` (recreates identical uncompressed JSON). SHA-256 of uncompressed certificate: 3a907f734f2e2044025a1f7e2630ed2ce72a3caec84ac7d2956f133545b05add. All 72 complete masks and 1,080 stages checked. AI-assisted research; exact arithmetic is not a Lean proof.

# MO439179 — Generalized Hausdorff dimension

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

[Priority review](PRIORITY.md) · [Original complete package](MO439179_Complete_Package.zip) (PDF, TeX, Python verifier and eight Lean files).

Provisional first exact identification of Taghavi's generalized dimension with local Hausdorff dimension. Prior local dimension results credited separately. Gemini reports clean pure Lean 4.36.0 build. Main theorem: `MO439179.mo439179_complete_resolution`.

```sh
unzip MO439179_Complete_Package.zip
python3 verify_mo439179.py
cd MO439179_Lean
lake build
```

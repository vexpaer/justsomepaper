# Exact finite LPS spin signing certificates (R24 audited scope)

Four classical LPS base graphs admit explicit strict symmetric signings with integer-certified squared operator-norm bounds: (13,17) <51 (bound 52), (17,13) <63 (68), (29,13) <114 (116), (53,17) <199 (212). Two alternative positive-real-part representative signings, for (13,17) and (13,29), violate the bound by exact Rayleigh witnesses. The (53,17) case extends the reported Gemini R24 finite trials.

Run `python3 verify.py` from this directory; no dependencies or floating-point computations. The polynomial certificates act on one basis vector of the odd central subspace; commutation with left translation proves that they annihilate the entire operator. The verifier checks all matrix identities, graph adjacency, positivity of translated polynomial coefficients and exact Rayleigh witnesses. See paper.tex.

The LPS graph construction is classical. The proposed infinite-family automorphic identification is not established in this supplement, and general Bilu–Linial remains open. No claim of priority for classical unsigned graphs or arithmetic 2-lifts. The new exact finite certificates are independently reproducible. Unformalized; Lean pending.

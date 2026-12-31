# Audit

Original Gemini archive SHA-256: 8afaaced764c2e946beb13963923e7936eb4b3b29c7f43ea9093af7f6f7cf84a. All 15 manifested source files checked. Independent exact centered-septic enumeration covers 47,045,881 cases, including all lifts of zero coefficients. The independent global arithmetic checks cover 1,325 exact inequalities. The length-nine C++ tests were replayed with the supplied degree profile data.

The original candidate overclaimed simultaneous centering of length-ten profiles and omitted some zero lifts. We do not use the claimed length-ten exclusion nor the claimed complete census of 24 profiles. Instead, high ordinary normals of weights 20 and 21 are treated together, with a 477 square-sum cap. This suffices for all the global exclusions stated in the revised paper. The independent code and logs are retained. The supplied C++ source may print stronger diagnostic claims; only its length-nine results as specified in the paper are used.

Reproduce with Python 3 for independent_global.py and C++17 with -O3 for the C++ files; run from this directory where the profile data file is available. See the paper for the exact scope. This is a mathematical and computational audit, not a Lean proof.

# Full canonical equiangular SOS gaps

**Ximing Wang**, South China University of Technology. Provisional parent rating E/89; not Lean-formalized.

- [Dimension 7: two-sided sandwich (R430 revision 2)](dimension-7/paper.pdf): 1.347560 ≤ SDP optimum ≤ 1.347570 < 1.347700 < exact Hermitian infimum ≤ density infimum ≤ 1.349200. The last bound is an exact strictly positive density witness. [Verifier](dimension-7/verify_round430_rev2.py), [payload](dimension-7/r430_canonical_payload.json), [log](dimension-7/verification.log).
- [Dimension 13: strict canonical threshold (R431)](dimension-13/paper.pdf): exact all-Hermitian lower bound L > 1.732100 > sqrt(3), using group averaging of the dual certificate only. [Verifier](dimension-13/verify_round431.py), [payload](dimension-13/r431_canonical_payload.json), [log](dimension-13/verification.log).
- [Independent proof audit and prior-art review](AUDIT.md).

Run each verifier in its own directory with Python 3; all arithmetic in verification is integer intervals or exact rationals, no external numeric packages. The companion exact_covariance.py checks direct finite-field identities. The constructive search script in dimension 13 is not part of the verification dependency. General SIC existence, cyclicity, bosonic/pure moment hierarchy, and other dimensions not asserted.

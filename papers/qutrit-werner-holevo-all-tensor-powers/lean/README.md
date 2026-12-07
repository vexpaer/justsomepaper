# Qutrit Werner–Holevo: Lean development

Status: partial formalization, initial CI not yet confirmed. No end-to-end claim.

The initial module targets the scalar end of the sharp cubic moment proof, the separable variance threshold and scalar gain gate, and the abstract superadditive-to-finite-power argument. The polynomial endpoint uses rational Bernstein certificates instead of differentiation.

Missing: actual determinant tensor norms and parity identity, SU(3) calibration and Haar adjoint moments (including invariant tensors and Casimir bound), common-state marginal construction and symmetric extendibility/de Finetti, logarithmic/Cesàro bridge, and the Choi/channel and entanglement identities. The scalar hypotheses must eventually be discharged by those theorems.

Run lake build and lake env lean Audit.lean. The CI checks the axiom closure of the listed theorems. A green scalar CI is not full-paper verification.

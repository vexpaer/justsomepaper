import VLBMConjecture.FieldOps
import VLBMConjecture.PolyNorm
import VLBMConjecture.StrangSplitting
import VLBMConjecture.D1Q2Counterexample
import VLBMConjecture.D1Q3Counterexample
import VLBMConjecture.TwoDimRigidity
-- Axiom audit for the component declarations formalized in this project; this is not an end-to-end audit of every manuscript theorem:
#print axioms VLBMConjecture.gamma1_from_strang
#print axioms VLBMConjecture.gamma1_nonneg
#print axioms VLBMConjecture.gamma2_ge_one
#print axioms VLBMConjecture.block_diag_symmetrizes_strang_scaled
#print axioms VLBMConjecture.lagrange_orthogonality_sum
#print axioms VLBMConjecture.d1q2_disc_pos
#print axioms VLBMConjecture.d1q2_omega_two_decoupled
#print axioms VLBMConjecture.d1q2_explicit_integer_counterexample
#print axioms VLBMConjecture.d1q3_disc_poly_pos
#print axioms VLBMConjecture.d1q3_cubic_disc_pos
#print axioms VLBMConjecture.d1q3_explicit_spd_counterexample
#print axioms VLBMConjecture.p_d2q3_simultaneous_symmetrizer
#print axioms VLBMConjecture.p_d2q3_spd_on_triangle
#print axioms VLBMConjecture.p_d2q4_simultaneous_symmetrizer
#print axioms VLBMConjecture.p_d2q4_spd_iff
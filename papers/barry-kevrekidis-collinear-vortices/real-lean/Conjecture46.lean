import ParityTransfer

namespace BarryKevrekidis.Spectral
open BigOperators Matrix Polynomial
noncomputable section
set_option maxHeartbeats 8000000

def reflectionEvenPart {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (v i+v i.rev)/2

def reflectionOddPart {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (v i-v i.rev)/2

theorem reflectionEvenPart_parity {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    reflectionEvenPart v i.rev=reflectionEvenPart v i := by
  unfold reflectionEvenPart
  rw [Fin.rev_rev]
  ring

theorem reflectionOddPart_parity {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    reflectionOddPart v i.rev= -reflectionOddPart v i := by
  unfold reflectionOddPart
  rw [Fin.rev_rev]
  ring

theorem reflection_parts_sum {N : ℕ} (v : Fin N → ℝ) :
    reflectionEvenPart v+reflectionOddPart v=v := by
  funext i
  change (v i+v i.rev)/2+(v i-v i.rev)/2=v i
  ring

theorem reflection_dot_orthogonal {N : ℕ} (e o : Fin N → ℝ)
    (he : ∀ i, e i.rev=e i) (ho : ∀ i, o i.rev= -o i) :
    e ⬝ᵥ o=0 := by
  unfold dotProduct
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin N => e i*o i)
  change (∑ i : Fin N, e i.rev * o i.rev) = (∑ i : Fin N, e i * o i) at h
  simp_rw [he,ho,mul_neg,Finset.sum_neg_distrib] at h
  linarith only [h]

/-- The true Hessian preserves reflection parity, rather than merely
assuming a block diagonal matrix. -/
theorem physicalHessian_action_reflect {N : ℕ} (x v : Fin N → ℝ)
    (hs : RealModel.ReflectionSymmetric x) (s : ℝ)
    (hv : ∀ i, v i.rev=s*v i) (i : Fin N) :
    (physicalHessian x *ᵥ v) i.rev=s*(physicalHessian x *ᵥ v) i := by
  rw [physicalHessian_action]
  change (∑ j : Fin N, signedInteraction x i.rev j * (v j - v i.rev)) =
    s * (∑ j : Fin N, signedInteraction x i j * (v j - v i))
  calc
    _ = (∑ j : Fin N, signedInteraction x i.rev j.rev * (v j.rev - v i.rev)) :=
      (Equiv.sum_comp Fin.revPerm (fun j : Fin N =>
        signedInteraction x i.rev j*(v j-v i.rev))).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [signedInteraction_reflect x hs,hv j,hv i]
      ring

/-- Combine both strict parity gaps on the actual matrix. The only
removed directions are the translation and the scale mode. -/
theorem full_hessian_gap_of_reflection {N : ℕ} (x : Fin N → ℝ)
    (hs : RealModel.ReflectionSymmetric x)
    (hE : ∀ e : Fin N → ℝ, (∀ i, e i.rev=e i) → e≠0 → (∑ i,e i)=0 →
      e ⬝ᵥ e<e ⬝ᵥ (physicalHessian x *ᵥ e))
    (hO : ∀ o : Fin N → ℝ, (∀ i, o i.rev= -o i) → o≠0 → x ⬝ᵥ o=0 →
      o ⬝ᵥ o<o ⬝ᵥ (physicalHessian x *ᵥ o))
    (v : Fin N → ℝ) (hv : v≠0) (hz : ∑ i,v i=0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  let H := physicalHessian x
  let e := reflectionEvenPart v
  let o := reflectionOddPart v
  have he (i : Fin N) : e i.rev=e i := reflectionEvenPart_parity v i
  have ho (i : Fin N) : o i.rev= -o i := reflectionOddPart_parity v i
  have hsum : e+o=v := reflection_parts_sum v
  have hxodd (i : Fin N) : x i.rev= -x i := by simpa using hs i.rev
  have hEO : e ⬝ᵥ o=0 := reflection_dot_orthogonal e o he ho
  have hOE : o ⬝ᵥ e=0 := by rw [dotProduct_comm,hEO]
  have hxE : x ⬝ᵥ e=0 := by
    rw [dotProduct_comm]
    exact reflection_dot_orthogonal e x he hxodd
  have hOsum : ∑ i, o i=0 := by
    have h := reflection_dot_orthogonal (fun _ : Fin N => (1:ℝ)) o (fun _ => rfl) ho
    simpa [dotProduct] using h
  have hEsum : ∑ i, e i=0 := by
    have h := congrArg (fun a : Fin N → ℝ => ∑ i, a i) hsum
    change (∑ i : Fin N, (e i + o i)) = (∑ i : Fin N, v i) at h
    rw [Finset.sum_add_distrib,hOsum,hz,add_zero] at h
    exact h
  have hxO : x ⬝ᵥ o=0 := by
    have h := congrArg (fun a : Fin N → ℝ => x ⬝ᵥ a) hsum
    rw [dotProduct_add,hxE,zero_add,horth] at h
    exact h
  have hHe (i : Fin N) : (H *ᵥ e) i.rev=(H *ᵥ e) i := by
    simpa using physicalHessian_action_reflect x e hs 1 (by intro j; simp [he j]) i
  have hHo (i : Fin N) : (H *ᵥ o) i.rev= -(H *ᵥ o) i := by
    simpa using physicalHessian_action_reflect x o hs (-1)
      (by intro j; simp [ho j]) i
  have hcross1 : e ⬝ᵥ (H *ᵥ o)=0 := reflection_dot_orthogonal e (H *ᵥ o) he hHo
  have hcross2 : o ⬝ᵥ (H *ᵥ e)=0 := by
    rw [dotProduct_comm]
    exact reflection_dot_orthogonal (H *ᵥ e) o hHe ho
  have hnorm : v ⬝ᵥ v=e ⬝ᵥ e+o ⬝ᵥ o := by
    rw [← hsum,add_dotProduct,dotProduct_add,dotProduct_add,hEO,hOE]
    ring
  have hquad : v ⬝ᵥ (H *ᵥ v)=e ⬝ᵥ (H *ᵥ e)+o ⬝ᵥ (H *ᵥ o) := by
    rw [← hsum,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hcross1,hcross2]
    ring
  have he_le : e ⬝ᵥ e≤e ⬝ᵥ (H *ᵥ e) := by
    by_cases h : e=0
    · simp [h]
    · exact (hE e he h hEsum).le
  have ho_le : o ⬝ᵥ o≤o ⬝ᵥ (H *ᵥ o) := by
    by_cases h : o=0
    · simp [h]
    · exact (hO o ho h hxO).le
  change v ⬝ᵥ v<v ⬝ᵥ (H *ᵥ v)
  rw [hnorm,hquad]
  by_cases h : e=0
  · have hone : o≠0 := by
      intro h'
      apply hv
      rw [← hsum,h,h',add_zero]
    exact add_lt_add_of_le_of_lt he_le (hO o ho hone hxO)
  · exact add_lt_add_of_lt_of_le (hE e he h hEsum) ho_le

theorem physicalHessian_evenN_gap {n : ℕ} (x v : Fin ((n+1)+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (hv : v≠0)
    (hz : ∑ i,v i=0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone ((n+1)+(n+1))) hx
  exact full_hessian_gap_of_reflection x hs
    (fun e he hn hsum => actual_even_reflection_gap x e hx he hn hsum)
    (fun o ho hn hdot => actual_even_odd_reflection_gap x o hx ho hn hdot)
    v hv hz horth

theorem physicalHessian_oddN_gap {n : ℕ} (x v : Fin (n+1+1+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (hv : v≠0)
    (hz : ∑ i,v i=0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (n+1+1+(n+1))) hx
  apply full_hessian_gap_of_reflection x hs
    (fun e he hn hsum => actual_odd_even_reflection_gap x e hx he hn hsum) ?_ v hv hz horth
  intro o ho hn hdot
  exact lt_of_lt_of_le (odd_graph_reflection_strict x o hx ho hn hdot)
    (odd_graph_hessian_comparison x o hx.1)

/-- All-dimensional strict Hessian gap without extra hypotheses on
equilibrium gaps, coordinates, residues, or the matrix spectrum. -/
theorem physicalHessian_allN_gap {N : ℕ} (hN : 3≤N)
    (x v : Fin N → ℝ) (hx : RealModel.Equilibrium x) (hv : v≠0)
    (hz : ∑ i,v i=0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  by_cases he : N%2=0
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, N=(k+1)+(k+1) := ⟨N/2-1,by omega⟩
    subst N
    exact physicalHessian_evenN_gap x v hx hv hz horth
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, N=k+1+1+(k+1) := ⟨N/2-1,by omega⟩
    subst N
    exact physicalHessian_oddN_gap x v hx hv hz horth

/-- Strong form of Conjecture 4.6, stated using the exact characteristic
polynomial of the actual-coordinate point-vortex block Jacobian.
The three signs count algebraic multiplicities, and the polynomial
identity determines all real, imaginary and zero roots. -/
def Conjecture46 : Prop :=
  ∀ N : ℕ, 3≤N → ∀ x : Fin N → ℝ, RealModel.Equilibrium x →
    ∃ a : Fin N → ℝ,
      (physicalBlockJacobian x).charpoly=∏ i, (X^2-Polynomial.C (a i)) ∧
      {i | 0<a i}.ncard=N-2 ∧ {i | a i<0}.ncard=1 ∧ {i | a i=0}.ncard=1

theorem conjecture46_proved : Conjecture46 := by
  intro N hN x hx
  apply actual_spectral_count_of_gap x hN hx
  intro v hv hz horth
  have hsum : ∑ i,v i=0 := by simpa [dotProduct] using hz
  have hp := physicalHessian_allN_gap hN x v hx hv hsum horth
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
  exact sub_pos.mpr hp

end
end BarryKevrekidis.Spectral

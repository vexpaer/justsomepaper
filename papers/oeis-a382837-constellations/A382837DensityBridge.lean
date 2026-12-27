import A382837DensityCore
import A382837DensityArithmetic

namespace A382837Density

theorem arithmetic_coeff_agrees (B D g : Nat) : coeff B D g = certCoeff B D g := by
  change coeffFold B D g = certCoeff B D g
  exact coeffFold_eq_certCoeff B D g

def L58 : Nat := 164249358725037825439200
def D58 : Nat := 9690712164777231700912800

theorem L58_small_fin : ∀ d : Fin 59, 2 ≤ d.val → d.val ∣ L58 := by decide +kernel
theorem D58_small_fin : ∀ d : Fin 59, 2 ≤ d.val → d.val ∣ D58 := by decide +kernel
theorem L58_small (d : Nat) (hd : 2 ≤ d) (hB : d ≤ 58) : d ∣ L58 :=
  L58_small_fin ⟨d,by omega⟩ hd
theorem D58_small (d : Nat) (hd : 2 ≤ d) (hB : d ≤ 58) : d ∣ D58 :=
  D58_small_fin ⟨d,by omega⟩ hd
theorem D58_cap : 59 ∣ D58 := by decide

theorem certificate58_cofactor_bound (n : Nat) (hn : 58 ≤ n) :
    Int.ofNat n * certCoeff 58 D58 (Nat.gcd n L58) ≤ Int.ofNat D58 * gapCofactor n :=
  actual_cofactor_bound 58 D58 L58 n (by decide) hn L58_small D58_small D58_cap

#print axioms arithmetic_coeff_agrees
#print axioms L58_small
#print axioms D58_small
#print axioms certificate58_cofactor_bound

end A382837Density

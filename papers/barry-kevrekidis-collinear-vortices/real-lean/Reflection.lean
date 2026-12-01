import RealModel

namespace BarryKevrekidis.RealModel

open BigOperators

noncomputable section

def reflect {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := -x i.rev

theorem reflect_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    StrictMono (reflect x) := by
  intro i j hij
  exact neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))

theorem charge_rev {n : ℕ} (i j : Fin n) :
    (-1 : ℝ) ^ (i.rev.val + j.rev.val) = (-1 : ℝ) ^ (i.val + j.val) := by
  have hi : i.val + i.rev.val = n - 1 := by
    simp [Fin.val_rev]
    omega
  have hj : j.val + j.rev.val = n - 1 := by
    simp [Fin.val_rev]
    omega
  have h : (i.rev.val + j.rev.val) % 2 = (i.val + j.val) % 2 := by omega
  have hp (k : ℕ) : (-1 : ℝ)^k = (-1 : ℝ)^(k % 2) := by
    calc
      (-1 : ℝ)^k = (-1 : ℝ)^(k % 2 + 2 * (k / 2)) := by
        congr 1
        omega
      _ = (-1 : ℝ)^(k % 2) := by rw [pow_add, pow_mul]; norm_num
  rw [hp (i.rev.val + j.rev.val), hp (i.val + j.val), h]

theorem pairTerm_reflect {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    pairTerm (reflect x) i j = -pairTerm x i.rev j.rev := by
  unfold pairTerm reflect
  rw [charge_rev i j, show -x j.rev - -x i.rev = -(x j.rev - x i.rev) by ring, div_neg]

theorem force_reflect {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    force (reflect x) i = -force x i.rev := by
  unfold force
  simp_rw [pairTerm_reflect]
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun j => pairTerm x i.rev j)

theorem equilibrium_reflect {n : ℕ} {x : Fin n → ℝ} (hx : Equilibrium x) :
    Equilibrium (reflect x) := by
  refine ⟨reflect_strictMono hx.1, ?_⟩
  intro i
  rw [force_reflect, reflect, hx.2 i.rev]

/-- The concrete reflection symmetry is no longer an independent hypothesis. -/
theorem equilibrium_symmetric_of_unique {n : ℕ} {x : Fin n → ℝ}
    (hx : Equilibrium x) (hu : ∀ y, Equilibrium y → y = x) :
    ReflectionSymmetric x := by
  have h := hu (reflect x) (equilibrium_reflect hx)
  intro i
  exact (congrFun h i).symm

theorem conjecture45_of_uniqueEquilibria (h : UniqueEquilibria) : Conjecture45 := by
  intro n hn
  obtain ⟨x, hx, hu⟩ := h n hn
  exact ⟨x, hx, equilibrium_symmetric_of_unique hx hu⟩

theorem symmetric_of_antimonotone {n : ℕ} (h : ForceAntimonotone n)
    {x : Fin n → ℝ} (hx : Equilibrium x) : ReflectionSymmetric x :=
  equilibrium_symmetric_of_unique hx
    (fun y hy => equilibrium_unique_of_antimonotone h hy hx)

end
end BarryKevrekidis.RealModel

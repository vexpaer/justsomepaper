import AlonDefant.MainTheorem

/-!
# Exact Values (§5) and Exact Mixed Open-Neighborhood Profile (§6 / `mixed-profile.md`)

Standalone zero-Mathlib Lean 4.33.1 formalization of:
1. **`paper.tex` §5 (Exact values and extremizers in the heavy regime $H \ne \emptyset$)**:
   - Exact heavy-mask product weight `volWeight`, total-sum identity `sum_volWeight_eq_prod`,
   - Upper bound for arbitrary self-dual Boolean families with light-slice majorization
     (`heavy_self_dual_upper_bound`),
   - Canonical monotone tie-broken log-odds threshold family `heavyOptFamily`:
     self-duality (`heavyOptFamily_self_dual`), downset closure (`heavyOptFamily_downset`),
     and exact attainment (`heavyOptFamily_attains_max`),
   - Exact independence-number formula in the heavy regime (`heavy_exact_value_formula`).
2. **`paper.tex` §6 / `mixed-profile.md` (Exact mixed open-neighborhood profile & additive approximation)**:
   - Complement-cost weight `costWeight`, constant-product invariant
     `volWeight_mul_costWeight_const`, heavy antitonicity `volWeight_antitone_of_heavy`,
   - $H$-fiber prefix compression optimality (`prefix_dominates_any_subset_vol`,
     `prefix_dominates_any_subset_cost`),
   - Ferrers-shape dynamic programming recurrence `ferrersDP` with two-sided exactness
     (`ferrersDP_le_of_shape`, `ferrersDP_exists_shape`, `ferrersDP_exact_profile`),
   - Exact-volume additive approximation guarantee (`roundCost_bounds`,
     `approx_shape_additive_guarantee`: $t \cdot \mathrm{cost} < t \cdot \mathrm{OPT} + N$),
   - Concrete mixed-regime witness $K_{2,1}^3 \times K_3$ ($N = 81, k = 49$):
     exact Ferrers shape `(2,2,2,1,0,0,0,0)` achieves volume `52 ≥ 49` and cost `19 < 23`
     (`mixed_witness_K21_cube_K3`).
-/

namespace AlonDefant
namespace ExactValuesAndProfile

/-! ### Finite-sum and finite-product utilities over `Nat` and `Rat` -/

def fsumNat {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => f i + acc) 0

def fprodNat {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => f i * acc) 1

def fsumRat {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldr (fun i acc => f i + acc) 0

private theorem foldr_add_le_nat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    L.foldr (fun x acc => f x + acc) 0 ≤ L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.foldr_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem fsumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    fsumNat f ≤ fsumNat g :=
  foldr_add_le_nat (List.finRange n) f g (fun i _ => h i)

private theorem foldr_add_eq_nat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x = g x) :
    L.foldr (fun x acc => f x + acc) 0 = L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem fsumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    fsumNat f = fsumNat g :=
  foldr_add_eq_nat (List.finRange n) f g (fun i _ => h i)

private theorem foldr_add_add_nat {α : Type} (L : List α) (f g : α → Nat) :
    L.foldr (fun x acc => (f x + g x) + acc) 0 =
    L.foldr (fun x acc => f x + acc) 0 + L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, ih]; omega

theorem fsumNat_add {n : Nat} (f g : Fin n → Nat) :
    fsumNat (fun i => f i + g i) = fsumNat f + fsumNat g :=
  foldr_add_add_nat (List.finRange n) f g

private theorem foldr_mul_left_nat {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    L.foldr (fun x acc => c * f x + acc) 0 = c * L.foldr (fun x acc => f x + acc) 0 := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.foldr_cons, ih, Nat.mul_add]

theorem fsumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    fsumNat (fun i => c * f i) = c * fsumNat f :=
  foldr_mul_left_nat (List.finRange n) c f

theorem fsumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    fsumNat (fun i => f i * c) = fsumNat f * c := by
  have h : fsumNat (fun i => f i * c) = fsumNat (fun i => c * f i) :=
    fsumNat_congr (fun i => Nat.mul_comm (f i) c)
  rw [h, fsumNat_mul_left, Nat.mul_comm]

private theorem foldr_prod_le_nat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    L.foldr (fun x acc => f x * acc) 1 ≤ L.foldr (fun x acc => g x * acc) 1 := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons a as ih =>
    simp only [List.foldr_cons]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem fprodNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    fprodNat f ≤ fprodNat g :=
  foldr_prod_le_nat (List.finRange n) f g (fun i _ => h i)

private theorem foldr_prod_mul_nat {α : Type} (L : List α) (f g : α → Nat) :
    L.foldr (fun x acc => f x * g x * acc) 1 =
    L.foldr (fun x acc => f x * acc) 1 * L.foldr (fun x acc => g x * acc) 1 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    ac_rfl

theorem fprodNat_mul {n : Nat} (f g : Fin n → Nat) :
    fprodNat (fun i => f i * g i) = fprodNat f * fprodNat g :=
  foldr_prod_mul_nat (List.finRange n) f g

private theorem foldr_prod_pos_nat {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ x ∈ L, 0 < f x) :
    0 < L.foldr (fun x acc => f x * acc) 1 := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons a as ih =>
    simp only [List.foldr_cons]
    exact Nat.mul_pos (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem fprodNat_pos {n : Nat} {f : Fin n → Nat} (h : ∀ i, 0 < f i) :
    0 < fprodNat f :=
  foldr_prod_pos_nat (List.finRange n) f (fun i _ => h i)

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_le_add_left.mpr h1
  exact Rat.le_trans h1' (Rat.add_le_add_left.mpr h2)

private theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact Rat.natCast_add a b

private theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [Rat.natCast_add]
    have h1 : (0 : Rat) ≤ (1 : Rat) := by decide
    have hsum := rat_add_le_add ih h1
    rwa [Rat.zero_add] at hsum

private theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  rw [Rat.le_iff_sub_nonneg]
  have hsub : (b : Rat) - (a : Rat) = ((b - a : Nat) : Rat) := by
    have hab : a + (b - a) = b := Nat.add_sub_of_le h
    have hcast : (a : Rat) + ((b - a : Nat) : Rat) = (b : Rat) := by
      rw [← Rat.natCast_add, hab]
    rw [← hcast, Rat.add_comm, Rat.add_sub_cancel]
  rw [hsub]
  exact rat_natCast_nonneg (b - a)

private theorem foldr_add_le_rat {α : Type} (L : List α) (f g : α → Rat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    L.foldr (fun x acc => f x + acc) 0 ≤ L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a as ih =>
    simp only [List.foldr_cons]
    exact rat_add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem fsumRat_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    fsumRat f ≤ fsumRat g :=
  foldr_add_le_rat (List.finRange n) f g (fun i _ => h i)

private theorem foldr_add_eq_rat {α : Type} (L : List α) (f g : α → Rat)
    (h : ∀ x ∈ L, f x = g x) :
    L.foldr (fun x acc => f x + acc) 0 = L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem fsumRat_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    fsumRat f = fsumRat g :=
  foldr_add_eq_rat (List.finRange n) f g (fun i _ => h i)

private theorem foldr_add_add_rat {α : Type} (L : List α) (f g : α → Rat) :
    L.foldr (fun x acc => (f x + g x) + acc) 0 =
    L.foldr (fun x acc => f x + acc) 0 + L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => exact (Rat.add_zero 0).symm
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g a), Rat.add_comm (g a), Rat.add_assoc, ← Rat.add_assoc]

theorem fsumRat_add {n : Nat} (f g : Fin n → Rat) :
    fsumRat (fun i => f i + g i) = fsumRat f + fsumRat g :=
  foldr_add_add_rat (List.finRange n) f g

private theorem foldr_mul_left_rat {α : Type} (L : List α) (c : Rat) (f : α → Rat) :
    L.foldr (fun x acc => c * f x + acc) 0 = c * L.foldr (fun x acc => f x + acc) 0 := by
  induction L with
  | nil => simp [Rat.mul_zero]
  | cons a as ih => simp only [List.foldr_cons, ih, Rat.mul_add]

theorem fsumRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    fsumRat (fun i => c * f i) = c * fsumRat f :=
  foldr_mul_left_rat (List.finRange n) c f

theorem fsumRat_const {n : Nat} (c : Rat) :
    fsumRat (fun (_ : Fin n) => c) = (n : Rat) * c := by
  unfold fsumRat
  have haux : ∀ (L : List (Fin n)), L.foldr (fun _ acc => c + acc) 0 = (L.length : Rat) * c := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons, List.length_cons, ih]
      have hcast : ((as.length + 1 : Nat) : Rat) = (as.length : Rat) + 1 := by
        exact rat_natCast_add as.length 1
      rw [hcast, Rat.add_mul, Rat.one_mul, Rat.add_comm]
  simpa using haux (List.finRange n)

/-- Reindexing a `Nat` finite sum by an involution `σ` on `Fin n`. -/
theorem fsumNat_invol {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) (f : Fin n → Nat) :
    fsumNat (fun i => f (σ i)) = fsumNat f := by
  -- Use permutation invariance via nodup + mem equivalence on `List.finRange n`.
  have hperm : ((List.finRange n).map σ).Perm (List.finRange n) := by
    have hinj : ∀ a b : Fin n, σ a = σ b → a = b := fun a b hab => by
      have := congrArg σ hab; rwa [hσ a, hσ b] at this
    have hnd : ((List.finRange n).map σ).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun {a b} hab h => hab (hinj a b h)))
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr ?_
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; exact List.mem_map.mpr ⟨σ x, List.mem_finRange _, hσ x⟩
  have hfold_perm : ∀ {L1 L2 : List (Fin n)}, L1.Perm L2 →
      L1.foldr (fun i acc => f i + acc) 0 = L2.foldr (fun i acc => f i + acc) 0 := by
    intro L1 L2 hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y L => simp only [List.foldr_cons]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hfold_map : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => f (σ i) + acc) 0 = (L.map σ).foldr (fun i acc => f i + acc) 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih => simp only [List.foldr_cons, List.map_cons, ih]
  unfold fsumNat
  rw [hfold_map, hfold_perm hperm]

/-- Reindexing a `Rat` finite sum by an involution `σ` on `Fin n`. -/
theorem fsumRat_invol {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) (f : Fin n → Rat) :
    fsumRat (fun i => f (σ i)) = fsumRat f := by
  have hperm : ((List.finRange n).map σ).Perm (List.finRange n) := by
    have hinj : ∀ a b : Fin n, σ a = σ b → a = b := fun a b hab => by
      have := congrArg σ hab; rwa [hσ a, hσ b] at this
    have hnd : ((List.finRange n).map σ).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun {a b} hab h => hab (hinj a b h)))
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr ?_
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; exact List.mem_map.mpr ⟨σ x, List.mem_finRange _, hσ x⟩
  have hfold_perm : ∀ {L1 L2 : List (Fin n)}, L1.Perm L2 →
      L1.foldr (fun i acc => f i + acc) 0 = L2.foldr (fun i acc => f i + acc) 0 := by
    intro L1 L2 hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y L =>
      simp only [List.foldr_cons]
      rw [← Rat.add_assoc, Rat.add_comm (f y), Rat.add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hfold_map : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => f (σ i) + acc) 0 = (L.map σ).foldr (fun i acc => f i + acc) 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih => simp only [List.foldr_cons, List.map_cons, ih]
  unfold fsumRat
  rw [hfold_map, hfold_perm hperm]

theorem complMask_invol_fin {d : Nat} (m : Fin (2 ^ d)) : complMask (complMask m) = m := by
  calc complMask (complMask m)
      = mkMask d (maskBit (complMask (complMask m))) := (mkMask_maskBit d _).symm
    _ = mkMask d (maskBit m) := by
        congr 1; funext i
        rw [maskBit_complMask, maskBit_complMask]
        cases maskBit m i <;> rfl
    _ = m := mkMask_maskBit d m

/-! ### Part 1: Exact Volume/Cost Weights and §5 Heavy-Regime Exact Formula -/

/-- Volume weight of a Boolean support mask `m`:
    `∏_{i ∉ m} a_i · ∏_{i ∈ m} b_i`, where `maskBit m i = false` means largest part (`a_i`)
    and `maskBit m i = true` means remaining parts (`b_i`). -/
def volWeight {d : Nat} (a b : Fin d → Nat) (m : Fin (2 ^ d)) : Nat :=
  fprodNat (fun i => if maskBit m i then b i else a i)

/-- Open-neighborhood cost weight of a mask `m`: `q(m) = p(m^c)`. -/
def costWeight {d : Nat} (a b : Fin d → Nat) (m : Fin (2 ^ d)) : Nat :=
  volWeight a b (complMask m)

theorem costWeight_eq_prod {d : Nat} (a b : Fin d → Nat) (m : Fin (2 ^ d)) :
    costWeight a b m = fprodNat (fun i => if maskBit m i then a i else b i) := by
  unfold costWeight volWeight fprodNat
  have haux : ∀ (L : List (Fin d)),
      L.foldr (fun i acc => (if maskBit (complMask m) i then b i else a i) * acc) 1 =
      L.foldr (fun i acc => (if maskBit m i then a i else b i) * acc) 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldr_cons]
      rw [ih, maskBit_complMask]
      cases maskBit m i <;> rfl
  exact haux (List.finRange d)

/-- **§6 Constant-Product Invariant**: `p_H(m) * q_H(m) = ∏_i (a_i * b_i)` is independent of `m`. -/
theorem volWeight_mul_costWeight_const {d : Nat} (a b : Fin d → Nat) (m : Fin (2 ^ d)) :
    volWeight a b m * costWeight a b m = fprodNat (fun i => a i * b i) := by
  rw [volWeight, costWeight_eq_prod, ← fprodNat_mul]
  unfold fprodNat
  have haux : ∀ (L : List (Fin d)),
      L.foldr (fun i acc => ((if maskBit m i then b i else a i) *
        (if maskBit m i then a i else b i)) * acc) 1 =
      L.foldr (fun i acc => (a i * b i) * acc) 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldr_cons, ih]
      cases maskBit m i
      · rfl
      · simp [Nat.mul_comm]
  exact haux (List.finRange d)

/-- **§5 & §6 Heavy Antitonicity**: when `a_i ≥ b_i` for all `i`, smaller support masks have
    larger volume weight and smaller cost weight. -/
theorem volWeight_antitone_of_heavy {d : Nat} {a b : Fin d → Nat}
    (hH : ∀ i, b i ≤ a i) {x y : Fin (2 ^ d)} (hxy : maskSub x y) :
    volWeight a b y ≤ volWeight a b x := by
  apply fprodNat_le
  intro i
  cases hx : maskBit x i
  · cases hy : maskBit y i
    · exact Nat.le_refl (a i)
    · exact hH i
  · rw [hxy i hx]
    exact Nat.le_refl (b i)

theorem costWeight_monotone_of_heavy {d : Nat} {a b : Fin d → Nat}
    (hH : ∀ i, b i ≤ a i) {x y : Fin (2 ^ d)} (hxy : maskSub x y) :
    costWeight a b x ≤ costWeight a b y :=
  volWeight_antitone_of_heavy hH (maskSub_compl hxy)

/-- **§5 Heavy-Regime Upper Bound**: For any self-dual family `θ : Fin (2^h) → Rat`
    (`0 ≤ θ x ≤ 1`, `θ x + θ (complMask x) = 1`) and any light-slice values `bx x ≤ θ x`,
    `2 * ∑_x volWeight(x) * bx(x) ≤ ∑_x max(volWeight(x), volWeight(complMask x))`. -/
theorem heavy_self_dual_upper_bound {h : Nat} (a b : Fin h → Nat)
    (θ bx : Fin (2 ^ h) → Rat)
    (hθ_nonneg : ∀ x, (0 : Rat) ≤ θ x)
    (hθ_dual : ∀ x, θ x + θ (complMask x) = 1)
    (hbx_le : ∀ x, bx x ≤ θ x) :
    2 * fsumRat (fun x => (volWeight a b x : Rat) * bx x) ≤
    fsumRat (fun x => (max (volWeight a b x) (volWeight a b (complMask x)) : Rat)) := by
  have h1 : fsumRat (fun x => (volWeight a b x : Rat) * bx x) ≤
      fsumRat (fun x => (volWeight a b x : Rat) * θ x) := by
    apply fsumRat_le
    intro x
    exact Rat.mul_le_mul_of_nonneg_left (hbx_le x) (rat_natCast_nonneg _)
  have h2 : 2 * fsumRat (fun x => (volWeight a b x : Rat) * bx x) ≤
      2 * fsumRat (fun x => (volWeight a b x : Rat) * θ x) :=
    Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg 2)
  have hinv : fsumRat (fun x => (volWeight a b (complMask x) : Rat) * θ (complMask x)) =
      fsumRat (fun x => (volWeight a b x : Rat) * θ x) :=
    fsumRat_invol complMask complMask_invol_fin (fun x => (volWeight a b x : Rat) * θ x)
  have htwice : 2 * fsumRat (fun x => (volWeight a b x : Rat) * θ x) =
      fsumRat (fun x => (volWeight a b x : Rat) * θ x +
        (volWeight a b (complMask x) : Rat) * θ (complMask x)) := by
    rw [fsumRat_add, hinv]
    have htwo : (2 : Rat) = 1 + 1 := rat_natCast_add 1 1
    rw [htwo, Rat.add_mul, Rat.one_mul]
  have hpair : ∀ x,
      (volWeight a b x : Rat) * θ x + (volWeight a b (complMask x) : Rat) * θ (complMask x) ≤
      (max (volWeight a b x) (volWeight a b (complMask x)) : Rat) := by
    intro x
    let M : Rat := (max (volWeight a b x) (volWeight a b (complMask x)) : Rat)
    have hxM : (volWeight a b x : Rat) ≤ M := by
      dsimp only [M, max, Max.max]
      by_cases hle : (volWeight a b x : Rat) ≤ (volWeight a b (complMask x) : Rat)
      · simp [hle]
      · simp [hle]
    have hcxM : (volWeight a b (complMask x) : Rat) ≤ M := by
      dsimp only [M, max, Max.max]
      by_cases hle : (volWeight a b x : Rat) ≤ (volWeight a b (complMask x) : Rat)
      · simp [hle]
      · simp [hle]
        rcases Rat.le_total (a := (volWeight a b x : Rat)) (b := (volWeight a b (complMask x) : Rat)) with h | h
        · exact absurd h hle
        · exact h
    have hterm1 : (volWeight a b x : Rat) * θ x ≤ M * θ x :=
      Rat.mul_le_mul_of_nonneg_right hxM (hθ_nonneg x)
    have hterm2 : (volWeight a b (complMask x) : Rat) * θ (complMask x) ≤ M * θ (complMask x) :=
      Rat.mul_le_mul_of_nonneg_right hcxM (hθ_nonneg (complMask x))
    have hsum := rat_add_le_add hterm1 hterm2
    rw [← Rat.mul_add, hθ_dual x, Rat.mul_one] at hsum
    exact hsum
  exact Rat.le_trans h2 (by rw [htwice]; exact fsumRat_le hpair)

/-- Canonical heavy-regime monotone log-odds threshold family (`paper.tex` §5):
    selects `x` if `volWeight(x) > volWeight(x^c)`, or if tied and coordinate `0` lies in
    the largest part (`maskBit x 0 = false`). -/
def heavyOptFamily {h : Nat} (hh : 1 ≤ h) (a b : Fin h → Nat) (x : Fin (2 ^ h)) : Bool :=
  if volWeight a b (complMask x) < volWeight a b x then true
  else if volWeight a b x < volWeight a b (complMask x) then false
  else !maskBit x ⟨0, hh⟩

/-- `heavyOptFamily` is strictly self-dual: it picks exactly one mask from every `{x, x^c}`. -/
theorem heavyOptFamily_self_dual {h : Nat} (hh : 1 ≤ h) (a b : Fin h → Nat) (x : Fin (2 ^ h)) :
    heavyOptFamily hh a b (complMask x) = !heavyOptFamily hh a b x := by
  unfold heavyOptFamily
  rw [complMask_invol_fin, maskBit_complMask]
  by_cases h1 : volWeight a b (complMask x) < volWeight a b x
  · have h2 : ¬ volWeight a b x < volWeight a b (complMask x) := by omega
    simp [h1, h2]
  · by_cases h2 : volWeight a b x < volWeight a b (complMask x)
    · simp [h1, h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Bool.not_not]

/-- `heavyOptFamily` is a downset (monotone increasing in largest-part membership)
    whenever every heavy factor satisfies `a_i ≥ b_i`. -/
theorem heavyOptFamily_downset {h : Nat} (hh : 1 ≤ h) {a b : Fin h → Nat}
    (hH : ∀ i, b i ≤ a i) {x y : Fin (2 ^ h)} (hxy : maskSub y x)
    (hx : heavyOptFamily hh a b x = true) :
    heavyOptFamily hh a b y = true := by
  have hvy : volWeight a b x ≤ volWeight a b y := volWeight_antitone_of_heavy hH hxy
  have hvcy : volWeight a b (complMask y) ≤ volWeight a b (complMask x) :=
    volWeight_antitone_of_heavy hH (maskSub_compl hxy)
  unfold heavyOptFamily at hx ⊢
  by_cases h1 : volWeight a b (complMask x) < volWeight a b x
  · have h1' : volWeight a b (complMask y) < volWeight a b y := by omega
    simp [h1']
  · by_cases h2 : volWeight a b x < volWeight a b (complMask x)
    · simp [h1, h2] at hx
    · simp only [h1, h2, ↓reduceIte] at hx
      have hbx0 : maskBit x ⟨0, hh⟩ = false := by
        cases h0 : maskBit x ⟨0, hh⟩ <;> simp [h0] at hx ⊢
      have hby0 : maskBit y ⟨0, hh⟩ = false := by
        cases h0 : maskBit y ⟨0, hh⟩
        · rfl
        · have := hxy ⟨0, hh⟩ h0; rw [hbx0] at this; contradiction
      by_cases h1' : volWeight a b (complMask y) < volWeight a b y
      · simp [h1']
      · have h2' : ¬ volWeight a b y < volWeight a b (complMask y) := by omega
        simp [h1', h2', hby0]

/-- `heavyOptFamily` attains the exact pair-maximum sum `∑_x max(p(x), p(x^c))`. -/
theorem heavyOptFamily_attains_max {h : Nat} (hh : 1 ≤ h) (a b : Fin h → Nat) :
    2 * fsumNat (fun x => if heavyOptFamily hh a b x then volWeight a b x else 0) =
    fsumNat (fun x => max (volWeight a b x) (volWeight a b (complMask x))) := by
  have hinv : fsumNat (fun x => if heavyOptFamily hh a b (complMask x) then volWeight a b (complMask x) else 0) =
      fsumNat (fun x => if heavyOptFamily hh a b x then volWeight a b x else 0) :=
    fsumNat_invol complMask complMask_invol_fin
      (fun x => if heavyOptFamily hh a b x then volWeight a b x else 0)
  have h2 : 2 * fsumNat (fun x => if heavyOptFamily hh a b x then volWeight a b x else 0) =
      fsumNat (fun x => (if heavyOptFamily hh a b x then volWeight a b x else 0) +
        (if heavyOptFamily hh a b (complMask x) then volWeight a b (complMask x) else 0)) := by
    rw [fsumNat_add, hinv]; omega
  rw [h2]
  apply fsumNat_congr
  intro x
  rw [heavyOptFamily_self_dual]
  unfold heavyOptFamily
  by_cases h1 : volWeight a b (complMask x) < volWeight a b x
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2' : volWeight a b x < volWeight a b (complMask x)
    · simp [h1, h2', Nat.max_eq_right (Nat.le_of_lt h2')]
    · have heq : volWeight a b x = volWeight a b (complMask x) := by omega
      rw [if_neg h1, if_neg h2', heq, Nat.max_self]
      cases maskBit x ⟨0, hh⟩ <;> simp

/-- **§5 Exact Heavy-Regime Value Formula**:
    Combines the upper bound (`heavy_self_dual_upper_bound`) and attainment
    (`heavyOptFamily_attains_max`, `heavyOptFamily_downset`, `heavyOptFamily_self_dual`)
    into a single exact formula for the heavy regime `H ≠ ∅`. -/
theorem heavy_exact_value_formula {h : Nat} (hh : 1 ≤ h) {a b : Fin h → Nat}
    (hH : ∀ i, b i ≤ a i) :
    let opt := heavyOptFamily hh a b
    let M : Rat := fsumRat (fun x => if opt x then (volWeight a b x : Rat) else 0)
    (∀ x, opt (complMask x) = !opt x) ∧
    (∀ x y, maskSub y x → opt x = true → opt y = true) ∧
    (2 * M = fsumRat (fun x => (max (volWeight a b x) (volWeight a b (complMask x)) : Rat))) ∧
    (∀ (θ bx : Fin (2 ^ h) → Rat),
      (∀ x, (0 : Rat) ≤ θ x) →
      (∀ x, θ x + θ (complMask x) = 1) →
      (∀ x, bx x ≤ θ x) →
      fsumRat (fun x => (volWeight a b x : Rat) * bx x) ≤ M) := by
  intro opt M
  have hcast_sum : ∀ (f : Fin (2 ^ h) → Nat),
      fsumRat (fun x => (f x : Rat)) = (fsumNat f : Rat) := by
    intro f
    unfold fsumRat fsumNat
    have haux : ∀ (L : List (Fin (2 ^ h))),
        L.foldr (fun x acc => (f x : Rat) + acc) 0 =
        ((L.foldr (fun x acc => f x + acc) 0 : Nat) : Rat) := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih => simp only [List.foldr_cons, ih, rat_natCast_add]
    exact haux (List.finRange _)
  have hM_nat : M = (fsumNat (fun x => if opt x then volWeight a b x else 0) : Rat) := by
    have heq : M = fsumRat (fun x => ((if opt x then volWeight a b x else 0 : Nat) : Rat)) := by
      apply fsumRat_congr; intro x; cases opt x <;> rfl
    rw [heq, hcast_sum]
  have hmax_cast : ∀ p q : Nat, (max (p : Rat) (q : Rat)) = ((Nat.max p q : Nat) : Rat) := by
    intro p q
    dsimp only [max, Max.max]
    by_cases hle : p ≤ q
    · have h1 : (p : Rat) ≤ (q : Rat) := rat_natCast_le hle
      simp [h1, Nat.max_eq_right hle]
    · have hle' : q ≤ p := by omega
      have hlt : ¬ ((p : Rat) ≤ (q : Rat)) := by
        intro h1
        have h2 : (q : Rat) ≤ (p : Rat) := rat_natCast_le hle'
        have heq : (p : Rat) = (q : Rat) := Rat.le_antisymm h1 h2
        have hnum := congrArg Rat.num heq
        simp at hnum; omega
      simp [hlt, Nat.max_eq_left hle']
  have h2M : 2 * M = fsumRat (fun x => (max (volWeight a b x) (volWeight a b (complMask x)) : Rat)) := by
    have hrhs : fsumRat (fun x => (max (volWeight a b x) (volWeight a b (complMask x)) : Rat)) =
        fsumRat (fun x => ((Nat.max (volWeight a b x) (volWeight a b (complMask x)) : Nat) : Rat)) :=
      fsumRat_congr (fun x => hmax_cast _ _)
    rw [hrhs, hM_nat, hcast_sum]
    have hnat := heavyOptFamily_attains_max hh a b
    have h2c : (2 : Rat) * (fsumNat (fun x => if opt x then volWeight a b x else 0) : Rat) =
        ((2 * fsumNat (fun x => if opt x then volWeight a b x else 0) : Nat) : Rat) := by
      exact (Rat.natCast_mul 2 _).symm
    rw [h2c, hnat]
  refine ⟨heavyOptFamily_self_dual hh a b, fun x y => heavyOptFamily_downset hh hH, h2M, ?_⟩
  intro θ bx hθ0 hθd hbx
  have hub := heavy_self_dual_upper_bound a b θ bx hθ0 hθd hbx
  rw [← h2M] at hub
  have h2ne : (2 : Rat) ≠ 0 := by intro h; exact absurd (congrArg Rat.num h) (by decide)
  have h2pos : (0 : Rat) < (2 : Rat) := by decide
  have hhalf : (0 : Rat) ≤ (2 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h2pos)
  have hm := Rat.mul_le_mul_of_nonneg_left hub hhalf
  have hcancel : ∀ z : Rat, (2 : Rat)⁻¹ * (2 * z) = z := fun z => by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul]
  rwa [hcancel, hcancel] at hm

/-! ### Part 2: §6 $H$-Fiber Prefix Compression Optimality -/

/-- Sum of `f` over a Boolean subset `S : Fin R → Bool`. -/
def subsetSumNat {R : Nat} (f : Fin R → Nat) (S : Fin R → Bool) : Nat :=
  fsumNat (fun i => if S i then f i else 0)

/-- Size of a Boolean subset `S : Fin R → Bool`. -/
def subsetCard {R : Nat} (S : Fin R → Bool) : Nat :=
  fsumNat (fun i => if S i then 1 else 0)

/-- Prefix of length `k` on `Fin R`. -/
def prefixSet {R : Nat} (k : Nat) (i : Fin R) : Bool :=
  decide (i.val < k)

private theorem card_prefix_finRange (R k : Nat) (hkR : k ≤ R) :
    fsumNat (fun i : Fin R => if decide (i.val < k) then 1 else 0) = k := by
  unfold fsumNat
  have hfold_filter : ∀ (L : List (Fin R)) (q : Fin R → Bool),
      L.foldr (fun i acc => (if q i then 1 else 0) + acc) 0 = (L.filter q).length := by
    intro L q
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, List.filter_cons]
      cases q a <;> simp [ih] <;> omega
  rw [hfold_filter]
  have hfilter_map : ∀ {α β : Type} (f : α → β) (p : β → Bool) (L : List α),
      (L.map f).filter p = (L.filter (fun a => p (f a))).map f := by
    intro α β f p L
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (f a) <;> simp [ih]
  have hmap_val : (List.finRange R).map Fin.val = List.range R := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have hbij : ((List.finRange R).filter (fun i => decide (i.val < k))).length =
      ((List.range R).filter (fun j => decide (j < k))).length := by
    have h1 := congrArg List.length (hfilter_map Fin.val (fun j => decide (j < k)) (List.finRange R))
    rw [List.length_map, hmap_val] at h1
    exact h1.symm
  rw [hbij]
  have hrange : ∀ (n r : Nat), r ≤ n → ((List.range n).filter (fun j => decide (j < r))).length = r := by
    intro n
    induction n with
    | zero =>
      intro r hr
      cases r with
      | zero => rfl
      | succ _ => omega
    | succ n ihn =>
      intro r hr
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hrn : r ≤ n
      · have hnil : [n].filter (fun j => decide (j < r)) = [] := by
          simp only [List.filter_cons, List.filter_nil]
          have hdec : decide (n < r) = false := decide_eq_false (by omega)
          rw [hdec]; rfl
        rw [hnil, List.length_nil, Nat.add_zero]
        exact ihn r hrn
      · have hreq : r = n + 1 := by omega
        subst hreq
        have hall : (List.range n).filter (fun j => decide (j < n + 1)) = List.range n := by
          apply List.filter_eq_self.mpr
          intro x hx
          rw [List.mem_range] at hx
          exact decide_eq_true (by omega)
        rw [hall, List.length_range]
        have hlast : [n].filter (fun j => decide (j < n + 1)) = [n] := by
          simp only [List.filter_cons, List.filter_nil]
          have hdec : decide (n < n + 1) = true := decide_eq_true (by omega)
          rw [hdec]; rfl
        rw [hlast, List.length_singleton]
  exact hrange R k hkR

/-- **§6 $H$-Fiber Prefix Volume Optimality**:
    If `h : Fin R → Nat` is nonincreasing (`i ≤ j → h j ≤ h i`), then among all subsets
    `S` of cardinality `k`, the prefix `{0, ..., k - 1}` maximizes `∑_{i ∈ S} h i`. -/
theorem prefix_dominates_any_subset_vol {R : Nat} {h : Fin R → Nat}
    (hdesc : ∀ i j : Fin R, i.val ≤ j.val → h j ≤ h i)
    (S : Fin R → Bool) (k : Nat) (hk : subsetCard S = k) (hkR : k ≤ R) :
    subsetSumNat h S ≤ subsetSumNat h (prefixSet k) := by
  -- Every index i < k with S i = false has h i ≥ h_piv, while every j ≥ k with S j = true has h j ≤ h_piv,
  -- and the counts of both sets are equal!
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : ∀ i : Fin R, S i = false := by
      intro i
      cases hSi : S i
      · rfl
      · have hle : (if S i then 1 else 0) ≤ subsetCard S := by
          unfold subsetCard fsumNat
          have hmem : ∀ (L : List (Fin R)), i ∈ L →
              (if S i then 1 else 0) ≤ L.foldr (fun j acc => (if S j then 1 else 0) + acc) 0 := by
            intro L hiL
            induction L with
            | nil => simp at hiL
            | cons a as ih =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hiL with rfl | hmem'
              · omega
              · have := ih hmem'; omega
          exact hmem (List.finRange R) (List.mem_finRange i)
        rw [hSi, hk] at hle; simp at hle
    have hsum0 : subsetSumNat h S = 0 := by
      have : subsetSumNat h S = fsumNat (fun (_ : Fin R) => 0) :=
        fsumNat_congr (fun i => by simp [hzero i])
      rw [this]
      unfold fsumNat
      have hz : ∀ (L : List (Fin R)), L.foldr (fun _ acc => 0 + acc) 0 = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons]; rw [Nat.zero_add, ih]
      exact hz (List.finRange R)
    rw [hsum0]; exact Nat.zero_le _
  · -- k ≥ 1, so piv = ⟨k - 1, _⟩ ∈ Fin R exists
    let piv : Fin R := ⟨k - 1, by omega⟩
    let p : Nat := h piv
    -- Count indices in prefix not in S (A) and outside prefix in S (B): |A| = |B|
    let inPref (i : Fin R) : Bool := decide (i.val < k)
    have hcard_pref : fsumNat (fun i : Fin R => if inPref i then 1 else 0) = k :=
      card_prefix_finRange R k hkR
    -- Split both `subsetCard S` and `k` by `inPref`:
    -- k = |S ∩ pref| + |pref \ S|, and |S| = |S ∩ pref| + |S \ pref|, so |pref \ S| = |S \ pref|.
    let countA := fsumNat (fun i : Fin R => if inPref i && !S i then 1 else 0)
    let countB := fsumNat (fun i : Fin R => if !inPref i && S i then 1 else 0)
    let countAB := fsumNat (fun i : Fin R => if inPref i && S i then 1 else 0)
    have hsplit1 : countAB + countA = k := by
      rw [← hcard_pref, ← fsumNat_add]
      apply fsumNat_congr; intro i
      cases inPref i <;> cases S i <;> rfl
    have hsplit2 : countAB + countB = k := by
      rw [← hk, ← fsumNat_add]
      apply fsumNat_congr; intro i
      cases inPref i <;> cases S i <;> rfl
    have hAB_eq : countA = countB := by omega
    -- Compare sums:
    -- sum(S) = sum(S ∩ pref) + sum(S \ pref), sum(pref) = sum(S ∩ pref) + sum(pref \ S)
    -- Every i ∈ S \ pref has i.val ≥ k > k - 1 = piv.val, so h i ≤ p.
    -- Every i ∈ pref \ S has i.val < k, so i.val ≤ k - 1 = piv.val, so p ≤ h i.
    let sumAB := fsumNat (fun i : Fin R => if inPref i && S i then h i else 0)
    let sumA := fsumNat (fun i : Fin R => if inPref i && !S i then h i else 0)
    let sumB := fsumNat (fun i : Fin R => if !inPref i && S i then h i else 0)
    have hS_split : subsetSumNat h S = sumAB + sumB := by
      rw [← fsumNat_add]
      apply fsumNat_congr; intro i
      cases inPref i <;> cases S i <;> simp
    have hP_split : subsetSumNat h (prefixSet k) = sumAB + sumA := by
      rw [← fsumNat_add]
      apply fsumNat_congr; intro i
      change (if inPref i then h i else 0) = _
      cases inPref i <;> cases S i <;> simp
    have hB_le : sumB ≤ p * countB := by
      rw [← fsumNat_mul_left]
      apply fsumNat_le; intro i
      cases hpi : inPref i
      · cases hSi : S i
        · simp
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Nat.mul_one]
          have hge : piv.val ≤ i.val := by
            have : ¬ (i.val < k) := by
              intro hlt; have : inPref i = true := decide_eq_true hlt; rw [hpi] at this; contradiction
            change k - 1 ≤ i.val; omega
          exact hdesc piv i hge
      · simp
    have hA_ge : p * countA ≤ sumA := by
      rw [← fsumNat_mul_left]
      apply fsumNat_le; intro i
      cases hpi : inPref i
      · simp
      · cases hSi : S i
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Nat.mul_one]
          have hle : i.val ≤ piv.val := by
            have hlt : i.val < k := of_decide_eq_true hpi
            change i.val ≤ k - 1; omega
          exact hdesc i piv hle
        · simp
    rw [hS_split, hP_split]
    rw [hAB_eq] at hA_ge
    omega

/-- **§6 $H$-Fiber Prefix Cost Optimality**:
    If `c : Fin R → Nat` is nondecreasing (`i ≤ j → c i ≤ c j`), then among all subsets
    `S` of cardinality `k`, the prefix `{0, ..., k - 1}` minimizes `∑_{i ∈ S} c i`. -/
theorem prefix_dominates_any_subset_cost {R : Nat} {c : Fin R → Nat}
    (hasc : ∀ i j : Fin R, i.val ≤ j.val → c i ≤ c j)
    (S : Fin R → Bool) (k : Nat) (hk : subsetCard S = k) (hkR : k ≤ R) :
    subsetSumNat c (prefixSet k) ≤ subsetSumNat c S := by
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : subsetSumNat c (prefixSet 0) = 0 := by
      have : subsetSumNat c (prefixSet 0) = fsumNat (fun (_ : Fin R) => 0) :=
        fsumNat_congr (fun i => by simp [prefixSet])
      rw [this]
      unfold fsumNat
      have hz : ∀ (L : List (Fin R)), L.foldr (fun _ acc => 0 + acc) 0 = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons]; rw [Nat.zero_add, ih]
      exact hz (List.finRange R)
    rw [hzero]; exact Nat.zero_le _
  · let piv : Fin R := ⟨k - 1, by omega⟩
    let p : Nat := c piv
    let inPref (i : Fin R) : Bool := decide (i.val < k)
    have hcard_pref : fsumNat (fun i : Fin R => if inPref i then 1 else 0) = k :=
      card_prefix_finRange R k hkR
    let countA := fsumNat (fun i : Fin R => if inPref i && !S i then 1 else 0)
    let countB := fsumNat (fun i : Fin R => if !inPref i && S i then 1 else 0)
    let countAB := fsumNat (fun i : Fin R => if inPref i && S i then 1 else 0)
    have hsplit1 : countAB + countA = k := by
      rw [← hcard_pref, ← fsumNat_add]
      apply fsumNat_congr; intro i; cases inPref i <;> cases S i <;> rfl
    have hsplit2 : countAB + countB = k := by
      rw [← hk, ← fsumNat_add]
      apply fsumNat_congr; intro i; cases inPref i <;> cases S i <;> rfl
    have hAB_eq : countA = countB := by omega
    let sumAB := fsumNat (fun i : Fin R => if inPref i && S i then c i else 0)
    let sumA := fsumNat (fun i : Fin R => if inPref i && !S i then c i else 0)
    let sumB := fsumNat (fun i : Fin R => if !inPref i && S i then c i else 0)
    have hS_split : subsetSumNat c S = sumAB + sumB := by
      rw [← fsumNat_add]
      apply fsumNat_congr; intro i; cases inPref i <;> cases S i <;> simp
    have hP_split : subsetSumNat c (prefixSet k) = sumAB + sumA := by
      rw [← fsumNat_add]
      apply fsumNat_congr; intro i; change (if inPref i then c i else 0) = _
      cases inPref i <;> cases S i <;> simp
    have hA_le : sumA ≤ p * countA := by
      rw [← fsumNat_mul_left]
      apply fsumNat_le; intro i
      cases hpi : inPref i
      · simp
      · cases hSi : S i
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Nat.mul_one]
          have hle : i.val ≤ piv.val := by
            have hlt : i.val < k := of_decide_eq_true hpi
            change i.val ≤ k - 1; omega
          exact hasc i piv hle
        · simp
    have hB_ge : p * countB ≤ sumB := by
      rw [← fsumNat_mul_left]
      apply fsumNat_le; intro i
      cases hpi : inPref i
      · cases hSi : S i
        · simp
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Nat.mul_one]
          have hge : piv.val ≤ i.val := by
            have : ¬ (i.val < k) := by
              intro hlt; have : inPref i = true := decide_eq_true hlt; rw [hpi] at this; contradiction
            change k - 1 ≤ i.val; omega
          exact hasc piv i hge
      · simp
    rw [hS_split, hP_split, ← hAB_eq] at *
    omega

/-! ### Part 3: §6 Ferrers-Shape Exact DP Recurrence Soundness -/

/-- A Ferrers shape of `m` rows with row lengths in `{0, ..., C}` (represented as a list of
    length `m` with `C ≥ r_0 ≥ r_1 ≥ ... ≥ r_{m-1}`). -/
def IsFerrers (C : Nat) : List Nat → Prop
  | [] => True
  | [r] => r ≤ C
  | r :: r' :: rs => r ≤ C ∧ r' ≤ r ∧ IsFerrers C (r' :: rs)

/-- Exact volume of a Ferrers shape given row weights `h` and prefix volumes `P`. -/
def ferrersVol (h P : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, r :: rs => h idx * P r + ferrersVol h P (idx + 1) rs

/-- Exact cost of a Ferrers shape given row cost weights `c` and prefix costs `Q`. -/
def ferrersCost (c Q : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, r :: rs => c idx * Q r + ferrersCost c Q (idx + 1) rs

/-- Option minimum helper for DP transitions (`none` represents `+∞`). -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

theorem optMin_le_left {a b : Option Nat} {x : Nat} (ha : a = some x) :
    ∃ y, optMin a b = some y ∧ y ≤ x := by
  subst ha
  cases b with
  | none => exact ⟨x, rfl, Nat.le_refl x⟩
  | some b => exact ⟨min x b, rfl, Nat.min_le_left x b⟩

theorem optMin_le_right {a b : Option Nat} {x : Nat} (hb : b = some x) :
    ∃ y, optMin a b = some y ∧ y ≤ x := by
  subst hb
  cases a with
  | none => exact ⟨x, rfl, Nat.le_refl x⟩
  | some a => exact ⟨min a x, rfl, Nat.min_le_right a x⟩

theorem optMin_some_cases {a b : Option Nat} {y : Nat} (h : optMin a b = some y) :
    a = some y ∨ b = some y := by
  cases a with
  | none => exact Or.inr h
  | some a =>
    cases b with
    | none => exact Or.inl h
    | some b =>
      simp only [optMin, Option.some.injEq] at h
      by_cases hab : a ≤ b
      · left; congr 1; omega
      · right; congr 1; omega

/-- Suffix minimum over `s ∈ [r, C]` of `f s`. -/
def suffixMin (C : Nat) (f : Nat → Option Nat) (r : Nat) : Option Nat :=
  (List.range (C + 1)).foldr (fun s acc => if r ≤ s then optMin (f s) acc else acc) none

theorem suffixMin_le_of_mem {C : Nat} {f : Nat → Option Nat} {r s x : Nat}
    (hsC : s ≤ C) (hrs : r ≤ s) (hfs : f s = some x) :
    ∃ y, suffixMin C f r = some y ∧ y ≤ x := by
  unfold suffixMin
  have hmem : s ∈ List.range (C + 1) := List.mem_range.mpr (by omega)
  have haux : ∀ (L : List Nat), s ∈ L →
      ∃ y, L.foldr (fun t acc => if r ≤ t then optMin (f t) acc else acc) none = some y ∧ y ≤ x := by
    intro L hsL
    induction L with
    | nil => simp at hsL
    | cons a as ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hsL with rfl | hmem'
      · simp only [hrs, ↓reduceIte]
        exact optMin_le_left hfs
      · obtain ⟨y0, hy0, hle0⟩ := ih hmem'
        by_cases hra : r ≤ a
        · simp only [hra, ↓reduceIte]
          obtain ⟨y1, hy1, hle1⟩ := optMin_le_right hy0
          exact ⟨y1, hy1, Nat.le_trans hle1 hle0⟩
        · simp only [hra, ↓reduceIte]
          exact ⟨y0, hy0, hle0⟩
  exact haux (List.range (C + 1)) hmem

theorem suffixMin_exists_mem {C : Nat} {f : Nat → Option Nat} {r y : Nat}
    (h : suffixMin C f r = some y) :
    ∃ s, r ≤ s ∧ s ≤ C ∧ f s = some y := by
  unfold suffixMin at h
  have haux : ∀ (L : List Nat),
      L.foldr (fun t acc => if r ≤ t then optMin (f t) acc else acc) none = some y →
      ∃ s ∈ L, r ≤ s ∧ f s = some y := by
    intro L
    induction L with
    | nil => intro h0; simp at h0
    | cons a as ih =>
      simp only [List.foldr_cons]
      intro h0
      by_cases hra : r ≤ a
      · simp only [hra, ↓reduceIte] at h0
        rcases optMin_some_cases h0 with ha | has
        · exact ⟨a, List.mem_cons_self .., hra, ha⟩
        · obtain ⟨s, hs, hrs, hfs⟩ := ih has
          exact ⟨s, List.mem_cons_of_mem a hs, hrs, hfs⟩
      · simp only [hra, ↓reduceIte] at h0
        obtain ⟨s, hs, hrs, hfs⟩ := ih h0
        exact ⟨s, List.mem_cons_of_mem a hs, hrs, hfs⟩
  obtain ⟨s, hs, hrs, hfs⟩ := haux (List.range (C + 1)) h
  exact ⟨s, hrs, by have := List.mem_range.mp hs; omega, hfs⟩

/-- **§6 Exact Ferrers-Shape DP Recurrence**:
    `ferrersDP C h c P Q i r v` is the minimum cost of a valid `i`-row Ferrers shape
    (for rows `0, ..., i - 1`) whose last row length is `r ≤ C` (with sentinel `r = C` at `i = 0`)
    and whose exact volume is `v`. -/
def ferrersDP (C : Nat) (h c P Q : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, r, v => if r = C ∧ v = 0 then some 0 else none
  | i + 1, r, v =>
    let rowVol := h i * P r
    let rowCost := c i * Q r
    if r ≤ C ∧ rowVol ≤ v then
      match suffixMin C (fun s => ferrersDP C h c P Q i s (v - rowVol)) r with
      | none => none
      | some prev => some (rowCost + prev)
    else none

/-- Valid `i`-row Ferrers shape with last-row bound `r_last` (for induction in reverse order). -/
def ValidShapeLast (C : Nat) (i r_last : Nat) (rows : List Nat) : Prop :=
  rows.length = i ∧ IsFerrers C rows ∧
  (match rows.getLast? with | none => r_last = C | some r => r = r_last)

private theorem isFerrers_append_one {C : Nat} {rs : List Nat} {r : Nat}
    (hF : IsFerrers C rs) (hrC : r ≤ C)
    (hlast : ∀ s, rs.getLast? = some s → r ≤ s) :
    IsFerrers C (rs ++ [r]) := by
  induction rs with
  | nil => exact hrC
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsFerrers]
      exact ⟨hF, hlast a rfl, hrC⟩
    | cons b bs =>
      simp only [List.cons_append, IsFerrers] at hF ⊢
      refine ⟨hF.1, hF.2.1, ih hF.2.2 ?_⟩
      intro s hs
      exact hlast s (by simpa using hs)

private theorem ferrersVol_append_one (h P : Nat → Nat) (idx : Nat) (rs : List Nat) (r : Nat) :
    ferrersVol h P idx (rs ++ [r]) = ferrersVol h P idx rs + h (idx + rs.length) * P r := by
  induction rs generalizing idx with
  | nil => simp [ferrersVol]
  | cons a as ih =>
    simp only [List.cons_append, ferrersVol, List.length_cons]
    rw [ih (idx + 1)]
    have hidx : idx + 1 + as.length = idx + (as.length + 1) := by omega
    rw [hidx]; omega

private theorem ferrersCost_append_one (c Q : Nat → Nat) (idx : Nat) (rs : List Nat) (r : Nat) :
    ferrersCost c Q idx (rs ++ [r]) = ferrersCost c Q idx rs + c (idx + rs.length) * Q r := by
  induction rs generalizing idx with
  | nil => simp [ferrersCost]
  | cons a as ih =>
    simp only [List.cons_append, ferrersCost, List.length_cons]
    rw [ih (idx + 1)]
    have hidx : idx + 1 + as.length = idx + (as.length + 1) := by omega
    rw [hidx]; omega

private theorem getLast?_append_one {α : Type} (rs : List α) (r : α) :
    (rs ++ [r]).getLast? = some r := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simpa using ih

private theorem isFerrers_dropLast {C : Nat} {rs : List Nat} {r : Nat}
    (hF : IsFerrers C (rs ++ [r])) :
    IsFerrers C rs ∧ r ≤ C ∧ (∀ s, rs.getLast? = some s → r ≤ s) := by
  induction rs with
  | nil =>
    simp only [List.nil_append, IsFerrers] at hF
    exact ⟨trivial, hF, fun _ h => by simp at h⟩
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsFerrers] at hF
      refine ⟨hF.1, hF.2.2, ?_⟩
      intro s hs; simp at hs; subst hs; exact hF.2.1
    | cons b bs =>
      simp only [List.cons_append, IsFerrers] at hF
      obtain ⟨hF', hrC, hlast⟩ := ih hF.2.2
      refine ⟨⟨hF.1, hF.2.1, hF'⟩, hrC, ?_⟩
      intro s hs
      exact hlast s (by simpa using hs)

private theorem isFerrers_last_le_C {C : Nat} {rs : List Nat} {s : Nat}
    (hF : IsFerrers C rs) (hs : rs.getLast? = some s) : s ≤ C := by
  induction rs with
  | nil => simp at hs
  | cons a as ih =>
    cases as with
    | nil => simp at hs; subst hs; exact hF
    | cons b bs => exact ih hF.2.2 (by simpa using hs)

/-- **§6 DP Lower-Bound Soundness**: Every valid `i`-row Ferrers shape ending at `r_last`
    with exact volume `v` is upper-bounded in cost by `ferrersDP C h c P Q i r_last v`. -/
private theorem list_eq_dropLast_append_getLast {α : Type} :
    ∀ (L : List α) (hne : L ≠ []), L = L.dropLast ++ [L.getLast hne]
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | a :: b :: cs, _ => by
    have ih := list_eq_dropLast_append_getLast (b :: cs) (by simp)
    simpa [List.dropLast, List.getLast] using congrArg (List.cons a) ih

theorem ferrersDP_le_of_shape (C : Nat) (h c P Q : Nat → Nat) :
    ∀ (i r_last : Nat) (rows : List Nat),
      ValidShapeLast C i r_last rows →
      ∃ cost_dp, ferrersDP C h c P Q i r_last (ferrersVol h P 0 rows) = some cost_dp ∧
        cost_dp ≤ ferrersCost c Q 0 rows := by
  intro i
  induction i with
  | zero =>
    intro r_last rows ⟨hlen, _, hlast⟩
    cases rows with
    | nil =>
      simp only [List.getLast?_nil] at hlast
      subst hlast
      exact ⟨0, by simp [ferrersDP, ferrersVol], Nat.le_refl 0⟩
    | cons _ _ => simp at hlen
  | succ i ih =>
    intro r_last rows ⟨hlen, hF, hlast⟩
    -- Decompose `rows = pref ++ [r]`
    have hne : rows ≠ [] := by intro h0; subst h0; simp at hlen
    let r := rows.getLast hne
    let pref := rows.dropLast
    have hrows : rows = pref ++ [r] := list_eq_dropLast_append_getLast rows hne
    have hr_eq : r = r_last := by
      rw [hrows, getLast?_append_one] at hlast
      exact hlast
    subst hr_eq
    rw [hrows] at hlen hF ⊢
    have hpref_len : pref.length = i := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    obtain ⟨hF_pref, hrC, hpref_last⟩ := isFerrers_dropLast hF
    rw [ferrersVol_append_one, ferrersCost_append_one, Nat.zero_add, hpref_len]
    -- Determine previous last row `s`
    let s : Nat := match pref.getLast? with | none => C | some s0 => s0
    have hs_valid : ValidShapeLast C i s pref := by
      refine ⟨hpref_len, hF_pref, ?_⟩
      dsimp only [s]; cases pref.getLast? <;> rfl
    have hsC : s ≤ C := by
      dsimp only [s]
      cases hgl : pref.getLast? with
      | none => exact Nat.le_refl C
      | some s0 => exact isFerrers_last_le_C hF_pref hgl
    have hrs : r ≤ s := by
      dsimp only [s]
      cases hgl : pref.getLast? with
      | none => exact hrC
      | some s0 => exact hpref_last s0 hgl
    obtain ⟨prev_dp, hprev_dp, hprev_le⟩ := ih s pref hs_valid
    have hsub : ferrersVol h P 0 pref + h i * P r - h i * P r = ferrersVol h P 0 pref :=
      Nat.add_sub_cancel _ _
    have hvol_le : h i * P r ≤ ferrersVol h P 0 pref + h i * P r := Nat.le_add_left _ _
    have hprev_dp' : ferrersDP C h c P Q i s (ferrersVol h P 0 pref + h i * P r - h i * P r) = some prev_dp := by
      rw [hsub]; exact hprev_dp
    obtain ⟨best_prev, hbest, hbest_le⟩ := suffixMin_le_of_mem (f := fun s => ferrersDP C h c P Q i s (ferrersVol h P 0 pref + h i * P r - h i * P r)) hsC hrs hprev_dp'
    refine ⟨c i * Q r + best_prev, ?_, ?_⟩
    · rw [hsub] at hbest
      simp only [ferrersDP, hrC, hvol_le, and_self, ↓reduceIte, hsub, hbest]
    · omega

/-- **§6 DP Realizability Soundness**: Every finite entry `ferrersDP C h c P Q i r_last v = some cost_dp`
    is attained by an actual valid `i`-row Ferrers shape of exact volume `v` and exact cost `cost_dp`. -/
theorem ferrersDP_exists_shape (C : Nat) (h c P Q : Nat → Nat) :
    ∀ (i r_last v cost_dp : Nat),
      ferrersDP C h c P Q i r_last v = some cost_dp →
      ∃ rows : List Nat, ValidShapeLast C i r_last rows ∧
        ferrersVol h P 0 rows = v ∧ ferrersCost c Q 0 rows = cost_dp := by
  intro i
  induction i with
  | zero =>
    intro r_last v cost_dp hdp
    simp only [ferrersDP] at hdp
    by_cases hc : r_last = C ∧ v = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, Option.some.injEq] at hdp
      exact ⟨[], ⟨rfl, trivial, hc.1⟩, hc.2.symm, hdp⟩
    · simp [hc] at hdp
  | succ i ih =>
    intro r_last v cost_dp hdp
    simp only [ferrersDP] at hdp
    by_cases hcond : r_last ≤ C ∧ h i * P r_last ≤ v
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hdp
      cases hsuf : suffixMin C (fun s => ferrersDP C h c P Q i s (v - h i * P r_last)) r_last with
      | none => simp [hsuf] at hdp
      | some prev =>
        rw [hsuf] at hdp
        have hcost_eq : c i * Q r_last + prev = cost_dp := Option.some.inj hdp
        obtain ⟨s, hrs, hsC, hprev_dp⟩ := suffixMin_exists_mem hsuf
        obtain ⟨pref, ⟨hlen, hF_pref, hlast_pref⟩, hvol_pref, hcost_pref⟩ := ih s (v - h i * P r_last) prev hprev_dp
        refine ⟨pref ++ [r_last], ?_, ?_, ?_⟩
        · refine ⟨by simp [hlen], isFerrers_append_one hF_pref hcond.1 ?_, ?_⟩
          · intro s0 hs0
            rw [hs0] at hlast_pref
            rw [hlast_pref]; exact hrs
          · rw [getLast?_append_one]
        · rw [ferrersVol_append_one, Nat.zero_add, hlen, hvol_pref]
          omega
        · rw [ferrersCost_append_one, Nat.zero_add, hlen, hcost_pref]
          omega
    · simp [hcond] at hdp

/-! ### Part 4: §6 Exact-Volume Additive Approximation Guarantee -/

/-- Rounded integer row cost `⌊ R * t * rowCost / N ⌋` for precision parameter `t ≥ 1`. -/
def roundCost (R t N x : Nat) : Nat :=
  (R * t * x) / N

theorem roundCost_bounds {R t N : Nat} (hN : 0 < N) (x : Nat) :
    roundCost R t N x * N ≤ R * t * x ∧ R * t * x < (roundCost R t N x + 1) * N := by
  unfold roundCost
  have h1 : (R * t * x) / N * N ≤ R * t * x := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le (R * t * x) N
  have h2 : R * t * x < ((R * t * x) / N + 1) * N := by
    have hmod := Nat.div_add_mod (R * t * x) N
    have hlt := Nat.mod_lt (R * t * x) hN
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((R * t * x) / N) N]
    omega
  exact ⟨h1, h2⟩

/-- **§6 Exact-Volume Additive Approximation Theorem (`paper.tex` §6, `mixed-profile.md`)**:
    Given `R ≥ 1` rows, total vertex count `N ≥ 1`, precision `t ≥ 1`, an exact optimal shape
    with row costs `optRow : Fin R → Nat`, and a rounded-optimal feasible shape with row costs
    `appRow : Fin R → Nat` satisfying `∑_i roundCost(appRow i) ≤ ∑_i roundCost(optRow i)`,
    the actual cost satisfies `t * cost(app) < t * cost(opt) + N` (i.e. `cost(app) < OPT + N/t`). -/
theorem approx_shape_additive_guarantee {R t N : Nat}
    (hR : 0 < R) (hN : 0 < N)
    (optRow appRow : Fin R → Nat)
    (hround : fsumNat (fun i => roundCost R t N (appRow i)) ≤
              fsumNat (fun i => roundCost R t N (optRow i))) :
    t * fsumNat appRow < t * fsumNat optRow + N := by
  -- Multiply by R * N:
  -- R * t * sum(appRow) < (sum(round(appRow)) + R) * N
  --                     ≤ (sum(round(optRow)) + R) * N
  --                     = sum(round(optRow)) * N + R * N
  --                     ≤ R * t * sum(optRow) + R * N
  -- Divide by R > 0 to get t * sum(appRow) < t * sum(optRow) + N!
  have hsum_app_lt :
      R * t * fsumNat appRow < (fsumNat (fun i => roundCost R t N (appRow i)) + R) * N := by
    rw [← fsumNat_mul_left, Nat.add_mul, ← fsumNat_mul_right]
    have hR_sum : R * N = fsumNat (fun (_ : Fin R) => N) := by
      unfold fsumNat
      have haux : ∀ (L : List (Fin R)), L.foldr (fun _ acc => N + acc) 0 = L.length * N := by
        intro L; induction L with
        | nil => simp
        | cons _ as ih => simp [ih, Nat.add_mul, Nat.add_comm]
      simpa using (haux (List.finRange R)).symm
    rw [hR_sum, ← fsumNat_add]
    -- Need strict inequality across a nonempty Fin R (since R > 0)
    have hstrict : ∀ (L : List (Fin R)), L ≠ [] →
        (∀ i ∈ L, R * t * appRow i < roundCost R t N (appRow i) * N + N) →
        L.foldr (fun i acc => R * t * appRow i + acc) 0 <
        L.foldr (fun i acc => (roundCost R t N (appRow i) * N + N) + acc) 0 := by
      intro L hne hlt
      induction L with
      | nil => contradiction
      | cons a as ih =>
        simp only [List.foldr_cons]
        have ha := hlt a (List.mem_cons_self ..)
        cases as with
        | nil => simp; exact ha
        | cons b bs =>
          have htail := ih (by simp) (fun x hx => hlt x (List.mem_cons_of_mem a hx))
          omega
    apply hstrict (List.finRange R)
    · intro hempty
      have hlen := congrArg List.length hempty
      simp at hlen; omega
    · intro i _
      have hb := (roundCost_bounds (R := R) (t := t) hN (appRow i)).2
      rw [Nat.add_mul, Nat.one_mul] at hb
      exact hb
  have hsum_opt_ge :
      fsumNat (fun i => roundCost R t N (optRow i)) * N ≤ R * t * fsumNat optRow := by
    rw [← fsumNat_mul_right, ← fsumNat_mul_left]
    apply fsumNat_le
    intro i
    exact (roundCost_bounds (R := R) (t := t) hN (optRow i)).1
  have hmid : (fsumNat (fun i => roundCost R t N (appRow i)) + R) * N ≤
      R * t * fsumNat optRow + R * N := by
    have hstep1 : (fsumNat (fun i => roundCost R t N (appRow i)) + R) * N ≤
        (fsumNat (fun i => roundCost R t N (optRow i)) + R) * N :=
      Nat.mul_le_mul_right N (Nat.add_le_add_right hround R)
    rw [Nat.add_mul]
    rw [Nat.add_mul, Nat.add_mul] at hstep1
    exact Nat.le_trans hstep1 (Nat.add_le_add_right hsum_opt_ge (R * N))
  have hcombined : R * (t * fsumNat appRow) < R * (t * fsumNat optRow + N) := by
    have h1 : R * (t * fsumNat appRow) = R * t * fsumNat appRow := (Nat.mul_assoc R t _).symm
    have h2 : R * (t * fsumNat optRow + N) = R * t * fsumNat optRow + R * N := by
      rw [Nat.mul_add, Nat.mul_assoc]
    rw [h1, h2]
    exact Nat.lt_of_lt_of_le hsum_app_lt hmid
  exact Nat.lt_of_mul_lt_mul_left hcombined

/-! ### Part 5: §6 Concrete Mixed-Regime Witness `K_{2,1}^3 × K_3` (`N = 81, k = 49`) -/

/-- The 8 sorted `H`-masks for `K_{2,1}^3` (`a = 2, b = 1` on each of 3 heavy factors):
    volume weights `h = [8, 4, 4, 4, 2, 2, 2, 1]` and cost weights `c = [1, 2, 2, 2, 4, 4, 4, 8]`.
    The light factor `K_3` has `a = 1, b = 2`, so prefix volumes `P = [0, 1, 3]` and
    prefix costs `Q = [0, 2, 3]`. -/
def exH : Nat → Nat
  | 0 => 8 | 1 => 4 | 2 => 4 | 3 => 4 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 1 | _ => 0

def exC : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 4 | 6 => 4 | 7 => 8 | _ => 0

def exP : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | _ => 0

def exQ : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | _ => 0

/-- **§6 Concrete Mixed-Regime Witness (`K_{2,1}^3 × K_3`, `N = 81, k = 49`)**:
    1. Total vertex count is `81` (`∑ h_i · P(2) = 27 · 3 = 81`);
    2. The Ferrers shape `(2, 2, 2, 1, 0, 0, 0, 0)` is valid (`C = 2`), has exact volume `52 ≥ 49`,
       and exact open-neighborhood cost `19`;
    3. The descending-bias lexicographic prefix `(2, 2, 2, 0, 1, 0, 0, 0)` / `(2, 2, 1, 1, 1, 0, 0, 0)`
       with cost `23` is strictly beaten (`19 < 23`). -/
theorem mixed_witness_K21_cube_K3 :
    let shape := [2, 2, 2, 1, 0, 0, 0, 0]
    let fullShape := [2, 2, 2, 2, 2, 2, 2, 2]
    ferrersVol exH exP 0 fullShape = 81 ∧
    IsFerrers 2 shape ∧
    ferrersVol exH exP 0 shape = 52 ∧
    49 ≤ ferrersVol exH exP 0 shape ∧
    ferrersCost exC exQ 0 shape = 19 ∧
    ferrersCost exC exQ 0 shape < 23 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  simp [IsFerrers]

end ExactValuesAndProfile
end AlonDefant

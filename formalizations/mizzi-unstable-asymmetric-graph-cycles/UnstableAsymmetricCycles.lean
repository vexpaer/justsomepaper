/-
# Proof of Mizzi's Unstable Asymmetric Graph Cycle Conjecture

This file provides a complete, self-contained, zero-`sorry`, pure Lean 4 (v4.36.0)
formalization—with no Mathlib dependency—of the Unstable Asymmetric Graph Cycle
Conjecture from Russell Mizzi, "Lifting and Folding: A Framework for Unstable
Graphs and TF-Cousins" (arXiv:2603.27559v4 [math.CO], 16 November 2026,
Abstract and Section 7, p. 17):

  "Every unstable asymmetric graph likewise contains both C_k and C_{2k}
   for some odd k."

In fact, we prove the stronger vertex-disjoint version:
  1. `mizzi_conjecture_tf`: Every finite asymmetric simple graph admitting a
     nontrivial two-fold automorphism contains an odd simple cycle C_k (k ≥ 3)
     and a vertex-disjoint simple cycle C_{2k}.
  2. `mizzi_conjecture_cdc`: Every finite connected, asymmetric, unstable simple
     graph (i.e., with a nontrivial automorphism of its canonical double cover
     CDC(G) = G × K_2) contains an odd simple cycle C_k (k ≥ 3) and a
     vertex-disjoint simple cycle C_{2k}.
  3. `disconnected_necessity_T7_K1`: Sharpness showing that connectedness cannot
     be omitted in the CDC formulation—the 8-vertex forest T_7 ∪ K_1 is
     asymmetric, acyclic (contains no simple cycle of any length), and unstable.
-/

namespace UnstableAsymmetricCycles

/-! ## Section 1: Permutations on `Fin n`, Pigeonhole, and Finite Order -/

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

theorem ext {n : Nat} {α β : Perm n} (h : ∀ x, α.toFun x = β.toFun x) : α = β := by
  cases α with
  | mk f₁ g₁ hl₁ hr₁ =>
    cases β with
    | mk f₂ g₂ hl₂ hr₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      have hg : g₁ = g₂ := by
        funext x
        have h1 : f₁ (g₁ x) = f₁ (g₂ x) := by rw [hr₁, hr₂]
        have h2 := congrArg g₁ h1
        rw [hl₁, hl₁] at h2
        exact h2
      subst hg
      rfl

def id (n : Nat) : Perm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def comp {n : Nat} (α β : Perm n) : Perm n where
  toFun := fun x => α.toFun (β.toFun x)
  invFun := fun x => β.invFun (α.invFun x)
  left_inv := fun x => by simp [α.left_inv, β.left_inv]
  right_inv := fun x => by simp [α.right_inv, β.right_inv]

def inv {n : Nat} (α : Perm n) : Perm n where
  toFun := α.invFun
  invFun := α.toFun
  left_inv := α.right_inv
  right_inv := α.left_inv

def pow {n : Nat} (α : Perm n) : Nat → Perm n
  | 0 => Perm.id n
  | k + 1 => comp α (pow α k)

@[simp] theorem id_toFun {n : Nat} (x : Fin n) : (Perm.id n).toFun x = x := rfl
@[simp] theorem id_invFun {n : Nat} (x : Fin n) : (Perm.id n).invFun x = x := rfl
@[simp] theorem comp_toFun {n : Nat} (α β : Perm n) (x : Fin n) :
    (comp α β).toFun x = α.toFun (β.toFun x) := rfl
@[simp] theorem inv_toFun {n : Nat} (α : Perm n) (x : Fin n) :
    (inv α).toFun x = α.invFun x := rfl
@[simp] theorem inv_invFun {n : Nat} (α : Perm n) (x : Fin n) :
    (inv α).invFun x = α.toFun x := rfl

theorem toFun_inj {n : Nat} (α : Perm n) {x y : Fin n} (h : α.toFun x = α.toFun y) : x = y := by
  have := congrArg α.invFun h
  simpa [α.left_inv] using this

theorem comp_assoc {n : Nat} (α β γ : Perm n) : comp (comp α β) γ = comp α (comp β γ) :=
  Perm.ext (fun _ => rfl)

theorem id_comp {n : Nat} (α : Perm n) : comp (Perm.id n) α = α :=
  Perm.ext (fun _ => rfl)

theorem comp_id {n : Nat} (α : Perm n) : comp α (Perm.id n) = α :=
  Perm.ext (fun _ => rfl)

theorem inv_comp {n : Nat} (α : Perm n) : comp (inv α) α = Perm.id n :=
  Perm.ext (fun x => α.left_inv x)

theorem comp_inv {n : Nat} (α : Perm n) : comp α (inv α) = Perm.id n :=
  Perm.ext (fun x => α.right_inv x)

theorem inv_inv {n : Nat} (α : Perm n) : inv (inv α) = α :=
  Perm.ext (fun _ => rfl)

theorem inv_unique {n : Nat} {α β : Perm n} (h : comp α β = Perm.id n) : β = inv α := by
  calc
    β = comp (Perm.id n) β := (id_comp β).symm
    _ = comp (comp (inv α) α) β := by rw [inv_comp]
    _ = comp (inv α) (comp α β) := comp_assoc _ _ _
    _ = comp (inv α) (Perm.id n) := by rw [h]
    _ = inv α := comp_id _

@[simp] theorem pow_zero {n : Nat} (α : Perm n) : pow α 0 = Perm.id n := rfl
@[simp] theorem pow_succ {n : Nat} (α : Perm n) (k : Nat) :
    pow α (k + 1) = comp α (pow α k) := rfl

theorem pow_one {n : Nat} (α : Perm n) : pow α 1 = α := comp_id α

theorem pow_add {n : Nat} (α : Perm n) (a b : Nat) :
    pow α (a + b) = comp (pow α a) (pow α b) := by
  induction a with
  | zero => simp [id_comp]
  | succ a ih =>
    rw [Nat.succ_add, pow_succ, ih, pow_succ, comp_assoc]

theorem pow_mul {n : Nat} (α : Perm n) (a b : Nat) :
    pow α (a * b) = pow (pow α a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_add, ih, pow_succ]

theorem pow_comm {n : Nat} (α : Perm n) (a b : Nat) :
    comp (pow α a) (pow α b) = comp (pow α b) (pow α a) := by
  rw [← pow_add, Nat.add_comm, pow_add]

theorem pow_inv_comp {n : Nat} (α : Perm n) (k : Nat) :
    comp (pow (inv α) k) (pow α k) = Perm.id n := by
  induction k with
  | zero => simp [id_comp]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      comp (comp (inv α) (pow (inv α) k)) (comp α (pow α k))
          = comp (inv α) (comp (pow (inv α) k) (comp α (pow α k))) := comp_assoc _ _ _
      _ = comp (inv α) (comp (pow (inv α) k) (comp (pow α k) α)) := by
            have h := pow_comm α 1 k
            rw [pow_one] at h
            rw [h]
      _ = comp (inv α) (comp (comp (pow (inv α) k) (pow α k)) α) := by rw [comp_assoc]
      _ = comp (inv α) (comp (Perm.id n) α) := by rw [ih]
      _ = comp (inv α) α := by rw [id_comp]
      _ = Perm.id n := inv_comp α

theorem pow_inv_eq_inv_pow {n : Nat} (α : Perm n) (k : Nat) :
    pow (inv α) k = inv (pow α k) := by
  apply Perm.ext
  intro x
  have h := pow_inv_comp α k
  have h1 := congrArg (fun p => p.toFun ((inv (pow α k)).toFun x)) h
  simp only [comp_toFun, id_toFun, inv_toFun] at h1
  rw [(pow α k).right_inv] at h1
  exact h1

theorem pow_mod {n : Nat} {α : Perm n} {p : Nat} (hpow : pow α p = Perm.id n)
    (k : Nat) : pow α k = pow α (k % p) := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv => lhs; rw [hdiv]
  rw [pow_add, pow_mul, hpow]
  have hid : ∀ m, pow (Perm.id n) m = Perm.id n := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, id_comp]
  rw [hid, id_comp]

end Perm

/-! ### Well-Ordering on `Nat` (Pure Core Lean 4) -/

theorem exists_min_nat {P : Nat → Prop} (h : ∃ k, P k) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rcases h with ⟨k₀, hk₀⟩
  induction k₀ using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ j, j < n ∧ P j
    · rcases hlt with ⟨j, hjn, hj⟩
      exact ih j hjn hj
    · refine ⟨n, hk₀, fun k hk => ?_⟩
      exact Classical.byContradiction (fun hnot => hlt ⟨k, by omega, hk⟩)

noncomputable def minNat {P : Nat → Prop} (h : ∃ k, P k) : Nat :=
  Classical.choose (exists_min_nat h)

theorem minNat_spec {P : Nat → Prop} (h : ∃ k, P k) : P (minNat h) :=
  (Classical.choose_spec (exists_min_nat h)).1

theorem minNat_le {P : Nat → Prop} (h : ∃ k, P k) {k : Nat} (hk : P k) : minNat h ≤ k :=
  (Classical.choose_spec (exists_min_nat h)).2 k hk

theorem minNat_eq_of_iff {P Q : Nat → Prop} (hP : ∃ k, P k) (hQ : ∃ k, Q k)
    (hiff : ∀ k, P k ↔ Q k) : minNat hP = minNat hQ := by
  have h1 : minNat hP ≤ minNat hQ := minNat_le hP ((hiff _).mpr (minNat_spec hQ))
  have h2 : minNat hQ ≤ minNat hP := minNat_le hQ ((hiff _).mp (minNat_spec hP))
  omega

/-! ### Pigeonhole Principle and Finite Injection-Implies-Surjection -/

theorem pigeonhole_fin : ∀ {m : Nat} (f : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    by_cases hhit : ∃ k : Fin (m + 2), (f k).val = m
    · rcases hhit with ⟨k₀, hk₀⟩
      by_cases hhit2 : ∃ k₁ : Fin (m + 2), k₁ ≠ k₀ ∧ (f k₁).val = m
      · rcases hhit2 with ⟨k₁, hne, hk₁⟩
        exact ⟨k₁, k₀, hne, Fin.ext (by omega)⟩
      · let skip : Fin (m + 1) → Fin (m + 2) := fun i =>
          if i.val < k₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hskip_val : ∀ i : Fin (m + 1),
            (skip i).val = if i.val < k₀.val then i.val else i.val + 1 := by
          intro i; dsimp [skip]; split <;> rfl
        have hskip_ne : ∀ i : Fin (m + 1), skip i ≠ k₀ := by
          intro i heq
          have hv := congrArg Fin.val heq
          rw [hskip_val] at hv
          split at hv <;> omega
        have hskip_inj : ∀ i j : Fin (m + 1), skip i = skip j → i = j := by
          intro i j heq
          have hv := congrArg Fin.val heq
          rw [hskip_val, hskip_val] at hv
          split at hv <;> split at hv <;> (apply Fin.ext; omega)
        let g : Fin (m + 1) → Fin m := fun i =>
          ⟨(f (skip i)).val, by
            have hlt := (f (skip i)).isLt
            have hne : (f (skip i)).val ≠ m := fun heq => hhit2 ⟨skip i, hskip_ne i, heq⟩
            omega⟩
        rcases pigeonhole_fin g with ⟨i, j, hij, hfg⟩
        have hfgv : (g i).val = (g j).val := congrArg Fin.val hfg
        exact ⟨skip i, skip j, fun h => hij (hskip_inj i j h), Fin.ext hfgv⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        ⟨(f ⟨i.val, by omega⟩).val, by
          have hlt := (f ⟨i.val, by omega⟩).isLt
          have hne : (f ⟨i.val, by omega⟩).val ≠ m := fun heq => hhit ⟨⟨i.val, by omega⟩, heq⟩
          omega⟩
      rcases pigeonhole_fin g with ⟨i, j, hij, hfg⟩
      have hfgv : (g i).val = (g j).val := congrArg Fin.val hfg
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, Fin.ext hfgv⟩
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact hij (Fin.ext hv)

theorem inj_implies_surj_fin {M : Nat} (F : Fin M → Fin M)
    (hinj : ∀ a b, F a = F b → a = b) : ∀ y : Fin M, ∃ x : Fin M, F x = y := by
  intro y
  exact Classical.byContradiction fun hno => by
    let G : Fin (M + 1) → Fin M := fun i =>
      if h : i.val = 0 then y else F ⟨i.val - 1, by omega⟩
    rcases pigeonhole_fin G with ⟨a, b, hab, hGab⟩
    dsimp [G] at hGab
    split at hGab
    · rename_i ha0
      split at hGab
      · rename_i hb0
        exact hab (Fin.ext (by omega))
      · rename_i hb0
        exact hno ⟨⟨b.val - 1, by omega⟩, hGab.symm⟩
    · rename_i ha0
      split at hGab
      · rename_i hb0
        exact hno ⟨⟨a.val - 1, by omega⟩, hGab⟩
      · rename_i hb0
        have := hinj _ _ hGab
        have hval := congrArg Fin.val this
        dsimp at hval
        exact hab (Fin.ext (by omega))

theorem inj_implies_surj_sub_fin {M : Nat} {P : Fin M → Prop}
    (f : { x : Fin M // P x } → { x : Fin M // P x })
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ y : { x : Fin M // P x }, ∃ x : { x : Fin M // P x }, f x = y := by
  classical
  let F : Fin M → Fin M := fun x => if hx : P x then (f ⟨x, hx⟩).val else x
  have hFinj : ∀ a b, F a = F b → a = b := by
    intro a b hab
    dsimp [F] at hab
    by_cases ha : P a <;> by_cases hb : P b
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hsub : f ⟨a, ha⟩ = f ⟨b, hb⟩ := Subtype.ext hab
      exact congrArg Subtype.val (hinj _ _ hsub)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have : P b := hab ▸ (f ⟨a, ha⟩).property
      exact absurd this hb
    · simp only [ha, hb, ↓reduceDIte] at hab
      have : P a := hab.symm ▸ (f ⟨b, hb⟩).property
      exact absurd this ha
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact hab
  intro y
  rcases inj_implies_surj_fin F hFinj y.val with ⟨x, hx⟩
  by_cases hPx : P x
  · refine ⟨⟨x, hPx⟩, Subtype.ext ?_⟩
    simpa [F, hPx] using hx
  · have hxy : x = y.val := by simpa [F, hPx] using hx
    exact absurd (hxy ▸ y.property) hPx

/-- Helper bound: if `a < B` and `b < C`, then `a + B * b < B * C`. -/
theorem add_mul_lt_mul {a b B C : Nat} (ha : a < B) (hb : b < C) : a + B * b < B * C := by
  have h1 : b + 1 ≤ C := hb
  have h2 : B * (b + 1) ≤ B * C := Nat.mul_le_mul_left B h1
  rw [Nat.mul_succ, Nat.add_comm] at h2
  omega

/-- Base-`(n+1)` encoding of `Fin m → Fin n` into `Fin ((n + 1) ^ m)`. -/
def encodeFun (n : Nat) : ∀ (m : Nat), (Fin m → Fin n) → Fin ((n + 1) ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
    let tail := encodeFun n m (fun i => f ⟨i.val + 1, by omega⟩)
    let head := (f ⟨0, Nat.zero_lt_succ m⟩).val
    ⟨head + (n + 1) * tail.val, by
      have hlt := add_mul_lt_mul (Nat.lt_succ_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt) tail.isLt
      rw [Nat.pow_succ, Nat.mul_comm ((n + 1) ^ m) (n + 1)]
      exact hlt⟩

theorem encodeFun_inj (n : Nat) : ∀ (m : Nat) (f g : Fin m → Fin n),
    encodeFun n m f = encodeFun n m g → f = g
  | 0, f, g, _ => funext (fun i => Fin.elim0 i)
  | m + 1, f, g, heq => by
    have hval : (f ⟨0, Nat.zero_lt_succ m⟩).val +
        (n + 1) * (encodeFun n m (fun i => f ⟨i.val + 1, by omega⟩)).val =
      (g ⟨0, Nat.zero_lt_succ m⟩).val +
        (n + 1) * (encodeFun n m (fun i => g ⟨i.val + 1, by omega⟩)).val :=
      congrArg Fin.val heq
    have hltf : (f ⟨0, Nat.zero_lt_succ m⟩).val < n + 1 :=
      Nat.lt_succ_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt
    have hltg : (g ⟨0, Nat.zero_lt_succ m⟩).val < n + 1 :=
      Nat.lt_succ_of_lt (g ⟨0, Nat.zero_lt_succ m⟩).isLt
    have hdiv : (encodeFun n m (fun i => f ⟨i.val + 1, by omega⟩)).val =
        (encodeFun n m (fun i => g ⟨i.val + 1, by omega⟩)).val := by
      have h1 := congrArg (fun x => x / (n + 1)) hval
      rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_succ n),
          Nat.add_mul_div_left _ _ (Nat.zero_lt_succ n)] at h1
      have hd1 : (f ⟨0, Nat.zero_lt_succ m⟩).val / (n + 1) = 0 := Nat.div_eq_of_lt hltf
      have hd2 : (g ⟨0, Nat.zero_lt_succ m⟩).val / (n + 1) = 0 := Nat.div_eq_of_lt hltg
      rw [hd1, hd2, Nat.zero_add, Nat.zero_add] at h1
      exact h1
    have hhead : (f ⟨0, Nat.zero_lt_succ m⟩).val = (g ⟨0, Nat.zero_lt_succ m⟩).val := by
      rw [hdiv] at hval
      exact Nat.add_right_cancel hval
    have htail := encodeFun_inj n m _ _ (Fin.ext hdiv)
    funext i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact Fin.ext hhead
      | succ k => exact congrFun htail ⟨k, by omega⟩

/-- Encoding of `Perm n × Perm n` into `Fin (((n + 1) ^ n) * ((n + 1) ^ n))`. -/
def encodePermPair (n : Nat) (p : Perm n × Perm n) :
    Fin (((n + 1) ^ n) * ((n + 1) ^ n)) :=
  let a := encodeFun n n p.1.toFun
  let b := encodeFun n n p.2.toFun
  ⟨a.val + (n + 1) ^ n * b.val, add_mul_lt_mul a.isLt b.isLt⟩

theorem encodePermPair_inj (n : Nat) {p q : Perm n × Perm n}
    (h : encodePermPair n p = encodePermPair n q) : p = q := by
  have hval : (encodeFun n n p.1.toFun).val + (n + 1) ^ n * (encodeFun n n p.2.toFun).val =
      (encodeFun n n q.1.toFun).val + (n + 1) ^ n * (encodeFun n n q.2.toFun).val :=
    congrArg Fin.val h
  have hpos : (n + 1) ^ n > 0 := Nat.pow_pos (Nat.zero_lt_succ n)
  have hlt1 := (encodeFun n n p.1.toFun).isLt
  have hlt2 := (encodeFun n n q.1.toFun).isLt
  have hb : (encodeFun n n p.2.toFun).val = (encodeFun n n q.2.toFun).val := by
    have h1 := congrArg (fun x => x / (n + 1) ^ n) hval
    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2,
        Nat.zero_add, Nat.zero_add] at h1
    exact h1
  have ha : (encodeFun n n p.1.toFun).val = (encodeFun n n q.1.toFun).val := by
    rw [hb] at hval
    exact Nat.add_right_cancel hval
  have h1 := encodeFun_inj n n _ _ (Fin.ext ha)
  have h2 := encodeFun_inj n n _ _ (Fin.ext hb)
  cases p; cases q
  congr 1
  · exact Perm.ext (congrFun h1)
  · exact Perm.ext (congrFun h2)

theorem inj_implies_surj_permPair {n : Nat} {P : Perm n × Perm n → Prop}
    (f : { p : Perm n × Perm n // P p } → { p : Perm n × Perm n // P p })
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ y : { p : Perm n × Perm n // P p }, ∃ x : { p : Perm n × Perm n // P p }, f x = y := by
  classical
  let M := ((n + 1) ^ n) * ((n + 1) ^ n)
  let Q : Fin M → Prop := fun m => ∃ p : Perm n × Perm n, P p ∧ encodePermPair n p = m
  let lift : { m : Fin M // Q m } → { m : Fin M // Q m } := fun m =>
    let p := Classical.choose m.property
    let hp := Classical.choose_spec m.property
    let q := f ⟨p, hp.1⟩
    ⟨encodePermPair n q.val, ⟨q.val, q.property, rfl⟩⟩
  have hlift_inj : ∀ a b, lift a = lift b → a = b := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    dsimp [lift] at hval
    have hfeq : f ⟨Classical.choose a.property, (Classical.choose_spec a.property).1⟩ =
        f ⟨Classical.choose b.property, (Classical.choose_spec b.property).1⟩ :=
      Subtype.ext (encodePermPair_inj n hval)
    have hpeq : Classical.choose a.property = Classical.choose b.property :=
      congrArg Subtype.val (hinj _ _ hfeq)
    apply Subtype.ext
    rw [← (Classical.choose_spec a.property).2, ← (Classical.choose_spec b.property).2, hpeq]
  intro y
  rcases inj_implies_surj_sub_fin lift hlift_inj
    ⟨encodePermPair n y.val, ⟨y.val, y.property, rfl⟩⟩ with ⟨m, hm⟩
  let p := Classical.choose m.property
  let hp := Classical.choose_spec m.property
  refine ⟨⟨p, hp.1⟩, Subtype.ext ?_⟩
  have hval := congrArg Subtype.val hm
  dsimp [lift] at hval
  exact encodePermPair_inj n hval

/-- Factorial function for finite permutation order. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_pos (n : Nat) : fact n > 0 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.zero_lt_succ k) ih

theorem dvd_fact {d n : Nat} (hd : 1 ≤ d) (hle : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : d = k + 1
    · subst h
      exact ⟨fact k, rfl⟩
    · rcases ih (by omega) with ⟨q, hq⟩
      refine ⟨(k + 1) * q, ?_⟩
      dsimp [fact]
      rw [hq]
      ac_rfl

theorem perm_pow_fact_eq_id {n : Nat} (α : Perm n) : α.pow (fact n) = Perm.id n := by
  apply Perm.ext
  intro v
  let seq : Fin (n + 1) → Fin n := fun i => (α.pow i.val).toFun v
  rcases pigeonhole_fin seq with ⟨i, j, hij, hseq⟩
  have hle_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hfix : ∃ d, 1 ≤ d ∧ d ≤ n ∧ (α.pow d).toFun v = v := by
    rcases hle_or with hlt | hlt
    · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
      have hj : j.val = i.val + (j.val - i.val) := by omega
      have h1 : (α.pow i.val).toFun ((α.pow (j.val - i.val)).toFun v) = (α.pow i.val).toFun v := by
        rw [← Perm.comp_toFun, ← Perm.pow_add, ← hj]
        exact hseq.symm
      exact (α.pow i.val).toFun_inj h1
    · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
      have hi : i.val = j.val + (i.val - j.val) := by omega
      have h1 : (α.pow j.val).toFun ((α.pow (i.val - j.val)).toFun v) = (α.pow j.val).toFun v := by
        rw [← Perm.comp_toFun, ← Perm.pow_add, ← hi]
        exact hseq
      exact (α.pow j.val).toFun_inj h1
  rcases hfix with ⟨d, hd1, hdn, hdv⟩
  rcases dvd_fact hd1 hdn with ⟨q, hq⟩
  rw [hq, Perm.pow_mul]
  have hpow_fix : ∀ r, ((α.pow d).pow r).toFun v = v := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Perm.pow_succ, Perm.comp_toFun, ih, hdv]
  exact hpow_fix q

/-! ## Section 2: Simple Graphs, Walks, Simple Cycles, Connectedness & Bipartiteness -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

def SimpleCycle {n : Nat} (G : SimpleGraph n) (k : Nat) (c : Fin k → Fin n) : Prop :=
  ∃ (hk : k ≥ 3),
    (∀ i j : Fin k, c i = c j → i = j) ∧
    (∀ i : Fin k, G.adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))

def VertexDisjoint {n k₁ k₂ : Nat} (c₁ : Fin k₁ → Fin n) (c₂ : Fin k₂ → Fin n) : Prop :=
  ∀ (i : Fin k₁) (j : Fin k₂), c₁ i ≠ c₂ j

inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk G u u 0
  | cons {u v w : Fin n} {m : Nat} (h : G.adj u v) (p : Walk G v w m) : Walk G u w (m + 1)

theorem Walk.append {n : Nat} {G : SimpleGraph n} {u v w : Fin n} {m₁ m₂ : Nat}
    (p₁ : Walk G u v m₁) (p₂ : Walk G v w m₂) : Walk G u w (m₁ + m₂) := by
  induction p₁ with
  | nil _ => simpa using p₂
  | cons h p ih =>
    rw [Nat.succ_add]
    exact Walk.cons h (ih p₂)

theorem Walk.reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n} {m : Nat}
    (p : Walk G u v m) : Walk G v u m := by
  induction p with
  | nil x => exact Walk.nil x
  | @cons a b w m' h p ih =>
    exact Walk.append ih (Walk.cons (G.symm a b h) (Walk.nil a))

def Reachable {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  ∃ m, Walk G u v m

theorem Reachable.refl {n : Nat} (G : SimpleGraph n) (u : Fin n) : Reachable G u u :=
  ⟨0, Walk.nil u⟩

theorem Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n} (h : Reachable G u v) :
    Reachable G v u := by
  rcases h with ⟨m, p⟩
  exact ⟨m, p.reverse⟩

theorem Reachable.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h₁ : Reachable G u v) (h₂ : Reachable G v w) : Reachable G u w := by
  rcases h₁ with ⟨m₁, p₁⟩
  rcases h₂ with ⟨m₂, p₂⟩
  exact ⟨m₁ + m₂, p₁.append p₂⟩

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

def IsBipartite {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v, G.adj u v → col u ≠ col v

/-- Extract the `i`-th vertex along a walk of length `m` (as a function `Fin (m + 1) → Fin n`). -/
theorem walk_to_fun {n : Nat} {G : SimpleGraph n} {u v : Fin n} {m : Nat}
    (p : Walk G u v m) :
    ∃ f : Fin (m + 1) → Fin n,
      f ⟨0, Nat.zero_lt_succ m⟩ = u ∧
      f ⟨m, Nat.lt_succ_self m⟩ = v ∧
      ∀ (i : Nat) (hi : i < m),
        G.adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) := by
  induction p with
  | nil x =>
    refine ⟨fun _ => x, rfl, rfl, fun i hi => by omega⟩
  | @cons a b w m' hadj p' ih =>
    rcases ih with ⟨f', hf0, hfm, hfadj⟩
    let f : Fin (m' + 2) → Fin n := fun i =>
      if h : i.val = 0 then a else f' ⟨i.val - 1, by omega⟩
    refine ⟨f, rfl, ?_, ?_⟩
    · dsimp [f]
      exact hfm
    · intro i hi
      cases i with
      | zero =>
        change G.adj a (f' ⟨0, Nat.zero_lt_succ m'⟩)
        rw [hf0]
        exact hadj
      | succ k =>
        dsimp [f]
        exact hfadj k (by omega)

/-- Build a walk from a function `f` on `Fin (m + 1)`. -/
theorem fun_to_walk {n : Nat} {G : SimpleGraph n} :
    ∀ (m : Nat) (f : Fin (m + 1) → Fin n),
      (∀ (i : Nat) (hi : i < m), G.adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) →
      Walk G (f ⟨0, Nat.zero_lt_succ m⟩) (f ⟨m, Nat.lt_succ_self m⟩) m
  | 0, f, _ => Walk.nil (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f, hadj =>
    let f' : Fin (m + 1) → Fin n := fun i => f ⟨i.val + 1, by omega⟩
    have hadj' : ∀ (i : Nat) (hi : i < m), G.adj (f' ⟨i, by omega⟩) (f' ⟨i + 1, by omega⟩) :=
      fun i hi => hadj (i + 1) (by omega)
    Walk.cons (hadj 0 (Nat.zero_lt_succ m)) (fun_to_walk m f' hadj')

theorem not_bipartite_has_odd_closed_walk {n : Nat} (G : SimpleGraph n) (hnb : ¬ IsBipartite G) :
    ∃ u : Fin n, ∃ m : Nat, m % 2 = 1 ∧ Walk G u u m := by
  classical
  exact Classical.byContradiction fun hno => hnb <| by
    have hex : ∀ u : Fin n, ∃ k : Nat, ∃ hk : k < n, Reachable G ⟨k, hk⟩ u :=
      fun u => ⟨u.val, u.isLt, Reachable.refl G u⟩
    let root : Fin n → Fin n := fun u =>
      ⟨minNat (hex u), (minNat_spec (hex u)).1⟩
    have hroot_reach : ∀ u, Reachable G (root u) u := fun u =>
      (minNat_spec (hex u)).2
    have hroot_eq : ∀ u v, G.adj u v → root u = root v := by
      intro u v huv
      apply Fin.ext
      dsimp [root]
      apply minNat_eq_of_iff
      intro k
      constructor
      · rintro ⟨hk, hr⟩
        exact ⟨hk, hr.trans ⟨1, Walk.cons huv (Walk.nil v)⟩⟩
      · rintro ⟨hk, hr⟩
        exact ⟨hk, hr.trans ⟨1, Walk.cons (G.symm _ _ huv) (Walk.nil u)⟩⟩
    let col : Fin n → Bool := fun u =>
      decide (∃ m, m % 2 = 1 ∧ Walk G (root u) u m)
    refine ⟨col, ?_⟩
    intro u v huv hcol
    have hr : root u = root v := hroot_eq u v huv
    by_cases hu : ∃ m, m % 2 = 1 ∧ Walk G (root u) u m
    · have hv : ∃ m, m % 2 = 1 ∧ Walk G (root v) v m := by
        have h1 : col u = true := by simp [col, hu]
        rw [hcol] at h1
        simpa [col] using h1
      rcases hu with ⟨m₁, hm₁, p₁⟩
      rcases hv with ⟨m₂, hm₂, p₂⟩
      rw [← hr] at p₂
      have pclosed : Walk G (root u) (root u) (m₁ + (m₂ + 1)) :=
        p₁.append (Walk.cons huv p₂.reverse)
      exact hno ⟨root u, m₁ + (m₂ + 1), by omega, pclosed⟩
    · have hv : ¬ ∃ m, m % 2 = 1 ∧ Walk G (root v) v m := by
        have h1 : col u = false := by simp [col, hu]
        rw [hcol] at h1
        simpa [col] using h1
      rcases hroot_reach u with ⟨m₁, p₁⟩
      rcases hroot_reach v with ⟨m₂, p₂⟩
      have hm₁ : m₁ % 2 = 0 := Classical.byContradiction fun hodd => hu ⟨m₁, by omega, p₁⟩
      have hm₂ : m₂ % 2 = 0 := Classical.byContradiction fun hodd => hv ⟨m₂, by omega, p₂⟩
      rw [← hr] at p₂
      have pclosed : Walk G (root u) (root u) (m₁ + (m₂ + 1)) :=
        p₁.append (Walk.cons huv p₂.reverse)
      exact hno ⟨root u, m₁ + (m₂ + 1), by omega, pclosed⟩

theorem not_bipartite_has_odd_cycle {n : Nat} (G : SimpleGraph n) (hnb : ¬ IsBipartite G) :
    ∃ k : Nat, k ≥ 3 ∧ k % 2 = 1 ∧ ∃ c : Fin k → Fin n, SimpleCycle G k c := by
  classical
  have hex : ∃ m : Nat, m % 2 = 1 ∧ ∃ u : Fin n, Walk G u u m := by
    rcases not_bipartite_has_odd_closed_walk G hnb with ⟨u, m, hm, p⟩
    exact ⟨m, hm, u, p⟩
  let m := minNat hex
  have hm_spec : m % 2 = 1 ∧ ∃ u : Fin n, Walk G u u m := minNat_spec hex
  have hm_odd : m % 2 = 1 := hm_spec.1
  rcases hm_spec.2 with ⟨u, p⟩
  have hm_ge3 : m ≥ 3 := Classical.byContradiction fun hlt => by
    have hm1 : m = 1 := by omega
    rw [hm1] at p
    cases p with
    | cons hadj p0 =>
      cases p0 with
      | nil => exact G.loopless _ hadj
  rcases walk_to_fun p with ⟨f, hf0, hfm, hfadj⟩
  let c : Fin m → Fin n := fun i => f ⟨i.val, by omega⟩
  have hno_lt : ∀ i j : Fin m, i.val < j.val → c i ≠ c j := by
    intro i j hlt hcij
    let L₁ := j.val - i.val
    let L₂ := m - L₁
    have hL₁_def : L₁ = j.val - i.val := rfl
    have hL₂_def : L₂ = m - L₁ := rfl
    by_cases hodd1 : L₁ % 2 = 1
    · let g₁ : Fin (L₁ + 1) → Fin n := fun t => f ⟨i.val + t.val, by omega⟩
      have hg₁_adj : ∀ (t : Nat) (ht : t < L₁),
          G.adj (g₁ ⟨t, by omega⟩) (g₁ ⟨t + 1, by omega⟩) :=
        fun t ht => hfadj (i.val + t) (by omega)
      have pw1 := fun_to_walk L₁ g₁ hg₁_adj
      have hend : g₁ ⟨L₁, Nat.lt_succ_self L₁⟩ = g₁ ⟨0, Nat.zero_lt_succ L₁⟩ := by
        dsimp [g₁]
        have h1 : (⟨i.val + L₁, by omega⟩ : Fin (m + 1)) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp [L₁]; omega)
        rw [h1]
        exact hcij.symm
      rw [hend] at pw1
      have hle := minNat_le hex ⟨hodd1, g₁ ⟨0, Nat.zero_lt_succ L₁⟩, pw1⟩
      omega
    · have hodd2 : L₂ % 2 = 1 := by omega
      let g₂ : Fin (L₂ + 1) → Fin n := fun t =>
        if h : t.val ≤ m - j.val then f ⟨j.val + t.val, by omega⟩
        else f ⟨t.val - (m - j.val), by omega⟩
      have hg₂_adj : ∀ (t : Nat) (ht : t < L₂),
          G.adj (g₂ ⟨t, by omega⟩) (g₂ ⟨t + 1, by omega⟩) := by
        intro t ht
        dsimp [g₂]
        by_cases h1 : t < m - j.val
        · have h1a : t ≤ m - j.val := by omega
          have h1b : t + 1 ≤ m - j.val := by omega
          simp only [h1a, h1b, ↓reduceDIte]
          exact hfadj (j.val + t) (by omega)
        · by_cases h2 : t = m - j.val
          · have h2a : t ≤ m - j.val := by omega
            have h2b : ¬ (t + 1 ≤ m - j.val) := by omega
            simp only [h2a, h2b, ↓reduceDIte]
            have hjt : j.val + t = m := by omega
            have hsub1 : t + 1 - (m - j.val) = 1 := by omega
            have heq1 : (⟨j.val + t, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext hjt
            have heq2 : (⟨t + 1 - (m - j.val), by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
              Fin.ext hsub1
            rw [heq1, heq2, hfm, ← hf0]
            exact hfadj 0 (by omega)
          · have h3a : ¬ (t ≤ m - j.val) := by omega
            have h3b : ¬ (t + 1 ≤ m - j.val) := by omega
            simp only [h3a, h3b, ↓reduceDIte]
            have hsub : t + 1 - (m - j.val) = (t - (m - j.val)) + 1 := by omega
            have heq : (⟨t + 1 - (m - j.val), by omega⟩ : Fin (m + 1)) =
                ⟨(t - (m - j.val)) + 1, by omega⟩ := Fin.ext hsub
            rw [heq]
            exact hfadj (t - (m - j.val)) (by omega)
      have pw2 := fun_to_walk L₂ g₂ hg₂_adj
      have hstart : g₂ ⟨0, Nat.zero_lt_succ L₂⟩ = f ⟨j.val, by omega⟩ := by
        simp [g₂]
      have hend : g₂ ⟨L₂, Nat.lt_succ_self L₂⟩ = f ⟨j.val, by omega⟩ := by
        dsimp [g₂]
        by_cases hi0 : i.val = 0
        · have hle : L₂ ≤ m - j.val := by omega
          simp only [hle, ↓reduceDIte]
          have hjm : j.val + L₂ = m := by omega
          have heq : (⟨j.val + L₂, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext hjm
          rw [heq, hfm, ← hf0]
          have heqi : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨i.val, by omega⟩ :=
            Fin.ext hi0.symm
          rw [heqi]
          exact hcij
        · have hgt : ¬ (L₂ ≤ m - j.val) := by omega
          simp only [hgt, ↓reduceDIte]
          have hsub : L₂ - (m - j.val) = i.val := by omega
          have heq : (⟨L₂ - (m - j.val), by omega⟩ : Fin (m + 1)) = ⟨i.val, by omega⟩ :=
            Fin.ext hsub
          rw [heq]
          exact hcij
      rw [hstart, hend] at pw2
      have hle := minNat_le hex ⟨hodd2, f ⟨j.val, by omega⟩, pw2⟩
      omega
  refine ⟨m, hm_ge3, hm_odd, c, hm_ge3, ?_, ?_⟩
  · intro i j hcij
    exact Classical.byContradiction fun hij => by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · exact hno_lt i j hlt hcij
      · exact hno_lt j i (by omega) hcij.symm
  · intro i
    dsimp [c]
    have hlt_mod : (i.val + 1) % m < m := Nat.mod_lt _ (by omega)
    by_cases hlast : i.val + 1 < m
    · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlast
      have heq : (⟨(i.val + 1) % m, by omega⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext hmod
      rw [heq]
      exact hfadj i.val (by omega)
    · have him : i.val + 1 = m := by omega
      have hmod : (i.val + 1) % m = 0 := by rw [him, Nat.mod_self]
      have heq0 : (⟨(i.val + 1) % m, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ :=
        Fin.ext hmod
      rw [heq0, hf0, ← hfm]
      have heqm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext him.symm
      rw [heqm]
      exact hfadj i.val (by omega)

/-! ## Section 3: Automorphisms, Two-Fold Automorphisms, and Canonical Double Cover -/

def IsAut {n : Nat} (G : SimpleGraph n) (σ : Perm n) : Prop :=
  ∀ u v : Fin n, G.adj u v ↔ G.adj (σ.toFun u) (σ.toFun v)

def IsAsymmetric {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ σ : Perm n, IsAut G σ → σ = Perm.id n

def IsTFAut {n : Nat} (G : SimpleGraph n) (α β : Perm n) : Prop :=
  ∀ u v : Fin n, G.adj u v ↔ G.adj (α.toFun u) (β.toFun v)

theorem isTFAut_id {n : Nat} (G : SimpleGraph n) : IsTFAut G (Perm.id n) (Perm.id n) :=
  fun _ _ => Iff.rfl

theorem isTFAut_comp {n : Nat} {G : SimpleGraph n} {α₁ β₁ α₂ β₂ : Perm n}
    (h₁ : IsTFAut G α₁ β₁) (h₂ : IsTFAut G α₂ β₂) :
    IsTFAut G (Perm.comp α₁ α₂) (Perm.comp β₁ β₂) := fun u v =>
  (h₂ u v).trans (h₁ (α₂.toFun u) (β₂.toFun v))

theorem isTFAut_inv {n : Nat} {G : SimpleGraph n} {α β : Perm n}
    (h : IsTFAut G α β) : IsTFAut G (Perm.inv α) (Perm.inv β) := fun u v => by
  have h1 := h (α.invFun u) (β.invFun v)
  rw [α.right_inv, β.right_inv] at h1
  exact h1.symm

theorem isTFAut_swap {n : Nat} {G : SimpleGraph n} {α β : Perm n}
    (h : IsTFAut G α β) : IsTFAut G β α := fun u v => by
  constructor
  · intro huv
    exact G.symm _ _ ((h v u).mp (G.symm _ _ huv))
  · intro huv
    exact G.symm _ _ ((h v u).mpr (G.symm _ _ huv))

theorem isTFAut_pow {n : Nat} {G : SimpleGraph n} {α β : Perm n}
    (h : IsTFAut G α β) (k : Nat) : IsTFAut G (α.pow k) (β.pow k) := by
  induction k with
  | zero => exact isTFAut_id G
  | succ k ih => exact isTFAut_comp h ih

/-! ### Canonical Double Cover `CDC(G) = G × K_2` -/

def cdcAdj {n : Nat} (G : SimpleGraph n) (x y : Fin n × Bool) : Prop :=
  x.2 ≠ y.2 ∧ G.adj x.1 y.1

structure CDCAut {n : Nat} (G : SimpleGraph n) where
  toFun : Fin n × Bool → Fin n × Bool
  invFun : Fin n × Bool → Fin n × Bool
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_adj : ∀ x y, cdcAdj G x y ↔ cdcAdj G (toFun x) (toFun y)

def IsTrivialCDCAut {n : Nat} (G : SimpleGraph n) (ψ : CDCAut G) : Prop :=
  ∃ (σ : Perm n) (flip : Bool), IsAut G σ ∧
    ∀ (u : Fin n) (b : Bool), ψ.toFun (u, b) = (σ.toFun u, xor b flip)

def IsUnstable {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ ψ : CDCAut G, ¬ IsTrivialCDCAut G ψ

private theorem bool_ne_xor_not {a b c : Bool} (h : a ≠ xor b (!c)) : a = xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_xor_ne {a b c : Bool} (h : a ≠ b) : xor a c ≠ xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_xor_cancel {b f x : Bool} (h : xor x f = b) : x = xor b f := by
  cases b <;> cases f <;> cases x <;> simp_all

/-- Along a walk in `G`, a `CDCAut` preserves the relative `xor` with a 2-coloring. -/
theorem cdcAut_bipartite_walk_parity {n : Nat} {G : SimpleGraph n}
    (col : Fin n → Bool) (hcol : ∀ u v, G.adj u v → col u ≠ col v)
    (ψ : CDCAut G) (s : Bool) {u v : Fin n} {m : Nat} (p : Walk G u v m) :
    ((ψ.toFun (u, xor (col u) s)).2 == col (ψ.toFun (u, xor (col u) s)).1) =
    ((ψ.toFun (v, xor (col v) s)).2 == col (ψ.toFun (v, xor (col v) s)).1) := by
  induction p with
  | nil _ => rfl
  | @cons a b w m' hadj p' ih =>
    have hstep : cdcAdj G (a, xor (col a) s) (b, xor (col b) s) :=
      ⟨bool_xor_ne (hcol a b hadj), hadj⟩
    have hmap := (ψ.map_adj _ _).mp hstep
    have hne1 : (ψ.toFun (a, xor (col a) s)).2 ≠ (ψ.toFun (b, xor (col b) s)).2 := hmap.1
    have hne2 : col (ψ.toFun (a, xor (col a) s)).1 ≠ col (ψ.toFun (b, xor (col b) s)).1 :=
      hcol _ _ hmap.2
    have hloc : ((ψ.toFun (a, xor (col a) s)).2 == col (ψ.toFun (a, xor (col a) s)).1) =
        ((ψ.toFun (b, xor (col b) s)).2 == col (ψ.toFun (b, xor (col b) s)).1) := by
      cases h1 : (ψ.toFun (a, xor (col a) s)).2 <;>
      cases h2 : (ψ.toFun (b, xor (col b) s)).2 <;>
      cases h3 : col (ψ.toFun (a, xor (col a) s)).1 <;>
      cases h4 : col (ψ.toFun (b, xor (col b) s)).1 <;> simp_all
    exact hloc.trans ih

/-- Every connected, asymmetric, bipartite graph is stable. -/
theorem connected_asymmetric_bipartite_stable {n : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hasym : IsAsymmetric G) (hbip : IsBipartite G) :
    ¬ IsUnstable G := by
  rintro ⟨ψ, hnt⟩
  apply hnt
  cases n with
  | zero =>
    exact ⟨Perm.id 0, false, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  | succ m =>
    rcases hbip with ⟨col, hcol⟩
    let u₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let f₀ : Bool := xor (ψ.toFun (u₀, col u₀)).2 (col (ψ.toFun (u₀, col u₀)).1)
    have hsheet0 : ∀ u : Fin (m + 1),
        (ψ.toFun (u, col u)).2 = xor (col (ψ.toFun (u, col u)).1) f₀ := by
      intro u
      rcases hconn u₀ u with ⟨len, p⟩
      have hpar := cdcAut_bipartite_walk_parity col hcol ψ false p
      simp only [Bool.xor_false] at hpar
      dsimp [f₀]
      cases h1 : (ψ.toFun (u₀, col u₀)).2 <;>
      cases h2 : col (ψ.toFun (u₀, col u₀)).1 <;>
      cases h3 : (ψ.toFun (u, col u)).2 <;>
      cases h4 : col (ψ.toFun (u, col u)).1 <;> simp_all
    let g₀ : Fin (m + 1) → Fin (m + 1) := fun u => (ψ.toFun (u, col u)).1
    have hg₀_inj : ∀ a b, g₀ a = g₀ b → a = b := by
      intro a b hab
      have h2 : (ψ.toFun (a, col a)).2 = (ψ.toFun (b, col b)).2 := by
        rw [hsheet0 a, hsheet0 b]
        exact congrArg (fun x => xor (col x) f₀) hab
      have hpair : ψ.toFun (a, col a) = ψ.toFun (b, col b) := Prod.ext hab h2
      have hinv := congrArg ψ.invFun hpair
      rw [ψ.left_inv, ψ.left_inv] at hinv
      exact congrArg Prod.fst hinv
    have hg₀_inv : ∀ v, ∃ u, g₀ u = v := inj_implies_surj_fin g₀ hg₀_inj
    let σ₀ : Perm (m + 1) := {
      toFun := g₀
      invFun := fun v => Classical.choose (hg₀_inv v)
      left_inv := fun u => hg₀_inj _ _ (Classical.choose_spec (hg₀_inv (g₀ u)))
      right_inv := fun v => Classical.choose_spec (hg₀_inv v)
    }
    have hσ₀_aut : IsAut G σ₀ := by
      intro u v
      constructor
      · intro huv
        have h1 : cdcAdj G (u, col u) (v, col v) := ⟨hcol u v huv, huv⟩
        exact ((ψ.map_adj _ _).mp h1).2
      · intro huv
        have h1 : cdcAdj G (ψ.toFun (u, col u)) (ψ.toFun (v, col v)) := by
          refine ⟨?_, huv⟩
          rw [hsheet0 u, hsheet0 v]
          exact bool_xor_ne (hcol (g₀ u) (g₀ v) huv)
        exact ((ψ.map_adj _ _).mpr h1).2
    have hσ₀_id : σ₀ = Perm.id (m + 1) := hasym σ₀ hσ₀_aut
    have hψ0 : ∀ u, ψ.toFun (u, col u) = (u, xor (col u) f₀) := by
      intro u
      have h1 : (ψ.toFun (u, col u)).1 = u := congrArg (fun p => p.toFun u) hσ₀_id
      apply Prod.ext h1
      rw [hsheet0 u, h1]
    have hsheet1 : ∀ u : Fin (m + 1),
        (ψ.toFun (u, !col u)).2 = xor (col (ψ.toFun (u, !col u)).1) (!f₀) := by
      intro u
      exact Classical.byContradiction fun hne => by
        let v := (ψ.toFun (u, !col u)).1
        have heq2 : (ψ.toFun (u, !col u)).2 = xor (col v) f₀ := bool_ne_xor_not hne
        have hpair : ψ.toFun (u, !col u) = ψ.toFun (v, col v) := by
          rw [hψ0 v]
          exact Prod.ext rfl heq2
        have hinv := congrArg ψ.invFun hpair
        rw [ψ.left_inv, ψ.left_inv] at hinv
        have h1 : u = v := congrArg Prod.fst hinv
        have h2 : (!col u) = col v := congrArg Prod.snd hinv
        rw [h1] at h2
        cases hc : col v <;> simp_all
    let g₁ : Fin (m + 1) → Fin (m + 1) := fun u => (ψ.toFun (u, !col u)).1
    have hg₁_inj : ∀ a b, g₁ a = g₁ b → a = b := by
      intro a b hab
      have h2 : (ψ.toFun (a, !col a)).2 = (ψ.toFun (b, !col b)).2 := by
        rw [hsheet1 a, hsheet1 b]
        exact congrArg (fun x => xor (col x) (!f₀)) hab
      have hpair : ψ.toFun (a, !col a) = ψ.toFun (b, !col b) := Prod.ext hab h2
      have hinv := congrArg ψ.invFun hpair
      rw [ψ.left_inv, ψ.left_inv] at hinv
      exact congrArg Prod.fst hinv
    have hg₁_inv : ∀ v, ∃ u, g₁ u = v := inj_implies_surj_fin g₁ hg₁_inj
    let σ₁ : Perm (m + 1) := {
      toFun := g₁
      invFun := fun v => Classical.choose (hg₁_inv v)
      left_inv := fun u => hg₁_inj _ _ (Classical.choose_spec (hg₁_inv (g₁ u)))
      right_inv := fun v => Classical.choose_spec (hg₁_inv v)
    }
    have hσ₁_aut : IsAut G σ₁ := by
      intro u v
      constructor
      · intro huv
        have hne : (!col u) ≠ (!col v) := by
          have h := hcol u v huv
          cases ca : col u <;> cases cb : col v <;> simp_all
        have h1 : cdcAdj G (u, !col u) (v, !col v) := ⟨hne, huv⟩
        exact ((ψ.map_adj _ _).mp h1).2
      · intro huv
        have h1 : cdcAdj G (ψ.toFun (u, !col u)) (ψ.toFun (v, !col v)) := by
          refine ⟨?_, huv⟩
          rw [hsheet1 u, hsheet1 v]
          exact bool_xor_ne (hcol (g₁ u) (g₁ v) huv)
        exact ((ψ.map_adj _ _).mpr h1).2
    have hσ₁_id : σ₁ = Perm.id (m + 1) := hasym σ₁ hσ₁_aut
    have hψ1 : ∀ u, ψ.toFun (u, !col u) = (u, xor (!col u) f₀) := by
      intro u
      have h1 : (ψ.toFun (u, !col u)).1 = u := congrArg (fun p => p.toFun u) hσ₁_id
      apply Prod.ext h1
      rw [hsheet1 u, h1]
      cases col u <;> cases f₀ <;> rfl
    refine ⟨Perm.id (m + 1), f₀, fun _ _ => Iff.rfl, ?_⟩
    intro u b
    by_cases hb : b = col u
    · rw [hb]; exact hψ0 u
    · have hb' : b = !col u := by cases b <;> cases hc : col u <;> simp_all
      rw [hb']; exact hψ1 u

/-- Along a walk in `G` of length `len`, a `CDCAut` tracks the parity of the second coordinate. -/
theorem cdcAut_walk_second_coord {n : Nat} {G : SimpleGraph n} (ψ : CDCAut G)
    {u v : Fin n} {len : Nat} (p : Walk G u v len) (b : Bool) :
    (ψ.toFun (v, xor b (decide (len % 2 = 1)))).2 =
    xor (ψ.toFun (u, b)).2 (decide (len % 2 = 1)) := by
  induction p generalizing b with
  | nil _ => simp
  | @cons a x w m' hadj p' ih =>
    have hbne : b ≠ !b := by cases b <;> decide
    have hstep : cdcAdj G (a, b) (x, !b) := ⟨hbne, hadj⟩
    have hmap := (ψ.map_adj _ _).mp hstep
    have hmap_ne : (ψ.toFun (a, b)).2 ≠ (ψ.toFun (x, !b)).2 := hmap.1
    have hflip : (ψ.toFun (x, !b)).2 = !(ψ.toFun (a, b)).2 := by
      cases h1 : (ψ.toFun (a, b)).2 <;> cases h2 : (ψ.toFun (x, !b)).2 <;>
        simp_all
    have ih' := ih (!b)
    have h1 : xor (!b) (decide (m' % 2 = 1)) = xor b (decide ((m' + 1) % 2 = 1)) := by
      cases b <;> cases hm : m' % 2 with
      | zero =>
        have : (m' + 1) % 2 = 1 := by omega
        simp [this]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have : (m' + 1) % 2 = 0 := by omega
        simp [this]
    have h2 : xor (!(ψ.toFun (a, b)).2) (decide (m' % 2 = 1)) =
        xor (ψ.toFun (a, b)).2 (decide ((m' + 1) % 2 = 1)) := by
      cases (ψ.toFun (a, b)).2 <;> cases hm : m' % 2 with
      | zero =>
        have : (m' + 1) % 2 = 1 := by omega
        simp [this]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have : (m' + 1) % 2 = 0 := by omega
        simp [this]
    rw [h1, hflip, h2] at ih'
    exact ih'

/-- Every connected, asymmetric, unstable graph admits a nontrivial two-fold automorphism. -/
theorem connected_asymmetric_unstable_has_tfAut {n : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hasym : IsAsymmetric G) (hunst : IsUnstable G) :
    ∃ α β : Perm n, IsTFAut G α β ∧ α ≠ β := by
  have hnb : ¬ IsBipartite G := fun hbip =>
    connected_asymmetric_bipartite_stable G hconn hasym hbip hunst
  rcases not_bipartite_has_odd_closed_walk G hnb with ⟨w₀, m_odd, hm_odd, p_odd⟩
  rcases hunst with ⟨ψ, hnt⟩
  let flip : Bool := (ψ.toFun (w₀, false)).2
  have hcoord : ∀ (u : Fin n) (b : Bool), (ψ.toFun (u, b)).2 = xor b flip := by
    intro u b
    rcases hconn w₀ u with ⟨len, p⟩
    by_cases hpar : decide (len % 2 = 1) = b
    · have h := cdcAut_walk_second_coord ψ p false
      simp only [Bool.false_xor] at h
      rw [hpar] at h
      dsimp [flip]
      rw [h]
      cases b <;> cases (ψ.toFun (w₀, false)).2 <;> rfl
    · have p' : Walk G w₀ u (m_odd + len) := p_odd.append p
      have hpar' : decide ((m_odd + len) % 2 = 1) = b := by
        cases b <;> simp_all <;> omega
      have h := cdcAut_walk_second_coord ψ p' false
      simp only [Bool.false_xor] at h
      rw [hpar'] at h
      dsimp [flip]
      rw [h]
      cases b <;> cases (ψ.toFun (w₀, false)).2 <;> rfl
  have hinv_coord : ∀ (u : Fin n) (b : Bool), (ψ.invFun (u, b)).2 = xor b flip := by
    intro u b
    have h1 : (ψ.toFun (ψ.invFun (u, b))).2 = b := congrArg Prod.snd (ψ.right_inv (u, b))
    have h2 : (ψ.toFun (ψ.invFun (u, b))).2 = xor (ψ.invFun (u, b)).2 flip :=
      hcoord (ψ.invFun (u, b)).1 (ψ.invFun (u, b)).2
    exact bool_xor_cancel (h2.symm.trans h1)
  let α : Perm n := {
    toFun := fun u => (ψ.toFun (u, false)).1
    invFun := fun u => (ψ.invFun (u, flip)).1
    left_inv := fun u => by
      have h1 : ψ.toFun (u, false) = ((ψ.toFun (u, false)).1, flip) :=
        Prod.ext rfl (by simpa using hcoord u false)
      have h2 := congrArg (fun x => (ψ.invFun x).1) h1
      rw [ψ.left_inv] at h2
      exact h2.symm
    right_inv := fun u => by
      have h1 : ψ.invFun (u, flip) = ((ψ.invFun (u, flip)).1, false) :=
        Prod.ext rfl (by simpa using hinv_coord u flip)
      have h2 := congrArg (fun x => (ψ.toFun x).1) h1
      rw [ψ.right_inv] at h2
      exact h2.symm
  }
  let β : Perm n := {
    toFun := fun u => (ψ.toFun (u, true)).1
    invFun := fun u => (ψ.invFun (u, !flip)).1
    left_inv := fun u => by
      have h1 : ψ.toFun (u, true) = ((ψ.toFun (u, true)).1, !flip) :=
        Prod.ext rfl (by simpa using hcoord u true)
      have h2 := congrArg (fun x => (ψ.invFun x).1) h1
      rw [ψ.left_inv] at h2
      exact h2.symm
    right_inv := fun u => by
      have hsnd : (ψ.invFun (u, !flip)).2 = true := by
        rw [hinv_coord u (!flip)]
        cases flip <;> rfl
      have h1 : ψ.invFun (u, !flip) = ((ψ.invFun (u, !flip)).1, true) := Prod.ext rfl hsnd
      have h2 := congrArg (fun x => (ψ.toFun x).1) h1
      rw [ψ.right_inv] at h2
      exact h2.symm
  }
  have htf : IsTFAut G α β := by
    intro u v
    constructor
    · intro huv
      have hft : false ≠ true := by decide
      have h1 : cdcAdj G (u, false) (v, true) := ⟨hft, huv⟩
      exact ((ψ.map_adj _ _).mp h1).2
    · intro huv
      have h1 : cdcAdj G (ψ.toFun (u, false)) (ψ.toFun (v, true)) := by
        refine ⟨?_, huv⟩
        rw [hcoord u false, hcoord v true]
        cases flip <;> decide
      exact ((ψ.map_adj _ _).mpr h1).2
  refine ⟨α, β, htf, ?_⟩
  intro heq
  apply hnt
  refine ⟨α, flip, ?_, ?_⟩
  · intro u v
    have := htf u v
    rwa [← heq] at this
  · intro u b
    cases b with
    | false =>
      exact Prod.ext rfl (hcoord u false)
    | true =>
      have h1 : (ψ.toFun (u, true)).1 = α.toFun u := by
        change β.toFun u = α.toFun u
        rw [heq]
      exact Prod.ext h1 (hcoord u true)

/-! ## Section 4: Fixed-Point-Free Involution & Odd Prime Order Element -/

/-- In an asymmetric graph, every two-fold automorphism satisfies `β = α⁻¹`. -/
theorem asymmetric_tfAut_inv {n : Nat} {G : SimpleGraph n}
    (hasym : IsAsymmetric G) {α β : Perm n} (htf : IsTFAut G α β) :
    β = Perm.inv α := by
  let P : Perm n × Perm n → Prop := fun p => IsTFAut G p.1 p.2
  let f : { p : Perm n × Perm n // P p } → { p : Perm n × Perm n // P p } :=
    fun p => ⟨(Perm.comp (Perm.inv p.val.1) p.val.2, Perm.comp (Perm.inv p.val.2) p.val.1),
      isTFAut_comp (isTFAut_inv p.property) (isTFAut_swap p.property)⟩
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h1 : Perm.comp (Perm.inv a.val.1) a.val.2 = Perm.comp (Perm.inv b.val.1) b.val.2 :=
      congrArg (fun x => x.val.1) hab
    have hσ_eq : Perm.comp b.val.1 (Perm.inv a.val.1) = Perm.comp b.val.2 (Perm.inv a.val.2) := by
      calc
        Perm.comp b.val.1 (Perm.inv a.val.1)
            = Perm.comp b.val.1 (Perm.comp (Perm.inv a.val.1) (Perm.id n)) := by rw [Perm.comp_id]
        _ = Perm.comp b.val.1 (Perm.comp (Perm.inv a.val.1) (Perm.comp a.val.2 (Perm.inv a.val.2))) := by
              rw [Perm.comp_inv]
        _ = Perm.comp b.val.1 (Perm.comp (Perm.comp (Perm.inv a.val.1) a.val.2) (Perm.inv a.val.2)) := by
              rw [Perm.comp_assoc]
        _ = Perm.comp b.val.1 (Perm.comp (Perm.comp (Perm.inv b.val.1) b.val.2) (Perm.inv a.val.2)) := by
              rw [h1]
        _ = Perm.comp (Perm.comp b.val.1 (Perm.inv b.val.1)) (Perm.comp b.val.2 (Perm.inv a.val.2)) := by
              rw [← Perm.comp_assoc, ← Perm.comp_assoc, Perm.comp_assoc]
        _ = Perm.comp (Perm.id n) (Perm.comp b.val.2 (Perm.inv a.val.2)) := by rw [Perm.comp_inv]
        _ = Perm.comp b.val.2 (Perm.inv a.val.2) := Perm.id_comp _
    let σ := Perm.comp b.val.1 (Perm.inv a.val.1)
    have hσ_tf : IsTFAut G σ σ := by
      have h := isTFAut_comp b.property (isTFAut_inv a.property)
      rwa [← hσ_eq] at h
    have hσ_id : σ = Perm.id n := hasym σ hσ_tf
    have ha1 : b.val.1 = a.val.1 := by
      calc
        b.val.1 = Perm.comp b.val.1 (Perm.id n) := (Perm.comp_id _).symm
        _ = Perm.comp b.val.1 (Perm.comp (Perm.inv a.val.1) a.val.1) := by rw [Perm.inv_comp]
        _ = Perm.comp σ a.val.1 := (Perm.comp_assoc _ _ _).symm
        _ = Perm.comp (Perm.id n) a.val.1 := by rw [hσ_id]
        _ = a.val.1 := Perm.id_comp _
    have ha2 : b.val.2 = a.val.2 := by
      have hσ2 : Perm.comp b.val.2 (Perm.inv a.val.2) = Perm.id n := by rw [← hσ_eq]; exact hσ_id
      calc
        b.val.2 = Perm.comp b.val.2 (Perm.id n) := (Perm.comp_id _).symm
        _ = Perm.comp b.val.2 (Perm.comp (Perm.inv a.val.2) a.val.2) := by rw [Perm.inv_comp]
        _ = Perm.comp (Perm.comp b.val.2 (Perm.inv a.val.2)) a.val.2 := (Perm.comp_assoc _ _ _).symm
        _ = Perm.comp (Perm.id n) a.val.2 := by rw [hσ2]
        _ = a.val.2 := Perm.id_comp _
    apply Subtype.ext
    exact Prod.ext ha1.symm ha2.symm
  rcases inj_implies_surj_permPair f hfinj ⟨(α, β), htf⟩ with ⟨⟨⟨α', β'⟩, h'⟩, hfeq⟩
  have hα : Perm.comp (Perm.inv α') β' = α := congrArg (fun x => x.val.1) hfeq
  have hβ : Perm.comp (Perm.inv β') α' = β := congrArg (fun x => x.val.2) hfeq
  apply Perm.inv_unique
  rw [← hα, ← hβ]
  calc
    Perm.comp (Perm.comp (Perm.inv α') β') (Perm.comp (Perm.inv β') α')
        = Perm.comp (Perm.inv α') (Perm.comp β' (Perm.comp (Perm.inv β') α')) := Perm.comp_assoc _ _ _
    _ = Perm.comp (Perm.inv α') (Perm.comp (Perm.comp β' (Perm.inv β')) α') := by rw [Perm.comp_assoc]
    _ = Perm.comp (Perm.inv α') (Perm.comp (Perm.id n) α') := by rw [Perm.comp_inv]
    _ = Perm.comp (Perm.inv α') α' := by rw [Perm.id_comp]
    _ = Perm.id n := Perm.inv_comp _

def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, 2 ≤ d → d ∣ p → d = p

/-- Existence of an odd prime `p ≥ 3` and `γ : Perm n` of exact order `p` with `IsTFAut G γ γ⁻¹`. -/
theorem exists_odd_prime_tfAut {n : Nat} {G : SimpleGraph n}
    (hasym : IsAsymmetric G) {α₀ β₀ : Perm n} (htf0 : IsTFAut G α₀ β₀) (hne0 : α₀ ≠ β₀) :
    ∃ (p : Nat) (γ : Perm n),
      IsPrimeNat p ∧ p ≥ 3 ∧ p % 2 = 1 ∧
      IsTFAut G γ (Perm.inv γ) ∧
      γ ≠ Perm.id n ∧
      γ.pow p = Perm.id n := by
  classical
  have hβ0 : β₀ = Perm.inv α₀ := asymmetric_tfAut_inv hasym htf0
  have hα0_ne : α₀ ≠ Perm.id n := by
    intro hid
    apply hne0
    rw [hβ0, hid]
    exact Perm.ext (fun _ => rfl)
  have hex_ord : ∃ d : Nat, d ≥ 1 ∧ α₀.pow d = Perm.id n :=
    ⟨fact n, fact_pos n, perm_pow_fact_eq_id α₀⟩
  let d := minNat hex_ord
  have hd_spec : d ≥ 1 ∧ α₀.pow d = Perm.id n := minNat_spec hex_ord
  have hd_ge2 : d ≥ 2 := Classical.byContradiction fun hlt => by
    have hd1 : d = 1 := by omega
    have := hd_spec.2
    rw [hd1, Perm.pow_one] at this
    exact hα0_ne this
  have hd_odd : d % 2 = 1 := Classical.byContradiction fun heven => by
    let q := d / 2
    have hq1 : 1 ≤ q := by omega
    have hqlt : q < d := by omega
    have h2q : q + q = d := by omega
    let δ := α₀.pow q
    have hδ_ne : δ ≠ Perm.id n := by
      intro hid
      have := minNat_le hex_ord ⟨hq1, hid⟩
      omega
    have hδ_tf : IsTFAut G δ (Perm.inv δ) := by
      have h1 := isTFAut_pow htf0 q
      rw [hβ0, Perm.pow_inv_eq_inv_pow] at h1
      exact h1
    have hδ_sq : Perm.comp δ δ = Perm.id n := by
      dsimp [δ]
      rw [← Perm.pow_add, h2q]
      exact hd_spec.2
    have hδ_inv : δ = Perm.inv δ := Perm.inv_unique hδ_sq
    rw [← hδ_inv] at hδ_tf
    exact hδ_ne (hasym δ hδ_tf)
  have hex_div : ∃ p : Nat, p ≥ 2 ∧ p ∣ d := ⟨d, hd_ge2, Nat.dvd_refl d⟩
  let p := minNat hex_div
  have hp_spec : p ≥ 2 ∧ p ∣ d := minNat_spec hex_div
  have hp_prime : IsPrimeNat p := by
    refine ⟨hp_spec.1, fun q hq2 hqp => ?_⟩
    have hqd : q ∣ d := Nat.dvd_trans hqp hp_spec.2
    have hple : p ≤ q := minNat_le hex_div ⟨hq2, hqd⟩
    have hqle : q ≤ p := Nat.le_of_dvd (by omega) hqp
    omega
  have hp_odd : p % 2 = 1 := Classical.byContradiction fun heven => by
    rcases hp_spec.2 with ⟨k, hk⟩
    have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases h2p with ⟨r, hr⟩
    have : d = 2 * (r * k) := by rw [hk, hr]; ac_rfl
    omega
  have hp_ge3 : p ≥ 3 := by omega
  rcases hp_spec.2 with ⟨q, hq⟩
  let γ := α₀.pow q
  have hq_pos : q ≥ 1 := Classical.byContradiction fun h0 => by
    have : q = 0 := by omega
    rw [this, Nat.mul_zero] at hq
    omega
  have hq_lt : q < d := by
    have : p * q = d := hq.symm
    have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp_spec.1
    omega
  have hγ_ne : γ ≠ Perm.id n := by
    intro hid
    have := minNat_le hex_ord ⟨hq_pos, hid⟩
    omega
  have hγ_pow : γ.pow p = Perm.id n := by
    dsimp [γ]
    rw [← Perm.pow_mul, Nat.mul_comm, ← hq]
    exact hd_spec.2
  have hγ_tf : IsTFAut G γ (Perm.inv γ) := by
    have h1 := isTFAut_pow htf0 q
    rw [hβ0, Perm.pow_inv_eq_inv_pow] at h1
    exact h1
  exact ⟨p, γ, hp_prime, hp_ge3, hp_odd, hγ_tf, hγ_ne, hγ_pow⟩

/-- If `γ` has prime order `p` and moves `u`, then `γ^r u` are pairwise distinct for `r < p`. -/
theorem prime_orbit_inj {n p : Nat} {γ : Perm n} (hp : IsPrimeNat p)
    (hpow : γ.pow p = Perm.id n) {u : Fin n} (hmoved : γ.toFun u ≠ u)
    {a b : Nat} (ha : a < p) (hb : b < p)
    (heq : (γ.pow a).toFun u = (γ.pow b).toFun u) : a = b := by
  classical
  have hno_lt : ∀ x y : Nat, x < y → y < p → (γ.pow x).toFun u ≠ (γ.pow y).toFun u := by
    intro x y hlt hyp hxy
    have hfix_sub : (γ.pow (y - x)).toFun u = u := by
      have hy_eq : y = x + (y - x) := by omega
      have h1 : (γ.pow x).toFun ((γ.pow (y - x)).toFun u) = (γ.pow x).toFun u := by
        rw [← Perm.comp_toFun, ← Perm.pow_add, ← hy_eq]
        exact hxy.symm
      exact (γ.pow x).toFun_inj h1
    have hex : ∃ s : Nat, s ≥ 1 ∧ (γ.pow s).toFun u = u := ⟨y - x, by omega, hfix_sub⟩
    let s₀ := minNat hex
    have hs₀ : s₀ ≥ 1 ∧ (γ.pow s₀).toFun u = u := minNat_spec hex
    have hs₀_le : s₀ ≤ y - x := minNat_le hex ⟨by omega, hfix_sub⟩
    have hs₀_ge2 : s₀ ≥ 2 := Classical.byContradiction fun h1 => by
      have : s₀ = 1 := by omega
      have h := hs₀.2
      rw [this, Perm.pow_one] at h
      exact hmoved h
    have hs₀_dvd : s₀ ∣ p := by
      have hdiv : p = s₀ * (p / s₀) + p % s₀ := (Nat.div_add_mod p s₀).symm
      have hrem_fix : (γ.pow (p % s₀)).toFun u = u := by
        have hfix_mul : ∀ q, (γ.pow (s₀ * q)).toFun u = u := by
          intro q
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, Nat.add_comm, Perm.pow_add, Perm.comp_toFun, ih, hs₀.2]
        have hp_u : (γ.pow p).toFun u = u := by rw [hpow]; rfl
        rw [hdiv, Perm.pow_add, Perm.comp_toFun] at hp_u
        have hcomm := congrArg (fun f => f.toFun u) (Perm.pow_comm γ (s₀ * (p / s₀)) (p % s₀))
        simp only [Perm.comp_toFun] at hcomm
        rw [hcomm, hfix_mul] at hp_u
        exact hp_u
      have hrem0 : p % s₀ = 0 := Classical.byContradiction fun hpos => by
        have := minNat_le hex ⟨by omega, hrem_fix⟩
        have hlt_rem : p % s₀ < s₀ := Nat.mod_lt p (by omega)
        omega
      exact Nat.dvd_of_mod_eq_zero hrem0
    have hs₀_eq : s₀ = p := hp.2 s₀ hs₀_ge2 hs₀_dvd
    omega
  exact Classical.byContradiction fun hne => by
    by_cases hlt : a < b
    · exact hno_lt a b hlt hb heq
    · exact hno_lt b a (by omega) ha heq.symm

/-! ## Section 5: Independent Orbits, Non-Bipartite Quotient Graph & Cycle Lifting -/

/-- Every `γ`-orbit is an independent set in `G`. -/
theorem orbit_independent {n p : Nat} {G : SimpleGraph n} {γ : Perm n}
    (hp_odd : p % 2 = 1)
    (htf : IsTFAut G γ (Perm.inv γ)) (hpow : γ.pow p = Perm.id n)
    (u : Fin n) (d : Nat) : ¬ G.adj u ((γ.pow d).toFun u) := by
  intro hadj
  let d' := d % p
  let t := if d' % 2 = 0 then d' / 2 else (d' + p) / 2
  have h2t : (2 * t) % p = d % p := by
    dsimp [t, d']
    by_cases hev : (d % p) % 2 = 0
    · simp only [hev, ↓reduceIte]
      have : 2 * ((d % p) / 2) = d % p := by omega
      rw [this, Nat.mod_mod]
    · simp only [hev, ↓reduceIte]
      have : 2 * ((d % p + p) / 2) = d % p + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
  have htf_t : IsTFAut G (γ.pow t) ((Perm.inv γ).pow t) := isTFAut_pow htf t
  have h1 : G.adj ((γ.pow t).toFun u) (((Perm.inv γ).pow t).toFun ((γ.pow d).toFun u)) :=
    (htf_t u ((γ.pow d).toFun u)).mp hadj
  have h2t_eq : (γ.pow (2 * t)).toFun u = (γ.pow d).toFun u := by
    rw [Perm.pow_mod hpow (2 * t), Perm.pow_mod hpow d, h2t]
  have hsame : ((Perm.inv γ).pow t).toFun ((γ.pow d).toFun u) = (γ.pow t).toFun u := by
    rw [← h2t_eq]
    have h2 : 2 * t = t + t := by omega
    rw [h2, Perm.pow_add, Perm.comp_toFun, ← Perm.comp_toFun, Perm.pow_inv_comp, Perm.id_toFun]
  rw [hsame] at h1
  exact G.loopless _ h1

/-- Canonical representative of the `γ`-orbit of `u` (minimum vertex index in the orbit). -/
noncomputable def rep {n p : Nat} (hp : p > 0) (γ : Perm n) (u : Fin n) : Fin n :=
  have hex : ∃ k : Nat, ∃ hk : k < n, ∃ r : Nat, r < p ∧ (γ.pow r).toFun u = ⟨k, hk⟩ :=
    ⟨u.val, u.isLt, 0, hp, rfl⟩
  ⟨minNat hex, (minNat_spec hex).1⟩

theorem rep_in_orbit {n p : Nat} (hp : p > 0) (γ : Perm n) (u : Fin n) :
    ∃ r : Nat, r < p ∧ (γ.pow r).toFun u = rep hp γ u := by
  have hex : ∃ k : Nat, ∃ hk : k < n, ∃ r : Nat, r < p ∧ (γ.pow r).toFun u = ⟨k, hk⟩ :=
    ⟨u.val, u.isLt, 0, hp, rfl⟩
  exact (minNat_spec hex).2

theorem rep_pow {n p : Nat} (hp : p > 0) {γ : Perm n} (hpow : γ.pow p = Perm.id n)
    (u : Fin n) (k : Nat) : rep hp γ ((γ.pow k).toFun u) = rep hp γ u := by
  apply Fin.ext
  dsimp [rep]
  apply minNat_eq_of_iff
  intro m
  constructor
  · rintro ⟨hm, r, _, hr⟩
    refine ⟨hm, (r + k) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← Perm.pow_mod hpow (r + k), Perm.pow_add, Perm.comp_toFun]
    exact hr
  · rintro ⟨hm, r, _, hr⟩
    refine ⟨hm, (r + (p - k % p)) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← Perm.pow_mod hpow, Perm.pow_add, Perm.comp_toFun]
    have h1 : Perm.comp (γ.pow (p - k % p)) (γ.pow k) = Perm.id n := by
      rw [Perm.pow_mod hpow k, ← Perm.pow_add]
      have hsum : p - k % p + k % p = p := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt k hp))
      rw [hsum, hpow]
    have h2 : (γ.pow (p - k % p)).toFun ((γ.pow k).toFun u) = u := by
      rw [← Perm.comp_toFun, h1, Perm.id_toFun]
    rw [h2]
    exact hr

theorem rep_inv {n p : Nat} (hp : p > 0) {γ : Perm n} (hpow : γ.pow p = Perm.id n)
    (u : Fin n) : rep hp γ (γ.invFun u) = rep hp γ u := by
  have h1 : γ.invFun u = (γ.pow (p - 1)).toFun u := by
    have hcomp : Perm.comp (γ.pow (p - 1)) γ = Perm.id n := by
      have : γ = γ.pow 1 := (Perm.pow_one γ).symm
      conv => lhs; arg 2; rw [this]
      rw [← Perm.pow_add]
      have hsum : p - 1 + 1 = p := Nat.sub_add_cancel hp
      rw [hsum, hpow]
    have := congrArg (fun f => f.toFun (γ.invFun u)) hcomp
    simp only [Perm.comp_toFun, Perm.id_toFun, γ.right_inv] at this
    exact this.symm
  rw [h1]
  exact rep_pow hp hpow u (p - 1)

theorem rep_idem {n p : Nat} (hp : p > 0) {γ : Perm n} (hpow : γ.pow p = Perm.id n)
    (u : Fin n) : rep hp γ (rep hp γ u) = rep hp γ u := by
  rcases rep_in_orbit hp γ u with ⟨r, _, hr⟩
  conv => lhs; arg 3; rw [← hr]
  exact rep_pow hp hpow u r

theorem moved_of_pow {n : Nat} (γ : Perm n) (u : Fin n) (k : Nat) :
    γ.toFun ((γ.pow k).toFun u) ≠ (γ.pow k).toFun u ↔ γ.toFun u ≠ u := by
  have hcomm : γ.toFun ((γ.pow k).toFun u) = (γ.pow k).toFun (γ.toFun u) := by
    have := congrArg (fun f => f.toFun u) (Perm.pow_comm γ 1 k)
    simpa [Perm.pow_one] using this
  rw [hcomm]
  constructor
  · intro h heq; exact h (congrArg (γ.pow k).toFun heq)
  · intro h heq; exact h ((γ.pow k).toFun_inj heq)

theorem moved_inv {n : Nat} (γ : Perm n) (u : Fin n) :
    γ.toFun (γ.invFun u) ≠ γ.invFun u ↔ γ.toFun u ≠ u := by
  rw [γ.right_inv]
  constructor
  · intro h heq
    apply h
    have := congrArg γ.invFun heq
    rw [γ.left_inv] at this
    exact this
  · intro h heq
    apply h
    have := congrArg γ.toFun heq
    rw [γ.right_inv] at this
    exact this

/-- Quotient graph `Q` on canonical representatives of non-trivial `γ`-orbits. -/
noncomputable def quotientGraph {n p : Nat} (hp : p > 0) (G : SimpleGraph n) (γ : Perm n)
    (htf : IsTFAut G γ (Perm.inv γ)) : SimpleGraph n where
  adj x y :=
    γ.toFun x ≠ x ∧ γ.toFun y ≠ y ∧
    rep hp γ x = x ∧ rep hp γ y = y ∧ x ≠ y ∧
    ∃ r : Nat, r < p ∧ G.adj x ((γ.pow r).toFun y)
  symm := by
    intro x y ⟨hmx, hmy, hrx, hry, hne, r, hrp, hadj⟩
    refine ⟨hmy, hmx, hry, hrx, Ne.symm hne, r, hrp, ?_⟩
    have htf_r : IsTFAut G (γ.pow r) ((Perm.inv γ).pow r) := isTFAut_pow htf r
    have h1 := (htf_r x ((γ.pow r).toFun y)).mp hadj
    rw [← Perm.comp_toFun, Perm.pow_inv_comp, Perm.id_toFun] at h1
    exact G.symm _ _ h1
  loopless := fun _ ⟨_, _, _, _, hne, _⟩ => hne rfl

/-- The quotient graph `Q` is non-bipartite whenever `G` is asymmetric. -/
theorem quotient_not_bipartite {n p : Nat} (hp : p > 0) (hp_odd : p % 2 = 1)
    {G : SimpleGraph n} (hasym : IsAsymmetric G) {γ : Perm n}
    (htf : IsTFAut G γ (Perm.inv γ)) (hpow : γ.pow p = Perm.id n) (hne : γ ≠ Perm.id n) :
    ¬ IsBipartite (quotientGraph hp G γ htf) := by
  classical
  rintro ⟨col, hcol⟩
  let σ_to : Fin n → Fin n := fun u =>
    if γ.toFun u ≠ u then
      if col (rep hp γ u) then γ.toFun u else γ.invFun u
    else u
  let σ_inv : Fin n → Fin n := fun u =>
    if γ.toFun u ≠ u then
      if col (rep hp γ u) then γ.invFun u else γ.toFun u
    else u
  have hleft : ∀ u, σ_inv (σ_to u) = u := by
    intro u
    dsimp [σ_to, σ_inv]
    split
    · rename_i hm
      split
      · rename_i hc
        have hm1 : γ.toFun (γ.toFun u) ≠ γ.toFun u := by
          have := (moved_of_pow γ u 1).mpr hm
          simpa [Perm.pow_one] using this
        have hr1 : rep hp γ (γ.toFun u) = rep hp γ u := by
          have := rep_pow hp hpow u 1
          simpa [Perm.pow_one] using this
        simp [hm1, hr1, hc, γ.left_inv]
      · rename_i hc
        have hr1 : rep hp γ (γ.invFun u) = rep hp γ u := rep_inv hp hpow u
        simp [hr1, hc, γ.right_inv]
        exact Eq.symm
    · simp
  have hright : ∀ u, σ_to (σ_inv u) = u := by
    intro u
    dsimp [σ_to, σ_inv]
    split
    · rename_i hm
      split
      · rename_i hc
        have hr1 : rep hp γ (γ.invFun u) = rep hp γ u := rep_inv hp hpow u
        simp [hr1, hc, γ.right_inv]
        exact Eq.symm
      · rename_i hc
        have hm1 : γ.toFun (γ.toFun u) ≠ γ.toFun u := by
          have := (moved_of_pow γ u 1).mpr hm
          simpa [Perm.pow_one] using this
        have hr1 : rep hp γ (γ.toFun u) = rep hp γ u := by
          have := rep_pow hp hpow u 1
          simpa [Perm.pow_one] using this
        simp [hm1, hr1, hc, γ.left_inv]
    · simp
  let σ : Perm n := ⟨σ_to, σ_inv, hleft, hright⟩
  have hpres : ∀ (c : Fin n → Bool),
      (∀ x y, (quotientGraph hp G γ htf).adj x y → c x ≠ c y) →
      ∀ u v, G.adj u v →
        G.adj (if γ.toFun u ≠ u then if c (rep hp γ u) then γ.toFun u else γ.invFun u else u)
              (if γ.toFun v ≠ v then if c (rep hp γ v) then γ.toFun v else γ.invFun v else v) := by
    intro c hc u v huv
    have htf_sw : IsTFAut G (Perm.inv γ) γ := isTFAut_swap htf
    by_cases hmu : γ.toFun u ≠ u <;> by_cases hmv : γ.toFun v ≠ v
    · simp [hmu, hmv]
      rcases rep_in_orbit hp γ u with ⟨a, hap, ha⟩
      rcases rep_in_orbit hp γ v with ⟨b, hbp, hb⟩
      have hrep_ne : rep hp γ u ≠ rep hp γ v := by
        intro heq
        have hu_eq : (γ.pow a).toFun u = (γ.pow b).toFun v := ha.trans (heq.trans hb.symm)
        have hv_eq : v = (γ.pow ((a + (p - b)) % p)).toFun u := by
          rw [← Perm.pow_mod hpow, Perm.pow_add, Perm.comp_toFun]
          have h1 : (γ.pow (p - b)).toFun ((γ.pow b).toFun v) = v := by
            rw [← Perm.comp_toFun, ← Perm.pow_add]
            have : p - b + b = p := Nat.sub_add_cancel (Nat.le_of_lt hbp)
            rw [this, hpow]; rfl
          rw [← h1]
          have hcomm := congrArg (fun f => f.toFun u) (Perm.pow_comm γ a (p - b))
          simp only [Perm.comp_toFun] at hcomm
          rw [hcomm, hu_eq]
        rw [hv_eq] at huv
        exact orbit_independent hp_odd htf hpow u _ huv
      have hQadj : (quotientGraph hp G γ htf).adj (rep hp γ u) (rep hp γ v) := by
        refine ⟨?_, ?_, rep_idem hp hpow u, rep_idem hp hpow v, hrep_ne, ?_⟩
        · rw [← ha]; exact (moved_of_pow γ u a).mpr hmu
        · rw [← hb]; exact (moved_of_pow γ v b).mpr hmv
        · have htf_a : IsTFAut G (γ.pow a) ((Perm.inv γ).pow a) := isTFAut_pow htf a
          have h1 := (htf_a u v).mp huv
          rw [ha] at h1
          have hinv_a : (Perm.inv γ).pow a = γ.pow (p - a) := by
            have hcomp : Perm.comp (γ.pow (p - a)) (γ.pow a) = Perm.id n := by
              rw [← Perm.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hap), hpow]
            rw [Perm.pow_inv_eq_inv_pow]
            exact (Perm.inv_unique (by rw [Perm.pow_comm]; exact hcomp)).symm
          have hv_rep : v = (γ.pow (p - b)).toFun (rep hp γ v) := by
            rw [← hb, ← Perm.comp_toFun, ← Perm.pow_add,
                Nat.sub_add_cancel (Nat.le_of_lt hbp), hpow]; rfl
          rw [hinv_a, hv_rep, ← Perm.comp_toFun, ← Perm.pow_add,
              Perm.pow_mod hpow] at h1
          exact ⟨((p - a) + (p - b)) % p, Nat.mod_lt _ hp, h1⟩
      have hcol_ne := hc _ _ hQadj
      cases hcu : c (rep hp γ u) <;> cases hcv : c (rep hp γ v)
      · exact absurd (hcu.trans hcv.symm) hcol_ne
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (htf_sw u v).mp huv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (htf u v).mp huv
      · exact absurd (hcu.trans hcv.symm) hcol_ne
    · simp [hmu, hmv]
      have hfv : γ.toFun v = v := Classical.byContradiction hmv
      have hfv_inv : γ.invFun v = v := by
        have := congrArg γ.invFun hfv
        rw [γ.left_inv] at this; exact this.symm
      cases c (rep hp γ u)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := (htf_sw u v).mp huv
        simpa [hfv] using h1
      · simp only [↓reduceIte]
        have h1 := (htf u v).mp huv
        simpa [hfv_inv] using h1
    · simp [hmu, hmv]
      have hfu : γ.toFun u = u := Classical.byContradiction hmu
      have hfu_inv : γ.invFun u = u := by
        have := congrArg γ.invFun hfu
        rw [γ.left_inv] at this; exact this.symm
      cases c (rep hp γ v)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := (htf u v).mp huv
        simpa [hfu] using h1
      · simp only [↓reduceIte]
        have h1 := (htf_sw u v).mp huv
        simpa [hfu_inv] using h1
    · simp [hmu, hmv, huv]
  have hσ_aut : IsAut G σ := by
    intro u v
    constructor
    · exact hpres col hcol u v
    · intro h
      have hcol_not : ∀ x y, (quotientGraph hp G γ htf).adj x y → (!col x) ≠ (!col y) := by
        intro x y hxy heq
        have hne_c := hcol x y hxy
        cases cx : col x <;> cases cy : col y <;> simp_all
      have h1 := hpres (fun x => !col x) hcol_not (σ.toFun u) (σ.toFun v) h
      have hinv_eq : ∀ w, (if γ.toFun w ≠ w then
          if !col (rep hp γ w) then γ.toFun w else γ.invFun w else w) = σ.invFun w := by
        intro w
        dsimp [σ, σ_inv]
        split
        · cases col (rep hp γ w) <;> rfl
        · rfl
      rw [hinv_eq, hinv_eq, σ.left_inv, σ.left_inv] at h1
      exact h1
  have hσ_id : σ = Perm.id n := hasym σ hσ_aut
  apply hne
  apply Perm.ext
  intro u
  exact Classical.byContradiction fun hmu => by
    dsimp [Perm.id] at hmu
    have h1 : σ.toFun u = u := congrArg (fun f => f.toFun u) hσ_id
    dsimp [σ, σ_to] at h1
    split at h1
    · split at h1
      · exact hmu h1
      · have := congrArg γ.toFun h1
        rw [γ.right_inv] at this
        exact hmu this.symm
    · exact absurd hmu (by assumption)

/-! ### Integer Shift Recurrence & Cycle Lifting -/

/-- Exact integer shift sequence along a cycle of length `k` with edge shifts `s : Fin k → Nat`. -/
def shiftSeq {k : Nat} (hk : k > 0) (s : Fin k → Nat) (a0 : Int) : Nat → Int
  | 0 => a0
  | t + 1 => (s ⟨t % k, Nat.mod_lt t hk⟩ : Int) - shiftSeq hk s a0 t

theorem shiftSeq_formula {k : Nat} (hk : k > 0) (s : Fin k → Nat) (a0 : Int) (t : Nat) :
    shiftSeq hk s a0 t = shiftSeq hk s 0 t + (-1 : Int) ^ t * a0 := by
  induction t with
  | zero => simp [shiftSeq]
  | succ t ih =>
    have hpow : (-1 : Int) ^ (t + 1) * a0 = -((-1 : Int) ^ t * a0) := by
      rw [Int.pow_succ, Int.mul_assoc, Int.neg_one_mul, Int.mul_neg]
    simp only [shiftSeq, ih, hpow]
    omega

theorem shiftSeq_add_k {k : Nat} (hk : k > 0) (s : Fin k → Nat) (a0 : Int) (t : Nat) :
    shiftSeq hk s a0 (t + k) = shiftSeq hk s (shiftSeq hk s a0 k) t := by
  induction t with
  | zero => simp [shiftSeq]
  | succ t ih =>
    have hsucc : t + 1 + k = (t + k) + 1 := by omega
    rw [hsucc]
    simp only [shiftSeq]
    have hmod : (t + k) % k = t % k := Nat.add_mod_right t k
    have hfin : (⟨(t + k) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t % k, Nat.mod_lt _ hk⟩ :=
      Fin.ext hmod
    rw [hfin, ih]

theorem neg_one_pow_odd {k : Nat} (hk : k % 2 = 1) : (-1 : Int) ^ k = -1 := by
  have h : k = 2 * (k / 2) + 1 := by omega
  rw [h, Int.pow_succ, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := by decide
  rw [hsq, Int.one_pow]
  decide

/-- Congruence helper: `a % m = b % m ↔ (a - b) % m = 0`. -/
theorem int_emod_eq_iff {a b m : Int} : a % m = b % m ↔ (a - b) % m = 0 := by
  constructor
  · intro h
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  · intro h
    have h1 : a = b + (a - b) := by omega
    conv => lhs; rw [h1]
    rw [Int.add_emod, h, Int.add_zero, Int.emod_emod]

/-- Arithmetic helper: if `a < b < 2 * k` and `a % k = b % k`, then `b = a + k`. -/
theorem eq_add_of_mod_eq_lt_two_mul {k a b : Nat} (hk : k > 0)
    (hb : b < 2 * k) (hlt : a < b) (hmod : a % k = b % k) : b = a + k := by
  have ha_div := Nat.div_add_mod a k
  have hb_div := Nat.div_add_mod b k
  have ha_q : a / k < 2 := by
    have : k * (a / k) ≤ a := by omega
    by_cases h : a / k ≥ 2
    · have : k * 2 ≤ k * (a / k) := Nat.mul_le_mul_left k h
      omega
    · omega
  have hb_q : b / k < 2 := by
    have : k * (b / k) ≤ b := by omega
    by_cases h : b / k ≥ 2
    · have : k * 2 ≤ k * (b / k) := Nat.mul_le_mul_left k h
      omega
    · omega
  have hcases_a : a / k = 0 ∨ a / k = 1 := by
    match a / k, ha_q with
    | 0, _ => left; rfl
    | 1, _ => right; rfl
    | _ + 2, h => omega
  have hcases_b : b / k = 0 ∨ b / k = 1 := by
    match b / k, hb_q with
    | 0, _ => left; rfl
    | 1, _ => right; rfl
    | _ + 2, h => omega
  rcases hcases_a with ha0 | ha1 <;> rcases hcases_b with hb0 | hb1
  · rw [ha0] at ha_div; rw [hb0] at hb_div; omega
  · rw [ha0] at ha_div; rw [hb1] at hb_div; omega
  · rw [ha1] at ha_div; rw [hb0] at hb_div; omega
  · rw [ha1] at ha_div; rw [hb1] at hb_div; omega

/-- Nonnegative residue of an `Int` modulo `p > 0` as a `Nat < p`. -/
def intModNat (a : Int) (p : Nat) : Nat :=
  Int.toNat (a % (p : Int))

theorem intModNat_lt (a : Int) {p : Nat} (hp : p > 0) : intModNat a p < p := by
  dsimp [intModNat]
  have h1 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have h2 : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
  omega

theorem intModNat_eq_iff {a b : Int} {p : Nat} (hp : p > 0) :
    intModNat a p = intModNat b p ↔ a % (p : Int) = b % (p : Int) := by
  dsimp [intModNat]
  have ha : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  constructor <;> intro h <;> omega

/-- Edge lifting along `γ` using `intModNat`: if `G.adj x (γ^s y)` and `a + b ≡ s (mod p)`,
then `G.adj (γ^(a mod p) x) (γ^(b mod p) y)`. -/
theorem lift_edge {n p : Nat} (hp : p > 0) {G : SimpleGraph n} {γ : Perm n}
    (htf : IsTFAut G γ (Perm.inv γ)) (hpow : γ.pow p = Perm.id n)
    {x y : Fin n} {s : Nat} (hadj : G.adj x ((γ.pow s).toFun y))
    {a b : Int} (hsum : (a + b) % (p : Int) = (s : Int) % (p : Int)) :
    G.adj ((γ.pow (intModNat a p)).toFun x) ((γ.pow (intModNat b p)).toFun y) := by
  let a' := intModNat a p
  let b' := intModNat b p
  have ha' : (a' : Int) = a % (p : Int) := by
    dsimp [a', intModNat]
    have h0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
    omega
  have hb' : (b' : Int) = b % (p : Int) := by
    dsimp [b', intModNat]
    have h0 : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
    omega
  have hmod_nat : (a' + b') % p = s % p := by
    have h1 : (((a' + b' : Nat) : Int)) % (p : Int) = (s : Int) % (p : Int) := by
      rw [Int.natCast_add, ha', hb', Int.add_emod, Int.emod_emod, Int.emod_emod,
          ← Int.add_emod, hsum]
    have h2 : (((a' + b' : Nat) : Int)) % (p : Int) = (((a' + b') % p : Nat) : Int) :=
      (Int.natCast_emod (a' + b') p).symm
    have h3 : (s : Int) % (p : Int) = ((s % p : Nat) : Int) := (Int.natCast_emod s p).symm
    rw [h2, h3] at h1
    omega
  have htf_a : IsTFAut G (γ.pow a') ((Perm.inv γ).pow a') := isTFAut_pow htf a'
  have h1 := (htf_a x ((γ.pow s).toFun y)).mp hadj
  have htarget : ((Perm.inv γ).pow a').toFun ((γ.pow s).toFun y) = (γ.pow b').toFun y := by
    apply (γ.pow a').toFun_inj
    have hcomp : Perm.comp (γ.pow a') ((Perm.inv γ).pow a') = Perm.id n := by
      rw [Perm.pow_inv_eq_inv_pow, Perm.comp_inv]
    rw [← Perm.comp_toFun, hcomp, Perm.id_toFun]
    rw [← Perm.comp_toFun, ← Perm.pow_add, Perm.pow_mod hpow (a' + b'), hmod_nat,
        ← Perm.pow_mod hpow s]
  rwa [htarget] at h1

/-! ## Section 6: Main Theorems & Sharpness Counterexample -/

/-- **Main Theorem (Two-Fold Automorphism Form, Strengthened)**:
Every finite asymmetric simple graph admitting a nontrivial two-fold automorphism
contains an odd simple cycle `C_k` (`k ≥ 3`) and a **vertex-disjoint** simple cycle `C_{2k}`. -/
theorem mizzi_conjecture_tf {n : Nat} (G : SimpleGraph n)
    (hasym : IsAsymmetric G) (htf_ex : ∃ α β : Perm n, IsTFAut G α β ∧ α ≠ β) :
    ∃ (k : Nat), k ≥ 3 ∧ k % 2 = 1 ∧
      ∃ (c₁ : Fin k → Fin n) (c₂ : Fin (2 * k) → Fin n),
        SimpleCycle G k c₁ ∧ SimpleCycle G (2 * k) c₂ ∧ VertexDisjoint c₁ c₂ := by
  classical
  rcases htf_ex with ⟨α₀, β₀, htf0, hne0⟩
  rcases exists_odd_prime_tfAut hasym htf0 hne0 with
    ⟨p, γ, hp_prime, hp_ge3, hp_odd, htf, hγ_ne, hpow⟩
  have hp_pos : p > 0 := by omega
  have hQ_nb := quotient_not_bipartite hp_pos hp_odd hasym htf hpow hγ_ne
  rcases not_bipartite_has_odd_cycle (quotientGraph hp_pos G γ htf) hQ_nb with
    ⟨k, hk_ge3, hk_odd, c, _, hc_inj, hc_adj⟩
  have hk_pos : k > 0 := by omega
  have hc_moved : ∀ j : Fin k, γ.toFun (c j) ≠ c j := fun j => (hc_adj j).1
  have hc_rep : ∀ j : Fin k, rep hp_pos γ (c j) = c j := fun j => (hc_adj j).2.2.1
  let s : Fin k → Nat := fun j => Classical.choose (hc_adj j).2.2.2.2.2
  have hs_adj : ∀ j : Fin k,
      G.adj (c j) ((γ.pow (s j)).toFun (c ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩)) :=
    fun j => (Classical.choose_spec (hc_adj j).2.2.2.2.2).2
  let S : Int := shiftSeq hk_pos s 0 k
  let S' : Nat := intModNat S p
  let i₀_nat : Nat := if S' % 2 = 0 then S' / 2 else (S' + p) / 2
  let i₀ : Int := (i₀_nat : Int)
  have h2i₀ : (2 * i₀) % (p : Int) = S % (p : Int) := by
    have hS'_eq : (S' : Int) = S % (p : Int) := by
      dsimp [S', intModNat]
      have h0 : 0 ≤ S % (p : Int) := Int.emod_nonneg S (by omega)
      omega
    dsimp [i₀, i₀_nat]
    by_cases hev : S' % 2 = 0
    · simp only [hev, ↓reduceIte]
      have h1 : 2 * ((S' / 2 : Nat) : Int) = (S' : Int) := by omega
      rw [h1, hS'_eq, Int.emod_emod]
    · simp only [hev, ↓reduceIte]
      have h1 : 2 * (((S' + p) / 2 : Nat) : Int) = (S' : Int) + (p : Int) := by omega
      rw [h1, Int.add_emod_right, hS'_eq, Int.emod_emod]
  have hneg_k : (-1 : Int) ^ k = -1 := neg_one_pow_odd hk_odd
  have hS_2i0 : (S - 2 * i₀) % (p : Int) = 0 := int_emod_eq_iff.mp h2i₀.symm
  have hseq_k_i0 : shiftSeq hk_pos s i₀ k % (p : Int) = i₀ % (p : Int) := by
    rw [shiftSeq_formula, hneg_k]
    apply int_emod_eq_iff.mpr
    have heq : (S + -1 * i₀) - i₀ = S - 2 * i₀ := by omega
    dsimp [S] at heq hS_2i0 ⊢
    rw [heq]
    exact hS_2i0
  let i₁ : Int := i₀ + 1
  have hseq_k_i1 : shiftSeq hk_pos s i₁ k % (p : Int) = (i₀ - 1) % (p : Int) := by
    rw [shiftSeq_formula, hneg_k]
    apply int_emod_eq_iff.mpr
    have heq : (S + -1 * i₁) - (i₀ - 1) = S - 2 * i₀ := by dsimp [i₁]; omega
    dsimp [S] at heq hS_2i0 ⊢
    rw [heq]
    exact hS_2i0
  have hseq_2k_i1 : shiftSeq hk_pos s i₁ (2 * k) = i₁ := by
    have h2k : 2 * k = k + k := by omega
    rw [h2k, shiftSeq_add_k, shiftSeq_formula hk_pos s (shiftSeq hk_pos s i₁ k) k,
        shiftSeq_formula hk_pos s i₁ k, hneg_k]
    omega
  let c₁ : Fin k → Fin n := fun j =>
    (γ.pow (intModNat (shiftSeq hk_pos s i₀ j.val) p)).toFun (c j)
  let c₂ : Fin (2 * k) → Fin n := fun t =>
    (γ.pow (intModNat (shiftSeq hk_pos s i₁ t.val) p)).toFun
      (c ⟨t.val % k, Nat.mod_lt t.val hk_pos⟩)
  have hrep_lift : ∀ (a : Nat) (j : Fin k), rep hp_pos γ ((γ.pow a).toFun (c j)) = c j := by
    intro a j
    rw [rep_pow hp_pos hpow, hc_rep j]
  have hneg1_cases : ∀ t : Nat, (-1 : Int) ^ t = 1 ∨ (-1 : Int) ^ t = -1 := by
    intro t
    induction t with
    | zero => left; rfl
    | succ m ih =>
      rw [Int.pow_succ]
      rcases ih with h | h <;> rw [h]
      · right; decide
      · left; decide
  have hdiff_mod : ∀ (a0 b0 : Int) (t : Nat),
      shiftSeq hk_pos s a0 t % (p : Int) = shiftSeq hk_pos s b0 t % (p : Int) →
      (a0 - b0) % (p : Int) = 0 := by
    intro a0 b0 t hmod
    rw [shiftSeq_formula hk_pos s a0 t, shiftSeq_formula hk_pos s b0 t] at hmod
    have hsub := int_emod_eq_iff.mp hmod
    rcases hneg1_cases t with h | h <;> rw [h] at hsub
    · have heq : (shiftSeq hk_pos s 0 t + 1 * a0) - (shiftSeq hk_pos s 0 t + 1 * b0) = a0 - b0 := by
        omega
      rwa [heq] at hsub
    · have heq : (shiftSeq hk_pos s 0 t + -1 * a0) - (shiftSeq hk_pos s 0 t + -1 * b0) = -(a0 - b0) := by
        omega
      rw [heq] at hsub
      have hneg0 : ∀ x : Int, (-x) % (p : Int) = 0 → x % (p : Int) = 0 := by
        intro x hx
        have h1 : x = 0 - (-x) := by omega
        rw [h1, Int.sub_emod, hx, Int.zero_emod, Int.sub_self, Int.zero_emod]
      exact hneg0 (a0 - b0) hsub
  refine ⟨k, hk_ge3, hk_odd, c₁, c₂, ?_, ?_, ?_⟩
  · -- SimpleCycle G k c₁
    refine ⟨hk_ge3, ?_, ?_⟩
    · intro j₁ j₂ heq
      have h1 := congrArg (rep hp_pos γ) heq
      dsimp [c₁] at h1
      rw [hrep_lift, hrep_lift] at h1
      exact hc_inj j₁ j₂ h1
    · intro j
      dsimp [c₁]
      by_cases hlast : j.val + 1 < k
      · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt hlast
        have hsum : (shiftSeq hk_pos s i₀ j.val + shiftSeq hk_pos s i₀ ((j.val + 1) % k)) % (p : Int) =
            (s j : Int) % (p : Int) := by
          rw [hmod]
          simp only [shiftSeq]
          have hjm : j.val % k = j.val := Nat.mod_eq_of_lt j.isLt
          have hfin : (⟨j.val % k, Nat.mod_lt j.val hk_pos⟩ : Fin k) = j := Fin.ext hjm
          rw [hfin]
          have : shiftSeq hk_pos s i₀ j.val + ((s j : Int) - shiftSeq hk_pos s i₀ j.val) = (s j : Int) := by omega
          rw [this]
        exact lift_edge hp_pos htf hpow (hs_adj j) hsum
      · have hjk : j.val + 1 = k := by omega
        have hmod : (j.val + 1) % k = 0 := by rw [hjk, Nat.mod_self]
        have hsum : (shiftSeq hk_pos s i₀ j.val + shiftSeq hk_pos s i₀ ((j.val + 1) % k)) % (p : Int) =
            (s j : Int) % (p : Int) := by
          rw [hmod]
          have h1 : shiftSeq hk_pos s i₀ 0 % (p : Int) = shiftSeq hk_pos s i₀ (j.val + 1) % (p : Int) := by
            rw [hjk]; simp only [shiftSeq]; exact hseq_k_i0.symm
          rw [Int.add_emod, h1, ← Int.add_emod]
          simp only [shiftSeq]
          have hjm : j.val % k = j.val := Nat.mod_eq_of_lt j.isLt
          have hfin : (⟨j.val % k, Nat.mod_lt j.val hk_pos⟩ : Fin k) = j := Fin.ext hjm
          rw [hfin]
          have : shiftSeq hk_pos s i₀ j.val + ((s j : Int) - shiftSeq hk_pos s i₀ j.val) = (s j : Int) := by omega
          rw [this]
        exact lift_edge hp_pos htf hpow (hs_adj j) hsum
  · -- SimpleCycle G (2 * k) c₂
    refine ⟨by omega, ?_, ?_⟩
    · have hno_lt : ∀ t₁ t₂ : Fin (2 * k), t₁.val < t₂.val → c₂ t₁ ≠ c₂ t₂ := by
        intro t₁ t₂ hlt heq
        have hrep_eq := congrArg (rep hp_pos γ) heq
        dsimp [c₂] at hrep_eq
        rw [hrep_lift, hrep_lift] at hrep_eq
        have hmod_eq : t₁.val % k = t₂.val % k :=
          congrArg Fin.val (hc_inj _ _ hrep_eq)
        have ht2_eq : t₂.val = t₁.val + k :=
          eq_add_of_mod_eq_lt_two_mul hk_pos t₂.isLt hlt hmod_eq
        dsimp [c₂] at heq
        have hfin_eq : (⟨t₂.val % k, Nat.mod_lt t₂.val hk_pos⟩ : Fin k) =
            ⟨t₁.val % k, Nat.mod_lt t₁.val hk_pos⟩ := Fin.ext hmod_eq.symm
        rw [hfin_eq] at heq
        have hshift_nat := prime_orbit_inj hp_prime hpow (hc_moved _)
          (intModNat_lt _ hp_pos) (intModNat_lt _ hp_pos) heq
        have hshift_mod := (intModNat_eq_iff hp_pos).mp hshift_nat
        rw [ht2_eq, shiftSeq_add_k] at hshift_mod
        have hmod2 : shiftSeq hk_pos s i₁ t₁.val % (p : Int) =
            shiftSeq hk_pos s (i₀ - 1) t₁.val % (p : Int) := by
          rw [hshift_mod, shiftSeq_formula hk_pos s (shiftSeq hk_pos s i₁ k) t₁.val,
              shiftSeq_formula hk_pos s (i₀ - 1) t₁.val]
          rw [Int.add_emod, Int.mul_emod, hseq_k_i1, ← Int.mul_emod, ← Int.add_emod]
        have hzero := hdiff_mod i₁ (i₀ - 1) t₁.val hmod2
        have h2 : i₁ - (i₀ - 1) = 2 := by dsimp [i₁]; omega
        rw [h2] at hzero
        have : (2 : Int) % (p : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      intro t₁ t₂ heq
      exact Classical.byContradiction fun hne => by
        have hval_ne : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
        by_cases hlt : t₁.val < t₂.val
        · exact hno_lt t₁ t₂ hlt heq
        · exact hno_lt t₂ t₁ (by omega) heq.symm
    · intro t
      dsimp [c₂]
      let j : Fin k := ⟨t.val % k, Nat.mod_lt t.val hk_pos⟩
      have hj_next : (⟨((t.val + 1) % (2 * k)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
          ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
        apply Fin.ext
        dsimp [j]
        by_cases hlast : t.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlast]
          rw [Nat.add_mod t.val 1 k, Nat.add_mod (t.val % k) 1 k, Nat.mod_mod]
        · have ht2k : t.val + 1 = 2 * k := by omega
          rw [ht2k, Nat.mod_self, Nat.zero_mod]
          have htk : t.val = (k - 1) + k := by omega
          have htmod : t.val % k = k - 1 := by
            rw [htk, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [htmod]
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_self]
      rw [hj_next]
      by_cases hlast : t.val + 1 < 2 * k
      · have hmod : (t.val + 1) % (2 * k) = t.val + 1 := Nat.mod_eq_of_lt hlast
        have hsum : (shiftSeq hk_pos s i₁ t.val + shiftSeq hk_pos s i₁ ((t.val + 1) % (2 * k))) % (p : Int) =
            (s j : Int) % (p : Int) := by
          rw [hmod]
          simp only [shiftSeq]
          have : shiftSeq hk_pos s i₁ t.val + ((s j : Int) - shiftSeq hk_pos s i₁ t.val) = (s j : Int) := by omega
          rw [this]
        exact lift_edge hp_pos htf hpow (hs_adj j) hsum
      · have ht2k : t.val + 1 = 2 * k := by omega
        have hmod : (t.val + 1) % (2 * k) = 0 := by rw [ht2k, Nat.mod_self]
        have hsum : (shiftSeq hk_pos s i₁ t.val + shiftSeq hk_pos s i₁ ((t.val + 1) % (2 * k))) % (p : Int) =
            (s j : Int) % (p : Int) := by
          rw [hmod]
          have h1 : shiftSeq hk_pos s i₁ 0 = shiftSeq hk_pos s i₁ (t.val + 1) := by
            rw [ht2k]; simp only [shiftSeq]; exact hseq_2k_i1.symm
          rw [h1]
          simp only [shiftSeq]
          have : shiftSeq hk_pos s i₁ t.val + ((s j : Int) - shiftSeq hk_pos s i₁ t.val) = (s j : Int) := by omega
          rw [this]
        exact lift_edge hp_pos htf hpow (hs_adj j) hsum
  · -- VertexDisjoint c₁ c₂
    intro j t heq
    have hrep_eq := congrArg (rep hp_pos γ) heq
    dsimp [c₁, c₂] at hrep_eq
    rw [hrep_lift, hrep_lift] at hrep_eq
    have hmod_eq : j.val = t.val % k := congrArg Fin.val (hc_inj _ _ hrep_eq)
    dsimp [c₁, c₂] at heq
    have hfin_eq : (⟨t.val % k, Nat.mod_lt t.val hk_pos⟩ : Fin k) = j := Fin.ext hmod_eq.symm
    rw [hfin_eq] at heq
    have hshift_nat := prime_orbit_inj hp_prime hpow (hc_moved j)
      (intModNat_lt _ hp_pos) (intModNat_lt _ hp_pos) heq
    have hshift_mod := (intModNat_eq_iff hp_pos).mp hshift_nat
    by_cases ht_lt : t.val < k
    · have ht_eq : t.val = j.val := by
        rw [hmod_eq, Nat.mod_eq_of_lt ht_lt]
      rw [ht_eq] at hshift_mod
      have hzero := hdiff_mod i₀ i₁ j.val hshift_mod
      have h1 : i₀ - i₁ = -1 := by dsimp [i₁]; omega
      rw [h1] at hzero
      have hmod_neg1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
        have hstep : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by omega
        rw [hstep, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have ht_eq : t.val = j.val + k := by
        have htk : t.val = (t.val - k) + k := by omega
        have htmod : t.val % k = t.val - k := by
          conv => lhs; rw [htk]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ht_eq, shiftSeq_add_k] at hshift_mod
      have hmod2 : shiftSeq hk_pos s i₀ j.val % (p : Int) =
          shiftSeq hk_pos s (i₀ - 1) j.val % (p : Int) := by
        rw [hshift_mod, shiftSeq_formula hk_pos s (shiftSeq hk_pos s i₁ k) j.val,
            shiftSeq_formula hk_pos s (i₀ - 1) j.val]
        rw [Int.add_emod, Int.mul_emod, hseq_k_i1, ← Int.mul_emod, ← Int.add_emod]
      have hzero := hdiff_mod i₀ (i₀ - 1) j.val hmod2
      have h1 : i₀ - (i₀ - 1) = 1 := by omega
      rw [h1] at hzero
      have : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      omega

/-- **Main Theorem (Canonical Double Cover Form, Strengthened)**:
Every finite connected, asymmetric, unstable simple graph contains an odd simple
cycle `C_k` (`k ≥ 3`) and a **vertex-disjoint** simple cycle `C_{2k}`. -/
theorem mizzi_conjecture_cdc {n : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hasym : IsAsymmetric G) (hunst : IsUnstable G) :
    ∃ (k : Nat), k ≥ 3 ∧ k % 2 = 1 ∧
      ∃ (c₁ : Fin k → Fin n) (c₂ : Fin (2 * k) → Fin n),
        SimpleCycle G k c₁ ∧ SimpleCycle G (2 * k) c₂ ∧ VertexDisjoint c₁ c₂ :=
  mizzi_conjecture_tf G hasym (connected_asymmetric_unstable_has_tfAut G hconn hasym hunst)

/-! ### Sharpness: Connectedness Cannot Be Dropped in `mizzi_conjecture_cdc` -/

/-- The 8-vertex forest `T_7 ∪ K_1`: path `0-1-2-3-4-5`, leaf `6` attached to `2`,
and isolated vertex `7`. -/
def T7_K1_adj (u v : Fin 8) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
  (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
  (u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 3) ||
  (u.val == 4 && v.val == 5) || (u.val == 5 && v.val == 4) ||
  (u.val == 2 && v.val == 6) || (u.val == 6 && v.val == 2)

def T7_K1 : SimpleGraph 8 where
  adj u v := T7_K1_adj u v = true
  symm := by decide
  loopless := by decide

instance (u v : Fin 8) : Decidable (T7_K1.adj u v) :=
  inferInstanceAs (Decidable (T7_K1_adj u v = true))

private theorem T7_K1_deg3 : ∀ x : Fin 8,
    (∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      T7_K1.adj x a ∧ T7_K1.adj x b ∧ T7_K1.adj x c) → x = 2 := by decide

private theorem T7_K1_iso7 : ∀ x : Fin 8, (∀ w : Fin 8, ¬ T7_K1.adj x w) → x = 7 := by decide
private theorem T7_K1_no7 : ∀ v : Fin 8, ¬ T7_K1.adj 7 v := by decide
private theorem T7_K1_nbr6 : ∀ v : Fin 8, T7_K1.adj 6 v → v = 2 := by decide
private theorem T7_K1_char6 : ∀ x : Fin 8, T7_K1.adj 2 x →
    (∀ w : Fin 8, T7_K1.adj x w → w = 2) → x = 6 := by decide
private theorem T7_K1_char3 : ∀ x : Fin 8, T7_K1.adj 2 x →
    (∃ y z : Fin 8, y ≠ 2 ∧ z ≠ x ∧ T7_K1.adj x y ∧ T7_K1.adj y z) → x = 3 := by decide
private theorem T7_K1_char1 : ∀ x : Fin 8, T7_K1.adj 2 x → x ≠ 3 → x ≠ 6 → x = 1 := by decide
private theorem T7_K1_char0 : ∀ x : Fin 8, T7_K1.adj 1 x → x ≠ 2 → x = 0 := by decide
private theorem T7_K1_char4 : ∀ x : Fin 8, T7_K1.adj 3 x → x ≠ 2 → x = 4 := by decide
private theorem T7_K1_char5 : ∀ x : Fin 8, T7_K1.adj 4 x → x ≠ 3 → x = 5 := by decide
private theorem T7_K1_deg2_set : ∀ x : Fin 8,
    (∃ a b : Fin 8, a ≠ b ∧ T7_K1.adj x a ∧ T7_K1.adj x b) → x.val ∈ [1, 2, 3, 4] := by decide
private theorem T7_K1_core23 : ∀ x : Fin 8,
    (∃ a b : Fin 8, a ≠ b ∧ a.val ∈ [1, 2, 3, 4] ∧ b.val ∈ [1, 2, 3, 4] ∧
      T7_K1.adj x a ∧ T7_K1.adj x b) → x.val = 2 ∨ x.val = 3 := by decide

theorem T7_K1_asymmetric : IsAsymmetric T7_K1 := by
  intro σ hσ
  have h2 : σ.toFun 2 = 2 := by
    have h21 : T7_K1.adj (σ.toFun 2) (σ.toFun 1) := (hσ 2 1).mp (by decide)
    have h23 : T7_K1.adj (σ.toFun 2) (σ.toFun 3) := (hσ 2 3).mp (by decide)
    have h26 : T7_K1.adj (σ.toFun 2) (σ.toFun 6) := (hσ 2 6).mp (by decide)
    have hne13 : σ.toFun 1 ≠ σ.toFun 3 := fun h => by have := σ.toFun_inj h; contradiction
    have hne16 : σ.toFun 1 ≠ σ.toFun 6 := fun h => by have := σ.toFun_inj h; contradiction
    have hne36 : σ.toFun 3 ≠ σ.toFun 6 := fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_deg3 _ ⟨_, _, _, hne13, hne16, hne36, h21, h23, h26⟩
  have h7 : σ.toFun 7 = 7 := by
    apply T7_K1_iso7
    intro w hadj
    have h1 := (hσ 7 (σ.invFun w)).mpr (by simpa [σ.right_inv] using hadj)
    exact T7_K1_no7 _ h1
  have h6 : σ.toFun 6 = 6 := by
    have h26 : T7_K1.adj 2 (σ.toFun 6) := by rw [← h2]; exact (hσ 2 6).mp (by decide)
    apply T7_K1_char6 _ h26
    intro w hadj
    have h1 := (hσ 6 (σ.invFun w)).mpr (by simpa [σ.right_inv] using hadj)
    have h2' := T7_K1_nbr6 _ h1
    have := congrArg σ.toFun h2'
    rw [σ.right_inv, h2] at this
    exact this
  have h3 : σ.toFun 3 = 3 := by
    have h23 : T7_K1.adj 2 (σ.toFun 3) := by rw [← h2]; exact (hσ 2 3).mp (by decide)
    have h34 : T7_K1.adj (σ.toFun 3) (σ.toFun 4) := (hσ 3 4).mp (by decide)
    have h45 : T7_K1.adj (σ.toFun 4) (σ.toFun 5) := (hσ 4 5).mp (by decide)
    have hne42 : σ.toFun 4 ≠ 2 := by rw [← h2]; exact fun h => by have := σ.toFun_inj h; contradiction
    have hne53 : σ.toFun 5 ≠ σ.toFun 3 := fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_char3 _ h23 ⟨_, _, hne42, hne53, h34, h45⟩
  have h1 : σ.toFun 1 = 1 := by
    have h21 : T7_K1.adj 2 (σ.toFun 1) := by rw [← h2]; exact (hσ 2 1).mp (by decide)
    have hne13 : σ.toFun 1 ≠ 3 := by rw [← h3]; exact fun h => by have := σ.toFun_inj h; contradiction
    have hne16 : σ.toFun 1 ≠ 6 := by rw [← h6]; exact fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_char1 _ h21 hne13 hne16
  have h0 : σ.toFun 0 = 0 := by
    have h10 : T7_K1.adj 1 (σ.toFun 0) := by rw [← h1]; exact (hσ 1 0).mp (by decide)
    have hne02 : σ.toFun 0 ≠ 2 := by rw [← h2]; exact fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_char0 _ h10 hne02
  have h4 : σ.toFun 4 = 4 := by
    have h34 : T7_K1.adj 3 (σ.toFun 4) := by rw [← h3]; exact (hσ 3 4).mp (by decide)
    have hne42 : σ.toFun 4 ≠ 2 := by rw [← h2]; exact fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_char4 _ h34 hne42
  have h5 : σ.toFun 5 = 5 := by
    have h45 : T7_K1.adj 4 (σ.toFun 5) := by rw [← h4]; exact (hσ 4 5).mp (by decide)
    have hne53 : σ.toFun 5 ≠ 3 := by rw [← h3]; exact fun h => by have := σ.toFun_inj h; contradiction
    exact T7_K1_char5 _ h45 hne53
  apply Perm.ext
  intro x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7

theorem T7_K1_acyclic : ∀ (k : Nat) (c : Fin k → Fin 8), ¬ SimpleCycle T7_K1 k c := by
  intro k c ⟨hk, hinj, hadj⟩
  have hprev_next : ∀ i : Fin k, ((i.val + k - 1) % k + 1) % k = i.val := by
    intro i
    by_cases hi : i.val = 0
    · rw [hi, Nat.zero_add]
      have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : k - 1 + 1 = k := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (i.val + k - 1) % k = i.val - 1 := by
        have : i.val + k - 1 = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]
  have hprev_ne_next : ∀ i : Fin k,
      (⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠
      ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.zero_add] at hval
      have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hik : i.val + 1 = k
      · have h1 : (i.val + k - 1) % k = k - 2 := by
          have : i.val + k - 1 = (k - 2) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + 1) % k = 0 := by rw [hik, Nat.mod_self]
        omega
      · have h1 : (i.val + k - 1) % k = i.val - 1 := by
          have : i.val + k - 1 = (i.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  have h1234 : ∀ i : Fin k, (c i).val ∈ [1, 2, 3, 4] := by
    intro i
    let prev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hp_adj : T7_K1.adj (c i) (c prev) := by
      have h := hadj prev
      have hfin : (⟨(prev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
        Fin.ext (hprev_next i)
      rw [hfin] at h
      exact T7_K1.symm _ _ h
    exact T7_K1_deg2_set (c i) ⟨c prev, c next, fun h => hprev_ne_next i (hinj _ _ h), hp_adj, hadj i⟩
  have h23 : ∀ i : Fin k, (c i).val = 2 ∨ (c i).val = 3 := by
    intro i
    let prev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hp_adj : T7_K1.adj (c i) (c prev) := by
      have h := hadj prev
      have hfin : (⟨(prev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
        Fin.ext (hprev_next i)
      rw [hfin] at h
      exact T7_K1.symm _ _ h
    exact T7_K1_core23 (c i)
      ⟨c prev, c next, fun h => hprev_ne_next i (hinj _ _ h), h1234 prev, h1234 next, hp_adj, hadj i⟩
  have h0 := h23 ⟨0, by omega⟩
  have h1 := h23 ⟨1, by omega⟩
  have h2 := h23 ⟨2, by omega⟩
  have hne01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj _ _ h); dsimp at hv; omega
  have hne02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj _ _ h); dsimp at hv; omega
  have hne12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj _ _ h); dsimp at hv; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne01 (Fin.ext (h0.trans h1.symm))
  · exact hne01 (Fin.ext (h0.trans h1.symm))
  · exact hne02 (Fin.ext (h0.trans h2.symm))
  · exact hne12 (Fin.ext (h1.trans h2.symm))
  · exact hne12 (Fin.ext (h1.trans h2.symm))
  · exact hne02 (Fin.ext (h0.trans h2.symm))
  · exact hne01 (Fin.ext (h0.trans h1.symm))
  · exact hne01 (Fin.ext (h0.trans h1.symm))

theorem T7_K1_unstable : IsUnstable T7_K1 := by
  let f : Fin 8 × Bool → Fin 8 × Bool := fun x =>
    if x.1 = 7 then (x.1, !x.2) else x
  have hinv : ∀ x, f (f x) = x := by
    intro ⟨u, b⟩
    dsimp [f]
    by_cases h7 : u = 7 <;> simp [h7]
  have hmap : ∀ x y, cdcAdj T7_K1 x y ↔ cdcAdj T7_K1 (f x) (f y) := by
    intro ⟨u, b₁⟩ ⟨v, b₂⟩
    dsimp [cdcAdj, f]
    by_cases hu : u = 7
    · subst hu
      have hno : ¬ T7_K1.adj 7 v := T7_K1_no7 v
      by_cases hv : v = 7 <;> simp [hv, hno]
    · by_cases hv : v = 7
      · subst hv
        have hno : ¬ T7_K1.adj u 7 := fun h => T7_K1_no7 u (T7_K1.symm _ _ h)
        simp [hu, hno]
      · simp [hu, hv]
  refine ⟨⟨f, f, hinv, hinv, hmap⟩, ?_⟩
  rintro ⟨σ, flip, _, htriv⟩
  have h0 := congrArg Prod.snd (htriv 0 false)
  have h7 := congrArg Prod.snd (htriv 7 false)
  dsimp [f] at h0 h7
  simp at h0 h7
  rw [h0] at h7
  cases h7

/-- **Sharpness Theorem**: Connectedness is essential in `mizzi_conjecture_cdc`.
The 8-vertex forest `T7_K1` is asymmetric, acyclic, and unstable. -/
theorem disconnected_necessity_T7_K1 :
    IsAsymmetric T7_K1 ∧
    (∀ k c, ¬ SimpleCycle T7_K1 k c) ∧
    IsUnstable T7_K1 :=
  ⟨T7_K1_asymmetric, T7_K1_acyclic, T7_K1_unstable⟩

end UnstableAsymmetricCycles

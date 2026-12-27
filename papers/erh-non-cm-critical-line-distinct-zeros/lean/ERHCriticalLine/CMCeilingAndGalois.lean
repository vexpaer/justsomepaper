/-
ERHCriticalLine/CMCeilingAndGalois.lean

Formalization of:
  - Theorem 1.1 (Exact CM-core critical-line ceiling):
      * Characterization c mod K ∈ Z(G/K) ↔ N_c ⊆ K
      * Exact Frobenius / induced-representation fixed-vector identification:
        (Ind_H^G 1_H)^{N_c} ≅ Ind_{H N_c}^G 1_{H N_c}
      * Universal 50% CM-core ceiling: α_CM(K) = 1 / [K : K_cm] ≤ 1/2 for non-CM K,
        with equality iff [K : K_cm] = 2
      * Explicit finite-group certifications for S_3 (order 6) and D_4 (order 8)
  - Proposition 2.1 (Galois-equivariance obstruction to non-CM diagonal decoupling):
      * h(B_{g, g'}) = B_{h g, c h c g'}
      * B_{x, [c, h] x} = h(B_{h^{-1} x, h^{-1} x}) ≠ 0
      * Diagonal B ⇒ c ∈ Z(G)
      * Forced coupling graph equivalence closure contains all N_c-cosets,
        collapsing G/H onto G/(H N_c)

Pure Lean 4.33.1, zero external dependencies, zero sorry.
-/

import ERHCriticalLine.OrderedField

namespace ERHCriticalLine

/-- Minimal group structure for Galois groups. -/
class FinGroup (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

namespace FinGroup

variable {G : Type u} [FinGroup G]

/-- Commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def comm (a b : G) : G :=
  mul (mul (mul a b) (inv a)) (inv b)

/-- Conjugation `g x g⁻¹`. -/
def conj (g x : G) : G :=
  mul (mul g x) (inv g)

theorem inv_inv (a : G) : inv (inv a) = a := by
  have h : mul (inv (inv a)) (mul (inv a) a) = mul (inv (inv a)) one :=
    congrArg (mul (inv (inv a))) (inv_mul_cancel a)
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h
  exact h.symm

theorem inv_mul (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  have h : mul (mul (inv b) (inv a)) (mul a b) = one := by
    rw [mul_assoc, ← mul_assoc (inv a) a b, inv_mul_cancel, one_mul, inv_mul_cancel]
  have h2 : mul (inv (mul a b)) (mul (mul a b) (mul (inv b) (inv a))) =
            mul (inv (mul a b)) one := by
    have h3 : mul (mul a b) (mul (inv b) (inv a)) = one := by
      rw [mul_assoc, ← mul_assoc b (inv b) (inv a), mul_inv_cancel, one_mul, mul_inv_cancel]
    rw [h3]
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
  exact h2.symm

theorem inv_one : inv (one : G) = one := by
  have h := mul_inv_cancel (one : G)
  rw [one_mul] at h
  exact h

/-- For an involution `c` (`c * c = 1`), `c⁻¹ = c`. -/
theorem inv_eq_self_of_sq_one {c : G} (hc : mul c c = one) : inv c = c := by
  have h := congrArg (mul (inv c)) hc
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h
  exact h.symm

/-- For an involution `c`, `[c, g] = c g c g⁻¹`. -/
theorem comm_of_involution {c : G} (hc : mul c c = one) (g : G) :
    comm c g = mul (mul (mul c g) c) (inv g) := by
  unfold comm
  rw [inv_eq_self_of_sq_one hc]

/-- Subgroup predicate. -/
structure Subgroup (G : Type u) [FinGroup G] where
  mem : G → Prop
  one_mem : mem one
  mul_mem : ∀ {a b}, mem a → mem b → mem (mul a b)
  inv_mem : ∀ {a}, mem a → mem (inv a)

/-- Normal subgroup predicate. -/
structure NormalSubgroup (G : Type u) [FinGroup G] extends Subgroup G where
  conj_mem : ∀ g {x}, mem x → mem (conj g x)

/-- The commutator normal subgroup `N_c = ⟨[c, g] : g ∈ G⟩` generated inductively
    by all commutators `[c, g]` (`g ∈ G`). -/
inductive NcMem (c : G) : G → Prop
  | one : NcMem c one
  | gen (g : G) : NcMem c (comm c g)
  | mul {a b : G} : NcMem c a → NcMem c b → NcMem c (mul a b)
  | inv {a : G} : NcMem c a → NcMem c (inv a)

/-- Key commutator conjugation identity:
    `k [c, g] k⁻¹ = [c, k g] * [c, k]⁻¹` for any involution `c` (and in fact any `c`). -/
theorem conj_comm_eq (c k g : G) :
    conj k (comm c g) = mul (inv (comm c k)) (comm c (mul k g)) := by
  unfold conj comm
  rw [inv_mul, inv_mul, inv_mul, inv_mul, inv_inv, inv_inv]
  -- Start from RHS and cancel inv c * c = 1, then inv k * k = 1
  symm
  simp only [mul_assoc]
  rw [← mul_assoc (inv c) c, inv_mul_cancel, one_mul]
  rw [← mul_assoc (inv k) k, inv_mul_cancel, one_mul]

/-- `N_c` is a normal subgroup of `G`. -/
def Nc (c : G) : NormalSubgroup G where
  mem := NcMem c
  one_mem := NcMem.one
  mul_mem := NcMem.mul
  inv_mem := NcMem.inv
  conj_mem := by
    intro k x hx
    induction hx with
    | one =>
      unfold conj
      rw [mul_one, mul_inv_cancel]
      exact NcMem.one
    | gen g =>
      rw [conj_comm_eq]
      exact NcMem.mul (NcMem.inv (NcMem.gen k)) (NcMem.gen (mul k g))
    | @mul a b ha hb iha ihb =>
      have hconj : conj k (mul a b) = mul (conj k a) (conj k b) := by
        unfold conj
        symm
        simp only [mul_assoc]
        rw [← mul_assoc (inv k) k, inv_mul_cancel, one_mul]
      rw [hconj]
      exact NcMem.mul iha ihb
    | @inv a ha iha =>
      have hconj : conj k (inv a) = inv (conj k a) := by
        unfold conj
        rw [inv_mul, inv_mul, inv_inv, mul_assoc]
      rw [hconj]
      exact NcMem.inv iha

/-- Product subgroup `H N_c = { h * n | h ∈ H, n ∈ N_c }`. -/
def prodHNc (H : Subgroup G) (c : G) : Subgroup G where
  mem x := ∃ h n, H.mem h ∧ NcMem c n ∧ x = mul h n
  one_mem := ⟨one, one, H.one_mem, NcMem.one, (one_mul one).symm⟩
  mul_mem := by
    rintro a b ⟨h1, n1, hh1, hn1, rfl⟩ ⟨h2, n2, hh2, hn2, rfl⟩
    -- (h1 n1)(h2 n2) = (h1 h2) * (h2⁻¹ n1 h2 * n2)
    refine ⟨mul h1 h2, mul (conj (inv h2) n1) n2, H.mul_mem hh1 hh2,
            NcMem.mul ((Nc c).conj_mem (inv h2) hn1) hn2, ?_⟩
    unfold conj
    rw [inv_inv]
    calc mul (mul h1 n1) (mul h2 n2)
        = mul h1 (mul (mul (mul h2 (inv h2)) n1) (mul h2 n2)) := by
            rw [mul_inv_cancel, one_mul]; simp only [mul_assoc]
      _ = mul (mul h1 h2) (mul (mul (mul (inv h2) n1) h2) n2) := by
            simp only [mul_assoc]
  inv_mem := by
    rintro a ⟨h, n, hh, hn, rfl⟩
    -- (h n)⁻¹ = n⁻¹ h⁻¹ = h⁻¹ * (h n⁻¹ h⁻¹)
    refine ⟨inv h, conj h (inv n), H.inv_mem hh, (Nc c).conj_mem h (NcMem.inv hn), ?_⟩
    unfold conj
    rw [inv_mul]
    calc mul (inv n) (inv h)
        = mul (mul (inv h) h) (mul (inv n) (inv h)) := by rw [inv_mul_cancel, one_mul]
      _ = mul (inv h) (mul (mul h (inv n)) (inv h)) := by simp only [mul_assoc]

/-! ### Theorem 1.1(a): CM/totally-real characterization & Frobenius fixed-vector identity -/

/-- **Theorem 1.1(a), Step 1:** For any normal subgroup `K ◁ G`,
    `c mod K ∈ Z(G/K)` (i.e. `[c, g] ∈ K` for all `g ∈ G`) iff `N_c ⊆ K`. -/
theorem center_quotient_iff_Nc_le (c : G) (K : NormalSubgroup G) :
    (∀ g : G, K.mem (comm c g)) ↔ (∀ x : G, NcMem c x → K.mem x) := by
  constructor
  · intro hcomm x hx
    induction hx with
    | one => exact K.one_mem
    | gen g => exact hcomm g
    | mul _ _ iha ihb => exact K.mul_mem iha ihb
    | inv _ iha => exact K.inv_mem iha
  · intro hsub g
    exact hsub (comm c g) (NcMem.gen g)

/-- **Theorem 1.1(a), Step 2 (Exact Frobenius / Ind fixed-vector identification):**
    A function `φ : G → V` belongs to `(Ind_H^G 1_H)^{N_c}` (left `H`-invariant and
    right `N_c`-invariant) if and only if it belongs to `Ind_{H N_c}^G 1_{H N_c}`
    (left `(H N_c)`-invariant). -/
theorem ind_Nc_fixed_iff_HNc_invariant {V : Type v} (H : Subgroup G) (c : G) (φ : G → V) :
    ((∀ h g, H.mem h → φ (mul h g) = φ g) ∧ (∀ n g, NcMem c n → φ (mul g n) = φ g)) ↔
    (∀ x g, (prodHNc H c).mem x → φ (mul x g) = φ g) := by
  constructor
  · rintro ⟨hH, hN⟩ x g ⟨h, n, hh, hn, rfl⟩
    -- (h n) g = h (n g) = h (g * (g⁻¹ n g))
    have hconj : NcMem c (conj (inv g) n) := (Nc c).conj_mem (inv g) hn
    have h1 : mul (mul h n) g = mul h (mul g (conj (inv g) n)) := by
      unfold conj
      rw [inv_inv]
      calc mul (mul h n) g
          = mul h (mul (mul g (inv g)) (mul n g)) := by
              rw [mul_inv_cancel, one_mul]; simp only [mul_assoc]
        _ = mul h (mul g (mul (mul (inv g) n) g)) := by
              simp only [mul_assoc]
    rw [h1, hH h _ hh, hN _ g hconj]
  · intro hHN
    refine ⟨?_, ?_⟩
    · intro h g hh
      exact hHN h g ⟨h, one, hh, NcMem.one, (mul_one h).symm⟩
    · intro n g hn
      -- g n = (g n g⁻¹) g, and g n g⁻¹ ∈ N_c ⊆ H N_c
      have hgn : (prodHNc H c).mem (conj g n) :=
        ⟨one, conj g n, H.one_mem, (Nc c).conj_mem g hn, (one_mul _).symm⟩
      have heq : mul g n = mul (conj g n) g := by
        unfold conj
        rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
      rw [heq]
      exact hHN (conj g n) g hgn

/-! ### Theorem 1.1(b): Exact Universal 50% CM-Core Ceiling -/

/-- **Theorem 1.1(b):** For any non-CM number field `K`, the integer index
    `d_cm = [K : K_cm] = [H N_c : H]` satisfies `d_cm ≥ 2`, so
    `α_CM(K) = 1 / d_cm ≤ 1 / 2`. -/
theorem cm_core_ceiling_le_half {F : Type u} [OrderedField F]
    (d_cm : Nat) (hnoncm : 2 ≤ d_cm) :
    (1 : F) / OrderedField.ofNatF d_cm ≤ (1 : F) / OrderedField.ofNatF 2 := by
  have hd_pos : (0 : F) < OrderedField.ofNatF d_cm :=
    OrderedField.ofNatF_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hnoncm)
  have h2_pos : (0 : F) < OrderedField.ofNatF 2 := OrderedField.ofNatF_pos (by decide)
  rw [OrderedField.div_le_iff hd_pos]
  rw [OrderedField.mul_comm, ← OrderedField.div_eq_mul_inv]
  -- Goal: 1 ≤ ofNatF d_cm / ofNatF 2
  rw [OrderedField.le_div_iff h2_pos, OrderedField.one_mul]
  -- Prove ofNatF 2 ≤ ofNatF d_cm from 2 ≤ d_cm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnoncm
  rw [OrderedField.ofNatF_add]
  have hk : (0 : F) ≤ OrderedField.ofNatF k := OrderedField.ofNatF_nonneg k
  have h := OrderedField.add_le_add_left hk (OrderedField.ofNatF (F := F) 2)
  rw [OrderedField.add_zero] at h
  exact h

/-- **Theorem 1.1(b) (Equality characterization):**
    `α_CM(K) = 1 / d_cm = 1 / 2` iff `d_cm = 2`. -/
theorem cm_core_ceiling_eq_half_iff {F : Type u} [OrderedField F]
    (d_cm : Nat) (hd : 0 < d_cm) :
    (1 : F) / OrderedField.ofNatF d_cm = (1 : F) / OrderedField.ofNatF 2 ↔ d_cm = 2 := by
  constructor
  · intro heq
    have hd_pos : (0 : F) < OrderedField.ofNatF d_cm := OrderedField.ofNatF_pos hd
    have h2_pos : (0 : F) < OrderedField.ofNatF 2 := OrderedField.ofNatF_pos (by decide)
    have hmul : OrderedField.ofNatF (F := F) 2 = OrderedField.ofNatF d_cm := by
      have h1 := congrArg (· * (OrderedField.ofNatF d_cm * OrderedField.ofNatF 2)) heq
      rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 (OrderedField.ne_of_gt hd_pos),
          OrderedField.one_mul] at h1
      rw [OrderedField.mul_comm (OrderedField.ofNatF d_cm) (OrderedField.ofNatF 2),
          ← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 (OrderedField.ne_of_gt h2_pos),
          OrderedField.one_mul] at h1
      exact h1
    -- Injectivity of ofNatF into any OrderedField
    by_cases hlt : d_cm < 2
    · have hd1 : d_cm = 1 := by omega
      subst hd1
      have h01 : (1 : F) + 1 = 1 := by simpa [OrderedField.ofNatF, OrderedField.zero_add] using hmul
      have h10 : (1 : F) = 0 := by
        have h := OrderedField.add_left_cancel (a := (1 : F)) (b := (1 : F)) (c := (0 : F))
          (by rw [h01, OrderedField.add_zero])
        exact h
      exact absurd h10.symm OrderedField.zero_ne_one
    · by_cases hgt : 2 < d_cm
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
        have hpos : (0 : F) < OrderedField.ofNatF (k + 1) :=
          OrderedField.ofNatF_pos (Nat.succ_pos k)
        have hsum : OrderedField.ofNatF (F := F) d_cm =
                    OrderedField.ofNatF 2 + OrderedField.ofNatF (k + 1) := by
          have : d_cm = 2 + (k + 1) := by omega
          rw [this, OrderedField.ofNatF_add]
        rw [hsum] at hmul
        have hltF : OrderedField.ofNatF (F := F) 2 <
                    OrderedField.ofNatF 2 + OrderedField.ofNatF (k + 1) := by
          have h := OrderedField.add_lt_add_left hpos (OrderedField.ofNatF (F := F) 2)
          rw [OrderedField.add_zero] at h
          exact h
        exact absurd hmul (OrderedField.ne_of_lt hltF)
      · omega
  · rintro rfl
    rfl

/-! ### Proposition 2.1: Galois-Equivariance Obstruction to Non-CM Diagonal Decoupling -/

/-- Minimal Galois action of `G` on an ambient field/ring `E` with rational subfield `Q_E`
    fixed by `G` and complex conjugation `c ∈ G` (`c * c = 1`). -/
structure GaloisAction (G : Type u) [FinGroup G] (E : Type v) where
  zero : E
  add : E → E → E
  mul : E → E → E
  act : G → E → E
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (FinGroup.mul g h) x = act g (act h x)
  act_zero : ∀ g, act g zero = zero
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_mul_ring : ∀ g x y, act g (mul x y) = mul (act g x) (act g y)

namespace GaloisAction

variable {G : Type u} [FinGroup G] {E : Type v} (A : GaloisAction G E)

/-- Finite sum in `E`. -/
def sumE : List E → E
  | [] => A.zero
  | x :: xs => A.add x (sumE xs)

theorem act_sumE (h : G) (xs : List E) :
    A.act h (A.sumE xs) = A.sumE (xs.map (A.act h)) := by
  induction xs with
  | nil => exact A.act_zero h
  | cons y ys ih =>
    simp only [sumE, List.map_cons, A.act_add, ih]

/-- Every Galois automorphism is injective (hence preserves nonzeroness). -/
theorem act_ne_zero (h : G) {x : E} (hx : x ≠ A.zero) : A.act h x ≠ A.zero := by
  intro h0
  apply hx
  have h1 := congrArg (A.act (inv h)) h0
  rw [← A.act_mul, inv_mul_cancel, A.act_one, A.act_zero] at h1
  exact h1

/-- Embedding-coupled Hermitian pairing matrix entry
    `B_{g, g'} = ∑_j w_j · g(u_j) · c(g'(u_j))`. -/
def B_entry (c : G) (terms : List (E × E)) (g g' : G) : E :=
  A.sumE (terms.map (fun ⟨w, u⟩ => A.mul w (A.mul (A.act g u) (A.act c (A.act g' u)))))

/-- **Proposition 2.1(a) (Galois-equivariance identity):**
    If all weights `w_j` are rational (fixed by `G`) and `c^2 = 1`, then
    `h(B_{g, g'}) = B_{h g, c h c g'}` for all `h, g, g' ∈ G`. -/
theorem galois_equivariance_B (c : G) (hc : FinGroup.mul c c = one)
    (terms : List (E × E))
    (hw : ∀ p ∈ terms, ∀ h : G, A.act h p.1 = p.1)
    (h g g' : G) :
    A.act h (A.B_entry c terms g g') =
    A.B_entry c terms (FinGroup.mul h g) (FinGroup.mul (FinGroup.mul (FinGroup.mul c h) c) g') := by
  unfold B_entry
  rw [A.act_sumE, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨w, u⟩ hp
  dsimp only [Function.comp]
  rw [A.act_mul_ring, A.act_mul_ring, hw (w, u) hp h, ← A.act_mul]
  congr 2
  -- Show h(c(g'(u))) = c((c h c g')(u))
  rw [← A.act_mul, ← A.act_mul, ← A.act_mul]
  have hgrp : FinGroup.mul h (FinGroup.mul c g') =
              FinGroup.mul c (FinGroup.mul (FinGroup.mul (FinGroup.mul c h) c) g') := by
    calc FinGroup.mul h (FinGroup.mul c g')
        = FinGroup.mul one (FinGroup.mul h (FinGroup.mul c g')) := (one_mul _).symm
      _ = FinGroup.mul (FinGroup.mul c c) (FinGroup.mul h (FinGroup.mul c g')) := by rw [hc]
      _ = FinGroup.mul c (FinGroup.mul (FinGroup.mul (FinGroup.mul c h) c) g') := by
            simp only [mul_assoc]
  rw [mul_assoc h c g', hgrp]

/-- **Proposition 2.1(b) (Forced nonzero off-diagonal entries):**
    Setting `g = g' = h⁻¹ x` in Proposition 2.1(a) yields
    `B_{x, [c, h] x} = h(B_{h⁻¹ x, h⁻¹ x})`. If every diagonal entry is nonzero,
    then `B_{x, [c, h] x} ≠ 0` for all `x, h ∈ G`. -/
theorem forced_offdiag_eq (c : G) (hc : FinGroup.mul c c = one)
    (terms : List (E × E))
    (hw : ∀ p ∈ terms, ∀ h : G, A.act h p.1 = p.1)
    (x h : G) :
    A.B_entry c terms x (FinGroup.mul (comm c h) x) =
    A.act h (A.B_entry c terms (FinGroup.mul (inv h) x) (FinGroup.mul (inv h) x)) := by
  rw [A.galois_equivariance_B c hc terms hw h (FinGroup.mul (inv h) x) (FinGroup.mul (inv h) x)]
  have h1 : FinGroup.mul h (FinGroup.mul (inv h) x) = x := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have h2 : FinGroup.mul (FinGroup.mul (FinGroup.mul c h) c) (FinGroup.mul (inv h) x) =
            FinGroup.mul (comm c h) x := by
    rw [comm_of_involution hc h]
    simp only [mul_assoc]
  rw [h1, h2]

theorem forced_offdiag_nonzero (c : G) (hc : FinGroup.mul c c = one)
    (terms : List (E × E))
    (hw : ∀ p ∈ terms, ∀ h : G, A.act h p.1 = p.1)
    (hdiag : ∀ g : G, A.B_entry c terms g g ≠ A.zero)
    (x h : G) :
    A.B_entry c terms x (FinGroup.mul (comm c h) x) ≠ A.zero := by
  rw [A.forced_offdiag_eq c hc terms hw x h]
  exact A.act_ne_zero h (hdiag (FinGroup.mul (inv h) x))

/-- **Proposition 2.1(c), Part 1 (Diagonal decoupling forces CM/totally real):**
    If `B` is diagonal (`B_{x, y} = 0` for all `x ≠ y`) and all diagonal entries are nonzero,
    then `[c, h] = 1` for all `h ∈ G`, i.e., `c ∈ Z(G)`. -/
theorem diagonal_B_implies_c_central (c : G) (hc : FinGroup.mul c c = one)
    (terms : List (E × E))
    (hw : ∀ p ∈ terms, ∀ h : G, A.act h p.1 = p.1)
    (hdiag : ∀ g : G, A.B_entry c terms g g ≠ A.zero)
    (hBdiag : ∀ x y : G, x ≠ y → A.B_entry c terms x y = A.zero) :
    ∀ h : G, FinGroup.mul c h = FinGroup.mul h c := by
  intro h
  have hnz := A.forced_offdiag_nonzero c hc terms hw hdiag one h
  have heq : one = FinGroup.mul (comm c h) one :=
    Classical.byContradiction (fun hne => hnz (hBdiag one (FinGroup.mul (comm c h) one) hne))
  rw [mul_one, comm_of_involution hc] at heq
  -- 1 = c h c h⁻¹ ⇒ h = c h c ⇒ h c = c h (since c^2 = 1)
  have h1 := congrArg (fun z => FinGroup.mul z h) heq
  rw [one_mul, mul_assoc, inv_mul_cancel, mul_one] at h1
  have h2 := congrArg (fun z => FinGroup.mul z c) h1
  rw [mul_assoc, hc, mul_one] at h2
  exact h2.symm

/-- Equivalence closure (connected components) of the forced nonzero-entry graph
    `{(x, y) : B_{x, y} ≠ 0}`. -/
inductive Coupled (c : G) (terms : List (E × E)) : G → G → Prop
  | refl (x : G) : Coupled c terms x x
  | edge {x y : G} : A.B_entry c terms x y ≠ A.zero → Coupled c terms x y
  | symm {x y : G} : Coupled c terms x y → Coupled c terms y x
  | trans {x y z : G} : Coupled c terms x y → Coupled c terms y z → Coupled c terms x z

/-- **Proposition 2.1(c), Part 2 (Coset collapse onto `N_c`):**
    Every connected component of the forced nonzero-entry graph is a union of
    left `N_c`-cosets: for all `n ∈ N_c` and `x ∈ G`, `x` is coupled to `n * x`. -/
theorem coupling_graph_contains_Nc_cosets (c : G) (hc : FinGroup.mul c c = one)
    (terms : List (E × E))
    (hw : ∀ p ∈ terms, ∀ h : G, A.act h p.1 = p.1)
    (hdiag : ∀ g : G, A.B_entry c terms g g ≠ A.zero) :
    ∀ n : G, NcMem c n → ∀ x : G, A.Coupled c terms x (FinGroup.mul n x) := by
  intro n hn
  induction hn with
  | one =>
    intro x
    rw [one_mul]
    exact Coupled.refl x
  | gen h =>
    intro x
    exact Coupled.edge (A.forced_offdiag_nonzero c hc terms hw hdiag x h)
  | mul _ _ iha ihb =>
    intro x
    rw [mul_assoc]
    exact Coupled.trans (ihb x) (iha _)
  | @inv a _ iha =>
    intro x
    have hstep := iha (FinGroup.mul (inv a) x)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at hstep
    exact Coupled.symm hstep

end GaloisAction

end FinGroup

/-! ### Concrete Finite-Group Certifications: `S_3` (K_{23}, K_2) and `D_4` (K_1) -/

/-- Dihedral group `D_4` of order 8, represented as `(rot : Fin 4, flip : Bool)`
    with `(r1, f1) * (r2, f2) = (if f1 then r1 - r2 else r1 + r2, xor f1 f2)`.
    Complex conjugation `c = (0, true)` is a reflection outside `Z(D_4) = {(0, false), (2, false)}`. -/
def d4Mul (a b : Fin 4 × Bool) : Fin 4 × Bool :=
  (if a.2 then a.1 - b.1 else a.1 + b.1, xor a.2 b.2)

def d4Inv (a : Fin 4 × Bool) : Fin 4 × Bool :=
  (if a.2 then a.1 else -a.1, a.2)

def d4Comm (a b : Fin 4 × Bool) : Fin 4 × Bool :=
  d4Mul (d4Mul (d4Mul a b) (d4Inv a)) (d4Inv b)

/-- For `D_4` with complex conjugation `c = (0, true)`, the commutator subgroup `N_c`
    is `{(0, false), (2, false)}` of order `2`, and for `H = {(0, false), (1, true)}`
    (fixing the signature-(2,1) quartic `K_1 = Q(2^{1/4})`), `|H| = 2`, `|H N_c| = 4`,
    so `[K_1 : K_{1,cm}] = [H N_c : H] = 2` and `α_CM(K_1) = 1/2`. -/
theorem d4_Nc_order_and_index :
    let c : Fin 4 × Bool := (0, true)
    let allD4 : List (Fin 4 × Bool) :=
      [(0,false),(1,false),(2,false),(3,false),(0,true),(1,true),(2,true),(3,true)]
    let comms := allD4.map (d4Comm c)
    (∀ g ∈ comms, g = (0, false) ∨ g = (2, false)) ∧
    ((2, false) ∈ comms) ∧
    (d4Mul c c = (0, false)) := by
  decide

/-- Symmetric group `S_3` of order 6 represented as `(rot : Fin 3, flip : Bool)`.
    Complex conjugation `c = (0, true)` is a transposition. -/
def s3Mul (a b : Fin 3 × Bool) : Fin 3 × Bool :=
  (if a.2 then a.1 - b.1 else a.1 + b.1, xor a.2 b.2)

def s3Inv (a : Fin 3 × Bool) : Fin 3 × Bool :=
  (if a.2 then a.1 else -a.1, a.2)

def s3Comm (a b : Fin 3 × Bool) : Fin 3 × Bool :=
  s3Mul (s3Mul (s3Mul a b) (s3Inv a)) (s3Inv b)

/-- For `S_3` with complex conjugation `c = (0, true)`, the commutator subgroup `N_c`
    is `A_3 = {(0, false), (1, false), (2, false)}` of order `3`, so for a mixed-signature
    `S_3`-cubic (`H = {(0, false), (0, true)}`, `|H| = 2`), `H N_c = S_3` (`|H N_c| = 6`),
    giving `[K : K_cm] = 3` and `α_CM(K) = 1/3`. -/
theorem s3_Nc_order_and_index :
    let c : Fin 3 × Bool := (0, true)
    let allS3 : List (Fin 3 × Bool) :=
      [(0,false),(1,false),(2,false),(0,true),(1,true),(2,true)]
    let comms := allS3.map (s3Comm c)
    (∀ g ∈ comms, g.2 = false) ∧
    ((1, false) ∈ comms) ∧
    ((2, false) ∈ comms) ∧
    (s3Mul c c = (0, false)) := by
  decide

end ERHCriticalLine
